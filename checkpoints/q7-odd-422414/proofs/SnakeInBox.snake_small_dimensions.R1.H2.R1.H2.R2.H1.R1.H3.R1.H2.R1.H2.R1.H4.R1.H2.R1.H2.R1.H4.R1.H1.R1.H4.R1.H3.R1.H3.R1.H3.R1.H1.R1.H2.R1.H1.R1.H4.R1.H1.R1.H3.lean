import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2514915 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 117657945423896) (lf 90119) (lf 90119)) (lf 10805780625) (lf 11953940565911115726914) (lf 7584161895)) (node (node (lf 113260302041231) (lf 11677769774) (lf 113260302041231) (lf 113260302041231)) (lf 58827026554891) (lf 7315628109) (lf 3285391)) (node (lf 47832447049751) (lf 11879702673) (lf 5973385299) (lf 3359035)) (node (lf 981871590655615122) (lf 12416639145) (lf 990912328639266970) (lf 3244397))) (node (node (node (lf 4765048839) (lf 119857237147676) (lf 4765048839) (lf 4765048839)) (lf 1417379) (lf 98531217785703672605851654) (lf 1630362445917274154)) (node (node (lf 7674638256168252850316) (lf 113262180548666) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3020251149) (lf 44535523106831) (lf 3195157)) (node (lf 84628054144109948558278664) (lf 837769598330101922) (lf 12617996333166656897094) (lf 3260741)) (node (lf 121508719730829) (lf 102816351084699) (lf 121510666338508) (lf 3252619))) (node (node (node (lf 2885902347) (lf 15369224222) (lf 2885902347) (lf 2885902347)) (lf 88859811084653856798556166) (lf 14027399367) (lf 62129722695761)) (node (node (lf 12013756563) (lf 119860592590926) (lf 12013756563) (lf 12013756563)) (lf 8707709976289488486540) (lf 5436465225) (lf 3178789)) (node (lf 7969822190145161560200) (lf 1499191) (lf 729175) (lf 3408215)) (node (lf 86441664369572614550765582) (lf 12685107381) (lf 5973352481) (lf 3383707))) (node (node (node (lf 43431850270727) (lf 14631067738) (lf 43431850270727) (lf 43431850270727)) (lf 7046897705) (lf 99739700883462732043010058) (lf 25233784888)) (node (node (lf 117110136316053) (lf 14630649946) (lf 117110136316053) (lf 117110136316053)) (lf 96768768688294) (lf 5839167571) (lf 3457327)) (node (lf 50031738707979) (lf 100617327796375) (lf 119311374549144) (lf 3162467)) (node (lf 2214846489) (lf 1548473) (lf 1876195) (lf 117657408552976)))) (node (node (node (node (lf 9518817198302440800262) (lf 126454038577176) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 417827) (lf 1745101) (lf 7047274537)) (node (node (lf 18143082815497) (lf 11677859886) (lf 18143082815497) (lf 18143082815497)) (lf 90068884532266470469812234) (lf 14832738507) (lf 3416479)) (node (lf 100615582834835) (lf 1466419) (lf 5973385237) (lf 3522875)) (node (lf 51129505521691) (lf 833265998702641304) (lf 6241869901) (lf 3408241))) (node (node (node (lf 40133315338247) (lf 128653330300956) (lf 40133315338247) (lf 40133315338247)) (lf 1876137) (lf 127008023060679) (lf 129758144512170)) (node (node (lf 1812127763) (lf 15369453626) (lf 1812127763) (lf 1812127763)) (lf 7315365933) (lf 12322848423588720623630) (lf 3522841)) (node (lf 84122774184073) (lf 3825639475) (lf 119311441748167) (lf 3211591)) (node (lf 8117414157133615939724) (lf 103366643761306) (lf 778319) (lf 3449251))) (node (node (node (lf 24740957921293) (lf 11677319203) (lf 24740957921293) (lf 24740957921293)) (lf 127005875314855) (lf 14564335817) (lf 1657386792527921232)) (node (node (lf 1220629) (lf 128656685744206) (lf 1220629) (lf 1220629)) (lf 26941189316623) (lf 7583965261) (lf 3309861)) (node (lf 32437673631771) (lf 34638441930791) (lf 729173) (lf 3359067)) (node (lf 88521357582479) (lf 103916399599773) (lf 1585318752055590944) (lf 3506559))) (node (node (node (lf 25840603750411) (lf 15435874339) (lf 25840603750411) (lf 25840603750411)) (lf 15637749927) (lf 129206509478091) (lf 25502253116)) (node (node (lf 17044108140563) (lf 15705350250) (lf 17044108140563) (lf 17044108140563)) (lf 1450033) (lf 6107619411) (lf 3162419)) (node (lf 85232590957989897410068490) (lf 101167352037526) (lf 51133398212635) (lf 3359079)) (node (lf 2214830097) (lf 12416589985) (lf 1892455) (lf 126453501706256)))) (node (node (node (node (lf 1543577607) (lf 10469269532) (lf 1543577607) (lf 1543577607)) (lf 1466531) (lf 47834058006599) (lf 108807456308923179341512744)) (node (node (lf 82209907429036952849072136) (lf 117659958689846) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 129205167055019) (lf 15906513101) (lf 3547567)) (node (lf 118209782161559) (lf 32439284424723) (lf 14832804051) (lf 3211583)) (node (lf 51129237020685) (lf 33539064422427) (lf 6241869853) (lf 3506545))) (node (node (node (lf 110511187435657) (lf 95668115193886) (lf 110511187435657) (lf 110511187435657)) (lf 1026919682631073954) (lf 126458200129735) (lf 7584194667)) (node (node (lf 5570453523) (lf 13825065027) (lf 5570453523) (lf 5570453523)) (lf 11611234445) (lf 113813078204559) (lf 3522845)) (node (lf 101715094446217) (lf 3825639445) (lf 972895731106496662) (lf 3342667)) (node (lf 18144022454295) (lf 33539064504349) (lf 6376087583) (lf 3219847))) (node (node (node (lf 112710479126669) (lf 12482723875) (lf 112710479126669) (lf 112710479126669)) (lf 1035927981128999074) (lf 14564270217) (lf 6644457523)) (node (node (lf 10182836931263069331474) (lf 15369683030) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 11142112670088899674126) (lf 7583965201) (lf 3326247)) (node (lf 32437539397643) (lf 11437260579666835947558) (lf 5973286937) (lf 3318163)) (node (lf 87971601793174) (lf 4228341815) (lf 7181492323) (lf 86871082516496))) (node (node (node (lf 43433863667727) (lf 917539) (lf 43433863667727) (lf 43433863667727)) (lf 12416524425) (lf 128656686547147) (lf 25636356158)) (node (node (lf 47830836387863) (lf 15435956326) (lf 47830836387863) (lf 47830836387863)) (lf 62125695672337) (lf 102157552558725185994768402) (lf 3408183)) (node (lf 102814874558611) (lf 3825655861) (lf 12765570287405265141786) (lf 3506535)) (node (lf 88521357631633) (lf 103366442483872) (lf 1612345298024710182) (lf 86871619387416)))) (node (node (node (node (lf 2617368583) (lf 102265050841116) (lf 2617368583) (lf 2617368583)) (lf 827437) (lf 56630687948871) (lf 59930565173291)) (node (node (lf 114910844559501) (lf 126456051843126) (lf 114910844559501) (lf 114910844559501)) (lf 1053944579064422562) (lf 15906480269) (lf 3211535)) (node (lf 118209782210711) (lf 102816619602099) (lf 14564368533) (lf 3547567)) (node (lf 103914386186389) (lf 11584834534455803985946) (lf 6241755165) (lf 3424627))) (node (node (node (lf 5033271307) (lf 113260301500446) (lf 5033271307) (lf 5033271307)) (lf 30239724199943) (lf 5973352521) (lf 7584194605)) (node (node (lf 14161191059) (lf 15435874371) (lf 14161191059) (lf 14161191059)) (lf 15906250925) (lf 114363102445710) (lf 3473695)) (node (lf 7969714099905612644488) (lf 12148170901) (lf 118211594469526) (lf 3162451)) (node (lf 86440483642843358226989070) (lf 4094124061) (lf 6376071249) (lf 3441021))) (node (node (node (lf 1171471) (lf 13825761358) (lf 1171471) (lf 1171471)) (lf 3825541159) (lf 43435877294091) (lf 203416228479026)) (node (node (lf 117108257235091) (lf 14630559834) (lf 117108257235091) (lf 117108257235091)) (lf 97318524510351) (lf 114912791167120) (lf 3326251)) (node (lf 50029859659795) (lf 11437260579116744491030) (lf 119311441666201) (lf 3473761)) (node (lf 1318945) (lf 4228309023) (lf 1876069) (lf 100065222246416))) (node (node (node (lf 113810124972175) (lf 11677491246) (lf 113810124972175) (lf 113810124972175)) (lf 32438747504683) (lf 7315497035) (lf 3219847)) (node (lf 47830836371475) (lf 11879702701) (lf 120410953375891) (lf 3522871)) (node (lf 120407194820755) (lf 3825639449) (lf 120960977617098) (lf 3359083)) (node (lf 10805829777) (lf 811075) (lf 1044962122311188646) (lf 100065759117336))))) (node (node (node (node (node (lf 155655) (lf 119856968712216) (lf 155655) (lf 155655)) (lf 1335331) (lf 1679561) (lf 62129454243913)) (node (node (lf 113261375783055) (lf 15369355310) (lf 113261375783055) (lf 113261375783055)) (lf 58827831861259) (lf 6241755149) (lf 3293443)) (node (lf 47832446984199) (lf 11879686289) (lf 6241820755) (lf 3391803)) (node (lf 981886983952621714) (lf 12416639129) (lf 120410617757850) (lf 3309933))) (node (node (node (lf 1122313) (lf 10469810204) (lf 1122313) (lf 1122313)) (lf 1482915) (lf 98531217821732469624815622) (lf 1630361895557480490)) (node (node (lf 7674638256168252850312) (lf 117660227125306) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7315234859) (lf 43435743043599) (lf 3227925)) (node (lf 84628054252200188107210772) (lf 819754100241744018) (lf 12617996333166656897046) (lf 3293509)) (node (lf 6936696433977169445004) (lf 846779546229620890) (lf 121510263619740) (lf 3375481))) (node (node (node (lf 5033385995) (lf 126454441230366) (lf 5033385995) (lf 5033385995)) (lf 88859811120682653817520134) (lf 14564270279) (lf 62129722695729)) (node (node (lf 14161240211) (lf 13825253454) (lf 14161240211) (lf 14161240211)) (lf 1433647) (lf 7583965263) (lf 3195173)) (node (lf 1269787) (lf 34638441930803) (lf 5973401625) (lf 3424599)) (node (lf 86441664369572064459407374) (lf 12685107373) (lf 1585318752055656528) (lf 3408255))) (node (node (node (lf 25840603766799) (lf 1876003) (lf 25840603766799) (lf 25840603766799)) (lf 11879653543) (lf 99740291179273090748661770) (lf 25233653816)) (node (node (lf 954862087519248530) (lf 15435874405) (lf 954862087519248530) (lf 954862087519248530)) (lf 96768768688270) (lf 6107603027) (lf 3522863)) (node (lf 85231410240267290920763402) (lf 828762948696850582) (lf 119311240331416) (lf 3195235)) (node (lf 2214846481) (lf 12685025441) (lf 1908965) (lf 119856431841296)))) (node (node (node (node (lf 1335443) (lf 128653061865496) (lf 1335443) (lf 1335443)) (lf 811043) (lf 1876173) (lf 7584161865)) (node (node (lf 26939175837705) (lf 102266795671606) (lf 26939175837705) (lf 26939175837705)) (lf 102816082665643) (lf 15906480331) (lf 3449251)) (node (lf 118207768879251) (lf 32439284441139) (lf 6241820693) (lf 3244349)) (node (lf 15944730714125) (lf 1531963) (lf 761947) (lf 3441009))) (node (node (node (lf 22541666230281) (lf 10469900316) (lf 22541666230281) (lf 22541666230281)) (lf 1482925) (lf 127008023109831) (lf 129758144315562)) (node (node (lf 3422740499) (lf 126456320278586) (lf 3422740499) (lf 3422740499)) (lf 7315234829) (lf 12322848423588720590862) (lf 3162395)) (node (lf 101715094462613) (lf 4094074931) (lf 119311441649815) (lf 3342663)) (node (lf 8117414155484147122316) (lf 846779546229620890) (lf 778271) (lf 3473785))) (node (node (node (lf 42333143965709) (lf 11678277678) (lf 42333143965709) (lf 42333143965709)) (lf 127005875364007) (lf 15638077641) (lf 1657386792527921200)) (node (node (lf 15944596496403) (lf 13825343566) (lf 15944596496403) (lf 15944596496403)) (lf 25841409253391) (lf 5436448785) (lf 3326245)) (node (lf 50029859676187) (lf 34638441930775) (lf 5973385241) (lf 3391835)) (node (lf 87421577519247) (lf 12685058205) (lf 1585318751787155488) (lf 3539327))) (node (node (node (lf 43432789794827) (lf 15436374118) (lf 43432789794827) (lf 43432789794827)) (lf 12416589993) (lf 129207314784459) (lf 25502122044)) (node (node (lf 30238247673875) (lf 917605) (lf 30238247673875) (lf 30238247673875)) (lf 62125695688749) (lf 50033618214931) (lf 3277107)) (node (lf 87421711769747) (lf 100617260679318) (lf 12765570287955625001034) (lf 3408231)) (node (lf 2214797329) (lf 1515697) (lf 1612345848116297798) (lf 128652524994576)))) (node (node (node (node (lf 2617319431) (lf 10940022812) (lf 2617319431) (lf 2617319431)) (lf 1859747) (lf 56630151028807) (lf 128108407095464)) (node (node (lf 79724190736521) (lf 119858981978166) (lf 79724190736521) (lf 79724190736521)) (lf 837765199746654370) (lf 14027432077) (lf 3383707)) (node (lf 100615985488019) (lf 3959873587) (lf 14295916693) (lf 3277119)) (node (lf 85837127663781805736280084) (lf 32439015923739) (lf 761941) (lf 3539313))) (node (node (node (lf 110512261243017) (lf 100066161770526) (lf 110512261243017) (lf 110512261243017)) (lf 1368103) (lf 5436416071) (lf 7315742797)) (node (node (lf 10134659219) (lf 14362001475) (lf 10134659219) (lf 10134659219)) (lf 15906218155) (lf 114363102478534) (lf 3359007)) (node (lf 119309428007061) (lf 4094074901) (lf 118761685926038) (lf 3359055)) (node (lf 18144022454287) (lf 4094124085) (lf 6376054863) (lf 3375485))) (node (node (node (lf 112711552966797) (lf 12483584058) (lf 112711552966797) (lf 112711552966797)) (lf 1035927981531652258) (lf 15638012041) (lf 24831082578)) (node (node (lf 10182981046451145187346) (lf 126458199326806) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 11142112670088899641358) (lf 114912858316945) (lf 3162411)) (node (lf 50029725442059) (lf 11437260579666835947542) (lf 729113) (lf 3375457)) (node (lf 87971601793166) (lf 4228341807) (lf 106993846205060452603936802) (lf 9663963152))) (node (node (node (lf 81605370651179753903570950) (lf 1335408) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 15637881001) (lf 128657491853515) (lf 3162371)) (node (node (lf 30238247673863) (lf 15704391786) (lf 30238247673863) (lf 30238247673863)) (lf 62125695639569) (lf 120410953392339) (lf 3424567)) (node (lf 120407060603027) (lf 31339772715033) (lf 121510733439179) (lf 3539303)) (node (lf 10805829789) (lf 581699) (lf 127008828350631) (lf 10200834072)))) (node (node (node (node (lf 4764852231) (lf 10469531676) (lf 4764852231) (lf 4764852231)) (lf 827445) (lf 47834057990151) (lf 59930564976683)) (node (node (lf 6493974569610265067656) (lf 128655075131446) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1417261) (lf 1695823) (lf 3244303)) (node (lf 963857191877664914) (lf 100617462112403) (lf 14832803989) (lf 3178821)) (node (lf 103914386186381) (lf 11584834533905444192282) (lf 761885) (lf 3473779))) (node (node (node (lf 1812062219) (lf 117658348077086) (lf 1812062219) (lf 1812062219)) (lf 56628540203047) (lf 7047094345) (lf 110016382146554406048989228)) (node (node (lf 10403111059) (lf 15704342595) (lf 10403111059) (lf 10403111059)) (lf 12684992653) (lf 113813011087502) (lf 3490079)) (node (lf 7969822190145161576596) (lf 12685090997) (lf 1777753) (lf 3391829)) (node (lf 86441664234464075638292494) (lf 4094074909) (lf 6241853521) (lf 3473789))) (node (node (node (lf 17043571204107) (lf 14362001443) (lf 17043571204107) (lf 17043571204107)) (lf 7046766631) (lf 58829979639883) (lf 16443539668)) (node (node (lf 99516339626131) (lf 15369715802) (lf 99516339626131) (lf 99516339626131)) (lf 97318524477583) (lf 114912656949392) (lf 3359023)) (node (lf 32437673615371) (lf 101717107957927) (lf 119311374647496) (lf 3490145)) (node (lf 18144022470681) (lf 4228243487) (lf 827491) (lf 102264245534736))) (node (node (node (lf 113811198713999) (lf 113261375242286) (lf 113811198713999) (lf 113811198713999)) (lf 58827026571307) (lf 5167996941) (lf 3227907)) (node (lf 47832446984211) (lf 97318524526737) (lf 117661972979858) (lf 3211577)) (node (lf 120409073901723) (lf 3825541145) (lf 990912328639266970) (lf 3391851)) (node (lf 88521223381137) (lf 696397) (lf 127558852591782) (lf 102264782405656))))) (node (node (node (node (node (lf 286727) (lf 10201374744) (lf 286727) (lf 286727)) (lf 319523) (lf 1745097) (lf 62129454243881)) (node (node (lf 113261375897743) (lf 126455514972206) (lf 113261375897743) (lf 113261375897743)) (lf 90067113590792198824411146) (lf 7315496973) (lf 3326211)) (node (lf 84023517546404981246148614) (lf 11879653521) (lf 5704933397) (lf 3473723)) (node (lf 1286173) (lf 12416622745) (lf 1810525) (lf 3285391))) (node (node (node (lf 13745036271623) (lf 15369207836) (lf 13745036271623) (lf 13745036271623)) (lf 1417385) (lf 118211393167559) (lf 129207851638955)) (node (node (lf 7674638256168252833928) (lf 119859250413626) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4094042157) (lf 12322848423588720623686) (lf 3277077)) (node (lf 84628054252200188107210760) (lf 837768498751226002) (lf 12617996333166656798742) (lf 3342661)) (node (lf 8117288054694580748428) (lf 103366643826858) (lf 778331) (lf 3408249))) (node (node (node (lf 5033517067) (lf 128653464518686) (lf 5033517067) (lf 5033517067)) (lf 100617059377319) (lf 15638012103) (lf 62129722499121)) (node (node (lf 14161436819) (lf 15369617486) (lf 14161436819) (lf 14161436819)) (lf 26941189349415) (lf 5436465169) (lf 3227941)) (node (lf 17044376608787) (lf 31339772796967) (lf 5973401673) (lf 3490135)) (node (lf 88521357615255) (lf 12685107357) (lf 12986931216839938277408) (lf 3441023))) (node (node (node (lf 43432789811215) (lf 1335397) (lf 43432789811215) (lf 43432789811215)) (lf 12416524455) (lf 99740291233316286277107722) (lf 206715166064696)) (node (node (lf 954862087519273109) (lf 15436914790) (lf 954862087519273109) (lf 954862087519273109)) (lf 96768768655502) (lf 50033483997203) (lf 3178801)) (node (lf 85232590831888008332066826) (lf 101167352135846) (lf 1794139) (lf 3309923)) (node (lf 18143888220177) (lf 1548465) (lf 1941733) (lf 9664503824)))) (node (node (node (node (lf 1327250) (lf 10201464856) (lf 1327250) (lf 1327250)) (lf 1368227) (lf 125358554317000) (lf 7584161833)) (node (node (lf 44531361882121) (lf 12214362166) (lf 44531361882121) (lf 44531361882121)) (lf 129204361732267) (lf 13758980237) (lf 3482023)) (node (lf 100615985504407) (lf 3691421747) (lf 12544200349672429731860) (lf 3277117)) (node (lf 51131384569883) (lf 34638710399027) (lf 6241869853) (lf 3457393))) (node (node (node (lf 40133852274697) (lf 10603487262) (lf 40133852274697) (lf 40133852274697)) (lf 1876141) (lf 117661570236615) (lf 129207784521898)) (node (node (lf 5570224147) (lf 128655343566906) (lf 5570224147) (lf 5570224147)) (lf 11879686315) (lf 12322848423038629232654) (lf 3244315)) (node (lf 101715094462601) (lf 3557187605) (lf 118211661586583) (lf 3162443)) (node (lf 8117414157133615890572) (lf 102816283967642) (lf 6376087639) (lf 3506553))) (node (node (node (lf 9887797121271134789642) (lf 12214255651) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 819750800968704162) (lf 14027399305) (lf 1657386792527724592)) (node (node (lf 29139004497941) (lf 119861129461846) (lf 29139004497941) (lf 29139004497941)) (lf 11142112670088899674150) (lf 7583965257) (lf 3211559)) (node (lf 32437539397651) (lf 31339772698647) (lf 5973385241) (lf 3440987)) (node (lf 720663361889681550) (lf 12684992669) (lf 1585317652275527712) (lf 83572547584016))) (node (node (node (lf 25840603750407) (lf 15704342563) (lf 25840603750407) (lf 25840603750407)) (lf 11879653513) (lf 129207314800843) (lf 208914457788476)) (node (node (lf 17044108140551) (lf 1876080) (lf 17044108140551) (lf 17044108140551)) (lf 62125695688745) (lf 5839151123) (lf 3309875)) (node (lf 102815008792731) (lf 1515577) (lf 12765570287955625000986) (lf 3424615)) (node (lf 10625473221738958618640) (lf 1515681) (lf 1612345848116297766) (lf 9664593936)))) (node (node (node (node (lf 4764803079) (lf 95667980976156) (lf 4764803079) (lf 4764803079)) (lf 335907) (lf 43435608825863) (lf 1925227)) (node (node (lf 97316511015049) (lf 12214640694) (lf 97316511015049) (lf 97316511015049)) (lf 1053937981860438178) (lf 15906611405) (lf 3178765)) (node (lf 118208171532435) (lf 3691405331) (lf 14832836821) (lf 3326271)) (node (lf 85837127663781805736280076) (lf 11584834534455804051498) (lf 6241820701) (lf 3359091))) (node (node (node (lf 109962438246537) (lf 102265185058846) (lf 109962438246537) (lf 109962438246537)) (lf 30239724216359) (lf 5973286983) (lf 7315742765)) (node (node (lf 10403094675) (lf 14630469699) (lf 10403094675) (lf 10403094675)) (lf 12685025453) (lf 936862535504150670) (lf 3408159)) (node (lf 119309428007049) (lf 12416622771) (lf 972895731106496662) (lf 3457359)) (node (lf 18144022421519) (lf 33539064438813) (lf 6376054815) (lf 3391869))) (node (node (node (lf 112161729937549) (lf 1335363) (lf 112161729937549) (lf 112161729937549)) (lf 1384489) (lf 1663051) (lf 24831082546)) (node (node (lf 10182981059645284720658) (lf 128657222615126) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 11142112669538808283150) (lf 114912858284177) (lf 3244331)) (node (lf 50031738724379) (lf 11437233557518980268054) (lf 5973286937) (lf 3408225)) (node (lf 87971601760398) (lf 4228341791) (lf 126459139874978) (lf 10939924496))) (node (node (node (lf 81605370723237347941498886) (lf 100067235512366) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 15637749897) (lf 5436448843) (lf 3187075)) (node (lf 47832447000599) (lf 11215841098488869093392) (lf 118211795902611) (lf 3473719)) (node (lf 120409073885339) (lf 3825655849) (lf 121510733439131) (lf 3178857)) (node (lf 88521357598865) (lf 614467) (lf 127558852821190) (lf 10939990040)))) (node (node (node (node (lf 2617434119) (lf 113260167282716) (lf 2617434119) (lf 2617434119)) (lf 10773348927599370633250) (lf 56630151012359) (lf 1630362445917470794)) (node (node (lf 7674566190327676371080) (lf 12214730806) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288703019) (lf 44535523139655) (lf 3522833)) (node (lf 963870386017198226) (lf 102816485367955) (lf 1761367) (lf 3195205)) (node (lf 103914386137229) (lf 103916399648939) (lf 121510733455517) (lf 3506547))) (node (node (node (lf 2885804043) (lf 119857371365406) (lf 2885804043) (lf 2885804043)) (lf 56628003266567) (lf 7047159881) (lf 130307900154029)) (node (node (lf 12013723795) (lf 917571) (lf 12013723795) (lf 12013723795)) (lf 15906349229) (lf 1712209) (lf 3522847)) (node (lf 7969822186296669536392) (lf 12685058197) (lf 5973401685) (lf 3424597)) (node (lf 86441664369572614550798358) (lf 4094009373) (lf 6241853473) (lf 3506557))) (node (node (node (lf 43431850270731) (lf 14362632278) (lf 43431850270731) (lf 43431850270731)) (lf 3825606697) (lf 50033081278475) (lf 7047159865)) (node (node (lf 99516339658901) (lf 126458467762266) (lf 99516339658901) (lf 99516339658901)) (lf 96218744414351) (lf 1728595) (lf 3408175)) (node (lf 50029859659787) (lf 101717107957911) (lf 977398781112287384) (lf 3514795)) (node (lf 2214846493) (lf 11732412989545260630046) (lf 860261) (lf 9664225296))) (node (node (node (lf 113811198828687) (lf 117659421818926) (lf 113811198828687) (lf 113811198828687)) (lf 32438747488267) (lf 6241787981) (lf 3252619)) (node (lf 30238650327047) (lf 11879702697) (lf 119860996235410) (lf 3309881)) (node (lf 120409073868947) (lf 11511025036863824265240) (lf 120960977617050) (lf 3457387)) (node (lf 10805813401) (lf 827469) (lf 127008761233574) (lf 10201096216))))) (node (node (node (node (node (lf 548871) (lf 15369175064) (lf 548871) (lf 548871)) (lf 352291) (lf 1876169) (lf 7047274569)) (node (node (lf 1187857) (lf 128654538260526) (lf 1187857) (lf 1187857)) (lf 90068884478223274941366282) (lf 14027432139) (lf 3350935)) (node (lf 87421443301523) (lf 797232803100295312) (lf 6241853525) (lf 3506491)) (node (lf 33537319477275) (lf 12416524441) (lf 6241869909) (lf 3375473))) (node (node (node (lf 22541129293831) (lf 126454307012636) (lf 22541129293831) (lf 22541129293831)) (lf 1482921) (lf 127007486189767) (lf 129758144512202)) (node (node (lf 1204243) (lf 12483076154) (lf 1204243) (lf 1204243)) (lf 4094009357) (lf 100948774286038799349235726) (lf 3211543)) (node (lf 84628054252200188107194376) (lf 1482805) (lf 12617996332616565440534) (lf 3162439)) (node (lf 8117414157133615939732) (lf 103366643826842) (lf 778327) (lf 3424633))) (node (node (node (lf 1155085) (lf 10604118046) (lf 1155085) (lf 1155085)) (lf 127005338443943) (lf 13490512009) (lf 62129454063665)) (node (node (lf 7748434236364146507923) (lf 126457662455886) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 26941189349391) (lf 62127843434513) (lf 3260709)) (node (lf 17044376608779) (lf 31339772796951) (lf 5973401625) (lf 3539287)) (node (lf 88521357615247) (lf 103916399665309) (lf 1585318752055656480) (lf 3473791))) (node (node (node (lf 43433863553039) (lf 1876131) (lf 43433863553039) (lf 43433863553039)) (lf 11342766217) (lf 120410416455883) (lf 25502253148)) (node (node (lf 1237015) (lf 15704342629) (lf 1237015) (lf 1237015)) (lf 96218677297294) (lf 5704933395) (lf 3211569)) (node (lf 85232590957988797898440714) (lf 101167352135830) (lf 51133398278171) (lf 3342691)) (node (lf 2214830105) (lf 1548449) (lf 2007269) (lf 15369109520)))) (node (node (node (node (lf 1006706695) (lf 86871887822876) (lf 1006706695) (lf 1006706695)) (lf 1400995) (lf 1630279) (lf 62129453998121)) (node (node (lf 82209907429036952849072140) (lf 113261912113206) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 129205167038635) (lf 14832771277) (lf 3514795)) (node (lf 118208171548823) (lf 3959857203) (lf 14564368595) (lf 3309885)) (node (lf 33537050976269) (lf 33539064487963) (lf 6241869901) (lf 3482023))) (node (node (node (lf 92919001391241) (lf 10940039198) (lf 92919001391241) (lf 92919001391241)) (lf 1876149) (lf 126457663258823) (lf 1941613)) (node (node (lf 5570256915) (lf 12483166266) (lf 5570256915) (lf 5570256915)) (lf 12684992683) (lf 114912858300615) (lf 3277083)) (node (lf 119309428007063) (lf 4094107701) (lf 118761685926086) (lf 3195211)) (node (lf 1302559) (lf 1548349) (lf 6376087631) (lf 3187075))) (node (node (node (lf 95118293082253) (lf 12215148598) (lf 95118293082253) (lf 95118293082253)) (lf 1035923583082487970) (lf 15638143177) (lf 1657386792259289136)) (node (node (lf 46731190542357) (lf 14362124374) (lf 46731190542357) (lf 46731190542357)) (lf 11142049619144025096206) (lf 5436416017) (lf 3309863)) (node (lf 50029725442067) (lf 30239992635415) (lf 729161) (lf 3490139)) (node (lf 720663361889681550) (lf 851282596235411612) (lf 1859683) (lf 85771570872336))) (node (node (node (lf 43432789794823) (lf 15704809578) (lf 43432789794823) (lf 43432789794823)) (lf 15637815465) (lf 119860593524939) (lf 778303)) (node (node (lf 30238650343447) (lf 128658296356966) (lf 30238650343447) (lf 30238650343447)) (lf 62125695688721) (lf 6107586579) (lf 3359031)) (node (lf 120407194837147) (lf 31339772813337) (lf 12765570287955624935450) (lf 3457383)) (node (lf 88521357631641) (lf 1450145) (lf 1612345848116068390) (lf 85772107743256)))) (node (node (node (node (lf 1543626759) (lf 100066027552796) (lf 1543626759) (lf 1543626759)) (lf 434221) (lf 56630687899719) (lf 59930565173323)) (node (node (lf 97316510998665) (lf 15369420854) (lf 97316510998665) (lf 97316510998665)) (lf 1053944578930204834) (lf 14832738445) (lf 3244301)) (node (lf 118209782145171) (lf 92484965266054652776169490) (lf 16443449557) (lf 3350935)) (node (lf 85837127663781805736230924) (lf 11584834534455804051482) (lf 761933) (lf 3391859))) (node (node (node (lf 109962438312073) (lf 10603749406) (lf 109962438312073) (lf 109962438312073)) (lf 56628540153895) (lf 7047028807) (lf 7584194637)) (node (node (lf 12013707411) (lf 1876035) (lf 12013707411) (lf 12013707411)) (lf 11879686285) (lf 114363102478478) (lf 3440927)) (node (lf 6789122479188201341064) (lf 12685058227) (lf 118761685827734) (lf 3490127)) (node (lf 17044242358287) (lf 4094124077) (lf 6375989279) (lf 3416479))) (node (node (node (lf 112161730035853) (lf 13825064995) (lf 112161730035853) (lf 112161730035853)) (lf 3288670247) (lf 50033081294923) (lf 24830951474)) (node (node (lf 86321931657363) (lf 14362214486) (lf 86321931657363) (lf 86321931657363)) (lf 97318524510375) (lf 114912791199888) (lf 3309867)) (node (lf 32437673615379) (lf 11437260579666835849238) (lf 119311441764505) (lf 3440993)) (node (lf 87421510402190) (lf 4228309039) (lf 128658163130530) (lf 95667175669776))) (node (node (node (lf 96217938927759) (lf 102266258800686) (lf 96217938927759) (lf 96217938927759)) (lf 1400875) (lf 6241755211) (lf 3195139)) (node (lf 30238650327059) (lf 11216124826914660876304) (lf 120410819158163) (lf 3506487)) (node (lf 102815008776339) (lf 3825655833) (lf 120410684874907) (lf 3309929)) (node (lf 10805829785) (lf 680003) (lf 127558852821158) (lf 95667712540696)))) (node (node (node (node (lf 4764917767) (lf 117658213859356) (lf 4764917767) (lf 4764917767)) (lf 1384611) (lf 98530627489893313900199942) (lf 1630362445917470762)) (node (node (lf 7674638247921714299016) (lf 12482797626) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094009387) (lf 44535523139599) (lf 3178773)) (node (lf 1253401) (lf 102816619585683) (lf 48934106488855) (lf 3227973)) (node (lf 121508719730837) (lf 103916399583387) (lf 121510733389981) (lf 3539315))) (node (node (node (lf 5033287691) (lf 10604027934) (lf 5033287691) (lf 5033287691)) (lf 56628540137479) (lf 7047028745) (lf 130307430383788)) (node (node (lf 14161207443) (lf 117661569302606) (lf 14161207443) (lf 14161207443)) (lf 15906218125) (lf 5436465229) (lf 3211553)) (node (lf 7969822190145161576584) (lf 9002857885867424759956) (lf 5973401673) (lf 3359063)) (node (lf 86441664369572614550798350) (lf 11658617006051033448476) (lf 6241787937) (lf 3359103))) (node (node (node (lf 17043571204103) (lf 14630469667) (lf 17043571204103) (lf 17043571204103)) (lf 7046832169) (lf 58829979607051) (lf 25233784920)) (node (node (lf 117108525703317) (lf 128657491050586) (lf 117108525703317) (lf 117108525703317)) (lf 792729753094504590) (lf 50033618231379) (lf 3440943)) (node (lf 50031738740763) (lf 101717107859607) (lf 119311374647448) (lf 3539297)) (node (lf 18144022437905) (lf 12685090977) (lf 893029) (lf 113259361976336))) (node (node (node (lf 95668115996815) (lf 119858445107246) (lf 95668115996815) (lf 95668115996815)) (lf 58827831894059) (lf 7315529805) (lf 3260675)) (node (lf 47830836371463) (lf 97318524493969) (lf 1744981) (lf 3326265)) (node (lf 837756402579759250) (lf 12416639157) (lf 120960977551514) (lf 3506539)) (node (lf 10805813393) (lf 827477) (lf 1908841) (lf 113259898847256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130c47ac5a90949 0x23e6224840c91ef 0x23ee25d8441096d 0x1da247ec06305a1) (w 0x1f0435948ff8f82 0x240e3d486de9203 0x1804482c5531011 0x24262a9880c920f)) (q (w 0x1ec485c4d3096d 0x243e3d487a6921b 0x24463d387a90f15 0x1032489c4490ac5) (w 0x1f0436d49158ab2 0x24663d48756922f 0x24762e5891b8f4e 0x180432f491f8cc6))) (q (q (w 0x23740af88aa9243 0x249648087529247 0x1efc33849278382 0x1f043d149298d26) (w 0x24b63e087529257 0x1d4c497c7c10f7d 0x172c499c6711263 0x24de47f87a2926b)) (q (w 0x24e630089210bd6 0x1fa249dc7c10e01 0x1f4249ec8f109a2 0x2506423893f89a2) (w 0x17c44a1c68d0edd 0x24be49787a2928b 0x24ac37749478ce2 0x252623685789257)))) (q (q (q (w 0x23e24a5c2690c25 0x253e25c894d890e 0x1efc4a8c7c10f0d 0x134c26a840c92a7) (w 0x255e48d866292ab 0xb9a4acc6910d79 0x8ec166495b8522 0x257e13b83a892bb)) (q (w 0x20aa4b0c9170f0d 0x19c24b1c8e10b1a 0x1a443e549658f92 0x12e235ec6bd0ce2) (w 0x2ec0e94967881e 0xa4441a496983aa 0x39c1b3496b9062 0x13440f585ca92db))) (q (q (w 0x16942d388cc92df 0x25ce0bc857c92e3 0x12ea4bac15f037d 0x16ac41e494f929e) (w 0x9fc16849778b4a 0x25ee418883512f3 0x23724bec65d0c9d 0x1ba24bfc8cd0856)) (q (w 0x4640eb46e98f5e 0x260e1d986689303 0x2616176860d0c95 0x261e22084490a6d) (w 0x7523b4c9510ed1 0xff410e498987da 0x1a0434b86c7009a 0x34435186a50cfa))))) (q (q (q (q (w 0xff600280030002 0x262e1ed86df05a5 0x16c42da84f10cad 0x1a2c3cc80070006) (w 0x263600780131316 0x1ae434686e105a5 0x19d439c898d0382 0xc1fd80d30d3e)) (q (w 0x62c15083fd065a 0x2241ed8025004e 0x4400780130116 0x34c2828656931b) (w 0x13434b867d0d46 0x262c3458799131a 0x4c00780030002 0xa841fe832d0116))) (q (q (w 0x262e01280270316 0x1a7c02683fb01a5 0xfee00180010d2a 0x17da34ac50f1299) (w 0xccc334494d8496 0x94013818b07fa 0x142428585c4931b 0x1a5c33e86a301a6)) (q (w 0x1ecc4c68485009a 0x70435986930ea6 0x22400780110006 0x940c585ab011a) (w 0xa141ea80010542 0x262c1fd86750da6 0x9400280010542 0xccc335404d8316)))) (q (q (q (w 0xaae33382ab07fa 0xa9e153833307f9 0x1a7c1fd821701a1 0x86420042178006) (w 0x1a04196872107fa 0x120c06986a5072a 0xa9c00380030a16 0x1d4c04685c88667)) (q (w 0x1c0c19986b30d26 0x16ac0e086b50d12 0xf54044800f0022 0x1aac000800302ce) (w 0x62c02682170cea 0x1360128029004e 0xcce35287850e41 0x32069c0d30802))) (q (q (w 0x1edc3aa43fb863e 0xaac2e484858f6a 0x234044858b0cfb 0x94013818b0d2f) (w 0x752026c04d0b62 0x1f40e9469f821e 0x1aac2d281648d47 0xc01282170cea)) (q (w 0x1c86026818b0002 0x223a4c5c85d0019 0x324c6c87500fa 0x1a4c3d9498f909e) (w 0x264e3ae875a9323 0x1aac0b280270d2d 0xc01282170cea 0x1c84026818b0002)))))) (q (q (q (q (q (w 0x5963c78734809b 0x17320c5c75d0e6d 0x504344853b0eaa 0x8c415583870f6a) (w 0x3241e583cd042f 0x1a5e420882f030a 0x1a5a355c68b0de5 0x940138089011a)) (q (w 0x6942c281a30046 0x1aca34bc0c9008e 0x16c40dd82ab1322 0x6ec49285c88e43) (w 0x23402687358b56 0x1cde008800f0112 0x11c0d285850d2e 0x120c06946978192))) (q (q (w 0x120e00380030a16 0xe6419682a107f9 0x7f434b42a1872e 0x1a5e1e888348a17) (w 0x34a492c1730019 0x15bc2b6847b0a0a 0x34e24180070006 0x1d22282c1710019)) (q (w 0x26563a987498f82 0x25dc069c5c901a6 0x249441e883f0906 0x2240148025105e) (w 0x142c0c2804d011a 0xa8615382a0932f 0x6e435a86890e06 0x94007801107aa)))) (q (q (q (w 0x6140268089004e 0x141439088a49333 0x940078011124a 0x6140268089004e) (w 0x1acc0dd47219332 0x1ecc43086930b62 0x1c8442982ab02ea 0x9c012800f0022)) (q (w 0x26640c2804d0112 0x86410d83fc8e43 0x86e3db87028433 0x1c844cb43fd8d6a) (w 0x9c10c84830a16 0x142e0128029030a 0x1c0e42989251149 0x5c4390c8610019))) (q (q (w 0xaaa381c70302ea 0xa8438086930f66 0x864241804d0cde 0x19f40128029004e) (w 0x864241808d0112 0x940148185004e 0xaae3a487b28543 0xf3442988a9042d)) (q (w 0x61406483c50796 0x120c04680890046 0xa40c280270432 0x142c0f781a3004a) (w 0x85e15080c9008e 0x23404485a501a5 0x9c10c8483009a 0x1c840128029030a))))) (q (q (q (q (w 0x142c10b816f02d6 0x85e429800c81a7 0x1fc41e281f30345 0xa843fd85050e6a) (w 0x224023800f0022 0x120c02680c9011a 0xa40c280270432 0x11e01280d30fea)) (q (w 0x34e200833301a9 0x1b2c20086870e49 0xcce21584b28543 0x2452282c7c50ce1) (w 0x44409e450b8aae 0xd5c419467d8706 0x64410c84828f8b 0x86634686e08323))) (q (q (w 0x262a0c7c18f054d 0x41c08782a78b4e 0x214e0fb81d10907 0x21f2430c9170f65) (w 0xd5c4c649158b4e 0x1a4c36d86ef05a6 0x219e433800c924b 0xd5a4cbc735101d)) (q (w 0x255c2e649999256 0x4dc29d836d1337 0x8c4b8810f0272 0x1d4a4cec1f70192) (w 0xdb41c185cd124a 0x75409c81370a76 0x43c4c5492583ee 0x5e42d385a9124a)))) (q (q (q (w 0x3c0088023133a 0x249633780c90026 0x1d0a4cec68f0ded 0x268635b899f8f52) (w 0x1e8c4d1c7c10e7d 0xffc024821c934b 0x1a8436180d501a2 0xcc41be86fb0cf2)) (q (w 0x1ada068c0050006 0x1a443c943318d56 0x1e3c3e343ff8c9e 0xb4c33cc6710dc2) (w 0xe0c08681368d43 0x269e34886e28dc3 0x20ca4d4c7351075 0x1d4c2e449ab8e6a))) (q (q (w 0x26be37789ad8d26 0x22424d8c31306b1 0x26bc1ab49b38a82 0x14944d6873e936b) (w 0x268c3a949ad9352 0x26e63db87b4936f 0x26c2347c68f0d75 0x6e43e246bb87a2)) (q (w 0xb8a3e2c6b30dde 0x64433549bb80fa 0x217411849bd831e 0x1c6c200485d91a2) (w 0x87434386ca937f 0x1a243cb86568d0f 0x270608381d08d97 0x1d5c2e649c382ee))))))) (q (q (q (q (q (q (w 0x266a4e2c7a70d16 0x26b233ec67d0a76 0x26a64d485a70a82 0x3c00880230cfa) (w 0x172233ec0c9002a 0x26b63d3868b0eae 0x271e34987b31379 0x34433e46b38d66)) (q (w 0xa401381910682 0x224046804d004a 0x3440fb86e081a3 0x6e2068c0c90046) (w 0x22400780110d66 0x940148027009a 0x19f6417800c8373 0x32409e810b0372))) (q (q (w 0x444d440238046 0x26f2064c015001e 0x6e63aa86890f6a 0x9c0c8853b0b9a) (w 0x22404680250052 0x26a649985c88dc3 0x64406486e10045 0x224046804d004e)) (q (w 0x1722011c0250052 0x6e633780c98372 0x23401381910046 0x8e01280290112) (w 0x34400989c70f89 0x1340128029004e 0xdb4008800f0112 0xcb406946e18046)))) (q (q (q (w 0x20fc33183550a12 0x19bc1ec89af135a 0xc011836d0dc2 0x3444d58013000e) (w 0x9c0c889970096 0x13402380250052 0x440078089011a 0x34649288528047)) (q (w 0x322069c5a50e41 0x9c0c8802301a2 0x940148089011a 0x245c3a940238116) (w 0x270c00640c985a6 0x75a068c88b109e 0x169c45146e182f6 0x834108836a8f8b))) (q (q (w 0x5ec0bb8720909f 0x265e0bb800c924b 0x26ae34987330955 0x1d4a4d6c2910c55) (w 0x26be2e489ab9356 0x19aa4e4c07d03ad 0x1c0638086930f66 0x64402689cb872e)) (q (w 0x94013818f0052 0x63c1fd87fa831f 0xc2401180250fea 0x1fc408c836707f7) (w 0xa401381910e6a 0x3c044808d009a 0x1cd601180250022 0x17324e6c4850b99))))) (q (q (q (q (w 0x1d543c4835712fa 0x1ed434986890dde 0x4c40689bd0f66 0xa401381910116) (w 0x1fe40088089011a 0x6e401180250e6a 0x9c0c8808d0112 0x1cda0dcc0250052)) (q (w 0x9401480270322 0x354284899a8e6b 0x87436386810d4a 0x14001818f065a) (w 0x9c0c8808d0112 0x11c3f78049100a 0xe0dc836d0052 0x11e01180250cde))) (q (q (w 0x7441ef83fb074d 0x1fd44cb866f0232 0x1bba024c0250046 0x1243fc8357138e) (w 0x1cd43f880470ff6 0xa400980110cde 0xdb40128023004e 0x8c00140478372)) (q (w 0xfb40e84003804a 0xc3fd89970093 0x1fc40dc87f50232 0xe01180250e6a) (w 0x1fe206ac313072d 0x4c0088003136a 0x9c0c8808d0112 0xdb401280230052)))) (q (q (q (w 0x6ea001c0470372 0xa400780110d66 0x940268089004e 0x75c061800c809b) (w 0x1ffc29d807d0a66 0x1ccc3d384ab0cc6 0x1d4c3ab86930d16 0x1fdc2e4818f8fea)) (q (w 0x22400a800f07a6 0xa40138191011a 0x1343f8811906da 0x8c0dc80470006) (w 0x257c16741bb804a 0x63c34987f70db6 0x265c1e185c90ea6 0xdfc11881bb0ff6))) (q (q (w 0x5400783810232 0x234044808b0026 0x201c3fa80270322 0x1343f8836d0052) (w 0x8c01281b9008e 0x63e08a800c801f 0xc241d341bb83a2 0x1a4c3778355065b)) (q (w 0x6ec1ef85c90ea6 0x1fe41e887fb132e 0xc02687f1001e 0x440dc836d008e) (w 0x64404680890026 0x8c3fa8029004e 0x5e40e84003804a 0x4e2d38800801f)))))) (q (q (q (q (q (w 0x1a4c39f85410a49 0x4400985c90ea6 0x6440468089002a 0xc4008029004e) (w 0x1722001c023004a 0x1f0439940118b4e 0x1d2a00ac7530027 0x9e3a080238f6e)) (q (w 0x109425c40298ada 0x1360b286b8808f 0x21da044c9030de5 0x20d2046c83107aa) (w 0x23604683db07a6 0xb9a0c8c19901c5 0x13a446e41998496 0x6ee30085ee8373))) (q (q (w 0x321fdc84b0019 0x21640064509909e 0x169c2d5883a8d03 0x1ace2d588428d4b) (w 0x16ac35cc5d11089 0x1cd619c80e28db7 0x20ba39bc5ab1081 0x13d4299473f8b56)) (q (w 0x834127482f8aae 0x1f263ae87c8849f 0xe92427c6bd0381 0xd9a42cc3c10632) (w 0x257e0848903863e 0x21f23c6c68d0f19 0xaf4315497d8a82 0x124431f4997855e)))) (q (q (q (w 0x1f043bc499b8bca 0x19924dec7a3136b 0xe624e3c6491222 0xe224e7c3b904fe) (w 0x198a4e8c2250456 0x13742c149d38f46 0x1ea43cc49d588aa 0x275e24384728f33)) (q (w 0x1e524ecc9510ef1 0x7bc0e847c18f82 0x122423849db821e 0x1f44eec57d0b06) (w 0x1a243da866a93bf 0x224c11d88dc8d13 0x278e3e0878693c3 0x1e52378c7b70de1))) (q (q (w 0x1e8c33247959322 0x19344ec86209323 0x279649d87a293b3 0x1e9c335868b0f71) (w 0x279e25e84b88f4f 0x271e3188601138d 0x27a619a833b074d 0x7424f5c9b90f49)) (q (w 0x22416a49ed83e6 0x27be3d786728113 0x27c610e80090d82 0x1f6a140c27b0502) (w 0x27ce450883500f2 0x1e5a4fac5530cc5 0x1f043d147978f6e 0x9fc16a49f78caa))))) (q (q (q (q (w 0x27ee1d7866893f3 0x224fec4510069 0x10c2339c6750ce6 0x154c2e646758882) (w 0x1a4c3bc861e93ff 0x19d633a84b68ef3 0xab414b4a018976 0x281628885a29407)) (q (w 0x223a503c31306a5 0x5ec2be4a098b52 0x16942d488c09417 0x283e1bb87f0941b) (w 0x284633783130735 0x1c22509c23b05a9 0x11b431346918d22 0x27d61bb89f48e13))) (q (q (w 0x75a4e2c553138a 0x8ec2f84a1581ce 0x84c2f085d4942f 0x24ee49d87b28bab) (w 0x12ea50cc59b0ccd 0x169c45f4a1b88da 0x16a44b8846d143b 0x1344177864e943f)) (q (w 0x288e30086649443 0x20e2399c9510e65 0x11b44a8c5a90b56 0x9dc1734a2592ee) (w 0xa441714a278466 0x28ae268864e9453 0xb42516c5ab0fe1 0x16ac4194a2f80b2)))) (q (q (q (w 0x28ce18986589463 0x160a50ec5a91439 0x284a51ac17d09f2 0x2fc0e84a138cde) (w 0x1cfe39f800c946f 0x28e6285810b0a61 0x87439c87af0d81 0x28f62d588309477)) (q (w 0x211251fc17d0af9 0x1e3c3be4a418b56 0xb8a3c7c7050efb 0xb8a15ac2af056a) (w 0x9fc3104a4384c6 0x1dee3db877a948b 0x2002523c5a90d01 0x187a524c37703ee))) (q (q (w 0xb923c7c3990f1e 0x1a441ca4a4b85fe 0x25864b082d0949b 0x5dc527c5a51149) (w 0x169446e4a5182f2 0x29562d288de94a7 0x1cb239cc7af0e71 0x118438d872d8f5e)) (q (w 0x1f41fd4a578802 0x296e236858294b3 0x25ca52ec6310cd9 0x110c2174a5f817e) (w 0x1932530c5390a66 0x1ea43b64a638c62 0x93c13283668edb 0x299e21584ba94cb)))))))) (q (q (q (q (q (q (q (w 0x14cc534c5150819 0x12da4c3c48f130e 0x10942594a6b80fa 0x29be244857c94db) (w 0x14da538c17903ad 0x186432546958d2a 0x1d2a30cc2cd0bda 0x19bc3c746f18de2)) (q (w 0x1b7c3b786188f1f 0x1a4c345868d0f0e 0xd5c37786f30dea 0x8ec33783770c02) (w 0x1a2e28884fc8c33 0x188230cc2ef0c31 0x2184336468d8efa 0x19bc13f863105a2))) (q (q (w 0x1bbe03e84ba8d27 0xdaa1ffc3ff0dc5 0x1bce06086e394ca 0x3237ac11303a2) (w 0x27bc38d476f8fea 0x9438dc4010012 0x49406780cb005a 0x32016c1e50246)) (q (w 0x9fc3c7421f843e 0xa86150821c8f1f 0x172a3fac9e51445 0x1d743c8486189a2) (w 0x27be23684b293cb 0x160a532c30105c5 0x17cc2ea4a6f94de 0x29d618d836694e7)))) (q (q (q (w 0x198a53bc7b70d69 0x171a497c671125e 0x8c3e14a799266 0x29f6338856b14f7) (w 0xd4a53fc5a50b16 0x13a4189856d0de2 0x117438d46f187a2 0xcc40e04a8188ae)) (q (w 0x5ec1d34a8386a6 0x12a400a85c2950b 0x18c430e4a878986 0x2a2e22380369513) (w 0x26dc2e54a8d84e2 0xf540de49b78a4a 0x29dc3a54a8f82be 0x1d2e0af856f151e))) (q (q (w 0x137e27584df0e35 0x29de22d814b0add 0x2a461ea81490379 0x18042a9891d0cc9) (w 0x2a5621585389527 0xb9a54bc58b0add 0x1f0c3384a439486 0x15b44ca85c69533)) (q (w 0x1a1438b87309537 0x75254ec00908c6 0x2a8603c8a9f83ea 0x19223adc9e50eb5) (w 0x74a4f2c603099a 0x1e40f88aa382da 0x2a9e0b781d2954b 0x1d12550c10f1541))))) (q (q (q (q (w 0xcc41a9499d933a 0x1d0c48c85c68663 0x246626186488e87 0x1fda554c4c10b95) (w 0x1f243a24aab83c2 0x2ab629287c98ce2 0x29e2557c59b14f1 0x1edc3e14ab18b16)) (q (w 0x199c33887b58f6a 0x1c9639284008f87 0x21d2559c7b30cd1 0x7640e84ab587b2) (w 0x1efc49685c2956f 0x19243b485ea8f7f 0x1d163ae87448ed3 0x24b608083d91559))) (q (q (w 0xe6c556c6910f95 0x744418439b8ce2 0x1be638c86f89573 0x2aee33883530f96) (w 0x12ca55ec0f506ee 0x19a255fc40f097a 0xe5a3dac6710f6a 0x1d6c2e14ac18772)) (q (w 0x1922562c6491587 0x2b1e26188f70e66 0x12ca564c6f906b1 0x251c4904acb8862) (w 0x2b3e1278364959b 0x6f2568c9950b91 0x254c3384ad38202 0x2b5630085ea92a7)))) (q (q (q (w 0x2b5e3ab899f0a45 0x17d238fc71f0801 0x252c2fe4ad9885a 0x2aac418494b8bea) (w 0x212c006818f0216 0x9dc22a862a831f 0x2aae0af856e9097 0x19c2391c7230801)) (q (w 0x246c32f4adb8b62 0x2b7e0ee85c695bb 0x17223dfc7bf0ce1 0x194570c4a9002a) (w 0x2b964d585ca95c7 0x19c23a7c75d0e9d 0x4041a9475d955a 0x22145668888955b))) (q (q (w 0x2ba61e8887695cf 0xe5a575c46f0c4d 0x2ad4418475d8eba 0x2b6c49885c8956b) (w 0x29ec2b649318b16 0xf141d34a7b8ce2 0x12ea576c16d15b7 0x2f40e84aef8c4a)) (q (w 0x2bce20c88f695e3 0x17b257ac42b0a5d 0x1940df4af78466 0x1cd605b873495f3) (w 0x932192c2110649 0x834129424d841a 0x179e2f3865a84a7 0xc8a2ebc2130bad)))))) (q (q (q (q (q (w 0x83c14943238422 0xa5e10782968527 0x94214ac20f0529 0x8441904251841a) (w 0xa6610782988643 0x18fa309c5e30c25 0x83c501463f8bca 0xa1e10382868cb7)) (q (w 0x108a308c5dd0c21 0xfd4232442387e6 0x118e1fa846288cb 0xa22230c3f508c1) (w 0x82418b4289840e 0x18ee2ef863a862f 0xa12278c3f709e1 0x8141214285840e))) (q (q (w 0x90610282408487 0x107a210c3f30841 0x82c2e9441f87e6 0x20be085882e8ba7) (w 0x2a5a501c5b1151d 0xf645694a8f8b4a 0x2a761fa8a9c952f 0xa024bdc08d12f5)) (q (w 0xf645414281840e 0x26de2d389b69507 0x2ac2540c3f51501 0xfdc26f4ab18b4a) (w 0x2a6e2d28a9a89bf 0x22498c5ab1261 0x1a1400446838d06 0x19de33b80088d0b)))) (q (q (q (w 0x2233dc67b0011 0x1b0410e40098cfe 0x1b06361821c8cff 0x872361c6c50439) (w 0x1b2410e46c58d8e 0x1b1e38a83dc843b 0xf72364c71307b9 0x1c7420043dd8e22)) (q (w 0x1c4639d850c8803 0x19c2286c73d0a19 0x1f1c33847138f96 0x1c463db87108ce3) (w 0x1a72286c7a90a19 0x1c64354469d8e32 0x1ac638c86b08d53 0x1c9a38ac7af0ec1))) (q (q (w 0x1ebc36947198f5e 0x1c763d887628da7 0x19da393c7b10e5d 0x1ec436046778f62) (w 0x10063d884008d83 0x1b0a33dc7a10cf5 0x1e8438f46c38f42 0x263c280088e3f)) (q (w 0x1a0a362c7850d89 0x1d4439146838ea2 0x1b4638b86d08e47 0x1bfa36cc7170db1) (w 0x1c5c34246ff8e2e 0x1b1e38b86c68d0b 0x32106c20d0019 0x84c00642238446))))) (q (q (q (q (w 0x80e101800c8427 0x32107c20f0019 0x88400642118422 0x1c5e42a800c8443) (w 0x32397c8650019 0x21cc006473b90d6 0x1d46409800c8e7b 0x323b0c86f0019)) (q (w 0x2c118400d8faa 0x176c1fc85d28017 0x174e2f085d68463 0x273a2ebc5b5152d) (w 0x16a4543476387a6 0x1d2e2d8874a8f0b 0x1bc23d0c5b51259 0x103c25946f18b5a))) (q (q (w 0x149c0db84ac8f53 0x8c4cf81650ae2 0x1ebe54c85050ce2 0xa823d8c1551581) (w 0x182415047b78872 0x2fc37147c78c0e 0xe9c15782948f97 0x204e06187d5875a)) (q (w 0x148a42ac9530c99 0x2b2a432c663134a 0x1df4338486b88ce 0x21be44388891512) (w 0x21ce07f80f90d09 0x164453b492d8382 0x273e03284a8934b 0x73a53bc00b07f5)))) (q (q (q (w 0x18c442a4a8781ce 0x2a5e26e857c90ab 0x2b2e2918ac18286 0x2b4e4b2868f0379) (w 0x2bee030841d0955 0x1daa57ec4ef1501 0x9c291476b9372 0x3d44324aff8ada)) (q (w 0x2c063448a9890cb 0x15ac32986170ccd 0x44c1fd46179372 0x2c1631786269607) (w 0x18b4583c2b30c7d 0x39c29b4b098c4e 0x2c3607a85229617 0x182c30682a50541))) (q (q (w 0x192432686691306 0x25b2587c7870f66 0xddc432496d8612 0x1e9e3d3866290cb) (w 0x1e0e31d87230f05 0x18bc3844b118552 0x2c56236857e9627 0x174449089bd1511)) (q (w 0x2c5e0bd857e937b 0x259e292805912cd 0x2c6629980bb07f5 0xa823dac6310f69) (w 0xfea58dc6390c6e 0x254c3244b1d82f2 0x2c863188648963f 0x2c8e342872b0841))))))) (q (q (q (q (q (q (w 0x14ca592c46d1611 0x16442b64b2789ba 0x3143e54b298296 0x2cae0a1832c8f97) (w 0x29da596c7290845 0x116c53e4a779106 0x2cbe00d842294fb 0x17fc598c2330bed)) (q (w 0x2cd626187be9667 0x14ca59bc2610c21 0x1ca45974b39821e 0x16ec20084a9094a) (w 0x18bc3e14b3b8a9e 0x193c12e8660967b 0x18041184b3f8c1a 0xcac19786550cc2))) (q (q (w 0x1c8c3b28b3f043a 0x199c33586390c6e 0x26e43c6854f0a92 0x19c459a8799121e) (w 0x2d0626185051532 0x2d045a1c6310ccd 0x212454c89b90b16 0x13f25a2c88110f2)) (q (w 0x2d1e29b852f017e 0x195231dc7810c75 0x8c432a47818b9e 0x2d165a288889693) (w 0x2cbe2548b2f0949 0x2d2e23e84770949 0x129401f80170d09 0x5bc2bf4b4d8956)))) (q (q (q (w 0x2d460b7857c969f 0x2cde32f8b370cc5 0x19a25a9c3090f01 0x18e45aac64d054a) (w 0x8c432a8329043a 0x197c30587230eca 0x243c3cc892f167e 0x1e3454c89b90a0a)) (q (w 0x21e444086150ce2 0xa941df4b579092 0x24bc3348b0f065e 0x2d5c44386310c9a) (w 0x24a442488791102 0x19c43c68a991372 0x1c7c38586011112 0x165c2c9865f0c16))) (q (q (w 0x243c43c88810b36 0x1c7e44484c30a0a 0x1c7a587c17307f5 0x2c42784b5792fa) (w 0x2c625acc6550ca6 0x15e42be846b0a16 0x13e41fd4b199106 0x22225aec57916b7)) (q (w 0x11545ae4b5f8986 0x147443c88811676 0x2c6259dc5850a92 0x2cec2e8888716b6) (w 0x21fc2c285530fee 0x1e640c58b590b2e 0x26fc39c850512ca 0x147443c88810b2e))))) (q (q (q (q (w 0x14da58cc5490a9e 0x11dc30e4b3b881e 0x2c645ab44818902 0x171a38fc71f168a) (w 0x2d163358b19890a 0x21e444086151681 0x2d06444871f1092 0x26e45a08b43110d)) (q (w 0x1c7e444871f1532 0x2d0602c84550951 0x2d5e2fe84450bed 0x2b7a56bcad70b8d) (w 0x5ec40a88310b36 0xcdc1914adf82ea 0x17225acc3ad0752 0x42c1fd4b5b83ba))) (q (q (w 0x15fc06184fa96c3 0x2d96060836696c7 0x14825b3c36d125d 0x3144094b698832) (w 0xea25b5c4fb1027 0x19225b6c3c3051e 0x39c5934b6f8c6e 0x2dc626e8656964f)) (q (w 0x11542bf4b738612 0x2dde118865296eb 0x17225bcc4710afd 0x5bc40a4b7b8b36) (w 0x2d4626e8b5096fb 0x2dfe2cf859d0819 0x189c3168495160d 0x20c40c781d0960f)))) (q (q (q (w 0x19b25c0c1d910fa 0x9342fb4485890a 0xda419a83249707 0x2d040e94b8586d6) (w 0x4541fd4b418afe 0x2e2626e8578970f 0x189c316863d0525 0x145424788f88c7b)) (q (w 0x2d8e5b1857891f3 0x13e45c5c1730af9 0xea40608322971b 0x3c44db4b8f874a) (w 0x1b4c1424b9183c2 0x1e643294b938cfe 0x17fc2fa4b958a0a 0x2c1622a8b04972f))) (q (q (w 0x2bf25ccc5d50c4d 0x13a45b44afd89c6 0x2e6e0a181d096d3 0x2b123e4c7c916d1) (w 0x15e2562c4c30c62 0x10325cec4950916 0x130c5904b9f891e 0x1ea622a87a89643)) (q (w 0x2e8603c81f103a5 0x1d2429087a90ad5 0x10245b147a99346 0x2ae25d1cb25160e) (w 0x15b407381b10286 0x7643a2874f0a46 0x20c45be8b809573 0x17d25bec1e103ce)))))) (q (q (q (q (q (w 0x63c0ea4b818856 0x7ac41887d700f2 0x74a5d2c1d903c2 0x11452b4ba780f2) (w 0x2ea6287894894af 0x2ae64b28ab914f1 0x2ae25d5c46716c5 0xacc1494ab989d2)) (q (w 0x2e1e5c38830975b 0x118a373c6c10dcd 0x2c325d7c9bf0e5a 0x13dc1fd4b0d8a86) (w 0x2eaa5d8cb630af2 0x7a42e44bab8812 0x51c4964bb389a2 0x2dfc4188815037e))) (q (q (w 0x1f5c3928bb100f2 0x14f42e484d10992 0x29e44ac87530a7e 0x220444187131252) (w 0x16443e884910f2 0x2ed638f887b096e 0x19325d1c46d1745 0x2dfc2bf4bb78eb6)) (q (w 0x2eee18686549773 0x14e407381c1170d 0x25643a4856b09ba 0x2e942e3875f0ea6) (w 0x11a402c850b0fee 0x10ac19984b908aa 0x14ec38f887b1106 0x148400f8420970f)))) (q (q (q (w 0x2fc29b4ba58a46 0x2ef657a842b07f6 0x2ea20c7c18f0a6d 0x2e1c5de4ba98a2a) (w 0xfea5c3c71f10f6 0x10ac57a8b4709ea 0x13d429d87be89eb 0x2e1c25e871f10f6)) (q (w 0x2d843fb44f590fe 0x2d1e29d85530a6e 0x9642f74b618f7e 0x2d1c197840f1636) (w 0x1984333854f0a92 0x21e44408ae70cd6 0x222444286011092 0x1db449487b30f46))) (q (q (w 0x2d8227ac4f50a0a 0x11b419984bd0856 0x2b9e38f887b09ea 0xacc1498a3507f5) (w 0x175423686270c5a 0x1c7c43d84f515ce 0x20540ee8bb48567 0x2ec403c8b7f1062)) (q (w 0x220c3df84d10fae 0x13d638f887b096e 0x25242bf80c307f5 0x13d44444ae788da) (w 0x21fc23684b3084e 0x21f438f887b1572 0x13d425e87be89eb 0x2ae45d1887e89eb))))) (q (q (q (q (w 0x21f44be84f50baa 0xace38f887b0566 0x93427981171529 0x113c233840d07f6) (w 0x9a44418bbd0666 0x2ae6257857889eb 0x2d0a4a5c44f1295 0x22245a3c9290f66)) (q (w 0x246c2e34b61910e 0xace1598b609237 0x12cc233850b031d 0x14745be87f71106) (w 0x2d862008728831f 0x8de30482370bd9 0x1ea25bec1010381 0x6c21047a989d2))) (q (q (w 0x12262448a68970f 0x242a5d8c0c10af9 0x11a4259490b88d2 0x100c204855a976b) (w 0x2efe0f988148ab7 0xc5a5e0c96907f5 0x1d6c2e546eb8dd6 0x13d425e8bc38c92)) (q (w 0x10ac5c085fd0bfe 0x187c4f28a5689eb 0x19c4437877b0f1a 0x21e444085d11532) (w 0x221c44486310e3e 0x14945c3884e90df 0x6fa52bc505133e 0xa0c0ad8621007e)))) (q (q (q (w 0x1c644398a56970f 0x16ec2668725137e 0x172a439c5970b26 0x12f448e4a578a82) (w 0x11b45ae491d8cbe 0x162c43f858516bb 0x2f1638f887b0566 0x21bc31884f51109)) (q (w 0x21ec5e288870ba6 0x21fc2cb85930e3e 0x13d644482b30b16 0x2d744378bbd1109) (w 0x164c2c284f50a76 0xacc2c5887f0b2e 0x2a5a27ac71f10f6 0x108443b852115be))) (q (q (w 0x26fc0008b870e32 0x22042e584cd10e6 0x164c2c2884910f2 0xacc2c5887f0b2e) (w 0x24a43a986310e3e 0x1dec4b287450d1e 0x221c437897d1532 0x222427a887d15ce)) (q (w 0x164c2c2871f10f6 0xacc2c5887f0b2e 0x1374587857c8843 0x1d4c2a0886090e7) (w 0x148a54bc8891252 0x1d1403c81f1150e 0x21ec54b89650fae 0x21f443f816f0e3e))))))))) (q (q (q (q (q (q (q (q (w 0x5bc2be84dd09ea 0x1084418887f0b0a 0xacc2c5859b102a 0x2bd2210c4f512fa) (w 0x13d62158537017e 0x2a1e06180bb1529 0x172a4a5c94b0be9 0x1d143ce4a9795ba)) (q (w 0x2b7e3ad864e95bb 0x14820c7c42b031d 0x17fc2fa840f10e6 0x24a43a287870c92) (w 0x222443e863112ca 0x10842df85bd031e 0x2b9c443859b102a 0xacc2c5887f0b0a))) (q (q (w 0x22120c7c71f10f6 0x174c0c7886f90de 0x165c2c9858515ce 0x21ec159858b10fe) (w 0x2e24290418f8e3e 0x2e0420784af10fa 0x1e1c32485ff0bea 0x18c44b289290e8a)) (q (w 0x222457388870ba6 0x10842df85bd0b0a 0x21ec159858b10fe 0x2b9c437818f0e3e) (w 0x164c2c2871f10f6 0xacc2c5887f0b2e 0xace2748522831f 0x193a210c4e90a41)))) (q (q (q (w 0x44c0e8471f8c02 0x21ce274886490df 0xe623bfc18b0efd 0x7fc40a4b0f8d22) (w 0x166c24285c696bb 0x2e1e561864e890b 0x2e262688bb710c1 0x2d125dbc59b1689)) (q (w 0xc5a5dec59b03d2 0x194c32a84e70686 0x19fc3b386e90462 0x170a273cb1b0d0e) (w 0x1e40ea46458c8a 0x2f162cd87a68dd3 0x5d42be8b73074d 0x2f1e43783fa96e7))) (q (q (w 0x139a5e4c48d00a9 0xeec1dc860d0c16 0x198c32f8921077a 0x1f043358b430cce) (w 0x243c3aa89b90ea6 0xca45a444e78eae 0x18c44df8b1b0e2a 0x19a42c985970c16)) (q (w 0x19ac331865f1242 0x1d544dc87530f82 0x19925e5c757121e 0x15b25e6c60d06f6) (w 0x2fc1064bcf82aa 0x18042fd889897a3 0x1d643c6864f0bfe 0x22442d389b30b96))))) (q (q (q (q (w 0x117426f852297a7 0x11542c1889308ae 0x12ac25484110836 0x172c3a980131346) (w 0x263a5eac895109a 0x18ac44d4bd782d6 0x224a5ecc62f0c62 0x41c4c74bdb8afa)) (q (w 0x7bc5eb81d117bb 0x2f86177889c97bf 0x205a5e9cbd31139 0x226a5efc7f917be) (w 0x190c3334be38522 0xe4200808f0b26 0x106c33b865f08b2 0x243c25584a90822))) (q (q (w 0x1d5c34e80131372 0x21843af87530eaa 0x169c44a884d111a 0x1fe201cc0a70986) (w 0xe40ec81eb01a2 0x21c04182c307ba 0x14744d98059035e 0xe61c5849b113a)) (q (w 0x2bb45ea81e7102d 0x39c05f80bd0ff2 0x1f640fc81d101a2 0x26cc02c81770072) (w 0x227426185a70a3a 0x2f5201cc98f0716 0x41c05f87f903d6 0x3462d381d101ce)))) (q (q (q (w 0x7a41eec4e91535 0x5e440b88930b36 0x2ef222cc14302d6 0x7cc40b8bd58772) (w 0x1dc3ec845901a2 0x222c1e98875131e 0x14744d980590072 0xe644e84c30b4e)) (q (w 0x1d4c2cd896f17bd 0x14744d98929166a 0x34601c85a7113a 0x16142c58b411125) (w 0x2f5c3388b3502ca 0x130c2d3851d1366 0x1f640fc8039113a 0x166c3df40d181a2))) (q (q (w 0x14744d980d1102e 0xe444e84c30b4e 0x166c27389288073 0x7cc43088170ea6) (w 0x2254426888d03b2 0x169c44e851d1366 0xe444780790fb2 0x2f4c11982ce81a3)) (q (w 0x2f6420789a704ee 0x25bc5c489b70ebe 0x39c08387f903d6 0x13442d3851d1366) (w 0x222a3dfcbe1113a 0xb3c1e98277075a 0x1d4c11989a71252 0x7ac4b78bd30ebe)))))) (q (q (q (q (q (w 0x2f43df87f90962 0x34422c81d1020e 0x263c3ec84d117c2 0xe4447898d00f2) (w 0x227428e89b300b2 0xc28640398b4e 0x18c421f8a9d175e 0x11ec44e8b890c9e)) (q (w 0xccc25e808f0122 0x1e342b584550086 0x1d643ab869d0e92 0x2a6c2e3875f0ea6) (w 0x137427c88930b16 0x2254426888d152a 0x1c7a001c49b014e 0x134443087590f1a))) (q (q (w 0x21c04180031132 0x224408a8be10586 0xe44e80590072 0x7a40e8816b102d) (w 0x12c42c1408f83b2 0x5e4068c4f90a72 0x23c00185a51126 0x45416180870106)) (q (w 0x29e2001c0391122 0x205c445859b07a6 0x7e40e8816b02ee 0x130c4d585c2859f) (w 0x14e444e859b081e 0x7440b580c3102e 0x223c50482cf03b2 0x16400187d900f2)))) (q (q (q (w 0xe01c8891022a 0x1fe2167c32f0439 0x7440fb84598aa6 0xc29d85330186) (w 0xe01c8891022a 0x263a23dc10f0ff1 0x7a440b40038006 0x163420789ae8a1b)) (q (w 0x30c40b88930a72 0x16a402c816b02f2 0x454047898d098a 0x1dc3ec80391122) (w 0x1efe0018875131e 0x14e429d840f15c9 0xeb24d5c5a90a66 0x226c44589af8522))) (q (q (w 0x12a42b6845b02aa 0x17243a980130e92 0x205a5a0c5a90b1a 0x13e44498b4103e6) (w 0x23c4d584dd018a 0x263403b87d9098a 0x4543df81d100b2 0x22440018875131e)) (q (w 0x154c55840038072 0x205c0b788928073 0x1efe2738010811f 0x11ee4d9855308f5) (w 0x263a4c6c30105c9 0xee43364b418176 0x15de2bb84ba97a7 0x2f663188be317b1))))) (q (q (q (q (w 0x1f645a081f903a9 0x162c0474bdf8006 0x183458d408f8b36 0x5e44c74be18c16) (w 0x2f961dc866a97c7 0x222c5f3c177131d 0x17243aa89b917ca 0x23c5ef889d09a2)) (q (w 0x23c5eb8816811f 0x16945f18892811f 0x2f5c286408f811e 0x222a047cbdf011e) (w 0xf9c05e83a717aa 0x7cc40b81f90fb2 0x23c0eb847b03a6 0x263a23dc98f0006))) (q (q (w 0x11ec2d38891022a 0x23e001808f03ae 0x1a1223dc55314f1 0x19aa286c15702b6) (w 0xa445324bdf875e 0x5640ae868294cb 0x2fa6234890c97c7 0xeb25f5c17b0b05)) (q (w 0x263a5f6c3a9066e 0xea25f7c8970016 0x163454d4bf182ea 0x2fd62e78b9697e7) (w 0xb9a5fbc2910751 0x20ca521ca4304a2 0x2fee0f18bf9811e 0xa621084e90051)))) (q (q (q (w 0xb9a5fec03f1539 0x15e232dc2e50cb6 0x17da5ffc57f0186 0x243c32f4c01848e) (w 0x301603e84b89807 0x18b4314848b08dd 0x157c2028560980f 0x15860f088328abf)) (q (w 0x30261e683cb17dd 0x24de33289370bdd 0x302e0d480b50359 0x2fba606c24705c1) (w 0xe92607c3c30782 0x2992608c3a90182 0x2cfc5e54a6580f6 0x195418483a5075e))) (q (q (w 0x2254426888d0b9e 0x1d5c48787530f82 0x20ca609c9930f22 0x11b40bd888f139e) (w 0x19bc0a18a8f1126 0x273e3a4801308aa 0x166c4498175102d 0x273c3a985c90b16)) (q (w 0xaec02a49cf8cde 0xaca60ac1a5034e 0x17162e287531346 0x305e1c2838717dd) (w 0x30660a585b1037d 0x196260dc4270819 0x174c2fe4c1d8f82 0x1a94543873e983f))))))) (q (q (q (q (q (q (w 0x7a44074c2192a2 0x14e44c38ab89847 0x2ae605d873e930f 0x13cc4c38c258b06) (w 0x1a944a88977081a 0x2ae42be4c278e6e 0x309c257852f11f2 0x10342798951130e)) (q (w 0x13544bb86a50e6e 0x15ea257c95109a6 0x30944bb44d39572 0x1da2279c6a50a66) (w 0x18042e889390b72 0x13cc28a85788b73 0x13ce39b8977081a 0x1e3a2bcc57912ed))) (q (q (w 0x5f441a86db0772 0x1da630a814312ee 0xee43b1893b14b9 0x18c43b4873e8ec7) (w 0x175458347698d66 0x203c2c187691482 0x243451e857916fe 0xccc4bb873709e6)) (q (w 0x1a944a884af108e 0x12bc4a886a514da 0x1cfc352897709f2 0x103428a857c895f) (w 0x15e64cc8a2289e7 0x1da635281170e7d 0x1aca3c7c6310b71 0x1a94207842b0b72)))) (q (q (q (w 0x2904423863112a2 0x26f22dcc4af144a 0x1cfc27c852f0a76 0x29044bb84550d4a) (w 0x16e442384af144a 0x24e62e9894a921b 0x1a9439b873f09ea 0x2434359493b92a2)) (q (w 0x12bc51285b91276 0x16e626889c6895f 0x211a269c4d312ed 0x1da451883770b72) (w 0x14ec52084af0fa2 0x14bc2858a2d0a72 0x134a2dcc7370d4a 0x16e423384b311f2))) (q (q (w 0x1a9439b852f0a72 0x2972269c97712a2 0x136a2dcc4d1139a 0x1e3c42346b3891e) (w 0x134e269840f1482 0x19223b4c3130ca9 0x1e3e300865313c6 0x1e3a486c59b0b71)) (q (w 0x1b6c42384d10c62 0x1f4452084d309ba 0x13e439f44af895e 0x1b6e4bb86a509a7) (w 0x25244f788f90a5d 0x10345ce8b988f1f 0x1cfc05d85330a2a 0x25242c1878f084a))))) (q (q (q (q (w 0x1cdc2578a250db6 0x17a44bb89510d4a 0x1cdc5128938895f 0x254425788430856) (w 0x2f4429b46db8d4a 0x17f436d852f8a5e 0x12bc421842b0ba6 0x1b6e4a88a250d4a)) (q (w 0x23e439f84f90af5 0xccc4bb87370a5e 0x30844a886a50856 0x1b6e25788430db6) (w 0x17f42e984d30f1d 0x254421587370db6 0x1a944bb84af1086 0x2f410844af8b56))) (q (q (w 0x16ae4d382d089a7 0xffc16946a584ee 0x9fc4b043ff8cde 0x45453846db94c6) (w 0x1cfe1f782e48e6f 0x2e7a3c7c3ef05c5 0x24e62c1857f0a22 0x89414b493b8882)) (q (w 0x196c521825112a3 0x25de4eb84b892c3 0x10242b149878dde 0x271e34a84b89333) (w 0x19a24e6c1f70ac5 0x1cdc52349d78c6a 0x3a512ca0d095e 0x12bc5238a2d822a)))) (q (q (q (w 0x2982518ca1d141a 0x1cfc5184a3d89f2 0x29061f78a308e7f 0x1734536c4d11195) (w 0x9dc1ca87071326 0xee42cd8a4105c2 0x14cc29d81f3103a 0x72452387df09f2)) (q (w 0x19bc189873f00ee 0x169c2d488bf095e 0x1c1e51881d9141a 0x14cc537844309e5) (w 0x45439fc4f90a72 0x22840bd86811483 0x22fc46284af0e0e 0x1c1e50685a70b52))) (q (q (w 0x28342578179148d 0x13ce53784f294e3 0x23142578a410419 0x28342d385a9117e) (w 0x1422383ca710e0e 0x28344628a710e7e 0x12bc3838a090232 0x1c1e2d385a9117e)) (q (w 0x262a39fc24b06d1 0x169c504c1190226 0x1c1c03e8a4183ae 0x13444e24a71895e) (w 0x207c3f0859b11ae 0x74c0ec81f303f2 0x41c4008a711122 0x1c1c03e81d71316)))))) (q (q (q (q (q (w 0xb9a538c5a7095e 0x1cdc55cc20f041a 0x12bc383807d14e2 0x29c40bc8ab894e3) (w 0x29c6257870700fa 0x1c1c03e878f03a9 0x26241b3478f895e 0xddc3fa8a109733)) (q (w 0x11a4285880311c2 0x9dc5cc889312c2 0x249445281430f1e 0x14ec5438a530182) (w 0x236c39080c30a66 0x12bc383807d03ae 0x169c2d28a71119a 0x2384300864888d3))) (q (q (w 0x189c382862f0f1a 0x22940a185d51422 0x224c4b084bd124a 0x10ac535892500fa) (w 0x1e3c13b8b990dde 0x1f40eb87210182 0x11a4377897f119a 0x169453885a7095e)) (q (w 0x45439044698e0e 0x29c446684690e0f 0x11a625785a70b4a 0x1c1c0e88a8701a5) (w 0x1e3e4b88a0d095e 0x17d42fe82690499 0x25fe18983508feb 0x4640e886f301a5)))) (q (q (q (w 0x1e3c4b88469095e 0xbbc30083fe8de7 0x21fc11d88e109a2 0x12bc02c80790fc6) (w 0x1e3c5298469141a 0x15e21ffc6f31126 0x19bc47083770aa6 0x39c08788030af3)) (q (w 0x224c11d83ff03aa 0x21fc3c78a530de6 0x16944b88469095e 0x18b45d6862687ff) (w 0x1e3e08a81d08de7 0xd4a508c44f0bf5 0x24ae1bb89f51256 0x13443f04a718cde))) (q (q (w 0x25cc46b8585138a 0x85a4b9c115017e 0x2d64538ca710626 0x23c07385a712e6) (w 0xffc51880790396 0x83c0f58973895e 0x12bc5188079001a 0x25cc3ea82989733)) (q (w 0x1f842c181eb08da 0x11a45cc8115017e 0x72c26980790b4e 0xa662578a3107fe) (w 0x20044b9c1150edd 0x46443782a69733 0x17f20e5c4af0396 0x72c14c4b9d8856))))) (q (q (q (q (w 0x72c2418b988397 0x272a0e5c4af0b4e 0xc4c1dc82998b36 0x5bc10b87510907) (w 0x263c429814302f6 0x142425783ff0cde 0xffc00781cb0ede 0xffa429c1cb095e)) (q (w 0x3e0e584af001e 0xc1c4e5c38907e1 0x14240bd816f079e 0x87c110822303a2) (w 0x72c429811f001e 0x11a42578a3100f2 0x754257400f87fe 0x24ec25b41cb801e))) (q (q (w 0x5ec53848538976 0x2e64073898f03a6 0xa9c08c85a7021e 0x3c1ff84af0396) (w 0x72c0bc81d28397 0x3e1ff84af001e 0x18b20e5c42b0fe9 0x17441ffc76108da)) (q (w 0xe5c38289430be2 0xc4c109866f0772 0x15dc29c47058476 0x10ac382873a8aef) (w 0x14244c78577081e 0x2c743a88217041e 0x50c0bd816f02f2 0x99419283668aef)))) (q (q (q (w 0x1c165c2824f044e 0x3c0e2857701a5 0x120a49dc4af08d2 0x208444981430cde) (w 0x5ac06086e30b4a 0x15dc49d8a8714a2 0x3c25781c508d2 0x298c3ad85cc8907)) (q (w 0x173618986568aef 0x115449dc62f0c55 0x200c11d85789463 0x39c2d2846910fe) (w 0x12bc24181d7021e 0xfcc5b0841e8af3 0x12dc21286b294a3 0x32538c57f0976))) (q (q (w 0xfec3b787610c32 0x11a40fc8a7108da 0x43c08a80e7001e 0x15e4257848303ae) (w 0x12bc2418981011e 0x18664d382cc8af3 0x200a538c5a50fc5 0x169443f4b1d8b4a)) (q (w 0x178c5c088e496c3 0x84c3fa4b858bc2 0x11a44c0873b0856 0x120c25785790e6e) (w 0x12bc08a80d28907 0x169444949818906 0x2d862348b609733 0x12e44c086951529)))))))) (q (q (q (q (q (q (q (w 0x120c529842b14ce 0x2a52241c579170a 0x15e62158a67138e 0x14a62878529129d) (w 0x27c234ac5a511c1 0x1a524c0c3f90bb6 0x1cdc39e49c78906 0x120e2578483138e)) (q (w 0x14da4e3c5a91189 0x8c2222c44f088a 0x1754379444f8476 0x299e1dc882a93e3) (w 0x1962241c4831449 0x1dec3cb862313aa 0x27562e88a130dba 0x2984509c4f9148d))) (q (q (w 0x120c00784af0392 0x2c1c2bf4a25941a 0x2e7e15e863e948f 0x275259dc53b1675) (w 0x10a427949d584fe 0x2732279c5390a66 0x284c2794445888a 0x289450681c7138e)) (q (w 0x3c25784830392 0xffc18989d4938f 0x72c1d6873b042e 0x84c1078a59131e) (w 0x11a406885090422 0x3c0e481c700b2 0xffe2578483138e 0x27365b082ef0d29)))) (q (q (q (w 0xddc2f78b3b0cc9 0x7dc58e86950c02 0x1db4487800f0392 0x29c44e682d30dbe) (w 0x8ec25789c700f2 0x120c02c866f16c2 0x12c4379469587fe 0xc7c06285d50a72)) (q (w 0x294c34a80030dc6 0x271c00781c908d2 0x120c1ff80d3095e 0x17ec28784448dbf) (w 0x1b7c2158a9509ea 0x271c00784af0392 0x34e1ff848301a6 0xda2222c42b183d))) (q (q (w 0x294c34a800307da 0x7241ff80d3088a 0x12bc24189c7001e 0x1e44e68a708007) (w 0x34e4e384af0906 0x293c1ffc3e7074d 0x1fd42e786590626 0x10ac0e384690682)) (q (w 0x83454a80c509ba 0x3c25781c9138e 0x34c16986dd0f2e 0x19bc5b080030466) (w 0xd9a069c48300b2 0x34c5cc844587da 0xc1068a95018a 0x120c4e3800f0392))))) (q (q (q (q (w 0x1bcc52a40d3895e 0x294c11985f10ba2 0x12c420785d5063e 0x94c37180c50a72) (w 0xc106846901a6 0x271c00784af0392 0x273416940d38906 0x29c40698773134e)) (q (w 0x1e402c866f16c2 0x120c4e380030466 0xc10680d1095e 0x120c0e381c9138e) (w 0x2452001c00f095e 0x1d7a069c00308d2 0x12444ff862b0d4a 0x287c25b88fb09b6))) (q (q (w 0xee42cd869311aa 0x7cc0fb881f1002 0x3c0ec84af0cde 0x21c2d38003143a) (w 0x94e26880d305de 0x120e0bc80bf03ad 0x94e00182530f89 0x9dc349c4d30759)) (q (w 0x298c3c989a705a2 0x262a34ac46d11aa 0x19bc34a85830906 0x5ec0eb80d3143a) (w 0x1a560018971095e 0x1a962bf851109f5 0xbbc2d3869504a5 0x1112129c4d101a6)))) (q (q (q (w 0x228a222c583018a 0x8cc13f836b063e 0x298a34ac2d305a2 0x1a5436ec9170f0e) (w 0x19bc222846d11aa 0x11160e481c705de 0x235426882ef0db9 0x12c42fe46958b4e)) (q (w 0x3142e985830dbb 0x8ec13b88d3075a 0x1a5416982d10466 0x1a5617785a70cde) (w 0x287c2c180c507fd 0x111444881c70d2a 0x34c2688253054e 0x12bc0078a1d12e2))) (q (q (w 0x24ea1ffc0030b4e 0x1e34168864d04ee 0x19643cf879b134e 0x160c2e784dd0626) (w 0x11a43378a1f0de6 0xc3e280d312e2 0x11a436d88d488d3 0x111444883ff0f8a)) (q (w 0x134412981c7054e 0x3c257866f05de 0x34c0018971143a 0x287c42942538b4e) (w 0xffe0fc87e0854f 0xc00784af04a6 0xbbc1ff42538b4e 0x94c02c8a4087ff)))))) (q (q (q (q (q (w 0x154c2bb4445895e 0x120c08e44698b0a 0x76422284690afa 0x7dc40083ff12e2) (w 0x3c0fc87e109a2 0x75c06980030b4e 0x3e257825300b2 0x287400782a711a9)) (q (w 0xc2d388d112e2 0x262a007c25300b2 0x169c4b8800f02f2 0x160a007c003095e) (w 0x18f459240d38d4a 0xa9e13b8a2e84a7 0xda41ffc4d306c9 0x11a64f58668888b))) (q (q (w 0x3c00185a711ad 0x3e11982cc8007 0xf4418583b30729 0x12be2138a108617) (w 0x15de33b86cd0485 0x64e0a780cb0325 0x18b231ec5d10ca9 0x1f4234ac6290916)) (q (w 0x1f7a352c06700e2 0x1a96352883900c6 0x1f7a36fc4190955 0x130c5e147738986) (w 0xf6c1eb88328f27 0x1f16038884e8f37 0x207248ac1010a45 0x245e45088390292)))) (q (q (q (w 0x22bc42381491055 0x25c62cd85c69277 0x12a24e3c1011505 0x2e7c1d449cd8986) (w 0x1c4a4eac6950c52 0x2b442b749eb949a 0x1b5a4ffc66f0b1a 0xeb2142c2850d06)) (q (w 0xf4410b4a0d82f6 0xf444494a11931e 0x1a5c4194a13914a 0x28760bc89c08d2f) (w 0xb8250fc3d715d1 0x28be1078a25841a 0x222a520c5411535 0x85a526c3d907aa))) (q (q (w 0x8441d24a4f8016 0x1e6c55a4a53841e 0x29c619183a294ab 0x294a541c20f0751) (w 0x15042734a539386 0x7a44d585c91146 0x1f6c2c588190986 0x284c0b580c31142)) (q (w 0x74402c807d00ee 0x85c0838969143a 0x229c42888af143e 0x23c1e88a53113e) (w 0x293434b4a538cde 0x2a6e6088a24949b 0x2a6a55ac00b145d 0x210455a8ad18516))))) (q (q (q (q (w 0xf645688c1695d3 0x294c52a8a4d15d2 0xe1c1f583e107da 0x20ea529c383070a) (w 0x2b4629d85410a66 0x12a22bac5750d15 0x131c22d8a630e66 0x2104005867c8d17)) (q (w 0x2c762ea86288e67 0x19824fbc9f70cc1 0x19bc3454b3b88d2 0x18c43008b3a8d17) (w 0x2d863ca866a9677 0x5dc0eb4b998caa 0x27fa5d6c107173f 0x198a5e1c45b098a))) (q (q (w 0x1f4127491b9236 0x2b82610c1d5183f 0x2b8633784c508b6 0x21ba612cb570859) (w 0xe92613c36b0182 0x994170433b8676 0x13a4520426b84d6 0x226413985f89483)) (q (w 0xb7420c85d317de 0xeb444882910516 0x11542c180c509f2 0x19bc25584a9081e) (w 0xcea614c9e900b2 0x1314536433b866a 0x20645e188a494db 0x5e445688a10fb6)))) (q (q (q (w 0x2492615c14302ee 0x1a043a882171786 0x50c615800d0ec2 0x262608c89889857) (w 0x19bc43087730b95 0x298412580828ee7 0x307e54a8c1e985b 0x12ac617c4c3115d)) (q (w 0x16342e387530026 0x19bc40c88a513e6 0x2d7c2554c3180b2 0x16342e387530026) (w 0xf4c43f881510f6 0x2d7e02c866f1862 0x30c640a81e70fed 0x30ce3fd81e71031))) (q (q (w 0x14ec5af8c3107a6 0x5e40b581af010e 0x30b4529840f0a66 0x99460f8a610496) (w 0x14e4060836b1312 0x262608c85090186 0x200a5afc5530fdd 0x29ac5304c1f8aa6)) (q (w 0x122616c1190496 0x2b924c4c9890232 0xc92572c66f098a 0x13445494c35818a) (w 0x2fba61bc1eb1527 0x206261cc21707a2 0xf444544c3b8b1a 0x23a61ec00b17de))))))) (q (q (q (q (q (q (w 0xb261fc98907a2 0x243c4fa40f381e6 0x22bc4b78c418eae 0x294c3fd866f0aa6) (w 0x310e4c48c3f1116 0x1e3a622c45b0949 0x45410b4c4782d6 0x1f6c0fc807703aa)) (q (w 0x30fc4458a1f1886 0x83c17149899312 0x75408a800d0602 0x1e3e0bb878e987f) (w 0x30fc621c0770019 0x30fe1f689890f1e 0x83c27c89df0e6d 0x14224efc29102f6))) (q (q (w 0x1e3c1074c498232 0x2ae2625c98907da 0x30aa626c9890f1e 0x5b43a881e5180e) (w 0x30fc043838b02f6 0x294c3b782131896 0x26243c78c4d00fa 0x30ac34981d09857)) (q (w 0x29c2349c9891896 0xb8c0e383a3066a 0x1a4c1f483df1892 0x30421f4c9891896) (w 0x26243498c4b07be 0x71c1d443df87d2 0x134c04181d687d3 0x21fc1eb88928d27)))) (q (q (q (w 0xfec1eb898e94e3 0x162c2cd88209857 0x246e337891a987f 0x31246154c4b8aa6) (w 0x26241f6878f07be 0x151c33788729313 0x2bfe3378afe90e7 0x313644883d710f9)) (q (w 0xe9a627c3d7011d 0x10644474c5189a6 0x1d0e3a182b298a7 0x315633787f70a86) (w 0x15a62bc5d11131 0x26e04d80a30926 0x30aa62cc4e917e5 0x151c3d34c5b82ee))) (q (q (w 0x1fdc2c287a786ee 0x30ac05f8107147e 0xebc43a8a5503a2 0x317e3378ad698bb) (w 0x318652a878f1855 0x31846268c4f18b9 0x317652a81d118a2 0x20542c88c3118a9)) (q (w 0x29c4576808f07ae 0x39c3c78c4d18ba 0x2954615810709a6 0x1f62538ca5503a2) (w 0x29c2576c7d707ae 0x2e22538ca5518b6 0x115c26f4c2b8c62 0x139c2e1445788ba))))) (q (q (q (q (w 0x18a42a48c1289bf 0x226c5f0862f0522 0x1e34531864f0c9a 0xc9c26885c90eb2) (w 0x30c62ff85f69827 0x2b4435c88430cbe 0x171a568c5cf0172 0xbc29d87d103d2)) (q (w 0x19bc56881370276 0xaca568c59b14a6 0x160c41d883d0a82 0x2b4407380bf0216) (w 0x243c310861f08aa 0x1ee44d189b51326 0x18c452e87b30f7a 0x25ac107839f108a))) (q (q (w 0x19bc1c582e104ee 0x25ae2cd83af0586 0x29743d986b90ef1 0x26bc13b88450c62) (w 0x2ec05e8ad1875a 0x211c2cd821f1086 0x1cd405a8ad098ab 0x4fc09b851901c6)) (q (w 0x91c133884318aa 0x211c399859b12d6 0xfc41d783c30782 0x38e529880f14e2) (w 0x19345f0854909cd 0x17243ac878d0c9e 0xc9c2cd81e909a2 0xbe442387d10e66)))) (q (q (q (w 0x38c17482fd0602 0x20dc41f880f0fe2 0x38e538866f105a 0xbe43ec8c1317dd) (w 0x19bc17482fd0602 0x146644a884d111a 0x1f624b5c62f1639 0x2464268888f14ca)) (q (w 0x19b43dd878d0c92 0x303444c860112d6 0xebc538889d0522 0x28a4b5c3f1181e) (w 0x223c3ec807b005e 0x172425e84c309a2 0x226c52e87bd1326 0xfc41d78c0f12d6))) (q (q (w 0x22740ee859b0a32 0xf6440b87f914a6 0x38e538866f01c6 0x7324b5cab914e1) (w 0x25ac0e6c177020e 0x2b4610883ac94cb 0x87c55a4b1d85b2 0x2c741f883c30782)) (q (w 0x1d8262ac8671827 0xe7c60381e91786 0x50c340821307e2 0x301c345876098b7) (w 0x316c17482d90e7a 0x1a0462a817b124a 0x294c62187510426 0x270c538807d00b2)))))) (q (q (q (q (w 0x16e44054a6594ca 0x15042cd81e9135e 0xebc0e8880d017a 0x1e3c400817707e2) (w 0xf0418e83a298ab 0xb6417c82fd0016 0x31541f083a68747 0x1f3440381770746)) (q (w 0x134c0e843a380ee 0x29c43b781770746 0xe8e0718a650fde 0x25a40718a650edd) (w 0xe9a071c0e30746 0xf143b783a395e2 0x1fe41ec87f102da 0x31564e18a6581c6))) (q (q (w 0x315458e83c507e1 0x294c0718a7102da 0xf6433e4c5594ca 0xf645f74c5b931e) (w 0x304462d4c5d8e66 0xf141f882d918c3 0x294c0718a7118aa 0x125c02a4c5594ca)) (q (w 0x316a24bc1a3034e 0xbe417e8c5d063a 0x29c452983c507e2 0x316a532c0e314ca) (w 0xf1453283a702e2 0x38c62a8aa301c6 0x299658e83f081c7 0x29944c4811d03a1)))) (q (q (q (w 0x29c40b683c503a6 0x301a532c0e3023e 0xf7c6094aa38522 0x29c443381d1023a) (w 0x2c760e980e3023e 0x2ae2609c2910c59 0xa441098c0714b2 0x5ec53887610586)) (q (w 0x79c5e14c07963a 0x116c26389d89787 0x315607a89b693b3 0x1f46218bc30d01) (w 0x25ac0bd87210286 0x299458e8c070ea2 0x2b624b5c0e314e2 0x74a532c4070bc6))) (q (w 0x277256cc96b02ee 0x18bc4d64a37946e 0xe8e0bb83a2963b 0x7ac57087a711a9) (w 0x116c2a187848f4f 0x1e9c3f587ed0fc2 0xf0b 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,95),(4,14794586003383372562438),(5,1026919682631073939),(6,9799073808),(7,11142585555746422120490),(8,1585317652208418848),(9,3383631),(10,2892111),(17,3416411),(19,2842967),(20,28413151371729298604474394),(22,3122240455364105195389349438561857214248787978),(28,50031940075545),(35,968388282987126926),(36,101715497140374),(38,2744607),(68,11474154062865580212238),(70,102266259619903),(71,12215115830),(77,53199082463666751791022216),(100,13023680565607273906190),(104,66196621656182437750923407),(105,986405979695562898),(106,11584834534455804092442),(113,842273196614344728),(121,25577393810342749760629556947743772732714110763015),(178,3481935),(197,3514703),(199,95663820357678),(200,7822270766548872503442),(201,703177750965524787600633831443),(204,1040432130981970062),(220,1035947767908458579),(221,1612350795918393382),(229,8523413693780991590574),(230,6899802946929194852494),(257,1196067),(262,1368210),(263,1400978),(264,1466514),(265,1859730),(267,12483444794),(268,3481903),(269,3416379),(270,14905419600110310195234),(271,1384594),(272,1417362),(273,1482898),(280,194620672491619),(283,1612345298024587305),(288,10847144907794660253702),(289,10847144912192706764806),(294,100067236446375),(295,126455515512999),(296,126456052383911),(297,71032730817082912136446126),(309,101716571013289),(320,2170465435547780508135207559380998),(322,1338782648789837784812605715595270),(323,10994736874783114616842),(324,10994736881380184383498),(329,102266259734699),(330,128654538801323),(331,128655344107691),(332,2287666513556575330330),(336,2028448957264014187371642338213922),(339,11142603614676092059695),(341,3121499),(345,12617996334815991488534),(346,103915594293390),(359,122105197404643204859756578),(389,1414162722278776874),(395,11289668611578937106450),(400,102266796671155),(401,100067639189650),(402,102266662445202),(406,103366643630131),(408,10588710352276196573206),(409,1040449725382910154),(413,102816753819818),(461,3468267141473241481242),(465,846779545021571219),(494,3394610785512998567962),(495,968375636455579711),(500,6936818038314403881103),(509,11678138414),(510,2580767),(511,101167352037527),(512,14499591248083033849922),(527,12027664488512367419398),(528,12617996334815991488582),(529,12027736550504451858438),(546,12349530278),(551,13060772240176380764199),(555,2028466291749516073564784185065478),(556,100065759404086),(560,12175256455500821782538),(561,12175328513094859710474),(562,12175328519691929477130),(564,25300926524),(573,423388946668716057),(576,1630361895557636173),(577,986404327542382734),(578,3984920106668774391837),(580,1026942225639629000),(587,56825859922511189674983568),(599,1040450824827379878),(617,1466519),(623,18777373914182837798298578834824642589),(627,7159970394764458243223854151647261),(632,12470404365078758055954),(633,69823878784448976383066262),(634,1040450275608486035),(642,28186492990),(644,12282151058),(645,1026940026482163865),(646,123615100291544634567647238),(652,3793261259558586635028678251560992),(660,8412692696942356586638),(663,118761685827751),(685,14564376781),(687,14564376728),(688,819741997224173593),(698,121510196109458),(699,2068969203979630533421375311396870),(700,8523422700980246069390),(725,15975159617400802197518),(732,34156102421724596285997073),(738,232760536037206414168525373462),(742,203415154548791),(745,1917155),(746,1884387),(747,10551929453568162258970),(755,2007252),(776,13282160193960348811304),(777,15638003880),(779,1032553831167950338314889551954),(780,15975159617400802197542),(797,14610325769466728251436),(798,203416832630834),(799,15906472108),(802,106389641581192068337434673),(813,1053944579131490446),(824,28454928446),(825,14351864145614343323654),(826,8486466158039662125198),(827,14499438098204019736582),(828,20334755902),(829,14647012050793696149510),(830,10604396574),(831,14315123789751604543522),(832,13825622094),(833,14942159955973048975366),(834,15089733908562725388294),(835,15089887040847405711394),(836,27985150012),(837,279806791001833873881163767822),(838,1914089222441615402),(839,3514655),(840,3547451),(841,7600864798369817772176),(842,129207784546474),(843,837769596852756510),(846,3547409),(847,968361891486441614),(848,3468267135425726169102),(849,932341340871843994),(850,927828394320977935),(852,3547417),(853,3449143),(856,3547421),(857,121510062260368),(860,1053929181136314398),(861,1396148323769171990),(862,19261014078),(864,14499591230488700059682),(865,14647165183078376472610),(866,14794739135668052885538),(867,15089720410960399024158),(868,14757679017633627095070),(869,27985068082),(872,3350823),(873,3186987),(876,3350827),(877,279806790595928940866865324046),(878,8523413689382676512911),(879,100949106390486919353589774),(880,986391133402873998),(881,1035928531555958934),(883,11252964273515818975266),(884,932333094467453073),(885,14757656497436332810258),(887,932356186829086879),(888,227808473500905415388657041430),(889,1058470170803519662),(890,8486326528306452881555),(892,3547447),(895,3350841),(896,21140045884),(897,86322065391674),(898,8486340044054076768402),(899,981902926938300506),(900,1062978719844098255),(904,15384998937023700680724),(905,28991799358),(906,3187043),(907,1196099),(908,3187015),(909,2028448957264014187361744988487686),(910,3219811),(911,1657386792192180272),(912,14630928474),(913,14942313105852063088706),(914,15052993570294320398402),(915,3219787),(918,3187019),(919,1196133),(921,810742502202261534),(922,116560246309013),(923,986406526565638286),(924,3187027),(925,15436234854),(926,1196144),(927,1040432681274695830),(929,28413151371729298604163094),(930,3514711),(932,3383643),(933,27808651491856696322809878),(935,3514715),(936,10470178844),(941,3023201),(942,3468267142023601340442),(944,15704670314),(945,34156102421708652494954522),(948,203416228290615),(949,3121511),(950,3449191),(951,10201743384),(953,106393072833226210363826208),(956,1860046026913366058),(957,3416427),(958,3481963),(959,2974031),(960,24832139314),(961,2271899778577775247328590166507564),(962,318539855207780439700365125970208567271438),(966,3481969),(967,968376734960574611),(969,34156139369259239647862816),(970,3121523),(971,3416435),(972,3449203),(973,100066161844271),(976,396364600662482975),(980,1022601344229719503248131031127),(983,1906771834127569157532403368443935),(984,11584965139944509423645),(986,508965588073693244),(987,16617155289764583561958767352223170594),(991,153824247064411084213812879021132482871325),(992,3383667),(993,59379936886846),(994,28412671625756449282711574),(995,2129908054257763068531062230843426),(996,31133308252838509085843518),(997,1035943925054292115),(1002,1053945129088696474),(1018,1040455772025569454),(1033,1053958323832209555),(1047,118211795427475),(1061,129758143275051),(1063,3468267126628559273998),(1065,8412701699742960402574),(1066,4169446097500903030832),(1068,102816619602090),(1070,963869287847886934),(1072,12987016786332369551377),(1074,3468384250458863493145),(1075,1876114),(1077,69521315265630145689002184),(1079,824246703410593939),(1081,409875399074832409),(1146,1504246261309063238),(1147,1504264403250921542),(1148,125359158403281),(1149,113813011112078),(1150,91276186993368266130579473),(1151,3383655),(1152,3383583),(1153,842274297670189203),(1154,126454038577241),(1155,1035911484763086937),(1156,10201464921),(1157,1058459725644046478),(1158,34156102403694802734653457),(1159,3449209),(1160,3088753),(1161,119311240405144),(1162,103366625961301253300871199),(1163,7600896314770914394139),(1164,1657386792527921231),(1165,414379548458024992),(1166,941309503034032160),(1167,423386748853616672),(1168,206715770167384),(1169,8486484160886587252763),(1170,102815008776282),(1171,106691171848117653227094030),(1172,27716730942),(1173,279253416822382614),(1174,556749474090266561228193417926154848944138),(1175,51682952593464),(1176,409871550716837919),(1177,23690199102),(1178,423386748853665824),(1179,3837386686476415598630),(1180,8412701700842472407194),(1181,837756402579406875),(1182,126453501706321),(1183,711647913545703454),(1184,86871082934302),(1185,3481959),(1186,1914086473058533414),(1187,25300811838),(1188,1058466873409683663),(1189,1040456873416532166),(1190,1044962122311065775),(1191,8412692695292820635790),(1192,128655344099497),(1193,24763940926),(1194,1026937277300465809),(1195,23690149944),(1196,3547423),(1197,1058448728514674830),(1198,91277699689437103546294314),(1199,842274297670213779),(1200,8634112156677162000526),(1201,119857237327965),(1202,28723363902),(1203,846813858651195502013163159567),(1204,87971601735822),(1205,6899902026671155462207),(1206,101167351095319),(1207,12987016786332369494033),(1208,1585318751786762269),(1209,968361341260849176),(1210,708130115585585138057680773134),(1211,8634058125027915120782),(1212,91277847263391892245962766),(1213,747772005199160331514836926478),(1214,117659421843502),(1215,11437260581316170539046),(1216,245127845437653925773738852358),(1217,208914457518133),(1218,1657386792527454249),(1219,70730204160225930347012238),(1220,118209916428351),(1221,14362493014),(1222,96218408689806),(1223,12215009334),(1224,226506375364664),(1225,3514721),(1226,2892123),(1227,129206173802669),(1228,119310770569368),(1229,15906513068),(1230,2810167),(1231,3449175),(1232,2810143),(1233,3383639),(1234,104576031423285595509874717),(1235,3547439),(1236,423388947876921376),(1237,64987511112381206024683534),(1238,1062978718233223343),(1239,1058448728716075162),(1240,11437260581316103290902),(1241,117659958714422),(1242,3383659),(1243,3247018814125625311254),(1244,3416445),(1245,932341891634380959),(1246,508965588677886026),(1247,14315123807345938333762),(1248,720663361889706131),(1249,842261101920067731),(1250,414375149874446361),(1251,232759023588511171590498803726),(1252,932341340804694166),(1253,56826228947475102713512088),(1254,12322933999678222057486),(1255,39050190168376031592021067585858830353),(1256,101717040799896),(1257,27649572920),(1258,1058470169796755610),(1259,208914390417453),(1260,279807093823638639888784769041),(1261,968361341596418201),(1262,1053962723422486682),(1263,8080642281020750913695),(1264,8486484158686758821927),(1265,3039601),(1266,1657386792527913033),(1267,113812742193233),(1268,102816753819802),(1269,3468267142023601340458),(1270,87421711761558),(1271,1058466322915647686),(1272,1058472369826775214),(1273,6862832853051513225232),(1274,25233383449),(1275,57181181771826),(1276,91277847263391892178780174),(1277,25502916716),(1278,119308287082633),(1279,27506014208585616442236954),(1280,1035945575932575886),(1281,10551947470165694996502),(1282,121510196510876),(1283,11437260581316170539030),(1284,100615985487958),(1285,990912328639144095),(1286,986391134678106271),(1287,711652307833905182),(1288,102266796392511),(1289,981886985562701887),(1290,87421510336535),(1291,13208332681418425950255),(1292,25502253085),(1293,1058466322848465038),(1294,986376289995923603),(1295,102266258841655),(1296,1657386792259018769),(1297,1693415589211209784),(1298,96768768688274),(1299,96216797241383),(1300,1058448728581857422),(1301,1657386792259026961),(1302,986406526632845459),(1303,11812593810),(1304,129204025663563),(1305,1666385743700254775),(1306,986406529451647123),(1307,70730241049189586344034451),(1308,68916704763853643288092819),(1309,12507342870528068485154),(1310,8486488680436113522835),(1311,990912328639144083),(1312,414381199335882778),(1313,1035927981598785678),(1314,13355929156954310008879),(1315,1058470171944501402),(1316,7895931630504640978999),(1317,788222854663643278),(1318,102266796490815),(1319,8412553066109837049914),(1320,247614002861602096447494873094),(1321,12416393279),(1322,100067236364351),(1323,1585318751720046624),(1324,932332543839166510),(1325,1058466323049865370),(1326,1711429987989159996),(1327,990912325216297107),(1328,1035946125889749142),(1329,1657386792460615728),(1330,1040457423172321486),(1331,85769423659067),(1332,1026942225639637192),(1333,936862535503962271),(1334,13825089553),(1335,120410617782426),(1336,842273197554663487),(1337,15235342503),(1338,828762948898046099),(1339,810743601982406702),(1340,423388948413792288),(1341,3468402267056396288026),(1342,32342234076958386819817534),(1343,50033282596926),(1344,2028466290842674116885172300431366),(1345,103366643630226),(1346,986391685037965471),(1347,1040449725315375251),(1348,1630365194696540234),(1349,109412682498185),(1350,109413823348873),(1351,190221619118106),(1352,86441664356061815668711446),(1353,34155954856761611799175185),(1354,1040449725517127830),(1355,468426044199272480),(1356,27918057534),(1357,846779546095444138),(1358,262466865186225991416331452422),(1359,716156463458951310),(1360,968387730009694353),(1361,8670987648019868377263),(1362,932347937874485393),(1363,986376289995956366),(1364,12986931214640310984736),(1365,104575551798932479471476767),(1366,93694961032856553415655455),(1367,423386747645460509),(1368,50033685151776),(1369,27649736764),(1370,8412526042313250930856),(1371,87421510402081),(1372,11745247374),(1373,3468267139824309649430),(1374,3468379733113528795161),(1375,113813010128967),(1376,120960976576539),(1377,1661879945720954960),(1378,34156102475771092497268815),(1379,4169450606598021529670),(1380,15975159621249294188566),(1381,846817485871376203669716557846),(1382,508963389050650686),(1383,8486331036855090659496),(1384,102815746965650),(1385,3468267126628559306774),(1386,1612350795918622790),(1387,28413151358217949630693398),(1388,6899902026671155429439),(1389,102816283861146),(1390,3039575),(1391,1589832797848731696),(1393,232760535631337505000222089233),(1394,26599282932372098632523790),(1395,8670960626971926970414),(1396,465521978694990563564387024926),(1397,8707921672962785788108),(1398,819750799357239312),(1399,8670992145571644792974),(1400,806232304901111955),(1401,12322934004626561294410),(1402,1040450275608510671),(1403,1612380482799722594),(1404,708130115142863265445177409553),(1405,100949106390483070995275783),(1406,247615513981987629636415406086),(1407,227808473537925018619830550550),(1408,51683221028924),(1409,824254399991963694),(1410,129207783759947),(1411,129207784677578),(1412,129207784538314),(1413,118761685827607),(1414,12617996332616565317657),(1415,15975159623998677270554),(1416,2271899778577775247328590166507581),(1417,1058470171944542317),(1418,1058466873409659034),(1419,990912328102273183),(1420,1715923141249400864),(1421,2292182186367447838471540521107490),(1422,1058456975657263213),(1423,4169450606599028211774),(1424,1657386792460812367),(1425,2068998919981883390543564107759622),(1426,1058470171944542412),(1427,118761684885527),(1428,12765570287405264789533),(1429,103366642786331),(1430,14462706768234112671750),(1431,6775131975356348764950071230414920),(1432,127558852821031),(1433,127008760471591),(1434,4169387549606772596798),(1435,13873572900874933174344),(1436,972895731106177177),(1437,508965588677656632),(1438,130298436878398),(1439,1693555777614774313),(1440,100065961238582),(1441,208914793455708),(1442,423388948413775904),(1443,508965588073939006),(1444,1666526482799575090),(1445,12322848430735546228806),(1446,67963555842068352477073370509482319890),(1447,990912328102043805),(1448,990912325216346195),(1449,24832139443),(1450,14021182882811786952749),(1451,127008761258150),(1452,842273197286178962),(1453,12986931216839401005085),(1454,783714855579664412),(1455,85772108242972),(1456,24898142268),(1457,990912328907784394),(1458,828762947153215635),(1459,101711134523454),(1460,103366958029718377263194191),(1461,8634040113378721489070),(1462,129205167038618),(1463,1657386792259289165),(1464,24832008242),(1465,13651581526872230944925),(1466,120960977158219),(1467,1666526482799575122),(1468,8634067138824441004186),(1469,1585318751249891357),(1470,708130115438011183268981104654),(1471,1026942225773822109),(1472,1044962122311327951),(1473,8560329705972183711912),(1474,125908511481958),(1475,34155991750269554186125360),(1476,34156139324219942154534929),(1477,990912328638898323),(1478,990912328974442643),(1479,846779546498138282),(1480,3247018814125625303065),(1481,2028384577127457100133599765872650),(1482,53882378666046),(1483,127008761233513),(1484,53882244268082),(1485,87971601760283),(1486,1040455773166624934),(1487,842260551560224910),(1488,932332544577454225),(1489,1058470171944599759),(1490,6937391252185562137352696987500616),(1491,932333094467485841),(1492,1058466323519676623),(1493,990912328907743437),(1494,842260551761551502),(1495,2150183031385254387290908018622474),(1496,990912328639078547),(1497,12987016786332637962257),(1498,1058460275534569670),(1499,423386747511242781),(1500,8412701696994047139994),(1501,203416228257845),(1502,423386747511218193),(1503,783714856519188508),(1504,783714306764161070),(1506,48382538612765),(1507,6752292045284460150830),(1508,111611974123661),(1509,874019823579627755149996654626),(1510,1693415588204191769),(1511,104575551798932480008347677),(1512,14161338519),(1513,1711427238203187229),(1514,423386747444109329),(1515,819742553893199926),(1516,61057653792573687728021558),(1517,8117513248419844145206),(1518,819742553624731702),(1519,25502916700),(1520,279807395981347102397873684514),(1521,122407096840658888262115334),(1522,208913383776285),(1523,842273196547989558),(1524,1058459725644292241),(1525,986403780672577695),(1526,102816485294234),(1527,819754099772031030),(1528,986391685037899933),(1529,3357703783264471457818),(1530,127006881423459),(1531,1058449279075868826),(1532,12214255646),(1533,100059182276625),(1534,262466865186225991416331493382),(1535,120960977551507),(1536,1044962122311000233),(1537,28253683800),(1538,936862535235526815),(1540,851280396406726710),(1541,8117414157133615882380),(1542,1040428282691272873),(1543,851283146125410358),(1544,103366643761299),(1545,1058470170803527855),(1546,66498447071048940483936400),(1547,833265998165647414),(1548,86441553689108172293513230),(1549,8523422699330979070151),(1550,227055728476210),(1551,119856968712281),(1552,69520872336584250657857686),(1553,711654505246343185),(1554,8523413693231168807078),(1555,6752256016487441154195),(1556,30511288865443790066832289321690312162374844932150),(1557,34156102430731794735431697),(1558,532377693172998648643257163935),(1559,102260017848378),(1560,127008760971369),(1561,837755302798901281),(1562,116010960453811),(1563,4169428083100782632977),(1564,56221766037665589102788671),(1565,837755298839748666),(1566,56221766037665589102796863),(1567,14631010397),(1568,23689879577),(1570,100949253964441708053258310),(1571,968361891486474387),(1572,118209782210706),(1573,414365804092719129),(1574,963870387493060671),(1575,100066228953135),(1576,103366643630231),(1577,7600878270131204579382),(1578,26599578125317124093378585),(1579,1035927977034801206),(1580,3357703786013250527258),(1581,100066162524223),(1582,6715425585332479049791),(1583,27808540869951695685419030),(1584,6936818044912077619263)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2514915,get4 s2514915 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2514915 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16e60f285470b71 0x232440e88bf0fbe 0x30fc02c87851196 0x23342dc88e08f0b) (w 0x1e1441088df0fc6 0x1e3c071808f187e 0xe8c1e283af00ee 0x2b6403e8291146e)) (q (w 0xe8e4b5817714e2 0x5dc1d18af10759 0x1dfc31043a392d6 0xe9a2dcc66f139a) (w 0x1dfe0be8583018a 0x16e422a845b107a 0x304413b88450c62 0x4c0be8c288f0b))) (q (q (w 0x172c22d87531126 0x226c31885530b72 0x130c3c283d903c2 0x9dc1f880e30cde) (w 0xe8c5388c110522 0xf6442345b980b2 0x173c6184785913a 0x26d43c6861f0c92)) (q (w 0x1d4c3ac88990f4f 0x1f644b784d11526 0x223c318807b0aa6 0x19bc1ec81e11136) (w 0x1d4c3d3875892d7 0x1344549896f1086 0x18c403d87d103d6 0x25ac42288390aa6)))) (q (q (q (w 0x38c33782dd0b72 0xa4413b83f106da 0xe8c3c28a711822 0x154c0f3891a8b73) (w 0x312a4b5c80f0f4f 0x5f461f896b03c2 0x99462e89e902e2 0xdb44e885b905ca)) (q (w 0x38c08f8a7107e2 0x154c5a245b98746 0x38c0ed83af0cde 0xf141ec88170b36) (w 0x268c4e941db8b72 0x1e9e2cd87a693a7 0x20cc40789e986ee 0x38c2dc83c503b6))) (q (q (w 0x2c7442241db8746 0x2a4e31888448b73 0xa442a981eb1712 0xba4071866f1822) (w 0xbf462e83c10f0a 0x76c18087d105f2 0x146256cc3a314e2 0xe9c0b8817d187e)) (q (w 0x2b641ec87d903be 0x1e1462e83c1063a 0x76c18082f905fa 0x76e1d180e314e2) (w 0xa444d689cf0751 0x2e2431786311136 0x1f640f0855309a2 0xfc417483010f0a))))) (q (q (q (q (w 0xe8c0718a710cde 0x161448d41df87b2 0x205c5b988928a33 0x1e8c2cd858b0f82) (w 0x154c28c86631236 0xf040ef836d03c2 0x9aa0efc3d901c6 0x29c408f8389041e)) (q (w 0x9ae0ef81db01c6 0x297444d82911449 0x166c2e387551372 0x1e1440b81e10aa6) (w 0x9ac1f883af078a 0xe8c0718a710cde 0x3172135c3d903b6 0x77c13582f905fa))) (q (q (w 0x2e220efc3a314e2 0x25ba135c55303d6 0x1e141bb855312ae 0x29c433783010fa2) (w 0xe8c0ef883301c6 0x76c5178a7081c7 0x16e432640e381c6 0x11f43db41db94c6)) (q (w 0x1924152825d065e 0x77e32586690cce 0xe8e26b840309b1 0x192a26bc4c30b91) (w 0xc409c44d98c02 0x1e6432c45198402 0x2a643bd861e8b73 0x273e22d883c8f6f)))) (q (q (q (w 0x15f2512c45b0add 0x18c458f4a2f82ea 0x2b6613f861e94e3 0x2192570c58b1079) (w 0x11b425b48658a8e 0x2c7603d84b695e3 0x28c04f81ff00ad 0xad258fc403088e)) (q (w 0x25143384bc380f6 0x294c09d49458ba2 0x30a62a387fa980f 0xf441c5808f1499) (w 0x310e10684449863 0x309a631c5531001 0x15046314c278226 0x1ffc2a188be98c7))) (q (q (w 0x319e061853298cb 0x17b23cac7950cd1 0x150c405476b8ed6 0xf7e1ef8c6298d3) (w 0x14cc1b380c50a11 0xc92636c11918d7 0x31be1b48365017a 0x318a638c5530fe1)) (q (w 0x14ec1ef8c6d98da 0xf7e61883d518e2 0xf4c1ef85530fed 0x301c05b820c87bf) (w 0x4341b4836703ee 0xf7c529853b011e 0x13445bd43d187a2 0x8040fe87d1101e)))))) (q (q (q (q (q (w 0x4446354b7b83b2 0xf4434b85411076 0x14ec1ea83df14a6 0xf2c39943d18716) (w 0x212c42243df879a 0x13144bd82d10952 0x20c43e888390d4a 0xb9234bc08d0006)) (q (w 0x2ae2425c26f04d2 0x11cc47d497b822a 0x26540084c078806 0x12e422a84bd0ade) (w 0x462d6807d0dde 0x832481c1131205 0x10640dc4c6b973e 0x30fa639c5230a4a))) (q (q (w 0xd263ac5850afa 0x14dc09f8c77888e 0x2274261888e98f3 0xc0c1828bee98f7) (w 0x31f606e814097df 0x1a1263fc071111d 0x15d2640c72500d2 0x1ec1fd45758186)) (q (w 0x305e1c18c169907 0x2f72642c0790cf9 0x16c45554bdd821a 0x321e00582109557) (w 0xaca48ac5b51229 0x30f461c42b38b5a 0x2ca62d88b289873 0x269257cc5b715f1)))) (q (q (q (w 0x16c44ba49a58b5e 0x2da62d78b6892eb 0x1e4a5bec5b516f9 0x82c4c047938b52) (w 0x2e462a18b909303 0x1f225d7c3f5175d 0x81c14247c98b5e 0x28de0bc8a36850b)) (q (w 0x2b12435c40310d5 0x177c58d4ac58b52 0x2f862ee8be09637 0x24b23e3c5dd0f8d) (w 0x16dc3d7492d8b6a 0x2c362d38b0c8f5f 0x10824bac3d512e9 0xf645be44218b5a))) (q (q (w 0x27362d489cc96fb 0x2cd226bc5a909ad 0x16bc53e4b358b52 0xa62d6802894fb) (w 0x2dea4c3c07d130d 0x16b43d44b7b83ee 0x19ec34d80748f53 0x293e4548a4e987b)) (q (w 0x31624e9c9d30841 0x5ac24b4c8982aa 0x322206dc3cb01b6 0x16450a449787a2) (w 0x322e57289b71913 0x17b2646c5850af9 0x11b44294c8f8ba2 0x121633784849923))))) (q (q (q (q (w 0x324e3e784c51039 0x32561c0837f1569 0xb9264bc11314e9 0x2da264cc0590466) (w 0x19bc2e187531346 0x102c2f28aea9937 0x3145304c9d8bc2 0x327e4c483670a12)) (q (w 0x29de1c0837f14ed 0xd9a650c28d0ba5 0x19bc5db4ca3866e 0x32964dc8a5c976f) (w 0x322a653c16b10dd 0x301c2184ca98832 0xd9c06085089957 0x2d5c3094cad9312))) (q (q (w 0x328464a4caf8bee 0xe046578cb18bc2 0x32ce1708c3106d2 0xdfc3998ca1195d) (w 0x83c1b281130702 0xf541708cb309a6 0x18c430f4ca19862 0x180433287a3136a)) (q (w 0x211c42186b9108a 0x32ce1b683d107aa 0x3040e881d90ee5 0xf441c5835d064a) (w 0x1a023b9cc3106fe 0x28242928cb58832 0x1dcc1b580e70226 0x1e8c3d689a31326)))) (q (q (q (w 0xf4433786010cca 0x1223b9c36d1862 0x1cec089836b0182 0x2b92024cc310ee6) (w 0xdac06081d103b2 0x235c47881130832 0x1243f6873d1196 0x32cc03b807d1312)) (q (w 0x328461883d1051a 0xb8413b82e500b2 0x1dc61b87e68093 0x1ccc40388ed11ca) (w 0xe041bf8049192a 0xf54337836d14a6 0x1261728ca11862 0xcdc33e81c907e1))) (q (q (w 0xda41b28c6f017a 0x30c41ea838b0092 0x32a446b404985ca 0x30c41e881c50232) (w 0xdf20e4c4c503b2 0xb02360c6c10df6 0xf7c0278845051a 0x1f440f3880f0c62)) (q (w 0x1924317896f0b96 0x1e341e8866f0986 0x18043d689930f56 0x1fc41258843108e) (w 0x9141bf873314a6 0xb061ea8c310092 0xb8c318828d1089 0x19bc4b787d100f6))))))) (q (q (q (q (q (q (w 0x19241ea884707a2 0x1eb44c987ab0f1a 0xdfc3998a530fe2 0x19941608839048a) (w 0x92c42188470c02 0xf541e88c310092 0xb8c15880a08df7 0x12f44b787d100f6)) (q (w 0x1ccc16088390df6 0x19bc529837f0fe2 0x19943d68993048a 0x210c423860107a2) (w 0xf5461880490496 0xf7c5e2880e8583 0xf4416083f1075e 0xf546188049048a))) (q (q (w 0x15e24680568583 0x1ec15a84b70142 0x130c26888390fa2 0x203c2cd84df097a) (w 0xb041b683f107be 0x20dc416883f108e 0x9141e883d50cde 0x21ba160cc310092)) (q (w 0x122246c11316ca 0x30c4160848d041a 0x232c36f88d689bf 0xf4433146fb8cde) (w 0x30fc2e18757121e 0x8340e8817902d6 0x19bc26f836d06be 0xb04618804907a2)))) (q (q (q (w 0x1dce03b896889bf 0x2b9646584c50fda 0x1f7a5e2c48d0419 0x2b9426184d10ee6) (w 0x92c1228c21041a 0x30c40248bc506be 0x1f8a160c2c109be 0x27242e381790b1a)) (q (w 0x8343b881131326 0x1804602840f0bde 0x130c26887df0f9e 0x8cc1e8866f127a) (w 0x76461880490496 0x12f416081f903e6 0x235c24b88e086bf 0x44c4e48cad02f2))) (q (q (w 0x20ac3f68a6d0e7a 0x7cc0ec8c3106be 0x19d21afc2c103f2 0x16344ff801108aa) (w 0x32b40bc88d711c2 0x44c03e89c90286 0x30b464d88d68023 0x16344ff84dd08aa)) (q (w 0x23c41e8815517e6 0x1bea24bcc310496 0x5e40eb8c9f00b2 0xe8c465849711c2) (w 0x92c47881130022 0x7cc4158c310092 0x172c3a9801303f2 0x19bc16081d907a2))))) (q (q (q (q (w 0x325a008c73d06be 0xa341d1c00b192a 0x9142188407180e 0x44c0eb8cad02f2) (w 0x92c03e82e3041a 0xe8a24bcc310092 0x121c26d828d080e 0x280424b8c05130e)) (q (w 0x44c0eb8cad02f2 0x91403e82e3041a 0x7e461880490496 0x44c64f43a38582) (w 0x5e464588c6880f 0x14840dd87e90372 0x172c3a988ff1346 0x19bc5ea44878cde))) (q (q (w 0x136e3f4849787a2 0x136c20c84970fbd 0xe8c0fc83d1090e 0x8cc618824b0022) (w 0xd7c16081d90092 0x121c49088d2890f 0x101c2e58757121e 0x12412583d10cde)) (q (w 0xd7c16081d91862 0x327a243c3a30022 0x262c24bc24b0232 0x121c1d180491862) (w 0x23fc65a81ba89bf 0x19bc2e584db0ea6 0x30c4125823307a2 0xd7c02481d909be)))) (q (q (q (w 0xb040fc83a30022 0x125c40f4487890e 0x1d4c47f81bb0832 0x121c413881d0b96) (w 0x7cc1af80110746 0x92c11983d10cde 0xb040ec8c310092 0xf443378a968023)) (q (w 0x92c421860103b2 0xb042618c310092 0x20e41ea8011108e 0x12e21afc3d50022) (w 0xe8e25e87d100f6 0x103c4c985cb10c2 0x19bc33289370f5a 0x18040ec83d107aa))) (q (q (w 0x218420783a2890f 0x23fc4c981bb0b96 0xf5433787a30f5a 0x2f2c2e343a387a2) (w 0xf4433783b90b36 0x80449f864e892f 0x9743ac87f10f1a 0x166c24b85c7179a)) (q (w 0x7641e8866f0746 0xf5441f882d106e 0x2a5a1d1c4870c02 0x7fc3e8848789a2) (w 0xf4433783a3101e 0x8cc30083d503b2 0x12412588430582 0xf540088c31108e)))))) (q (q (q (q (q (w 0x2c0c0ea401186be 0x21ec3eb80790093 0x170c0ec84c309a2 0x30c41e8866f0b8e) (w 0x44444838b011a 0x5bc5e342c187a6 0x162c40a887f03e6 0x255c160435f8b36)) (q (w 0xe2c046835f07a2 0xb061e98c310022 0x22e093808b032d 0x18a20cbc24918dd) (w 0x7e45e043a38526 0x134443d87d700f2 0x2efc1f844978986 0x26e433583af0772))) (q (q (w 0xd7c24b85c30eaa 0x23444482c106da 0xf4c1c5866f0022 0x2d22008cc3107a2) (w 0xcbc160c67f0e2a 0x298c31c866b071a 0x17a41e988811092 0xe3600882e90c9a)) (q (w 0xe3226dc0610121 0x1d544dc87530f82 0x19bc2e187590f1a 0x243c331860d07a2) (w 0xf4433785c30eae 0x234618849706be 0xf4c44483d30716 0xba424b864e871b)))) (q (q (q (w 0xf4c1c5808d0022 0xd7c24b8ac3071a 0x30c41e8866f1112 0xe361e9838b011a) (w 0xba41e8866f170d 0xe2c046835f0022 0xe3444286011862 0x1221c6c3d31112)) (q (w 0xe34261887b14b2 0xfac1f7848d1112 0x30c41e9838b011a 0x123462140498022) (w 0xfac1f787d1011b 0x4461883d50602 0x44c55c438d8092 0xe36268838c87a7))) (q (q (w 0xaca1b1c37f06c5 0x1e2a26fc7531346 0x1804332c64f1806 0x30c41e8824b1086) (w 0xe34024801105d2 0xf5433e467587aa 0xdfc33a83650636 0xbf461882f90e66)) (q (w 0x19d61ea80490022 0x1bee31486950c7d 0x2ae2301c6031635 0x1c5617c82fd0016) (w 0x4417483d10cc9 0x2c39d4665871a 0x1dc61bf800a8eaf 0x2d923b9cc250bf9))))) (q (q (q (q (w 0x310c1e989c90226 0xb6c0ea493780fa 0x30c41f583ef06d2 0x24fe33a80490022) (w 0x18043f4896f1011 0x19bc3c889930cca 0xc0433a810d07a2 0x24fc02480110496)) (q (w 0x180439d47919862 0xe3417487910c9e 0x4412586750226 0xe3649f8c310092) (w 0x19d449f81130e75 0x199633286011862 0xe343328213195d 0x19d449f811305fa))) (q (q (w 0xe3602480111862 0x1112332c5d3195d 0xbf4476873d0ee2 0x188a33ac24b05f2) (w 0x19d4618477188b6 0x19d61c680490022 0x1f438a837f126d 0x44024838d11da)) (q (w 0x7240e947919862 0x23c418087ed03ae 0x1243c888cb0cea 0xd8a0e4c38d0022) (w 0x1cf4089800b0636 0xbe461881c905b6 0x4402488ed05fa 0x16340144011871a)))) (q (q (q (w 0x235c470882b0832 0x1cf4203817902d6 0x232c33a88f107a2 0xe3400881430f22) (w 0xf541c688471862 0xa61488a9a8023 0x1261e183c11569 0xa820e4c0bb074d)) (q (w 0x4441b3436386f6 0xf462748652871b 0x246a1eac8f90af9 0x19a2203c5530b36) (w 0x19d631885d10ed6 0x84a3b5c5e11929 0x321a3c8c5e10016 0x2c106491b8632))) (q (q (w 0x19544f1864a926f 0x2e4a49fc5d10c02 0x1c2c1df4987853e 0xf6440b470b8d86) (w 0x31c45c449e3901e 0x1e140ec866f0fa2 0x293407181fd03fe 0x1f6413587f89403)) (q (w 0x7fc0fe8a0107b2 0xa9431c83bd13c6 0x1e1452680e30cde 0xefc19383229403) (w 0x28bc38783a7018a 0x165c449872302ea 0x15442a585850b16 0x44337896f0b92)))))))) (q (q (q (q (q (q (q (w 0x22341d780e303b2 0x160a2a8c4d1112a 0x18c4310845516e2 0x9dc14883091136) (w 0x1c3e0ba83a9074e 0x2d0c44d829118c1 0x295438788930b16 0x1d4c3e089b5075e)) (q (w 0x1fe42a887551372 0x38c0ff87d903fa 0x29343c28a0113c6 0x20f422a856e8aa3) (w 0xba40a1817503b6 0x211414880290752 0x1d243c689b91686 0x17243a987590eaa))) (q (q (w 0xebc0ec8a550cde 0x15441ec87d109a2 0x293407189e303fe 0x2dc10741db8f0a) (w 0xa2c2bf8bc90356 0x20f40ba83a9074e 0xf640ed85850b16 0x29544f181ff0aa2)) (q (w 0x76e1d78a4d01c6 0x154641e83d91125 0xea252cc59b03b5 0x20e20c0cc110302) (w 0x1982561c88f07b2 0x26e43334ae58c02 0x11545ec8b038eaa 0x1d4c0098a55139a)))) (q (q (q (w 0x293407181d909ae 0x1f64032878514b2 0x1b9c17a4b6587b2 0x130c48c864d04be) (w 0x18c4014889a85eb 0x2d94043830105ea 0x29541ec884d112a 0xeec50083af0f36)) (q (w 0x135c3ac878d03b6 0x296452680e303b2 0x2d4c31442f58f0a 0x18c44228291074a) (w 0x1f041d78a550c5e 0x38c0ec84d70ea6 0xbd43c28a59149a 0x135c3aa89b90cce))) (q (q (w 0x1e1452680e303b2 0x27d43f842f594b2 0x1ee44c9890f16f6 0x38c33786670f7a) (w 0x20cc52c8785149a 0x1e6e52c8b028dcf 0x13443ec820108b1 0xf643cd85c70b92)) (q (w 0x38c0ec866f0dce 0x116652c8785149a 0x1b9e42283d91135 0xa444d6846d0301) (w 0x116431786310dce 0x76c0c282f51586 0x1e1452a8a4d075e 0x317460685d483b7))))) (q (q (q (q (w 0x38c1e183c107c6 0x295452682910c52 0x11661f78a9a85eb 0x18c4373829105ea) (w 0x29340718a550c5e 0xf9c07142f58f0a 0x293462d8c11149a 0x5a400486ae8f37)) (q (w 0x51c0a2868482d3 0x134458e87d8828b 0x172422a8ac3097a 0x26d44c9862109ae) (w 0x19bc52e87b30f7a 0x76c3c280e303b2 0xa44373827705ea 0x1abe52a8a4d0f36))) (q (q (w 0x1d4c4da87c10e1d 0x1fe426885530b96 0xf140ff81fd0fb2 0x166c2c589e30aa2) (w 0x38c0ec866f0d5e 0x1abe52a8a4d0f0a 0x15fa387c5170bcd 0x19bc5bd49ad82ea)) (q (w 0xf643c28a4d01c6 0x2c745614a018d5e 0x19bc2e484d7097a 0x293407181d914aa) (w 0x13442e44a598f0a 0x188422a8a590fa2 0x19bc52e87b3136a 0x76c3c280e303b2)))) (q (q (q (w 0xa44373827705ea 0xf6452a8a4d0f36 0x31c44304a598d5e 0x76433781ff0fa2) (w 0xf64526878501c6 0x2962561c11f0d5e 0x296656189e30b36 0x166c2a889ad13c5)) (q (w 0x297422a85850b16 0x1d544da89b90c42 0x76c3c28a590ea6 0xa44373827705ea) (w 0xbd652a8a4d0f36 0x278c3aa859b1949 0xbd43f881fd1402 0xa4437386af07b2))) (q (q (w 0x38c3c281db0f36 0x2eca0edca4d14aa 0xf2448d42f58cde 0x19f21e4c3ad0752) (w 0x1fc4529855192be 0x1abe008883503b6 0x1b9e18183051235 0x31c43c2c4e70b8d)) (q (w 0x20fc41688370cde 0x203c0f3811f108e 0x4460888348f37 0xd9c05d83ac9403) (w 0xf041e187330702 0x1e6a500c31f1402 0x1e6e0088835078a 0x76c1b3836d12d5)))))) (q (q (q (q (q (w 0x1abc1d381710176 0x4441a81db063e 0x1abe33e86af0f36 0x1ccc1e18c110cf9) (w 0x1e6e008883506fe 0x294c638836d0cc5 0x20f44d6880e92d7 0x16142c5859b08aa)) (q (w 0x20d431886af0c42 0x1e8c4da88470022 0x9dc147884512d6 0x20d41bf87330f36) (w 0x110c534479b8022 0xaca4b5c5330a72 0xe043cd4a598a8e 0xcee19d8b8e8f37))) (q (q (w 0x2b0e2a984d1123d 0x4441a83ed01c5 0x19bc561479b8f36 0x20d450081da9587) (w 0x24fa500c67d0022 0x31d43574b1d8c62 0x19d630086748d5f 0x2d4e37d82b90c51)) (q (w 0x19f25b2c2ef0fa1 0x20d41d083670176 0x28040ed879b0022 0x2ece08b8366970f) (w 0x4441a8b87074d 0x76c3e586ae970f 0x1ccc12282490cfa 0xabc1cf83c50782)))) (q (q (q (w 0x76c0088835170e 0x137464646af9402 0x1e6c35783649403 0xc7c33e46af83b6) (w 0x4441a81db0d5e 0xda4124891a8d5f 0x130c423479b86ce 0x2efe2cd8b00970f)) (q (w 0x20e25e0c2fd1819 0x1abc5804bc58832 0x203c2cd8003075e 0xa445e04bc7878a) (w 0x2f842a2865e9797 0x1e5432a45459636 0x2f361ff879a8f2b 0x2f5612485f704e6))) (q (q (w 0x2f6600880e30ff5 0x1dba5f9c1130edd 0x1d82601c8070016 0x83a602c8e90016) (w 0x2c3404c078016 0x8ec4474c21918a 0x4443b4c25918e 0x174446e4c2d831e)) (q (w 0x441eb888a9863 0x8cc13b82e098b7 0x3d42a185c498c3 0x40407788008b8b) (w 0x222c13f889a9917 0x325e0738532991b 0x11ee001847b0ff5 0x326e3a8858d0e41))))) (q (q (q (q (w 0x327e3a881e90019 0x32860f481e70f99 0x203a4bfc01112fd 0x2062652c15502be) (w 0x3c44514ca98296 0x2242656c7fb106a 0x322e64587f901e2 0x18823abc8e50ead)) (q (w 0x18643894cb388aa 0x32d600886708c33 0x1d7265bc36d07e1 0xc441ac475d8022) (w 0xe5c02082868623 0xda265cc011072a 0x18fa65dc3830212 0x42c1074cbd8932))) (q (q (w 0x33060e4820c997f 0x69c0d180510b41 0x331627485cc9987 0x2b62663c3db0d5d) (w 0xd6c1704cc98c62 0x38c4504ccb874a 0x2f42994ccd8022 0x240c6214ccf818a)) (q (w 0x33461198cae9207 0x130c45f886b1649 0x1982435c8d7097a 0x1bd42844947928e) (w 0x28240e846f5821a 0x164c3914cd382de 0x335e23688cc99ab 0x262a66ccc5103a1)))) (q (q (q (w 0xb3443e4cdb92be 0x2c6c1f882590602 0xcbc63185490402 0xebc3308acd06da) (w 0x18a42c582771602 0x134431788cd0fc2 0x193c32584cd10d6 0x23542e7885b1166)) (q (w 0x19c410c878d0c02 0xc2f48505121e 0x13245b74cdd91ae 0xf141ca88a296df) (w 0x7f458d83f10652 0x2b3413b8c630a9e 0x21ac324862f0c52 0x166c2c988cd103e))) (q (q (w 0x173c42d866b0b16 0x26e4389869111aa 0x9741b682e91532 0x243c338878d0cc2) (w 0x235c30080030a0a 0x21ae66e88b30bd2 0x2b342a4854f0e45 0x21ac19782a5043a)) (q (w 0x33745b7866104ba 0x19c4282878d121e 0x180442d88cf1166 0x2a6a435c00311ae) (w 0x18a437d8b53057a 0x28240ea4cdd8522 0x1f8403c8cdf83f2 0x193c26184d1117e))))))) (q (q (q (q (q (q (w 0xdb466d8c6299c3 0x338e30086611242 0x166c4668cd3103d 0x19143334cd38b16) (w 0x7e437a8c6319a6 0x264c67082ef0fc2 0x1eac3d689b90f1a 0x31346638ce30f4a)) (q (w 0x18042f48cdd10fa 0x21ac00888a30cde 0x19162e788d511ae 0x224237ac2b1052d) (w 0x9dc659486b86a2 0x1ec17184b71967 0x339645f87e119c7 0xa22322c5d10c89))) (q (q (w 0x2a3c66b4289807a 0x165c2c9872499af 0xa6c13b86fa99cf 0x32e665c839519d3) (w 0xa26166828905a5 0x3352554c54f1551 0xc4944cd58b2e 0x33b6318866899d7)) (q (w 0x2546657895105c1 0x92c657822517a9 0xb4400c824299df 0xc741d34cf1859a) (w 0xea267ac17119e7 0x32ce0ba857f1966 0x90267bc23312fd 0x33dc4a84cf9803a)))) (q (q (q (w 0x2cce59982cc92a3 0x173c4a685ff0cc1 0x20ea67dc64511a6 0x1ec03e87e103c6) (w 0x17dc4258cae99fb 0x32e61898cb89097 0x19842ff8cf70bed 0x1c4c37c88d30b9e)) (q (w 0xc3228ceb0f46 0x338e1808ce299ef 0x33fe26888bf0fc2 0x1e8c67d8cf71121) (w 0x2cf43144d0199d6 0x33543688cf104ee 0x1d943b3860b0c1a 0x2354118866119ee))) (q (q (w 0x1e8c65a82190b9e 0x22cc467864519d6 0x340443e800311ae 0x9fc599864a967b) (w 0x340443e8b3d0c62 0x234c2e78cb50432 0x1e1c46b80030c8a 0x18e43344b3399d6)) (q (w 0xdc43434b3d876e 0xffc39f4cf786ea 0x1a1a680c24b07ff 0x18a43178983130a) (w 0x111411982cd04ee 0x32d410c8d0110fa 0x1d9c59e8cf71122 0x216c46788d50462))))) (q (q (q (q (w 0xc32288d30b9e 0x33ac3d9878711ae 0x1f0a4c2cb3306da 0xedc306821d19aa) (w 0x33b44c1864b099a 0x1ecc4c2863114c6 0x233c4598ceb0f0e 0x261646b800310b6)) (q (w 0x15243e186370e45 0x22cc4678cd50cc6 0x33ac3d186610c16 0xc32282310eca) (w 0x30444c54b3391ae 0x21f41668277167b 0x1f842fb823319c6 0x13441d785ff117e))) (q (q (w 0x33b432584bd0986 0x1ecc4d3877d14c6 0x24a438986710f0e 0x191446985cf0c62) (w 0x261445188d70006 0x192c31c8cf69a07 0x17dc22285ff1122 0x234c2e7885b119e)) (q (w 0x34161b688d70c8a 0x19e41668ce90511 0x33ac3c38d050466 0x33743b3887d0db2) (w 0x340c46a82311666 0x19142e789851146 0x9cc22249858006 0x199a674c5f7195e)))) (q (q (q (w 0x25444514d0399aa 0xba432288d30b9e 0x1c4c37c8615130a 0x33ec44880031666) (w 0x20ea4a8cceb0f46 0x5f440f8c3f16b6 0x262c42e8cf5173e 0x2a6c1d3828b05ba)) (q (w 0xd5c024830901ce 0x22444a8824706a2 0x1d4c17488d119f6 0x17dc11988d70c8e) (w 0x1c4c37c86610bfe 0x261467587a30006 0x254632288d30b9e 0xfc4195838310d5))) (q (q (w 0x33541d78201043a 0x24bc3e1866918c6 0x21f417582ef0fc2 0x18342fb823312a2) (w 0x1be433085ff0c16 0x22cc59986310e26 0x234c2e7885b119e 0xba446b80030c8a)) (q (w 0x33ac3d987a3130a 0x33dc1528cb890d7 0x228c38988910d22 0x233c1618cdd1a02) (w 0xc46985cf10b6 0x23544c2886b06da 0x191411887670db2 0x33542a7865e8db3)))))) (q (q (q (q (q (w 0x260c335864312a3 0x2ccc66d88a29667 0x224419783791002 0x21f41758cf70d0e) (w 0x8c43b287670db2 0x191442d88cf1166 0x33ac3d987a311ae 0x2614435825d06da)) (q (w 0x2c8425e8cfe8db3 0x1df446b863114e2 0xb3a599c0030ce2 0x1f0c3348cd5054a) (w 0x197a167c25d0c16 0xb3c53887c30b76 0x233c45986d90c62 0x1e8c46b800310b6))) (q (q (w 0x26144358ceb0f66 0x21741bf879a8db3 0x18a41478bd51412 0x191446985cf11a2) (w 0x331c62680111146 0x3382435c6d910fa 0x331c62686611222 0x1c8a488c6d910fa)) (q (w 0x193433184c90a92 0x1eec3dc878d121e 0x24443058cd50cce 0x22cc66e886b0c5e) (w 0x4445185cf119e 0x8c43b288d50db2 0x294c66d49118c8a 0x243c3318c63130b)))) (q (q (q (w 0x7e466986670f72 0x331c48882ef0fc2 0x313443e886b0c5e 0x4445188d519ba) (w 0x199a488c5cf0db2 0x1e2c4dc890f12a2 0x233c4598ce10f12 0x331c32282310eca)) (q (w 0x313443e886b0c5e 0x4445188d519ba 0x262a4a8c5cf0db2 0x264c2e381d9091a) (w 0x197466a86670f7a 0x233c45989510c16 0x191411887650cde 0x21f4435862f198e))) (q (q (w 0x228c46a8cdd189a 0xdb42e786d90022 0xf0c3cd486b9222 0x7e440083f1021a) (w 0xbbc34387e106f2 0x21ac17482ed05d6 0x3134663891106da 0x8c466e876710fa)) (q (w 0x216c46888cf11aa 0x228c32288d30b9e 0x1f82435c6d90022 0x7dc0fc880104d6) (w 0x228c33781db01c6 0x261445149118022 0x2a9440f49518022 0x171c26181e7117e))))) (q (q (q (q (w 0x1ef43c689930c9a 0x7e466986670f76 0x2004631826b0fc2 0x33bc43e8cc712a2) (w 0x234c2e788d11222 0x44451866f0c8a 0x244643586310db2 0x26164008ac30fc1)) (q (w 0x76452481f703f2 0x228c44881db01c6 0x191c32f4aa58022 0x1ee44c9890f0b86) (w 0x7e466986670f7a 0xbbc4a887e118c6 0x2a94677887d198e 0x234443586311222))) (q (q (w 0x19bc32288d30b9e 0x235c36c80111146 0x32bc13983fe8c8b 0x2c521ffc94d0496) (w 0x5ac4e046d982ea 0x233436c881e90d7 0x1b662c2858b0b36 0x134425c807b0fc1)) (q (w 0xa9c25b4911897a 0x50c66b42a78c56 0x253622a86250752 0x17cc16980590971) (w 0x17cc57749c18466 0x2b0e03b81d2954b 0x2d5c2fe807b0859 0x16344d4442d85ca)))) (q (q (q (w 0x1de63bc87a295df 0x2a6258ac3af07e1 0xc32287690f2e 0x187a5adc3ff1122) (w 0x9dc3db4b9f8efa 0x12446a8a9b0c62 0x91c5ad88a319ba 0xc32288d1085a)) (q (w 0x103c48888be885b 0x250c3278ad50986 0x19c430086450f1a 0x162c2e447b78006) (w 0x1edc5ad88d29223 0x215446a8cdd1146 0xc21687e109a2 0x2352216c7b711a6))) (q (q (w 0xb5c2688b5310aa 0xbf41808caf0fc2 0xc3db88d3085a 0x263455282e2885b) (w 0x15245b347b780f6 0x22441878b1b1a02 0x216c4598769154b 0xc54c87970caa)) (q (w 0x12454d4b5b8c8a 0x2d6a5eac2911796 0x193c3268b3f0c16 0x19c4282878d121e) (w 0xc3db88bf0986 0x23445ea88a3085a 0x19543058aa48f6f 0x193c3268b3f0ed2))))))))) (q (q (q (q (q (q (q (q (w 0x14143c68797121e 0x1f8426886711532 0x22cc5ea88a30f6e 0xc322885b11a2) (w 0x13443be8ce48f6f 0x215433884bd0986 0xc3db88d50c62 0x2a962368bfe8f6f)) (q (w 0x2f842a485930b85 0x1e344c9864f0c9a 0x216c459867112ca 0xc043f084d10006) (w 0xbf417c885d064e 0x10b621685d50f6e 0xd94170828d1929 0x195444883090496))) (q (q (w 0x228c54c87970ed2 0xc32288d117aa 0x339a3dbc42d05d2 0x26a407e8b5b8d0a) (w 0x22cc03e8cfd1076 0x108a65cc85b119e 0x12ac00f86850e56 0xd5c0558cb9117e)) (q (w 0x92c02c889106a2 0x9dc17082e30466 0x191c167860b008a 0x26e45998a890c3e) (w 0x1be43c681650efa 0x18c438986711532 0x233c45987b711aa 0xba4001864510b6)))) (q (q (q (w 0x2182167c5e9085a 0x262c3f08cbb18c6 0x108e0018cfd00f6 0x1e5c21187691121) (w 0xb944b289931532 0x19c44a185ed0466 0x234c32286010006 0x108e21682e9059e)) (q (w 0x22fc48c8b051399 0x8cc17280590846 0x1e340b289430bda 0x191466e86711146) (w 0x180421682e90006 0xb3c2ea82cf11a6 0x23544a98b328847 0xb3c46986010846))) (q (q (w 0x152458d42cf8006 0x1334330865f06e2 0x17fc12a864f0c96 0x33a42fb8caf1122) (w 0x2a2a211c85b1166 0x17d404f80a10402 0x12f426885ff0fc2 0x89415f864d0c96)) (q (w 0x16431486fb0c5e 0x8cc16682d304ee 0x1e3438989a70846 0x21f4282890f0ce2) (w 0x198a04fc003059e 0xd941b6838318c6 0x2c6c2a485c2885b 0x193c3268b3f0c16))))) (q (q (q (q (w 0x18bc4a682a68f6f 0x1edc33383af097a 0x216c45986d90cd6 0x19c43c68713134e) (w 0x141448789b90046 0x195418689651326 0x2a643cb87691146 0x1914167887d0006)) (q (w 0x1edc2c98be0854f 0x22fc261864f0c9a 0x216c459830d054e 0x141448786710f1a) (w 0x1e5c32a89651326 0xa9e32280031532 0x162c335832b0f6d 0x270450d84bd119a))) (q (q (w 0x19c43c6885b1166 0x17cc4b289931372 0x10b411982d300b2 0x195418482a71122) (w 0x243c3228a990f2e 0xc38989a70a0a 0x20ea36cc2cf10fa 0x19c03887e119be)) (q (w 0xb4c02c86d9117e 0xa9c448842d0466 0x191404f86550612 0x2a643cb8713134e) (w 0xb3c43e8505121e 0x153c58d409f8006 0x198432f83290a92 0x28ec27847b78c86)))) (q (q (q (w 0x19a42c585930656 0x195405887b70f86 0x27c17682eb172a 0x14143cb89b9121e) (w 0x216c46788b31532 0xb3c43e80030c8a 0x15242a78a50813f 0x2dbc00188cf159a)) (q (w 0xb3c43e823d0c02 0x189c22a89cc8163 0x2464327862f0592 0x2b542f680b10986) (w 0x19c43c681651286 0xb3c43e80030c8a 0x2c62ea88d30c02 0x166c40f409f813e))) (q (q (w 0x2cf41d783c514ba 0x332430f88a304ee 0x19c454c877d1372 0x21f400186450c62) (w 0x9dc007423d859e 0x27c1748b530846 0x1c4c4d3823d11aa 0x141448786710f1a)) (q (w 0x3e00182cf10fa 0xb4c0388a091075 0xc2421683670466 0xa9c45f86551122) (w 0xba4322800f0db2 0x8f446a809f07d6 0x2a643cb8713134e 0xb3c43e8505121e)))))) (q (q (q (q (q (w 0x8f446a80b10006 0xf9c22c400f91ae 0x2f2c17c8790813f 0x38c42c85d517aa) (w 0x2c61488cdd013e 0x336211ec1e7176d 0xa9e1e2816d03e6 0x318c11e82cf903e)) (q (w 0x313466389511002 0x228c46880b110fa 0x2432058c00f0022 0x7dc3f0881f18c6) (w 0x38c0ec81f903e6 0x8f600888a303b6 0x19d448782330859 0x1e5446987b90612))) (q (q (w 0x19142e983ff0cd2 0x2c446a823d0c62 0x1212211c00f11ae 0x318c167842d83ce) (w 0x21f466389511002 0x2354318823d0846 0x4445188d70162 0x261446b40b1801e)) (q (w 0x7640fc81f71492 0x228c44881db01c6 0x325211ec00f0022 0x2ec4c542cf87d6) (w 0xe9c14582cf06ce 0x4445188d1074a 0x8f405883af001e 0x108e18f8210859f)))) (q (q (q (w 0x3c00888a3059e 0x5dc4c542cf847a 0xebc00888a3074e 0xb3c43e8cc70162) (w 0x7e41f84459801e 0x198c3f0836d0dce 0x1f044c987a312de 0x116418486550f3a)) (q (w 0x25444008c6311ae 0x8f4167887d198e 0x19bc45180b1075e 0x2344322800f0022) (w 0x8f60ad86728163 0x213a167c6c30c75 0x2e7c65a445981ce 0x2c3c38944858c62))) (q (q (w 0x166c26289a88c77 0x186c2b74645903e 0x335410e461b8cda 0x1b0e26889108ceb) (w 0xc268859b1351 0x1e5607e86728db3 0x441dc81490531 0x1e762c68bce8533)) (q (w 0x19fa06ac01101a9 0x1acc25b43b5876a 0xc4c3ae46b391f6 0x20060088aee8f6f) (w 0x21661ba823506a1 0x216e16a81b706b1 0x19fc11ec1570479 0x216c1db8239046a))))) (q (q (q (q (w 0x269c1cd83950616 0x4438986910df2 0x1e5607b87948617 0x2246008827f13d5) (w 0x20ea468c7651691 0xae431548d39916 0x9fc1ca490d855a 0x104c26084a49223)) (q (w 0x1296398872508ca 0x188a4a6c96d15a5 0x25462e88a990ef6 0x24a24a9c24518dd) (w 0x116c522496f8022 0x8cc0738368930b 0x4e24e0c2d50382 0x249c2e5444d889a))) (q (q (w 0x27ae2a085c6924f 0x59e33d86ad02cd 0x28ee1f983f70a4d 0x8cc16482e5031d) (w 0x12d2164c2e900b2 0xcc42eb4a45881e 0x162c33543318202 0x2bbe20c8a169493)) (q (w 0x104429f84c1136d 0x2c3e2748b28960b 0x27ac2cd8c9314ad 0x1f7c26187ec93d7) (w 0x139c17a4a5794da 0x1944274a6d8b36 0x2cf605b83229667 0x172c2c584c51181)))) (q (q (q (w 0x162c5804bcf8b8e 0x313617d82e297ab 0x1fc263fcc7f1065 0x325628e8c8b01ea) (w 0x1a8265ccab11181 0x1b464046a18476 0x3064277850108ea 0x10e44ac856d0ade)) (q (w 0x26a43898a790046 0x13be0a5858d1532 0x21fc43d8b691109 0x135c3ad891896d3) (w 0x130c56f84d69903 0x32ee2c587e295bf 0x16562cc85950e49 0x197a2ccc15f15a5))) (q (q (w 0x4044494cd38bba 0x1a3c60c4cd7919a 0x19ac23f8b109833 0x11d42b74b118cce) (w 0x162454c89a90046 0x337e005800c99b7 0x2b4a670c15f1115 0x37c0d24ce581ce)) (q (w 0x5cc340459d8b3a 0x33be133836899d3 0x41267dc04308c5 0x19e416a41058d4e) (w 0x1a9e13b86188cf3 0x58a044c08906b1 0x2bc0b1c67b0d5a 0x15bc57e856c8d5b))))))) (q (q (q (q (q (q (w 0x232431888ca99fb 0x3416005875099ff 0xa82683c00b0e79 0xa8643888eb117a) (w 0x4fa684c58b11bd 0x16142c04cef99de 0x342e270871a8b03 0x13a415981b10ad9)) (q (w 0x57422f85708363 0x34361568c0688bf 0x323a687c1dd1031 0x19143f04d118476) (w 0x22ac57288ae8c8b 0x7740f187ce9a27 0x2d965b288469a2b 0x23ca68bc1e30fb5))) (q (q (w 0xc1a68cc8af04fe 0x1f4268dc2270456 0x20d2611cd151846 0x30b268ac8a100e2) (w 0x29540fb80e318b6 0x1bec2f28c069a3b 0x34860ee8a909a3f 0x2b62691c1e30fcd)) (q (w 0x2c3904ad98ba2 0x1f341818c029a4b 0x1fba693c1e303c2 0x203a694c1e103ba) (w 0x34ae69487f103ce 0x23c2683c8ed1a0d 0x154c3ff4d2d8832 0x34c626189349a5f)))) (q (q (q (w 0xb4c30682050aed 0x34922bbc2ef0c9e 0x154c3e64d2591b6 0x171c2e48d2f098a) (w 0x337e3f38cde9a67 0x32843f781eb0f9d 0x300c0f38d049943 0x34de2a987fa9a6b)) (q (w 0x20aa69cc59b1039 0x162c6994d3b8b36 0x5d40df883c9a7b 0x130c4844d3f8286) (w 0x35062e385c91a5e 0x350e0f181eb0fe1 0x350c3e881e10f99 0x351e61f8a789a8b))) (q (q (w 0x35263ff81e71039 0x7ac6a5c58b1005 0x79c4154d4d9976 0x352459a8d4f901a) (w 0x300c0f388249a93 0x139c4704d359a6a 0x354645a882110be 0x2d6a121c2570485)) (q (w 0x1334034806d02ae 0x230c465884f15a6 0x24a26a9c8b110ae 0xfc26aac753198e) (w 0x35660ff8d578606 0x1414569899f1595 0x267c4b34acb81e2 0x19324b3c505109e))))) (q (q (q (q (w 0x197a6adc64f17c2 0x141448787c30c82 0x24d425e89669abb 0xf341e58d2492cf) (w 0x1a9452b89269abf 0xbbc6154927998e 0x162c65d8d0911c2 0x1f1448b8ad29857)) (q (w 0x16145654917998e 0x2b2e2a181e114f2 0x7843e285431971 0x331c5654cb981e2) (w 0x2b2c4b38cb89597 0x3c42a181e1198e 0x32e63738ace9597 0x358611381970ba9))) (q (q (w 0x18c26882ef0db5 0x293c2c5874a8db7 0x307c5e7474b9a4a 0x2f3e6998d3d1976) (w 0x14e2699c3cd1ab1 0x171a2f9c3690be6 0x252c29b4c2b9856 0x30ae2a98c2a9a7b)) (q (w 0xdc54684510a6d 0x24442c588a4806f 0x57c3ed4a8d9a12 0x7040de80630fc6) (w 0x358e08b82129ab3 0x1d8e2cd81490ec5 0x24ba6b2c4c31a75 0x25d44704d678aa6)))) (q (q (q (w 0x32ec2688063115e 0x24cc6b4c5c70b96 0x130c69c46bd8d7a 0x34f26b5c5c70b96) (w 0x209a69ec42b170a 0x1f144654d6d9242 0x130c6a988a09adf 0x8843a54d539ade)) (q (w 0xccc4f784550446 0x172c25e8d530856 0x331c6aa85530b8e 0x354c2e5474b83c2) (w 0x354e6638d550b8e 0x2e144a58bd115e9 0x2bd665785e90856 0x174c57a85531aa5))) (q (q (w 0x1d2e07381e10e96 0x1c82129c46d04a5 0x154c6a982531562 0xb0c2ea81e1198e) (w 0x274028847297a3 0x31d42be8c2b03fe 0x12e425b852d1516 0x161402c81431326)) (q (w 0x213c5698965097a 0x154c6a9893514f2 0x39c08b874b17a2 0x331c00781e1023e) (w 0x13044df44739596 0x23ac46585930ce6 0x1d2e23e88bd10e2 0x230c42b88b116b5)))))) (q (q (q (q (q (w 0x172c3a584c3099a 0x28a3a5c9330b8e 0x2d6e1f683eb006e 0x34cc04e8cbd0745) (w 0x14e463a8a8b03fe 0xd9c06280c10be6 0x172c25e8a5716b6 0x142404289330b8e)) (q (w 0x154c0f0811f0586 0x331c565800f08e6 0xf840d38d46813b 0x31405c836707da) (w 0x2ed427e85a1150e 0x14dc287891313de 0x154c04e8a950856 0x331c00781e1023e))) (q (q (w 0x28a04ec4731596 0x2a2c0ff81a707ca 0x30405b853918ea 0x295c5ad8367018a) (w 0x171c2e58585097a 0xb5402081be89fb 0x13f43af89a712b2 0x1d2c0348509010a)) (q (w 0x47c6a980e901da 0x331c007847303c2 0x32bc11982c31596 0x34f2074c09d0ba6) (w 0x154c07440ed8bd2 0x3c04e85d301da 0x2762398acb198e 0x2dc1b483e1034d)))) (q (q (q (w 0x1c14371824f0182 0x161435e8c3f03fe 0x1b8a074c2c314f2 0x3a438287cb1762) (w 0x331c0f08a790b0a 0x3a6161809d08e6 0x14cc27ec7cb0e09 0x11cc04e80e90a76)) (q (w 0x2b2c66382c3001e 0x3a61138196813b 0x1fb43ed863115b1 0x45c10f41978fd6) (w 0x69a2f9c09d08e7 0x30ac54681ff075e 0xa4c2be8c750df6 0xc2406080b70f96))) (q (q (w 0x16142f983670e0a 0x1c4c53c89930d22 0x784663800f12ca 0x3a46b082251596) (w 0x276161809d0702 0x2722f9c2930df5 0x834657409d8aa6 0xda235ec1171ac6)) (q (w 0x1b8e1b3831f041a 0x30823a5c5e30be9 0x1b8a545cd071a62 0x331c00786bd16ce) (w 0xda235ecacb013a 0x24843f64a8d849e 0x2b344724ad9927a 0xc6618c8d071236))))) (q (q (q (q (w 0x39c56981431505 0xc7c18c8a8d0786 0xdb46b34319959e 0x331c16186bd0632) (w 0xfc218cc09d03c2 0x35aa35ec3c503fe 0xc1435e8d6f1266 0x1e6a493ccc7124e)) (q (w 0xe04114822508e6 0x249c07386e288e7 0x78404e83190702 0xc1435e8c74924f) (w 0x18c25c8ad90a5a 0x12f43d1814300b2 0x29e44948ad3109e 0x1b8c1c080e7126a))) (q (q (w 0xe040078473124e 0x2b2c0f08cc70632 0x10ac29b409d813a 0x8941248bcc8633) (w 0x2762a9809c8493 0x2302239c9291321 0x6f40388d1502be 0x158a296ccc70382)) (q (w 0x158e29985390886 0x22ac4578c370fb5 0x24ce61d88a4924f 0x32e24c8c1ff034d) (w 0xedc10e4a83860a 0x1ecc66a8b1b0cd2 0xdec1bc84cd0b26 0x24bc49a8a791252)))) (q (q (q (w 0x154c41f882d106e 0x170a565c847198e 0x2d6e4b289931aba 0x164c2df8b1b0c99) (w 0x182c1f882e916b6 0x1e8c074865f07be 0xdb41bd83790f0e 0x20dc663892f1252)) (q (w 0x34ac4238553105a 0x27441a8acb03b2 0x2b344214acb823e 0x331c2a988471596) (w 0xa7c6784acb813a 0x87433486cf05d6 0x13342c98cd51636 0xdec1bc89a70f66))) (q (q (w 0x1c4c494893514f2 0xd046388847125e 0x20b441b811f198e 0xdee2f4809d107e) (w 0x1ccc1d28cf5041d 0xfc418183050dce 0x34ac6a183c50fa2 0x210408f837b03b2)) (q (w 0x211a1bdcacb013a 0xdec4218553159a 0x24ba04ec09d198e 0x2742a9836d198e) (w 0x300c1e58d2a813b 0x218417780c886f7 0xae418340c980c6 0x22bc14c882a8573)))))))) (q (q (q (q (q (q (w 0xc2411980c91083 0x18c22c836706d2 0x331c4b389168193 0x18642e78cd0922f) (w 0xfc2565c27f090a 0x18c44684b67879e 0x2ec61be8983061e 0x182c3068cd50dfa)) (q (w 0x1e8c3d987970cbe 0x24bc4948a9916b6 0x20143fe87fb101a 0x295c4f78d68976b) (w 0x24d43a9868f097a 0x2d4c539892912ca 0xc1c68d82ad18de 0x339409b4a738586))) (q (q (w 0x6b40d380970286 0x3741068c6e979b 0x29e42c28bcd01ae 0x7f407483f114e6) (w 0x1e4468f83a294e7 0x29cc5e8c3cb079a 0x17a45da82c301d2 0x29ce1a08cc7013a)) (q (w 0x32ec169846d0d49 0x32d41198b5b0432 0x1fb43ed890d18de 0x331c16183071a36) (w 0x42453a4c2b85d2 0x2ed453ac2230213 0xd04663809d0bd2 0x8cc3538b52986f)))) (q (q (q (w 0x34cc61b8c6f0f22 0x2f441f882e91856 0x2ed40fe82c301d2 0xd04663809d0bd2) (w 0x2d6a353ca7303c6 0x3243e787ed0b36 0x94a064ccc71846 0x30fc53a8a8b0f22)) (q (w 0xc0c07482c314f2 0x1a9c064820107e2 0x331c04e85e9176a 0x1e1c6ad4a738682) (w 0xc9c49485bf0b26 0x204440d8d0516b6 0x29cc0ee882b104a 0x3a41f882e90606))) (q (q (w 0x2ed435380c90402 0xd04663809d0bd2 0x39c48b80b094e7 0x245e19b8ca3071a) (w 0x12f423680850141 0xaec53c8935187e 0xb0c48b83cf132e 0xf940648201198e)) (q (w 0xc3e18788d0932f 0x19a43058be119aa 0x1e8c3d987970cbe 0x2c042c989291532) (w 0x206440888231036 0xebc4cb81dd1056 0x2742f48bb514e6 0x1a9c30a8341198e))))) (q (q (q (q (w 0x161460582208d4f 0x331c1838a79056e 0x9fc52749978586 0x16145e680dd180a) (w 0x265c6998a790c32 0x32bc11983f105d2 0x7f407486a70ba6 0x331c04e85e9176a)) (q (w 0x1ed468349978682 0xebc1e583cd180a 0x1a9c07489970f6b 0x2b2c3f54997998e) (w 0x18c43b04a738fb6 0x4245ad85bf0c9a 0x293a615c9290f0e 0x34cc6158c051596))) (q (q (w 0xba430c8d1914e6 0x174c657823307e2 0x1ed40f181fd01d2 0x17a45da80e9132e) (w 0x1a9c1a08cc7013a 0x20a456588188f6b 0x265e30c8d190b36 0x50c19280c518e9)) (q (w 0x16422c81bf06ce 0x245c1e782bb0142 0x12f44cb82e907e2 0x259453c89350d1e) (w 0x3a42e98caf0466 0x1a9c3da80c90402 0x331c04e85e9176a 0x27ec1f842bb8682)))) (q (q (q (w 0x2b2c49482e90f66 0x20ac41488190c62 0x32410082bb03ba 0x3a45da86a70f6a) (w 0x17a404e8cc70682 0x11660888c788577 0x1a9e0f180631381 0x9f4054801d0aed)) (q (w 0x1a9c0df884f05a6 0x78c03184d105de 0x24a43c385e90682 0x1c4c4d389650d1e) (w 0x15de27a876e803b 0x16ec2bb85c11a81 0xf2c1f882e91ab6 0x34cc0ff8c03064e))) (q (q (w 0x1d4c3c3801d0f9a 0x3a463185491252 0x1fcc15d853b198e 0x27440687fb0ffa) (w 0x5244a68298803b 0x1fec00e8d290fde 0x2c200ec09d198e 0x37419245778a82)) (q (w 0x4441c6813b199e 0x1ed629d81fd0aee 0xc9401a83390279 0xe3429b8ccf0852) (w 0x14ec2a0800f0222 0x3a466382bb003a 0x4ec2898734827b 0x10a6088838d0a66)))))) (q (q (q (q (w 0x1ed409e82010aee 0x7615d853b003a 0x288209ec2e907e1 0x1e1c40682bb8c02) (w 0x331c3e688091252 0x3143824735813a 0x1ed6088838d0a66 0x150400781111519)) (q (w 0xc1c1568b52801f 0x17ca48bcbd107e2 0x7f44a6c917044a 0x742ea87350192) (w 0x1ed42bb40c98586 0xb0c06487b58a76 0x3482064c01d0e6a 0x1cd63f7829912da))) (q (q (w 0x15240ef862f0745 0x17543008acd0cc2 0x1a3c39a8d33101a 0x25943c387a30f66) (w 0x1ff43fd88091252 0x331c16188050fe6 0x1cd6064801d013a 0x89c112830516cd)) (q (w 0x265e1278c6e92db 0x17ce2ea8d330be5 0xcdc1f8829316a5 0x25b456789970456) (w 0x1cd410085d50be6 0x326064801d0586 0x9fc2e884851019 0x2743fd880b1012)))) (w 0x1fa22f9c01d0192 0x23c445588ef0db6 0x1fb431884d88db7 0x7358fd6)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,95),(4,14794586003383372562438),(5,1026919682631073939),(6,9799073808),(7,569508035411269249077737103422),(8,516155),(9,3383631),(10,2892111),(14,571984519989683831984670236703),(17,3416411),(19,2842967),(20,1058449279075877039),(22,3122240455364105195389349438561857214248787978),(27,7932933209995349246089),(28,50031940075545),(35,968388282987126926),(36,8412566580757278351528),(38,2744607),(43,111611974221965),(68,153521189446292954884379688974),(69,3167086949730206889318536343312767618132377617),(70,101167351988383),(71,12215115830),(77,53199082463666751791022216),(78,824245599536013337),(79,102816082641057),(88,1753174),(100,581888040303966874183863230495),(104,66196621656182437750923407),(105,986405979695562898),(106,1414163272303042586),(109,54710239738186688332193936),(113,102816552321087),(116,1040433780853498025),(118,1040455773166624918),(121,25577393810342749760629556947743772732714110763015),(130,118477903405421912725274630),(132,828762948898070675),(158,103366442352689),(162,123615100178952994481725446),(177,1338782645162543749576811622776838),(178,3481935),(179,1825580289944514897476308764278790),(180,1825580289944514906483508019019782),(192,8043627195683057156252),(197,3514703),(199,95663820357678),(200,7822270766548872503442),(201,703177750965524787600633831443),(203,109416420589099138821775376),(204,1040432130981970062),(216,7018560502263500538523078550102047),(220,1035947767908458579),(221,1612350795918393382),(228,846779546229465235),(229,8523413693780991590574),(230,6899802946929194852494),(237,12215107647),(239,517290344499812282291368438128129390092322),(257,1196067),(262,1368210),(263,1400978),(264,1466514),(265,1859730),(267,12483444794),(268,3481903),(269,3416379),(270,14905419600110310195234),(271,1384594),(272,1417362),(273,1482898),(280,194620672491619),(283,1612345298024587305),(286,117570471193471488694116358),(288,10847144907794660253702),(289,10847144912193310744582),(292,8523422685585540047017),(294,100067236446375),(295,126455515512999),(296,126456052383911),(297,8670987648569691291822),(309,4169450601098382614545),(320,2170465435547780508135207559380998),(322,163425616307353245215308726278),(323,10994736874783114616842),(324,6126025544605040431963892701560870),(329,102266259734699),(330,128654538801323),(331,128655344107691),(332,32438948716573),(336,33853022344527157685223464),(339,12550660253),(341,3121499),(345,1540281106246066198),(346,103915594293390),(348,1067450430144184464),(349,1657386792191909905),(352,7504754027470744540681218822570018),(356,423372453121941519),(359,2271899778577775211286597128749090),(378,12987016785231180177425),(389,16617256657240110539194005292897812511),(391,14906635601700406648885),(392,93694038682141518159069203),(395,11289668611578937106450),(396,1040450275608486038),(400,102266796671155),(401,100067639189650),(402,102266662445202),(406,103366643630131),(408,215420307252143256309569151002),(409,1040449725382910154),(413,846779546699481258),(431,824254399991488558),(433,16617053857906804222971016431100248089),(445,57128091413444193608278040),(454,968375087236792473),(461,3468267141473241481242),(465,8707921672960638042284),(474,960671695881713977011655163933),(484,68915671624569631903293594),(488,203416228552791),(489,824254949747777678),(490,8412701705241055862938),(494,3394610785512998567962),(495,851272699154243614),(500,6936818038314403881103),(509,11678138414),(510,2580767),(511,127008761110703),(512,14499591248083033849922),(515,283757564997640217),(527,12027664488512367419398),(528,1540281106246066246),(529,12550856883),(532,65289927187904618030137497),(534,3984893071327114797081),(546,12349530278),(550,65289705903524282327285908),(551,13060772240176380764199),(555,2028466291749516073564784185065478),(556,534855083523314635301201322128),(559,104576031423285595711201291),(560,12175256455500821782538),(561,12175328513094859710474),(562,12175328519691929477130),(564,25300926524),(569,468426044199125048),(573,6862873393145009618976),(576,1630361895557636173),(577,986404327542382734),(578,4169446099700865785898),(579,4169432586702557544465),(580,1026942225639629000),(582,828762947488833683),(587,783713753920839726),(594,4549806655356813774616205968754182542806499338),(599,1040450824827379878),(617,1466519),(619,1585329197416046624),(620,1657386792527913008),(621,673463562802440916150167601159),(623,1589820702147141654),(627,7159970394764458243223854151647261),(631,16617256719139228381888243724464676893),(632,12470404365078758055954),(633,69823878784448976383066262),(634,1040450275608486035),(638,8486452635694632648854),(642,28186492990),(644,12282151058),(645,1026940026482163865),(646,123615100291544634567647238),(652,7969898747490334834833),(660,8412692696942356586638),(662,47524322924691855586246767918727815190),(663,118761685827751),(674,7626465818368345271652420231168034),(680,6899911046514726871070),(685,14564376781),(687,14564376728),(688,819741997224173593),(689,968390482211307670),(698,14832787611),(699,1753177),(700,8523422700980246069390),(704,986403780672307293),(714,15052993575241854238749),(716,28413114347620815381717014),(718,66196547657538609962229900),(725,15975159617400802197518),(732,231453774987314),(738,232760536037201906718929584153),(742,203415154548791),(745,1917155),(746,1884387),(747,10551929453568162258970),(755,2007252),(761,460569311954083718492523454495),(769,2292182187879306143307823480897570),(776,13282160193960348811304),(777,15638003880),(779,1032553831167950338314889551954),(780,3468267135425726201894),(781,7708172336237054321208571025776666),(797,3468267142023601274906),(798,203416832630834),(799,15906472108),(802,529885490234193407072264503328),(813,1053944579131490446),(818,128658363973798),(824,28454928446),(825,14351864145614343323654),(826,247616118039010507887974088738),(827,14499438098204019736582),(828,3468267134875634810894),(829,14647012050793696149510),(830,10604396574),(831,14315123789751604543522),(832,13825622094),(833,14942159955973048975366),(834,15089733908562725388294),(835,15089887040847405711394),(836,27985150012),(837,279806791001833873881163767822),(838,1914089222441615402),(839,3514655),(840,3547451),(841,7600864798369817772176),(842,129207784546474),(843,55501394696090505583584128617675096094),(846,3547409),(847,968361891486441614),(848,31133308122215975332732942),(849,932341340871843994),(850,927828394320977935),(851,50184158065644464861394410762706083857),(852,3547417),(853,3449143),(854,1683603422718953213516427619811334),(855,10603716638),(856,3547421),(857,995409330659524750),(860,1053929181136314398),(861,1396148323769171990),(862,842274297200484497),(864,247605237042488134778759692312),(865,12987016786332570877969),(866,14794739135668052885538),(867,15089720410960399024158),(868,14757679017633627095070),(869,27985068082),(872,3350823),(873,3186987),(876,508940844901048337),(877,579425458483023179675884445727),(878,8523413689382676512911),(879,100949106390486919353589774),(880,986391133402873998),(881,102816686727318),(883,8412557571359201697937),(884,932333094467453073),(885,14757656497436332810258),(887,932356186829086879),(888,227808473500905415388657041430),(889,1058470170803519662),(890,128655344099469),(892,3547447),(893,129207784276138),(895,3350841),(896,21140045884),(897,86322065391674),(898,8486340044054076768402),(899,981902926938300506),(900,1062978719844098255),(901,247606446115881701997610811420),(903,2007257),(904,15384998937023700680724),(905,28991799358),(906,1026919682966675598),(907,1196099),(908,3187015),(909,2028448957264014187361744988487686),(910,3219811),(911,1657386792192180272),(912,14630928474),(913,14942313105852063088706),(914,15052993570294320398402),(915,3219787),(918,3187019),(919,1196133),(921,810742502202261534),(922,13577857559734784491536),(923,986406526565638286),(924,3187027),(925,15436234854),(926,1196144),(927,1040432681274695830),(929,28413151371729298604163094),(930,3514711),(932,3383643),(933,127008962789574),(935,3514715),(936,10470178844),(939,1035926881885814886),(941,3023201),(942,423371354281492506),(944,15704670314),(945,4169446078257234698269),(948,203416228290615),(949,8375655076012326510764),(950,3449191),(951,10201743384),(952,13355924648408021327914),(953,1040455773099507878),(956,1697916440328028202),(957,3416427),(958,3481963),(959,986399381686542483),(960,24832139314),(961,2271899778577775247328590166507564),(962,18777373914182837798235526788827840541),(966,3481969),(967,968376734960574611),(968,124806650757288),(969,4169450606598625550368),(970,117570471175457090184601610),(971,3416435),(972,3449203),(973,69823878640316744065187990),(974,12765570287405265018909),(976,396364600662482975),(979,34638374608921),(980,124829265653040831970082903),(983,225331384312137681361747558431),(984,11584965139944509423645),(986,69520097645399545927114841),(987,423371354281533466),(991,153824247064411084213812879021132482871325),(992,3383667),(993,59379936886846),(994,28412671625756449282711574),(995,259998541189180248672323338274),(996,3800439155134609088574),(997,1035943925054292115),(1002,1053945129088696474),(1018,1040455772025569454),(1024,3468397757407911215133),(1033,1053958323832209555),(1047,118211795427475),(1056,837755300114481183),(1061,1040455770481934478),(1063,3468267126628559273998),(1065,8412701699742960402574),(1066,4169446097500903030832),(1068,11437260579116744564777),(1069,51513710277886982325783510540131491867),(1070,963869287847886934),(1072,12987016786332369551377),(1074,423386199232012313),(1075,1876114),(1077,720663362091032723),(1079,824246703410593939),(1081,409875399074832409),(1096,3948026603128125538351),(1128,1819657666223194162),(1129,7896026205551489368087),(1146,1504246261309063238),(1147,1504264403250921542),(1148,125359158403281),(1149,113813011112078),(1150,91276186993368266130579473),(1151,3383655),(1152,3383583),(1153,102816686727327),(1154,126454038577241),(1155,1035911484763086937),(1156,10201464921),(1157,1058459725644046478),(1158,129206173704365),(1159,3449209),(1160,94904624722236330264117295),(1161,119311240405144),(1162,12617969311018801094687),(1163,4766925861977739339129945073098896),(1164,1657386792527921231),(1165,8412557571359201657000),(1166,941309503034032160),(1167,423386748853616672),(1168,206715770167384),(1169,8486484160886587252763),(1170,102815008776282),(1171,69520097465206624779436057),(1172,27716730942),(1173,279253416822382614),(1174,67962582269071984779177599206112215050),(1175,51682952593464),(1176,409871550716837919),(1177,981886983817895994),(1178,423386748853665824),(1179,1026919682631073959),(1180,8412701700842472407194),(1181,837756402579406875),(1182,126453501706321),(1183,4169450608248899387440),(1184,86871082934302),(1185,3481959),(1186,3948067154217207840806),(1187,57180913385528),(1188,1058466873409683663),(1189,1040456873416532166),(1190,581900129635954509170598977680),(1191,8412692695292820635790),(1192,3948067154217476276266),(1193,6863017558368784343209),(1194,1026937277300465809),(1195,23690149944),(1196,3547423),(1197,1058448728514674830),(1198,91277699689437103546294314),(1199,842274297670213779),(1200,8634112156677162000526),(1201,119857237327965),(1202,28723363902),(1203,512535589267927181821313540118),(1204,87971601735822),(1205,8412710711340798935190),(1206,6863017550670860615825),(1207,27716730939),(1208,1585318751786762269),(1209,968361341260849176),(1210,10551947470165694996494),(1211,8634058125027915120782),(1212,91277847263391892245962766),(1213,968370137823633550),(1214,117659421843502),(1215,1396148323836420134),(1216,29922832695026112912244742),(1217,208914457518133),(1218,109411771653779054783848495),(1219,2028392006581302911773276692037642),(1220,118209916428351),(1221,14362493014),(1222,96218408689806),(1223,12215009334),(1224,8117414155484147122321),(1225,3514721),(1226,2892123),(1227,69520097645399546329940136),(1228,119310770569368),(1229,15906513068),(1230,2810167),(1231,3449175),(1232,2810143),(1233,3383639),(1234,12765628834200219279389),(1235,3547439),(1236,423388947876921376),(1237,64987511112381206024683534),(1238,990912328102273181),(1239,1058448728716075162),(1240,11437260581316103290902),(1241,117659958714422),(1242,3383659),(1243,3247018814125625311254),(1244,3416445),(1245,932341891634380959),(1246,508965588677886026),(1247,14315123807345938333762),(1249,842261101920067731),(1250,414375149874446361),(1251,232759023588511171590498803726),(1252,932341340804694166),(1253,56826228947475102713512088),(1254,1504264403250921486),(1255,8043492043707663343646),(1256,101717040799896),(1257,409875950441381944),(1258,1058470169796755610),(1259,208914390417453),(1260,279807093823638639888784769041),(1261,968361341596418201),(1262,1053962723422486682),(1263,8080642281020750913695),(1264,8486484158686758821927),(1265,819742004069523484),(1266,1657386792527913033),(1267,113812742193233),(1268,34638307500057),(1269,106393072887286448725352480),(1270,87421711761558),(1271,1058466322915647686),(1272,1058472369826775214),(1273,6862832853051513225232),(1274,25233383449),(1275,57181181771826),(1276,91277847263391892178780174),(1278,119308287082633),(1279,27506014208585616442236954),(1280,120406858768467),(1281,10551947470165694996502),(1282,121510196510876),(1283,11437260581316170539030),(1284,100615985487958),(1285,990912328639144095),(1286,986391134678106271),(1287,711652307833905182),(1288,102266796392511),(1289,981886985562701887),(1290,87421510336535),(1291,13208332681418425950255),(1292,25502253085),(1293,1058466322848465038),(1294,986376289995923603),(1295,102266258841655),(1297,1693415589211209784),(1298,104576031423286146071388186),(1299,96216797241383),(1300,1058448728581857422),(1301,1657386792259026961),(1302,986406526632845459),(1303,990912328639144093),(1304,129204025663563),(1305,1666385743700254775),(1306,986406529451647123),(1307,8634062628074900676755),(1308,68916704763853643288092819),(1309,1540282755446235158),(1310,8486488680436113522835),(1311,990912328639144083),(1312,414381199335882778),(1313,1035927981598785678),(1314,936862535503691847),(1315,1058470171944501402),(1316,25502113852),(1317,788222854663643278),(1318,102266796490815),(1319,837768498281513018),(1320,247614002861602096447494873094),(1321,12416393279),(1322,100067236364351),(1323,13825605713),(1324,1540281106178449430),(1325,1058466323049865370),(1326,1711429987989159996),(1327,990912325216297107),(1328,1035946125889749142),(1329,1657386792460615728),(1330,1040457423172321486),(1331,85769423659067),(1332,1026942225639637192),(1333,936862535503962271),(1334,279804675270910537041755480081),(1335,120410617782426),(1336,4169446102999400841278),(1338,101167352160409),(1339,833266548055834670),(1340,423388948413792288),(1341,3468402267056396288026),(1342,3948017612972844769342),(1343,50033282596926),(1344,2028466290842674116885172300431366),(1345,569521333742904006832557506705),(1346,986391685037965471),(1347,1040449725315375251),(1348,1630365194696540234),(1349,510085704193895949347737550880),(1351,190221619118106),(1352,86441664356061815668711446),(1353,1053929181807484958),(1354,1040449725517127830),(1355,468426044199272480),(1356,27918057534),(1357,846779546095444138),(1358,262466865186225991416331452422),(1359,716156463458951310),(1360,968387730009694353),(1361,8670987648019868377263),(1362,1058466873409659027),(1363,986376289995956366),(1364,1585318751183118368),(1365,12765561280205473407007),(1366,93694961032856553415655455),(1367,423386747645460509),(1368,50033685151776),(1369,27649736764),(1370,8412526042313250930856),(1371,87421510402081),(1372,11745247374),(1373,3468267139824309649430),(1374,3468379733113528795161),(1375,113813010128967),(1376,120960976576539),(1377,788217906391629969),(1378,4169446102999266689103),(1379,4169450606598021529670),(1380,15975159621249294188566),(1381,4685652600452838186421682975408175),(1382,508963389050650686),(1383,8486331036855090659496),(1384,102815746965650),(1385,3468267126628559306774),(1386,1612350795918622790),(1387,28413151358217949630693398),(1388,13872987450514621472784),(1389,102816283861146),(1390,3039575),(1391,4169432585602442068000),(1392,119857371389982),(1393,232760535631337505000222089233),(1394,206715770167352),(1395,8670960626971926970414),(1396,465521978694990563564387024926),(1397,8707921672962785788108),(1398,819750799357239312),(1399,108202661326189092844003375),(1400,1058466322915647630),(1401,12322934004626561294410),(1402,8523413693780991475863),(1403,1612380482799722594),(1404,86441110967250403264249873),(1405,100949106390483070995275783),(1406,247615513981987629636415406086),(1407,227808473537925018619830550550),(1408,51683221028924),(1409,23690313820),(1410,391856603189739542),(1411,129207784677578),(1412,129207784538314),(1413,118761685827607),(1414,1540278906819895321),(1415,1558295504687980573),(1416,7707592979996658669261298575409218),(1417,1058470171944542317),(1418,101166882226237),(1419,990912328102273183),(1420,1715923141249400864),(1421,279807395206457740615961870370),(1422,508965588677574704),(1423,62871559107391442738356366),(1424,1657386792460812367),(1425,2068998919981883390543564107759622),(1426,1058470171944542412),(1427,118761684885527),(1428,1558295504352436253),(1429,103366642786331),(1430,14462706768234112671750),(1431,6775131975356348764950071230414920),(1432,127558852821031),(1433,28412671625748202878320657),(1434,508957341333971006),(1435,13873572900874933174344),(1436,972895731106177177),(1437,508965588677656632),(1438,100067639189653),(1439,1693555777614774313),(1440,100065961238582),(1441,208914793455708),(1442,423388948413775904),(1443,508965588073939006),(1444,1666526482799575090),(1445,12322848430735546228806),(1446,67963555842068352477073370509482319890),(1447,990912328102043805),(1448,990912325216346195),(1449,129207784317098),(1450,14021182882811786952749),(1451,127008761258150),(1452,842273197286178962),(1453,508958441114107966),(1454,783714855579664412),(1455,85772108242972),(1456,24898142268),(1457,990912328907784394),(1458,711647909250457630),(1460,846820508149536202532567310382),(1461,8634040113378721489070),(1462,129205167038618),(1463,202317723664461),(1464,24832008242),(1465,13651581526872230944925),(1466,120960977158219),(1467,1666526482799575122),(1468,8634067138824441004186),(1469,12987232991551754584094),(1470,10551929453568162258958),(1471,1026942225773822109),(1472,1044962122311327951),(1473,8560329705972183711912),(1474,125908511481958),(1475,86866855059486),(1476,34156139324219942154534929),(1477,990912328638898323),(1478,990912328974442643),(1479,846779546498138282),(1480,391857152744218649),(1481,2028384577127457100133599765872650),(1482,53882378666046),(1483,127008761233513),(1484,53882244268082),(1485,87971601760283),(1486,1040455773166624934),(1487,1914089222441812010),(1488,932332544577454225),(1489,1058470171944599759),(1490,6937391252185562137352696987500616),(1491,932333094467485841),(1492,1058466323519676623),(1493,990912328907743437),(1494,842260551761551502),(1495,262473514573395310948597170186),(1496,549959450779300402552326236245149429858328),(1497,968375087236792467),(1499,396351405851672605),(1500,8412701696994047139994),(1501,203416228257845),(1502,423386747511218193),(1503,51681207746589),(1504,127005338452137),(1505,932349038459986065),(1506,7600770183740147687454),(1507,103916399476766),(1508,111611974123661),(1509,1058472918575866025),(1510,20097744033825811472667717183574595084130407677983),(1511,106393515834328600525127712),(1513,1711427238203187229),(1514,51683153920060),(1515,819742553893199926),(1516,819743103312715800),(1517,8117513248419844145206),(1518,87421443301430),(1519,25502916700),(1520,34156176267245487659581474),(1521,122407096840658888262115334),(1522,208913383776285),(1523,842273196547989558),(1524,1058459725644292241),(1525,986403780672577695),(1526,102816485294234),(1527,819754100107386934),(1528,986391685037899933),(1529,824246153184993304),(1530,127006881423459),(1531,1058449279075868826),(1532,12214255646),(1533,100059182276625),(1534,262466865186225991416331493382),(1535,120960977551507),(1536,1044962122311000233),(1537,810742502202212376),(1538,1053941280395296874),(1539,1026919682631098536),(1540,851280396406726710),(1541,8117414157133615882380),(1542,1040428282691272873),(1543,851283146125410358),(1544,103366643761299),(1545,1058470170803527855),(1546,66498447071048940483936400),(1547,101716369547318),(1548,129660651740331165289259022),(1549,8523422699330979070151),(1550,227055728476210),(1551,119856968712281),(1552,927840490828922958),(1553,86871888756769),(1554,8486430115490425069607),(1555,824250002012627091),(1556,837753099548024890),(1558,102266259095598),(1559,102260017848378),(1560,1035947768244101210),(1561,837755302798901281),(1562,116010960453811),(1564,6863008549519725232191),(1566,1582191371073917348503010435743750),(1567,14631010397),(1568,23689879577),(1569,12349530258),(1570,100949253964441708053258310),(1571,968361891486474387),(1572,118209782210706),(1573,414365804092719129),(1574,788225053955334286),(1575,100066228953135),(1576,103366643630231),(1577,7600878270131204579382),(1578,26599578125317124093378585),(1579,1035927977034801206),(1580,3357703786013250527258),(1581,102266795712559),(1582,6715425585332479049791),(1583,27808540869951695685419030),(1584,96768767647783),(1585,14362542169),(1586,963883580156223566),(1587,972895727415115923),(1588,1053925882802675799),(1589,842264950210740366),(1590,7969822202789947965529),(1591,837770698043064486),(1592,86871619870750),(1593,846820508149031752095234646038),(1594,115459191160925),(1595,109412682432649),(1596,534855083523247076908274466960),(1597,113261912137782),(1598,65288783476248604570755208),(1599,7600878300365559554063),(1600,4169450606598893985824),(1601,932325396946477102),(1602,932325396946477086),(1603,1026919683100868776),(1604,87421509361679),(1605,963870386016215063),(1606,8633913996085943459883),(1607,1612347497450889254),(1608,8670996655768945770638),(1609,927827294809628700),(1610,6715326495140123959319),(1611,118761685925911),(1612,96768767614991),(1613,119857237606493),(1614,129207985979598),(1615,85771706040353),(1616,85772108693537),(1618,711654509138894875),(1619,824246703410618515),(1620,6862891406993494630427),(1621,70730646931632093518160014),(1622,7896044219949998620695),(1623,127008760987814),(1624,8375655076012326510763),(1625,896335087443214807461178212459),(1626,28454928443),(1627,103365905481785),(1629,119856431865872),(1630,15906209933),(1631,118208976855191),(1632,846779546229596311),(1633,539805937133561809179447034001),(1634,1666381895745101879),(1635,10603716655),(1636,13355951674954057474095),(1637,56826413437437686773571754),(1638,927841589534507071),(1639,118761685672083),(1641,25233760344),(1642,1824012830908153922),(1643,8043744286519219970071),(1644,846779545021571226),(1645,3468397755758845100058),(1646,129207784399023),(1647,810742502202146832),(1648,6863008500583537827867),(1649,109415461452999943349174379),(1651,1837523629790265410),(1652,986401578629161038),(1653,3383358),(1654,208914793455676),(1655,65288783485260751829147798),(1657,846779546430816403),(1658,846779546430840979),(1659,15089887043596923011106),(1660,10847144907794660253719),(1661,12175328513094859710491),(1662,57491139291418512707297923604708278278),(1663,128656685768782),(1664,127005942538415),(1665,14943574126943476973634),(1666,8412526040113757782044),(1667,98967590600816),(1668,128657491050589),(1669,16617114722467984875198678134427828230),(1670,1026919682966642856),(1671,837755296490463263),(1672,13208350699117684908079),(1673,1693479916211224632),(1674,7600896314764337471503),(1675,837748699420696607),(1676,1053944574902657067),(1677,99517682008208),(1678,819750799961473087),(1681,125903745327135),(1682,981883686357368922),(1683,6641625096038660710431),(1684,85772107784223),(1685,86871888822305),(1686,1035889492785487943),(1687,113259898937422),(1688,4169387547407145222176),(1689,101166680875153),(1690,6641602578040793268257),(1691,102264782659642),(1692,113260167405646),(1693,10469900381),(1695,47523694051143133790194472301361365006),(1696,12987435652983955357728),(1697,86871619411985),(1698,86871620321313),(1700,62265435778902126678753313),(1701,119856968736792),(1702,981868291314917409),(1703,85772108431393),(1704,874051559948482032912495738943),(1707,846777896626552977),(1708,47524322875161557932398246693529968662),(1709,911158024167857324240708960290),(1711,981888633891168346),(1714,85768148754511),(1717,106393072887269406295130144),(1718,13872987457113369018396)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2514915 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x270615d8d190d4d 0x27ee4558299104d 0x22ac4778763104d 0x16fc5e6476391e2) (w 0x23bc5a18a630b0a 0x24a43d9878711e2 0x18f44794a2185d2 0x28843da892114e7)) (q (w 0xf2c06e83f1060e 0x2b3c4cb83090456 0x24a43d181fd0586 0x65a510ca990f2e) (w 0x23ba0cbc6db1382 0xdf236dc8f119da 0x19ac66a83290dfa 0x105c566892f14e6))) (q (q (w 0x39c0588a3b0a4a 0x1ecc1a08367071a 0x2a643cb89650e8a 0x270649487a319a6) (w 0xc941b080d7026d 0xebc3da86db1382 0x31bc133826307e2 0x1ecc510822704aa)) (q (w 0x331c16181fd1252 0x17cc00e80c9013a 0x269c3bd819684ab 0x1c4c54c87870d1e) (w 0x324663892912ca 0x166c6b64197803a 0x1e8c007832594f2 0x17046b6400f9252)))) (q (q (q (w 0x1804327800f03ba 0x1e1c3d1879714e6 0x1d8c17489291532 0x265c184833707e2) (w 0x65c100896d159e 0x331c16185f304aa 0x2a3a007c01d0192 0x11b430c883d0726)) (q (w 0x243432a823308aa 0xc1c34b85cf18de 0xb0c48b8d1b0572 0x1d3c65a81650432) (w 0x211454c879712ca 0xba441a88471596 0x3a41ef81fd07e2 0x3c663809d0fe2))) (q (q (w 0x34cc53a8732803b 0x3c04e87f1003a 0xee4580401d81d2 0x331c00e880f0b36) (w 0x2b3200ec00f106a 0x1fc416188470f6a 0x744218cc7013a 0xc3c58d400f801e)) (q (w 0x1ecc580866919aa 0x7654c87971252 0x32610e8b1b1a05 0xecc4c186310039) (w 0x1984300860d0192 0x15242a787a30f66 0x331c406892f1252 0x1ff43f9880506da))))) (q (q (q (q (w 0xe041bf8c030536 0x27400783830ff6 0x2a445018820801f 0x35ac69d8a78803b) (w 0x1af2074c9290ea6 0x9dc1e441979506 0x18c36186a71a7e 0x7241114255998e)) (q (w 0x34cc373879b1806 0x201c12a87cd0d7a 0x1d4c4038249078a 0x269c4b2868f1252) (w 0x2034663800f0e26 0x11b41994249813a 0x12f4631880b1a82 0x29e45a388030ea6))) (q (q (w 0x166c27789291352 0x331c40682490fde 0x2743fe87f3100a 0xaec0cb87cc8493) (w 0x331c16189290f0e 0x20344048807001e 0x1c246a04197813a 0x200c3a9862f1016)) (q (w 0x13bc49487c3168e 0x65c3f7859b0baa 0x20146638249101a 0x92604e87fd0fe6) (w 0x9561478c110edd 0xd6c15cc703074d 0x174c5a38caf0b16 0x20341c582551016)))) (q (q (q (w 0x166c1dd8b0084ab 0x183406482550fde 0x153c3d187b30cc2 0x331c49789290a92) (w 0xdb43fe87f3100a 0xe0460183c30536 0x2034007824906fe 0x18044a340c9813a)) (q (w 0xdb440680c91012 0x32604e8cc70492 0x1b9c3cd8cc106c9 0x9261e283f11a66) (w 0xdfc1c082551805 0x78c3e688070492 0x95669483c503b2 0x18040cb836d128d))) (q (q (w 0x34a440682551012 0x3c04e8cc70192 0x65e4af8c428193 0x32600780c90706) (w 0x22fa12ac7350fd1 0x24a43a989eb0c8a 0xc3e107862c860f 0x34ea1e4c8251a09)) (q (w 0x29e449a8ad909a2 0x207a2f9c9290f46 0x15043f088d70db2 0x2c1c5b145f38be6) (w 0xfc2322c40908d6 0x298a34bc3c503fa 0xf0c6ab46a7927a 0x1fc41c185508db3)))))) (q (q (q (q (q (w 0x3e064800f013a 0x9aa04ec59b1925 0x150c46b40c98c62 0x1344415426b901a) (w 0x297447045518f9e 0x12f425c8a568ec7 0x201e63488d48f6b 0x22fe3fd85431145)) (q (w 0x207e3f78543103d 0x22b445782ef0191 0x29b2064c7fb0fb6 0x227c45388511a6e) (w 0x166c2a8490d8022 0x251e53c8935122f 0x253610981f31299 0x7cc4b6cca71885))) (q (q (w 0x14ec6364997801e 0x265c650800f128e 0x7cc653894c932f 0x22bc064890d1032) (w 0xb0c4cb80110fb6 0x7e44b640c9801e 0x2efa486c00f0192 0xee410b87510022)) (q (w 0x29e24a6c2170ea2 0x12344a6496d9a92 0x32400781f9121a 0x3240fb808c8193) (w 0x249c3fd40c9801e 0x32846318946891b 0x20c5438508921b 0x93e1278c26924f)))) (q (q (q (w 0x1cf4300801108e5 0x24ba239c73b042e 0x20624cbc2170022 0x101e00887fb080e) (w 0x7524e0c3ed0191 0x249e08c81d1124e 0x251a510cca7132d 0x318c5108ca1080e)) (q (w 0xdb400782c3124e 0x249e4e080c90706 0x93e08c824f0e09 0x12340088a211219) (w 0x2704493824f18c6 0xe0c1b6800f0586 0x101a127c0c90702 0x318a203c0111866))) (q (q (w 0x7e46538a211892 0x30fc03c896c8e0b 0x44c437817903aa 0x93c382840703f2) (w 0xe0c631836d001e 0x93c382894d0192 0x3241b68383001e 0x14cc29d892e921b)) (q (w 0x46462481d10186 0x7e43828407121a 0x3241b68383049e 0x1d0c39040c9801e) (w 0x93e08980e71412 0x25ca15fc2bf1979 0x4345f94705821e 0xf1e1e38cf4921b))))) (q (q (q (q (w 0x3252435c1ef10d5 0x441cb49278682 0xe660088398872f 0x1b221cac0110729) (w 0x4436346c98022 0x1ec600887b08d8f 0x1b7a4a6c01112f1 0x16bc62245b38b66)) (q (w 0x1e762d2879c8dbf 0x72222fc5b108bd 0x8ac06d41c9817a 0x16c62d48aa881b7) (w 0x2c7a361c5a50d85 0x81c5c949738882 0x261e103898692f3 0x271a3c1c5df0f05))) (q (q (w 0x177c16745b58b6a 0xcc61ec8330859f 0xe6a350c3d70d41 0x169c2e2439b8022) (w 0x16de2db87c48b8b 0x1d0a31dc0110c75 0xf5c04447438b4a 0x169e2d389ea8113)) (q (w 0x216a0d8c5ad0361 0x23646a845ad87b6 0x13be2d284ee8f8b 0x2a9a42dc1f70d3d) (w 0x19bc68e49c183e6 0x36e0f980da8cdf 0x21624e3c011140d 0xf64556485987ae)))) (q (q (q (w 0x281e2d78a2493d7 0x2f52488c0111221 0xf6c2db45a58b4a 0x16be2d78cfc8b6f) (w 0x13ba252c5a90949 0x131425444ef83ba 0x14263c785088b53 0x83a504c31f1885)) (q (w 0x29cc47841138226 0x28962688ad89443 0x13ec288840916f1 0x28241d344fb93ba) (w 0x1f12288c0c907ce 0x318c4a385c707ba 0x7dc0fc81d90162 0x14440bd8c3f0286))) (q (q (w 0xfb400781f30192 0x144627480b087bb 0x282665089c3193d 0x7440868c63049d) (w 0x2494520898a821b 0x434127c14302ee 0x24340f387509483 0x43253ac1d110de)) (q (w 0x30fc127410d987e 0x32400783dd021a 0x5b41e28cd8821b 0x21bc0898ad0849f) (w 0x432089c17b03a2 0xf74089824f1412 0x1cea086c00f0192 0x1d343cd890f1242))))))) (q (q (q (q (q (q (w 0x13a40f3856d121a 0x262c3a888670a82 0x50c0bb89250e7a 0x1b6461f8a4114ea) (w 0x3c1278113021a 0xe9a086c3dd0192 0x5b41e281d106ba 0x1d440f3876e849f)) (q (w 0x30fc5208a7502ee 0x5dc110435d8226 0x30fc5208a751a6a 0x4341c1837f0702) (w 0x3c1ee80c90226 0xf74064800f049e 0x464371410d821a 0x434064800f07da))) (q (q (w 0x43408c80c90a12 0x44527400f801e 0x7ac3fd40c99516 0xaec470410d8fb6) (w 0x298208cc8dd0fc6 0x185a15dc367186a 0x210a1eec0230f2e 0x3c45484509978a)) (q (w 0x1b6625e87a88c2f 0x22ca3a6c3c517e1 0xaf437d479b9476 0x209c0aa88dc8f53) (w 0x268c52c887e90cf 0x11a6234892090df 0x246c4768b1d11c9 0x243648d88e90612)))) (q (q (q (w 0x238248dc24b195d 0x24d43d1858b144a 0x228a4c5c92914f2 0x7f46314a098a82) (w 0x76452b8307126a 0x18c42e88778860f 0x1bae00486ea8ef3 0x229420c8ba31141)) (q (w 0x1e8c4d182b30a4a 0x22ac65685471242 0x17543fd88a3115e 0x1f6c53688189477) (w 0x22bc453889f10a2 0x2edc5ad4a418022 0x2174683859b0a82 0xf141e083c30792))) (q (q (w 0x15045db4a75875e 0x4453a88a31032 0xa4437d4a75875e 0x1e8c1924a8b8786) (w 0x24843ab43259252 0x151c33487b9121e 0x21746838c030c62 0xebc1e083c3180a)) (q (w 0x18c461484688f73 0x22b445188af1156 0x228e0088acc88d3 0x1ecc4518ced100d) (w 0x20aa546c0111252 0x185e40688470c2e 0x1a3c36d8a8d11ae 0x4449489650f66))))) (q (q (q (q (w 0x11a61d787b908d2 0x2abc49e81ff104d 0x185c45746db926a 0x76436d461791ae) (w 0x2a361e68a4e8db7 0xd92554c3cb1a0d 0x1e1c18488ff15ee 0x1141978986955b)) (q (w 0x187c334866104b2 0x26e448785ed0c3a 0x1e243c588ff136a 0x18c42e8864b0f0e) (w 0x220444288870c02 0x8452847899112 0xbbc3f4478b8bda 0x18043ab4acb91e2))) (q (q (w 0x2c2a567cd070cc2 0x2ab426c4ad9881e 0x17443008631127e 0x4445788ad1156) (w 0x10dc395841e927f 0x2ccc02f850d0bda 0x1fb445785d1128a 0x1db445e88f311e2)) (q (w 0x17e569884f0a0a 0x136412b804512f1 0x1e342f6861d0c3e 0x1eac19588ff136a) (w 0xa6c68989f70f46 0x180431885d11676 0x229c45688ab149e 0x32ea26cc011115e)))) (q (q (q (w 0x13443e647ab89a2 0x154c24349798aa6 0x22ac3fd87db0c02 0x254e1138952890f) (w 0x2e74076826915e9 0x5241cb40ed9702 0x9141b242698772 0x254e1c0895293ef)) (q (w 0x211c42186af1599 0x2bd613b8394955b 0xa5c1704af7875e 0x2c2e2a0885c852f) (w 0x281a58ec54111ad 0x5542c684d7132a 0x2c7e119865a932b 0x264c3eb897116b9))) (q (q (w 0x197c54b87ad09a2 0x25f444288890c02 0x1fda599c1d9001e 0xc7c5d94b3b832e) (w 0x2ccc00783fb87f6 0x1efc40a4b3387da 0x7640f9835f092e 0x222443c88491102)) (q (w 0x1fdc2078b908f7f 0x20542ff81fd0bea 0x7642688a6d152e 0x21e44248881031e) (w 0x1e162cd878496b7 0x195452c83090571 0x1d4c2e789a30f82 0x1fdc4308b5b01e2)))))) (q (q (q (q (q (w 0x20540ff81fd0fae 0x22243df88310f0a 0x63c440884910f2 0xe2c058800f12fa) (w 0x1efe59983e703b2 0x2cce37181171885 0x21fa3dfc7bf07da 0x44c2e18b690db2)) (q (w 0x218236cc9a306be 0x7743c24b5b83c6 0xcac12b89868f0b 0x19542f6861f008a) (w 0x18c42e889bd0cd2 0x18044408789110e 0x1e8c3e089b511fe 0x221449087a51372))) (q (q (w 0x2b9c43f42579112 0x130c2c2858b10f6 0x1a5a3c4ca970b8e 0x7843fb83831506) (w 0x205412b87890f4b 0x20c45ad87d70f0a 0x1e8c3d689930db2 0xe2c44286011242)) (q (w 0x22044be80b10f7e 0x222443c88491106 0x2dda36cc00f031e 0x1d5427487c107ba) (w 0x170c43f87670ea6 0xd7c24b81130d8e 0x22240588341035e 0x4f2089c5e9031e)))) (q (q (q (w 0x134448f8b8906da 0x296415c435f83c6 0x1e8c078835b1346 0xe0433187f7195e) (w 0x1f5c124836d0706 0x174c443863106be 0x20541e288830716 0x212443c88890f0a)) (q (w 0x2f8215cc18f1102 0x3c41bc852309c2 0x1d4c1b689a31676 0x2d6c1af891f152e) (w 0x21e442481e309a2 0x5d4437435b9112 0x1fdc5b687a301e2 0xdb41c18a770cc6))) (q (q (w 0xae41ad87d70492 0x20c43c28815078a 0x21e444486d90226 0x63c44088831092) (w 0x1efc058800f12fa 0x44e4c4808c81e3 0x2d6c3c487a50fad 0x1e143d688151326)) (q (w 0x22041c5865f04ae 0x63c43c88491106 0x95e44488850c02 0x1a5c67786e718f1) (w 0x4441c18429071a 0x95c29d85530fee 0x63c44181131062 0x95e07887bf001e))))) (q (q (q (q (w 0x16142c58b7310fd 0x1e8c0f08c4b0f82 0xdb41c186630fee 0x1e1440a83c507f6) (w 0x222443c88491102 0xae60c781131062 0x4fc29b824918ed 0x4441c1842919de)) (q (w 0xae429d85530fee 0x3c412b800f1106 0x3c61640f18f7e 0x103c56a400f81e2) (w 0x4fe2a08aac81e3 0x46a124c3ed1885 0x257c1b382578392 0xfb44818249063e))) (q (q (w 0xe0c1ae424987ce 0x2341278249011a 0xc7c4fb424f8492 0x95e12b811b08d2) (w 0xa4415ccb5307e1 0x308c12b435b9516 0x9241ad824f032e 0x1ee20cbc00f0baa)) (q (w 0x2c0212bc445048a 0x1cf42cd85410f0a 0x1d4410187170e5e 0xfc41d7825712be) (w 0xd6c09f81970602 0x93c00785d50492 0xe920cbc6e30162 0xbf4486836505ae)))) (q (q (q (w 0xf141f882e905f2 0x9242ea835b032e 0x1de45674197801e 0xa2c6838c050eae) (w 0xf840148ccb04ee 0xdb41bf83eb0702 0x2ccc00781970053 0x332a014c00f0052)) (q (w 0xfac1f0876b0516 0x3c01483ff1a02 0x15045ad82548053 0x7846a187cc832f) (w 0x93e05e8c428493 0x1e5c3c681971441 0x259454c86711326 0x75437d813f127e))) (q (q (w 0xba41b482db05ae 0x3c18082f907de 0xc2412785d50052 0x1ed449a424f8162) (w 0x14943f6840f03c6 0x264c3a28541032e 0x65e338878d12ca 0x24fc0cb83d3027d)) (q (w 0x39c16d82d70df6 0x2c4127836706ca 0x3c18082f905d2 0x2ab20cbc5d50052) (w 0x28ac39a424f98e2 0x1a9c47742558c02 0xd6e510825784aa 0x2a6433887970f1a)))))))) (q (q (q (q (q (q (q (w 0x134c1b4435d927e 0xc241ae8b5305ae 0x17a1afc5d505d2 0x19c4104878d04ae) (w 0xb5c37d893f06ba 0x39c12782490466 0xd7c1b3838d06ca 0x17540cb851d011a)) (q (w 0xbe41f782e90052 0x290202fc00f0602 0x22bc504848703fa 0x29ca0cbc1d90022) (w 0x262c36d8a251746 0x7642a08307126a 0x243c54c87970baa 0x92605881970a0a))) (q (q (w 0xda429d8ccf0419 0x18042688111152e 0x22bc45587db090e 0x243c512893484af) (w 0xa6c15042d78a0a 0x1824303859306f2 0x11f40fe880d1a0e 0x251c36d82d70bde)) (q (w 0x103c497893514f2 0xda429c853b0466 0x134c062831b199e 0x14143b689531886) (w 0xc2412482570022 0x3c02f83f103b2 0x1e1440c42498052 0x44453889f10a2)))) (q (q (q (w 0xc9663183250637 0xc6e0088d370635 0x3a44898c830971 0x14e429d850f018a) (w 0x1db42f7840f0a6e 0x8cc1b0831b0a0a 0x21043008325088a 0x7e4100824f13f6)) (q (w 0xb0c184824903fe 0x17c1f881d9001e 0x259c42342498052 0x17cc18382d703e6) (w 0x2c40cb854103b2 0xc1e24388ae832f 0x65c18dcbb31885 0x39c014805f07e2))) (q (q (w 0x185a0cbc24906ce 0x171c3af8959064a 0x46c05f80bb18ea 0x804127831b18c6) (w 0xd9c0cb81ff03f2 0xfc40ec80290492 0xf2c55a405f80be 0x4453a88a9079a)) (q (w 0xb5c1e68aa88237 0xf942a0811b0be6 0x2ad20cbc9530162 0x78c1e683cb0fce) (w 0x65c046813f1846 0xf941f3802912a6 0x65e058800f00be 0x9141ef8d231569))))) (q (q (q (q (w 0xc1c12b838c8493 0x93c00882d6849f 0x1fba12bc029032e 0x166c60f8c43171a) (w 0x25e44d489310b0a 0x14ec2a984590fe2 0x254c1f3808d04ae 0x17c0cb824f0022)) (q (w 0x2ad2127c00f0052 0xc2419b8841079a 0x23b44238c431766 0x65c04683e5049e) (w 0xa44a9805f07ce 0x9241b4424f801e 0x35141e683cb0222 0x65c046824f1846))) (q (q (w 0x17c1f383e5001e 0x12e44b984308223 0x3220cbc07b056a 0x65c07483cd0796) (w 0x150408d8935097a 0x17c1f2802912a6 0x3260588111001e 0xcdc55a8bc30575)) (q (w 0x22a462181171766 0x1d5c5668d0681d3 0x14ec03d82b50237 0x2ecc19b8ccf0576) (w 0x3a40088c43022e 0x4440648445048a 0xa4007805f07ca 0x20640848a8c8193)))) (q (q (q (w 0x42408d40e98ff6 0x2b34415410986f6 0x4408483cd104e 0x7840ee8c4301d2) (w 0x17c1f3808d027e 0x3c01489530192 0x293a046c0b10a82 0xad43ab8d071146)) (q (w 0x333c15d853b00f6 0x310c08b8bb3066e 0x4440468445048a 0x17e014800f00be) (w 0x17e02f8d01001d 0x13642038ca71475 0xa400782c30022 0xe0c1f6837f06da))) (q (q (w 0x265c497805f0702 0xe0c631836d0052 0x4410b408d80be 0x24243d18ae48193) (w 0x3a64978929120a 0x3a2084c20f0df5 0x247405241118192 0x20d4027860103c2)) (q (w 0x1fec5278d37091a 0x44c20388af1156 0x45c01b80e90022 0xdfc1b680290222) (w 0xe041c183ed07d6 0x16ca014c08d00be 0x32c417040378986 0x3c014824b1236)))))) (q (q (q (q (q (w 0x3e02f838107d6 0x2982014c4bd1489 0x7d44e1405f8186 0x21b445d8b1a811b) (w 0x4461978b1a81d3 0x2922089c077153d 0x2ffa08dc58b1632 0x1d0a09fc46d160e)) (q (w 0x5b43a841978b1a 0x161456b424582ee 0x9262c1857f09ba 0x93e06b81fb026d) (w 0x14ec2a085330161 0xad60fd81a284af 0xaee09d89fd026d 0x325a16bc455157d))) (q (q (w 0x82c32c43078a76 0x13b4685431b8412 0x11b449c89ee864b 0xd7e03e8ab886bb) (w 0x2d8a1b0c5d115a9 0x28f21b2c4090916 0x1d2c4a54367822e 0x14bc1098b9c86d3)) (q (w 0x22821bdc42b09ea 0xdfe41c881d04d2 0x3a21c0c92711a5 0x407940e98c62) (w 0x3ce0bd8cd88003 0x1ffa1c1c10f0225 0x884084438d8a8e 0x83410f8cae8213)))) (q (q (q (w 0x4221eec21307a7 0x33409141098426 0xfae0bb873c8247 0x15b21f6c76311bd) (w 0x16821fdc00302be 0x19e21ffc403080a 0x2d1a214c0030476 0x103c5fa44318006)) (q (w 0x1e3436f861d1642 0x1ecc3dd8013136a 0x116c52e86310986 0x29741558a06888b) (w 0x116654988468557 0x2382234c6311309 0x29e2243c8c10986 0x2e0a245c003183e))) (q (q (w 0x12362f082290bc6 0x125e06b810b0271 0x20e226ccb871071 0x10a227ac81d1652) (w 0x8ec3ec452f80e2 0x131457145478fd2 0xec03086ac8b43 0x1d24254856b140e)) (q (w 0x13142e487530026 0x1682030c00308b6 0x1a5a2d0c1e30006 0x8ec44e45f3870e) (w 0x14bc423460991e2 0xa82297c8f1113a 0xc53d46178a92 0x1ab64e788448cf3))))) (q (q (q (q (w 0x6f21cbc701072d 0xc0e041bd8006 0x148600185208383 0x171a2e5c0030b95) (w 0xc0df45c78006 0x70e00181c2837f 0x15b22b7c0030add 0xc2b5456d8006)) (q (w 0x172600185c88ad7 0x14922e1c0030b85 0xc29345258006 0x148e00185228a4f) (w 0x12a22b8c0030ae1 0xc25544a98006 0x129e00184a68957 0x213a256c0030959))) (q (q (w 0xc53c46c78006 0x1b6e00188608db3 0x2a42371c003125d 0xc55d46e78006) (w 0x1cd60018abc8e03 0x1412389c0030e25 0xc54c45058006 0x1d8e00189648e97)) (q (w 0x2cba338c0030ce1 0xc432476b8006 0x1e160018b4c8ef3 0x2b4a1cdc0030735) (w 0xc57d47898006 0x1ed60018b4a8f4b 0x63a3dcc00312dd 0xc5d2418f8006)))) (q (q (q (w 0x1efe0018bbc8f77 0x29c23f3c0031269 0xc4a248318006 0x213e0018b949083) (w 0x26a2430c003123d 0xc56648658006 0x21ee0018b7a90df 0x30b23e1c0030f85)) (q (w 0xc58048858006 0x1d76001875c910f 0x1212451c0031969 0xc30d44858006) (w 0x224600188908c37 0xc2a42ac00310a9 0xc400430b8006 0x234e00189509003))) (q (q (w 0x1a8230cc0030c31 0xc16446a18006 0x240e0018cda8593 0x350231dc0030c75) (w 0xc3db490d8006 0x244e0018c728f6f 0x11ca2d4c0030b51 0xc00e44738006)) (q (w 0x246e0018d58803b 0x2f3a48ec00312e1 0xc296491f8006 0x249e0018aae8a5b) (w 0x1e6a494c00312d9 0xc007479b8006 0x24be0018b44801f 0x34c208dc0030235))))))) (q (q (q (q (q (q (w 0xc2cc49358006 0x92600182488b33 0x1d8a001c00316b5 0x1d3c3b149399832) (w 0x25163a28524927f 0xe0664583811065 0x22aa4a3c9a10a4d 0x32a24a5c8270772)) (q (w 0x7024a8c1bd1406 0xa440c0495380ca 0x259656c84aa92bf 0x17224b3c40f0955) (w 0x6fa4b6c4bf0b12 0x10c34241498292 0x25be2e484a919ce 0x25c628180af0e35))) (q (q (w 0x17224b9c4f91529 0x1f2c5304979802a 0x25f64c985c28f97 0x5024c2c5410ec6) (w 0x2924c5c1a511f2 0x1c4a4cbc13911f2 0x26a60e189a192b2 0xe6a4dec9b90e95)) (q (w 0x259c29849cf84fe 0x259e0fb81d08a63 0x27ba4fbc5530b8d 0x23f2221c4490886) (w 0x23f60d78cc705de 0x277225dc9770975 0x1d4a4bbc17d017e 0x542d449fb983a)))) (q (q (q (w 0x19e200ac4c50b92 0x13a42b845a989d2 0x12a40268af893fb 0x289603181be809b) (w 0x2292515c4e90ad9 0x141200ec01d12a2 0x33ac3c349518f32 0x105e20b85ea9477)) (q (w 0x31323ddc4e90f75 0x1b2c3a54a3d851a 0x188a520c4e90d97 0x70a522c2070416) (w 0x128c2934a5980e2 0x2a8a0e1c5710386 0x26f452e4a718baa 0x1a363468670937b))) (q (q (w 0x1682539c58b0b8d 0xf141d445a188b6 0xf0c17c8a9a94eb 0x1df43384a778516) (w 0x18c46758ab294f3 0x2a0e12882e094f7 0x12dc25c84671835 0x3141914a8b92aa)) (q (w 0x2a4626885c8951b 0x1752549c58d0add 0x62c3b14a979796 0x1a3622d868c9533) (w 0x6fc0e080fd0289 0x2a6e2c58864828b 0x2a7e274845b0ae1 0x2aa6449888f1136))))) (q (q (q (q (w 0x20e441e8a9f1089 0x44071888a953f 0x118623a8460955b 0x2abe29e853f0e49) (w 0x26ba026c0650099 0x137c2e54ab389a6 0x166c43244df8a86 0x2a4e0aa8a929577)) (q (w 0x10644a2c9450ec5 0x132c26789be957b 0x2b362e888f0957f 0x2b3e1dd83bd0cfd) (w 0x232c52b845b0099 0x1cf2026c7ed11e6 0x1d143b14ad3822e 0x188e53c862295af))) (q (q (w 0x10842928cd71079 0x23840af88ae94f3 0x2b8e1d7888695b3 0xe6a564cac90e25) (w 0xff41344ae78626 0x14944ce89c695f3 0xfe430e88ba933b 0x10d420f4afb87ea)) (q (w 0x2c661ec86ae9603 0x2ca60be881313b9 0x23ea597c0711399 0x98c4ad48fb88da) (w 0x29a2599c29105c6 0x114609b813b08a2 0x75a534c1710345 0x8040524b3b8392)))) (q (q (q (w 0x4044a38b7c968b 0x15fc5028582928f 0x2d1e2618854940b 0x211441c8b21108d) (w 0x1f362a187cc9697 0x267c36c8a010a45 0x2b844324b4d8a0a 0x2d76148862896b7)) (q (w 0x16624bac9a112e9 0x1e641ad45998022 0xd6e33885050f1a 0x26a25b1c26b0491) (w 0x27224d4c1af1632 0x31525b3c9250e0e 0x200c5b380b10a86 0x229407181d903ee))) (q (q (w 0x1bbc20783410022 0x85a5b3ca6b097a 0x160c5f58b6982f2 0x123c5024b738022) (w 0x120c0648b1702f6 0x1f44e08a6b16e6 0x75405d8ab8891f 0x149258bc07d0d46)) (q (w 0xb3a5b9c54301ea 0xef423c83730c06 0x1efc33383550776 0xb3e2f885ef0ca2) (w 0x138c1678349080d 0x1fec40c889f10a2 0x101a167c0110a76 0x1f6c29982cf0696)))))) (q (q (q (q (q (w 0x26e447f875f0df2 0x268c5b980b10eaa 0x137440c89ff0ff6 0x17243a987490ada) (w 0x258430a8011097a 0x2d9c03e8143038a 0x2c421588ab03f2 0x17243a989a316e6)) (q (w 0x12f40f9848f1266 0x7dc3fd81d914d6 0x1bbc1a0840f162e 0x25ec4e442cf8022) (w 0x2dcc05882cf0693 0x1fec2e487531346 0x7640f981f71266 0x103c03e8011162e))) (q (q (w 0x123c53584bd0dde 0x268c29342cf8d5e 0x16342e4875309d2 0x45405889b7103e) (w 0x103c03e80e71572 0x38c0fb81f303b2 0x2ae21aac6af0682 0xd5423cc1d702ee)) (q (w 0x29ac25e86ef00fa 0xb3c357848f16ce 0xd7c1f381c8859f 0x27a1aac34101c6) (w 0xd5423c409f8522 0x2ec0ea435580fa 0x229223cc07d0d46 0x440a1817913fe)))) (q (q (q (w 0x17be26888ae891f 0x45445f8c410b95 0x1fec2f7848f1392 0x7cc0fb87db1032) (w 0x32423c81d903f2 0x44167845506aa 0x31ac4ad42cf8d5e 0x29b20e2c1c7038a)) (q (w 0x207442b88b11186 0x1f7c0f98d2f1196 0xd0466681f703f2 0x1fda0e3c6af059e) (w 0xf5c1a0866f13d2 0x21dc07181f3102a 0xb3e1eb83410022 0xb3a1aac55309cd))) (q (q (w 0x21d20e3c6af038e 0x23a167c1c7001e 0x71e357800f038e 0x6bc247c00f03b5) (w 0x2be437341c7838e 0x17be0fc86e889cf 0x742301c5410b8d 0xe1c1f841f583ea)) (q (w 0x28743b046e7860a 0xb3e167818e8dd3 0x2572373c2010dcd 0x440a446ef87ae) (w 0xd9624a83648293 0x71a24ac015038d 0x1a2c0e347bf93b2 0x1f7e1ed891a8d17))))) (q (q (q (q (w 0x25c2296c1af0a59 0xf640a2487787ee 0xf6628e8a78828b 0x2192c3f70649) (w 0xf6c2774001800a 0xf6e1eb8428800b 0x2752214c1170f95 0x331c29744ef8522)) (q (w 0x600380008a5f 0x182003c58b0889 0x1c40c740618b42 0x16861db89d6888b) (w 0x166c2a981e7125d 0x15c432887708f97 0x246e274865691ff 0x207a497c0670fd9))) (q (q (w 0x1d4240fc7e71576 0x33ac3a94933923a 0x1f9c04e86d892bb 0x17242a18d4a813b) (w 0x18fc57549618b96 0x1fc401c883c92e3 0x200c07788928073 0x200c0f0848a93af)) (q (w 0x9bc606448b907a 0x57c45049d99802 0x2a0a4f4c8391182 0x76c5ad428d851a) (w 0x1b8c483866094db 0x210a483c505121e 0x25744864a7995ca 0x2a0e085824e92bb)))) (q (q (q (w 0x232a24bc50b092d 0x31a575c84700e2 0x162c4604af98216 0x2d9e20c852096b7) (w 0x193c32584c319fd 0x10c24e8a9c8c9f 0x195c055801f08ea 0x1f04291856b0ada)) (q (w 0x162c27489a30e92 0xde41b1401f8a82 0x29221b1c54d0aaa 0x4462a4854f0222) (w 0x210a23acd2d1195 0x20222a6c8990202 0x2d9c291889901ea 0x2454629854c8aab))) (q (q (w 0x148428485230a42 0x172c2608ce68a9b 0xbfc3994a9d8b8e 0x2f1c37342fb85f6) (w 0x31c41b686e296ef 0xbec35781d907e2 0xf1469542fb96ee 0xbee11382fa96f3)) (q (w 0x3c1f883c70711 0x2de417d81d90cfa 0x2ba217dcd2b0602 0x1cca1c4c3f1070a) (w 0x2ddc1c483c10786 0xbee0ec82fb0602 0x281a1c4c0d714d1 0x116c2544a69927e))))))))) (q (q (q (q (q (q (q (q (w 0xd8620c836095d3 0x224a5bbc27f0c75 0xd8446e4b7999c2 0x1b2a1b0c8df119a) (w 0x233627485a91656 0x205a3c5c78b0bd5 0x324a595c377001e 0x1fba5bdc1f303f2)) (q (w 0xb1c1424b2b9656 0x6c0a9814f053a 0x1b7c503862114c6 0x4c3a489b50f1a) (w 0x18c426b87530eb2 0x126c3ee87ed14ae 0x21925c1c45b0b36 0x2e1e2cd849b14ae))) (q (q (w 0x1d4c5c1801315d1 0x1fb452b84d7132a 0x26560ec859b0936 0x7440878ca1170d) (w 0x50c4ca84e90fc2 0x1d3c4d28a070fa2 0x16440c2876314fa 0x2656007899501c6)) (q (w 0xee40aa82ab0fd9 0xaae2c889950fb6 0x22aa07dc0fb0621 0x226a188c8ad0ba2) (w 0x15043f3499598ae 0x29f613f86ee934b 0x2e0e5d484430819 0xefa5c3c18b0959)))) (q (q (q (w 0x1c9438684e307f6 0x18dc1ba8cf70d8a 0x1f0c33082a9065e 0x1d3c67587a3110e) (w 0x162c4c243fb8ec6 0x13dc5bf8b8a9713 0x2e361dc88869717 0x2e4626281eb0fcd)) (q (w 0x2e4e274815f0ae1 0x6fa5cac9510cb1 0xf4446749a19342 0x1f8a1e8c5db11b2) (w 0x18c42348cf9236 0xafc313491b8fda 0x2ec52d4ba59792 0x4043634ba9817e))) (q (q (w 0x2ed656b85269767 0x2ede2c985491669 0x2ef62a7860b0cbd 0x251e2078059128d) (w 0x2efe2fb8273195d 0x9d622982750c25 0x3c07181f713c5 0x1d42229c0111032)) (q (w 0x19043e14bc38216 0x203c49883fb178b 0x114c4b38817187e 0x30c410882b001e) (w 0x2044411875109f2 0x2f0c12b8bc31036 0x15045af854f0162 0xcac59f8b1a87f7))))) (q (q (q (q (w 0x1f0c36587870f46 0x14cc26e8ceb110e 0x17042de80b11786 0x20ac2a085490a9e) (w 0x14ec40d881116be 0x114c5af432b87f6 0x3c071432b8656 0xfee008881903b2)) (q (w 0x38c4f18b7b10c1 0x20641958b2b001e 0xfec0e3849b0022 0x2d5467b43fb88a6) (w 0x2cd45db8ce717c2 0x1ecc3c383710986 0x33ac3d1865f0c16 0x1d4c5e285c288a7))) (q (q (w 0x5f467945c199d6 0x154437387510792 0xedc15288190c9a 0x33dc334829b075e) (w 0x30fc2c98ce717c2 0x1ecc32f860b0b82 0x2cac1b887870f46 0x205c41586e319d6)) (q (w 0x208c19583fb001e 0x1bc214dc81b1022 0x1ea4314432b86da 0x9e013856c87f7) (w 0x259a378c831108d 0x3bc50147a9821e 0x7c44bd81d49047 0xf3400541f180ee)))) (q (q (q (w 0x287c55648318796 0x316c442493181c6 0x152c0678710910b 0x16bc57e814f1502) (w 0x152e26287a50826 0x1c460078c4f091d 0x13142e483551111 0x30fc0e381f915da)) (q (w 0x21e444081d90aca 0x205433787f71092 0x3c49881f30e22 0x3d462f4355891e) (w 0x1a22388c1e70a86 0x65c57f8741030e 0x65e2c584e90566 0x1f6c0f48b9b18b1))) (q (q (w 0xd540cb80e70226 0x13a438887fb03ee 0x442c5800f1116 0x14740088a09091e) (w 0x1a261f18048832f 0x327434481c50751 0x65c07182911796 0x71c24d848f0aca)) (q (w 0x1c420cbc355001e 0x38c0fb88090372 0x15940cb88991156 0x162c007848f0022) (w 0x3c04f80e2832f 0x27143fd409f86aa 0x3c44581d903ee 0x2f641bb8406838b)))))) (q (q (q (q (q (w 0x26aa1d4c0111116 0x28443ed80c303d2 0x216c1c1896700b2 0x130c0e283a9021e) (w 0x61400781c7115e 0x162c1aa8011091e 0x65e0cb80b1013e 0x2dec40b85c50fdd)) (q (w 0x38c0ec81f303ee 0x3c0e3849b091e 0xacc56e86568753 0xd0e274834b0686) (w 0x1e8c3d6801f12f9 0x28241a1866313a6 0x222c42880b10b16 0xea400fc011001e))) (q (q (w 0x65c2c586150162 0x7cc62382168687 0x65c1a1809f1032 0x75a04fc48f0022) (w 0x4540e3849b00be 0x50c4b34197891e 0x104c2a585af0ff6 0x4c3a487a50956)) (q (w 0x542e487530eaa 0x21442c5848f03d2 0x71c2628011114e 0xd0e0f98c46802b) (w 0x1dc3ed80151032 0x32408a819700b2 0x17a41aa848f0022 0x185400f4015813e)))) (q (q (q (w 0x7e44b44015802a 0x29c400a401f80ee 0x126c2b2809f0bd2 0x1fea00ac355038e) (w 0x1c1429b409f90e6 0x14ec5048553081e 0x123c2c58ac5158e 0x22b431881c708b6)) (q (w 0x17fc064c011002a 0xebc0e283f0832f 0x162c26188ab000e 0x71c24780c90c02) (w 0x1e0088015115a 0x3c17385f504a1 0x2a2420785cf05fa 0x1e1c00989b511ea))) (q (q (w 0x1efc531805904ee 0xc043ed84c70d16 0x18c40cb800705d2 0x54456845b06aa) (w 0x4445781c70022 0x2c404f888a800f 0x294c008848f1312 0x1c6a003c007001e)) (q (w 0x49c02e80eb019e 0xac3078091024a 0x261a048c5dd0002 0x2bc0b1825f0776) (w 0x1934336801b007a 0x15ac5228afb0c42 0x26e436f8ae9140e 0x4c3a489b50f1a))))) (q (q (q (q (w 0x443a987590eaa 0x541aa82c3035e 0x295c2b281f3187e 0x1c071849b03f2) (w 0x116c2ee848f001e 0x135c04fc631038e 0x7643188c808193 0x71c2b281f3187e)) (q (w 0x123c007800701c6 0x202c2e4809f019f 0x30fc0fb81d9002a 0x7e452b856503e6) (w 0x1c07181c70936 0x71a04fc48f001e 0x7cc61f81d90192 0x123c007800701c6))) (q (q (w 0x2c0c17a40c98aca 0x3240fc87eb1052 0x38c0f98c3f002a 0x1594247800f000e) (w 0x9601284da824f 0x17743398acf0235 0x139421f8b1a8237 0x3ac2b683bb0242)) (q (w 0x7640a781930196 0x21b444d809f0aa6 0x1d7c35886a91176 0x20a417a87530e92) (w 0x5406481f90fd6 0x1c07181f3187e 0x49c2b2848f001e 0x11740a989fe8197)))) (q (q (q (w 0x32c08d4121838e 0x9445d886d0aa6 0x1d7c34e81270c86 0x1fac2b28c3f05ea) (w 0x3244148121013e 0x7e452b801503e6 0x76424781c70936 0x96007800701c6)) (q (w 0x190c01283730121 0x1a7435481270c6e 0x20a43f582f50ebe 0x32444d886d1176) (w 0x7cc61f81d9002a 0x126c0fc8a570aca 0x3c00380e3038e 0x9604f8553091e))) (q (q (w 0x19fc56780cd0115 0x401680eb0ce6 0xbcc35486b106ee 0x2b7c3af86390c6e) (w 0x1fac17a87930242 0x21b445d88e71052 0x154c01280cf1136 0x71c24d8a57013e)) (q (w 0x30fc0fc81d9002a 0x3c00380e303e6 0x48a000c565091e 0x18d433f8a1506de) (w 0x19cc4758acf085a 0x16400d8143029e 0x23cc36f8ae9140e 0x30fc00a81c70242))))))) (q (q (q (q (q (q (w 0x42b2848f03e6 0x1d24009875f0d52 0x38c0ec8a730ea6 0x1faa012c00f000e) (w 0x7e400a81c70556 0x123c007800701c6 0x4012889c805b 0x3c0e3802d098a)) (q (w 0x1dc443640258aa6 0x22ea045c2070416 0x94048c3f30dbe 0x1d4c00989b50116) (w 0x71c01684c50b92 0x7cc61f81d9002a 0x123c007800701c6 0x18441440258aca))) (q (q (w 0x186408881b0f9e 0x1b2450a83730249 0x6c0a1814f0012 0x1b7c5748a0700b2) (w 0x23cc10a81af038e 0x184090802b0586 0x1d7c354801103f2 0x17243a987490026)) (q (w 0x7cc61f81c7098a 0x38c0ec8565091e 0x1d4c0098091001e 0x9426285c90aa6) (w 0x71c0088061005a 0x7e40ec801506aa 0x1c07181f3187e 0x42b2848f001e)))) (q (q (q (w 0x1c07181f7101a 0x6000848f001e 0x2472004ca3b1ab5 0x5d456d40158a82) (w 0xae0b789da804b 0x1614016cb751399 0x1e24056857080c3 0x2463b1874f02b2)) (q (w 0x11542c289790951 0x52204fc5830afa 0x2aea056c26907fa 0x3e40e140c98986) (w 0x98c2fd40cb89d6 0x61c33540cd84de 0x440140cf8312 0x46e54c86de81d7))) (q (q (w 0x486032896512a5 0x221c3db85670d95 0x31841ca41238626 0x16244df412592fe) (w 0x311c3b741278b0e 0x54e13f830a829f 0x2b0436541638626 0x1ffa0c3c31315ce)) (q (w 0x1bcc1298455165e 0x62c3cc86550b9e 0x6263fb87630a0a 0x3c0ec8d271395) (w 0x15245f086668327 0x1e8c37186610b7a 0x6220cbcceb0f66 0x1c341df838b0626))))) (q (q (q (q (w 0x1f0c40582a90d8a 0x20143f98431110e 0x62600787f9030a 0x6242df85930011) (w 0xdd41f882e90602 0x1ff43f9819706da 0x1fe40ec880d17b2 0x7640a787f1001e)) (q (w 0x1e042fb4009864e 0x65c4838799061a 0xdb413282730a0a 0x240c9830507e2) (w 0x1fe43fe87f3101a 0x53c3f8800f17b2 0x50c500400983b2 0xc4c3db88870cae))) (q (q (w 0xf143fd85050f32 0x2f643fc8009075e 0x1dba004c1d9001e 0x246a28189945a) (w 0x624695400983b2 0x14c2004c1d90012 0x1d8c494818b0a76 0x30c3ff880d0986)) (q (w 0x7540e8805900f2 0x34ac2c6876f022a 0x7640078bd90fde 0x26c20c4c0091006) (w 0x1abc3f341938476 0x71652d86928387 0x82e40680f51139 0x8560bd877f01a5)))) (q (q (q (w 0x75a128c0591485 0x314506426380ee 0x95c2e3426593ba 0xbce387833e8557) (w 0x9d430982730281 0x9d603889a084e7 0x2aa2003c0071425 0x81404442f58bae)) (q (w 0x1f0a044c2070412 0x32a104c58f0c6e 0xb2c56440cb82b2 0xd2e1eb8ae70626) (w 0x19e2a380671849 0x2b9a1aac92f1195 0x116c47f437384ee 0x5dc1098cdc8753))) (q (q (w 0x29dc54b8790877f 0xff614883bf17da 0x4449441399ba 0xd2603e8348885b) (w 0x3c4ef826516b1 0x271407542658826 0x99461f895d085a 0x764007834914ae)) (q (w 0x9960fb81f903e6 0x1a0438285531721 0x1e3c0e88ac3001a 0x3c13280e30d46) (w 0x42c88a6884cb 0x249412281430693 0xd7c34084130ec2 0x263a132c26502ee)))))) (q (q (q (q (q (w 0x186c1cc44139892 0x5560aa85910772 0x1eda21fc4f913b9 0xc4c380445d8286) (w 0x19c42e88b9e89b7 0x71c46388c909cb 0x1a34618861e89d7 0x21fa298c6710efa)) (q (w 0x22aa2a5c18f0002 0x19322b3c8ad1082 0x1e1a2b6c8471282 0x60c0d445898f72) (w 0x180464741839816 0x16be02c89e68b1f 0x183e45789351141 0x211230dc935111d))) (q (q (w 0x273a30fc82903ba 0x79c49346438626 0x76e04781da8d13 0x166c0ed853b0db1) (w 0x2f9c3d4468b902e 0x7740f388330ff2 0x188a345c8170d16 0x100c4cc469384ee)) (q (w 0x1aa649a889c8d3b 0x222c357c59b1719 0x1a2e0ed88170d16 0x20cc1d780f31125) (w 0x33c44385a91116 0x166c35781d903ba 0x1ecc40b853b124e 0x1a2c05881db19d6)))) (q (q (q (w 0x3ce56b82b2819f 0x13742e08585145d 0xc2432b889d0cbe 0x1e8c067853b004a) (w 0x2ab4282879919d6 0x1b1601f89fc8d17 0x162c364c5c10cbd 0x1e8c556853b113a)) (q (w 0x1a2c4498aad19d6 0xedc1d986c08d17 0x1b8c443865f04c2 0x78429d884d112a) (w 0x33ac36c87a30dbf 0x20cc556853b0b0a 0x1b62382c68b1116 0x33ac3d1853b0dbe))) (q (q (w 0x18e444e46df955a 0x1c9434383b70cd2 0x7841bc87e70876 0x1ecc446884d112a) (w 0x33ac3d1865f04c2 0x1bfc5d843798a76 0x21bc30587250e46 0x197c1308379113a)) (q (w 0x1b7c37185970b26 0x1e8c29d888d112a 0x14143cc8ceb0f66 0x1a2c4458833155a) (w 0x73e5ee81ce86f3 0x205c04781dd1065 0x1b7e06e8bee8d17 0x1a2c0ec819d07e1))))) (q (q (q (q (w 0xfc40cd83d48dff 0x10345c4850f1126 0x50428584490162 0x76455688970dfe) (w 0x2643458493097a 0xf5606b898e8133 0x2d0409b44498d16 0x225c04c84491316)) (q (w 0xde204cc68b03b2 0x4dc0a08bdd03b2 0x1bfc052414183b2 0x2660a0809903b2) (w 0x50404c86df0d15 0x30244cb81ac8133 0x225c1c2838717de 0x4cc097868b03b2))) (q (q (w 0x2643458c17009e 0x1a2c0278c16825f 0x2d040d141418132 0x7641c38c090893) (w 0x50404c812b0d16 0x2641ea81388133 0x26634581d9025e 0x1a2c0ec83d50345)) (q (w 0x6c2097c68b1812 0x198c3d189a30e92 0x161429980b11366 0x6b4449836d026a) (w 0x30c0b98c0907e2 0x20cc4c780d70176 0x1a2c0ec812f17ae 0x2640498095005e)))) (q (q (q (w 0xbc604868a8127 0x2f5c0e740958132 0x4be049868b03b2 0x4a41f880970891) (w 0x1a2c04a81d9025a 0x255c2e141298132 0x28429984bd1366 0x4ec1b68c170606)) (q (w 0x4bc04987050aea 0x1a2c0d181290b0a 0x1142049c1d9012a 0x24c028804f182e) (w 0x4a434581d9112e 0x4c45f783f08127 0x28634581d901ba 0x13c04b8c1707e1))) (q (q (w 0x2540508093035a 0x24e34581d90132 0x24e0498bfb0fb1 0x24c3fc808f0ac1) (w 0x39c18c8380811f 0x25603186a08127 0x2661a98cf906a1 0x222c44989751065)) (q (w 0xe141c3800a8143 0x78c006412988a2 0x4b61a589a8801b 0x4be40c81e90fb5) (w 0x9e27480270565 0xb4a0a0c1dd1041 0x1e5433f823505da 0x113c32a41b1836a)))))))) (q (q (q (q (q (q (q (w 0x167c5ff898e839f 0x213a176c467019e 0x10ec20b431989c2 0x1f1c2d083168697) (w 0x195432f832909da 0x1c8c37186ed109e 0x22644ca83190696 0x11f4446884d112a)) (q (w 0x14ec04787e70db2 0x14143cc876d121e 0xc5e44d874b1372 0x2cdc53d832f06f9) (w 0x98439186fd0eee 0x164c371865f0876 0x11f429d888d112a 0x98408f855e84c3))) (q (q (w 0x17fc44d85d31702 0x2ac4449865f1706 0x1b6444788970bd2 0x243c29d808f0fce) (w 0x2ac208fc1c70a0a 0x23c29d8893085a 0x1f64268889c84c3 0x1f9c067837903fe)) (q (w 0xc5a18cc08f0a76 0x225c24d811f1706 0x1aa4447411f84c2 0x142c058811f04c3) (w 0x47e047853b112e 0x47c2af83430825 0x47e0ed80cf0632 0x224c08f82ed0c35)))) (q (q (q (w 0x227429d808f1562 0x22141538a5483b7 0x15720edc0cf03b6 0x222c24781ef04ca) (w 0x100c0678011155a 0xc640ed811f0812 0x1a745eb89da83b7 0x33c08f81db0ab6)) (q (w 0x69c19c8b3c819f 0xcdc190411f874e 0x7360e6820c83b7 0x9820f7c3d70859) (w 0x2e244014261811e 0xc5e1bb86e285db 0x49218ccb611989 0x1f43b941258626))) (q (q (w 0xb7459d43299096 0x1a0219bc1771822 0x24944fe876108b6 0xce649f814302ee) (w 0x11e40bb83e71675 0x2c21a5c07d06be 0x74c00780e30672 0xd2c1f781d3077e)) (q (w 0x31ac19b811c8673 0x73219bc00f05ca 0xb9419b81cd83ee 0x34942e28c02866f) (w 0x7640fc8a57187e 0x74c1e283c1181e 0x4740bb8977066e 0xb946358247039a))))) (q (q (q (q (w 0x28a41a5800f0162 0x174c19441cd8672 0x2992194cbcb048e 0xd2c1948ab50f22) (w 0x215460243298782 0x341c0718cdd098e 0xf8c610879119be 0xf0419482e905fa)) (q (w 0x73403b800f0696 0xce61fe85d2866f 0xcee007833b07e1 0x1dcc16e82db07d2) (w 0xd2c0e683370672 0xa545948ad0839b 0x5ec0d782cf0936 0x195216dc1cd0a96))) (q (q (w 0x65411883af065a 0x1a140b4804b0ece 0x106c254805d064a 0x13b435880130f82) (w 0x1d7c3a989b708aa 0x247426282490e22 0x3d42a18b050b36 0x7e43fb88150fae)) (q (w 0x24c433782a703b2 0xb6c30a800f10ea 0x2124440856502f6 0xb3c43e854b10f2) (w 0x6bc1c581cd031e 0x12543ed40138bd2 0x27045618059021a 0x11543d3881903e6)))) (q (q (q (w 0x13742be85830b0a 0x443fd83770ef2 0x7dc50e82168097 0x5a631884e480bb) (w 0x6562f285e10e11 0x9263928cf715c9 0xb3e46d858b1685 0x166c41283c51965)) (q (w 0x1d2c3bd84310b0a 0x33ac3d982cf0c62 0x138c2a78724859f 0xec25e86850b86) (w 0x29fc54784b9015e 0x178446d89710b16 0x22dc43185d90816 0x922057c059045a))) (q (q (w 0x6544628bb7177a 0x6ec207801b015e 0x180411d82eb16de 0x11543ab83db0dde) (w 0x189c0c7848d04ee 0xb3c4748b5d0c52 0x1e8c4d3876d0046 0x14143a587530f0e)) (q (w 0x17642f08ceb0e26 0x225c45b88630bca 0x8bc1168229001e 0x11c450240af91da) (w 0x236c0f98b5d02f6 0x4071849b1106 0x17840e38c5d07ae 0x3c44b85e50816)))))) (q (q (q (q (q (w 0x2bc117822d0452 0xc4c31e8b848003 0x14143cc88a9112e 0x3c11680011872) (w 0x339a057c229045e 0x168432f8cf70c16 0x176458586e31686 0x30e444b88b710c6)) (q (w 0x1e8c114822f045a 0x23b445487b90f66 0x19d20cac00f0002 0x10c44c1860b0b42) (w 0x1ecc45b88630bb2 0x246461c8b4704be 0x1e1c0ca80af118a 0x3c00088a90f72))) (q (q (w 0x8bc11682290c62 0xdd408840af91da 0x1f0c3d187b30cc2 0x2e143dc860110de) (w 0x23b444b88b710c6 0x3c0008c391152 0x23a459288db0b16 0x8a42f0840b015e)) (q (w 0x21720cac22f045a 0x2c9446d81951482 0x8b461c840b0bc2 0x225c1898229045e) (w 0x405788e91152 0x114c37140af801e 0x225c45b88630bb2 0x8a4117822d1872)))) (q (q (q (w 0x2bc462800f0002 0x2c6c48c419591da 0x22dc43183710cba 0x8b461c8bb7112e) (w 0x1e8c59f8229045e 0x445487b90f0e 0x2bc46284c3001e 0x2be0ca854f11da)) (q (w 0x2b944bf8b3111c9 0x1c4c3d186f9015e 0x44548c390f72 0x8a42f0822f11da) (w 0x3c44b85e3045a 0x25617780948003 0x308a057c0630d8d 0x13443784195982a))) (q (q (w 0x8a642287d1108e 0x1f8a0cac1d90329 0x7f40d2422d83c6 0x36006867c845f) (w 0x92641a81e10ff5 0x2be3f481e3015d 0x10c2167c5531015 0x174c07642db95c2)) (q (w 0x141418985b885bb 0x1d8439d82170ba2 0x1f4c0b187ea865b 0xcde3ed87dd0fca) (w 0xce6531875b0d85 0x224c40b858d1521 0xce21a5c89d0fb2 0x8ec420433989a2))))) (q (q (q (q (w 0xd4e4c7873b0ec2 0x42958557129d 0xd641898d1686bf 0x2bc3ef808f0476) (w 0x141435587630d1e 0x20cc0c98834815f 0x141435580af1086 0x64e2e98368815f)) (q (w 0x186438980670b55 0xda6000840c80cf 0x28e21bcc0010a15 0x4005437d8002) (w 0xefe00088f88017 0x15e21eac00116fd 0x442943e98002 0xff60008c8687df))) (q (q (w 0x14a2201c00109e5 0x424444098002 0x10360008ab48817 0x122209c0010e29) (w 0x44b540498002 0x11260008c06882f 0xd72227c0011771 0x44cb435d8002)) (q (w 0x1226000898a88f3 0x1142246c0011a19 0x44aa44518002 0x125600089368927) (w 0x3242263c0011515 0x441844e18002 0x13ce0008b8a89db 0x125a285c0011705)))) (q (q (q (w 0x409444978002 0x4a606e81a28003 0x224433983b10769 0x190c1898151029a) (w 0x14920a6c2350472 0x15bc22b849d0206 0x1d142df84c10cf2 0x1e6a081c7630e9e)) (q (w 0x69a0a8c8b30202 0x28ca1d8c3d502e6 0x213a1dac3f707f2 0x1c4222bc3f707f2) (w 0x22cc3fe881b0b36 0x2c6413281f703e6 0xf5c22b449d87ee 0x25441da445790f2))) (q (q (w 0x14143b68ad4876b 0x71c45e83f907e6 0xed2287c8b90936 0x2bea1dac89f0022) (w 0x8cc02c864112b6 0x17ac2f884ad11ea 0x19c43b681650efa 0xfe41fa83f30a0a)) (q (w 0x22c445e88b908ae 0x38a1fcc3b50a1e 0x127622b8341093a 0x227a1dac3b507f2) (w 0xfe63b18011093a 0x50c0bc85711169 0x1e6c41b80e71392 0x115c1fb83f502a2))))))) (q (q (q (q (w 0x5461fc874f0e8a 0x227c41b81e11045 0x2acc08a87fd116a 0x115c1f4835f1436) (w 0x10ac1bd83f90d1e 0xd7e1da8151150e 0x1ec41b80030fb9 0x115c45e835f00fa)) (q (w 0xdec29d83f91326 0x10ac0c983b502a2 0xed438b815106f6 0x54447b88b082a3) (w 0x62c45e83f507e6 0x3c446415187f2 0xefc199415182a2 0x5740df419386f6))) (q (q (w 0x45c201433380d6 0x5fa1afc42909f2 0x105a0bfc57f17fe 0x2ae422243b58ae6) (w 0xefe02c86810cfa 0xc5a1f9c9f70fe1 0x3c04743f58aa6 0x44436443f587ea)) (q (w 0xecc047819706ea 0x203444387c3001e 0xfd43fd88030fe6 0x54467587a30f66) (w 0xfd62a986d88223 0xfde29985150ac5 0x148a146c2250519 0x1e8405843f990ee)))) (w 0x214c40f0856 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,547231158927339049012495024275),(1,1585329197147217937),(2,30226503095050560717709341),(3,119859251167295),(4,986406526094942232),(5,98967590600851),(6,86871217668129),(7,183),(8,516155),(9,8523359635189951356974),(10,193519885221917),(14,708167595791297905581151739926),(15,96217938944145),(17,3416411),(18,120409074057373),(19,3394610785512998518806),(20,932356183070220359),(21,986406526565720217),(22,100953423491586956664102926),(27,12322934004626561294350),(28,8043492068445533765662),(35,968388282987126926),(36,851283145722814632),(37,4442308269790701350700087874412599),(38,4746593922076138442537729568006170),(43,111611974221965),(46,986390583647084602),(47,8486470661086379163795),(48,100953386305342292135370766),(51,569514684466248475120794722346),(68,247723820377620494),(69,1630431714076123171),(70,842260551761551505),(71,12214255649),(72,3357640721874572009491),(73,69823436008529866393845783),(74,4169428061659701960721),(76,6288274916705013683695291581448232),(77,53199082463666751791022216),(78,7600761199080948351008),(79,66196436950010233708871694),(80,539798078894364325772527927310),(86,2176940998273362272270),(87,4665494006918778561878720837443606),(88,1753174),(100,508950192763174941),(101,7018560560291902968517783527350291),(102,127006882013353),(103,14564114486),(104,66196621656182437750923407),(105,986405979695562898),(106,1414163272303042586),(109,815238954265763984),(113,102816552321087),(116,70726329902555008782991400),(117,119856968491032),(118,127008761372879),(120,1612398075589746786),(121,409875950441316374),(125,93694961032858202682998803),(129,136128068521894909975249489266511179948058),(130,118477903405421912725274630),(132,1925266),(134,837753103238774817),(136,8043618169237113651233),(137,788217356233130129),(140,13577839586020957044783),(141,3948013103325702045758),(143,66497856896849516015362202),(144,55501070128021961757398629006233034769),(145,409861654978191415),(146,777520042916281023267550462007),(147,14315123812294747291714),(148,56826191963904516446953612),(150,2176963524517836308502),(151,837755302262030369),(158,103366442352689),(159,1058470171944542355),(160,981870486713802783),(162,8296213649545309759541139105619982),(164,10551803340134145040398),(166,2170465435548038798583235468345373),(167,7932820615057198219288),(168,67),(169,2170465435548038798584885272657951),(170,114860719424477891580616733),(177,264949393987797704905180069919),(178,3481935),(179,1825580289944514897476308764278790),(180,508965588677673002),(191,8117553791813754798236),(192,8043627195683057156252),(193,544759510679549847462653173900),(195,8117553714839417184298),(196,7932802596809591758872),(197,3514703),(199,11677450286),(200,7822270766548872503442),(201,1040453024387555530),(202,66498447062040091559067681),(203,34154589653584970558750753),(204,1040432130981970062),(216,225993552141094287100217290550463293313346611754229770),(220,1035947767908458579),(221,1612350795918393382),(222,10551816850933027127318),(223,10551816850933027127310),(224,10551816850933027094542),(225,711617125005131806),(226,581898014901191381109397733520),(227,639039),(228,103366643605651),(229,8523413693780991590574),(230,8523359635190152790175),(231,111838699086569185449730087),(237,103916332564659),(239,517290344499812282291368438128129390092322),(247,119858981756975),(248,968370137823682705),(250,716157013416132753),(257,1196067),(260,62128514506814),(261,819738702582046743),(262,1368210),(263,1400978),(264,1466514),(265,1859730),(266,8080637785668333297823),(267,12483444794),(268,3481903),(269,3416379),(270,14905419600110310195234),(271,1384594),(272,1417362),(273,1482898),(276,8633787874409011724318),(278,981863889644036127),(279,8117274542246364086412),(280,194620672491619),(283,1612345298024587305),(286,117570471193471488694116358),(288,10847144907794660253702),(289,10847144912193310744582),(290,102815008776220),(292,837756402310529057),(294,100067236446375),(295,55616380669045303061651592),(296,1035927981598785551),(297,8670987648569691291822),(298,13577857559735456030768),(299,14094090329),(304,927841584702537782),(305,788217356300238993),(306,118210050777247),(308,1414162721943052317),(309,117657945636953),(313,8597155625830064529556),(314,2914864812663677116442),(320,2170465435547780508135207559380998),(322,163425616307353245215308726278),(323,10994736874783114616842),(324,6126025544605040431963892701560870),(326,8671005642625155195053),(329,102266259734699),(330,128654538801323),(331,8633913992795529773222),(332,32438948716573),(333,1277980),(336,33853022344527157685223464),(339,12550660253),(341,1585382527622414368),(345,1540281106246066198),(346,56825306493165181198278796),(348,8670987631525717426336),(349,55616786528941771532173456),(351,1941645),(352,7504754027470744540681218822570018),(356,34088149114895),(359,128653061865561),(363,113804889907271),(365,8043492047008077168670),(366,128658364358863),(374,8043465011114849845272),(377,8006733705887108972692),(378,57494912166266088324436131545224568858),(381,6899870500373311791134),(387,118211593576471),(389,2028404386284037918960722901221407),(391,129207784521874),(392,1053968769124950074),(395,48382672822297),(396,3394610784961431035959),(397,24830951459),(400,102266796671155),(401,100067639189650),(402,247614305056154502556540813318),(404,571992982654906599425539670175),(405,458065623187141105205698052118),(406,70730646787479513657229367),(408,26296202859679909463449626),(409,86441553765685858700353547),(411,70729023284799812738998288),(412,4169446095849487859729),(413,846779546095403168),(417,118208171581587),(420,481935193209544730),(421,106393515726244408491163680),(425,70730646769465114342441007),(426,927820695592099855),(429,8634112133579363729456),(430,8670956116774760267930),(431,66196621651694782652825747),(432,886435798775263908914981978191),(433,247614909260764848597254815769),(434,130306826485965),(435,8486488680436113793171),(436,14228750536),(441,94012204048410),(444,119311441690777),(445,127008090284239),(446,7933045819780329840787),(447,94908277736063161128828978),(448,963870386419859479),(449,968370137823649937),(452,56826413324833400894414988),(454,927825092095434830),(458,1414163272303001642),(459,414364155026751514),(460,1414163272302936090),(461,32438948806682),(465,8707921672960638042284),(468,896373164474025087224644976666),(472,66196068168295132548989075),(474,8154447287109207810198),(479,927828394455318543),(483,102816485187731),(484,810742502202245148),(488,203424282624101),(489,15503999122),(490,121510733349021),(492,103371201177208931308200006),(493,463901001343385614),(494,1892498),(495,851272699154243614),(500,1040449725315334286),(501,102815008776304),(502,14020579458185006104636),(503,986402131404865678),(505,12987219480201706864670),(506,50581695889433),(507,995413729242972310),(508,3813563557349565451057300626683036591835922438),(509,129207784415402),(510,98968060395688),(511,14832845001),(512,14499591248083033849922),(513,8523382168583801094294),(515,837755302798942264),(516,977399330801049742),(517,121510599155912),(518,810744701695393960),(521,98967926202510),(523,995413729243398294),(527,12027664488512367419398),(528,1540281106246066246),(529,12550856883),(532,8523328116583991533599),(534,119858981756982),(536,62129588371518),(543,8634062633025789968531),(545,1058466323519627465),(548,98967590625448),(550,65289705903524282327285908),(551,986399382491603098),(552,66800678634040638034854036),(553,2292159899819778748318171265425442),(556,128653464543262),(558,85216178167863),(559,12765628834200420605963),(560,12175256457150223441930),(561,12175328513094859710474),(562,12175328519691929477130),(564,109411956121219791879364655),(569,1035930178675212344),(570,1035941171509780551),(572,4482848325663525781442146834940040),(573,6862873393145009618976),(576,1630361895557636173),(577,986404327542382734),(578,508965588342104106),(579,119860592590929),(580,4239479217460481894408915371786376),(581,8043492068447547506750),(582,98967926169768),(583,1294399),(585,116562259992721),(586,98967590600871),(587,64987289796530653948436616),(594,555396320233986056471557229193251877568522),(595,12322785372643846045710),(596,1504246261309063182),(597,1504246261309030414),(598,1504245711217672206),(599,1040450824827379878),(605,1053962173465280654),(611,8523382166934332252302),(617,1466519),(619,1585329197416046624),(620,113260301525022),(621,279255616248537110),(623,3357699278565332426774),(624,1058466322848104590),(626,486447590540820522),(627,2176940998273362272278),(629,8634112167667311427626),(630,103915124400275),(631,1058470169796796570),(632,12470404365078758055954),(633,986405429805555859),(634,104579684166878301086433358),(637,8634062632476034154642),(638,8486452635694632648854),(642,3440702),(644,8486430102296889712670),(645,1058466323519627468),(646,123615100291544634567647238),(648,14362042451),(652,7969898747490334834833),(656,1540279456911474758),(657,1540279456911474710),(658,1540279456911376406),(659,1540278906820018198),(662,708167596529302768272017711126),(663,69519949954314326900072490),(664,69521277894704903840317482),(674,7626465818368345271652420231168034),(675,8486322008206566809616),(677,14631157806),(678,846820507706706249576388157522),(680,85771571306524),(682,846820506821127387566534443087),(691,70730646787437730873163814),(693,1558296054712647754),(694,13577515286163439878174),(695,1558296054712582170),(696,1558295504352788506),(699,1753177),(704,986403780672307293),(708,3022907),(711,1612350796187099174),(714,15052993575241854238749),(716,409860003831472150),(718,66196547657538609962229900),(720,208914390409261),(722,6107414588),(723,12987435655186334015520),(724,414381199336128538),(726,6288294709540321106910483858055195),(727,113812741693455),(728,193519348686880),(729,12322888959833724805134),(730,26296202859679909463449614),(731,355810211233259542),(736,508964488428060734),(737,193520221225040),(739,193520221224992),(740,193520221159456),(741,193519952724000),(742,203415154548791),(745,1917155),(746,1884387),(747,10551929453568162258970),(755,2007252),(759,113810125013137),(761,842269898684211353),(769,193520221216800),(772,1035927977369919527),(775,7600896276281699024928),(776,13282160193960348811304),(777,15638003880),(779,33853206811967894780739624),(780,279249568330498086),(783,1053929184693141537),(785,481939041164967978),(797,32989308600346),(798,203416832630834),(799,15906472108),(801,481917599413035034),(802,1058470171944599757),(807,13577857593820316500016),(813,1053944579131490446),(818,128658363973798),(823,100067236323391),(824,3473470),(825,14351864145614343323654),(827,14499438098204019736582),(828,414381199000584218),(829,14647012050793696149510),(830,10604396574),(831,14315123789751604543522),(832,13825622094),(833,14942159955973048975366),(834,15089733908562725388294),(835,15089887040847405711394),(836,48382672609305),(838,3984978655114472964138),(839,3514655),(840,3547451),(841,770174366729715774),(842,129207784546474),(843,842274297200484505),(846,14564303000),(847,968361891486441614),(848,463901001410535438),(849,932341340871843994),(850,927828394320977935),(851,111229661555400266396516400),(853,3449143),(854,8634058098081557733406),(855,4161232925),(857,995409330659524750),(860,1053929181136314398),(861,1396148323769171990),(862,842274297200484497),(864,247605237042488134778759692312),(865,1585329197348552721),(866,12765556774403601195019),(867,279240771163570190),(869,5503434802),(872,3350823),(873,3186987),(876,50583440965664),(877,1585329197147226129),(878,8523413689382676512911),(880,986391133402873998),(881,5906087992),(883,103365435662481),(884,8634062602786066079850),(885,1338782651207984607975840436797446),(889,1058470170803519662),(890,128655344099469),(892,3547447),(893,129207784276138),(896,279253966913945622),(897,86322065391674),(899,981902926938300506),(901,247606446115881701997610811420),(905,3539006),(908,3187015),(910,3219811),(911,1657386792192180272),(912,14630928474),(913,14942313105852063088706),(914,15052993570294320398402),(915,3219787),(918,3187019),(919,1196133),(921,810742502202261534),(922,391847256133091353),(923,986406526565638286),(924,3187027),(925,15436234854),(926,1196144),(927,1040432681274695830),(929,3394610785512998567958),(930,3514711),(933,3407934),(934,120409073991837),(935,3514715),(936,10470178844),(939,1035926881885814886),(942,32989308665882),(944,15704670314),(945,3506238),(948,203416228290615),(949,827042477460455760500823244872),(950,3449191),(953,1040455773099507878),(957,3416427),(958,3481963),(959,986399381686542483),(960,24832139314),(961,277331515939597768003812868140),(962,8296332496021207130562548075782162),(964,279240771163602966),(965,59485062437019639940397353020015870024),(966,3481969),(967,968376734960574611),(968,124806650757288),(970,117570471175457090184601610),(971,3416435),(972,3449203),(974,1558295504352665629),(976,396364600662482975),(980,118208171557017),(981,981863891188031569),(983,225331384312137681361747558431),(984,1414180314733232157),(986,1504253408134668358),(987,32989308706842),(988,3383355),(989,846849518089044367295929499720),(993,7248511038),(994,106695747064019287477518399),(996,3800439155134609088574),(997,4026769433),(998,684626314170916880),(1002,1053945129088696474),(1011,48383880839200),(1018,1040455772025569454),(1024,409871550515511325),(1027,1053959970750283865),(1033,1053958323832209555),(1039,7895909108657810817056),(1047,118211795427475),(1056,481941789675601958),(1061,1040455770481934478),(1066,508965587134169136),(1068,1396146124410445865),(1069,118208171548814),(1072,48383880790048),(1074,50582904094752),(1075,8486484144393913065499),(1077,87421711753363),(1079,62129319903294),(1083,2028471242300489109506482273075206),(1085,1585355589789032478),(1090,102266796621887),(1091,6174523452),(1096,481918149437308975),(1105,3473467),(1119,963872585039945786),(1126,6936817995428752187454),(1127,13651572478434511044624),(1128,1819657666223194162),(1129,481941789944037418),(1146,1504246261309063238),(1147,1504264403250921542),(1149,1058466322848489614),(1150,11142342353119804121105),(1152,3383583),(1153,409869901449396250),(1154,126454038577241),(1156,10201464921),(1157,1058459725644046478),(1158,1585380328733376544),(1160,11585037196439035723823),(1161,103371644061157803948630038),(1162,12617969311018801094687),(1163,85771571404881),(1164,1657386792527921231),(1165,711647913478316047),(1166,193519952330781),(1167,12987489725870190493728),(1168,206715770167384),(1169,8486484160886587252763),(1170,102815008776282),(1171,48382672633885),(1173,279253416822382614),(1174,67962582269071984779177599206112215050),(1176,100067236380735),(1177,1585352840539996192),(1178,508955141706596384),(1180,3357586662186302021646),(1181,837756402579406875),(1182,126453501706321),(1184,86871082934302),(1185,3481959),(1186,396364600662540310),(1187,60149335686491133622616095),(1188,1058466873409683663),(1189,1035930179346415677),(1190,11142315338119512449038),(1193,86441110967250403264217105),(1196,3547423),(1198,927825092296556576),(1199,71032435529555147406688412),(1200,12987489696179013943328),(1201,119857237327965),(1203,87421510426774),(1204,87971601735822),(1206,1585317101915709472),(1207,32156760381854259465367579331458244371956751253510),(1209,8523382168583599734931),(1210,3357586677029776121870),(1214,235851418894416),(1215,1396148323836420134),(1216,29922832695026112912244742),(1217,208914457518133),(1218,50583374004286),(1222,96218408689806),(1223,12215009334),(1224,8117414155484147122321),(1225,3514721),(1226,1053968768856514614),(1229,15906513068),(1230,26599578080275080573018134),(1231,3449175),(1233,3383639),(1234,47834125025312),(1235,3547439),(1236,247715023680618510),(1238,990912328102273181),(1239,1058448728716075162),(1241,117659958714422),(1245,932341891634380959),(1246,508965587939475516),(1247,14315123807345938333762),(1248,120407194837134),(1249,842261101920067731),(1250,414375149874446361),(1251,1396148323836420118),(1252,932341340804694166),(1254,1504264403250921486),(1256,101717040799896),(1258,1058470169796755610),(1259,8043600154838469697559),(1260,1040455770481967273),(1262,1053962723422486682),(1264,8486484158686758821927),(1266,1657386792527913033),(1268,8043708259925788049435),(1269,11437373169657520209951),(1270,87421711761558),(1271,1058466322915647686),(1272,1058472369826775214),(1273,6862832853051513225232),(1274,25233383449),(1276,91277847263391892178780174),(1277,194070379642930),(1278,1558295504688332826),(1283,12765628834750780792858),(1284,117660227149882),(1285,990912328639144095),(1286,986391134678106271),(1287,711652307833905182),(1288,102266796392511),(1290,87421510336535),(1291,13208332681418425950255),(1292,25502253085),(1293,1058466322848465038),(1294,986376289995923603),(1296,1666460520423489586),(1297,1693415589211209784),(1298,86440483710397902728937489),(1299,96216797241383),(1301,1558296054712688666),(1302,986406526632845459),(1304,129204025663563),(1306,986406529451647123),(1307,8634062628074900676755),(1310,1058442131310518414),(1311,990912328639144083),(1312,50033618042930),(1313,1035927981598785678),(1315,1058470171944501402),(1316,25502113852),(1317,788222854663643278),(1318,102266796490815),(1319,837768498281513018),(1320,247614002861602096447494873094),(1322,100067236364351),(1323,13825605713),(1324,86441110967258649601458198),(1325,1058466323049865370),(1326,1711429987989159996),(1327,990912325216297107),(1328,1035946125889749142),(1329,1657386792460615728),(1331,85769423659067),(1333,936862535503962271),(1334,8043600158136333500446),(1335,120410617782426),(1337,193520154116128),(1338,102815746990234),(1339,12550791341),(1340,13872987458212880384030),(1341,62129588125756),(1342,91277847448039477437923375),(1343,50033282596926),(1344,2028466290842674116885172300431366),(1345,64986551913254707258335368),(1346,986391685037965471),(1348,1630365194696540234),(1350,116010692018355),(1351,190221619118106),(1352,1585329197415661585),(1353,1558295503815794717),(1354,1040449725517127830),(1355,1058470719552610473),(1357,50033148280864),(1358,123323420558928413895180320),(1359,856725237389638850564774412314),(1360,968387730009694353),(1361,8670987648019868377263),(1362,1058466873409659027),(1363,986376289995956366),(1365,12765561280205473407007),(1367,15052993573043837698114),(1368,50033685151776),(1371,87421510402081),(1372,11745247374),(1373,43984626122781),(1374,3800425643785434152982),(1375,14315123807346273828881),(1377,788217906391629969),(1380,279253416822489110),(1381,1035907085977919535),(1382,126451354263651),(1384,102815746965650),(1385,118209782145136),(1386,1612350795918622790),(1388,981886980864598043),(1389,102816283861146),(1392,119857371389982),(1393,12684329022),(1394,206715770167352),(1395,32439284351002),(1396,12322906976431257542670),(1397,927828392173494287),(1399,108202661326189092844003375),(1400,1058466322915647630),(1401,12322934004626561294410),(1402,1414224295265525810),(1403,1414234198319259698),(1404,64987511238522682488291475),(1408,12027678003709698695174),(1411,129207784677578),(1412,129207784538314),(1414,1540278906819895321),(1415,1558295504687980573),(1416,7707592979996658669261298575409218),(1417,1058470171944542317),(1418,101166882226237),(1419,113811198836895),(1421,279807395206457740615961870370),(1422,14362214489),(1423,1053944579131293735),(1424,1657386792460812367),(1425,2068998919981883390543564107759622),(1426,1058470171944542412),(1427,118761684885527),(1428,8634062628076712738963),(1430,14462706768234112671750),(1433,1058448728514699406),(1434,508957341333971006),(1436,972895731106177177),(1441,208914793455708),(1442,7674638252319962136712),(1444,1666526482799575090),(1445,13577857593823336398878),(1446,66194370617440249982484502),(1447,990912328102043805),(1448,990912325216346195),(1449,129207784317098),(1451,127008761258150),(1452,842273197286178962),(1453,119860592615502),(1457,4442377602592966137924302571569174),(1458,711647909250457630),(1459,12618036865563303231567),(1460,986390583647100986),(1461,8634040113378721489070),(1462,129205167038618),(1463,202317723664461),(1464,24832008242),(1465,1540278906014588953),(1467,481918149437284378),(1468,8043618185727237677083),(1470,10551929453568162258958),(1475,1932087675817869326),(1476,50033618190398),(1479,846779546498138282),(1481,12765556774406822780959),(1482,53881573195826),(1483,127008761233513),(1484,53882244268082),(1486,1040455773166624934),(1488,932332544577454225),(1489,1058470171944599759),(1490,1058470168789909645),(1491,932333094467485841),(1492,1058466322848080019),(1493,990912328907743437),(1494,842260551761551502),(1495,262473514573395310948597170186),(1497,3210012722241076453390),(1498,391858252256100374),(1501,203416228257845),(1503,127008761127078),(1504,127005338452137),(1507,103916399476766),(1508,111611974123661),(1513,1711427238203187229),(1517,8117513248419844145206),(1519,25502916700),(1520,34156176267245487659581474),(1521,122407096840658888262115334),(1522,208913383776285),(1524,1058459725644292241),(1526,102816485294234),(1528,986391685037899933),(1531,1058449279075868826),(1532,12214255646),(1534,262466865186225991416331493382),(1535,120960977551507),(1536,1044962122311000233),(1537,810742502202212376),(1538,1053941280395296874),(1540,851280396406726710),(1541,8117414157133615882380),(1542,1040428282691272873),(1544,103366643761299),(1545,1058470170803527855),(1553,86871888756769),(1554,8486430115490425069607),(1559,102260017848378),(1566,1582191371073917348503010435743750),(1567,14631010397),(1571,968361891486474387),(1575,100066228953135),(1576,103366643630231),(1585,14362542169),(1586,963883580156223566),(1587,972895727415115923),(1592,86871619870750),(1594,115459191160925),(1595,109412682432649),(1596,534855083523247076908274466960),(1597,113261912137782),(1598,65288783476248604570755208),(1599,7600878300365559554063),(1602,932325396946477086),(1604,87421509361679),(1606,8633913996085943459883),(1607,1612347497450889254),(1612,96768767614991),(1613,119857237606493),(1615,85771706040353),(1616,85772108693537),(1618,711654509138894875),(1621,70730646931632093518160014),(1623,127008760987814),(1627,103365905481785),(1629,119856431865872),(1631,118208976855191),(1633,539805937133561809179447034001),(1636,13355951674954057474095),(1639,118761685672083),(1641,25233760344),(1642,1824012830908153922),(1643,8043744286519219970071),(1644,846779545021571226),(1646,129207784399023),(1647,810742502202146832),(1649,109415461452999943349174379),(1651,1837523629790265410),(1652,986401578629161038),(1653,3383358),(1659,15089887043596923011106),(1661,12175328513094859710491),(1663,128656685768782),(1667,98967590600816),(1668,128657491050589),(1671,837755296490463263),(1672,13208350699117684908079),(1673,1693479916211224632),(1674,7600896314764337471503),(1675,837748699420696607),(1676,1053944574902657067),(1682,981883686357368922),(1685,86871888822305),(1689,101166680875153),(1691,102264782659642),(1692,113260167405646),(1693,10469900381),(1698,86871620321313),(1702,981868291314917409),(1703,85772108431393),(1711,981888633891168346),(1714,85768148754511)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2514915 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45e0e5811712e5 0x1b643f3858d090d 0x2c407383e8888b 0x56400d8b2288af) (w 0x1e245da853f0076 0x54427480f30d8e 0x17ac21a865e893b 0x7bc2a5450f8c0e)) (q (w 0x1fdc1eb87f883df 0x166c4e243d78cde 0xf5c6278875102a 0x126c52b81f303b2) (w 0x295449881f9038e 0x99424743d7801e 0x2874508452987ae 0x14ae0078a4d03ee))) (q (q (w 0x218420381f10219 0x1fec2618d3706ee 0x22bc4458a4d0a56 0x71c00883d70a52) (w 0x3c00381f1801e 0x123c13281ee880f 0x7be00781f1080e 0x2214025801116d1)) (q (w 0x7bc058848f000e 0x17400780111116 0x123c0078011000e 0x3141f38a84800f) (w 0x71c24d89dd09f6 0x3c003817b01c6 0xca2008c1ef091e 0x2fdc5b685d507c6)))) (q (q (q (w 0x3c071801119ba 0x1c0f7848f02f6 0x1f144b0401187ae 0x30fc07a854309be) (w 0x295c008842d01d6 0x7640fc81f703e6 0x123c058800701c6 0x3c0e3849b03de)) (q (w 0x27426287cc800f 0x2692008c007103e 0x1c3b1404b800e 0x38e003871280bb) (w 0x49a075c0070fcd 0x1a3c26083330f2a 0x5443b187e70db2 0x10d408d40f5800e))) (q (q (w 0x54400385bb024e 0x19dc2608b2c838f 0x62c07e84a9095a 0x1c0a887630d8e) (w 0x30442e8869283df 0x82c5b141f1800e 0x295c2d943298a3a 0xa6442343d79196)) (q (w 0x5cc45783131056 0xa6644e817902fa 0x50c18983b90eb9 0x3c14c43e3915e) (w 0x20ac0ee88468533 0x2d340f08846880f 0x10b600388470202 0x1c4a284a10fcd))))) (q (q (q (q (w 0x211c03280ac891f 0x232c457882b12ce 0xaec0fe81d90fda 0x139c41540ad8532) (w 0x139a0fdc1d903f6 0xec4256c82b080e 0xc240fd81370062 0x40442384d3016e)) (q (w 0x2b40898031908e 0x22bc26980b70612 0xcd411381db113a 0x7d401840ad8642) (w 0x211a018c4d30532 0xaec0ec8b7d12ce 0x1d8c347803106aa 0x89c19a80ad031e))) (q (q (w 0x3c44e81db0642 0x22bc26980b70532 0x235a018c00711ae 0x1c40680ad8e6a) (w 0xc4184889d03b7 0x100c1b34031801e 0xc42018a6083eb 0xc606284d30532)) (q (w 0x134c53784170af9 0x22720fdc0c50532 0x92c5df4355801e 0x27b441543678e7e) (w 0x22440a983b9108e 0x23cc45788eb10e2 0x7f4228441782a2 0x235c58e842d101a)))) (q (q (q (w 0x10b42568846885b 0x4042be8a6f115e 0x235c007889d108e 0xcd420b818f1392) (w 0xc24007889d0642 0xc452d84d3016e 0x1c0fd80c50532 0xa545718b8e8063)) (q (w 0x19944784321800e 0x8941e1824d03e2 0xa6452d88f30642 0x91c36e82e48643) (w 0x7c4478433585fa 0x2b8c4798455066a 0x16141908a771a0e 0x160c22a831f147e))) (q (q (w 0x296c2e98031063a 0x7c600380c50532 0x134c0e281f903a1 0x76409e41c5818a) (w 0x27ac5be82d106da 0x1aac0e2884715d6 0x19c4282868f0432 0xe74148818f0ec6)) (q (w 0xc7c44e830904ee 0x1c14c80c513ba 0x2bac2038bb2827b 0xa640c781c5108e) (w 0x2a5c31441c5800e 0x18fc09e8a75038a 0x29bc18e8b6d1a0e 0x3144ee831f113a)))))) (q (q (q (q (q (w 0x2bac5d9413d8532 0x4f20e2c007108e 0x7ec46b803103e2 0x7ee0128406827b) (w 0x211c1f7805916fa 0x245218fc68f0532 0xc8646b84dd163a 0x7ec2e485af16f9)) (q (w 0x161442389930d1e 0x103c58e8524866b 0x4041908a3f066a 0xeb41458013108e) (w 0x227446b82990586 0x4f43ea813d0e8a 0x105e2368299066b 0x105c2c180c5063d))) (q (q (w 0xc7e44e88d70532 0x148220bc4bd0b91 0x105c259840f163a 0x2fc2c281d103b2) (w 0xa642c1857f09ba 0xc7c4c9874511ae 0x2fc4e48812863f 0xc7c2368334885b)) (q (w 0x2adc03f431f8532 0x109c4f784d5082e 0x1a4457a43358532 0xd943cf862b0772) (w 0x113c1b486591056 0x22bc12983350b9e 0x13dc05f84dd0b0a 0xcd614c857307de)))) (q (q (q (w 0x1fd21b2c4dd0d95 0x160c2588a5b0ba6 0x299a20bc00f0532 0x12f44c2445187aa) (w 0x105c22884270972 0x22bc14c857d0b0a 0xd94003811711ae 0xc4c47985d31122)) (q (w 0x45e003818f115e 0x137419a85cf13f5 0x11b452d82530326 0xc4c14c8117154a) (w 0x17e44784117915e 0xd962b983ee866b 0x1744119844b0669 0x103c32c83590972))) (q (q (w 0x14145da87970d56 0x235c26e81010e96 0x2fc4e4884709f2 0xa6427085d311e6) (w 0x17445ca4335800e 0xcd444e836711e2 0x174c47980bf09ba 0x119c1b4829909c2)) (q (w 0x172a19ac00709ee 0x12f43a98195163a 0x109c19084b91346 0x9dc46988f1098e) (w 0x227418988af075a 0x119c1b48335001e 0x2e427b84f908aa 0x2fc4e48847018a))))) (q (q (q (q (w 0x16427088f306ca 0xd942bf80070532 0x15fa1b3c29900b2 0xcd614c8365066a) (w 0x1d1c4ac819516f9 0x234c47884c70642 0x2eac1d6845504ee 0x13dc18988af0afe)) (q (w 0x13e446b80c50172 0xd9c05f89c9108e 0xa6427088f306ca 0x6561aa8007066a) (w 0x1fb41b381e30d8d 0x2274080819500f6 0xa644e48847001e 0x1c27c88d7017e))) (q (q (w 0x1fc2708812832b 0xca2190c1950532 0x10b4236800f12ce 0x235c05f82990642) (w 0x251c423432989f2 0x17bc20384e113de 0x3c012889d16d6 0xa6424988d709ba)) (q (w 0x13e406284f7017e 0x2adc1944335832a 0x2fc14c83350642 0x164241891a8643) (w 0xca60038195031e 0x65412981170ba9 0x45c47843358642 0x227419a8d1907b6)))) (q (q (q (w 0x6540c78329001e 0x27e2194c0070642 0x13f411984c700b2 0x31427b80bf06d6) (w 0x23cc1948007031e 0x6543388219115e 0x1962194c0070642 0x22741898117159a)) (q (w 0x23cc3a587970652 0xc84457819509ba 0xcd41aa4117800e 0x54c4234117822e) (w 0x54445788eb10e2 0x270420b8a20832b 0x45c52d874b0f2e 0xd62190c0070532))) (q (q (w 0x20ac0a689f91912 0x227418981950642 0x141410c86ab001e 0x23ac438818f0ce2) (w 0xa6408b8a5b11e6 0x5360a88007115e 0x39c32d82331591 0x45c52d89c900fa)) (q (w 0x22bc189814d0532 0x1c3a54195800e 0x3bc26d88ae8643 0xc406380d7101a) (w 0x6544238299022e 0x35c4068377000e 0xc408b8299018e 0xca61bb880c8063))))))) (q (q (q (q (q (q (w 0x2f2219ac00715c5 0x68c1f882b70602 0x160c2be8585066a 0x5341b6832903fa) (w 0xc40598299022e 0x22bc01880e709b6 0x9440a44031800e 0x1d8c1cd868f04ee)) (q (w 0x4042734251800e 0x174c12880ed11ae 0x22bc189834114b6 0xc4203893b1056) (w 0xa6408b8195108e 0x92018c355029a 0x168a0a6c03103e2 0x45c51f814d14de))) (q (q (w 0x20320cac0310532 0x1ef433542518f96 0x23cc46988f1063e 0x28fc2c28a5b001e) (w 0xebc08b858308aa 0x7c41d383ad04ee 0xade00380310532 0x31c15b810b04a1)) (q (w 0xe9c1d781950a36 0x28fc0a6882b03e2 0xc60188299022e 0x45e14c813d074d) (w 0xd7c1d682770a5d 0xc446582990806 0x4041aa414d8586 0x16dc073814d11ae)))) (q (q (q (w 0x53601888cb108e 0x67c041808d01c9 0x31c370833d0a36 0x9ac34440c79416) (w 0x20ac072c007101a 0x31c08383c5022a 0xa640188117029a 0xf146a740c78586)) (q (w 0x5344e181fa829b 0x31e08b80c703b2 0x31c0c789af13b9 0x31e00382990062) (w 0x45c1e183c11a0d 0x1fb41238a4a829b 0x1b1c4a9818f00b2 0x1d8c34788cb038a))) (q (q (w 0x7ec00388470202 0x4042938475029a 0x1374423800f113a 0x1d1406384f911ae) (w 0x53600380310ec6 0x20c0e683d711e1 0x1d8c0c584f911ae 0x31c24180590062)) (q (w 0x45c0a68a0d055e 0x5340e881f9000e 0x4f414c80c7017e 0x45e2e888f2818f) (w 0x12fc20c87b510c9 0x1a143678aaf0482 0x56c037848f0d06 0x62c2db87890d8e))))) (q (q (q (q (w 0x5360a880070ec6 0x164575898d031d 0xebc1ca4195800e 0xb8457b83f0833f) (w 0x170a0f8c301038b 0x104419284bf19ce 0x23ac43889450a46 0x1c0a887630e8a)) (q (w 0x63c11c850d163a 0x6544d4815b03e2 0x5340ec81e30fda 0xdb41ac823304b2) (w 0x1c043a9821b0d56 0x29c3dc874b0a0a 0xc446588eb10e2 0x40406388af0626))) (q (q (w 0x1c0a8884711ae 0x2b4c0fa40a786aa 0x29c27c80310532 0x2034077892a829b) (w 0x1c44e8313108e 0x35c134882a832b 0x2274189819515f2 0xa643a5821b029a)) (q (w 0x4f442380c7115e 0x29e00380a709f2 0x29c09ec10712cd 0x28b40ed414d8532) (w 0xc4c0a681f3032b 0x31c457800f113a 0x5340ca41db814e 0x22bc007889d0626)))) (q (q (q (w 0xca20cac0a7018e 0x7c6007889d029a 0x16452b84f9013d 0x271c1058a1511ae) (w 0xc4465829903e2 0x31c28286ab115e 0x29c007889d029a 0x29c0ca81f9000e)) (q (w 0x79456187ec813f 0x76c415809f03b2 0x53440680a70532 0x28540f88700813f) (w 0x29c01882990106 0x22bc007889d0626 0xc6003809f018e 0x29c0fc8a2d0159))) (q (q (w 0x2274189814d101a 0xc406388af001e 0x1c6754031800e 0x2b600386d8813f) (w 0xf8a0a6c0070b51 0x4f40b5882b07d6 0x171a0cac00f113a 0xd0c48489631a9e)) (q (w 0xc40ca8ceb0ea6 0x82c07941db800e 0x76c46b826b001e 0x1c0ca803111c2) (w 0x796085853283b7 0xb420f8c00705a5 0x1c16641f5800e 0x82e00382d483f7)))))) (q (q (q (q (q (w 0x7020dec0070379 0x1c0df41c1800e 0x9460038356837f 0xd62134c00706a1) (w 0x1c363426b800e 0xa060a882808533 0x1b8a15bc00714fd 0x1c55842cd800e)) (q (w 0xb4e003870085a3 0x2cd216ac0070f5d 0x1c282431f800e 0xcf600386708653) (w 0x1a0a1a0c1510cf5 0x544342435182a2 0x1c0a8892c86ab 0xd660a8872286af))) (q (q (w 0x1c921afc151137d 0x544200436582a2 0xdae0a8867286cf 0x1e121ebc1510ced) (w 0x1c3c443e382a2 0x100e0a88b1a8803 0x63a20bc0070f91 0x5445f0418f800e)) (q (w 0x112e0a88be2885b 0xa12228c1510a19 0x1c420428582a2 0x77e0a881de8907) (w 0x21ba256c00710c9 0x1c14444b1800e 0x137e0a887828513 0x3352273c1510a89)))) (q (q (q (w 0x1c3e144f782a2 0x1416003888689fb 0x2152286c15119cd 0x5442524527800e) (w 0xc2e0a8830a894b 0x8f2294c1510f29 0x1c30c423d82a2 0x151600385a48a57)) (q (w 0x59a2a5c1510b29 0x544588416782a2 0xb2600382c88aaf 0x122adc0071205) (w 0x1c218400582a2 0x157600389268863 0x19e22afc0071269 0x1c00e4561800e))) (q (q (w 0x158e0038952803b 0x25ba2b9c0071309 0x1c026457582a2 0x5160a88144809b) (w 0x24e22bcc0071579 0x5445574583800e 0x167e0a88abe8b2b 0x1a322d2c0070c45)) (q (w 0x1c55d45a9800e 0x16e60038b4c8b57 0x30f22ddc0071289 0x1c40f45c582a2) (w 0x276003809c8bb3 0xd6a2f0c0070d95 0x1c4ae435b800e 0xd8e0a883628bc7))))) (q (q (q (q (w 0x25d207dc00701f5 0x1c01c45e5800e 0x122e003848a8073 0x11ea2f5c1511539) (w 0x1c466447b800e 0x170600385c08bf3 0x2e22303c0071449 0x5442294619800e)) (q (w 0x5443754453800e 0x24600380908c37 0x58a064c0070191 0x1c091416382a2) (w 0x82600382088247 0x49a13ac00704e9 0x1c0c3412782a2 0x46e003811a830f))) (q (q (w 0x32a090c0070241 0x1c0cb40cb800e 0x1c53d419782a2 0x54e0a881528c47) (w 0x8a21a9c00706a5 0x1c0574229800e 0x19e0038066815f 0x5a2320c0070d5d)) (q (w 0x1c16d4169800e 0x28600380a085b7 0xbb2196c0070659 0x1c26d42ed800e) (w 0x3ce00380f289b7 0x2a6a307c0070c1d 0x1c52c465d800e 0x19be00389bc8ccb)))) (q (q (q (w 0x14c2272c00709c9 0x1c4fc4531800e 0x159e00385668ce3 0x5460a880070361) (w 0x98204cc0070131 0x1c18b41b1800e 0x40e003810284c3 0xefa18bc0070665)) (q (w 0x1c0884333800e 0xefe00383f48223 0x29021fac0070889 0x1c24e4445800e) (w 0x12760078c08800f 0x7d20e6c2650399 0x12f429346738722 0x227454887d88a4f))) (q (q (w 0xcde19b87d08ceb 0x21145b2894114c5 0x1e1c19b81e3108e 0x16ac4074337813e) (w 0x19e608084008cef 0x2ffc1098aa5061d 0x19ee1b5835e861f 0xa121b9c37305c5)) (q (w 0x11f443b42a38546 0xddc3ff46838866 0x162c18f880c8d0b 0x11b418746899006) (w 0x300c06d82228d17 0xbf417c8d451942 0x78c42340db8602 0xf2c66f468d8fda)))))))) (q (q (q (q (q (q (q (w 0x16f40a64693879a 0x6d60da81b30566 0xb5429f853d1501 0x106420b84e90196) (w 0x1743a787450d1e 0xace0a181be8197 0xb5620c8b8700b9 0x11d6406847516e5)) (q (w 0x142a354c6f901c5 0x12b2285c37b0d3a 0x62c25f84a908ee 0xdac093469d80ba) (w 0x23d4254801b086a 0x15a618b81590ad2 0x2b2357c58b09f9 0xd7a358c35f0a92))) (q (q (w 0xc5c29480f50a92 0x20d207ac05d0d1e 0x162c39046c79a1e 0x154c13046c9988e) (w 0x136a2a9c00f011e 0x5cc52d437786ee 0x9f40a844db89f2 0x1edc57389a70766)) (q (w 0x3c047812d01c6 0x5441db87b682a3 0x57c0a8c00f011e 0x3c4e88d328d97) (w 0xc4c2c583968d9f 0xebc1e287fb02be 0x2b941ac88d08db3 0x1e64186854f0a92)))) (q (q (q (w 0x65c10482cd0f46 0x162c218809f0652 0x1fcc402836d101a 0x3c04780091006) (w 0x300c18283f10aa6 0x1b646a286cf03b2 0x244018d2b0fe2 0x826007808f0aa6)) (q (w 0x1abc1ba86390e15 0x20142c581970a0a 0x34ac40681850fe6 0x63c365800f011e) (w 0x7641f88301101a 0x1b646a287f3100a 0x3c0478d2b0fe2 0xdb43f981968d97))) (q (q (w 0x2440183270d96 0x262a9880d0412 0x53a0c4c1891941 0x242a9818903b2) (w 0x53e4c087688013 0x26a20c4c3d70e51 0x87a104c12d1a2a 0x2401783871506)) (q (w 0x349402781828aa7 0x162c6af83f1070a 0x16142a981d90012 0xdb45df84728d97) (w 0xe141108791092a 0x154c2de817307e2 0x11ce00481d90d96 0x109405182e10109))))) (q (q (q (q (w 0x12541b485370882 0x4cc098812b0892 0x2644028804f01be 0xfc41c284730352) (w 0x16142a981d90012 0x137418985e081bf 0x4ac22e857c8257 0xebc1e583cd149e)) (q (w 0x23c2c286cb01be 0xcd406fc553001e 0x178429d8b268257 0x293c18982cd05a6) (w 0xdb42a9800f011e 0x76409583f1070a 0x1462098c2210012 0x42c06b83b10ab2))) (q (q (w 0x764004812b0262 0x30c09a85328257 0x13c0c182b508f2 0x4c608580d70016) (w 0x10340af8151031d 0x19f439782031a0e 0x4c43908221042e 0x76400483f1070a)) (q (w 0xe5a098c12b0aa6 0x357c527815f0626 0xebc1e583cd07be 0x23c06f812b0262) (w 0xcea06fc553001e 0x83c19d412b8892 0x4ac0278389078a 0x37c34b83c5070a)))) (q (q (q (w 0x37e2a981d90012 0xc0c24683fd0749 0x4ae06f85530446 0x154c09583c70015) (w 0xbca095c0df0606 0x4ec04b81a30182 0x88c06e810b1506 0x2d4c3b04131870a)) (q (w 0x293c007808f02c6 0x80c3978791091a 0x4c439981338016 0x154c0ec80090256) (w 0x37c180818f0606 0xf2c09983de8257 0xc0c0c7812b078a 0x37e2a980df0602))) (q (q (w 0x4ae1e481dd0e65 0x4c61668307138d 0x37c099c1dd0535 0x5461dd8504826b) (w 0xdb4423859b032e 0xc0c1f8880f105a 0x1b9c09581d9026a 0x2112095c0df0012)) (q (w 0x2e6433785cf0c52 0x1b1c2cd8313108e 0x23c1e182af057a 0x203c09583af001e) (w 0x2f1c1e7413581be 0x4cc09a812b01be 0x166c27e412b81be 0xa6c3208834826b)))))) (q (q (q (q (q (w 0x37c14d81dd01be 0xa241a281ce8307 0x33dc33f87670da6 0x65c5a183bd06ea) (w 0x1ecc4d387990a0a 0x166c04f80e30652 0x3c047883f105a 0xa6c174838b064e)) (q (w 0xf041f88301031e 0xe140c1840703b2 0x4ae06f80090256 0x4aa0c1c8590581) (w 0x37e06f829b03ba 0x89c15d810b0445 0x76406e83850257 0x65e06f8c230012))) (q (q (w 0x69c0d4c1730019 0x80e61181d9039f 0xa5c0408aa5041d 0xbf413382e505c2) (w 0xa260ec82bb026e 0x37c004810b0019 0xf841e28288852f 0x2410183cd052e)) (q (w 0x18ea101c0df1846 0x78c3ed87e302be 0xaf64be805c8513 0x9dc144894115c2) (w 0x17cc1f882e1075e 0x4ec17e82670a76 0x240ec82bb026e 0x99e14b80df1846)))) (q (q (q (w 0x30c02983790a65 0x69c0d6800d0016 0xa5c133838707c2 0x37c611800903b2) (w 0xfc2101c203032e 0x9b61c3813704da 0x14c24b8c7706f9 0x34061826d0016)) (q (w 0x7640d381ad052e 0x65c06f8c230012 0x1264315833680a7 0x345c57041979792) (w 0x6940a185050f6e 0xe1c09d8379032e 0x3c04784ed0526 0xf141d78203031e))) (q (q (w 0x308c02983cd052e 0x340ec800901be 0x6a4611405381be 0x8bc5e4844e832f) (w 0xaec09b8033032e 0x7641e6829707c2 0x14c06f8c230012 0x308c0ec8053039e)) (q (w 0x111c29b403381be 0xf542ac82970272 0x37c611800903b2 0x295c2e140538066) (w 0x1fc35941a78b0a 0x102c04f8753034e 0xe1c09d82670a76 0x240ec83ff006a))))) (q (q (q (q (w 0xa5c029803301be 0x14ec1b682cc8067 0xcc09b8139006b 0xce0ec8009052e) (w 0x2401980d70019 0x872019c0df1846 0x32bc196405389ee 0x83c1068109074a)) (q (w 0x13740618a8d0426 0x1fc01a853280ff 0x43c3d4838707c2 0x24019800f011e) (w 0xc7c3db88a0806b 0x1e41f880df875e 0x65461f82bb0606 0x28b443580b50016))) (q (q (w 0x1ea40a1810f0d3e 0x32bc25887568273 0x84c10682210e7a 0x69c3c78138834f) (w 0x2d41e7826c8273 0x89410f878f10d6 0x6420d3c7a9021e 0x4ec061807f0a26)) (q (w 0x69c09c853b1672 0x23c08787a9006a 0x7640048033001e 0x1e406f833e806b) (w 0x4ec09585e70a76 0x3044178195187e 0x1e3c516886b016a 0x43c01a83850446)))) (q (q (q (w 0x1ea40a181d90d3e 0x3c04780090066 0xce24984b68013 0x63a01ac53b06f5) (w 0xb7c0c7407f8c86 0x37e03d818e8183 0x4ae29b84090a71 0x150404f87a30cbd)) (q (w 0x93c05d84888273 0xbc052876101ae 0xf2c6028387060a 0xc620c8c1d9079a) (w 0x2fc2be88df1a12 0x6740cd81370ec2 0xe1c01781910342 0xf2c1e688ad180a))) (q (q (w 0x2c40ec83af078a 0x646007889b0012 0xc7c47784af1191 0x145c2c284b106d2) (w 0x2ec126833f1322 0x23cc180800f017a 0x31f429d80dd026e 0x7641c283f1012e)) (q (w 0x644373804f180a 0x12e4464404f80a2 0x13e0278760812f 0x1614007832b1135) (w 0x3ca06ec2b50286 0x40406e813b0a76 0x5cc05d884511be 0x302c15a88ad02d6))))))) (q (q (q (q (q (q (w 0x13c3b080d70712 0x2405881d90322 0x742027c00f1136 0xc7c2c281a50166) (w 0x2440381d911e6 0x21140b58ba11192 0x1d84027880b03c2 0x16142bd8d088167)) (q (w 0x232423888f3063e 0x1443b0816b1742 0x1d1458684dd0166 0x201c0f0884500ba) (w 0x226c058804f1016 0x1d82027c009001e 0x7ac405805190d6 0x13c3f581e3108a))) (q (q (w 0x174081897c809f 0x17bc0e888c90286 0x239c4368761020e 0x24007889b0162) (w 0x202c37488df0b1a 0x187c0f487eb03ce 0x1504027882903b2 0x2322027c0090162)) (q (w 0x150406488d51542 0x144414804f11e6 0x144414858d015a 0x7dc02786e911be) (w 0x3ac26888f280a3 0x14602887eb009e 0x1d82059c54111a9 0x235459c87a90186)))) (q (q (q (w 0x146028853b0a82 0x3762008b270ac1 0x40e299810b0ec1 0xc4c190879716e2) (w 0x41e007889b115a 0x2eba09bc4dd0bc1 0xaa426f804309ae 0x3742a7854908fe)) (q (w 0x19742a28667056e 0x9446f8d0905a2 0x40c26e81370612 0x144422804f11ce) (w 0x41c04f87b30ea6 0x41e1ba86608207 0x15242ab80e9085a 0x16ac50c859b0a9e))) (q (q (w 0x13c473886d0aba 0x54404f87b30f46 0x226c08188290b36 0x157c46440e9801e) (w 0x174c02788f301da 0x23ca081c0e90a76 0x14ec08188ef0962 0x15043a140e981d2)) (q (w 0x226c080804f1a12 0x237c0288845001e 0x180a081c0e911aa 0x175c09bc9010ea6) (w 0x5ae04f87b282a3 0x874135801906a1 0x19ac3af83b70df2 0x5ac301837506e2))))) (q (q (q (q (w 0x55c0ad813716fa 0x404456831302a2 0x14442280e911aa 0x239c027800f1136) (w 0x264c301413790da 0x13c09b89eb0dee 0x3c44d88ad0626 0x3a446a8051108a)) (q (w 0x10cc00d8876826f 0x267448a81518b96 0xcc42da803b0202 0x27ac37b89930e8a) (w 0x239c43685410626 0x3c44d88ad009e 0x3a446a8051108a 0x2ca0b5c1370b2e))) (q (q (w 0x12f404b40b381d2 0x14942e5840f0942 0x1adc480899f0ea6 0x149204bc059009e) (w 0x1d144c9891502a2 0x25c2eb815b00ba 0x2354080804f0166 0x21b4028884501d2)) (q (w 0x3c44d88ad11ce 0x172a04bc1370b2e 0x14342ca85250866 0x150429240b38b2e) (w 0x3a446a81010042 0x144422800f1136 0xedc1d9868682a3 0x2cc0a8845101aa)))) (q (q (q (w 0x267c3a9826b04b2 0x1adc480821b0d56 0x5ac04b8b7d0d6a 0x21b44568313026e) (w 0x2354080804f11ce 0x2114007889b01d2 0x1614301409780a2 0x7f41e28175023e)) (q (w 0x3a446a800f009e 0x20a2059c103012e 0x24043a980b3002a 0x226c46a804f0bae) (w 0x3a40288845001e 0x13c2a080ac80a3 0x47a059c0e911aa 0x166c41481fd078a))) (q (q (w 0x1440a180b30b0a 0x14ca028c00f012e 0x114204bc4f9022a 0x2c7c13540b380de) (w 0x38c14c86f900b2 0x98402882ce81ab 0x3c44d80511016 0x3a60ae8bae80a3)) (q (w 0x120a081c1590801 0x169209bc0190036 0x7ea020c0410086 0xf8a0a8c25d04b2) (w 0x63a0acc0f90a3e 0xa2c0c7416b94ee 0x656599818e8323 0xb320cdc48f0531)))))) (q (q (q (q (q (w 0x11f41fc419d88a6 0x1d14219801b0076 0x16ec2008299015a 0x217c46c80eb00ba) (w 0x215c34141a181e6 0x66c05680eb1186 0x100414c803b0036 0x149402e87450a46)) (q (w 0x49a0d2c05d0e8a 0x108421987bb0e32 0x17405680eb0e8a 0x20e420b883c834f) (w 0x16ea0d4c83b1086 0x23020d2c1a50a12 0x2a220d6c0f31226 0xbe414641cf8946))) (q (q (w 0x10c16a41e7801e 0x2d9c192806b037e 0x267c0b287b50982 0x2b407580ff12b2) (w 0x15e40718329067a 0x304c0c741658832 0x27f45fe81be83d3 0x1743a7868f0ab6)) (q (w 0x1ac0ad89a883d7 0xdd412086cd07ae 0x1be418989c704d6 0x40435d41fb81c6) (w 0x229450482d08407 0x8be2a082d08437 0x165407c80ff06a9 0x69e0d380070ab6)))) (q (q (q (w 0x4044268165111d 0x23c20b2c101112a 0x692126c8c70abe 0x1334075416582ca) (w 0x81c102820a834b 0x69c36285e4849f 0x1743a7888b16f2 0x13a419087970636)) (q (w 0x69c0808006834f 0xc843cb83d10636 0x6c20d3c0b109d2 0x282430742599366) (w 0x36005800c84cf 0x23842a086db0fc5 0xa26300813884db 0x1d9a0acc1590b29))) (q (q (w 0xb8c0c7428b86aa 0x12b424f856e851b 0x222c2d880f4852f 0x1744c9896d114e) (w 0x6fc2c5829681eb 0x48214bc05d0d1e 0xd405841218a76 0xaa61068b9c806b)) (q (w 0x19c215aca0914e5 0xdec50442bb80b2 0x165c2e442c18a76 0xd4436b42cf897e) (w 0x62c09042d5850e 0x38c02e80eb12b2 0x130420a84a68243 0x1d941a884f700de))))) (q (q (q (q (w 0x137422a86590462 0x18542c2857d0afe 0x1144167859485bf 0x27c200806f0ea6) (w 0x12ca0cdc2990336 0x48217cc42709aa 0x177c48c4121898a 0x15242f543078bba)) (q (w 0xc6616785b106ca 0x19844bf825b0131 0x54c18c86d119ee 0x17f204cc3130b42) (w 0x70212dc2030466 0x50c2dc432b81fa 0x2cc200432d8802 0x3dc1aa40b38532))) (q (q (w 0x131a198c0b301fa 0x14c4275433580f6 0x1944287878a866f 0x2aac2b8839b0b0e) (w 0x27c3d1803f007a 0xca43b6805d0e9e 0x1a643938462867f 0xd162e280750122)) (q (w 0x2e4c07c847717f9 0x6fa1a8c017029a 0x57c14b437d80d6 0x155a14bc05d0e9e) (w 0x197416885490a9e 0xe9604f87b30b16 0x15f21ddc4db042d 0x19a42c2838f16e2)))) (q (q (q (w 0x135a1c7c14309fa 0xda21dec4c30ad2 0x1a2a023c493008e 0x3721e1c6030b0a) (w 0x3762c582d10a76 0xf1e2b78a310cd9 0xc1a026c04d11c1 0x197445243c98b12)) (q (w 0xf3661788a08797 0xdaa195c06f0655 0x71c20e8091062e 0x46c256845b0d1e) (w 0xf34456805d01d6 0x229c42888ab1142 0x66c16781588237 0x222c42681b118f6))) (q (q (w 0x27c3a9888f112a 0x121a0acc05d0316 0xdf20cdc5cb14e6 0x236418c833108a2) (w 0x27c3a9829710be 0x7ea1bec05d0d1e 0x27a40ab885f0032 0x10042cc852d04d6)) (q (w 0x17434781af0532 0xf7e18983290d56 0x23021f0c15f01b9 0x3f405883e106fa) (w 0xdf62f483df0202 0x40c1b581270d61 0x25b4195831701ea 0x214445288a10b62))))))))) (q (q (q (q (q (q (q (q (w 0x1d4c347837d114e 0x3d6007809f00ba 0x222c44782971125 0x3d607a8127801e) (w 0xc0414387e50131 0x1641a082e30daa 0x81c13b829f007a 0x3dc57387b7037e)) (q (w 0x1ecc3d1875301fa 0x1aac02e868f0f72 0x14ca04cc18f0652 0xa1e194879916e2) (w 0x130443884510a19 0x157c07580ad19a6 0x17a404c82870a76 0x48418980fd01ce))) (q (q (w 0x58a04cc7b90f46 0x8d415282f70792 0x11944488671129a 0x56c39886e503de) (w 0x9d434e8451047a 0x269c04c8071049e 0x17a418980e30242 0x3f407b81010aca)) (q (w 0x6fc1e685748133 0x229c18c835500d6 0x1a3c0c585b110a2 0x3dc04f805d0ea6) (w 0x404058809901fa 0x8140fd409981ea 0x1aac037815704d6 0xca414c84010b6e)))) (q (q (q (w 0xc62090c5e90626 0x7be18a816386aa 0xc04172823304d6 0x194037818f0fb6) (w 0x1d4c355805900d6 0x27c19482990b6e 0x2640908851114e 0xde46748a6e80cb)) (q (w 0xdfc32b84dd0a66 0xca43cc88a10626 0xa2a04cc0e30d22 0xc2c32a823104fa) (w 0xc4c42b88c302a6 0x1ffa090c3290f32 0x40407780b10132 0x19407a81af01ce))) (q (q (w 0x1b3409082408133 0x55c1ba801907ae 0x1004169826b0076 0xca435580990532) (w 0x19445088570626 0x150419640658bd2 0x14cc27c898e8133 0x964073800f019e)) (q (w 0x3d6032800f01ea 0x1d4c07a80b30631 0x222c44a888f013e 0x1960078065109a) (w 0xc4c32c85cf01d9 0x1e640738a9509ba 0x133c33d40b38652 0x22943ed815d0b0e))))) (q (q (q (q (w 0x3f407b807b0166 0x137419487990636 0x3ac056847d152a 0x16402e868f037e) (w 0xdec29d80e707d2 0x2ce03281010162 0x2cc0e585cf0ca5 0xca43d1879919a6)) (q (w 0x137429d800f013e 0x404058837b152a 0xaa2059c06501ce 0x2c405989730426) (w 0x2ce03280e70202 0x14ec25c84bd01d5 0x68207ac37b0856 0x3d4090c0b10a82))) (q (q (w 0x2cc032829900b2 0x16450d82dc81eb 0x3aa0fdc2990856 0x19211ec2990b5e) (w 0x10a411e41fb83f6 0x7ec03285770483 0x224a059c0b301ea 0x1f6207ac00f034e)) (q (w 0x4ec192820100b6 0x198c32f836d0876 0x109c1b4852101b2 0x12e44c78467081e) (w 0x213444a8059096e 0x16e25e800f019e 0xec409d83870939 0x12e44c7842701ae)))) (q (q (q (w 0x19c206cc1fd001e 0x22720d3c94d0486 0x63c03d87d90006 0xf5c36680d9034e) (w 0x6fc0a4815b102e 0x12f444d847d00b6 0x26cc02583c30c06 0x3fc07c809301ea)) (q (w 0x126c2f481af01ce 0x1ee43d18753109a 0x1743a2868f1116 0xdec05880e3134e) (w 0x2cc0078065019e 0x16ec207823c80b7 0xdec058805b1366 0x3c0598065019e))) (q (q (w 0x14cc27c868080b7 0x103c1ec406581ce 0x3661bb88028167 0x35c13940f593ae) (w 0x87c29d8c63079e 0x894137842907e2 0x17dc65785fd044e 0x23c00481d916ae)) (q (w 0x13a06bc00f00b6 0xdb406b4149929a 0x40410189c70466 0x2c419486ab0ba6) (w 0x3c02d808f0012 0x10a45cb8138834f 0x2405881a70582 0x174c007805b011e)))))) (q (q (q (q (q (w 0x7ee2a08428834f 0x3ce45282c101e5 0xc4c19487990ca9 0xbe4381835c843f) (w 0x1b1c0f187db0852 0x159404781af0582 0x23c10f822588da 0x16c00782530b9e)) (q (w 0x1aac12d41a7834e 0x23c00480b10652 0xc4c3c0800f00b6 0x16c04783290f32) (w 0x4040fd80f3001e 0x24058800f011e 0x69e0d380f380b6 0x296c0cb807b1319))) (q (q (w 0x173c2e9865909ba 0xdb4101823301ae 0xca416986ab0f32 0x23c08081af0626) (w 0x16c00480b1001e 0x1bd417140d7834e 0xcd4180807b0b3a 0x1b1c0f187db0e06)) (q (w 0x3c06b82250492 0x69c02d81d9035e 0x2e422640d78aca 0xbe452d89ef1a8a) (w 0xf540b984270886 0x2e65d4846d03b2 0x28f419a851b0001 0x34ac611807b17d2)))) (q (q (q (w 0xc3c1098ba90172 0x60ec85d308da 0x1da206bc0d701e5 0x1e644a680f38462) (w 0x5ce07189a70652 0xba4162819f07e1 0x11443b38173032f 0xdb404482030472)) (q (w 0xb4c0d986ab0d22 0xc4c104832901c6 0x4040ec85e9035e 0x24058800f011e) (w 0x21da044c0d700b6 0x104420d891508ee 0x1743a287a1063e 0x62c4e68a090086))) (q (q (w 0x22bc68a820900ba 0x22445388511142 0x3c0478101035e 0x35c02d80090162) (w 0xbf43c08cae8113 0xdb41018233038a 0xb4c35587990d22 0x764189832901c6)) (q (w 0x2c4007808f0202 0x28240ce41738012 0x229c42888a1115e 0x16c047800902e6) (w 0x2240c780d7001e 0x11443b38b4880b7 0x1e6418987b71222 0x81407186910652))))) (q (q (q (q (w 0x6cc33940898472 0x7640cb8089025a 0xdb40718691134e 0x80c189810105a6) (w 0x2405883290d56 0x8b2044c00f011e 0x8cc0e240d782be 0x1aac169826b06da)) (q (w 0x4b607186910652 0x12120b9c36d1629 0x265444d889d191a 0x8ec4718152833b) (w 0xc4c32185ad040a 0xca4355827f033a 0x3c02d80e3134e 0x8ec101415380a2))) (q (q (w 0x24058808f0112 0x32dc1284089801e 0x67653e823b05d2 0x16020a9c153031d) (w 0x115432c8a5d09ba 0x5a454483930722 0x1440a18899132a 0x1e6404f87b3113a)) (q (w 0x16c190877b0652 0x9dc521419f801e 0x22640a9805102d2 0x16402d800f113a) (w 0x1a3c0cf81bf034f 0x69c050419f80ba 0x286007819f035e 0x1ecc0cfc631071d)))) (q (q (q (w 0x28841948799013e 0x16c19487990626 0x18820d3c0a100a2 0x12b426b839108c2) (w 0x1d4c398850d07da 0xc843bd809f0f66 0x6ea0d9c63111b2 0x3f411f82990036)) (q (w 0x27940d984510037 0x248c56c885f0c62 0x1440af815b034e 0xca43b6809f0f0e) (w 0x41a0d3c05b0142 0x238c1d9867f0c1a 0xdac32a85d111e2 0x2b9c14f82070506))) (q (q (w 0x27c3d187b70626 0x2372083c3290f32 0xc4c31e41b381ba 0x135c5488074838b) (w 0xd041aa869b0a1a 0x3dc07e810680eb 0x28402881a70802 0x67c47840a180b6)) (q (w 0x27c3d9805111ba 0x57c02d83290f32 0x3c0e2808e820f 0x284194879900a2) (w 0x289c1014107820e 0x16419486ab15ce 0x41c0cfc1011352 0x28400480b1011e))))))) (q (q (q (q (q (q (w 0x135a050c00f02a6 0x291c23688c705be 0x56c0a185d50626 0x23c443488e302ae) (w 0x1740c5809f0ea6 0x3c44c83290f32 0x41e050805b1246 0x54e07383b5030d)) (q (w 0xb244c68a570e3d 0xa6413580590466 0x1aac3dc878702a6 0x54e13b83130652) (w 0x64461853f00e9 0x80c5798165040a 0x6bc0a980b116fa 0x41c0ab815b0586))) (q (q (w 0x62c34787b90ea6 0x3c19486ab00ba 0x11b422a81e70df6 0x17540a18a4708d6) (w 0xc620a9c0a100b6 0x21c447588cb0662 0x284523846d02a6 0x1d4c2ea815b0286)) (q (w 0x197a0a9c05b0f72 0x195c65f84dd04ae 0x79c37d80f50c02 0x1e8c2ea81070142) (w 0x3c19487990f72 0x54c56c831300b6 0x6403a40f582be 0x6845be82030a7e)))) (q (q (q (w 0x236407a80b119ae 0xb0c0a98ad910be 0x1d4c0ab815b02be 0x1aac02e868f0f72) (w 0x1d200cc00f0652 0x273403788f7086a 0x1154236888f0362 0x213444e8b79148e)) (q (w 0x1d4c0c58019112a 0x3c2ea87b900ba 0x50c05082c300b6 0x6a00cc15702b6) (w 0xb5200dc3290eda 0x3dc103803d053e 0xf600b87b715ce 0xd8c2a783670209))) (q (q (w 0x197c5728b6f0a92 0x3c42688950c02 0x14745d1815880df 0x18ec05583b700de) (w 0x79c37d82770736 0x1ee43d187870baa 0xf444e8899002e 0x100402e868f037e)) (q (w 0x1854161801900b6 0xd12037c00f0142 0x180424d833f0d86 0x5c3dc8753024e) (w 0x156c42688951132 0x1a3c0df803d1126 0xb0c02d840100ba 0x7aa03ac00f0c2a))))) (q (q (q (q (w 0x224c03a80f90196 0x226444a884d113a 0x1a3c0df8017007a 0x16c007805d0802) (w 0x6416180a10c2a 0x3094135401980de 0xdc44c0403d8b6e 0x1a844bf827904ba)) (q (w 0x1954118823b07b6 0x6dc12784510ece 0x1e6430a815b02ae 0xf407e80e3134e) (w 0xc4c05085d504a6 0x640c783290d56 0x19fa037c00f00b6 0x14a44bf832f10b2))) (q (q (w 0x230c612806904f2 0x6fc3db8ae710ae 0x94c01e806f04ea 0x1a3c0c780a1001e) (w 0x6419486ab00ba 0xf6189805b0baa 0x1a8417483fb07e1 0x275c13b836d0402)) (q (w 0x16b44bf87e3036e 0x2b644f0809504d6 0x63c007815f1246 0x38c4d383290d56) (w 0x1be189805b0baa 0x25fc1978859029d 0x3f403482790596 0x6fc3db8ae701ee)))) (q (q (q (w 0xc4c01e806f0802 0x174347818f0142 0x6419487990d56 0x31fc03084d6807b) (w 0x50c5bc8253111e 0x692030c18f035e 0x2441aa406f8a9e 0x13fc0378365175e)) (q (w 0x156c1a880b1008e 0x1a448582531126 0x223c3ec805900da 0x9d43038401037e) (w 0x1a3c0c5874f00c2 0x17543dc805d0ea6 0x225402d818f0c2a 0xf4007889d109a))) (q (q (w 0x4a200cc0190142 0x308c349800d00aa 0x76417e830101b6 0x3c04781d9025a) (w 0x50c0cf400d83ce 0x4040d78645001a 0x7840f180090162 0x3c04783130baa)) (q (w 0x63c3548088801b 0x6402d80a1001a 0x4b418080d6801b 0xc4c044818f033e) (w 0x23c058810103b2 0x2419486ab001a 0x942006c00f0032 0x9dc119863b02e6)))))) (q (q (q (q (q (w 0xca435582e305ca 0x2414480b08033 0xa6464c826a807b 0x152a02ac3290d56) (w 0x135c0b384ab086a 0x228408d83cd0c1e 0x62c04f8753114e 0xd540db88af00ba)) (q (w 0x10444580f701fa 0x18642888ad0622 0x159c6478437083d 0x195203ac8ad1156) (w 0x18424d8075069e 0x3f407b83d70e52 0x1db444588510202 0xc4402083290f32))) (q (q (w 0xc541514061915a 0x115432c85a50c3a 0x16142be857f09ba 0x228408d84d7114a) (w 0x1e6404f87531116 0x22bc190877b0652 0x3c14c81370622 0x16c00688ab115a)) (q (w 0x2a4421b854a80eb 0xd540b38567191e 0x196c18a82330b8a 0x2144453856501aa) (w 0xca43b6809f0ea6 0x16418880410586 0x22ac4568299026e 0x1b0c2e240898936)))) (q (q (q (w 0x126c04488a50206 0x18414c813700ea 0x22ac42883110082 0x27c3a988ad1116) (w 0x34457805b001e 0xd7a030c1430586 0x141c24085290b62 0x228430784d700d6)) (q (w 0x1d4c4568851114e 0x22bc190877b013e 0x100402e868f037e 0xc44007888b00c2) (w 0x4aa03ac00d00b6 0x2c7c2b38089881e 0x2c420080e700ea 0x6fc02c888b0bae))) (q (q (w 0x3402e868f00c2 0x107a030c05b001e 0x40407e80f70312 0x1db42c788ac80eb) (w 0x3c445823b0652 0x1840c7805b1156 0x22bc01e800d115e 0x18602d800d1156)) (q (w 0x1db403780750375 0xeec40c40958652 0x2540ae8147114a 0x16c45588510936) (w 0x222c08080b1115e 0x256030800d001e 0x141c02183550949 0x135c4e6869d077a))))) (q (q (q (q (w 0x6dc04a88a10c1e 0x18544558851114e 0x27c3a988af00c2 0x16c02e818b0d1e) (w 0x3444580f701fa 0x2240dd4095801e 0xca43b688af1156 0x222c08080b101ce)) (q (w 0x1a3c04a81bf00b2 0x16c007800d00ba 0x228403581628113 0x229c04a81bf0112) (w 0x1a3c04f875310a2 0x222c07b80fd00ba 0x344a044c00d001e 0xd3402d809f0f46))) (q (q (w 0x3c006888b0112 0x6fc02189cc8113 0x6c2e2404380d6 0x1d4c45588510d86) (w 0x138445281030586 0x126c03080590286 0x27c14c84010076 0x34445805b115e)) (q (w 0xe8a00dc089001e 0x242c1b68d330c7e 0x63c11d80af04a2 0x6bc270801d0036) (w 0x1754030888b1156 0xca4355805d0d1e 0x100414c80590286 0x16c007800d0112)))) (q (q (q (w 0xc040f780548037 0x158c195818f0fb6 0xec00d88a11a2a 0x6bc04484010532) (w 0x1d4c4458851114e 0x3402e868f013e 0xf4455401b801e 0x6c02d801d915e)) (q (w 0xe34511400d801a 0x6e46588c70d0a 0x11b4270807b13e1 0x1cc1eb86988077) (w 0x27cc0e94055802e 0x65a02dc00d106a 0x38c34882d306da 0x2c2035c31300c3))) (q (q (w 0xec1e1857f0326 0x1374155403b88da 0x2ebc33e82b70216 0x180c2a484c90162) (w 0x2b840b08a730cba 0x185401d883d0072 0xee41f81430936 0x1e6404f87b3071d)) (q (w 0x211422c82db0652 0x2e9c423806f0076 0x126c006814300b6 0xee043805d1326) (w 0x12f455285850959 0x16e50d89ef190a 0x210c21583c30161 0x63c12985cf142e)))))))) (q (q (q (q (q (w 0xca43b6805d1326 0x19da039c40f001a 0xcc10684bd09e6 0xc041728af111f6) (w 0x3402d807300f6 0x2ea4084403388da 0x3212019c0330bde 0x2c425b82570216)) (q (w 0x180c22a84bd09ba 0x2a3c539865d0ac2 0x3441e803915c2 0xec02e89930e9e) (w 0x216c23d40738066 0x226452858b056a 0xebc13b836d0571 0x17543db8ae7138e))) (q (q (w 0x661808018812b 0x1744c980950111 0xcc01d80e30df2 0x1cc2f780e700f2) (w 0x229416082d08143 0x2d4c11187908157 0xdb41f883050606 0x2b9c4e383af04ee)) (q (w 0x2ec05080ab0f6e 0x1cc2f78ba701ce 0xec07186f90066 0x1ec18083728067) (w 0x20d403f800d106a 0xcc028803b001a 0x1ee00c807e80e7 0x1e45d380e716d2)))) (q (q (q (w 0x14401d80730bde 0xb6c42340738066 0x1744c9808880ff 0x17bc03c80e700f6) (w 0xcc028807300fe 0x12b2019c00d0076 0x13744a485851282 0x9dc31685cf0cb2)) (q (w 0xca43cc831315ce 0xd201dc46d106a 0x1744c980ad0c06 0x5e45d481d0806b) (w 0x22fc2dc80b080e7 0x39c10b8a1d145a 0x2c203dcb6903a2 0x1b0c304407f8a86))) (q (q (w 0x21ac39040898a8e 0xd461f89f51006 0x9b201ac09f0f46 0x28602e8993045e) (w 0x22943ed86c3115d 0x19242e78b128157 0x210c300878b0452 0x15242cb80b106f6)) (q (w 0x12b4025806f0a76 0x20fc4a088470386 0x1db404f87870936 0x1cc08440af8652) (w 0x9ac030894c8197 0x7440e980e700b2 0x1ec18986430286 0x63c07186f9134e))))) (q (q (q (q (w 0x2bc0658051162e 0x211a030c033001a 0x1ee41e87d10d86 0x74429980c30211) (w 0x22429d826b01ce 0x2c5c0c7811905a2 0x1e1c07186f9001e 0x1744c9807b013e)) (q (w 0x28405840af801a 0x2ac18980ae8143 0xb42057c05d1326 0x2bc01a837b0a76) (w 0x3402e899300f6 0x74c04482ba806b 0x190c07681430232 0x14458b818f0ba6))) (q (q (w 0x2ac03d80a1006a 0x1744c9800d001e 0x27c3c380e3134e 0xf1a019c0610066) (w 0x252c433839904ee 0x2fe201ac8dd1156 0x3c0198061801a 0x1ee00780608067)) (q (w 0xdc41ba84031231 0x141c53c85b10c02 0x1d4c3c387a3095a 0x211c3dc84d90abe) (w 0x20b441a88391086 0xe0c52b40a1801a 0x422057c5e3095a 0x318c2af40d5945a)))) (q (q (w 0x1e8c50e80310036 0x3540588109013e 0x29b2050c0330142 0x3406bc00f09b2) (w 0x3d669b860e81b7 0x2bc081c6c9187d 0x43c02f8108815f 0xabc1f889d10f52)) (q (w 0x11bc34a8293055a 0x175400780af0de6 0x17e01980a101b6 0x932057c3cd0795) (w 0x12c2a08487082e 0x1744c9860316b6 0xcc050805f0162 0xbf)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,69823841890956428568674337),(1,1585329197147217937),(2,3689758668148806246429),(3,252567274286698577183388196886),(4,1761313),(5,98967590600851),(6,1523743),(7,183),(8,529900602249921688370739273760),(9,8523359635189951356974),(10,193519885221917),(12,433327376132863006343822524438),(13,113647513473874140777267255),(14,126456319918113),(15,96217938944145),(17,3416411),(18,120409074057373),(19,3394610785512998518806),(20,932356183070220359),(21,986406526565720217),(22,100953423491586956664102926),(24,14698045552),(25,113811937034272),(26,63145348291003744990502854103137042524),(27,12322934004626561294350),(28,981871590386171934),(29,39050514736448500626951366785905180698),(30,7584145441),(32,58830448975883),(33,100955857984381888701390859),(35,7933054828629254611086),(36,851283145722814632),(37,5839126560),(38,579421832443434104232287133722),(39,15704342561),(40,1917034),(41,30226576909051202770370594),(42,193128923104894284342929514506),(43,111611974221965),(45,71032472508617733045485598),(46,428),(47,8671005644823103725600),(48,12483739702),(50,8080646800015620685847),(51,69520835506133846121111594),(53,48359209748110785410031638),(55,7583899680),(57,8670956116772075593875),(58,193140409412957761349448032266),(61,1523766),(63,14362026009),(68,871579307606798965914080698400),(69,1630431714076123171),(70,842260551761551505),(71,12214255649),(72,409868250168680467),(73,69823436008529866393845783),(74,767593857235061012187528249366),(75,986407080079646867),(76,986336149297684502),(77,53199082463666751791022216),(78,927827294809686048),(79,413),(83,120407127646320),(85,12987489714874536640544),(86,6174736416),(87,981897980947152928),(88,1753174),(89,103371201253783323810660439),(92,4766938251957524535259148955312161),(96,792727004046802990),(99,120409073803376),(100,62127708831773),(101,1058466322848153759),(102,127006882013353),(103,14564114486),(104,66196621656182437750923407),(105,986405979695562898),(106,1058466323385024671),(107,981897979067891742),(108,8043465012762707943446),(110,968323949811458074),(111,113809185431598),(113,432),(114,117657945636893),(116,17614299410440977953203345825040949275),(117,5906235424),(118,127008761372879),(120,1612398075589746786),(121,13652184947094119211063),(122,927843788020727840),(125,11437373171306787553299),(129,981902927005474909),(132,1925266),(134,837753103238774817),(136,981886983549452321),(137,788217356233130129),(139,128650377486435),(140,13577839586020957044783),(143,66497856896849516015362202),(144,981902368658677782),(145,50031806079031),(146,777520042916281023267550462007),(151,837755302262030369),(152,11437949715072487456823),(153,10469253151),(154,884765),(156,852055),(158,87421510426771),(159,1058470171944542355),(160,981870486713802783),(162,1012721392360838498943123038222),(164,91282532722869768208785422),(166,50583642497050),(168,1360118426701742121),(170,114860719424477891580616733),(179,222846737750257574251306500102),(180,62129588461610),(181,12550774830),(191,8117553791813754798236),(192,8043627195683057156252),(193,503669412778013579396135590465599860736034),(197,3514703),(199,1425454),(200,102815948431406),(201,1040453024387555530),(202,1058448728111824942),(204,1040432130981970062),(205,1585386929426989088),(206,51513710589879608631645259159558283286),(212,69521278372140895468978206),(214,103371644061222675201843222),(217,69521278376587312035520538),(218,12617982821814394675215),(220,1035947767908458579),(221,1612350795918393382),(222,1288047087694594070),(223,1288047087694594062),(224,1288047087694561294),(227,117269752556261899925921871),(228,103366643605651),(229,8523413693780991590574),(230,1040434330005242015),(231,109411956121223640170160143),(237,10671513712),(239,63145794006324741490645561294937595938),(242,972895731106128019),(244,1058470170803527726),(248,1360113478899384334),(250,1360113478899417102),(261,1360112928808026126),(263,1400978),(264,1466514),(265,1859730),(266,8080637785668333297823),(267,12483444794),(268,3481903),(269,981902378993664032),(270,14905419600110310195234),(272,1417362),(276,1053929183887818782),(279,6107619360),(280,194620672491619),(283,1612345298024587305),(288,69823103431138356519755798),(290,102815008776220),(295,166029410197518),(297,8670987648569691291822),(298,13577857559735456030768),(300,117661570089014),(304,5906030617),(305,788217356300238993),(306,118210050777247),(307,963883582437670944),(308,1396146674501828646),(309,1396146124410372118),(314,355810211233259546),(320,264949393471234821048244518918),(322,17531121683048928624328710),(324,7584145495),(326,96768432914478),(330,128654538801323),(332,17594266599438),(333,1277980),(336,33853022344527157685223464),(339,12550660253),(341,1585382527622414368),(345,1288114707726852110),(347,6107578442),(350,6174736464),(351,1941645),(358,720952),(359,193519348719648),(360,6107627552),(361,30790016974870),(363,113804889907271),(365,981871587769540638),(374,981868287489605656),(377,8006733705887108972692),(378,57494912166266088324436131545224568858),(381,6899870500373311791134),(387,202317723639887),(391,1058466873409659082),(396,1837662168725184544),(399,62128581705807),(400,416),(401,100067639189650),(404,420),(409,113260302057487),(410,8523382166934332498065),(411,70730646931627688827117610),(412,4169446095849487859729),(413,846779546095403168),(414,424),(417,118208171581587),(420,481935193209544730),(421,106393515726244408491163680),(425,8634112154475721965615),(426,1841990940500246534),(427,1012721393541430119660534218762),(428,1824012830304206920),(429,1053968766305976368),(432,886435798775263908914981978191),(433,30226429353115760382459929),(444,119311441690777),(445,127008090284239),(448,963870386419859479),(452,56826413324833400894414988),(458,1414163272303001642),(459,414364155026751514),(466,504461439093399584),(468,896373164474025087224644976666),(479,6174277657),(481,12987566294214371893280),(486,113262180573242),(488,203424282624101),(489,15503999122),(490,121510733349021),(492,103371201177208931308200006),(493,463901001343385614),(494,1892498),(501,102815008776304),(503,986402131404865678),(505,12987219480201706864670),(506,981897974370271261),(507,995413729242972310),(509,129207784415402),(511,14832845001),(512,17594266632214),(513,34156176172663297475412002),(521,98967926202510),(529,12550856883),(536,7584178268),(543,8634062633025789968531),(546,6107619378),(548,98967590625448),(549,14942272545964605792262),(555,1040445322906222615),(556,128653464543262),(559,12765628834200420605963),(564,109411956121219791879364655),(570,103371644007149794470060087),(577,58830784872486),(579,119860592590929),(581,981871590386663514),(596,1504246261309063182),(597,1504246261309030414),(598,6174670880),(600,7584145496),(605,1053962173465280654),(617,1466519),(619,1585329197416046624),(620,113260301525022),(624,1058466322848104590),(626,59380809392170),(627,930965065718792147417568706594),(629,8634112167667311427626),(631,1058470169796796570),(632,12470404365078758055954),(633,986405429805555859),(634,104579684166878301086433358),(635,222657816272968),(637,8634062632476034154642),(638,884828),(642,753724),(645,8671010166568365187224),(646,224307083714632),(647,1693550279385694281),(648,14362042451),(658,1540279456911376406),(659,114906549280816),(661,26391433527334),(663,69519949954314326900072490),(664,8486484118005969707050),(675,8486322008206566809616),(678,846820507706706249576388157522),(680,85771571306524),(682,846820506821127387566534443087),(685,50032946708506),(686,5905842205),(687,62128313196576),(692,3724613747799608054975243769990684050920300571),(693,1558296054712647754),(694,13577515286163439878174),(695,1558296054712582170),(697,6174728272),(705,409845160357371918),(711,1612350796187099174),(714,1837523629521952844),(719,1747451636638949393),(720,208914390409261),(722,58830449360938),(723,12987435655186334015520),(724,486447589735653418),(725,5368971293),(726,6288294709540321106910483858055195),(728,193519348686880),(729,12322888959833724805134),(731,355810211233259542),(732,8080367507011749019670),(736,62129454153816),(738,193132550029904561722414415878),(739,193520221224992),(740,193520221159456),(742,203415154548791),(745,1917155),(746,1884387),(747,10551929453568162258970),(748,963856092365455392),(752,671794),(753,113259898961952),(759,113810125013137),(761,842269898684211353),(764,846779540457611351),(769,193520221216800),(771,10551749296938616569873),(772,1035927977369919527),(776,13282160193960348811304),(777,15638003880),(779,33853206811967894780739624),(780,6107619408),(781,143617366974359995321851920390),(785,7584178236),(798,203416832630834),(800,483357),(807,13577857593820316500016),(814,6107562016),(818,10551893420373029634070),(824,11142315338119445266446),(826,12987327562194717425696),(827,711654508400476190),(828,391843406298734618),(830,10604396574),(832,13825622094),(834,927825091356991543),(835,15089887040847405711394),(836,981868287556706328),(837,129207382008015),(838,86871083188257),(839,3514655),(840,3547451),(847,968361891486441614),(848,463901001410535438),(849,932341340871843994),(850,927828394320977935),(851,111229661555400266396516400),(853,3449143),(854,8634058098081557733406),(855,884827),(860,1053929181136314398),(862,842274297200484497),(864,247605237042488134778759692312),(877,1585329197147226129),(883,103365435662481),(889,1058470170803519662),(892,3547447),(893,129207784276138),(899,981902926938300506),(908,3187015),(910,3219811),(912,14630928474),(918,3187019),(923,986406526565638286),(924,3187027),(925,15436234854),(926,1196144),(930,3514711),(934,120409073991837),(935,3514715),(936,10470178844),(948,203416228290615),(949,827042477460455760500823244872),(950,3449191),(953,1040455773099507878),(957,3416427),(958,3481963),(959,986399381686542483),(966,3481969),(967,968376734960574611),(968,124806650757288),(972,3449203),(974,1558295504352665629),(980,118208171557017),(981,981863891188031569),(984,1414180314733232157),(988,3383355),(998,684626314170916880),(1002,1053945129088696474),(1018,1040455772025569454),(1024,409871550515511325),(1033,1053958323832209555),(1061,1040455770481934478),(1077,87421711753363),(1085,1585355589789032478),(1105,3473467),(1127,13651572478434511044624),(1128,1819657666223194162),(1146,1504246261309063238),(1150,11142342353119804121105),(1154,126454038577241),(1157,1058459725644046478),(1158,1585380328733376544),(1163,85771571404881),(1165,711647913478316047),(1166,193519952330781),(1167,12987489725870190493728),(1168,206715770167384),(1170,102815008776282),(1177,1585352840539996192),(1182,126453501706321),(1184,86871082934302),(1185,3481959),(1196,3547423),(1199,71032435529555147406688412),(1204,87971601735822),(1217,208914457518133),(1223,12215009334),(1224,8117414155484147122321),(1225,3514721),(1226,1053968768856514614),(1229,15906513068),(1231,3449175),(1235,3547439),(1236,247715023680618510),(1238,990912328102273181),(1239,1058448728716075162),(1245,932341891634380959),(1249,842261101920067731),(1252,932341340804694166),(1254,1504264403250921486),(1258,1058470169796755610),(1259,8043600154838469697559),(1260,1040455770481967273),(1262,1053962723422486682),(1264,8486484158686758821927),(1274,25233383449),(1278,1558295504688332826),(1283,12765628834750780792858),(1284,117660227149882),(1287,711652307833905182),(1291,13208332681418425950255),(1292,25502253085),(1294,986376289995923603),(1296,1666460520423489586),(1301,1558296054712688666),(1302,986406526632845459),(1306,986406529451647123),(1307,8634062628074900676755),(1311,990912328639144083),(1315,1058470171944501402),(1316,25502113852),(1320,247614002861602096447494873094),(1323,13825605713),(1326,1711429987989159996),(1327,990912325216297107),(1328,1035946125889749142),(1333,936862535503962271),(1335,120410617782426),(1338,102815746990234),(1340,13872987458212880384030),(1348,1630365194696540234),(1350,116010692018355),(1351,190221619118106),(1352,1585329197415661585),(1353,1558295503815794717),(1354,1040449725517127830),(1359,856725237389638850564774412314),(1361,8670987648019868377263),(1362,1058466873409659027),(1363,986376289995956366),(1372,11745247374),(1377,788217906391629969),(1381,1035907085977919535),(1384,102815746965650),(1386,1612350795918622790),(1389,102816283861146),(1392,119857371389982),(1394,206715770167352),(1395,32439284351002),(1396,12322906976431257542670),(1397,927828392173494287),(1399,108202661326189092844003375),(1401,12322934004626561294410),(1408,12027678003709698695174),(1411,129207784677578),(1412,129207784538314),(1414,1540278906819895321),(1415,1558295504687980573),(1419,113811198836895),(1422,14362214489),(1424,1657386792460812367),(1426,1058470171944542412),(1428,8634062628076712738963),(1441,208914793455708),(1442,7674638252319962136712),(1445,13577857593823336398878),(1447,990912328102043805),(1448,990912325216346195),(1449,129207784317098),(1451,127008761258150),(1452,842273197286178962),(1453,119860592615502),(1458,711647909250457630),(1460,986390583647100986),(1467,481918149437284378),(1470,10551929453568162258958),(1479,846779546498138282),(1489,1058470171944599759),(1490,1058470168789909645),(1491,932333094467485841),(1494,842260551761551502),(1495,262473514573395310948597170186),(1501,203416228257845),(1503,127008761127078),(1504,127005338452137),(1507,103916399476766),(1513,1711427238203187229),(1517,8117513248419844145206),(1519,25502916700),(1522,208913383776285),(1526,102816485294234),(1528,986391685037899933),(1536,1044962122311000233),(1542,1040428282691272873),(1553,86871888756769),(1554,8486430115490425069607),(1567,14631010397),(1576,103366643630231),(1585,14362542169),(1586,963883580156223566),(1587,972895727415115923),(1592,86871619870750),(1594,115459191160925),(1596,534855083523247076908274466960),(1597,113261912137782),(1613,119857237606493),(1615,85771706040353),(1618,711654509138894875),(1621,70730646931632093518160014),(1629,119856431865872),(1633,539805937133561809179447034001),(1636,13355951674954057474095),(1639,118761685672083),(1643,8043744286519219970071),(1644,846779545021571226),(1646,129207784399023),(1649,109415461452999943349174379),(1659,15089887043596923011106),(1661,12175328513094859710491),(1663,128656685768782),(1672,13208350699117684908079),(1685,86871888822305),(1692,113260167405646),(1693,10469900381),(1698,86871620321313),(1702,981868291314917409),(1714,85768148754511)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2514915 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12b43cc84f711a1 0x1364189832900de 0x3441f8835108e 0x2da40e840a18bd2) (w 0x7440bc810881b7 0x41452f8108820b 0x2c430181058b0a 0x28402e899301aa)) (q (w 0x17e019805f0c2a 0x2864998b510cad 0x1ea2025c4d90095 0x243408a853b18ce) (w 0x264c0818109015a 0x162c48640d580ba 0x366073810f01b2 0x3401980d501ad))) (q (q (w 0x15040cd40d580be 0x41c3dc8752820f 0x17c06a80b10436 0x33dc098405f8066) (w 0x137405882310ece 0x195c2228655076e 0x1be418985e90246 0x356194879901c6)) (q (w 0x30fc41083b9072d 0x1c840e883430286 0x13e40f2410b8e0e 0xd6428080ac8237) (w 0x1954118876509ee 0x1e6441f85b10cae 0x1744c982cf0652 0xc4c35c86548247)))) (q (q (q (w 0xca43cc88351086 0x3d408780da824f 0x2ba402c869e81b7 0x229445083cd01ea) (w 0x4a631e88c6821f 0x1e1c39d86011641 0x1e641898129013e 0x36c1898a210652)) (q (w 0x49c1948799145a 0x157a06dc00d00a2 0xc4c51081290a82 0x1e6406d80b104ce) (w 0x135a06dc0510652 0xc4c51081290206 0x36c08380af0162 0x264c028800d024e))) (q (q (w 0xcc194879900ba 0x2da43d440af80be 0x20d407a8267021e 0x1c643b540db801a) (w 0x62c41e86ad038e 0x19f207ac83f00ba 0x14ec63880f50236 0x13642af84d700de)) (q (w 0x1744c98839108e 0x1ffa07ac51d0bd2 0x27d414d8b5b0056 0xae46586411686) (w 0x42a087ca2d07a5 0x7440a18103140e 0x3d4015810f01b2 0x264c3a785d3001a))))) (q (q (q (q (w 0xc4c04f87b30f46 0x1740c580af01b6 0xae019805f00a2 0x180c2c285410141) (w 0x2c40258107146e 0x3406d83130056 0x1744c9818b00a2 0x17c01983290f32)) (q (w 0x224a015c00f00c2 0x7fc01d40338cba 0x342bf817f0286 0x64c03f403b88da) (w 0x21ec05685d50fe2 0xec4c98585160e 0x34236884700ba 0x138c5d7403b8056))) (q (q (w 0x2b9c2ad84cd008a 0x32944008a930f3a 0x1743a7883f101e 0x1f4463886da808b) (w 0x264c02281fd03fe 0x185424d802b00ba 0x3441e8847106a 0x318c2ae403b8076)) (q (w 0x2c942488a6a808b 0x12e23682530c4e 0x175428580450535 0xec0f981f70096) (w 0x1ec43f140458056 0x13443d888e08097 0x154405583130096 0x38c25689930d22)))) (q (q (q (w 0x2412025cc3f00ba 0x12a02fc53b06f6 0xec0f981f9008a 0x166c5e9403b8056) (w 0xecc1b78124808b 0xbc4286818f0d0e 0x10f41748b6504be 0x8a42b68a910db6)) (q (w 0x11440781ff0fa2 0x1ecc22c887b0fe2 0x264c37c86910f0e 0x211c02e80e3013e) (w 0x3441f882d106a 0x112030c03b0056 0x13442d540458c62 0x1fe45787db1032))) (q (q (w 0x25e04b80450ea1 0x14ec07589170159 0x25e04f87b3012e 0x25e04b81db0e79) (w 0x17642a8804501c9 0x1ecc025807f012e 0x7dc01d8051013e 0xac03081f303f2)) (q (w 0xac43d8c708077 0x211c2af805d1326 0x12e01d800d1072 0x34e469d80c90535) (w 0x7e452b81f3095a 0xae01d802b0096 0xee3f88c7104c1 0x171c2c2868b187d)))))) (q (q (q (q (q (w 0x3192025c05d1326 0x1ffa008c09d0022 0x318a030cb0d0aaa 0x6ec23a405f80be) (w 0x25e50e810880ff 0x27645581b90b99 0x63a050c301031d 0xb0c04140ab8522)) (q (w 0x2be170818e8107 0xa5206cc2e5031d 0xb9c0c740db8586 0x3d6125818e81cb) (w 0x63a081c2fd031d 0xb0c042407780ee 0x1f603e818e810b 0x63a085c2d9031d))) (q (q (w 0xbfc0c7410f848e 0x49616188128237 0x63a093c2c30de5 0xb0c3fa412b9572) (w 0x4c616181ca825b 0x63a09bcc0d031d 0x104c0c741479546 0x54e4e4818e829f)) (q (w 0x63a0abc199031d 0x338c0c740498092 0x56e16187d482b3 0x63a0aecac3031d) (w 0x26bc0c7415f92be 0x58e277818e82c3 0x63a0b2c9bb031d 0xb0c59441738d46)))) (q (q (q (w 0x5fe600818e82f3 0x63a089c113031d 0x27640c7418785f6 0x7e00f818e8313) (w 0x63a0c9ccdd031d 0x212c0c7419784c6 0x66e132818e8333 0x63a0cfc1cd031d)) (q (w 0x40c741a19782 0x69658b818e8003 0x63a0d3c335031d 0x2405840198032) (w 0x210c01e8846831f 0x6920d7c02b001a 0x6c60d7802b03b2 0x4220dcc86b042d))) (q (q (w 0xf445741c390d6 0x1a8417781da838b 0x17bc02c88cf0212 0xc4c13580e703aa) (w 0x38c37c81d9038a 0xac0c783290f32 0x7640d780cb0476 0x4720d8c02b0362)) (q (w 0x1e42f781c312d2 0x18642c5893d006a 0x1a4401181b111ba 0x27c07183210f66) (w 0x240ec800f0196 0xd60d7802b031e 0x74c0ea80bb0255 0x63c0ec85b300b2))))) (q (q (q (q (w 0x4ae00f8108823b 0x63c50e82890e79 0x47400d41b183b2 0x27c02e87a30316) (w 0x295c0ec8097031e 0x15f405f873a8037 0x166c413816f03a2 0x231c2a0831f0b0a)) (q (w 0xf4465409791e2 0x231c2618618823b 0x1fa0e1c8f111ba 0x4744cf876d0832) (w 0x4ac11d818f0652 0xd40d7802b0362 0x23d422a812680ff 0x4740c584190baa))) (q (q (w 0x6c52b818f00ba 0xd40d7802b00fe 0xac0c781d9012e 0x76a00dc035035e) (w 0x49c084845515e6 0x6bc0958aef0b9e 0x1740c583290eda 0xac01a811d031e)) (q (w 0x50c073809480ff 0x16cc02c81d303aa 0x71408e807f14ae 0x38c37c81af03b2) (w 0xac0c7805d0316 0xd400d81c3006a 0x74a00dc02b031e 0x228401b805916d2)))) (q (q (q (w 0x6201ac8ab115e 0x1dc0a181d501ce 0x5bc27d401982ba 0x62c01a8019193e) (w 0x63c0048a3700ba 0x7640d7801b034a 0xf447040358056 0x295c30c803791ba)) (q (w 0x7c107828c807b 0xd401e80a100ee 0xac0c781d9034a 0x2b2c353401f835e) (w 0x4340dc812e806b 0x2ddc1d7819c807b 0x74c0ea814301ce 0x1be44d383db00b2))) (q (q (w 0x27203bc27f01c6 0x2d3a03fc079154e 0x16a421888dd0b0a 0x1fc01a40958c62) (w 0xa6c22a8095118e 0x23c431880450c42 0x1dec00e827f00ee 0xc843c387b30f32)) (q (w 0x14400f809f0652 0x63c0ec81af0036 0x1a243ff401b8056 0x9e41db8394803b) (w 0x1a443cc83710306 0x38c19482cd0df2 0x150c130401f8626 0x1cf42348720806b))))))) (q (q (q (q (q (q (w 0xf7203bc86b0d02 0x7c000407f90d6 0x17a400480511746 0x63c2a0883f105a) (w 0x69c26a84f28003 0x14c2b9401f82b2 0x1f444a0856d05e2 0x14e423883f105a)) (q (w 0x211c318801f0cf9 0x149401f8054803f 0x8cc207867101f6 0x173c31085f70bea) (w 0x1d143188cc904fe 0x228c3be821900ba 0x203a02ac0e30df2 0x21c02a8045003e))) (q (q (w 0x18343d9898300a6 0x1e343be85ff0c16 0x18c44518139013e 0x211c416849b0002) (w 0x3ca000c18f0a82 0x168410e401f8bd2 0x1d9400f86311306 0x18343d9879909ee)) (q (w 0x4e404f83290c16 0x20fc4168839063e 0x7e0c78541108e 0x20fc41680d51069) (w 0x7c000883d05b6 0xac0068835108e 0x41418f40018036 0x7e45780cb1142)))) (q (q (q (w 0x76401e8b69174d 0xb2029c0010056 0xa6c553816f00b2 0x228421885850b36) (w 0x14402e818b00a6 0x282400081d9003e 0x7e457802b0012 0x17bc0a180e7004d)) (q (w 0xc7c450803d174e 0x22bc00f88a50b16 0x63c00481d91412 0x1aa00fc0010056) (w 0x7440a4867101ce 0x7c553816f00b2 0x38c4d381a500a2 0xac0ec80010196))) (q (q (w 0x11401883dc804f 0x27c3d980270536 0xac0ec80cb00a2 0x9e00f80010036) (w 0x287418f86850599 0xc408281090a82 0x1440c781d90212 0xb601380010056)) (q (w 0x76430a8a3707b9 0x6c0008027005a 0x353408840278056 0x1fc1ee896900f2) (w 0x9c000801b03b2 0x30fc5f2402d8056 0x1ecc016803d8536 0xb6013801f013e))))) (q (q (q (q (w 0x7b4118871d0d7d 0x21c0c780350ed2 0xca43cc85e9001a 0xd403f82ec801b) (w 0x6c0068a57008b 0x63c016801f0002 0x360c280270056 0xf2029c2770415)) (q (w 0x7c04f87b3001a 0x1dc00c400d804e 0x1142df8a570222 0x7c000801b03b2) (w 0xb400683210ef6 0x6015818f004e 0x30fc2b98155090d 0x1ecc00f80010536))) (q (q (w 0x8c0718691013e 0x9c016800d0642 0x603d802b031e 0xc3a006c5db0ca9) (w 0x2a9200cc46d160e 0x11b4069401b8172 0x8e08b88f0803f 0xa82013ccab0975)) (q (w 0x1d140d6402b8c6a 0x157440e402d80ba 0x1161c58000807b 0x45ac82b30cf9) (w 0x42ea819280ab 0x161422a89ac80d7 0x288431884fd0c42 0xcf43be80250612)))) (q (q (q (w 0x1de00083290f32 0x185a03cc6310269 0xc3431986350a1e 0x2884272891d046e) (w 0x1e444e88f10046 0x1d4c02880770536 0xcf44a1809f0f46 0x1e613b83290f32)) (q (w 0xa6c03dc1dd030d 0x1e402780771846 0x231a027c00104ee 0x1fe0b480798192) (w 0x16ac2d2849f0289 0x232c42380230632 0x1fc44e887111d6 0x38c4ac809f0ea6))) (q (q (w 0x1ee03d8c2280ff 0x2bc06f82e904a9 0x21e2c7823301ca 0x28641d78bf10535) (w 0x25600086310c46 0x1ecc04a80c70e79 0x204ac001013e 0x10414240978e9a)) (q (w 0x1640df82990152 0x84174829d0182 0x2b545a5864f0466 0x1e1c2e886010b1e) (w 0x250c0718959013e 0x1fc03c8045067a 0x10603d80008043 0xc3450c85490055)))))) (q (q (q (q (q (w 0xb3c2d8891d046e 0x232c47880231442 0x1ecc3a98021113a 0x1e6419e8943013e) (w 0x25402840218652 0x2015c06b009e 0xf04000404f863a 0x1ee147800080f3)) (q (w 0x204ac0ab0001 0x5d4000409d82fa 0x2ae0bd80008153 0x2057c3a10001) (w 0x5dc00040b982da 0x31e1e280008183 0x2065c1710001 0xe9c00040d58756))) (q (q (w 0x3ce1d6800081cb 0x207dc1910001 0xe7c0004105873a 0x4464e18000821b) (w 0x208bc9250001 0x28fc0004125824a 0x4ae4ea8000824f 0x2097cad10001)) (q (w 0x2eb4000413599b2 0x51e0a38000828b 0x20a4c78f0001 0x724000415598a2) (w 0x5760c0800082b3 0x2024c0490001 0x2f1c000416d8efe 0x59e022816682df)))) (q (q (q (w 0x20b8c6bd0001 0x914000408d811a 0x5de1f5800082eb 0x20bdc5f30001) (w 0x56c000417d854e 0x6064d6800082b7 0x20c3cb8f0001 0x584000415f82be)) (q (w 0x58e0b1800082c3 0x20c8ca750001 0x654000419d95b6 0x5e60bc8000832b) (w 0x20b5c16b0001 0x7a400041a596b2 0x6b62fc8000834f 0x2022c0450c35))) (q (q (w 0x9400041938326 0x6be5f68000804b 0x20d8c2150001 0x47c00041b98676) (w 0x66e0cd8000823f 0x20cfc19f0001 0x108c00040138026 0x71651a80008387)) (q (w 0x205a000c3890001 0x157c01e4015802a 0x71e0c28040807b 0x1532015c00f0055) (w 0x194a0e4c0b10a82 0x30fc33541cb932a 0x27c3d983af018e 0x17e0b4805e839b))))) (q (q (q (q (w 0x2b41b681710f55 0x5ec02f82cd01d6 0x17c61f82aa80bf 0x55402780c50892) (w 0x3ec04f8753041e 0xc24510827700a2 0x64c194879901ca 0x2841ad405f8baa)) (q (w 0x394184805f05d2 0x17540c9802b039a 0x55665d8b4280bf 0x9540aa833911b9) (w 0x237431886ae83a7 0x7860b4889883ab 0x12ec08580c707e1 0xb341ec836d081e))) (q (q (w 0x63c0e3829b0a82 0x1743a2805f03b2 0x17e2ea81930056 0x288409486310a61) (w 0x247a085c3290f32 0x392094c1fd03fe 0xa6c063810b0612 0x1fe2ea819300fe)) (q (w 0x13a40d48cd70059 0x240c781c90a82 0x1d14028807f0353 0x17c2ea819300ba) (w 0x75202fc02b04ee 0xebc06a407f810e 0x23845108a490612 0x17540c9805100fe)))) (q (q (q (w 0xcf44a183290f32 0x21e04f87870f66 0x8406ac1910535 0x1440d485d50326) (w 0x17540c9805d0e8a 0x17e015805f010e 0xca043c3071185 0x3c425d403398f6)) (q (w 0x6fc0d980590ba2 0xcf44a180e312b2 0x150405940f18162 0x6fc02c80f10976) (w 0x1d14071895905b6 0x37458e40b380ba 0x2cc42388e105a2 0x50c015809500a2))) (q (q (w 0x32c10740b380be 0x2cc078c1c70536 0x140452840b380be 0xd3c2f882d101fa) (w 0x156c2eb850f0ca6 0x227451080230802 0x23ac478884711c2 0x126c0a1805100fe)) (q (w 0x1e8c3c380e312b2 0x1e6419e8943013e 0x17c059806b0652 0x1fc346406b8056) (w 0x6e43c389430142 0x144063809f067a 0x7642ea81930536 0xac059806b038e)))))))) (q (q (q (q (q (q (q (w 0xea42c788e080d7 0x33fc08581b3069e 0x41c19b84010162 0x50c02880d70066) (w 0x1d3c04f875300be 0xcf43be894300ba 0x25413b806b0056 0x2840e9804c80ff)) (q (w 0x31c09481b905d2 0x1e1c3a980210536 0x14406b809f0f66 0x17540a3807f0286) (w 0x86015805f00d6 0x51c460836111c1 0x1d140e485d509d2 0x63c19e894300ba))) (q (q (w 0xac03580210012 0x1d3c4fe8cd68043 0xae058805d0802 0xd542ad85950005) (w 0x3fc426889d0b8a 0x6fc01f8cd701f2 0x2c401581bd0bae 0x27c3a980e312b2)) (q (w 0xe194879907a2 0x157c26b808b0ad1 0x1d4c07189590986 0x1df402e818b013e) (w 0x27c3c38087067a 0xfe67f84ea8057 0x82026c5d5028d 0x6dc1ab4021801e)))) (q (q (q (w 0x17e0a6859508be 0x318a035c0ab02c5 0x39c05585b903ee 0x2ac058815302e6) (w 0x18203fc0210336 0x72c2d3854110d6 0x267c3cc8753032e 0xca404f84dd017e)) (q (w 0x2c403f89dd09f6 0x17540cd806b0156 0x28dc27d40618042 0x1ac03081d902e6) (w 0x840cd85d50156 0x1345a9816480c3 0x9a026c5d5012a 0x184026802780fa))) (q (q (w 0x2c2035c0210336 0x66c04f8753020e 0x1ae010806100d6 0x327a013c19b004d) (w 0x44c08881d10172 0xd4016801d01ce 0x76401380b1011e 0x2c42a0819b009a)) (q (w 0x84030819b00d6 0x860e18160803b 0x83a00ec00f0039 0x275a013c095087e) (w 0x17434781c10b06 0x210c0b48844805b 0x23740b488de806b 0x11642d4404d91c2))))) (q (q (q (q (w 0x1864228839107a 0x1ae44d81e11139 0x227201ac035108d 0x36203fc89b0c46) (w 0x233c3f0408780b2 0x2ce1d780e48117 0x1a3c0df80170801 0x27439d401780ba)) (q (w 0x43c081808681f3 0x5bc03f844916fa 0x21e1d780fb00f2 0x3b4058868f01ca) (w 0x3fe02e81610ba6 0x1d14058854107b1 0x67414d410780ba 0x7407f810b838e))) (q (q (w 0x2c401381cc81ff 0x1a3c072801d010e 0x42c0b080ff00ba 0x2df4114402781e6) (w 0x6642ff805901be 0x13c224810f02fe 0x2c407d8027041e 0x1a3c2e9801d01da)) (q (w 0x2f6a043c09500ba 0x195c2c284dd09d2 0x1e6444e889b1686 0x27c19480870f66) (w 0x3b405880270612 0x21e04a85d3003a 0xb41fb89910535 0x20414c86e70702)))) (q (q (q (w 0x43c08180d900b2 0x2f44ee844900c2 0x83c06280b7009e 0x3ec04a8277010e) (w 0xb600e8027020a 0x43c0818bbf07e1 0x74107804f0892 0x7642e9810501f6)) (q (w 0x9e0138095005a 0x6bc0d2816b0015 0x30fa016c01d0342 0x18652b85c90252) (w 0x122013c0270059 0x532024c1a107ca 0xc043c83d0b22 0x32c04e849b0536))) (q (q (w 0x7407680b1041e 0x9c0a180950ba6 0x9c04e820e8007 0x14cc29d83f4817b) (w 0x2ec06580c30536 0x2f40018027041e 0x2c417a8a9e8177 0x1a3c3a780bd0176)) (q (w 0x9c0a1800300ba 0x10414d4003812a 0x9c07880028083 0x27410981a68007) (w 0x32c084409588da 0x2ec024815e8177 0xc013801d012a 0x2741ee801c8093)))))) (q (q (q (q (q (w 0x3343094095804e 0x46c0408194817b 0x1e43c84081826e 0x20404a814702d6) (w 0x57400e80030092 0x9c04a80030176 0x19f433c80b08093 0x2062e980ed131e)) (q (w 0x174347833300a9 0x50c00e809d0102 0x1560248003004e 0x2060a180cb0101) (w 0x224c318859109f9 0x21c33c889d1136 0x3b405880810536 0x174c0138143003a))) (q (q (w 0x31e2040c0550092 0x247c07583850a76 0x2840a7806114ae 0x164073805d1326) (w 0x7406583dc80c3 0xa340c48060810f 0xbd40df80b100b2 0x9c0a1801d0802)) (q (w 0x1a3c02a85d30006 0x124040805d0e9e 0xd24043880e8007 0xc422883d1072) (w 0x50c02480550102 0x21c0204003804e 0xe00780270006 0xc00e80fb033d)))) (q (q (q (w 0x3041104027805a 0x9c0cf802d8006 0x1dca013c003003a 0x55c010807d0ba6) (w 0x66c00980fb005a 0x7401380f50006 0x182447e85468007 0x1a94033820b16ca)) (q (w 0x246a009c33d0432 0x224105806302aa 0x1744c9803500a2 0xcf410c809f0f66) (w 0x4240ad401d809a 0x732010c0030646 0x15aa013c5d5027e 0x122c22a8ccf0a22))) (q (q (w 0x330c2c28b070a2a 0x1d3c2ea81ff1322 0x1ec00586e700ba 0x12016c0e5016e) (w 0xefc1f9848b0fe6 0xb414d8c3f1a56 0x2c373805d1326 0x394184800d00f6)) (q (w 0x9c002c3290f32 0x462013c5d5027e 0x27c3d987871492 0x16b42b7402d875e) (w 0x19d424584550112 0x7f42c28b070072 0x1d3c0d181ab03b2 0xcf410c805d1326))))) (q (q (q (q (w 0x39418483290d56 0x10604489e08073 0x6dc08c80dd0115 0x9ac48d8b6505de) (w 0x19d4020820b0a56 0x175401c8c23187e 0x27c3c3805d1326 0x1e64355833d0432)) (q (w 0xe607283090652 0xe2024c40303bd 0x2e9401680e5016e 0x175403d813f004e) (w 0x31d45a1402784ee 0x288404f87b300ee 0xb602883290f32 0x2d0a01cc1ff0345))) (q (q (w 0x1ecc028802d187e 0xca43cc8a21013e 0xc2454680b70072 0xabc158827702b6) (w 0x46a2403981b6 0x14403b801d03b2 0x494184802c8003 0x4611801d02b6)) (q (w 0x36c15882af0072 0x9dc0018021004e 0x12a4612820a8003 0x29404d84bd00b2) (w 0x34e200ec05708aa 0x862f185ab1aca 0x62c10c801d0402 0x7614d805d067a)))) (q (q (q (w 0x266c61f8b450bc5 0x743138a47057e 0xa6c2ea816f03ba 0x23bc0598622803b) (w 0xfc297807107b6 0xc8c084806b006a 0x9e00082770006 0x298425e8c630579)) (q (w 0x9c454685850146 0x5c40ce8159023e 0x21406381ff02f6 0x4c03d800b060a) (w 0xbc010402d84ee 0xc140b7801d03ba 0x2c14d80030026 0x9c016827700f6))) (q (q (w 0xf200ec0030002 0x1014217853518c6 0x49c53785a30a2a 0xb40028d2b014e) (w 0x4c03d800b0dce 0x394546815904ee 0x9c0018001003a 0x23bc3188336800b)) (q (w 0xfc297807107b6 0x14035803502f2 0x9dc0018001004e 0x42ea812a8003) (w 0x2e52e8050800b 0x2a009c09f0f66 0x27c3d981270b0a 0x1e6451083af024a))))))) (q (q (q (q (q (q (w 0x4a005c0030652 0x61c00583af187e 0x1e641848a210322 0x3cc0d280050652) (w 0xb2c13540018002 0xc341b88268800b 0x1ce422584f08017 0x10f430887750eee)) (q (w 0xb3433085e10a02 0x1e8c11a834d069e 0x1982009c0fd013e 0x82c140837504be) (w 0x2e009800b03e2 0x182c281847d06b1 0x193432584fd0eca 0x195417586390462))) (q (q (w 0x27c3c386570306 0xca43cc800d0d56 0x3940278210801b 0x1b02000c00100f2) (w 0x77c31b863906c6 0x2b9425881510a02 0x225442686010cae 0x8621b8074803b)) (q (w 0x7d2013c23b0a55 0x4ea016c33d0432 0xe14100837901c2 0x1fa4404890b008e) (w 0x2b94406402f918e 0x14ca01cc36d070a 0x83c06180b505e6 0x1e411586fb015e)))) (q (q (q (w 0x3bc058802f0072 0x27c3d185d50bae 0x1004073860704ea 0x17434781bf00b2) (w 0xbe00180010286 0x115404880450039 0x1bec4498b0904ee 0x1f6444e80191216)) (q (w 0xbc4268899111e 0x181c0df805900d2 0x50c2ea8275002e 0x1a3c193822b0002) (w 0x1ecc3d1878700ba 0x1e6419e8219013e 0x12200ec0030652 0xdd425884350a92))) (q (q (w 0x8ec53c86010376 0x20fc4218833108e 0x1ecc4a1801d105a 0x27c19e87870f46) (w 0x2a3a00ec3270006 0x2374017cb0908aa 0x231c3f480191216 0x14cc29d804a8073)) (q (w 0x61c10780cb0186 0xf408683fa807b 0x2c040dd403d8baa 0x215c1aa872b1242) (w 0xe411d803d15d6 0x17542eb80f70162 0x1d3c00b8275003a 0xcf44a1809f0f46))))) (q (q (q (q (w 0x164303840101ce 0x17434781bf00d2 0x5e00180010286 0x64485802f1125) (w 0x16400b888f0fb2 0x1a3c3a78607037e 0x50c2ea805d04ea 0x61a00bc0030002)) (q (w 0x283c53c401987f6 0x9c2248b650dce 0x210c13b810d00f6 0x6404f87a3108e) (w 0xc00e80171066 0x6ca00bc0010baa 0x1a3c2eb80b101f2 0x17b200cc14300ba))) (q (q (w 0x21c40118a170042 0x7611d833d1286 0x250c00e858f00a1 0x1a42008275067a) (w 0x50c02e868f037e 0x400b80190476 0x13dc2e440198006 0x1744c986a10c8e)) (q (w 0x87411d8483086e 0x2eec41f803504f6 0x20b419487990d72 0x211468888470c0a) (w 0x210c00b833d1286 0x12d200ec0030032 0x7402c82c70a4e 0x211c01a8a8908aa)))) (q (q (q (w 0x103c35c833d0efa 0x8ec00b88450906 0x8600180191086 0x20e442381cf0039) (w 0x1ae419e877d0042 0x8ec00b88450906 0x6600180191086 0x193422a80290be1)) (q (w 0x18c454482cb058e 0x27c3c3889d00d6 0xc843bd83290eda 0x16444d8899132a) (w 0x20cc13a81bf111e 0x50c07189590032 0x5e0018001002e 0x256420085d708ad))) (q (q (w 0x40414c401981c6 0x13e41ee401d8162 0xd1c00640218a66 0x4ba011c2cd06e2) (w 0x8c018801300a6 0x6fc0a180210a76 0x256407380f7049e 0x14740718299134e)) (q (w 0x7400186150bd2 0x130c2554013802e 0x672013c05d0316 0x195c27a80298612) (w 0x103c26e80271182 0x1743a785370a66 0x8a013c3290f32 0x39c30a80270a76)))))) (q (q (q (q (q (w 0x50c4d3824f0532 0x9e0718959037e 0x9c47583a511c1 0x4c14c81010162) (w 0x5c00186150bd2 0x19dc18480248027 0x20e406b84d90246 0x18542f48013004f)) (q (w 0x34e45ef4013802e 0x32017c19d01ca 0xbc18482d306e2 0x215c30a81bd0286) (w 0x27c3d9805d0d1e 0x14ec03288c0801b 0x340db802301ba 0x1c442b86150bd2))) (q (q (w 0x2c4080800c8047 0x5c2f48aeb0046 0x36009800300e2 0x5c30a85e9004d) (w 0x10c0b3400d801a 0x62c34780c90056 0x38c4d3824f00ba 0x6fc14c80fd01ee)) (q (w 0x4e001805d0d1e 0x4c475800b11e5 0x17a404f87a30df2 0x3dc07189a7049e) (w 0x6fc5be829901fa 0x2e001805d0d1e 0x2074009c1fd023d 0x19a42c2818d075e)))) (q (q (q (w 0x2c67f87ff09fa 0xa640df80ef0286 0x27c3d9805d0d1e 0x20740ff811e8017) (w 0xc3528143031a 0x1432011c3af0b0a 0x100407b835500de 0x2bac03680690046)) (q (w 0x1ecc33488571186 0x1c467f84fd013e 0xc00680170016 0x8e35689cc8017) (w 0x273433b84550301 0x1740c5802309b2 0x10c42c28839108e 0x2c0068845108e))) (q (q (w 0x8e054811e801b 0x19dc2c280c703fe 0x20e426c84d701ae 0x1a9402e8993108e) (w 0x2e001800b001a 0x14ec32c80290095 0x3b41bd84dd0b9e 0x39c0588143152a)) (q (w 0x1a3c14c8b7d037e 0x36194879900ba 0x342e980ed0039 0xdec29d8240801b) (w 0x50c0db84e10242 0x2c00680590032 0x14310401d802e 0xfbc0ad84550612))))) (q (q (q (q (w 0x38c37c80590006 0x18c409083210ef6 0x640db80510286 0x742e980ed00b2) (w 0x1600b800b001a 0x6dc0028b1d0481 0x742e980ed0032 0x5c005800d00b2)) (q (w 0x20f402d8940800b 0xdec29d82d101d6 0x264c1e1400d8856 0x3441d801980ba) (w 0x7600280170016 0x20ec00e822f1079 0x1400b800b001a 0x21ec011880e8017))) (q (q (w 0x360b7803b1432 0x1ecc3a984310b0a 0x211c22c82db013e 0x16002800b108a) (w 0x39c067802104b1 0xc44785b70066 0x2e0028833002e 0x53429e80e90ad5)) (q (w 0xb4427484390992 0x64449865d0b16 0x1d3c24d88951066 0x2c1bd80b100ba) (w 0x185400280cf002e 0x24c2c280128033 0xebc04c86030152 0x264c419807f002a)))) (q (q (q (w 0x33c1bd80b100ba 0x1c264805e8027 0x1974168858b09d2 0x20cc2f480131126) (w 0x1a3c24d8895109a 0x2c444e805d0e9e 0x6444d80cf06f6 0x1400b800b113a)) (q (w 0x5b40694005801e 0xf541198b570c4a 0x31c184811f04d6 0x7640548025012e) (w 0x404099808f0012 0x63c07186f9011e 0x2c3c14d4007800a 0x5c2005c18f0282))) (q (q (w 0xb4c46782e906da 0x67413b8309005a 0x1c4332814301aa 0x1e6402e868f0202) (w 0x78c0c2818f0652 0x23045ad81ac8027 0x2c063818f0026 0x2e02e874f011e)) (q (w 0x1e0018005000e 0x4cc0bc80a909f5 0xc00280070012 0x1e00180050016) (w 0x26a4038811d118d 0x140c7808f0202 0x1c00081430006 0x4cc0024007801e))))))))) (q (q (q (q (q (w 0x2400d801e8017 0x4b2009c0a9000a 0x109c00980158ba6 0x2a4063811f07aa) (w 0x140ec80030016 0x4ca003c007001e 0x3c00380010152 0x52c0a64007800a)) (q (w 0x63c0a08c3f0536 0xfc405e85fa8017 0xb4c135836d0466 0x67408f830907fe) (w 0x31c007808f03b2 0x40405d80e30df2 0x540c7800f011e 0x2c0078107081e))) (q (q (w 0xc00280070012 0x1d140da80368013 0x23c08089a900ba 0x40a1818f001e) (w 0x140038009001e 0x164c273800c8003 0x18341b8858515c2 0x1ecc09c82cd0b82)) (q (w 0x17404f89930f46 0x1504007808f105a 0x140008847031e 0x1610781a48003) (w 0x694191822b01b5 0x4540eb400782b6 0x40018083000a 0x5dc06486808013)))) (q (q (q (w 0x512005c0c102ea 0x1cda006c08d0106 0x134c0ad401381a2 0x7e40a440158006) (w 0x3c00280010012 0x2fc63a85e28013 0x440be81f903a2 0x24058800102fa)) (q (w 0x40018005001a 0x3c0024009801e 0x40058008801b 0xf9c06280e48013) (w 0x11b40e2400b952a 0xd2c1ed8aca8023 0x17413b8993005a 0x2c2ea80110256))) (q (q (w 0x5240eb85ef00b2 0xc002817d022a 0x2e0008009001e 0x540ad80130421) (w 0x7e45d340118006 0x12b43238d108027 0xd2c02081f11596 0x269c02e899303b6)) (q (w 0x30fc194876d01c6 0xd0c08a81d700b2 0x4c40088013001a 0xc00585d300a2) (w 0x2e004800f0002 0x84c314862f09f9 0x30405c820f1936 0x3600580010156))))) (q (q (q (w 0xd4c2b782d70959 0x2e40a181171936 0x2ac02e874f0182 0x2c00685d30262) (w 0x2400780010006 0x1cc1f381b08017 0x33ec15b400d88da 0x167c2748a2b0e5a)) (q (w 0x150c29e84cb1006 0xf4402e874f095a 0x12c3e683290f32 0x30fc30a80b10936) (w 0x2c002800d027a 0x5f40048013001e 0x1c001400d8002 0x76a003c00f001a))) (q (q (w 0x1d4c05687cd1522 0x49463a80b1013e 0x34001801302fa 0x1c09e80090016) (w 0x53408b40038002 0x30fc0a180b1000f 0x400180ab0172 0x31d428240038016)) (q (w 0x5f409a80bf075e 0x40e8800f000a 0x1a002c00303b2 0x2e461f818f0286) (w 0x400180050156 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  intro h48 h55 h57 h59 h60 h61 h62 h67 h69 h95 h96 h97 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u121 := (R u57 Z2912 57)
  have u58 := (R u62 (R u60 (R u57 Z2966 57) 60) 62)
  have u124 := (R u60 Z3071 60)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2514915 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3929,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u96 Z820 96),(R u34 (R Z1729 u2 2) 34),(R u60 Z2652 60)⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4026,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1039,(R u34 Z1922 34),Z3324⟩,⟨Z531,(R u96 Z1216 96),(R u34 Z2119 34),Z3589⟩,⟨(R Z666 u69 69),(R u96 Z1425 96),(R Z2327 u125 125),Z3813⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3951,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z902 82),Z1769,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z403,Z4053,Z403,Z403⟩,(R u18 Z1082 18),Z1965,Z3413⟩,⟨Z587,(R Z1283 u121 121),(R Z2191 u59 59),Z3637⟩,⟨Z717,Z1490,(R (R Z2376 u112 112) u126 126),Z3854⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3974,(R u1 Z211 1),(R u1 Z211 1)⟩,Z940,(R u98 Z1826 98),Z2871⟩,⟨⟨(R u65 Z449 65),Z4104,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1126,(R u48 Z2016 48),Z3488⟩,⟨Z617,Z1341,(R u60 (R u48 Z2229 48) 60),Z3718⟩,⟨Z749,(R u96 Z1527 96),(R u48 Z2453 48),Z3881⟩⟩,⟨⟨⟨Z307,Z3998,Z307,Z307⟩,(R u18 Z985 18),Z1874,(R (R u60 (R (R Z3093 u58 58) u59 59) 60) u64 64)⟩,⟨⟨Z501,(R Z4129 u120 120),Z501,Z501⟩,(R (R Z1177 u95 95) u119 119),(R u57 Z2067 57),Z3540⟩,⟨Z638,Z1381,(R (R Z2274 u112 112) u124 124),Z3765⟩,⟨(R u48 Z784 48),(R u128 (R u96 Z1645 96) 128),(R u98 (R u82 Z2577 82) 98),Z3907⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3934,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 (R u1 Z838 1) 18),(R u98 Z1739 98),(R u60 Z2656 60)⟩,⟨⟨Z364,(R Z4030 u120 120),Z364,Z364⟩,Z1048,(R u98 Z1936 98),Z3331⟩,⟨Z541,Z1235,(R u34 Z2132 34),Z3596⟩,⟨Z675,(R Z1444 u124 124),(R u48 Z2331 48),Z3827⟩⟩,⟨⟨⟨Z148,Z3956,Z148,Z148⟩,(R u82 Z909 82),Z1780,(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u1 Z417 1),Z4058,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1094 18),(R Z1982 u55 55),Z3439⟩,⟨Z593,(R u18 Z1290 18),Z2198,Z3644⟩,⟨Z721,(R (R Z1497 u95 95) u125 125),(R u63 (R u48 Z2390 48) 63),Z3861⟩⟩,⟨⟨⟨Z261,Z3981,Z261,Z261⟩,Z952,(R u98 Z1836 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z459,Z4109,Z459,Z459⟩,Z1135,(R u48 Z2025 48),Z3495⟩,⟨Z621,Z1346,(R u60 (R u48 Z2235 48) 60),Z3733⟩,⟨Z755,Z1534,(R (R u48 Z2459 48) u64 64),Z3885⟩⟩,⟨⟨⟨Z314,Z4005,Z314,Z314⟩,(R u82 Z1000 82),Z1881,(R (R u62 (R (R Z3199 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z513,Z4144,Z513,Z513⟩,Z1182,(R u57 Z2076 57),Z3553⟩,⟨Z644,(R (R Z1392 u95 95) u123 123),Z2285,Z3784⟩,⟨(R u48 Z792 48),(R u96 Z1649 96),Z2594,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3941,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 (R u65 Z864 65) 82),Z1751,Z2670⟩,⟨⟨Z378,Z4039,Z378,Z378⟩,Z1064,(R u98 Z1943 98),Z3339⟩,⟨Z548,Z1247,(R u98 Z2148 98),Z3608⟩,⟨Z689,Z1455,(R u62 Z2339 62),Z3831⟩⟩,⟨⟨⟨Z185,Z3963,Z185,Z185⟩,(R u82 (R Z916 u66 66) 82),(R (R Z1796 u67 67) u97 97),(R u62 Z2755 62)⟩,⟨⟨(R u1 Z426 1),Z4079,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1108 82),Z1997,Z3458⟩,⟨Z605,(R u18 Z1302 18),(R Z2218 u111 111),Z3670⟩,⟨Z725,Z1506,(R u63 Z2398 63),Z3868⟩⟩,⟨⟨⟨Z288,Z3985,Z288,Z288⟩,(R Z967 u67 67),(R u98 Z1840 98),(R u57 Z2932 57)⟩,⟨⟨(R Z480 u2 2),Z4117,(R Z480 u2 2),(R Z480 u2 2)⟩,(R Z1153 u55 55),(R u48 Z2031 48),Z3506⟩,⟨Z626,(R Z1363 u59 59),(R u48 Z2241 48),Z3756⟩,⟨(R (R Z773 u95 95) u111 111),(R u63 Z1566 63),(R u57 Z2499 57),Z3897⟩⟩,⟨⟨⟨Z320,(R Z4009 u120 120),Z320,Z320⟩,(R u82 Z1010 82),(R (R Z1901 u69 69) u97 97),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z519,(R Z4154 u120 120),Z519,Z519⟩,Z1198,Z2086,Z3574⟩,⟨Z650,(R u60 Z1398 60),(R Z2302 u61 61),Z3791⟩,⟨Z805,(R u96 (R Z1653 u95 95) 96),(R (R Z2620 u55 55) u59 59),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3945,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z896 18),Z1763,Z2707⟩,⟨⟨Z395,Z4044,Z395,Z395⟩,(R Z1075 u69 69),(R u98 Z1950 98),Z3384⟩,⟨Z557,Z1262,(R u98 Z2158 98),Z3620⟩,⟨Z703,(R Z1471 u61 61),(R u48 Z2344 48),Z3837⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3969,(R u1 Z201 1),(R u1 Z201 1)⟩,Z934,(R u34 Z1810 34),(R u62 Z2768 62)⟩,⟨⟨(R u65 Z441 65),Z4091,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1115 82),(R (R Z2009 u111 111) u119 119),Z3464⟩,⟨Z613,(R u82 Z1322 82),(R (R Z2222 u111 111) u123 123),Z3697⟩,⟨Z745,(R u62 Z1510 62),(R u48 Z2440 48),Z3876⟩⟩,⟨⟨⟨Z300,Z3994,Z300,Z300⟩,(R u18 Z972 18),Z1856,(R (R (R u57 Z2938 57) u59 59) u61 61)⟩,⟨⟨Z489,Z4125,Z489,Z489⟩,Z1158,(R (R Z2062 u112 112) u120 120),Z3525⟩,⟨Z631,(R Z1367 u59 59),Z2258,Z3761⟩,⟨Z777,(R u63 Z1572 63),Z2541,Z3901⟩⟩,⟨⟨⟨Z335,Z4020,Z335,Z335⟩,Z1025,(R u34 Z1911 34),Z3320⟩,⟨Z525,(R u96 Z1210 96),Z2103,Z3579⟩,⟨Z657,(R u60 Z1410 60),(R (R Z2323 u111 111) u125 125),Z3801⟩,⟨(R u96 Z811 96),(R u34 (R u1 Z1669 1) 34),(R Z2643 u119 119),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3930,(R u1 Z9 1),(R u1 Z9 1)⟩,Z830,(R u98 Z1735 98),Z2653⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4027,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,Z1043,(R u34 Z1923 34),Z3325⟩,⟨Z532,(R u96 Z1222 96),(R u34 Z2122 34),Z3591⟩,⟨(R Z670 u69 69),(R u96 Z1426 96),(R (R Z2328 u111 111) u125 125),Z3816⟩⟩,⟨⟨⟨Z141,Z3953,Z141,Z141⟩,(R u82 Z903 82),Z1770,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z404,Z4054,Z404,Z404⟩,(R u18 Z1083 18),Z1971,Z3415⟩,⟨Z588,(R Z1285 u121 121),(R Z2193 u59 59),Z3639⟩,⟨Z718,(R Z1494 u95 95),(R (R Z2381 u112 112) u126 126),Z3858⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3975,(R u1 Z212 1),(R u1 Z212 1)⟩,Z941,(R u98 Z1827 98),Z2872⟩,⟨⟨(R u65 Z450 65),Z4106,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1129,(R u48 Z2019 48),Z3489⟩,⟨Z618,Z1342,(R u48 Z2230 48),Z3719⟩,⟨Z750,(R u96 Z1528 96),(R (R u48 Z2456 48) u64 64),Z3882⟩⟩,⟨⟨⟨Z308,Z4002,Z308,Z308⟩,(R u82 Z997 82),Z1875,(R (R u60 (R (R Z3094 u58 58) u59 59) 60) u64 64)⟩,⟨⟨(R Z510 u66 66),Z4141,(R Z510 u66 66),(R Z510 u66 66)⟩,(R (R Z1179 u95 95) u119 119),(R u57 Z2070 57),Z3543⟩,⟨Z639,(R Z1388 u95 95),(R (R Z2275 u112 112) u124 124),Z3767⟩,⟨(R u48 Z786 48),(R u96 Z1646 96),(R u98 (R u82 Z2583 82) 98),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3935,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 (R u1 Z840 1) 18),(R u98 Z1740 98),(R u60 Z2664 60)⟩,⟨⟨Z365,Z4034,Z365,Z365⟩,Z1051,(R u98 Z1937 98),Z3333⟩,⟨Z542,Z1236,(R u34 Z2135 34),Z3601⟩,⟨Z676,Z1447,(R u62 (R u48 Z2332 48) 62),Z3828⟩⟩,⟨⟨⟨Z158,(R Z3957 u120 120),Z158,Z158⟩,(R u82 Z910 82),Z1789,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u1 Z420 1),Z4059,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1095 18),(R Z1983 u55 55),Z3441⟩,⟨Z594,(R u18 Z1293 18),Z2205,Z3651⟩,⟨Z722,(R Z1498 u125 125),(R u63 (R u48 Z2392 48) 63),Z3862⟩⟩,⟨⟨⟨Z262,Z3982,Z262,Z262⟩,Z961,(R u98 Z1837 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z460,(R Z4110 u120 120),Z460,Z460⟩,Z1141,(R u48 Z2026 48),Z3496⟩,⟨Z622,Z1347,(R u48 Z2236 48),Z3735⟩,⟨Z761,(R u96 Z1538 96),(R (R u48 Z2460 48) u64 64),Z3886⟩⟩,⟨⟨⟨Z315,Z4006,Z315,Z315⟩,(R u82 Z1007 82),Z1886,(R (R u62 (R (R Z3200 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z515,(R Z4145 u120 120),Z515,Z515⟩,Z1186,Z2077,Z3559⟩,⟨Z645,(R (R Z1393 u95 95) u123 123),(R Z2297 u61 61),Z3786⟩,⟨(R u48 Z795 48),(R u128 (R u96 Z1650 96) 128),(R (R Z2615 u55 55) u59 59),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3942,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 (R u65 Z866 65) 82),Z1752,(R (R Z2699 u120 120) u124 124)⟩,⟨⟨Z380,Z4040,Z380,Z380⟩,(R Z1070 u69 69),(R u98 Z1944 98),Z3341⟩,⟨Z550,(R u57 Z1248 57),(R u98 Z2152 98),Z3610⟩,⟨Z694,Z1464,(R u62 (R u48 Z2341 48) 62),Z3832⟩⟩,⟨⟨⟨Z187,Z3964,Z187,Z187⟩,Z917,(R u34 Z1800 34),(R u62 Z2761 62)⟩,⟨⟨(R u65 Z434 65),Z4081,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1109 82),(R (R Z2005 u111 111) u119 119),Z3460⟩,⟨Z607,(R u18 Z1305 18),(R (R Z2219 u111 111) u123 123),Z3680⟩,⟨Z726,(R u62 Z1507 62),(R u63 Z2399 63),Z3873⟩⟩,⟨⟨⟨Z293,Z3986,Z293,Z293⟩,(R Z969 u67 67),(R u98 Z1841 98),(R (R (R (R u57 Z2933 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z481 u2 2),Z4118,(R Z481 u2 2),(R Z481 u2 2)⟩,(R Z1154 u55 55),Z2041,Z3517⟩,⟨Z627,(R Z1364 u59 59),(R u60 (R u48 Z2242 48) 60),Z3758⟩,⟨(R (R Z774 u95 95) u111 111),(R u63 Z1568 63),Z2511,Z3898⟩⟩,⟨⟨⟨Z322,(R Z4010 u120 120),Z322,Z322⟩,(R u82 Z1011 82),(R (R Z1903 u69 69) u97 97),Z3317⟩,⟨⟨Z520,(R Z4158 u120 120),Z520,Z520⟩,Z1201,Z2091,Z3575⟩,⟨Z651,Z1402,Z2307,Z3792⟩,⟨(R u96 Z806 96),(R u34 (R u1 Z1663 1) 34),Z2636,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3947,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z898 18),Z1764,Z2710⟩,⟨⟨Z400,Z4045,Z400,Z400⟩,Z1076,Z1958,Z3385⟩,⟨(R Z560 u67 67),Z1264,(R u98 Z2161 98),Z3632⟩,⟨Z705,(R Z1473 u61 61),(R u62 (R u48 Z2345 48) 62),Z3839⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3970,(R u1 Z205 1),(R u1 Z205 1)⟩,Z935,(R u34 Z1811 34),Z2776⟩,⟨⟨(R u65 Z443 65),Z4093,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1119 82),(R (R Z2010 u111 111) u119 119),Z3465⟩,⟨Z614,(R u82 Z1325 82),Z2223,Z3708⟩,⟨Z746,(R u62 Z1519 62),(R u48 Z2446 48),Z3877⟩⟩,⟨⟨⟨Z302,Z3995,Z302,Z302⟩,(R u18 Z974 18),Z1866,(R (R (R Z3012 u121 121) u124 124) u126 126)⟩,⟨⟨Z491,Z4126,Z491,Z491⟩,Z1161,(R (R Z2063 u112 112) u120 120),Z3536⟩,⟨Z632,Z1369,(R (R Z2270 u112 112) u124 124),Z3762⟩,⟨Z778,(R u63 Z1573 63),(R u34 (R u18 Z2551 18) 34),Z3902⟩⟩,⟨⟨⟨Z336,Z4022,Z336,Z336⟩,Z1027,(R u34 Z1912 34),Z3321⟩,⟨Z528,Z1211,(R (R Z2114 u97 97) u121 121),Z3582⟩,⟨Z660,(R u60 Z1414 60),(R Z2324 u111 111),Z3803⟩,⟨Z814,(R u34 Z1723 34),(R (R Z2645 u119 119) u123 123),Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3932,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u18 (R u1 Z833 1) 18),(R u98 Z1736 98),Z2654⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4028,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,Z1044,(R u34 Z1924 34),Z3327⟩,⟨Z536,(R u96 Z1225 96),(R u34 Z2126 34),Z3594⟩,⟨Z671,(R u96 Z1432 96),Z2329,Z3823⟩⟩,⟨⟨⟨Z146,Z3954,Z146,Z146⟩,(R u82 Z906 82),Z1777,Z2745⟩,⟨⟨Z405,Z4055,Z405,Z405⟩,(R u18 Z1087 18),(R Z1979 u55 55),Z3417⟩,⟨Z590,(R Z1286 u121 121),(R Z2195 u59 59),Z3641⟩,⟨Z719,(R (R Z1495 u95 95) u125 125),(R u63 (R u48 Z2385 48) 63),Z3859⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3976,(R u1 Z213 1),(R u1 Z213 1)⟩,Z948,(R u98 Z1828 98),Z2875⟩,⟨⟨(R u65 Z452 65),Z4107,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1130,(R u48 Z2020 48),Z3491⟩,⟨Z619,Z1343,(R u60 Z2231 60),Z3722⟩,⟨Z751,(R u96 Z1529 96),(R u48 Z2457 48),Z3883⟩⟩,⟨⟨⟨Z309,Z4003,Z309,Z309⟩,(R u82 Z998 82),Z1877,(R (R u60 (R Z3096 u59 59) 60) u64 64)⟩,⟨⟨(R Z511 u66 66),Z4142,(R Z511 u66 66),(R Z511 u66 66)⟩,(R (R Z1180 u95 95) u119 119),Z2071,Z3545⟩,⟨Z640,(R (R Z1389 u95 95) u123 123),Z2276,Z3773⟩,⟨Z788,(R u128 (R u96 Z1647 96) 128),(R u98 (R u82 Z2586 82) 98),Z3910⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R Z3936 u120 120),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,(R u82 (R u65 Z859 65) 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u60 Z2665 60)⟩,⟨⟨Z366,Z4036,Z366,Z366⟩,Z1053,(R u98 Z1938 98),Z3335⟩,⟨Z544,(R u57 Z1239 57),(R Z2140 u58 58),Z3602⟩,⟨Z681,Z1448,(R u48 Z2333 48),Z3829⟩⟩,⟨⟨⟨Z159,Z3961,Z159,Z159⟩,(R u82 Z912 82),(R (R Z1794 u67 67) u97 97),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R u1 Z421 1),Z4060,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1103 82),(R Z1984 u55 55),Z3445⟩,⟨Z599,(R u18 Z1296 18),Z2211,Z3661⟩,⟨Z723,(R (R Z1499 u95 95) u125 125),(R u63 Z2394 63),Z3863⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3983,(R Z272 u2 2),(R Z272 u2 2)⟩,(R Z964 u67 67),(R u98 Z1838 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z471,Z4114,Z471,Z471⟩,(R Z1151 u55 55),(R u48 Z2028 48),Z3500⟩,⟨Z624,Z1349,(R u60 Z2239 60),Z3737⟩,⟨(R Z771 u95 95),(R u96 Z1540 96),(R (R u48 Z2461 48) u64 64),Z3895⟩⟩,⟨⟨⟨Z317,Z4007,Z317,Z317⟩,(R u82 Z1008 82),Z1892,(R (R u62 (R Z3201 u61 61) 62) u64 64)⟩,⟨⟨Z517,(R Z4146 u120 120),Z517,Z517⟩,Z1189,(R u57 Z2080 57),Z3560⟩,⟨Z647,Z1394,(R Z2299 u61 61),Z3787⟩,⟨(R Z798 u32 32),(R u128 (R u96 Z1651 96) 128),(R (R Z2616 u55 55) u59 59),(R Z3914 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3943,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z885 18),Z1753,Z2700⟩,⟨⟨Z385,Z4042,Z385,Z385⟩,(R Z1072 u69 69),(R u98 Z1948 98),Z3372⟩,⟨Z551,(R u57 Z1251 57),(R u98 Z2154 98),Z3612⟩,⟨Z695,(R Z1469 u61 61),(R u48 Z2342 48),Z3833⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3965,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z922,(R u34 Z1801 34),(R u62 Z2762 62)⟩,⟨⟨(R u65 Z437 65),Z4083,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1113 82),(R Z2006 u111 111),Z3462⟩,⟨Z611,(R u82 Z1316 82),(R Z2220 u123 123),Z3684⟩,⟨Z729,Z1508,(R u63 Z2401 63),Z3874⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3991,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z970,Z1852,(R (R (R (R u57 Z2934 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R Z483 u2 2),Z4119,(R Z483 u2 2),(R Z483 u2 2)⟩,(R Z1155 u55 55),Z2044,Z3521⟩,⟨Z628,(R Z1365 u59 59),(R u60 Z2243 60),Z3759⟩,⟨(R (R Z775 u95 95) u111 111),(R u63 Z1569 63),(R (R Z2538 u97 97) u121 121),Z3899⟩⟩,⟨⟨⟨Z323,Z4017,Z323,Z323⟩,(R u82 Z1012 82),(R u34 Z1906 34),Z3318⟩,⟨Z522,(R Z1203 u32 32),Z2094,Z3577⟩,⟨Z654,(R u60 Z1403 60),Z2309,Z3793⟩,⟨Z808,(R u34 (R u1 Z1666 1) 34),(R (R Z2641 u119 119) u123 123),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3949,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 (R Z900 u2 2) 18),Z1765,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z401,(R Z4046 u120 120),Z401,Z401⟩,(R u18 Z1077 18),Z1959,Z3399⟩,⟨(R Z562 u67 67),Z1267,Z2170,Z3633⟩,⟨Z714,Z1478,Z2362,Z3840⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3971,(R u1 Z206 1),(R u1 Z206 1)⟩,Z936,(R u34 Z1813 34),Z2789⟩,⟨⟨(R u65 Z446 65),(R Z4095 u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1120 82),Z2011,Z3467⟩,⟨Z615,(R u82 Z1331 82),(R u48 Z2224 48),Z3710⟩,⟨Z747,(R u62 Z1520 62),(R u48 Z2448 48),Z3878⟩⟩,⟨⟨⟨Z304,Z3996,Z304,Z304⟩,(R u18 Z981 18),Z1867,(R u60 Z3091 60)⟩,⟨⟨Z497,Z4127,Z497,Z497⟩,Z1167,Z2064,Z3538⟩,⟨Z633,Z1370,(R Z2271 u112 112),Z3763⟩,⟨(R u48 Z781 48),(R Z1574 u32 32),(R u34 (R u18 Z2557 18) 34),Z3904⟩⟩,⟨⟨⟨Z346,Z4023,Z346,Z346⟩,Z1037,(R u34 Z1916 34),Z3322⟩,⟨Z529,(R u96 Z1213 96),(R (R Z2115 u97 97) u121 121),Z3586⟩,⟨Z663,(R Z1415 u32 32),(R (R Z2325 u111 111) u125 125),Z3806⟩,⟨(R u96 Z815 96),(R u34 Z1724 34),(R (R Z2646 u119 119) u123 123),Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3933,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 (R u1 Z836 1) 18),(R u98 Z1737 98),(R u60 Z2655 60)⟩,⟨⟨Z353,Z4029,Z353,Z353⟩,Z1046,(R u98 Z1932 98),Z3328⟩,⟨Z539,(R Z1231 u120 120),(R u34 Z2128 34),Z3595⟩,⟨Z674,(R u96 Z1437 96),(R u48 Z2330 48),Z3826⟩⟩,⟨⟨⟨Z147,Z3955,Z147,Z147⟩,(R u82 Z907 82),Z1778,(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z406,Z4057,Z406,Z406⟩,(R u18 Z1093 18),Z1980,Z3424⟩,⟨Z591,Z1288,(R Z2196 u59 59),Z3642⟩,⟨Z720,(R (R Z1496 u95 95) u125 125),(R u63 (R u48 Z2388 48) 63),Z3860⟩⟩,⟨⟨⟨Z247,(R Z3977 u120 120),Z247,Z247⟩,Z950,(R u98 Z1829 98),Z2878⟩,⟨⟨Z455,Z4108,Z455,Z455⟩,Z1132,Z2021,Z3493⟩,⟨Z620,Z1344,(R u60 Z2233 60),Z3724⟩,⟨Z752,Z1532,(R (R u48 Z2458 48) u64 64),Z3884⟩⟩,⟨⟨⟨Z310,Z4004,Z310,Z310⟩,(R u82 Z999 82),Z1880,(R (R u62 (R (R Z3198 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z512,Z4143,Z512,Z512⟩,(R (R Z1181 u95 95) u119 119),(R u57 Z2074 57),Z3546⟩,⟨Z643,(R (R Z1390 u95 95) u123 123),Z2283,Z3774⟩,⟨(R u48 Z790 48),(R u128 (R u96 Z1648 96) 128),(R u98 (R u82 Z2587 82) 98),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3940,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 (R u65 Z862 65) 82),Z1746,Z2666⟩,⟨⟨Z377,Z4038,Z377,Z377⟩,Z1058,(R u98 Z1942 98),Z3337⟩,⟨Z545,(R u57 Z1242 57),(R u98 Z2145 98),Z3603⟩,⟨Z688,Z1453,(R u62 Z2337 62),Z3830⟩⟩,⟨⟨⟨Z184,Z3962,Z184,Z184⟩,(R u82 Z914 82),(R (R Z1795 u67 67) u97 97),Z2753⟩,⟨⟨(R u1 Z424 1),(R Z4061 u120 120),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1107 82),Z1985,Z3446⟩,⟨Z601,(R u18 Z1299 18),(R (R Z2217 u111 111) u123 123),Z3663⟩,⟨Z724,Z1500,(R u63 Z2396 63),Z3866⟩⟩,⟨⟨⟨Z287,Z3984,Z287,Z287⟩,(R Z966 u67 67),(R u98 Z1839 98),(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z472,Z4116,Z472,Z472⟩,(R Z1152 u55 55),(R u48 Z2029 48),Z3505⟩,⟨Z625,Z1355,(R u60 (R u48 Z2240 48) 60),Z3739⟩,⟨(R Z772 u111 111),(R Z1551 u126 126),Z2488,Z3896⟩⟩,⟨⟨⟨Z318,Z4008,Z318,Z318⟩,(R u82 Z1009 82),(R (R Z1900 u69 69) u97 97),(R u63 Z3246 63)⟩,⟨⟨Z518,Z4153,Z518,Z518⟩,Z1192,(R u57 Z2083 57),Z3572⟩,⟨Z648,Z1397,(R Z2300 u61 61),Z3789⟩,⟨Z804,(R u128 (R u96 Z1652 96) 128),(R (R Z2619 u55 55) u59 59),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3944,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z894 18),Z1754,Z2706⟩,⟨⟨Z391,Z4043,Z391,Z391⟩,(R Z1074 u69 69),(R u98 Z1949 98),Z3375⟩,⟨Z554,Z1256,(R u98 Z2157 98),Z3613⟩,⟨Z697,(R Z1470 u61 61),(R u62 (R u48 Z2343 48) 62),Z3835⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3967,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z926,(R u34 Z1802 34),(R u62 Z2767 62)⟩,⟨⟨(R u65 Z440 65),Z4088,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1114 82),(R (R Z2008 u111 111) u119 119),Z3463⟩,⟨Z612,(R u82 Z1319 82),(R (R Z2221 u111 111) u123 123),Z3686⟩,⟨Z735,(R u62 Z1509 62),(R u63 Z2402 63),Z3875⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3993,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u18 Z971 18),Z1854,(R (R (R (R u57 Z2935 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z486,(R Z4120 u120 120),Z486,Z486⟩,Z1156,(R (R Z2061 u112 112) u120 120),Z3524⟩,⟨Z630,(R Z1366 u59 59),Z2253,Z3760⟩,⟨(R (R Z776 u95 95) u111 111),(R u63 Z1571 63),(R (R Z2539 u97 97) u121 121),Z3900⟩⟩,⟨⟨⟨Z334,Z4018,Z334,Z334⟩,Z1023,(R u34 Z1910 34),Z3319⟩,⟨Z524,(R Z1208 u32 32),Z2097,Z3578⟩,⟨Z656,(R u60 Z1404 60),Z2320,Z3799⟩,⟨(R u96 Z809 96),(R u34 (R u1 Z1668 1) 34),(R (R Z2642 u119 119) u123 123),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3950,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z901 82),Z1768,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z402,Z4051,Z402,Z402⟩,(R u18 Z1081 18),Z1962,Z3412⟩,⟨Z565,Z1273,Z2179,Z3635⟩,⟨Z716,Z1481,Z2364,Z3841⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3973,(R u1 Z207 1),(R u1 Z207 1)⟩,Z937,(R u34 Z1815 34),(R (R Z2805 u120 120) u126 126)⟩,⟨⟨(R u65 Z447 65),Z4103,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1121 82),(R u48 Z2013 48),Z3470⟩,⟨Z616,Z1337,(R u48 Z2228 48),Z3716⟩,⟨Z748,(R Z1521 u32 32),(R u48 Z2450 48),Z3880⟩⟩,⟨⟨⟨Z305,Z3997,Z305,Z305⟩,(R u18 Z983 18),Z1872,(R (R u60 (R (R Z3092 u58 58) u59 59) 60) u64 64)⟩,⟨⟨Z498,Z4128,Z498,Z498⟩,(R Z1176 u95 95),Z2065,Z3539⟩,⟨Z634,Z1375,(R (R Z2272 u112 112) u124 124),Z3764⟩,⟨Z782,(R u96 Z1644 96),(R u34 (R u18 Z2560 18) 34),Z3906⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z4024,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,Z1038,(R u34 Z1917 34),Z3323⟩,⟨Z530,Z1214,Z2117,Z3587⟩,⟨(R Z665 u69 69),(R u96 Z1421 96),(R (R Z2326 u111 111) u125 125),Z3808⟩,⟨(R u96 Z817 96),(R u34 Z1726 34),Z2647,Z3928⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
