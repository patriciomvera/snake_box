import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2573632 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 92487031301390908245950482) (lf 549498535348355114) (lf 15704342595)) (node (lf 7674638256168252850312) (lf 136902151184553) (lf 136905574121688) (lf 7674638256168252850312)) (node (lf 3468132018089646800910) (lf 14430101703) (lf 9663905808) (lf 3468132018089646800910)) (node (lf 58827831894059) (lf 1777753) (lf 12483584058) (lf 58827831894059))) (node (node (lf 13355901063) (lf 3825639475) (lf 1974503) (lf 133055269191766)) (node (lf 46731190542357) (lf 103366643826842) (lf 1056887) (lf 46731190542357)) (node (lf 106113677861009) (lf 1044953874766020744) (lf 10200793112) (lf 106113677861009)) (node (lf 11879686315) (lf 1728667) (lf 100067235512366) (lf 11879686315))) (node (node (lf 13624270987) (lf 4353710855362368126998) (lf 4501537042520552914994) (lf 136355146301546)) (node (lf 118209782145171) (lf 4362592311) (lf 3162371) (lf 118209782145171)) (node (lf 1417379) (lf 936862535504150670) (lf 1335324) (lf 1417379)) (node (lf 11879702695) (lf 133606435250403) (lf 113261912113206) (lf 11879702695))) (node (node (lf 43433863667727) (lf 66524279119897) (lf 8121147479) (lf 43433863667727)) (node (lf 7969822190145161576596) (lf 106115557171361) (lf 3195205) (lf 7969822190145161576596)) (node (lf 127005875298439) (lf 16309182611) (lf 12482723870) (lf 127005875298439)) (node (lf 132503030849705) (lf 15503777959) (lf 131953878499386) (lf 132503030849705)))) (node (node (node (lf 1204363) (lf 133602945179827) (lf 129207851638955) (lf 1015875)) (node (lf 3422740499) (lf 9150449853405299277976) (lf 136904768684216) (lf 3422740499)) (node (lf 3468267126078467915790) (lf 118211393151111) (lf 100065222246416) (lf 3468267126078467915790)) (node (lf 102816082665643) (lf 1549304248486494232) (lf 14362001443) (lf 102816082665643))) (node (node (lf 9731907719) (lf 12148170901) (lf 1925327) (lf 15704342629)) (node (lf 30238650343447) (lf 35738222026805) (lf 1007711) (lf 30238650343447)) (node (lf 105563922038928) (lf 12175328511995280900106) (lf 102264782405656) (lf 105563922038928)) (node (lf 15906250925) (lf 6376054863) (lf 113261375242286) (lf 15906250925))) (node (node (lf 7453250302387237781643) (lf 101717107957911) (lf 134156727894226) (lf 16107143280)) (node (lf 963870385950048390) (lf 4228341807) (lf 3326211) (lf 963870385950048390)) (node (lf 1482925) (lf 62127843418129) (lf 12885426204) (lf 1482925)) (node (lf 1450033) (lf 827491) (lf 128655075131446) (lf 1450033))) (node (node (lf 113809185431687) (lf 101717107974297) (lf 7986896951) (lf 113809185431687)) (node (lf 1269787) (lf 106115490054320) (lf 3244363) (lf 1269787)) (node (lf 3288670247) (lf 52232775721031) (lf 14362001438) (lf 3288670247)) (node (lf 132504104607917) (lf 66528037642281) (lf 113262583201856) (lf 132504104607917)))) (node (node (node (lf 2617368583) (lf 133603213631667) (lf 68726792478765) (lf 131955220676686)) (node (lf 12013707411) (lf 4501284810151336230954) (lf 8255332459) (lf 12013707411)) (node (lf 35736342749213) (lf 1908935) (lf 117657408552976) (lf 35736342749213)) (node (lf 129204227498123) (lf 16711885015) (lf 15704809578) (lf 129204227498123))) (node (node (lf 1812062219) (lf 12685058197) (lf 1695919) (lf 1015909)) (node (lf 30238650327047) (lf 68723570860061) (lf 778303) (lf 30238650327047)) (node (lf 417827) (lf 128656686538890) (lf 10201374744) (lf 417827)) (node (lf 8707709976289488486540) (lf 1777825) (lf 128654538260526) (lf 8707709976289488486540))) (node (node (lf 11543879818) (lf 101167352135830) (lf 2007157) (lf 11543879818)) (node (lf 48932092846089) (lf 4228243487) (lf 3326245) (lf 48932092846089)) (node (lf 30239724199943) (lf 1974481) (lf 15704342556) (lf 30239724199943)) (node (lf 62125695688721) (lf 531481937547378726) (lf 12214829110) (lf 62125695688721))) (node (node (lf 783705509597364358) (lf 136902151184567) (lf 2039929) (lf 783705509597364358)) (node (lf 32437673615379) (lf 581699) (lf 3318163) (lf 32437673615379)) (node (lf 15637749927) (lf 4353854988144777674774) (lf 16241279006) (lf 15637749927)) (node (lf 8855301943827497320616) (lf 16712081641) (lf 128655746220096) (lf 8855301943827497320616)))) (node (node (node (lf 10134610055) (lf 8929061901273753084066) (lf 16108069098) (lf 14362124374)) (node (lf 12013756563) (lf 103916399648923) (lf 4722929499901061333052) (lf 12013756563)) (node (lf 18143888220177) (lf 1712265) (lf 133050571571216) (lf 18143888220177)) (node (lf 8633859947400709554314) (lf 1777817) (lf 16643981347) (lf 8633859947400709554314))) (node (node (lf 9597722763) (lf 31339772796967) (lf 1085497268139327664) (lf 136354877866086)) (node (lf 118207768879251) (lf 106115557187757) (lf 8658067521) (lf 118207768879251)) (node (lf 1466531) (lf 423382350740144142) (lf 133051108442136) (lf 1466531)) (node (lf 279249568330465294) (lf 1859683) (lf 11677958190) (lf 279249568330465294))) (node (node (lf 43432789811215) (lf 35737953558553) (lf 16443654324) (lf 43432789811215)) (node (lf 88520954929289) (lf 4722659250934311682080) (lf 3162419) (lf 88520954929289)) (node (lf 100616656707719) (lf 12470512450370236071954) (lf 1015836) (lf 100616656707719)) (node (lf 106114751783085) (lf 15638257831) (lf 117660227125306) (lf 106114751783085))) (node (node (lf 2951695242168969052168) (lf 106115288703129) (lf 4722911483303528431672) (lf 2951695242168969052168)) (node (lf 102264984453258) (lf 1459221260487196738) (lf 3252619) (lf 102264984453258)) (node (lf 15637881001) (lf 118761685926086) (lf 11678277678) (lf 15637881001)) (node (lf 63225610018867) (lf 1117024664621465768) (lf 12885917760) (lf 63225610018867))))) (node (node (node (node (lf 1138823) (lf 92487031319405306755432466) (lf 549497984988561450) (lf 16107044931)) (node (lf 7674638256168252833928) (lf 136902151184537) (lf 136905574121656) (lf 7674638256168252833928)) (node (lf 3468267126628559306774) (lf 13893165191) (lf 9663922192) (lf 3468267126628559306774)) (node (lf 58827026554891) (lf 48934106603545) (lf 12885426211) (lf 58827026554891))) (node (node (lf 13356032135) (lf 4094107701) (lf 1974479) (lf 136353804124246)) (node (lf 12080816274) (lf 103366643761306) (lf 1056863) (lf 12080816274)) (node (lf 10805780625) (lf 1663051) (lf 10939990040) (lf 10805780625)) (node (lf 12684992683) (lf 1663131) (lf 102266258800686) (lf 12684992683))) (node (node (lf 11476885643) (lf 4353710855362368028694) (lf 4501537041969656250418) (lf 15704490090)) (node (lf 118209782145159) (lf 4362592303) (lf 3187075) (lf 118209782145159)) (node (lf 1482915) (lf 1712209) (lf 11677319196) (lf 1482915)) (node (lf 11879702671) (lf 128658297348258) (lf 117659958689846) (lf 11879702671))) (node (node (lf 96216999387275) (lf 66524816023577) (lf 8121147447) (lf 96216999387275)) (node (lf 7969822186296669536392) (lf 106115557105825) (lf 3293509) (lf 7969822186296669536392)) (node (lf 6715398561535624495238) (lf 133055269986450) (lf 12885426206) (lf 6715398561535624495238)) (node (lf 106114751783057) (lf 1044962122311188646) (lf 133053390143546) (lf 106114751783057)))) (node (node (node (lf 1335435) (lf 102816485367955) (lf 1062978719843958954) (lf 117661569302606)) (node (lf 3422773267) (lf 1531963) (lf 8389615731) (lf 3422773267)) (node (lf 1318945) (lf 127008023044231) (lf 102264245534736) (lf 1318945)) (node (lf 96218878664843) (lf 1777879) (lf 14362632278) (lf 96218878664843))) (node (node (lf 92919001391241) (lf 16443154611) (lf 1925295) (lf 16107044965)) (node (lf 47830836387863) (lf 35738222026781) (lf 1007679) (lf 47830836387863)) (node (lf 1335331) (lf 15772278987) (lf 105563317338136) (lf 1335331)) (node (lf 12684992653) (lf 6376054815) (lf 117659421818926) (lf 12684992653))) (node (node (lf 42333143965709) (lf 101717107859607) (lf 134156727894194) (lf 136355683172466)) (node (lf 1253401) (lf 4228341791) (lf 3350935) (lf 1253401)) (node (lf 98967590600866) (lf 1712335) (lf 13825064988) (lf 98967590600866)) (node (lf 26941189365777) (lf 1892455) (lf 131953610063926) (lf 26941189365777))) (node (node (lf 113811198713999) (lf 136901614297269) (lf 7986798679) (lf 113811198713999)) (node (lf 17044376608787) (lf 106115490054304) (lf 3293523) (lf 17044376608787)) (node (lf 3825541159) (lf 65426780905495) (lf 15435874334) (lf 3825541159)) (node (lf 106114751733905) (lf 136905372803303) (lf 117660629778496) (lf 106114751733905)))) (node (node (node (lf 2617434119) (lf 133602945163411) (lf 68727060930637) (lf 133054732320846)) (node (lf 10403111059) (lf 4501284810151336230938) (lf 8255332411) (lf 10403111059)) (node (lf 18144022437905) (lf 1630345) (lf 126453501706256) (lf 18144022437905)) (node (lf 102816082649227) (lf 14564384921) (lf 16107462768) (lf 102816082649227))) (node (node (lf 2885902347) (lf 16443220149) (lf 1080992568866095278) (lf 128658296356966)) (node (lf 47830836371463) (lf 68723839311901) (lf 576527830432333886) (lf 47830836371463)) (node (lf 811043) (lf 5436448843) (lf 126454038577176) (lf 811043)) (node (lf 1433647) (lf 1712289) (lf 131953073193006) (lf 1433647))) (node (node (lf 11543904397) (lf 101167352037526) (lf 68727597867123) (lf 11543904397)) (node (lf 3246879176145877778452) (lf 1581121) (lf 3309863) (lf 3246879176145877778452)) (node (lf 56628540203047) (lf 1712273) (lf 16107044892) (lf 56628540203047)) (node (lf 62126769446957) (lf 531481937547149350) (lf 105565599039546) (lf 62126769446957))) (node (node (lf 927837190347636870) (lf 101717107875993) (lf 66528306077785) (lf 927837190347636870)) (node (lf 32437673615371) (lf 614467) (lf 3162467) (lf 32437673615371)) (node (lf 12416589993) (lf 4353854987594686316566) (lf 16643981342) (lf 12416589993)) (node (lf 8855234388183685070992) (lf 136905372803241) (lf 131954281152576) (lf 8855234388183685070992)))) (node (node (node (lf 11208351879) (lf 8929043885775664726162) (lf 15906717868) (lf 126458199326806)) (node (lf 14161240211) (lf 103916399583387) (lf 576529479968391228) (lf 14161240211)) (node (lf 35736342732825) (lf 1908953) (lf 136349106503696) (lf 35736342732825)) (node (lf 1417261) (lf 16711884953) (lf 16644333688) (lf 1417261))) (node (node (lf 11476770955) (lf 65424767508519) (lf 1990771) (lf 15436054630)) (node (lf 100615582834823) (lf 103916332548268) (lf 8658034801) (lf 100615582834823)) (node (lf 1859747) (lf 423382350740111374) (lf 136349643374616) (lf 1859747)) (node (lf 279249018239107086) (lf 63229100089443) (lf 102266795671606) (lf 279249018239107086))) (node (node (lf 43433863553039) (lf 66524816023607) (lf 16645005492) (lf 43433863553039)) (node (lf 101715631349911) (lf 4722659250934043246624) (lf 3309875) (lf 101715631349911)) (node (lf 127005875314855) (lf 16309215443) (lf 1335326) (lf 127005875314855)) (node (lf 97318524526737) (lf 15504007367) (lf 12483076154) (lf 97318524526737))) (node (node (lf 6493974569610265067656) (lf 136902151184565) (lf 4722911483302723125304) (lf 6493974569610265067656)) (node (lf 33537051025421) (lf 1630279) (lf 3187075) (lf 33537051025421)) (node (lf 8560118009301034123400) (lf 118761685926038) (lf 12214255651) (lf 8560118009301034123400)) (node (lf 32439284424723) (lf 1925227) (lf 13825065027) (lf 32439284424723))))) (node (node (node (node (lf 1204359) (lf 102816619602099) (lf 15772442827) (lf 16241279043)) (node (lf 1204243) (lf 136901614182553) (lf 136905573990584) (lf 1204243)) (node (lf 3468267126628559306766) (lf 15503909063) (lf 10939924496) (lf 3468267126628559306766)) (node (lf 90067113590792198824411146) (lf 66526426882073) (lf 12886237248) (lf 90067113590792198824411146))) (node (node (lf 13745036271623) (lf 12416622771) (lf 1974447) (lf 14362312790)) (node (lf 1237015) (lf 102816283967642) (lf 1056831) (lf 1237015)) (node (lf 12953329817) (lf 58829174317131) (lf 95667712540696) (lf 12953329817)) (node (lf 15906218155) (lf 14161633435) (lf 105564793733166) (lf 15906218155))) (node (node (lf 13624369291) (lf 4353710854812276670486) (lf 134706483716275) (lf 133057014022256)) (node (lf 819738705199775878) (lf 4362592287) (lf 3227907) (lf 819738705199775878)) (node (lf 1417385) (lf 62127843434573) (lf 12214255644) (lf 1417385)) (node (lf 11745452199) (lf 133056343859362) (lf 12214640694) (lf 11745452199))) (node (node (lf 113809185431691) (lf 66524279021593) (lf 7986896999) (lf 113809185431691)) (node (lf 7969822190145161576584) (lf 106115288670369) (lf 3342661) (lf 7969822190145161576584)) (node (lf 8486285992611741450374) (lf 5973385299) (lf 548894) (lf 8486285992611741450374)) (node (lf 132504104607919) (lf 1908841) (lf 136351925076026) (lf 132504104607919)))) (node (node (node (lf 1335443) (lf 133603213615283) (lf 1941613) (lf 126457662455886)) (node (lf 5570256915) (lf 67624059232299) (lf 8389615723) (lf 5570256915)) (node (lf 18144022470681) (lf 1712327) (lf 105562780467216) (lf 18144022470681)) (node (lf 102815948431499) (lf 16711885015) (lf 1335397) (lf 102815948431499))) (node (node (lf 11342585993) (lf 12685090997) (lf 1892559) (lf 16241279077)) (node (lf 47832447000599) (lf 68723839311931) (lf 974943) (lf 47832447000599)) (node (lf 319523) (lf 13893197963) (lf 113259898847256) (lf 319523)) (node (lf 15906349229) (lf 6375989279) (lf 11677769774) (lf 15906349229))) (node (node (lf 95117487743115) (lf 100617327796375) (lf 134156727763122) (lf 16241361010)) (node (lf 31337759301641) (lf 4228309039) (lf 3178789) (lf 31337759301641)) (node (lf 1368103) (lf 14027448465) (lf 14362001436) (lf 1368103)) (node (lf 35737416622097) (lf 65427854647335) (lf 133053121708086) (lf 35737416622097))) (node (node (lf 113811198697611) (lf 106115288719529) (lf 7986798647) (lf 113811198697611)) (node (lf 17044376608779) (lf 106115489988768) (lf 3342675) (lf 17044376608779)) (node (lf 11879653543) (lf 4353854988144777773126) (lf 15704342558) (lf 11879653543)) (node (lf 132504104607913) (lf 16712016103) (lf 12885729344) (lf 132504104607913)))) (node (node (node (lf 9597689991) (lf 133603213598867) (lf 68727060930605) (lf 136353267253326)) (node (lf 12013723795) (lf 4501284810151336165402) (lf 8255266875) (lf 12013723795)) (node (lf 35736342749209) (lf 1777873) (lf 128652524994576) (lf 35736342749209)) (node (lf 129205167055019) (lf 136903762043033) (lf 16241279011) (lf 129205167055019))) (node (node (lf 5033385995) (lf 9002857885867424759956) (lf 1974385) (lf 131956831289446)) (node (lf 47832447049751) (lf 68723570810909) (lf 8658067577) (lf 47832447049751)) (node (lf 1368227) (lf 1695823) (lf 128653061865496) (lf 1368227)) (node (lf 279249568330498086) (lf 14564335777) (lf 133052584837166) (lf 279249568330498086))) (node (node (lf 1171471) (lf 100617260679318) (lf 68727597867093) (lf 1171471)) (node (lf 3246879176145877778440) (lf 4722659250934311747632) (lf 3162411) (lf 3246879176145877778440)) (node (lf 88859811120682653817520134) (lf 16174948497) (lf 16241279004) (lf 88859811120682653817520134)) (node (lf 62126769446953) (lf 531481387455791142) (lf 12482797626) (lf 62126769446953))) (node (node (lf 1187857) (lf 136901614297257) (lf 4722911483303528562776) (lf 1187857)) (node (lf 12550627475) (lf 680003) (lf 3309923) (lf 12550627475)) (node (lf 11879653513) (lf 119311441748119) (lf 1015838) (lf 11879653513)) (node (lf 1466419) (lf 16175145129) (lf 133053792796736) (lf 1466419)))) (node (node (node (lf 13355835527) (lf 8929061900174174208146) (lf 16108069036) (lf 128657222615126)) (node (lf 14161436819) (lf 102816351084699) (lf 576529479968325692) (lf 14161436819)) (node (lf 35736342732817) (lf 1777801) (lf 9664692240) (lf 35736342732817)) (node (lf 3288703019) (lf 16711884953) (lf 1015843) (lf 3288703019))) (node (node (lf 10403045515) (lf 30239992635415) (lf 4501537042520553046098) (lf 131957099724906)) (node (lf 118207768879239) (lf 105565801316524) (lf 8658034753) (lf 118207768879239)) (node (lf 10773348927599370633250) (lf 423381800648753166) (lf 10201563160) (lf 10773348927599370633250)) (node (lf 97318524510375) (lf 106994141352965631956762658) (lf 105565330604086) (lf 97318524510375))) (node (node (lf 25840603750407) (lf 66524279136281) (lf 8121147507) (lf 25840603750407)) (node (lf 119307817394327) (lf 4722659249834531618848) (lf 3350935) (lf 119307817394327)) (node (lf 100617059360903) (lf 14430134419) (lf 11677319198) (lf 100617059360903)) (node (lf 106114751783081) (lf 15504007335) (lf 126456320278586) (lf 106114751783081))) (node (node (lf 7674638247921714299016) (lf 136901614280857) (lf 136905641238713) (lf 7674638247921714299016)) (node (lf 17044242358287) (lf 56630687948871) (lf 3219847) (lf 17044242358287)) (node (lf 1400875) (lf 118761685827734) (lf 12215148598) (lf 1400875)) (node (lf 63225878470707) (lf 549498535348551754) (lf 14362001475) (lf 63225878470707))))) (node (node (node (node (lf 1335431) (lf 100617462112403) (lf 15772442795) (lf 16643981379)) (node (lf 1812127763) (lf 7084382990303170461848) (lf 1121530463204868280) (lf 1812127763)) (node (lf 3468267126628559273998) (lf 14430036103) (lf 95667175669776) (lf 3468267126628559273998)) (node (lf 90068884532266470469812234) (lf 66526426865689) (lf 13825761358) (lf 90068884532266470469812234))) (node (node (lf 92918464454791) (lf 12685058227) (lf 1925351) (lf 15435874405)) (node (lf 17044108140551) (lf 1548349) (lf 1007735) (lf 17044108140551)) (node (lf 12953329809) (lf 58829174300683) (lf 100065759117336) (lf 12953329809)) (node (lf 12685025453) (lf 14094516378) (lf 11677491246) (lf 12685025453))) (node (node (lf 13624500363) (lf 101717107957927) (lf 134706483585203) (lf 136355548954736)) (node (lf 963853893275631750) (lf 4228341815) (lf 3293443) (lf 963853893275631750)) (node (lf 1482921) (lf 62127843434513) (lf 12482723868) (lf 1482921)) (node (lf 792729753094504590) (lf 133056612294818) (lf 126456051843126) (lf 792729753094504590))) (node (node (lf 96216999387271) (lf 106115288719541) (lf 7986896983) (lf 96216999387271)) (node (lf 7969822190145161560200) (lf 869298094524989600) (lf 3211591) (lf 7969822190145161560200)) (node (lf 8486322021408760414342) (lf 1761367) (lf 13825064990) (lf 8486322021408760414342)) (node (lf 106114751766673) (lf 66528037642343) (lf 12483264570) (lf 106114751766673)))) (node (node (node (lf 89070240874630) (lf 102816619585683) (lf 68727060930667) (lf 128656685744206)) (node (lf 10134659219) (lf 67623924949019) (lf 8389615675) (lf 10134659219)) (node (lf 18144022470673) (lf 1777863) (lf 113259361976336) (lf 18144022470673)) (node (lf 129205167038635) (lf 14564384921) (lf 15436374118) (lf 129205167038635))) (node (node (lf 756688309946753158) (lf 16443187381) (lf 1892527) (lf 16643981413)) (node (lf 30238650327059) (lf 68723570860085) (lf 974911) (lf 30238650327059)) (node (lf 352291) (lf 15772246155) (lf 117657945423896) (lf 352291)) (node (lf 15906218125) (lf 1777873) (lf 126455514972206) (lf 15906218125))) (node (node (lf 9664831626) (lf 101167352135846) (lf 133605831098546) (lf 16644014200)) (node (lf 48929945346057) (lf 4228309023) (lf 3309861) (lf 48929945346057)) (node (lf 30239724216359) (lf 14027448465) (lf 15435874332) (lf 30239724216359)) (node (lf 62126769446959) (lf 531481937547378758) (lf 136351656640566) (lf 62126769446959))) (node (node (lf 113811198697607) (lf 106115288719513) (lf 7986667575) (lf 113811198697607)) (node (lf 32437673631771) (lf 106115221553312) (lf 3293529) (lf 32437673631771)) (node (lf 12416524455) (lf 4353854988144777773078) (lf 16107044894) (lf 12416524455)) (node (lf 132504104607889) (lf 136904835915945) (lf 126456722931776) (lf 132504104607889)))) (node (node (node (lf 10134560903) (lf 6863008549520194945170) (lf 132507057873069) (lf 13825441870)) (node (lf 14161207443) (lf 103916399648939) (lf 576529479968391276) (lf 14161207443)) (node (lf 35736342749201) (lf 1908945) (lf 131951059927056) (lf 35736342749201)) (node (lf 129205167022219) (lf 2040025) (lf 16241680498) (lf 129205167022219))) (node (node (lf 5033517067) (lf 1499191) (lf 16175145169) (lf 133056342933606)) (node (lf 100615582834835) (lf 106115557187765) (lf 8658067569) (lf 100615582834835)) (node (lf 1400995) (lf 423382350740144198) (lf 131951596797976) (lf 1400995)) (node (lf 279249568330498062) (lf 14497218720) (lf 136351119769646) (lf 279249568330498062))) (node (node (lf 25840603766799) (lf 1515577) (lf 136905641320629) (lf 25840603766799)) (node (lf 88520954929301) (lf 4722659250934311747616) (lf 3309867) (lf 88520954929301)) (node (lf 100617059377319) (lf 1728595) (lf 16643981340) (lf 100617059377319)) (node (lf 62126769446929) (lf 15638257863) (lf 113262180548666) (lf 62126769446929))) (node (node (lf 2951695242168969052172) (lf 136901614297241) (lf 4722911483303528562744) (lf 2951695242168969052172)) (node (lf 12550627467) (lf 811075) (lf 3342691) (lf 12550627467)) (node (lf 15637815465) (lf 118211661586583) (lf 11677319203) (lf 15637815465)) (node (lf 32439284441139) (lf 16712016041) (lf 136352327729216) (lf 32439284441139)))) (node (node (node (lf 11208417415) (lf 1482805) (lf 1974507) (lf 131955757547606)) (node (lf 15944596496403) (lf 103366643826858) (lf 1056891) (lf 15944596496403)) (node (lf 35736342700049) (lf 1908873) (lf 10200776728) (lf 35736342700049)) (node (lf 4094009387) (lf 1728715) (lf 1335420) (lf 4094009387))) (node (node (lf 11476787339) (lf 4353710855362368127014) (lf 4501537042520553046066) (lf 133056611369066)) (node (lf 118209782161559) (lf 4362592315) (lf 8657969217) (lf 118209782161559)) (node (lf 1384611) (lf 14027448463) (lf 245788) (lf 1384611)) (node (lf 11879702699) (lf 106994141370980030466244642) (lf 12214362166) (lf 11879702699))) (node (node (lf 43432789794823) (lf 35737953542169) (lf 8121147495) (lf 43432789794823)) (node (lf 6789122479188201341064) (lf 106115557171377) (lf 3178821) (lf 6789122479188201341064)) (node (lf 127005875364007) (lf 133605092909203) (lf 12214255646) (lf 127005875364007)) (node (lf 97318524493969) (lf 127008828350631) (lf 128655343566906) (lf 97318524493969))) (node (node (lf 7674638256168252850316) (lf 106115288604825) (lf 136905641107641) (lf 7674638256168252850316)) (node (lf 2287540397372235497486) (lf 12027736550504384708614) (lf 83572547584016) (lf 2287540397372235497486)) (node (lf 58827026571307) (lf 118211594469526) (lf 12482723875) (lf 58827026571307)) (node (lf 63225610002451) (lf 549498535348551722) (lf 15435874371) (lf 63225610002451))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1692328c35b06f1 0x1432329c1d103ae 0x194e3298507039e 0x195617882f7079d) (w 0x6da32bc45f079d 0x54c1ea465980ae 0x1c601f80708cb7 0x19761f3845f08e9)) (q (w 0x12ca32fc2c5020d 0x5341e8466188be 0x54c0da4663849e 0x199e0e782da8ccb) (w 0x942334c2ab0aa5 0xb3c2b1466b814a 0x2f41be466d8b7a 0x117c230861a817b))) (q (q (w 0x18e423586228cdf 0x11842d5466f8cde 0x11bc2e746718b6e 0x118c2e1467388c2) (w 0x171a339c6730c46 0x18e233ac45f08c6 0x19d633a85cf08da 0x158433bc181036d)) (q (w 0x3a33dc55d0cf3 0x136233ec139042a 0x8bc22d44d989f6 0x1a060e781b48cff) (w 0x1a0e186831506f9 0x117c342c3e707a5 0x1a261f3847a8d0f 0x41a345c45f096a)))) (q (q (q (w 0x89410b468d8152 0x1a4616282d88d1f 0x3a349c2790295 0xafc16c46958b16) (w 0x1a660f682ee8d2f 0x158234dc351076d 0x167c007469d858e 0x1a862c2800e8d3f)) (q (w 0xaea2c0c581001d 0x1a8e17582ef034e 0x134417c84cb09c9 0x134613f86928997) (w 0x1a4e2f484310b49 0x1a962ba83ab0c49 0x1a9e2b383ab0c15 0x1aa62b183ab0bd5))) (q (q (w 0x1a9c1d683a90ad1 0x1894230864e8d4f 0x185423185c08d57 0xafc16585628d5b) (w 0x157c23785688d5f 0x1ace2be800e8d63 0x188a35ac1d905d9 0x1ade2f585c304b6)) (q (w 0x52a35cc1710295 0x15f42d082b703ba 0x134235dc1a70b76 0x52a35ec2b90b3e) (w 0x167c2dc86bf83b2 0x15f415c84d08d83 0x122c24d44d18b76 0x1b040ee85b88afb))))) (q (q (q (q (w 0x162e2c5814a8d83 0x17922cfc59f0295 0x15ca361c5d908c2 0x15ca362c56908c2) (w 0x1b262af86c788c6 0xa8a365c2c10abd 0x77435f46cd81ee 0xba40d0829e8d7f)) (q (w 0x115c35c46cf8572 0x1ae609a84850912 0xdea368c043053d 0x4e412a46d386ba) (w 0x11742fa46d5826a 0x119c2fa46d78bee 0x79417446d98bd6 0x1b7625a85748db7))) (q (q (w 0x1b7e25c84b50bed 0x1b8630f83eb0c35 0x122411981770295 0x14da371c1a7090a) (w 0x93a372c53d096e 0x1b8c373c1350272 0x49417582ef0736 0x8c405146e384de)) (q (w 0x1bae083855c8dd3 0x1bb62ae83ab0b55 0x1afc0e08227049d 0x23c37446bf8dce) (w 0x157416585a28dcf 0xb4416485608dd3 0xcec2b346ef8dd2 0x16a41d6855c8de3)))) (q (q (q (w 0x15c410885608de7 0x1bd62ba848b091e 0x1bde15682ab0ab1 0x16e237cc48b0965) (w 0x190a37dc5430566 0x157237ec5510566 0x169237fc5630586 0x1bfe37f82c505a2)) (q (w 0x1a162b586850add 0x1c062b983ad0c29 0x1c0e2b983ab0c45 0x3a378c1070de1) (w 0x1b5400745798af2 0x1c161b885ea8dab 0x15b22c3c587001d 0x28a383c5710776))) (q (q (w 0x117c34242298452 0xb440dc46858ae6 0x1c2e09a81648e13 0x1c3623584650c41) (w 0x17742b580ef0a9d 0x1c46102829e8e1f 0x83c1284713856e 0xb5a38bc0b70e2b)) (q (w 0x60414a47198566 0xe1423c471b8562 0x1c7e20783fe8e3b 0x10fa390c40f092d) (w 0x8b415d472383ea 0x89411682a08e4b 0x54c0fe82448e4f 0x1cae0c081ba8e53)))))) (q (q (q (q (q (w 0xa8415281a30331 0x1cbe27d84c08e5b 0x1cc609e8001099a 0x11da0bfc17f0306) (w 0x114c2b9418387ca 0x190412d85f08e67 0x1cce39985748e6b 0x6da39bc2b305b1)) (q (w 0x239cc4b1039a 0xffa260c4c30982 0x103c24e44c38776 0x1cee2288498893b) (w 0x90a39ec4530881 0xa9c16b473f84ba 0x96412d853a8e83 0x1d1615d82e88e87))) (q (q (w 0x6042db474783da 0x96c2d247498bca 0x54c121474b8b42 0x1d3e12e84788e9b) (w 0x126a3a8c1530375 0x4ec1e247538562 0x1d562068498878b 0xb5a3abc1530371)) (q (w 0x96c2b147598556 0x1d760e881b68eb7 0x1d7e07a835d074d 0x15ba3b0c0a90481) (w 0xd5c221476383ca 0x1d9e13682e88ecb 0x90211fc1f5047d 0xd2c1db4769815a)))) (q (q (q (w 0x1d063a082a08ed7 0xa94396c1370e59 0x1dbe18e80828edb 0x1dc62d981cd0a2d) (w 0x1dc23b9c38508f5 0x1dc23bac1b3039e 0x6040da47718ca6 0x1de612e85f68eef)) (q (w 0x1dee2f483ad0ac5 0x1df61c5830106f9 0xdea3bfc35b074d 0xac42a447818762) (w 0x1e161f384768f07 0x1e1e00d80230681 0xdea3c4c77d0bd1 0xc241bf478b8716))) (q (q (w 0x1e3e229843c8f1b 0x174a3c8c1450511 0x8bc22c47938302 0x1e223cac4810912) (w 0x1e262b186a9075a 0xf423cbc45308ed 0xc842de83e502a6 0x19409480d9017e)) (q (w 0xedc2f883bb001e 0x1a4c21485ef0032 0xd6c21683410bea 0xc041bc8097073e) (w 0x161425683350696 0xa9206cc38b0f12 0x7f4220458583ea 0x9023c4c4ad0952))))) (q (q (q (q (w 0x3643bd479984ae 0x1dee0bb848881b3 0x19da06cc0d90d51 0x5bc38546a98962) (w 0x1e7612a879b84a2 0xbb2291c523001d 0x7cc3cfc2ef045a 0x137a3d0c1470292)) (q (w 0x137e17c80010e5e 0x354050809f004a 0xf0a04fc11901a6 0x1cc2050c42f0856) (w 0x116a069c1f703f6 0x4fc00740d58466 0x1cbe1088254827f 0x14443d1c1d10371))) (q (q (w 0x1e9e10882a48f4b 0x93a3d4c26d05d5 0x5960a3826702ca 0x4f23d5c2b90545) (w 0x69c17544cb8996 0xc5c1db47ad85de 0x143c0e685a88f5f 0xaf23b8c7710846)) (q (w 0xd6c1bd47b18466 0x2f61c980bc8f67 0xb5a3dac2ab0d2d 0x12123dbc4ab093e) (w 0x3e23dcc48102f2 0x40a3ddc0990532 0x113a3dec3ab0156 0x117425947bf8422)))) (q (q (q (w 0x1f0e07787bc8f83 0x1c623e2c38d06f5 0x12f416b47198972 0x1f2625f84b28f8f) (w 0xff2204c4090549 0xa7a3e5c48d081e 0x4123e6c22b0466 0x3bc08147cf80b2)) (q (w 0x147a3e9c2cb0fa3 0x112a3eac4ff021e 0xd6c2da47d78422 0x2941b847d98916) (w 0x1f7602c81068fb7 0x1f7e16780b50205 0xbba3f0c1970f4d 0xf941e747e383d6))) (q (q (w 0x1f9e37784b28fcb 0x12623f4c16d0e15 0xbf41b847eb854e 0x1fbe07487bc8fdb) (w 0x12ca272c4e505f1 0xb3c2d047f1891e 0x197632e85b28fe7 0x149232bc3e70cad)) (q (w 0xb3c3b047f5817e 0x1fde22f86888ec3 0x12ca3fcc3b9079d 0x19742d747fb88d6) (w 0x1ede08887b68cbb 0x1ff61bc802106f5 0x1f23ffc12505d5 0x114424b4027804e))))))) (q (q (q (q (q (q (w 0x200e00f870a9003 0x1682402c24f04a2 0x201e37782cf0422 0x93c12881471005) (w 0x202609185249007 0x942405c26d049d 0x824225480d812e 0x1c642d2480f88ae)) (q (w 0x204e05481029023 0xbe240ac0590ab9 0x98c29244e389c6 0x113c115845a902f) (w 0x46c16b48198892 0x12ec23a481b84c6 0x16aa40ec3e708be 0x3dc1d347fb8ff6))) (q (q (w 0x208617e83ce903f 0xf9c411c38508e9 0x209e09286fe904b 0x168a403c8070ab9) (w 0x1fcc2ae4829858e 0x1d2c13187f48fe7 0xa9c174474b8b4a 0x20b625b84b29057)) (q (w 0xcea417c2630f8d 0x96416d483185f6 0x20d613884849067 0xf0a114c0910451) (w 0x4e410e43c38276 0x58e09a8162843b 0x86a1e3c13b078d 0x4dc0cc421b8272)))) (q (q (q (w 0x59e09a81668333 0x85a10cc1390431 0x4e434742178272 0x28609d80a08d1f) (w 0xca217fc2f105fd 0x4bc0c3432985e6 0x80e0988202830f 0xd62100c1310401)) (q (w 0x4bc0c2435985ea 0x5560968154830b 0xefa1dec1330779 0x9bc26841338266) (w 0x13461698770877f 0x59238dc48f0e35 0x1bbc33d41658286 0x5fe097817e8cf7))) (q (q (w 0x1f0a3b8c2cf0481 0xeb43e747c38596 0x1a16342856a8f9f 0x1baa41bc4b90df1) (w 0x36438246eb8de6 0x1bc635386f08e0b 0x2263c4c70001 0x131400044c98992)) (q (w 0x1316266813c8003 0xbe209ec4cf0279 0x13ec27942f989c2 0x133e27d84d4899b) (w 0x217cc4fd05f1 0x13c4275400189f2 0x138627884ee89ab 0x138a263c4f1098d))))) (q (q (q (q (w 0x137426444e389e2 0x4d609a800e8993 0x3a0a1c143001d 0x4ac007413b8276) (w 0x4de09b800e8257 0x3a09cc139001d 0x163400741418282 0x13ae2ad800e89bb)) (q (w 0x3a277c58f001d 0x164c00744f18b2e 0x13e62a0800e89e7 0x3a27dc59b001d) (w 0x141400744fd8b22 0x1e003814a801f 0x52a005c00b0295 0xbdc1de400d801a))) (q (q (w 0x4ce17b81328297 0x4ca0a5c3c90295 0xeac3ef41338792 0xf2616f86be877b) (w 0x1f0a282c2c90e35 0x9243474541821a 0x2c00381388ab7 0x163e02181988b1b)) (q (w 0x164600280970f39 0x164e004809b0ed9 0x16842cbc46d0965 0x1a3e15686968b37) (w 0x157226dc4c709b5 0x2d43b846bf8156 0x1f0e21685a88e37 0x1f4a3efc6710965)))) (q (q (q (w 0x1bec16c48398156 0x132427b483b8ca6 0x43c08144f78296 0x13b626484ec907b) (w 0x2c00680070af1 0x210608687bc907f 0x41a421c1150f79 0x30c2bc4845816a)) (q (w 0x5b412748478182 0x84439687a69093 0x212e1dd843c8e5b 0x21362d286fb0935) (w 0x16c2427c10f0f9d 0xa0441f48518e42 0x2ac1b7485384f6 0xacc24d4855870a))) (q (q (w 0x19ae0fa866a90af 0x16ba42cc6890b5d 0x114c40e485b884e 0x217e21685ae90bb) (w 0x12ca430c0590201 0x124c25948638922 0x219e207849890cb 0x104e20a84130995)) (q (w 0xbbc17581a703e5 0x132e3a58718882b 0xbb2434c2b3105d 0x41a435c1e90572) (w 0x1194259486d8156 0x164604e859090df 0x1122438c0bf06f9 0x1c82439c36f06ae)))))) (q (q (q (q (q (w 0x107c2d8487588a6 0x116c33f880290ef 0x21e6185837c9007 0xa8c43dc2270435) (w 0xc1c1be487d854a 0x21de246887690ff 0x16922c9c09d0b25 0x1bec40d483b9076)) (q (w 0x47441d46fb8a86 0x206e28385430b4a 0x169440d86fb1011 0x16e443b87de8df7) (w 0x20ee1c0847a9013 0x20ea43bc3531035 0x21dc1db8399102e 0x16dc21385af07ce))) (q (q (w 0x16ca40bc5a50b66 0x205a41dc5b710b2 0x1f7c24685b10ce2 0x39a40bc8090b72) (w 0x1b9e17580e50dce 0x213e074884f0ab9 0x216615c818f0545 0xd4c28388150675)) (q (w 0x20fa43bc3b70686 0x168415b82111092 0x97417582ef0f5a 0x14942db883b04ae) (w 0xbf443b83810732 0x16ac40b84270b5e 0x168c24685b10ce2 0x1f7c24585b5091e)))) (q (q (q (w 0x16da338c8090b72 0x19c440485b30df6 0x2ac02c86ea8df7 0x49c2ae85250a0e) (w 0x19c408586fb024a 0x1f02338c3350b56 0x16dc2dc85b50916 0x47c3fa85a08dd7)) (q (w 0x1d2c25982db08c6 0xd4c34185070ca6 0x1f641bc46fb8b4a 0xedc1c5830d0df6) (w 0x16e42db869b0b66 0x150a37dc6710716 0x16dc1ad837b0996 0x1bac1c585a50b72))) (q (q (w 0x132e37d810b0ce2 0xe2c1db830d0ca1 0x1d2e33886eb0df7 0xd6c1bd80a5020d) (w 0x49c2ae850700b2 0x1bac1c5874b0216 0x93a265c6710996 0x95c23d46718422)) (q (w 0x39c04780a28dd7 0x95c16b408f81ca 0x1d2e0f782ee81cb 0x8723ecc27105d1) (w 0x1f7e12a8253044a 0x21e23fac0e90209 0xa0c17748098186 0x20ee1f88794902f))))) (q (q (q (q (w 0x122243bc3ed0f29 0x33c08348818506 0x92c0b140cf80f2 0xdf41f1801f02de) (w 0x86a0b1c3050912 0x220e14f82a30132 0x1e52442c4270789 0x21bc2da4887862e)) (q (w 0x21de26588770b5e 0x61626284cf0309 0x16d443b848b0b71 0x952267c4cb072e) (w 0x8cc22c4877841e 0x222e13a84889113 0x20fa446c20f0af1 0x94c128815b040a))) (q (q (w 0x223e0cb818f108e 0xd6c448c31106f1 0x22561b0844e9127 0x120244bc40f1001) (w 0x84415048999002 0x216e17e885a9137 0x150a44ec6510ff5 0x227244fc1271022)) (q (w 0xfb42d78311072e 0x141a44ec4cb099e 0x214c0938859109e 0x121412b8811109f) (w 0x214e08584cb072e 0xf3c19183b90815 0xae41744337866e 0x228e10888049143)))) (q (q (q (w 0x154450807d1035 0xcdc19d81a9035e 0x115c23e883f031e 0xc7c1f285b910a6) (w 0x16ac17e83b707ee 0x150c1f685af1126 0x132c2678397062e 0x441c184de835f)) (q (w 0xdc41e9803101d6 0x149405587bd020e 0xd1c28381230aba 0xbf42a181af068a) (w 0x224c1db85ab0216 0x123424785b10b46 0xc5c2d7889d094e 0x169c2d683e507da))) (q (q (w 0x132c26783970aee 0x9c442640118b72 0x109c2d7846d0b42 0x122424084510b72) (w 0x11442dc8851072e 0x132c1cb80110902 0x42c40841af8966 0xcde2a183b7109e)) (q (w 0x95c1cb8651061a 0x168c12b8336868b 0x132c1cb8489091e 0x16e40d7848d0b62) (w 0x205428343378022 0x216c19d833706a6 0x123c2d183450b56 0x16c426583970912)))))))) (q (q (q (q (q (q (q (w 0x442dc81af091a 0x42c44f41af899e 0xd0c1a383b70a0e 0x442448257035e) (w 0x462dc84cb072e 0xdec22782490b35 0x132c267839706b6 0x12342d783c30ff6)) (q (w 0x122420f85b10842 0xe5c00885b307e2 0x312008c5b90996 0x222417541af8006) (w 0x1a40328578866f 0xfcc1f5870a868b 0x132e11982a08707 0x139a267c4530af9))) (q (q (w 0x9c417542f985f2 0x1974228887289bf 0x1212273c5af08be 0x3dc3f0457d9002) (w 0xd7c060837a8b37 0x1976124837c8b47 0xa92400c227042d 0x122c4374811842a)) (q (w 0x16d400885a910be 0xa1424448158b72 0x52c201481b87de 0x213633784b28297) (w 0x213e180835f06f1 0x16ac29286bf09cd 0xe5c1c583990b6e 0x108c21683c30702)))) (q (q (q (w 0x205400885a90852 0xd6c180837889cf 0x205427387fb0d7f 0x10b42d885af091a) (w 0x442d485b90852 0x139e0fa824e8023 0x16e425a83970b6d 0x108c2d947fb8022)) (q (w 0x168240ac5b9096e 0x16424482710d1a 0x4942ae85070a4a 0x16dc2d283f1024e) (w 0x12dc25a84b90b66 0x441db810b0b72 0x16ca3fdc5a90ff6 0x442dc84b706a2))) (q (q (w 0xa0424447fb8ff6 0x4440a87fa90a7 0xcde19b84848023 0x16d23fdc2b7107d) (w 0x11642414815900e 0x217e119848290b7 0x21be25584a50931 0x5b40f94873854e)) (q (w 0x227625284ce9127 0x227e00f80970269 0xa8a184c30906f9 0xe3c1be48a58326) (w 0x22a613185ce914f 0x16ea455c1950549 0x123424e48ad891e 0x22c60308104915f))))) (q (q (q (q (w 0xb5a459c1cf05b1 0x219212fc2a904be 0x89c15242a988ca 0x2c35948658546) (w 0xa7a45ac007001a 0x85415048b7841a 0x22ee18f80829173 0x22f6359867d1129)) (q (w 0x22fe10684570895 0x230615c82b71169 0x230e1518099053d 0x22ba462c4270b91) (w 0x9fc45a48c78562 0x5340dc48c984f2 0x233604983a69197 0xdf2467c7330879))) (q (q (w 0x100a468c379113e 0x12c40dc44038302 0x1ce60c0873891a7 0x69c46ac2270579) (w 0x236604a813891af 0x113c224822b042d 0x23761ae878a91b7 0x113a46fc35b089d)) (q (w 0x23861ad84490456 0x113a398c19f0e61 0x85e1ad88e1042e 0x94a471c19310f9) (w 0x53412248e582be 0x1ed608e87b491cf 0x23a625684b10485 0xa8c15282b70435)))) (q (q (q (w 0x94c133821c91d7 0x87412848ed84aa 0x1f7c385814702de 0x23c60e7869691df) (w 0x1612479c1d10a15 0x16160da824502fa 0x20ca47ac73b0909 0x54c1e948f7839e)) (q (w 0x23ee0f488a091f3 0x23f618d831106f9 0xa1a47fc05b0371 0x12143dc822d05c2) (w 0x1ee60c08290850f 0xdfa480c1ad0839 0x73c0db4903860a 0x16cc39c863c920b))) (q (q (w 0x207a39cc5e10a2e 0x534273490786c6 0xa42484c1b50522 0x7de16381f7055e) (w 0x212a157c0ad0e7d 0x10fa163c4a9095a 0x12a4256873f8776 0x242e25b87f09097)) (q (w 0x243602d80610a05 0x24342b380570a1d 0x24463798010921f 0x244e16882cd0abd) (w 0xdba48ac061020d 0x152a48bc0b508de 0x24662eb856701de 0x17842b780ef0aa5)))))) (q (q (q (q (q (w 0x247625f86489237 0xa8a48fc35b0891 0x1842b149219202 0xb4440a49238bd2) (w 0x174c37185e4902b 0x13c2492c5290b76 0x1a493c00b000e 0x249a494c1dd03b2)) (q (w 0x1632495c1dd03b2 0x1ad2496c1dd03b2 0xb2c1df88c9024a 0x160235ac26f059e) (w 0x13aa464c00b000e 0x24be006800b000e 0x9bc498c8b5059e 0x157a499c27f04f2))) (q (q (w 0x9bc35a869d8d3a 0x20a616688288d6b 0x20a41df82c90b41 0x10bc0b343bf84de) (w 0x1ad41df4167838e 0x24cc09282ed0572 0x1ad607a84ea877f 0x1a7416782cb0b75)) (q (w 0x20a600688c88d3b 0x24a4005800d09d5 0x9bc0ec88b5059e 0xefe1df827f04f2) (w 0xefc3f9c9130fe5 0xb1436543bf84de 0x1c1c1e8466d8cda 0x232607a82a48d97)))) (q (q (q (w 0x8442b8873308ed 0x244e2b984af094a 0x24ce25784a508ed 0x1144399844b0ae1) (w 0x15cc1f389131266 0x2842b5856f1227 0x95c2b0842f084a 0x19b413b86ff0d5e)) (q (w 0x343504935877e 0x6240c98007126f 0x12bc25287849273 0x1c00589369277) (w 0x24f621285f2926f 0x17c249fc67f0895 0x1f5c2fa49418856 0x17cc49d845108a6))) (q (q (w 0x10bc21280a10bde 0xb142e985f70bf2 0x1bfc3368277126a 0xefe1df82570d5e) (w 0x24d62f782fd0bd5 0x24ea4a1c22d053d 0x8944a1494588a6 0x5cc0b781c69287)) (q (w 0x2526050844a928f 0xdf24a5c35b0439 0xd7c3c5494d8722 0x254619883a6929f) (w 0xa824a9c15d04a9 0x2a4aac7270436 0x14624abc26d04ce 0x11e24acc51d08a6))))) (q (q (q (q (w 0x11e24adc4af094a 0x10841e1495d8702 0xb342d5495f883e 0x16c19d49618b86) (w 0x258e25882fd068e 0xbaa4b2c2fd0b81 0x6fc4a14967856e 0xbac35d82ee92d3)) (q (w 0x25ae04b89508d77 0x25b615b894305d5 0x25be2e582cf0add 0x15a24b8c28105dd) (w 0x103c4374973870a 0x25d6207856c90df 0x1fcc0d9828b0d75 0x1fca35dc2cf0cda))) (q (q (w 0xadc17686bb12d2 0x22bc2e446bb8cda 0x25bc15384a50856 0x1fcc33682ed084a) (w 0x25de16785d1059e 0x25dc0ec81dd1261 0x1aee33687f30d76 0x24c415b896905d5)) (q (w 0x1fcc33681d903ba 0xdec3fe80c492d3 0x25e61f383d092ef 0x15ac4bdc4270ad9) (w 0x10ac457856c92fb 0x25bc2ba82a7094a 0x1aec4b482ed084a 0x71a35dc7f30cda)))) (q (q (q (w 0xc6c242496980ce 0x11644c0c48312ff 0x99413084129307 0x1f3402182a084c3) (w 0x13aa132c22b0466 0x10fa209c06500d2 0x109437f49858e0e 0x89436d87f2930f)) (q (w 0x11941e74989840a 0x2636159853e9317 0x263e2b0848f0ae9 0x93a4c8c2711141) (w 0xe14294499384e2 0xe1429349958bca 0xa2c34e49978b9e 0x19444a285709333))) (q (q (w 0x15cc1c285690aea 0xe04177825704e2 0xf24175499b8ad6 0x76449782670793) (w 0x10bc290856f1336 0x267613884889337 0xedc1a8830d1335 0x266e4cc82cb0702)) (q (w 0x7744cfc26d05dd 0x266e35789991336 0x8ac223809d0439 0x268e0a683d29343) (w 0x9424d2c22b049d 0x9c441a837b1342 0x15d4390856c934f 0x1144212842b0ade))))))) (q (q (q (q (q (q (w 0x15a41c28573106a 0x22424d4c5210702 0x7740e349ab8742 0x26ac4ce49ad82ae) (w 0x1c1c399843e935f 0x7d447089b18ae2 0xb940ec824f125e 0x15ac21581c70786)) (q (w 0x1b2a4d6c9ad085e 0xf9c34382fb0ca2 0x1b2e21584250ade 0x10bc2b589ad029a) (w 0x26ce2b98043007a 0x3e4060809b06f5 0xe044d489af1366 0x12bc25584a50516))) (q (q (w 0x1abc4cd89990596 0x1ff406084ea9353 0x30c47649af86f6 0xd6c1ae84eb02ba) (w 0x1b2c2b548ed935e 0x233a365c14d02be 0x12bc255842b0e0e 0x233e1ab82cb0ae2)) (q (w 0x233c4d7c42f0ad5 0x26b2467c2cb06b6 0x1b2c1d380470082 0xe142b488ed119e) (w 0x12ac14583810ae6 0x1abc4cd8999095e 0x1b2e16585211352 0xba2467c8911339)))) (q (q (q (w 0x268412788890382 0x20d413888cf06b6 0x25c0ae80c6919f 0x23b64d08251049e) (w 0xf4c17e84310acd 0x12bc0a6815f0ad6 0x10ac198499b8596 0x31c1d380030862)) (q (w 0x266c129824f012a 0xa2c467856911da 0xf9441a82710596 0x26641c086cb133a) (w 0x872365c9a90d5e 0x23b6129824f012a 0x1b2e14586cb0ddd 0x39e0738319076d))) (q (q (w 0x7740ec892f0462 0xefc09282eb05de 0xb2c2b186cb0702 0x1b2e14586ef057e) (w 0x24ba4cdc3990d35 0x15aa4d4c1ed03d2 0x26ce22f89ad884e 0x15b24dac4b50f09)) (q (w 0x43440949b7859e 0x26e614187fe9027 0x26ee1bc83110911 0xa84151819311b1) (w 0x7b40f488b4937b 0x27060778104937f 0x14124e1c38b076d 0x1842e049c581de))))) (q (q (q (q (w 0x1ae0358344938f 0x16321a2c4b90d1d 0x123c0fb458d801a 0x133e25a84ce83ef) (w 0x245a347c4b7115d 0x30c4a948af8756 0x97e15f825e922f 0x26ea15fc3ab1089)) (q (w 0x124443a48458722 0x23de16088f690eb 0x1f02482c2c31209 0x12dc24b4953896a) (w 0x21561d588549377 0x6da4e4c4b90935 0xb0441949cb8586 0x27361d5886c9067))) (q (q (w 0x199a4e7c3a910c1 0x12dc47a49d18586 0xb26164890891eb 0x21d2484c2cf057d) (w 0x2447148758976 0x23de25f88f691c7 0x254a4c4c2271311 0x118442a49538916)) (q (w 0x2756246882c93a7 0x223a431c46510c5 0x12fc4e8488f832a 0x170423587ec93a3) (w 0x275e21784310b8e 0x112a4ecc2b708b5 0x1407c49db88b6 0xacc4e440f98006)))) (q (q (q (w 0x1c624efc5e713bb 0xb1424489e184ae 0x278c43485e493c7 0x1584162810b0bce) (w 0x48c2e985470a52 0x21a6188830f024e 0x20d24f1c26705d1 0xac426749e5872e)) (q (w 0x9b4133883e93cf 0x874002870a93d3 0x185c17e863a93d7 0x27be00c825293db) (w 0x27c614584250ddd 0x27ce22888670ae9 0x26024fac375018d 0x15bc215856d13e6))) (q (q (w 0x9c43ec82a70dde 0xb2c14584ab094a 0x27ce357899913e2 0x27de25884af0fd9) (w 0xb2c2b386cb0ad2 0x1dfc10e49f9814a 0x27ee12782e9044e 0x255c35789990516)) (q (w 0x13ac021818b008e 0x71c4fc80c10186 0x15ac21886af1332 0x1baa4abc2cb085e) (w 0x15cc36584af094a 0x1044fd89f30596 0xa2c06084eb007a 0x15cc1f386af1332)))))) (q (q (q (q (q (w 0x15ac4f8856f13e6 0x255c00c82cb085e 0x27ee093850293f3 0x6406349fd868e) (w 0x255c4fc809513ff 0x4944cc8253049e 0x12bc25286eb0d5e 0x27cc2b983e70d96)) (q (w 0x10bc2b589f10ade 0x1bac17749578596 0x15cc2b583e712ae 0x12bc252842f0ade) (w 0x27cc4f886cb0596 0xf9c32749578d5e 0x6ac17649f98c76 0xba4113894a9403))) (q (q (w 0x1e2c23d825704a2 0x1b2c14584af094a 0x15ac4f9857307ce 0x27c42b7895702be) (w 0x2416589990d5e 0x237c21587069297 0x53425783d10772 0x15ac4f9857307ce)) (q (w 0xb2c4f8856f02be 0x252c4ab8999049a 0x27437582509297 0x252c27580c10f16) (w 0x57436584af094a 0x15ac4f9857307ce 0x15bc4cc895702be 0x1a12375c2cb13e2)))) (q (q (q (w 0x159c375856905fa 0x57c2b589f3029a 0xb2c4f8899912ae 0xa2c37746eb8862) (w 0xbaa375c6eb1297 0xf74225495793d2 0x27ce24485f693e3 0x942501c4311295)) (q (w 0x1a12502c4830456 0x9440a6822b1302 0x99c472843504a6 0x1bac0ee81d9125e) (w 0x26644a586af0596 0x281e0e0824e8d0b 0x281a342c7db0d09 0x76449782670412))) (q (q (w 0x252c35781dd1332 0x15c23edc2cb0dd6 0x20743ed8a078e66 0x1f6e16586cb0ae6) (w 0x1a12467c38d119d 0x1f6c467856905fa 0x1b2c14584b1095e 0x159c4a586af1332)) (q (w 0x252c4d782cb1406 0xf9c32546858596 0x3427746cb8c6e 0x7740ec89290016) (w 0x13ea3edc5ef04ce 0x233e003800b001a 0x5cc0ec826704e2 0x188422986249253))))) (q (q (q (q (w 0x1a143b186ae9333 0xb2e16586eb1296 0xa7a342c0930189 0x7a44c846af848e) (w 0x1f6444484828dd7 0x8442c681ed07e6 0x1fcc37582711312 0x27d23b1c4250dde)) (q (w 0x257c20f87bf0b26 0x267424180dd08b2 0x1f6415b827105de 0x26a4168883e81bb) (w 0x26be04982a09297 0x3740f684210e15 0x944127801f0706 0x1fcc37782710ec6))) (q (q (w 0xb4427540dd884a 0x1c4c0cb888f0ec7 0x223e3f982670dde 0x1c4c2c7c58f0541) (w 0x15e24fac2b70292 0x223c4fa47638ec6 0x7c0a3870b018e 0x99c12889af049e)) (q (w 0x1bbc4c482b70fe6 0x99411a488f884a 0x7c3b1888f01ae 0x2624128824f135e) (w 0x99c37782b705d6 0x1d9a06bc4250fe6 0x2fc128423583da 0x7a40f6894a84cb)))) (q (q (q (w 0x94a3b3c0d7084a 0xb44497488f908e 0x9b44c4c9e91297 0x1fcc37782ef10d6) (w 0x280e3b380d7084a 0x35c21289890fe5 0x282640a829e9313 0x20fa505c211127d)) (q (w 0x56c1e1494b9296 0x8443388a0d93b6 0x12ac273843e941f 0x1ccc38384e7895e) (w 0x3743f985710ad6 0x139c2da4a11884a 0x16d42d784530776 0xb442db85b10b72))) (q (q (w 0x109406e87f31422 0x12943aa44e78842 0xc541bc47558956 0xbec17e83570b56) (w 0x12bc25583d5087a 0x114c1dd87550872 0x16e42da85af0b52 0x284621185b70b62)) (q (w 0xd5c2b483b506f1 0xf5421e82fb05fa 0x1ccc38387550872 0x15d42b8856b0ace) (w 0x56c2118a1105a2 0x12ac273814d02e2 0xa9c06e87f3095e 0x1094501876705d2))))))))) (q (q (q (q (q (q (q (q (w 0x15ac16885ae89cf 0x15d416885b88eab 0xe1441385209423 0x139e20f84e69427) (w 0x1fcc273841f141d 0x109437780d701ba 0x109437788a11296 0x26c206bc76701ae)) (q (w 0x69414f81f50422 0x10e2273c4af0956 0x15c439983b30306 0x12bc25284e71416) (w 0x107c1e1857304ae 0x2624210875501ba 0x1d9c06b82e104da 0xb4421286ef0fe6))) (q (q (w 0x1e5c2da41839406 0x10e41f28a111416 0x10841a8841f0786 0x1bbc3b384af094a) (w 0x16dc3f980d704ae 0x139e06e84250306 0x114c210873f0ea9 0x16c450881f5102a)) (q (w 0x139c0d28417053e 0x26240c1855d0b6e 0x280c06b82e104da 0x109437787f301ba) (w 0x1d5206bc4af0956 0x129420c84270f0a 0x37606b85b3095e 0x60e0d880f7009d)))) (q (q (q (w 0x214415c818f10b2 0x35c2d984ab01ba 0x1fcc4f484a51422 0x37609382e50dde) (w 0x63c1dc871f0b61 0x205414f893f02fa 0x92414f44178b6a 0xe142d583b70d06)) (q (w 0xbb40d084790702 0x12944f482b901ba 0x3763f986ef095e 0x5b4338889d0b69) (w 0xa9c0d382b7107e 0x1fcc37782ef05d6 0x223412844799422 0x139e447884702b2))) (q (q (w 0x9417f804b05f1 0x16403c833b00ee 0x16bc21685a9068e 0x12c4257847707ce) (w 0x12942d385ad0aba 0x5ec18983e2804b 0x109c1e3893307ca 0x1d5217cc15b0ce2)) (q (w 0xadc41f82f9136a 0x940e482e91142 0x141c4ad8385070e 0x12bc23c81270a86) (w 0x284406b85b30dde 0x23a012c0dd0fe6 0xadc41f81750732 0x209c17782eb034e))))) (q (q (q (q (w 0x4342a140dd877e 0x1bbc06e8525004a 0x21842d440258aba 0x11644f240dd885a) (w 0x524367821105f3 0x19c442d42ff84e2 0xc4e0a3816d02ee 0x7cc15b812705d5)) (q (w 0x9c417f8313107e 0xbe615b82f888f3 0xbe433883970d71 0x9c423c87d91322) (w 0xee44bc875488f3 0x19c44ed814d02b6 0x1fcc37784af0422 0xe144fb471f8b6e))) (q (q (w 0xcbc20e840a8ecf 0x139e2738197083b 0x16ac1c280ab0fd9 0x12bc21485a909ce) (w 0x16c2273c5b70962 0x1d541e284e710de 0x28442d987f30dde 0x16c2273c2a70aba)) (q (w 0x12ac252842710ce 0x149438f84e70f2f 0xa9c15b8125107e 0x16cc17488a105de) (w 0x11e42db802504ae 0x35c37787f31422 0x16cc153879689cf 0x164418479781ae)))) (q (q (q (w 0xf1c2d483e3068e 0x5dc3388427085a 0x157437784b102da 0x29406e47ed8fe6) (w 0x1fcc2ae84b104a6 0x3dc3b140dd81d2 0x1eac46180dd02c2 0x141c08587f30dde)) (q (w 0x7cc0d082eb024e 0xbac09385070fda 0x37606b85b30f2e 0x209c04783811039) (w 0x20741c38260811f 0x149425584a5092e 0x51c0ba808f04c3 0x1d542d385ad0aee))) (q (q (w 0x95c27380dd0b66 0x1fcc23c85b7004a 0x23e50880d70dde 0x23c20a812504c1) (w 0x1d542d385ad0aee 0x9412b84e701ba 0x1fcc50884790b6e 0x1d406b85b30dde)) (q (w 0x228c0b68670811f 0x79c3fd82ea81bb 0x23c283812703d6 0x16dc012825709ce) (w 0x35c3f986ef08f2 0x20fc4f48966804b 0x27a2047c1eb03ce 0x98617782ed0572)))))) (q (q (q (q (q (w 0x2822047c127011e 0xb7c2db81a108a6 0x16d223cc27113d2 0xc4c33885b708a6) (w 0x98423c841502da 0xc4c17f81f284c3 0x98417284530b6e 0x10c44f42ff811e)) (q (w 0x1134128829f0542 0xbfc2da88150ce2 0x98422882e505c6 0x260438f42ff811e) (w 0x114c2db44798b66 0x20fc23c85b505f2 0x114417488a1056e 0x28442ae802505fe))) (q (q (w 0xbe606b86ef0fe6 0xb842db8453082d 0x98417c827113d2 0x28442ae8025011e) (w 0x12ac37787f30b66 0x284505402581ae 0x114c493408f84e2 0x2c00684fb0d3e)) (q (w 0x2ac0804261800e 0x106402781b085f3 0x6c60c487aa809f 0xbfe01e86af038d) (w 0xbfc027c42b009d 0x62417681270362 0x35c13081d90572 0x23c136827104ce)))) (q (q (q (w 0x35c027408f804a 0x49c0c481b105fe 0xae401281d905da 0x13bc49d84f2809f) (w 0x1c005800d09f6 0x2c006813a8363 0x10bc0d84417800e 0x9c4136808f009e)) (q (w 0x9406b825704ce 0x13e102858c804b 0x23e005800d0269 0x110a0d8c1d91141) (w 0x191220cc64d0776 0xba223cc64908a6 0xadc38984e7837a 0x1abe4db85c88aef))) (q (q (w 0x1c7e25784ab0e7d 0x17020c2c19f0309 0x6fc174419f8862 0x173422985ce8eab) (w 0x1d8c1678a068ec7 0x1e5e21587f28ec7 0x1fb614081dd05d1 0x1fee2e082cf0acd)) (q (w 0x1aba40ac9970b85 0x12ac252842b0e42 0x19b43f980d712de 0x16417c483188a2) (w 0xb3c28485270b86 0x129424b42f98962 0x10ac35748478956 0x1f342424851881e))))) (q (q (q (q (w 0x15ac3838820911b 0x2602447c4af0ad2 0x12ac252849708a2 0x1fcc06b896f10a2) (w 0xd5c1b9489d8cda 0x2842b5844905fa 0x157c2b480ad085e 0x3a410d82f90a42)) (q (w 0x1eac228829f1186 0x9ec49888470312 0x42c25884af113a 0x35c4b78851024a) (w 0x49c3f982a70fda 0xbe6336869d0d76 0x24c40c489ab0f55 0x20c4242848104f6))) (q (q (w 0x1a743fd82f9071a 0x19b43f982a70fda 0x171a17cc7f30862 0x1d9a418c56b059e) (w 0x157c2b98569015a 0x2ac4eb48478a42 0x1fcc25885c3102a 0x19b409282cf0a4e)) (q (w 0x247a44ec69d0d76 0x22763f9889d0142 0x112444e835b108d 0x49421780a11062) (w 0x1aec3f984310ff6 0x11443b1866d0d3a 0x1294428849705f2 0x35c4b787f30956)))) (q (q (q (w 0x1e5c357868f0cda 0xbe633680d712de 0x132234ec35b0ff9 0x247a075c0ed01d6) (w 0x3dc15244c988a2 0x1aee197881e8d5f 0x15c23b1c0d7130d 0x2214205479790ea)) (q (w 0x79c0f5804e8fe7 0x20c6108829e8ff7 0x844338801f04a1 0x5640278250908f) (w 0x9ac1274851803e 0xb72442c92f009e 0x25fa44ec4a5131a 0x223a498c6ff04e2))) (q (q (w 0xa7c21584850cba 0x159c0c481a71062 0x10bc16585610862 0x92447e888e8cbb) (w 0xf4275488f87ca 0x95415280190126 0x12143eb888f1277 0x19740e3842b0142)) (q (w 0x10bc2b3831b0622 0xf9449881890862 0x158232ec2cb0ac2 0x15d2447c2cb1276) (w 0x47c25282dd131a 0x158c12b83bf0a42 0x1ccc32e848285bb 0xeec16e843f08a2))))))) (q (q (q (q (q (q (w 0xa7c2b6856b03ea 0x12bc255842b085e 0x15c40ed85030392 0x6240ec866d1062) (w 0xb761658561034e 0x103c255870707fd 0x8bc225443f8ada 0x158413a88849263)) (q (w 0x129438e48858596 0xefc2908257095e 0x15a44ae837a8e3b 0x92439983a10e3a) (w 0x20c43d5829f0ae2 0x15cc12b84af094a 0xb2c2b082b904e2 0xee450587968e3b))) (q (q (w 0xffc2b685750ae6 0x9c416585610956 0x15bc2ba856d081e 0x1c740be818f01ae) (w 0xb2c2b08267125e 0x221449f843e8e3b 0x5f40c481c5009e 0x28421582cb0ac2)) (q (w 0x10bc2b584250ade 0x20c23cbc71d0dfe 0x223c0e347eb8fd6 0x12ac25287ea910b) (w 0x15b420782cb0ac2 0x1fae212856f0856 0xa7a439c40f10e5 0x15c438388730e46)))) (q (q (q (w 0x158425784ab0fd6 0x15b4212856f0596 0x1bfc217856b0856 0x47c0eb889c8e47) (w 0xbfc27580670a06 0x230c12382dd038e 0xb2c2b0829f0546 0x158c1df852104ae)) (q (w 0xb7637f84250ade 0x91c32e83970901 0x57407b86b485ff 0x69c17f82a5110a) (w 0x24bc391845105ba 0x15ac3cb89431226 0x1094050842f0ade 0x1bfc12b82cb0ac2))) (q (q (w 0x158216ec5750e3a 0x28412b82cb1226 0x15bc13a842f0ad6 0xb7413686ff084a) (w 0xbfe17c857485bb 0x6c4f742dd85ba 0xc5c18a84888cbb 0xc0e18183408d6b)) (q (w 0x31a38ec3970911 0x1162391c38d0736 0x31c1288a050422 0x1e5e241838d0736) (w 0xbfc16e82cb0ac2 0x844102845890e7 0x524428824e910b 0x211c2418459110a))))) (q (q (q (q (w 0xb74165856110e6 0x1162439c31b05fe 0x121422887cd0fd6 0xbfc16e82cb0ac2) (w 0x11623f5c8730aea 0x15840a381710ce2 0x267441a82dd0596 0x21cc17f87eb0dfe)) (q (w 0x227607b84ea911f 0x1c4c49788850d9d 0x1fac37f8835111e 0xb74165856110e6) (w 0xadc4c147eb85fe 0x21ce16e82cb0ac2 0x944447c0930549 0xb2c2b087eb041e))) (q (q (w 0x23223f5c2ff05ba 0xb2c2b082ff041e 0x244e107829e9187 0x93c128801f1139) (w 0xa9446182dd05fe 0x15ca49dc2cb0ac2 0x15d42b887eb099e 0xb2c2b0893b0422)) (q (w 0x15ba4a5c2a705fe 0x114c15380d710de 0x21be229886e92b7 0x158417f894b0e21) (w 0x12ac4c247118596 0x252c4188571095e 0x7d4165856105fe 0x27f419d495d9276)))) (q (q (q (w 0x25be2b3890f05f6 0x15a4258842906f2 0x24b42ae82eb1426 0xb7416585610ff6) (w 0x230c3f5857305fe 0xba41c0856f1296 0x12ac220881d06ae 0x1fac2b982dd095e)) (q (w 0xbfc4a588310ae2 0x7d438882cb0ac2 0x25743b1856f1276 0x74428147118ac6) (w 0x25e621586fe92bb 0x7d438882d3130a 0x15c425784ab1276 0x158417f894b1062))) (q (q (w 0xf9441147118596 0x2ec2b483e30a42 0x58412980c30042 0x15cc16e84af094a) (w 0xbfc388856b0fd6 0xf1c46182a3113a 0x158417f894b1062 0x1c442b584270596)) (q (w 0xbfc41885710e66 0x252c16585610fd6 0x7c04984ea8e23 0x10c14e824f04a2) (w 0xbfc16e82cb0ac2 0x256c2b947eb8e22 0x208e2ba857110e6 0x208c50787970d71)))))) (q (q (q (q (q (w 0x7c27581970ada 0xadc497817104a2 0xa840d181c50dfe 0x1c443f582cb0ac2) (w 0x1e5e16e82ff049e 0x159c43987670ae5 0x15a420384290f7e 0x30404b81990a42)) (q (w 0x15ac3cb80090e2e 0x1bfc15b892f02b6 0xa840e280a50346 0xb2c2b0824f04a2) (w 0x1fac38882ff05ba 0x6843fd88928e2f 0x71437f80d705d2 0x258c2b44767852e))) (q (q (w 0x13ac2b585670186 0x94c0cb84270852 0x157406b856f0ece 0x140c1078205125a) (w 0xa5c16e82e90ff6 0xb2c2b087170e22 0x25bc1f1479785fe 0x15d421f856b085a)) (q (w 0xbac3b3817d0962 0x7cc0bb855d0ade 0x6841078205125a 0xb7417487fb01ae) (w 0x1e5c1e38711052e 0x158417f87170422 0xbf43f2443f8596 0x5c383856902f6)))) (q (q (q (w 0x13c2b585670186 0x6fc2178431137a 0x10fc37f8189032a 0x84414b876704a6) (w 0x158425787eb0e2e 0x1c4417f82dd0596 0x5ee0608250802f 0x944129815b009d)) (q (w 0x10fe1c2881c85bb 0x15ba388c3f310b5 0xbf42b3471790ba 0x1e5e246897a8ecf) (w 0x1f9614083ef10b5 0x49417781750dcd 0x12dc229849882eb 0x49417747eb881e))) (q (q (w 0x1f5a411c27f0ff7 0x11c3bf44cb8996 0xeac29048738086 0x114416348938a5e) (w 0x4a443a853b13ca 0x6429180c500ca 0xd5c04b839f0682 0x108c3be83790a6e)) (q (w 0x10a429c85351386 0x224c1c583010ca2 0xd2c21685330a7a 0x14b41d68520913b) (w 0x148a44ec89d1187 0x24ee003800b001a 0xdae257836b020d 0x34005800709f9))))) (q (q (q (q (w 0x3400381369297 0x9b420b89da92b7 0x1c2c3496384e2 0xa524b7c00d0016) (w 0x1ba400849858596 0x261e16586768dd3 0x1c223dcc2cb0f71 0x125414a498980ae)) (q (w 0x124c24885de932f 0x26c623686369357 0x26d605a80a90a5d 0xf4e0a9846d07a5) (w 0x26de0fe84690481 0x14a42b080ab0bb1 0x149c05585c2937b 0x2c00749c3936a))) (q (q (w 0x3400384ee93af 0x3449349ef8016 0x145402b856c924f 0xd6c3c549fd8302) (w 0xc4418d86509407 0xc3418a8650940b 0x28261d6833c940f 0xa4a485c2cb1215)) (q (w 0x73c16a4a118596 0x8fe11f829e9427 0xaba50ac18f1061 0x45416b4a1782a6) (w 0x214a50dc2591433 0x9ac0624a1d87de 0x287e004800304fa 0x197a510c0610e11)))) (q (q (q (w 0xb1400b4a2380ae 0x289e1688016944b 0x1882514c2cb0965 0x17ca515c46908de) (w 0xbb2329c7750ca6 0x634418477583c6 0x8442264a2d8572 0x28c604a837a945f)) (q (w 0x28ce05084070331 0xcea51ac1e705d9 0x5243c84a3785fa 0x28e602b81048f23) (w 0x138a51dc0570ad1 0x95c164445588aa 0x28f61a285d889c7 0x28fe338825705a9))) (q (q (w 0x186a520c25713a1 0x290e2368a2b0782 0x1532522c3eb0905 0x123c5144a4781de) (w 0xeda525c4b91493 0x10c43534a4d869e 0x2946088854c949f 0x162a473c0a511cd)) (q (w 0x165c2e14a5384fe 0x10bc30d848f0596 0x12dc212861e8b2f 0x165e52785d90b2e) (w 0x1212527c14d038d 0x1a3a52ac45704f6 0xd4c1db4a578562 0x130605884c094b3)))))))) (q (q (q (q (q (q (q (w 0x296e070831d01bd 0x1ffa52ec22d0462 0xb2c40947ff84f2 0x165c3124a5f81de) (w 0x29860e783448b2f 0xab425c82cb01c9 0x2996210861e94c7 0x10e2533c123076d)) (q (w 0xb2c1484a699176 0x186a535c1fd0523 0x1532536c46d084e 0x2bc2604a6f8562) (w 0x29c621486a68983 0x123c1658a6f0529 0x293214ac569148e 0x187a526c127072e))) (q (q (w 0xb2c25984b7083e 0xa540c0861d091e 0x165c2d585d90c4a 0x29b653685c294df) (w 0x18745368a7114dd 0x18942d582950302 0x1a6a14ac5d90b2e 0xe5c1db4597872e)) (q (w 0x29be4e1856894db 0x29c621383c707c5 0x2012539c93f04a1 0x29842d54a758412) (w 0xaa616582a894ef 0x29e64c0822b1305 0x1a5253dc45d0c41 0x12545144a7d816e)))) (q (q (q (w 0xe761ce848894ff 0x15a2540c27707da 0x93a541c1b700c2 0x17aa542c227045a) (w 0x265a51ec625147a 0x265e0c082cb148e 0x16aa44ac2131129 0xab425c842f11e2)) (q (w 0x108442648f18bb2 0x176425c848f0596 0x187c478884c950f 0x12e424782cb150e) (w 0x1a9a426c5eb0bb2 0x10c453b48f18846 0x17642f58a778d4e 0x189442688f10c3e))) (q (q (w 0x265e1568996909b 0x41c0a680a504a5 0x18744cb8568950f 0x1894212841f0b56) (w 0x29b24cbc5d90bd6 0x13641004a8986a6 0x1f4c26282930112 0x14bc2a6825f01de)) (q (w 0xb2c2c486190246 0x12e42478295046e 0x11942f585d9055a 0x75431285d91496) (w 0x16ac217861b03a6 0x14444268a89039e 0x187c2f58a3d03ae 0x187a044c569132e))))) (q (q (q (q (w 0x189404488f114ee 0x15a2044c5eb0bb2 0x2240e9c5eb14a2 0xfac0f288048113) (w 0x119c32541d584e2 0x136c101420188c2 0x97e02b89088407 0xaf2149c189009d)) (q (w 0xa8415283eb8346 0xbc417a837289b3 0x4c4045820289b7 0x1234245863e8117) (w 0x2136159854a8407 0x1c6a4cbc2fd0cb5 0x28f60fa871b88de 0x41a525c3f70911))) (q (q (w 0x248c0834a5180ae 0x140253bc5630022 0xb3c2e84a8980ae 0x1eaa17cc2f905fe) (w 0x174217fc8a10342 0x22242424a8b891a 0x11bc23585c6951b 0x271e4e3855e951f)) (q (w 0x22a63a188a90a4d 0x1d0e3a187790a55 0xd9c4e180ad0a41 0x14ac16185248ef3) (w 0x256e005895a9523 0x97e2de825f0a19 0x199a075c0eb09c9 0x163c14f44e584b6)))) (q (q (q (w 0x2a4e09a824e8b1f 0x192254ac2b30d21 0xa8a54bc5530566 0x232c12947f58fea) (w 0x2a6e48789089533 0xef24e0c0611381 0x29454c4a9d81de 0x95c1294a9f820e)) (q (w 0x2a860dc82db029a 0x19c24e5c17d1395 0x13c4024aa382b6 0xb5c3338a96954b) (w 0x3dc07a85868ccf 0x1c00689d6952f 0x1474245851893af 0x192424785e0954f))) (q (q (w 0x2a4e09c8a929553 0x28823a4c7490c81 0x1174309423b8476 0x139625e84e49557) (w 0x2842556c1810591 0x2214242466b8cd6 0xae01580de955f 0x37e1008a7b0c45)) (q (w 0x26ea100c0b709d5 0x11b44d64a7b881e 0x1924246863c9563 0x265e23789969567) (w 0x184255ac20d0541 0x170a55bc60f081e 0x2ae6547861b08da 0x2c003800d09f1)))))) (q (q (q (q (q (w 0x186c23386369577 0xb0c16c470d8e1a 0x15cc22f856a957b 0x1c00684f2957f) (w 0xeec4cb4ac18016 0x2b0e22b8482932f 0x256a562c4930ba5 0x11a42784ac78342)) (q (w 0x22d4003800b001a 0x15c4234855e9593 0x11a423285c69597 0x2b344d885cc959b) (w 0x2b3e0f6858c9363 0x190a568c0610c1d 0x12543074ad38922 0x1e142f24ad58bae))) (q (q (w 0x158256bc5dd0bc2 0x15ba56cc56d092a 0x8cc225495d92ba 0x2b7624785de95b7) (w 0x179a56fc0ef0f9d 0x183a570c495091a 0x18f233bc5d70cee 0x15d2571c5e10302)) (q (w 0x146a572c56d091a 0x5240f94ae795be 0x1842b04ae9828e 0x23cc2f04aeb8bae) (w 0x18440e8850e91e7 0x2ac6558855e95db 0x145c2b7891b0f9d 0x124c247864c95df)))) (q (q (q (w 0x179c24585e295e3 0x118430a4af395e2 0x142c077850095eb 0x176257bc91b03a2) (w 0xae451a4a47948e 0x149c2368532946b 0x2bee528851095f3 0x79c0f58267119d)) (q (w 0x14ea57ec2ed05d6 0x1b0a57fc4610156 0x24640814b018a82 0x182c52388b09607) (w 0x2c1e48a8610960b 0x12ca584c0611399 0x15c2854b0b81be 0x2942587c107161b))) (q (q (w 0x24643de4a518156 0x26f45874b118a5a 0x1ef402b84fe9627 0x28e42b44b15820a) (w 0x11842c54b178a22 0xc4e13683129633 0x182a34cc26d0d31 0x254c4934af595ea)) (q (w 0x187c23086469637 0x233c5058b1a963b 0x23b258fc59f082e 0x5840634b21950a) (w 0x2c8e402824f04a2 0x2b72592c1e705cd 0x15c4e64add95c2 0x2ca6216866e964f))))) (q (q (q (q (w 0x32595c90b0add 0x1b3c59183dd101e 0x9c410886711146 0x2cb6216870c9647) (w 0x20443df84070e59 0x31c00485910126 0x19c4423825102b6 0x24545814b2f8422)) (q (w 0x12542f04b03944e 0x257c5054b318c7a 0x2852599c4211146 0x643974b358572) (w 0x80c569864c966f 0x31c2c888cc8407 0x9b4405825102b2 0x2b8456e8642919b))) (q (q (w 0x5641b080c695a7 0x9b44058251089e 0x94c1f0837e9673 0x2cee33f844c87c3) (w 0x10144664b3d86b6 0xe4441a48cd9672 0x99c2c689629673 0x177422f85e4967f)) (q (w 0x51c506880a9683 0x258e1338962941b 0x9c450583dd0785 0x2d0e10882510e5e) (w 0x2d1606080c30275 0x2c6e2cf8b1b119d 0x2d1e22e845f0c6d 0x242a5a4c4650c95)))) (q (q (q (w 0x117428d4b4b88ca 0x254c3224b4d8a32 0x6043214b4f8c92 0x2bc43e04b518bce) (w 0x18e45a5864695e3 0x2d2e2f2864f0c96 0x2bc62f38af10c99 0x2a9613886eb1549)) (q (w 0x18e25a9c41f0405 0x27d25a3cb471692 0xc6c1f149f5840a 0x63436a830b10f2) (w 0xa84151820f048e 0x2d265a7864690f3 0x9c440282051305 0x2d565a384b2969f))) (q (q (w 0x1c425abc2030965 0x191a388c26d028e 0x18525acc64508ba 0x119431a4aab9556) (w 0x184a5aec64516b7 0x2c0a5afc60d08ca 0x5b41744b61814a 0x8725b1c24f100a)) (q (w 0x8764028b390456 0x2a9259cc7c10ae1 0x4d44c94b658e22 0xf64241400d801a) (w 0x289c5238b1696cf 0x2dae3e0864c96d3 0x1f625b6caf30965 0x3825b7cae90466))))))) (q (q (q (q (q (q (w 0x38605f82650452 0x12cc0dc83cd0675 0xaec3ec422983a2 0x20121e6c14502ee) (w 0x8c3854b71844e 0x2dd651384b296e7 0x1eb40f58a750575 0x23b253ac2eb05de)) (q (w 0x1cfa4f5c80513d6 0x2dde322863d08f2 0x2dd25bcc12105d5 0x15c54f4b7b8406) (w 0x27d41ee89da96fb 0x2dfe21382110ce2 0x1f8a5c0cb4716e9 0x122c2cf47e38242))) (q (q (w 0x122c3124b83924e 0x2c9615c8b24970b 0x18725c3cb830965 0x1caa5c4c63308d6) (w 0x144c3068b8b80b6 0x2e2c3054b8d8bba 0x2e3423585d90a22 0x1d1e0a287469717)) (q (w 0x2e3631a846b0c3d 0x120a5c7c1b30865 0x12ca5c8c85b16de 0x50459f4b9395a6) (w 0xc6403f4b3f84da 0x16c30a407b80f6 0x289c403407f8a36 0x194e0d98652900f)))) (q (q (q (w 0x1de2521c46f1485 0xea451b4779846e 0x26be04a89ae8753 0x1f92409c2cf1025) (w 0x9fc0ba47e5828e 0x132e10284ca82eb 0xdaa160c2c11435 0xfcc0ea436b895a)) (q (w 0x96513802483ab 0xaba0c2c12f0309 0x12543dc42af88c6 0x286e16687568f73) (w 0x1392511c1171445 0x2bdc4ae44e5859a 0xb5616182d4946f 0x2452069c13101a5))) (q (q (w 0xb341224131875a 0x2bde138885a922b 0x33a507c147141d 0x5c33c40cf8226) (w 0x2dde22f8b768cf3 0x26da416c48b1059 0xc5444349b78596 0x221e1688b08862b)) (q (w 0x4c22bbc2670aed 0x12343f54b9585a2 0x2dde5598b768fd7 0x18d25cbc041120d) (w 0x25425bbc64716ee 0x6944ad4b9986c6 0x2e7651488289737 0x1fc02d84610a21))))) (q (q (q (q (w 0x118428d407f95ea 0x2c644674af58a22 0x2e7e0e889869633 0x19025d0c61d0c3e) (w 0x2e842308647173e 0x2e86361807f15ea 0xea24cfc1eb133d 0x21b429e4ba380b6)) (q (w 0x1ccc4ac845300ae 0x29442b7486d944e 0x256651385370a2e 0x2e962808a510a3d) (w 0x14ca5bdc0df16f5 0x26b4213851314a2 0x289c4368959103a 0x294429c481d96f6))) (q (q (w 0x20742b8886d8a32 0x1be4310481d944e 0x289c40e89598c4a 0x2944311481d81be) (w 0x289c2b9851b0a76 0x14645938538935b 0x20744d64a518ae2 0x14e437c853c903b)) (q (w 0x2c5a37cca27070a 0x33c053834901d6 0xe1c02b81d115f6 0x15342b485110c3e) (w 0x14bc2c486190bfa 0x289c4d6881d0df2 0x2c9c29e40a781be 0x2dd424585750a3a)))) (q (q (q (w 0x289c52880df144e 0x3ae06f8a2712b2 0xd260858127024a 0x15aa1c3c0d50541) (w 0x258c40246f98ece 0x15843b3c8cd166a 0x2b9424786f50f2e 0x1e5e0d9857516ea)) (q (w 0x142c5178211070d 0x41c1b7805706ae 0xa841708250903b 0x2944de8211119b) (w 0x146c1c284fe92b3 0x41c40e805714a3 0x2c5407480ef12b2 0x4943cb8a27174a))) (q (q (w 0x20760858349024e 0x1d9e21382110ecd 0x25662ee82fd0bad 0x2945b487671685) (w 0x15c51381b3020e 0x42c3cb881d0a22 0x1e5e09281270692 0x15c5138aff020d)) (q (w 0x41c0528b42903b 0x109c02b881d16d2 0x1e5c33786c515ea 0x42c1a48127024a) (w 0x3bc5894349944e 0x2da45138b15174a 0x20762168ba08f2f 0x2d945c883f7169d)))))) (q (q (q (q (q (w 0xd2409382710366 0x27945b7898295eb 0x289c57a8b6c95f7 0x289c2138b5695eb) (w 0x1ddc2b04af595ea 0x2cbc59147778ada 0x1d1c4024aff84e2 0xb2440781f512ba)) (q (w 0x15840c082b10522 0x1e5c2ba853f0ada 0x9c40d983c315a6 0x15d45958560901f) (w 0x42c407841f0f2e 0x1b8c57a8aff024e 0x2572407c1b30692 0x60415882c90842))) (q (q (w 0x15d429f856d0ac2 0x203c2138ad30f2e 0x2bfc09382710216 0x6cc1a486e315ea) (w 0x1e5e4ae8aac8593 0x203e2b484670ae1 0x2a7a436c46710d9 0x187c02b8af583a2)) (q (w 0x1084138886d0a22 0xd2437181270216 0xb24407870d144e 0x21b60e88708901f) (w 0x109c2b684210f2d 0x158423582b10ad6 0x9c42b485750a7e 0x6cc3718aff094e)))) (q (q (q (w 0x176402b8b9e8f2f 0x2bfc5138b12962f 0x150427f4b138366 0x2c8e4c380570a02) (w 0x2c8c29a88390aa1 0x74428a4b139626 0x2c52591c18115c6 0x2bfc5138b13146e)) (q (w 0x2c5c30f4a378366 0x2bfc51b85110c3a 0x2a1c5c54a378366 0x42c5c48423121e) (w 0x28dc2108a2704e2 0x28de0d98aff0216 0x289c235870f1629 0x1e5c51b842716d2))) (q (q (w 0x2bfc16481270216 0x6cc1a486e3101e 0xd264fc87728593 0x2e723b9c9950bb1) (w 0x10e23cbcaf301be 0x26b2407c3b70636 0x146c29d85730226 0x28de0898500935b)) (q (w 0x1482543c0df16e9 0x4342ac47d58faa 0x1f544a98aff8aea 0x254e4d68a27014e) (w 0x26b62b7810d0aa5 0xbb413381e71635 0x167a589c99f05d6 0xa9c15c82b7099e))))) (q (q (q (q (w 0x233a58ac99f1626 0x2bf458bc2b9056e 0xb244a9899f162a 0x44c0534953944e) (w 0x29e2b885390a32 0x2c5615c82b7124d 0x254c053899f1626 0x5d2053ca270592)) (q (w 0x37c5c389538732 0x9bc17582b70572 0x29e51382c9014e 0xeda589c10d0fa5) (w 0x2bcc5434b2b8732 0x99c58d40a7814e 0x4340f780ea950f 0xadc55d89a91276))) (q (q (w 0x21ac54382eb05de 0xb2451380a70d32 0x1f540868a3681d7 0x37c0758b6c9353) (w 0xadc5c340eb944e 0x69c5b68a2701be 0x3ac13782eb05de 0x289c16480a70d32)) (q (w 0x2c00640a781be 0xc4c006c58d000e 0x2bda075c1a7056e 0x2012189c14702ee) (w 0x89c1198a8516ce 0x3ac0d381b30576 0x9c4177831309be 0x120a053c0a70592)))) (q (q (q (w 0x9c4113823303aa 0xc4e16487a883ab 0x84441881a112c5 0x2b0448588288f53) (w 0x2a1e133859f146f 0x1dc24b804b08a9 0x151c15a8119027a 0x175c1a3805b0d1e)) (q (w 0x11ec2ee83e9085a 0x12ac2ef840f0d16 0x17542ed85e50a52 0x17644ca85e10afe) (w 0x1772025c2cb0a16 0x12c213813d8d12 0x17942f385e1132a 0x4f2025c2cb0bb2))) (q (q (w 0x17942f0813d932a 0xd1c1d442b58bb2 0xd261a4853c87d3 0x12cc24786250c9e) (w 0x1a263f8864888ab 0x2e4c21382b508aa 0x2a1c0cd81e70096 0x95c13787a90392)) (q (w 0xc4c16482ed05d6 0x1fc4c3404b814e 0x1b0c30e8b2900ff 0x1fa0cdc66f084e) (w 0x66c2308641085a 0x79c33784270d86 0x99c189804b1632 0xbac17687a90392)))))))))) (q (q (q (w 0x2e72025c0a70592 0x2b4c13381e91632 0x107c59982eb05da 0xb240d983130096) (w 0x2dfc06e404b814e 0x1fc56987e680ff 0x12c0d980a705be 0x2a144f8880481bb)) (q (w 0x66e41482090466 0xad6337899f1039 0x82411989f11509 0x19bc15a8b190627) (w 0x1fc0d382c901ba 0x6cc053804b05be 0xad602d83e881bb 0x115628585dd0bae))) (q (q (w 0x17f23f3c5d90bc2 0x19bc48544db89b6 0x185a40ec4270fe3 0x189428e863b056a) (w 0xb244cf87e7103a 0x1fc06e84270852 0x6cc053804b05be 0x267c3f382cb0d12)) (w 0x12c16f807f0592 0x109c33784290366 0x344c0a701ba 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600839),(5,98967590600843),(6,9187347844052834156712),(7,657604719695413264),(8,95663820357678),(11,516126),(18,869297544836341823),(19,62870636635062723996123271),(21,55616823422429918951276689),(37,614082944138187988806549618735),(39,842273747646120104),(53,932325396946477102),(56,783720353071489158),(61,792721505079378060),(63,614091708850375691821886349486),(68,117660630597718),(69,282270278373146871828672757766),(71,810742502202335366),(79,136127569817955574348880391086603411529738),(80,1859759),(83,73147908162443954744967215),(94,118210788794503),(103,1906766880251053822287523365396494),(105,2028404386284037923462673126735878),(106,16645005501),(107,16174817343),(108,12885680192),(110,41210936227057891499094586021701730351),(111,136355683942519),(112,7969961814929762943129),(114,6825871803763126665248),(115,972878685320454292),(117,9187347847351838892209),(124,12483518599),(149,80273610948643),(152,2914864812663677116438),(153,194621209395299),(154,91819019944070),(155,94018043199622),(156,98416089710726),(157,124804368777350),(158,337598327063354330828257920703910776356920),(159,92918531571846),(160,95117554827398),(161,99515601338502),(165,106994436554917855330123818),(170,10847144912192706764806),(177,75264192600716640591208622),(178,69520355895311878990446726),(179,55012618834602977764950150),(186,118760209195161),(189,968375087236792467),(191,2170465435547780508135207559380998),(193,584364524956096389544552915088),(194,247606446115881703097323814922),(195,10994736881380184383498),(204,1053937981860438154),(205,4929093531244045624916876534808634),(207,100067302817846),(215,819738705199775883),(216,869297544769167533),(233,117660629778465),(234,75264524470952838343073969),(251,562982392705753130),(256,6752197464743073595422),(257,16242262139),(267,8966135551548611543186),(268,1089973376620331187),(269,1089971177462849682),(270,338961451265613784708987174155915099439250),(276,174244844882623542533749724119440925270030),(282,1085473625686335657),(285,35968457975834282608156703),(287,465521978325794411181884497958),(303,475423986523432632772171399199),(304,9150675030637351862389),(306,968375087236792473),(323,75264635255000071962632344),(328,549472143847866410),(329,6899906540717217243304),(330,117660227911766),(340,576523981135003707),(343,4464503913093844484121),(346,4169428079254035619857),(351,3210012722241076453390),(352,4722659249834464370713),(355,4280162597888548659282),(356,64684652616842363819245615),(357,516155),(362,4722659249834531618863),(366,8523238036351483216022),(380,1491007),(383,869297544769151130),(385,936862535503691911),(388,972895730904776839),(393,1094501715729113269),(394,16712089809),(404,1486246156249423882),(411,9187568538577389682848),(418,562985691509030944),(420,41210733199913694088536329153061511224),(428,1522279351851835410),(437,4390716941745265041422),(449,9187564044322335940742),(451,1117027410313101466),(462,136904768422041),(468,463918595744325646),(478,391843406298734618),(479,12416393279),(481,15705358563),(482,16242229475),(483,16242262243),(484,7121271975400516739232),(486,75264229323046009722798249),(489,468430990793433135),(496,8523364151434767949974),(500,4169428079254035374094),(501,105565801316523),(513,4501487493026295537711),(516,8670992143371883397274),(521,932325396946477086),(522,72542670448848202592682128),(523,124806650757288),(524,599200460216069144127537299506),(526,8855495625549374898315),(543,4464634545523806363673),(554,569514684613822455750634979375),(572,1090003059340124272),(590,4722929499900859998268),(608,117570471175457090184601610),(609,4501523527323087593514),(610,14315123789751604543522),(611,14942159955973048975366),(612,133605831139445),(613,8966135536155247419546),(614,3187043),(615,68727597850684),(616,783705505234690097),(618,3318099),(620,864793944873386138),(621,963835197752107030),(622,80273610948709),(623,1121502422705299616),(624,3318105),(625,453122928829822459365372059690),(626,4464621008333423632416),(627,7121289990348647784615),(629,80273610948638),(630,12507189738243388162054),(631,1035908187906162790),(632,1089951383434608754),(633,1080944184179867760),(635,282281160218219458583758716934),(636,80273610948636),(637,1116972981198831736),(638,1053922586415644778),(642,4612167936026263920666),(657,684627416971264024),(672,391845605254864921),(685,837771247530205330),(699,7121285486199667286183),(700,783706608773414958),(702,75263602093183217221714028),(704,837749804301860922),(706,3793191917080561589023876497850390),(707,927821796849270862),(709,963869287847886934),(710,98968060395688),(711,8633923006042299809964),(712,1035943925054292115),(713,1053958323832209555),(715,16712081568),(717,1094503914618151051),(719,98967590600828),(721,1094493471136735379),(808,133605160050886),(809,1080969473349263407),(810,64878166204483),(811,544997684231815238),(812,2287612463763440263185),(813,4353895526037841174575),(814,101167351849095),(815,3468280637427441385486),(816,4722915988551550877758),(817,55617340012309531570528354),(818,3800308532600855978026),(819,72540271836128684525608992),(820,1080925487582650427),(821,55617339760076063580045335),(822,12886392895),(823,136354878636151),(824,1094477526137757862),(825,136353804632183),(826,136354878374007),(827,579418204927808232334257676302),(828,6862670706971515273230),(829,6862972480582209224718),(830,1094477525801844870),(831,16645005497),(832,4169256928722152669222),(833,14430118038),(834,819740354534367366),(835,544997684231585830),(836,41210936177533942698164490752567787567),(837,4612231016111619637304),(838,28412044404924499361996814),(839,68727060914236),(840,4722659249833994616863),(841,105558351282222),(842,963850593868234838),(843,4722659249834732945440),(844,1085473625350676640),(845,16175005856),(846,133605160050823),(847,80273610948732),(848,864771402066083904),(849,869296995013394592),(850,14362312799),(851,14362984543),(852,3948031106177258872846),(853,136353804157047),(854,1117005969500332110),(855,102816283967627),(856,117659958960158),(857,819735405792378934),(858,16711819448),(859,9150548936445525671993),(860,9187573042176412975271),(861,129206710657163),(862,7121294495598213537916),(863,133605160050895),(864,869293696008290350),(865,1117010367815278650),(866,136353804115998),(867,136347428249630),(868,136351656632350),(869,9150675058121249792105),(870,103366643761291),(871,869297544769192109),(872,846779546229497995),(873,118761685434515),(874,824241204979908742),(875,1117025761380720704),(876,1089988770453708864),(877,1085473625686343855),(878,8658034718),(879,136352327803005),(880,9187528005075795230806),(881,136902151168153),(882,131951596937240),(883,7969862735736417230984),(884,102266259095598),(885,9187564022332975931565),(886,117659421892654),(887,12483674175),(888,529900599445647248913774854158),(889,113261375381550),(890,100617327435806),(891,4362575931),(892,1035941169831927838),(893,16309215392),(894,128649974521917),(895,12886327359),(896,136353267253343),(897,136353804124255),(898,64684615430580104554086422),(899,1089999759597133854),(900,216198623187427342),(901,1035923583082487942),(902,133056343752823),(903,126456320278555),(904,9187568552321285021865),(905,869297544702107818),(906,842274297670189203),(907,72540161407894961613635614),(908,4611978786491785805853),(909,391843957598208031),(910,16712007864),(911,4280162597888548397106),(912,4722929499901061374059),(913,1121515614361501830),(914,103916332589228),(915,102816753819802),(916,292188609688972200265315115030),(917,3947882487389488463886),(918,73450877460088965743984778),(919,1094477526070509718),(920,16616688737389691836617105506075492358),(921,136347294523422),(922,9150639008432972570679),(923,38690238206454624839532573),(924,4868357717036257187313826014961678),(925,9039481125597648617532),(926,37783433413511580656222258),(927,36876591452328371157786674),(928,463043377573878745003681316896),(929,1116998270905163831),(930,7121280983149728628908),(931,8892199940523017273513),(932,9150639005139001606187),(933,1085473625417711761),(934,35667111987164711735386134),(935,38690090871222504912248857),(936,3800308532600788828174),(937,4722929499901060931613),(938,869298094524981419),(939,3800308532600855977998),(940,38688024583653332080656413),(941,864757652734271518),(942,4169243409676597600270),(943,118211057508499),(944,4353683833214512390169),(945,1974335),(946,7785075503138874343474),(947,601709891380672934157378502808),(948,35666521691354353029759001),(949,14497210528),(950,8633918497494601515146),(951,8006823773480200315020),(952,4353683833214512390166),(953,9150548933144977547322),(954,869298093920878737),(955,70729022915500795003977758),(956,83568722632727),(957,1121515066820534441),(958,14430101654),(959,133605092835482),(960,118211594166422),(961,864759852227338299),(962,38690090871222506590363704),(963,936862535503896711),(964,4280162591290069311543),(965,14430126230),(966,968389382498336903),(967,37783433413511580656353362),(968,1116998273120706712),(969,7084387452663326171179),(970,136905439903960),(971,5030636809369022738112552497053790),(972,6825826766117115674646),(973,69519986937908557633470598),(974,8486326530506415587462),(975,106115020226720),(976,8855306449626147848336),(977,4169243409676329164814),(978,529881862313000388621442007054),(979,1094477526070542490),(980,73449364831580720949813425),(981,869297544030929050),(982,106115221528736),(983,15638134944),(984,134703060852908),(985,133605160050838),(986,4722659249284238778385),(987,4538191809097435963421),(988,481918149437308975),(989,103915862581386),(990,3210012709596625584153),(991,1094498968359362743),(992,4722915988552356184126),(993,127005270589486),(994,136903627784342),(995,4464404833902378024992),(996,4501537040869876047934),(997,563012083009732682),(998,134702725243050),(999,2914864804417272758289),(1000,28412044422938897871511574),(1001,3468253615829677219862),(1002,83572547657752),(1003,1099011914909311159),(1004,1121502422705299632),(1005,69520060747404500412448832),(1006,28412671625748202878320657),(1007,8929061901822569136274),(1008,8966176068551893532811),(1009,869295894494912657),(1010,1121529363625943209),(1012,1035925232752582790),(1013,4612231017211802509372),(1014,1121502422705234089),(1015,5718882510104550432793),(1016,74961887282219962543620155),(1017,1090000867967975594),(1018,465521978325686324789216796686),(1019,4722911480553876947000),(1020,1022381993579307078),(1021,106115221553305),(1022,118761685926023),(1023,106115490029721),(1024,851282596369686674),(1025,9150688568924762947758),(1026,8486331036855090659496),(1027,133602676686911),(1028,1040450275608289415),(1029,869295345343209638),(1030,950360688727310483),(1031,1085497266528452768),(1032,1094477525197996179),(1033,3468235600881277681689),(1034,9150548930945954291766),(1035,1121502421899804825),(1036,136355751149778),(1037,1121523315305160857),(1039,115462278439051),(1040,4353900032388126924879),(1041,106114684625049),(1042,316949224417054773988259717145),(1043,95668317397055),(1044,837768498281513018),(1045,106115221553213),(1046,4612217506412920291390),(1047,4464404833902377828377),(1048,1094478076094898346),(1049,4722659247085215547417),(1050,1121530462130938039),(1051,4612217506411644985406),(1052,28412966760142583349092377),(1053,136905439977688),(1054,28412044296836458702094353),(1055,810743601982406702),(1056,3210012709046735552537),(1057,3210026236888182112281),(1058,136903627784376),(1059,1094477526137757831),(1060,828762948696940713),(1061,4280162597888548659250),(1062,927810247950082109),(1063,1094493471136931987),(1064,6899911046515666509959),(1065,1121523865061171369),(1066,4464643538428000198681),(1067,4722929499901060980765),(1068,1058452027854921882),(1069,1121529363692978356),(1070,4612231017211802476632),(1071,1121523863249158325),(1072,28412671490639663965847569),(1073,4722884455657577889854),(1074,102816485294234),(1075,38690238463189494776291388),(1076,896318591233826874),(1077,1085473625619144864),(1078,4169175850733646520334),(1079,37783396492999086156800060),(1080,972895730301067417),(1081,133605092581515),(1082,563016481593237611),(1083,842273746773524627),(1084,38386042735230914413764196837581078678),(1085,1089975025887764626),(1086,8929066404872709161106),(1087,118761685434503),(1088,1121523865061171353),(1089,8929070911221921120426),(1090,134702725259443),(1091,3210089279036695240729),(1092,16443654333),(1093,1121523865061089449),(1094,9187451429043555442858),(1095,842270998262898835),(1096,128107601912018),(1097,117657945497624),(1098,133605830877331),(1099,9039481125597648658539),(1100,75264192533108764003221612),(1101,1094478076094898330),(1102,10201325592),(1103,116009685147786),(1104,869297544769175725),(1105,73450729886136926427529384),(1106,846779546028163211),(1107,118210788794518),(1108,1116992773347090489),(1109,1058448728716075162),(1110,837769594638655542),(1111,396364601467789343),(1112,28412671625756449282711578),(1113,38689795484596856615723040),(1114,819754099772031030),(1115,1094478076094881962),(1116,1094478076094660755),(1117,8597119583838905966732),(1118,73450582312183234219262006),(1119,1121529913046163637),(1120,7121294495598012334134),(1121,113259898986520),(1122,127005807689782),(1123,4722929494952654626845),(1124,102816283967635),(1125,752135225852944398),(1126,58337570702946024201339030),(1127,1116991675178483832),(1128,972895730300936330),(1129,427868356033691662),(1130,105565801308332),(1131,105565801308337),(1132,98416425255046),(1133,8966135548799832473746),(1134,14429634707),(1135,133605831139506),(1136,133605831139509),(1137,8929066404873044705419),(1138,1040432681274695830),(1139,6161892629038070423602),(1140,427872754617073686),(1141,73147133372170714242826386),(1142,8929061902373466046630),(1143,599232499111764944048062873734),(1144,16174989407),(1145,8855274904080005603375),(1146,616559428347343403031527784508),(1147,4169256924873861890073),(1148,4353900032386247614511),(1149,1085473625619234989),(1150,15638126742),(1151,2914864813214439620625),(1152,16108069053),(1153,127008023134358),(1154,508942495175229454),(1155,8929188013058905227403),(1156,391843406298734606),(1157,563014832191422523),(1158,79170139185167),(1159,113259361722383),(1160,113261375111214),(1161,846779546565165203),(1162,4353679326865904680982),(1163,968374537145409671),(1164,113262180548635),(1165,131953878499355),(1166,131950053392449),(1167,134156727894231),(1168,1080994215247560858),(1169,927847080649941007),(1170,6862729262563502506008),(1171,1089970077414260850),(1172,7121276479000144109688),(1173,73147133340642768407642226),(1174,7121253958802984001682),(1175,98967590600734),(1176,1094498966681591986),(1177,544999333566079032),(1178,8486466149785069477952),(1179,864790096045736000),(1180,58035339234529919429312576),(1181,810742502202212376),(1182,105564861235264),(1183,1117026313418776754),(1184,105564861186112),(1185,102816753819818),(1186,37783396492999085888364600),(1187,833262149740863630),(1188,134156727500975),(1189,1053941280395296874),(1190,136903627686038),(1191,133605092409491),(1192,1053957775351300234),(1193,12953395353),(1194,73146948904731627220058258),(1195,58337607596431973335433262),(1196,8486430117690052501562),(1197,98967590625448),(1198,1080943078694838302),(1199,1974499),(1200,963870387493060671),(1201,8965986916268032540844),(1202,7600878270131204579382),(1203,869297544769216672),(1204,6494042137350181625991),(1205,8634004052691838460042),(1206,869297544567799968),(1207,927840490828922958),(1208,1121502421899878560),(1209,963836846683701273),(1210,1053911039865626654),(1211,7969961829223346929810),(1212,15772155967),(1213,15503015966),(1214,7114375198),(1215,136905574129848),(1216,16712106168),(1217,136905439510708),(1218,549472143847800858),(1219,481917598943272974),(1220,216198623187427345),(1221,517971138665267270),(1222,68723839311902),(1223,12483256350),(1224,9187347846252058771629),(1225,1121502422369714342),(1226,9150422813659485626426),(1227,34760565381070958293868591),(1228,1089988765688963158),(1229,16174547097),(1230,1121523865061171383),(1231,869295344739156113),(1232,134704335896755),(1233,752166015937077318),(1234,1103483076057931942),(1235,75263602232830543892242582),(1236,83572547657759),(1237,128655343706227),(1238,131948911796249),(1239,103366643605651),(1240,133056343490679),(1241,129200737411102),(1242,963853886832238615),(1243,517946396499173398),(1244,136902151209113),(1245,563017031416160364),(1246,963872585039691799),(1247,8892199938323725557814),(1248,232756605958250883965906051101),(1249,963870386016215063),(1250,4612167936026263937053),(1251,927841582420713487),(1252,563017031415767100),(1253,770151273629868046),(1254,3210012709596625575950),(1255,26297051306314062910111761),(1256,508942495779250208),(1257,544983389170819097),(1258,4612217505313006010430),(1259,810742502202146832),(1260,1117027410715844795),(1261,1117026313418735794),(1262,563017031415767069),(1263,6862738298350529363997),(1264,6825858292964244324381),(1265,869298094457921712),(1266,136905573802167),(1267,563016481592795165),(1268,7121276478999942758446),(1269,599232499111769452597506064552),(1270,1035941172315086919),(1271,1035926881885814886),(1272,1099011915244781735),(1273,8560262133286209257536),(1274,8633945524040772264110),(1275,3800425643785434161174),(1276,1117019159747502185),(1277,106113676853264),(1278,8633724777281158995983),(1279,963853893275631759),(1280,869291496716894349),(1281,16309215382),(1282,16309362903),(1283,16309215441),(1284,355825057190371342),(1285,9150679559526753444023),(1286,74962366987675259633025193),(1287,74962366987671961165291689),(1288,549472143847866394),(1289,38689795484596856615796783),(1290,8966176069101918019757),(1291,299617156619161784526542594073),(1292,38688024583653881836462105),(1293,463901001410535438),(1294,1121523315305357481),(1295,1121498024188764299),(1296,355810761995763743),(1297,3468280645673778593809),(1298,532543),(1299,516143),(1300,576527830432333883),(1301,133055269232695),(1302,8965986917367544127627),(1303,1099011913835569335),(1304,972895731106341011),(1305,124806113878154),(1306,869297544030847121),(1307,594267440549197190246916079710),(1308,28412044368895702343041041),(1309,963817602411536399),(1310,806192165813674015),(1311,4929088578576529788140241241473072),(1312,833228057832972320),(1313,1058470721364090935),(1314,1121530463808970936),(1315,963872580610285595),(1316,576529479699775547),(1317,136903694680233),(1318,136903090774161),(1319,792729753094307879),(1320,9150269686874108518416),(1321,64684652625860011387723862),(1322,1121529912375124149),(1323,563012083009413149),(1324,14496825489),(1325,828750302635278484),(1326,851279846114009238),(1327,3468253628474060939289),(1328,4612194960923368480800),(1329,833234654902837280),(1330,127007955222614),(1331,118761215697041),(1332,72846488431829688939323532),(1333,4501523500931586908202),(1334,16711811232),(1335,963870386016665623),(1336,1089998668676251814),(1337,9150679559526484951190),(1338,4929195044442961001909861720785041),(1339,510089331044808486663254966294),(1340,136905439510707),(1341,563017031416160363),(1342,64684283546847403920375894),(1343,576525630670880827),(1344,136904701304985),(1345,64680704545181797533999146),(1346,103916131229862),(1348,648544186945208335),(1349,100063813394486),(1350,1121529362619277496),(1351,126456051982423),(1352,864786796167815192),(1353,828762946549137542),(1354,38690238206446927184388125),(1355,927844337978490958),(1356,55617339886177951920021518),(1357,62264992764290038153609247),(1358,3209999211442194341917),(1359,3732416481538330180594455690862606),(1360,3712052378168065885312100885331982),(1361,8966158054153451397289),(1362,616566985831122729758635704488),(1363,133050571644944),(1364,131953878589552),(1365,1117025762320244814),(1366,455617247314754782582188408879),(1367,9187451429043555459251),(1368,129204831051806),(1369,131957099815024),(1370,1094478076094881946),(1371,8855491110951476633678),(1372,126458199982199),(1373,98967590600732),(1374,4722659249833994739744),(1375,136354877857822),(1376,1080962878159519856),(1377,1121529913448792245),(1378,864793391291850816),(1379,98967926169768),(1380,8929043885775195013239),(1381,133053121749022),(1382,126456051982451),(1383,8892199937224146821292),(1384,8634004026296579121167),(1385,15704998011),(1386,1053955574985613390),(1387,5030631862444568640833098671931448),(1388,128655343706142),(1389,1094498966950027442),(1390,128655343722619),(1391,23878572599384038466363409),(1392,12483256427),(1393,8855491099955487432747),(1394,15704481822),(1395,5030394144707617907916225254776861),(1396,1080963428250927248),(1397,927843781712404495),(1398,8855364976073895190575),(1399,72542412014253094730186784),(1400,73146874852009415168213054),(1401,16241868923),(1402,30575955863813394255339982562978308110),(1403,9187568547373482696884),(1404,1035927980054863896),(1405,616567288431512513240852971664),(1406,74960522106096806716907640),(1407,8321769497),(1408,614082943879622770617259106329),(1409,62266542322313028094386198),(1410,4340945742696162034707740202631199),(1411,4868288370025977694765090603261974),(1412,26297051441430848226975769),(1413,74962330004079381444280382),(1414,6862837345655286128655),(1415,3772884741422569306816904335450134),(1416,510087516844390807975462436895),(1417,3468253615279787155478),(1418,8929093430319905046642),(1419,9150454359204419666040),(1420,9150548929847785488503),(1421,74962329850981186456502334),(1422,1117024663345487984),(1423,5030500627199878473611809819181118),(1424,8929075414271926919334),(1425,594281947880267333963476230187),(1426,7121285486748886106257),(1427,26296424184570101287297041),(1429,13959954585),(1430,133055269953655),(1432,1080992565912625264),(1433,74962367019197158489702568),(1434,8966176071850697089197),(1435,8965959893569615552647),(1436,73144735002673616016359454),(1437,1117026312345034930),(1438,1117026312680579250),(1439,73449364818067720426832006),(1440,1117019163908300858),(1441,8966171568251069718678),(1442,1022435325195247754),(1443,136355684073591),(1444,9150675063618673557566),(1445,74962330121229051144110174),(1446,1117025758159495184),(1447,616567288062577633415929381032),(1448,1053944575707963435),(1449,16242319483),(1450,74962330076136975482208318),(1451,8929278044364891471934),(1452,1117025764601946224),(1453,1080990362393010288),(1454,1090003066655006832),(1455,1089997567486255182),(1456,62266542579044046384398367),(1457,69520355917831526730317998),(1461,73144735011681366839115838),(1462,8929061871582777688126),(1463,616568195125877223662843969680),(1464,69520208325863988654358696),(1465,1035937327380496551),(1466,576527830432333871),(1467,74962330121231253120090162),(1468,869298094524801169),(1470,3732416481538330180594455690862609),(1471,614091710252355264670911094958),(1472,74962330076136975482208303),(1473,1089970077414260859),(1474,117655999504470),(1478,1080990368768385136),(1479,1080992568866095151),(1481,8633913966403424862270),(1482,355810211233259542),(1483,8929188004809816531083),(1484,73148646126795141430788234),(1485,130304208887976),(1487,4169446078257234583566),(1489,3800421136337515962385)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573632,get4 s2573632 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573632 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2014104c2090b19 0x69c06e84270d12 0x12c05381b305be 0x1a2615c896281bb) (w 0x43408347e78422 0x289c4de856115d6 0x95c34585dd085a 0x14a42f085e70bca)) (q (w 0x151c13785d9132a 0xb2406e82ef0fce 0x2b4c51480a70096 0xb2406e82ef0fce) (w 0x15ca40ec0a70096 0x118429d85571602 0x1b140868b0488c3 0x9bc297854d085a))) (q (q (w 0x2074230866f095e 0x37417787e704de 0x1186053804b0592 0x19bc2ec813d0bc9) (w 0x1dbe3b783b6827b 0x19bc3f883490c49 0xd24485864e8693 0x1f9c1378257027a)) (q (w 0x12c16480dd05de 0x29c23084270cde 0x192452485e0827b 0x1184213866f027a) (w 0xb2406e82ef0fce 0x66a06ec04b014e 0x2ccc02582ef034e 0x29c06e82c90d32)))) (q (q (q (w 0xd44407413d8366 0x99c16f8829035a 0x1a64599804b027a 0x6cc05380dd0592) (w 0x4f61658b928097 0x107c09e84210cdd 0x37416486991666 0x12e02581b3014e)) (q (w 0x1c7c01083e30b5d 0x209c10781f5018e 0x16c4229824f04a6 0x16d400886e90b6e) (w 0x774360816d02ee 0x29e1e3826d028e 0x16dc2d8886f0b71 0x3762da85b30022))) (q (q (w 0x2540e3865d018d 0x55c1278253052e 0x51c41182bb01ba 0x29c17482a7028a) (w 0x130a053c26d0096 0x187c30e861b081e 0x4f610186250c42 0x109c292843f0b5d)) (q (w 0x16dc2d58453104e 0x1b042da85b30022 0x29c0a3804b03ba 0x149422988248337) (w 0x16dc2dc85ab0b5e 0x208c21585b50b66 0x66c05380df0096 0x4e2053c0a7084e))))) (q (q (q (q (w 0xaa42f2419b841e 0xd265798b0a8593 0x149421fc453087d 0x16dc2dc85ab0b5e) (w 0xa7a230c5b50b66 0x6c4261c04f037e 0x12c230802505d2 0x80c05380df0966)) (q (w 0x10fc2ee47f1824a 0x17642f385e30bc2 0x80c514843f8a52 0x17744ca885c901f) (w 0x17642f385e30bc2 0x37c407481d8596 0x15cc41c8556904b 0x2094311853b0bca))) (q (q (w 0x1fc6092810b0fe2 0x3a421489cf0b51 0x14940f980ab10b2 0xba421585ab0a0e) (w 0x10ac0088025002e 0x10fe21f85e4904b 0x10fc06f82cb16d9 0x12c3f88825087f)) (q (w 0x49c09280a70216 0x16a407488608fe3 0x7cc0d0842d0f56 0x9417480ab0a0e) (w 0x1494374855d0022 0x49c3f8842f0b56 0x29c085804b024a 0x167c4338ac08fe3)))) (q (q (q (w 0xadc15c894b04c2 0x203c412c203054e 0x1f4c2f2480f81be 0x14ec2b980ab162e) (w 0x203e40786230aae 0xadc15c842b107d 0x20fa407c80f087e 0x218637482b70572)) (q (w 0x1fc4092880f085e 0x29e085804b014e 0x27323f8c4250dd1 0x14f430b899580b2) (w 0x273e31285750a3a 0x29c06b84250021 0x10ac41240a78096 0x7741338796904b))) (q (q (w 0x12c230479783b2 0x162c1c2868a88c3 0x1f6c360893b1582 0xbac12b82671252) (w 0x20940ec81dd05a6 0x29c025846103ba 0x16dc43a85b888c3 0x10bc2d885b50b66)) (q (w 0x11860258461084e 0xbac025895310c1 0x252a3edc0a704de 0x2e0c153842b10ce) (w 0x69c15b81dd1582 0x1f6c0ee826184c2 0xbac0d382b70d82 0x29c025846104de)))))) (q (q (q (q (q (w 0x9b441289e888c3 0x118417682ef0572 0x15aa230c0a70096 0xd223edc54f021a) (w 0x12c374842f103a 0x464407434988c2 0xd242ab853b0a36 0x1e5c17581e303ba)) (q (w 0x12c23086e9085e 0x21742f04349814e 0x2bcc51485e70bc6 0x1c3c165883c8f2f) (w 0x153c28985dd0ad6 0x29407383810f2e 0x78c15d823114ba 0x37c13782eb03b2))) (q (q (w 0x12c23086e9085e 0x1f42073c0a70692 0x155c0528573021e 0x233c28d82cb14ba) (w 0x9bc17580e7124a 0x78c0ec83490196 0x29c169823703ba 0x39e02584610dd2)) (q (w 0xbbc1378461087d 0x1ba421780a701ce 0x255a073c04b08c2 0x8c634c842510c2) (w 0x39c118886b0fe1 0x2012053c04b014e 0x1d9c0128a0f16fe 0xbb2073c211104e)))) (q (q (q (w 0xbba118c2eb0f52 0x39c11887e700fe 0x15dc338407f8022 0x28450580e793b6) (w 0x2b4a03fc21100fe 0x20e42b542318856 0x186c2ee85330a9e 0x10fe21885d68693)) (q (w 0x1dcc4de837105fa 0x19bc16585d90bba 0x29c025807f0dd2 0x1fc37482310966) (w 0x1186053866f0096 0x1fc374842f024a 0xbba3b3c0a70096 0x1b021e4c26f0792))) (q (q (w 0xf242304773946e 0x1fc3748767085e 0x2e02025c0a70096 0x7d4331407f8406) (w 0xf9c22983bb0e3e 0x16bc2da85b1014f 0x16cc00885b70b72 0xf265a382e500fe)) (q (w 0x612230c9ad0a6d 0x11dc0b580370446 0xf441fe83ff0932 0xf9c20783bb08a6) (w 0x16e42d785b50b62 0x2d1c2d985ad0b6e 0xde145807f0406 0x11ea06ec82b01b9))))) (q (q (q (q (w 0x33c0838079019a 0x1b2c30980cd868e 0x2d1c29c85710a32 0x14740668616819f) (w 0x122c29e89f90aea 0x1922066cb47019e 0x61632280cf8916 0x192c1e8c48b0c9d)) (q (w 0x2dd40c280cd819a 0x42c5138127121e 0xdc21483fd968e 0x44c00745ad8392) (w 0x1bd406187d5083a 0x94c0668297041e 0x267c0b6890f049e 0xadc5c081851706))) (q (q (w 0x16b417587ad144e 0xdc21483c50392 0x744553400f8096 0x49c25981850b5b) (w 0x3c1778a2707fa 0x3e01b8429168e 0x6a442c83a30815 0xf145c08b830342)) (q (w 0x3c1368267006e 0x6142d680cc8353 0x42c093890f1702 0xae458f40cd944e) (w 0x6a451380cd05da 0x10a4007826704da 0x34423a400f806e 0x1e61a3807908ee)))) (q (q (q (w 0x72417482a7099d 0x49c283805900f2 0x33622983e70216 0x434283805900f1) (w 0x7244308543133e 0x157406682ef05d6 0x16d422985b307ce 0x16bc2d480250b72)) (q (w 0x3c00885b70a4a 0x3e5a380370852 0x8441e189f513b5 0x18d40e88512806f) (w 0x5ec2cd8134819b 0x2cd44b188470ce2 0x12c0078211006e 0xb8c0ee84c2801f))) (q (q (w 0x1e2068c00f0362 0x133c31f407987ce 0x207a0c2c2a70d1e 0x71c02081a98eca) (w 0x7d414b80c311b2 0xeec0ab824f04a6 0x190c31d859f07fb 0x80c5a381850c9a)) (q (w 0x93c0fa8b76830b 0x6160c28ac102ae 0x18e458b83fd0c81 0xba415b81850c96) (w 0x80c5a3804b01a2 0x1b02068c00f0362 0xbbc15b81dd04c2 0x6cc0d880d105d6))))))) (q (q (q (q (q (q (w 0x80c2598025001e 0x84407340d1968e 0x10ac1e180d11416 0x1fc06e400f801e) (w 0xf241c780e080ff 0x9bc132821100fe 0x13a03fc04b001e 0x1fc068c1b102ae)) (q (w 0x9bc13280bf04a6 0x229a03fc04b001e 0x94c0b6870b0046 0x10ac3fd826f017e) (w 0x12c007826f00fe 0x23b40b689ea801f 0x7740d9877280ff 0x29c2ee40dd83b2))) (q (q (w 0x179c2f185e10bbe 0x2d1c56984b30596 0xb2431c40a7801e 0x29e00780a70c96) (w 0x178c2f089450bb9 0x2b4c25982cb0bce 0x29c12b8b47001e 0x1262053c00f1696)) (q (w 0xba415380e18992 0x29c56983c301ba 0xb2c2f385df081e 0x2384025800f0dde) (w 0x12cc02580a70786 0x382073c00f15a6 0x6162a780e18562 0xf0c207845f0bba)))) (q (q (q (w 0x2c4a130c45f0c66 0x98431d42c98cd6 0x2b4c02580e708be 0x372073c0a7001e) (w 0x18d422f83c311c2 0x2ab4158855281bb 0x19240e480dd0dd2 0x37656985e10c7a)) (q (w 0x14dc2b7891b0591 0x9862f08553024a 0x37417782e9054e 0x3c569804b01ce) (w 0x132423b40dd814e 0xf0c02583e704ae 0x177206ec0dd014e 0x3c56980dd1452))) (q (q (w 0x18cc207818481bb 0x37422f863b0bba 0x3c56983c30096 0x117c51440dd814e) (w 0x2b4c06e86350bc2 0x3842ab40dd801e 0x103c2f28ad30096 0x38632786470c82)) (q (w 0x39e4c380570ae5 0xf0c05380dd01c1 0x23cc5be40a7801e 0x142c2b086e90dde) (w 0x42c093842b01bb 0x2012070c00f014e 0x5b415d82270856 0xbac1778b21034e))))) (q (q (q (q (w 0x38600780a701c2 0x384165800f16d9 0x49c06e40e1968e 0x1e8415d40dd8216) (w 0x10ac1758a750f5a 0x1c3c458860c830b 0xb26085845f1366 0x242c2a982b104c1)) (q (w 0x61406e848f0592 0x10ac21486e90dde 0x376053800f01c2 0x3862f382cb15e1) (w 0x185c08589c10ae9 0x10ac21481850dd2 0x179c2ac82cb01c2 0x376053800f01ba))) (q (q (w 0x95c2f1845315ad 0x3c5798a29168e 0x185a070c0dd168e 0xaa432641858852) (w 0x3c070863b0bce 0x2cec124878a81c3 0x38402580dd06b6 0x42c0938aee81bb)) (q (w 0x49c573857281c3 0x2d52130c2cb0216 0x3c2f2848f0596 0x1852164c0dd0c9e) (w 0x17942ab86fb04c2 0x29c164804b0852 0x15b2007c0dd001e 0x243c08380a793aa)))) (q (q (q (w 0x1174083857081bb 0xb7206ec90f01ba 0x58436a80f705fe 0x294128820f04a6) (w 0x42c513812701ba 0x9860078427085a 0x9842d888750b69 0x1472130c00f084e)) (q (w 0x15d4513890d15ea 0x98430b85b9024e 0x986007842d0216 0x15c443c80e90f9d) (w 0x11745a68aab124e 0x49c06e80a516ae 0xf1c216810b144e 0x376170826d04ce))) (q (q (w 0x2daa012c0250021 0x9840128a2701ba 0x12c00784270406 0x11040fa88cc81bb) (w 0x1f3c074878106ae 0x15bc28b8b07014a 0x18442d98127144e 0x3743228b5908f2)) (q (w 0x109c21682030216 0x3c217804b001e 0x18fc5cf85e281bb 0x243c5b6845d169a) (w 0x49c2138261885a 0x37400786e90dde 0x145a164c00f085e 0x49c48d856f1472)))))) (q (q (q (q (q (w 0x1784165810b0dd2 0x3c06e82c9085e 0x105c5168b3e81bb 0x2dfc06180c113b6) (w 0x10bc5a18a0d13ea 0x19e2164c4270422 0xb76487856d12ba 0xb741ad8b6107c1)) (q (w 0x42c0938427085a 0x3c06e82c90dd2 0x74432c42ff8096 0x11241ed837e8793) (w 0xd6c59e867f0492 0x3c06e82ff07c3 0x376007842f0096 0x56c0bb830507c5))) (q (q (w 0x249a17fc2ef082a 0x289c17f899f0f82 0xbac15b82ef034e 0x109c1e3820301ba) (w 0xbfa1fec04b001e 0xbbc175886103d6 0x3c21383c707fa 0x2a7a1fec0dd0096)) (q (w 0x151c2948aeb021a 0x2ab456881b8882f 0x14e408685548883 0x1ddc220841688f3) (w 0x99421386e9085a 0x2c8415d814d044e 0x69c1fe8af30dde 0xbac17782a70392)))) (q (q (q (w 0xff606e800f0096 0x15d42b8845d014d 0x243c3fa40a78ade 0xb7c0f981a1014e) (w 0xbb415c8b1a83e7 0x99c05389a903e6 0x94513826d04de 0x374213842d07fa)) (q (w 0x28d458d40a7801e 0x3740128a27014e 0x961fe826d04ce 0x2ce2053c2611691) (w 0x1844c341f395e6 0x79c4a5896f1052 0xd4c3b742618392 0xbb439284178356))) (q (q (w 0x1ba4136826704c2 0x3c05381f3085a 0x1ba41fe86ef01ba 0x960078427004a) (w 0xbbc0d383130575 0xb24053c3e105d6 0x374007804b004a 0xdf2012c00f085e)) (q (w 0x3ec34740dd860a 0x7441a387cf00ee 0x15cc513890f0a36 0x185408581270aae) (w 0x1f3c07487aa80ef 0x2c5c08982ed0342 0x9bc136853b119e 0x1dc28d82ff04ce))))) (q (q (q (q (w 0x16dc32384270c82 0x267c58b40fb8c2a 0x15cc51380fb15fa 0xf1c320842d00ee) (w 0x1de2db8647084e 0x19042b989c50aad 0x193c03b85e50b6e 0x94007804b084e)) (q (w 0x39e0e880e680ef 0x39c28d8127014d 0x191c21386410bca 0x1dc16480250b6e) (w 0x3c217804b001e 0x2d4c06b8b54801f 0x271431f4025801e 0x9203bc5550bc6))) (q (q (w 0x1d1a012c00f0842 0x2062053c14704da 0x12c20f83c306b6 0x3c2108025001e) (w 0x9633d856c801f 0x159a025c8491009 0x15ac290850300f2 0x243c4ae856f0ae6)) (q (w 0x14fc08c850280f3 0x24ba073c9a90faa 0x79c49d8abb021a 0x2c442b340fb81ce) (w 0x98624985e083e7 0x1842137c1dd05dd 0xb2c07042c98862 0x2c3c2b040e18bc2)))) (q (q (q (w 0x15ac3e9854e85ff 0xf86107817a8627 0x27421fec0c10da5 0x7143e6444184c6) (w 0x252450589db0ce2 0x1cba261c2110142 0x10ca264c2110f36 0x1fca283c32f065a)) (q (w 0x3dc28381971242 0x83c060879c8a0f 0x4ec5058a928a87 0x83c3cd88768abb) (w 0x16be0c986ae8b5b 0x272c15245b18422 0xa8410781368b73 0x2fc53e45e38546))) (q (q (w 0x19e607a84f28cc7 0x10a456c467b81ee 0x1b0606088768cff 0x1b2e0ca820f0549) (w 0x16461098591089d 0x11c369c009120d 0x1bd645285e28dab 0x178e2f186d50545)) (q (w 0x256236ac09d1019 0x113a38fc9ed091e 0x185a04dc0990136 0x2bac0308725891e) (w 0x3045014747931e 0x1d9e1c688088ecb 0x1d9c3b9c42d0d4d 0xe941a587868ecf)))))))) (q (q (q (q (q (q (q (w 0x10a41e1844f04aa 0x128c39b47778ece 0xd2c1a047378962 0xe9400c80210f03) (w 0xf0c10887bf0eee 0x1d9c07c86a70852 0x1cde0e787368ecf 0x187a3bbc53f0ade)) (q (w 0x1ddc1d5854d0e6e 0x1e1e4fa89828eef 0x42c3bb80d904e2 0x1d9c1cb86a50ed6) (w 0x10c421486ed0846 0xdea07cc0f90d4e 0x3e4061838d0742 0x15b41d5861c81f3))) (q (q (w 0x1764282854c8ecf 0x15ba3cbc3ab148e 0x1e5c29f856114ae 0x293457d479b8d4a) (w 0x1ddc06c479d84e2 0x1e6c3b347a18f3a 0x10c437684290846 0x1e84376479b8d4e)) (q (w 0xe5c3b5810b0d4a 0x2d3c06c47a18d4e 0x1a943ca877707ee 0x1cb41cb876b0216) (w 0x10c421484230dda 0xc3cd86a7085a 0xe3443f40f981f2 0x3e607c879b8186)))) (q (q (q (w 0x1a9415884e30d15 0x15ac2b787030952 0xc0a271c95d0302 0x3e41a58819073e) (w 0x1a9c214842d0786 0x1a9415887ea8f53 0x1a9c21487670a7e 0x1c0c2b785710ac2)) (q (w 0x10a409e47c181f2 0xeac2ec81810d4e 0x1d9c37684230f82 0x10b43d486a70852) (w 0xe04345413d8d4e 0x1e5c190856f0ad6 0xfe43b3833f0d4a 0x1c0c1368429085a))) (q (q (w 0x7400a86ed01f2 0x4f4211865d04ae 0x1aa43b340158d4e 0x194c1d585610852) (w 0x1a421180150112 0x1a9c376813d00aa 0x262a00ac6a70862 0x1ccc23a806986d2)) (q (w 0x12b425185710e0e 0xcfe2b5813d87ce 0x15bc38186a7085a 0x3e401b43698756) (w 0x54353842d0862 0x95c0fa8b62806f 0xf9c15384771096 0x186c310861f0fd6))))) (q (q (q (q (w 0xdc1b486a51332 0x12b42518431085a 0x108c3b380f90e06 0xe8439640378d4e) (w 0x5600a80030f7e 0x1c0c1d5833f0add 0xcfe353842301f2 0x1a943f582b30a99)) (q (w 0x5419f86210c3e 0x108c3b380f90e06 0xf0c01b80d90d4e 0xde5058846802b) (w 0x1a9c21684310029 0x21fa00ac6a70852 0xeb430640f98716 0x30c07c433f8ad6))) (q (q (w 0xeb43084015802a 0x1ed429f40f98ade 0x194c1d585030ac2 0x49409180d90112) (w 0xe643b543698946 0x54063867106d2 0x9dc124893e86d3 0xe6424489da88eb)) (q (w 0x1c2c126814702e2 0x1644063847506d2 0xf0c21886ed002a 0x1a7c39084fc86d3) (w 0x11d625484a309e6 0x11de25489df0a8d 0x15bc2b088c70a7d 0x1bb426486a50f2e)))) (q (q (q (w 0x1d9c21880150946 0xda621486a706d2 0x1a9a32ec6f71391 0x211440c436986d2) (w 0x13ac1d685868d17 0x9241ad868a8d53 0x1a2e1ad844f0f16 0x1c862ba83ad0c2d)) (q (w 0x36423bc65d08ed 0x200a32ec4a9133a 0x1134228865d0856 0xc043908a050d76) (w 0x542d1813b0ca2 0xd6c34583c30716 0x195c380465d86d2 0x19742228249090e))) (q (q (w 0xcfc50282fb0772 0xdec328830101f2 0xda41ad868b0716 0x110622080d886d3) (w 0xd7e109835f089d 0x1e5c2b084e30a7d 0xae40cc44458d4a 0x15c2243c5e3054a)) (q (w 0x1882271c56b0e2e 0xeac30d861f10ba 0xe5c38186a509c6 0xeac27545e38702) (w 0x25cc222465d8d2a 0x236409384870f2e 0x24c35280b7113a 0x1d9c2f1876b0cba)))))) (q (q (q (q (q (w 0x10c4376801506d2 0x15aa222c7030d4e 0x15ba243c61b0756 0x110238bc61f0756) (w 0x227438b8703088a 0x1dac085865d016e 0x541b485e30d4e 0x10c437683690f42)) (q (w 0xf9c03440b78d4e 0x15a42b8870709c6 0x1a943d087970e06 0xda400a86ed0b5a) (w 0x1a63b38717090e 0x4f638183ab0279 0x2dc353843100d1 0x1a9c21480150cba))) (q (q (w 0x31c092876a80d3 0x22421888ef0bc6 0xcb43698009002a 0x1a61b480690d4e) (w 0x121c03487a10279 0x1a9c1b484310e2e 0x11d2034c6a70852 0x2de00a869f08a6)) (q (w 0xd0406c873700d5 0xe7c4c9810b0252 0xde409c876b017e 0xc443be834b11a2) (w 0x13ec1c6879509f2 0x13cc354869f016e 0x1a41b4801509e2 0x2de06088dc80d7)))) (q (q (q (w 0x1aa2035c06900d6 0x1a400a80b70852 0x3bc07f406b80d6 0x4f62f385750ab2) (w 0xbe1fc802f0641 0x1fe15d807f05d1 0x12a425684190c75 0x1cf432143218d1e)) (q (w 0x12a4256863f0c82 0xfe41908b7687f3 0xa8c15282a703ea 0x51c0a2826d00fe) (w 0xfc0328129005e 0xd041ab83a100da 0xe2c1db830106f2 0x1ac1b480150696))) (q (q (w 0x4a2190c069017e 0xd0403680650f3a 0xe341a5876b0602 0x1ac19683690642) (w 0x1a43be8069017e 0xfe61d686128643 0x10662b683ad0c1d 0xb1a1fcc3f90ae1)) (q (w 0x128c24b42c786ae 0x62c02444418952 0x287c031800b009a 0x11444f284850252) (w 0xe7c05f84330882 0x23f41fb83b70742 0x103c3ca83151122 0x21d4380806b0716))))) (q (q (q (q (w 0x1c8420c836907f2 0x136190806901f2 0x4a40a3826d00fd 0x12a423b402f805e) (w 0x49c1bb802e80ff 0x1fc02180d9074e 0x110420687f30322 0x23bc05f838b076e)) (q (w 0xcbc21580090a0e 0xfe43808453002a 0x134214872106d2 0x3fa017c06900d6) (w 0x243c03c83ad1232 0x114c017835301ce 0x12b425884a30e02 0x10a4379872107f2))) (q (q (w 0x141c47780bf014a 0xda4035842b0012 0xbe0348015009a 0x1f203cc2710439) (w 0xec01f819103e2 0x52452089ea80ff 0x364094807f083a 0xc7c1db810b00f2)) (q (w 0xbc3ca831507ee 0x1bcc28388ef017e 0x10a407c838b0856 0xda41e28015009a) (w 0xbe035800900d2 0xba026c2a71579 0x1ae35380698846 0x152c2eb89190a09)))) (q (q (q (w 0x14fc3a9856080f3 0x12a42518079075a 0x107c20c84250de6 0x1a2c1fc872108a6) (w 0x1a4035802f12be 0xa940fa884a80f3 0x11c16383a680ff 0x114c03c80f700fe)) (q (w 0x1c841c5883b0e02 0x257c20c868b07f2 0x1aa419f802f083e 0x54034806b016e) (w 0x1a9c017c42d002b 0x194443a83f880d3 0x1a400a83b1060a 0xbc390841901f2))) (q (q (w 0x175c1d6856080d7 0x109c03583b680f3 0x1c04034838b002a 0x19443ca406b805e) (w 0x1fe1c6830507da 0x1a6034801500d6 0x1a4035c4210029 0x21d4213841880d3)) (q (w 0x281c18a83f90e02 0x5435380f90e42 0x144200ac06b00d2 0x1c5c0e8895d0756) (w 0x56017801480d3 0x542af83ad0b81 0x1ae09380d8805f 0x36207fc785067d))))))) (q (q (q (q (q (q (w 0x97412d88c3024a 0x1e1407c418b805e 0x157c1d585c28323 0xeac2b841f1802a) (w 0x876352899908a6 0x224a190c32d0da5 0x97412d80d9024a 0x2744035436983e2)) (q (w 0x1c5c1b4810b00d2 0x10b43fb84868757 0x1de453743ad8946 0x11442078440878b) (w 0x1c0441d848501f2 0x95c39083b70316 0x108443a80f8881b 0x1bca20ec7210832))) (q (q (w 0x294474842502a6 0xb1c19f802f0f16 0x1c84229887501f2 0xb1e20e8419067e) (w 0xa1c4aa89b700f1 0x1104228848501b6 0x103c1ae83a1014a 0x1e5407c889111fa)) (q (w 0xedc16387011076 0x1c8401783f9002a 0xa1e1c58419081a 0xa84379872900f1) (w 0x8ac19f80a50856 0x222422c83ed11fa 0x211424284890742 0x12c41db818b0e02)))) (q (q (q (w 0xe2c01783f9095a 0x64203cc257050e 0x128c213833f083e 0x114c03c8287095a) (w 0x1bca0c5c3f90e42 0xcfc052842b0e9a 0x1c043ca83ed11fa 0xbc25684b10316)) (q (w 0x1e603c82870716 0x17442e688750b91 0x49406c825b0b96 0xe7c1a08019018a) (w 0xc043be837906ba 0x108c1c583b70852 0x16820c5c079002a 0x172c2e885450e6e))) (q (q (w 0xacc55e4191802a 0x128c32785570b6e 0x18fc3c485de8457 0x1ce409e8441081e) (w 0x121422888890546 0x36426881910456 0x314091812500e2 0x10c41a080550032)) (q (w 0xd5c1ae839f0742 0x1df42148379014a 0x5425884230602 0xedc0858079066a) (w 0x1c612b818b0716 0x49406c84d105b5 0xd0400c80c50246 0xde41ae839f0862))))) (q (q (q (q (w 0x12c425183010efa 0x42c0388335002a 0x1c603c838b076e 0x211403cc0db12ed) (w 0x5446f8819012a 0xd6c37d838b0f16 0x62e038895f027b 0x23a40a980a11221)) (q (w 0x195c380884504ae 0x4f41dc818b01f2 0xbc3c580a50962 0x1944182833f05f6) (w 0x4f6038835b0716 0x4f40c5c38b0d7d 0x1b9c06c407180e2 0x95c12e825b113a))) (q (q (w 0x4f618c83af0766 0x3fc213841d07f1 0xc543808453027a 0xbc1fc84ad0946) (w 0x1c41a880f90e42 0x1c450380710696 0xe643a7889c805f 0x7c425684a30702)) (q (w 0xbc4784071805e 0xd2c1b483b681f3 0x121a07fc02f0d4e 0x87425684a30f0a) (w 0x3fc216802f0e2e 0x1a9c10e807101f2 0x128c2be4071805e 0x10a43b3840f0952)))) (q (q (q (w 0xe5c41d87170d4e 0xbc35280710e06 0x6461e28242827b 0x1ddc0a980d9024a) (w 0x4f412b84310dda 0xedc1f6810b090e 0x1c0c1cb883b0f2a 0x5425684b100e2)) (q (w 0x1a9c1a586a503e2 0xe6444e4015805e 0xbc0f8825d01fe 0x108c1d6871680e3) (w 0x1c0c03886a70702 0xbc3b94071805e 0x10c41e986ec81b3 0xf9c35381f105f6))) (q (q (w 0x3fe0178717090e 0xedc37683ab0ead 0x3fc1a0843100aa 0x121c1e18819073e) (w 0xd2c0f884b101b2 0x1c438180150d4e 0x1a9c214802f01f2 0x128c44c4071805e)) (q (w 0x1c41cb86a50952 0x73c03540d9805e 0xd2c1cb83b700d2 0x1bb403884230e2e) (w 0x1a601786a70862 0x1124035c39f0681 0x1104469845100aa 0x10c4376815300d2)))))) (q (q (q (q (q (w 0x103c1e180d90622 0x7c43b384230e2e 0x5421684870d4a 0x10a401786a70696) (w 0x2e7a00ac02f0d4e 0xe8c1a0402f80b6 0x1c6182865080d3 0x17242a285050b75)) (q (w 0x3e6035837881b3 0x12ca07fc2a705a9 0x1d0c2de413d802a 0x12ec25a864883e3) (w 0x7400c837c843b 0x12d425b8646803b 0x45c08885008457 0xa1e02c851c84bb))) (q (q (w 0xb1e2de846d0bdd 0x1524295810d0ac5 0xc1608a851e85ab 0x222a19fc0151215) (w 0x117c2f7436987e6 0x5451443a38bee 0x183423685c08757 0xf4e04a855a875b)) (q (w 0xfe625b84b90be5 0x172a206c9750add 0x25c220cc63508da 0x193a20ec2810ef6) (w 0x4441824441843a 0x111622f8634860b 0x9ba23ac1dd12e1 0xd4c533426f84fe)))) (q (q (q (w 0x2f618380bc88ef 0x191a081c0150205 0x30c43f4445888a 0x185425d8610890f) (w 0x128e0938a58892f 0x25c2254c6690be5 0x12f42fc44ad83d6 0x14fa258c6df0c9e)) (q (w 0xb5418285210236 0xc16426861685ab 0x1102259c2c31165 0x54c284422b8456) (w 0x28c44bb44418a26 0x41600a810489a3 0x138e0b080c30e5d 0x41227dc0090ed9))) (q (q (w 0x24742fc450581d2 0x64c09b43f987f2 0x156e00a88128a0f 0x113a2bec0610209) (w 0x5434645ad89a2 0x143432988fe8b6f 0x197605481308bc7 0x19a629f811d0a05)) (q (w 0x1a2e1be80a50261 0x20c2346c7cf0a11 0x19a2021c89b0086 0x11a4325425d84ba) (w 0x11742e7466988c6 0x4da352c6690b9a 0x1a9e12a89170182 0xdb2083c015020d))))) (q (q (q (q (w 0x54080436d802a 0x42600a81088203 0xdca1b8c01506e1 0x541b74373802a) (w 0xce600a833886df 0xcf219dc0150675 0x5432f433d802a 0x1aa600a88368cbf)) (q (w 0xaa2369c0150fa5 0x5400842a9802a 0x1b7e00a89d48023 0x29fa376c01510c5) (w 0x5437446f3802a 0x1bee00a8a5e8dd3 0x2922380c0151059 0x5453b4703802a))) (q (q (w 0x1c5e00a8a228e0f 0x1f22390c0150fb9 0x543304729802a 0x1cce00a8b488cc3) (w 0xd22114c0150451 0x545894349802a 0x1ce600a88608e6f 0x136a39ec0151605)) (q (w 0x5400744db802a 0xbfe00a82fe801f 0x20ea00ac0150625 0x214a189c621071a) (w 0x3bc082462187e6 0x2a9432e85cc8e87 0x216a3a6c5b5094a 0xfce0a383f30502)))) (q (q (q (w 0x26e429c84790e9a 0x10842118613162a 0x1da1f9c3f3084a 0x193421285b5083e) (w 0x193203bc57107e6 0x1de03b85f50972 0xf164e183c50abd 0xfce31284b90bd5)) (q (w 0x1d362e884b90b79 0x1d3e29584b90a79 0x17a23a9c1531229 0x158a3abc6170972) (w 0x1d3a3b3c5750972 0x2d4055874d04ee 0xdec1f9c3f30e7a 0x1d3e3b3810b088e))) (q (q (w 0x443a788df07e5 0x1294211895f084a 0x18921f9c7670216 0x7d4223871b06f6) (w 0x1d3e418829f0e9a 0x1dce2cf8b9b035a 0x10e40d381a10e9d 0x10e23a7c59f0ee6)) (q (w 0x5140b987738836 0x1c6c1bd85ea8eef 0x20c40fa84470e9a 0x69c0d0871b853e) (w 0x2e6c0d6871a8e9b 0x12e449b874d0872 0x120422b83f30e9e 0xfce3b3848904ae))))))))) (q (q (q (q (q (q (q (q (w 0x41a25cc2fd06e5 0x1841f9871b814a 0x1ddc08584a50ece 0x107c21287570022) (w 0xfc434d84890846 0x1dc252839706a2 0xd6c4af85ac87e7 0x16b61f8899d1102)) (q (w 0x157a3a6c4a5020d 0x1294250874d0482 0xf1422781f5121e 0x128437c83728e9b) (w 0x153c15885dc8e9f 0xa54083874e8eaf 0x1d341ab8447053e 0xf1421c890f1736))) (q (q (w 0x44211895f0842 0x109408582e105ca 0x1884252869b0946 0x115c4ce888106a2) (w 0xfc424482570902 0xe5c03b83f30b5a 0x10ec1cb883a80ef 0xbf41b842e580ee)) (q (w 0x188602b81068b5b 0x28ec288474d8022 0x1d9e25281b68e9f 0x1de656084b70b3d) (w 0x15d23bdc28104f6 0x12dc30b851d0e42 0x49c09283c50862 0x18423c2c4a50216)))) (q (q (q (w 0x1e142b785170e42 0x49c08584a50862 0x1e1609283c505ca 0x1e2611b842d1361) (w 0x12143d682331591 0x26c440d828305d6 0x19a45158395046e 0x1e761f684888f2f)) (q (w 0x8dc4d88a2b072a 0x4442aa47a18cd2 0x108432289d10f53 0x8dc4d8842f0b6a) (w 0x1e8412b87970bea 0xbec19d47978ae2 0x122452085f48f43 0x19a451583951102))) (q (q (w 0x1e5c08584210c8a 0x8dc4d8842f0b6a 0x1f041eb868a8f83 0x16d43cb810b1596) (w 0x8dc4d884af085e 0x28ac1ca87890c26 0x75c348468b8cd2 0x8dc21789b08f2f)) (q (w 0x16d4030865e8f83 0x2a43c486130f82 0x197e3458539022a 0x1f0625784a105b5) (w 0x197e11b865f1595 0x1f2602c8113020d 0x19a23e8c42f0021 0x22ec3ca47d3862a))))) (q (q (q (q (w 0x121444482e68fab 0x1f545008ac904f6 0x8dc4d88669143a 0x2b2413d833685cf) (w 0x19a450e82e703ce 0x17d428c82371362 0x197c2fa87d3024e 0x28ac334838d0a32)) (q (w 0x1e2430984af0f92 0x14e411b8acb0152 0x11ac18942e78d16 0x1df2189c4210c6e) (w 0x13c232fc129017e 0x173403283fd87fa 0x13c61c6801d05ce 0x197c41a8b6f08b1))) (q (q (w 0x1b41fe4459871a 0xb9c2e684f108b2 0xff61c6801d0626 0xd2c1c6830101f1) (w 0x3a408140f987fa 0xe3407c876a87fb 0x11660e887d081f3 0x2c5459088cb0b69)) (q (w 0x9c425787d9085e 0x1f42278c2e70b9a 0x3e4596465f8966 0xcee1b5833a81f3) (w 0x12843268a950aa9 0x1ea41898645039e 0x294390436b8ae2 0x9ac4d284848cd3)))) (q (q (q (w 0x12bc1b587d08d17 0x116457484f086d7 0x51c32284af00ea 0x7240a68a2080eb) (w 0x49c26f82ef150a 0x18413880750a32 0x17342fa842f0b6a 0x184c189836b05ce)) (q (w 0x249a03ac57101f2 0x267c26f82ef034e 0x94a278c271024e 0x1840dc814d0cd2) (w 0x146422c81130cd3 0x10bc2da807509e2 0x191407c861304e2 0x1b8c29c84af0626))) (q (q (w 0xb9c2e6836b0bea 0x9c454640758ae2 0x24ac0e0868a8627 0x9c436a83130fb2) (w 0xb9c2e6870d071a 0x72433485188627 0x137c3ec810b024e 0x9c43098571095e)) (q (w 0x267444883130b6a 0xe3407c82e70b9a 0x9c454680750e1a 0x1c341c682e70b9a) (w 0xd4c28c40f980ea 0x193442b85548627 0x129c250848508a2 0x17d403a870d071a)))))) (q (q (q (q (q (w 0x1c642aa407581f2 0x45412b84af0c9a 0x173403a82770a72 0x3e42fa857105ce) (w 0x3761c780dc80eb 0x1d406f8b47017e 0x2d1a06fc2e70b9a 0x1f4207cc0750842)) (q (w 0x4545a384af13a2 0x3c2fa82630ae2 0x192c17385cd0942 0x191406f853900ea) (w 0x81c0bd407581f2 0x71c13a829281bf 0x57448b82530fbe 0xc2207cc0050186))) (q (q (w 0x108c309417b8186 0xa4e2128010840f 0xb9e13589a51489 0xc260018009018d) (w 0xcc009816b0e61 0x4140dc81b7010e 0xb6c16c8223020e 0x4f2111c06102d7)) (q (w 0x7ac493436b80ea 0x9fc13c892689e3 0xae01589268dab 0x422278c4f105dd) (w 0x2674007473180c2 0x1dbe0d5876e8f13 0x155223cc4790ae1 0xe6423c47a9821e)))) (q (q (q (w 0x1554087831288f3 0x42c23c83b70ae2 0x11e616187288627 0x12ca394c0611411) (w 0x1b8c00747d38566 0xf2651383c88fab 0x10942f783e90be5 0x16408047dd885e)) (q (w 0x289c4fb86928203 0xefc29580ab0bde 0x44c08047df8ac6 0x76c151850d01d2) (w 0x24e434981c7034e 0x17dc1358275126e 0x174c05587df070a 0x1bfc51385630596))) (q (q (w 0x4061df852b0cda 0x24d23efc20f111d 0x10c437f47e7885e 0x83c14e8b988fd7) (w 0x1fd607a896a8fe3 0x64c3f587f1049d 0x19b437f81570ce2 0x27ca3fbc2cb0ba6)) (q (w 0x5dc3828381070a 0x6405d81c70a56 0x1f9c2f58157095e 0x1bfc33687eb0bd2) (w 0x1643ee4385814a 0x71c0ef87058a1a 0x1f7c1c286a1172e 0x17ac0ab86710ac6))))) (q (q (q (q (w 0x1fac2f482cb0ba6 0x94c37f866d0fee 0x10ac33686ff02ae 0xd1c3d043858dfe) (w 0x3dc02980488f43 0x1641a383390646 0x158c0e181df0a1a 0x17cc21885e9028a)) (q (w 0xb2c2e98193084a 0x12ac0d440498dfe 0x10bc2f783bb095e 0x64c02481c70082) (w 0xf8435089790be2 0x19c42fa824f03ea 0x94c06182cb0ba6 0x19b41c286ff02ae))) (q (q (w 0x109434785f28093 0x3dc37a85f9054e 0xb2c2e980030cda 0x14e37f89410dfe) (w 0xf0a0d4c2110d5d 0x227c04987bf0d96 0x211c33886a102be 0xf8406186a08387)) (q (w 0x19b2191c2cb0ba6 0x1c54350433984a6 0x174c029833902ba 0xce633686ff0596) (w 0xe1607a86cb0fe9 0x1fc40e381db0e09 0x10ac2f58563009e 0xe14350815d0032)))) (q (q (q (w 0x174c37f866d066a 0x1a840ae824f0596 0xce40e18323070a 0xb2c2e9833500a6) (w 0x1a4c024866d0dfe 0x71437f4049944e 0x9540ae81351192 0x19b437f82cb0ba6)) (q (w 0x14343ee86fe80a7 0x15403780670bd2 0x12412386ff0202 0x174c336820f0272) (w 0x1bfc029842f0596 0x11ec1f3893c80df 0x95c37f84af094a 0x17e20e1c5f70092))) (q (q (w 0x17dc1f3893308a6 0x17bc21285f304ae 0x17d437f8049085e 0x174c33680530422) (w 0x1643d043238596 0x1c0ed850d129a 0x1a4c13a80f90be6 0x289c2b18323084a)) (q (w 0x844102820f0272 0x1bfc336804900a6 0x1bc2f582cb0ba6 0xe041c681c281f3) (w 0x1bc2f580f9003a 0x83c09c842f0bde 0x1bfc16585d300a6 0xaf437a40538cda))))))) (q (q (q (q (q (q (w 0x19b416585d30e4e 0x14c37f803d0006 0x1be02483bf0f22 0x2e5c47e838d0f29) (w 0x64c3d3806f0012 0x14c01e866d0dfe 0x71a037c2cb0ba6 0xa9437a824711ae)) (q (w 0x1bc001866d01ee 0x12437f80530326 0x402029c2cb0ba6 0x92c1df836713fe) (w 0x10bc024866d00a6 0x16bc350406f8dfe 0xb2c2e986c10186 0x19b402982490496))) (q (q (w 0x1ba07cc6ff0092 0x3e42f58309070a 0x1241df80530862 0xb2c2e986ff0cda) (w 0x235c0a281668093 0xb54081405391aa 0x3e62be801080df 0x12c2080c4a5139d)) (q (w 0x10ec3ca4167872e 0xc8e25287208387 0xfcc19cc43b1075 0x59e1fc84b102ce) (w 0x9f6142827d12b5 0xbec142c3c506e5 0x7c645481f0870b 0x421dfc115110d)))) (q (q (q (w 0x2ac19143e78856 0xfce02b81048647 0x4f21fcc1670279 0x289402444538922) (w 0xb2c249813c88f7 0x12c623e88048927 0x185a2fbc1151065 0x11ec09e466d896e)) (q (w 0x1b0623d83f88d5f 0x49428089950a3d 0x3a365c10b024e 0xbbc1388623096a) (w 0x22414a81ef0c4a 0x4342b446ff8216 0x1c162a6827f0a5e 0x28d43cf82ef0b16))) (q (q (w 0x74c37f810b03de 0x4343ea852e8dff 0x189425b854d052a 0x1bfe37f85690c3e) (w 0x14bc2b4810d0a99 0x1bfc15b82eb04f2 0x1c1417747158216 0x28d438a858b03d6)) (q (w 0x74e0e9810b0dfe 0x14442a6810f0ad1 0x18640b541d383a6 0x16260e985fd0b12) (w 0x1f0230cc22d10bd 0x10b4305423b8476 0x2ae40e9823b0dff 0x12bc3e885690b86))))) (q (q (q (q (w 0x9ec561423b9572 0xe6c1e281308e0b 0x182c33984af03a6 0x12bc0088ab9085a) (w 0x182a38acab9085e 0xf140e9842d0262 0x4438a88810f43 0x19cc11d85eb085e)) (q (w 0x1c562b484af1572 0x1f0615b82b90b15 0x12bc0e9857d0ad1 0xa8c0be8a828fbb) (w 0x12bc00887dd01d2 0xfbc37f87c1085e 0xa543398ab90e2a 0x25c211dc23b0bd6))) (q (q (w 0x17ac2888715824e 0x108430f81cf03a2 0x8ec0e484af0022 0x2ae42178ab90ce6) (w 0x1f9e2178ab88fbb 0x72445082830f41 0x73c2f585690ce6 0xa543f380110476)) (q (w 0x162c53284af1572 0x163a2c5c7dd1572 0x8340a486e10c32 0x1f0413d82e88dc3) (w 0x290c37081cf0bd6 0x1f9c008858b117e 0x11b411d81c90fba 0xa5425786731456)))) (q (q (q (w 0x123409e423b8b86 0x162e25b813c895f 0x1874370c6df0c49 0x8ec2178961084e) (w 0x17de0e785f68f43 0x1f060f587c105d5 0xbba35bc6b713a1 0x1d3c3e0c1270f82)) (q (w 0xe6c35b47dd8b56 0x14bc1a78123076e 0x15a403085f70c16 0x1f740b385eb0e9e) (w 0x16ac2e181d3052a 0x17ac0e78a1a8247 0xa543e085ab0b86 0x254c20a452f8246))) (q (q (w 0x14bc3d245f7824a 0x25842e181530246 0x122c09e41238b56 0x41c2fb83c48a5f) (w 0x15a44b0843503a6 0xa543e085ab0e9e 0x15a44b08588886b 0x10d42f581cf02ce)) (q (w 0x27410d44358b56 0x10d403086fe8b13 0x48c30d85690b56 0x10d61cc84768247) (w 0xbb428881210789 0x6d40e481d10486 0x16ac4b0823b0b86 0x294a23bc12304ae)))))) (q (q (q (q (q (w 0x1e8430d451184f2 0x16ac2e185f782a6 0x170a23bc4770c37 0x95c4b0823b047e) (w 0x5f430d82950246 0x6442e1423f88ee 0x144412b89610476 0x48c11f82950572)) (q (w 0x6462d585c30bee 0x95c0c889d10bd5 0x48e0e985ab0246 0x6462e182cf0ad1) (w 0x64430e823b0dc1 0x1f1a091c1230856 0xb94311419184b6 0x2584257423f896a))) (q (q (w 0x8ec20f84250c3a 0x48c30f8625047e 0x8ee09283c48247 0x107c4af8adb0b1d) (w 0x15ca11fc20d0292 0x2b7c2a242958dba 0x2c8c47944778a12 0x2b1a0dcc1b90376)) (q (w 0x5ce17682eb02e6 0x16ca288c10b0209 0x145c02b80590592 0x8aa164c1270ade) (w 0xb242d5c3b7072e 0x1f222d9c34302ce 0x59a2e1c4a50156 0xd0c2d545f78f5a)))) (q (q (q (w 0x186e48d81048b57 0x49429b810b1399 0x16ac2b785b3094a 0x280c3ca46b782ce) (w 0x187c1c6871b11fa 0x42c2d984a50d6e 0x16ae11585ab0ade 0x16ce51281110eb1)) (q (w 0x94235bc0f709e5 0x55c0278ac1045a 0x4444f082508dbb 0x192414c856f08f6) (w 0x1b742a982b90be6 0x191435486488dc3 0x1b843d3847b16ba 0x1b7415c81a30be6))) (q (q (w 0x57437a46a982be 0x26435b46dd8d52 0x8aa35bc15d0dba 0xa7a370c16704e2) (w 0x1ade35481890d6e 0x1adc02786d10cf1 0x57436e86a902ae 0x139e27389128cf3)) (q (w 0x18f2354c67904a5 0x10bc2158b5d08a6 0x9c400746b78c8a 0x1cbc37086b68da3) (w 0x11ea33cc6a90cf2 0x1aa433c84a50da2 0x1aa64c9800e8cf3 0x2b0236ec22b001d))))) (q (q (q (q (w 0x1b0237ac26904e6 0x215430f46c184da 0x191422788df06ae 0x28422286c10922) (w 0x10ac31e8647085e 0x14dc33c82490ade 0x41a222c6f51582 0x64c4a146c1822a)) (q (w 0x4543f787268dff 0x1a9c30f856f08f6 0x99c2f986ff1286 0x19e4124824b088a) (w 0x2b02222c6f50a6e 0x1116222826b04ea 0x15bc23d82a71431 0x19e41248257053e))) (q (q (w 0x17cc0b384450312 0x1bd613b853704e2 0xae423d84c30d6d 0x62414f86f50dc2) (w 0x111633c8249088a 0x44408146b7849e 0x15bc2f9847b0dc3 0xadc3678ac08deb)) (q (w 0x1adc0ab85530dea 0x111405282a501d2 0x2d6435746b78cf2 0x1914215863d0922) (w 0x1adc10886dd02ce 0x10bc2158b768d5f 0x1abc14f883103ea 0x227c1e187be8d5f)))) (q (q (q (w 0x64c0ca867102be 0xa740618b988d6f 0x714127820f11b2 0x6540c986b70862) (w 0x71622286790d5e 0x211c35b87df09e5 0x1912357c4450cf2 0x114e357863d08a6)) (q (w 0x1bd606080c309e5 0x10ac0b3847b08a5 0x19e437a861f08ce 0x2b02229c6af0c8a) (w 0x55c4c084e70466 0x19e446c84f3049e 0x139e22281c50362 0x24b43f68297038d))) (q (q (w 0x641278205009e 0x6c42738005003e 0x114c0e284450cf2 0x18f4248873e88a7) (w 0x191431a8b5d0856 0x19c4228824f03ea 0x7142178981088a 0x1b842a94491888a)) (q (w 0x64c05282a501d2 0x19e4126856f08a6 0x139e23d85f30922 0x6c44c087cd1581) (w 0x64c248815709ce 0x71622281c508a6 0x106a222c35b1361 0x11a41d5441b835a)))))))) (q (q (q (q (q (q (w 0x6dc083895c88a7 0x137c07582ee8923 0x119403a40eb84e2 0xdcc1b2835889cf) (w 0x2d41b9467986e2 0x191403b864a8d5f 0x1a5a37fc4b7096a 0x127c03081b7051a)) (q (w 0x1a5e1678016851b 0x204041803900a1 0xb2c0e7828c8073 0x3d42c989508103) (w 0x7b4493428d8012 0x127c111459383d2 0x10b431b42238956 0x198e05d86628e7f))) (q (q (w 0x73c25585050b71 0x12fc08b87968a0b 0x1d6616881068b73 0x4f23cbc70d0279) (w 0xc6c55744e789ce 0x1e86102821110b6 0xc8c31247a58492 0x8a425b85750a7a)) (q (w 0x2c2429e4323868e 0x1eb651385750c4a 0x1f0629e848b0a71 0x15b23e6c88513c9) (w 0x1f762b785750dbe 0x59c09e82c30091 0x1b360c686cc8fcf 0x1fae32481cf0bf1)))) (q (q (q (w 0x8442c6827514f1 0x1d0c2ba47ef840a 0x18ea3f8c5e70ab2 0x1c223fbc5dd091e) (w 0x9d45514803921e 0x2744081856e9013 0x5bc393895a901b 0xe7613b839c901f)) (q (w 0x78e09381e305dd 0xc82409c6970211 0x15dc4b743218876 0xb442d481570362) (w 0x11ea40dc01708f6 0xe343c447138e26 0x1f541848171001e 0xb442528579107e))) (q (q (w 0x15e600f801708f6 0x1c4c14f82b90862 0x92c40d847b0126 0x1c4e12682a5049a) (w 0x16a42bc842909f5 0xae414d824d05a2 0x5c23d82b70e26 0x252c4378b1689f7)) (q (w 0x1adc4c1859f162a 0x13ec0e281571156 0xa9c14d82b9056e 0x92c126847b01ae) (w 0x1f0c3f440d78e26 0x1c4c06b82e9037a 0x11ec168801f0496 0x129435440d7802e))))) (q (q (q (q (w 0x1e9400741bd88f6 0x6f2125c47b094a 0x10fa06bc24b01ae 0x35e06b86ef0596) (w 0xb3c06b819f0b41 0x168206bc01705a2 0x170416782d10862 0x9420cfc017059e)) (q (w 0x1b44068c25301a2 0x129423d819f01ae 0x67c252800e837b 0x10b45a7424b88f6) (w 0x94440387ef028a 0x6f42d4824b04e2 0x11ec0cf80d705a2 0x10fc37740d7802e))) (q (q (w 0x162a06bc2cb01ae 0x1e2c30b860b08d6 0x8c421886110c1a 0x9444c088e51342) (w 0x67e007827101ae 0x10ac55b873b1301 0xba41188617054e 0x6f6007827103b2)) (q (w 0x25bc11981c113c5 0x3c13881571302 0xe5c34541c1837a 0x3c4c98095125a) (w 0xba454282ba8497 0x9c40de81c10496 0x67e218819f001e 0x2d8c40281450575)))) (q (q (q (w 0x3c138842d02ca 0x8220b2c24d003e 0x137c1778b21034e 0x49c4c98271133e) (w 0xec447a41bd801e 0x15bc206853f0562 0x1b4c31085008383 0xbfc0e0c10b0382)) (q (w 0x18842ba42098216 0x9c4104424b8a3a 0x2b4c12580a5001e 0x5940de80a50852) (w 0x190a104c10b0022 0x2b4c24d85e70f72 0x5dc214848308a2 0x137c1778415054e))) (q (q (w 0x264c0fa81bd0412 0x44007827102ca 0x23cc591829082cb 0x6d44fe81b882ef) (w 0x142c4c48560836b 0x49c0bb81b5836a 0x6e60d3858c82ef 0xa9c0bb82ef02da)) (q (w 0x5de56981f5029a 0x6f6007838d134d 0x140428f8b270a99 0x49c0da42098a7e) (w 0x6d63ec84df0392 0x440da822702ed 0x9c41288253029a 0x5962148165001e)))))) (q (q (q (q (q (w 0xbbc4cf82270371 0x1d0a0bbc27109be 0x6d62a58567121e 0x440b285d70216) (w 0x10720dcc0d7033e 0x6e420a82cf872e 0x6e6007819f04e2 0x279217fc8030acd)) (q (w 0x267c0d3896f0466 0x6e409384df05de 0x3c138819f02ca 0x19b4308416581ae) (w 0xbbc216804a833f 0x67c13881e3024e 0x49c0bb41b982ca 0x5de0b2822b0372))) (q (q (w 0x159a0dccaed05fd 0x78e2eb854b0da6 0x5140a3816d0e89 0x7042f0416d84da) (w 0x42c24f824b096e 0x70421481e28383 0x42c15d87ed0022 0x2940a3814501ae)) (q (w 0x5dc0b2816d04a6 0x9b40a386a304da 0x5920b6c1650456 0x186c2b741c18456) (w 0x10c420a810b0592 0x5b40bb80d70c22 0x1c120f1c1c104e2 0x1fc2125ca550636)))) (q (q (q (w 0x1054085857500ae 0x67c28e84310022 0x70413881e3096e 0x35c0b2817702da) (w 0x233c25a859e82cb 0x5de3a1820882db 0x70602b8a510e9d 0x5920f1c6ff0c99)) (q (w 0x49c0da42098846 0x12d430a41b58216 0x25ba17fc00f0593 0x137c17781d503d2) (w 0xbfc0da82710d32 0x35c00881650c2e 0x40a0dac2090bae 0x10940da41d58cd6))) (q (q (w 0x1e845b1416582ca 0x15dc04741b584e2 0x1e94127815702ba 0x34613881b101a2) (w 0x3440078431092d 0x1e9412941b182ca 0x105613889930413 0x1e1a21fc27114f1)) (q (w 0x6c400881b90852 0x3ac093827101ae 0x59436e8415029a 0x24c214876c892f) (w 0xe3439181b90612 0x211c36782510d72 0x10540a684970422 0x9c407586e3024e))))) (w 0x35c0d880110dba 0x1b182ca 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600839),(5,98967590600843),(6,9187347844052834156712),(7,136352395354240),(8,11677450286),(10,1035883993347915798),(11,516126),(14,118761685377159),(18,8633913991687494156302),(19,62870636635062723996123271),(21,40212879281571180919325734689263722610),(23,4169446089253156413457),(27,9150679559526753427591),(28,7674638262766329274504),(33,1094478076094898315),(36,12885426239),(37,8486331036855090684078),(38,6973445756351863447584),(39,842273747646120104),(41,475426103545983900172021776518),(52,936862535235362958),(53,950373884477620366),(55,7084234305534769184790),(56,133606166692055),(58,16241320050),(59,136905371951218),(60,534855084482554342030001234066),(61,792721505079378060),(63,16711999703),(64,304567404733485990960005644319),(68,117660630597718),(69,282270278373146871828672757766),(71,810742502202335366),(77,133605830647955),(79,136127569817955574348880391086603411529738),(80,1859759),(83,1085473625552117929),(91,14429905043),(94,14429659271),(102,8855473062466562695215),(103,131949650665584),(104,1121502422638190767),(105,2028404386284037923462673126735878),(106,16645005501),(107,639039),(108,70729023455975081955942426),(110,127008022667414),(111,968375087236817043),(112,8855306452374054109263),(114,6825871803763126665248),(115,10201727009),(117,1121502422638190752),(124,6419822756108494430234),(125,7121253957702868205601),(127,6973445756352400326703),(128,64685132092567346037620768),(129,279240771163602966),(130,279240771163602958),(131,279240771163570190),(132,279240221072211982),(145,14362787926),(149,80273610948643),(152,2914864812663677116438),(153,194621209395299),(154,91819019944070),(155,94018043199622),(156,98416089710726),(157,124804368777350),(158,70376932425790),(159,92918531571846),(160,95117554827398),(161,99515601338502),(165,106994436554917855330123818),(170,10847144912192706764806),(177,75264192600716640591208622),(178,106115355828302),(179,1572993),(181,174241188552267789527897747155278956322830),(182,1116991675178483841),(185,869298094256513184),(186,118760209195161),(187,4340812032477017394458290068643854),(189,972895730905047175),(191,2170465435547780508135207559380998),(193,584364524956096389544552915088),(194,15771598926),(195,10994736881380184383498),(197,16309215439),(200,4464404833902378016800),(204,1053937981860438154),(205,842273747645841542),(207,131955220815950),(212,1094477526070542475),(215,819738705199775883),(216,131954348843086),(218,75264118642582667245576366),(222,7932969248690053234816),(224,614082942625356764696279244815),(225,136904768684147),(226,1080966727188471920),(233,14362001441),(234,3732416490000810971946652512018458),(241,16241401970),(248,1116998272919207993),(249,62266542583543799801692192),(251,562982392705753130),(256,6752197464743073595422),(257,16242262139),(259,133057081131086),(260,9187320823005027131558),(267,8966135551548611543186),(268,1089973376620331187),(269,1089971177462849682),(270,16107184249),(273,20438908871767922594345081297543888927),(276,21270122666335881140438523609698410510),(277,16644964481),(280,12483682427),(282,1085473625686335657),(285,963876435344498711),(287,1094507213153018030),(293,136905506693301),(302,9664208929),(303,475423986523432632772171399199),(304,1080966173405634672),(306,968375087236792473),(311,869290946692645017),(318,1121498023584948377),(322,64684246648837511509065798),(323,648586521364127759),(326,1053955575053140115),(328,549472143847866410),(329,16173744174),(330,16644055070),(340,70376462540859),(343,4464503913093844484121),(346,4169428079254035619857),(351,3210012722241076453390),(352,4722659249834464370713),(355,1035933479626268736),(356,1117005965943611470),(357,516155),(359,136902151053472),(362,12886147105),(366,72544183180948034036293662),(370,16712081537),(371,9187564043223428407462),(380,1491007),(383,9150512908198329950286),(385,936862535503691911),(386,113254932684861),(388,117657945956491),(393,16241279009),(394,16712089809),(400,963884132261257331),(401,291306963890977015353370843848795700207630),(404,1486246156249423882),(411,9187568538577389682848),(412,136905372663923),(413,35968753227335446456164366),(414,43435675926542),(415,68727396507707),(418,562985691509030944),(420,8486466146491433795616),(428,1522279351851835410),(431,1094498968694874259),(436,1121528812863414441),(437,1089941486756053054),(438,531473140380483654),(439,531473140380483606),(440,531473140380385302),(441,531472590289027094),(449,9187564044322335940742),(450,64684873973262700233023570),(451,1117027410313101466),(462,136904768413849),(465,1117019164310954048),(468,463918595744325646),(469,70376932425787),(470,1035941176207663182),(478,391843406298734618),(479,3210089288933306523673),(481,15705358563),(482,117659959230487),(483,16242262243),(484,508932599234945041),(486,75264229323046009722798249),(488,136347697217651),(489,102266997989527),(496,968376736571383955),(499,15771090990),(500,4169428079254035374094),(501,105565801316523),(505,2287607951916737445905),(508,105561304514622),(510,698092029250625558),(513,4501487493026295537711),(516,8670992143371883397274),(518,1080992561818869790),(521,932325396946477086),(522,1121502422638190758),(523,851277098207412369),(524,1080990366620901488),(525,15906717885),(526,1121515067424448672),(538,1253521),(543,1121529361075724467),(544,8486322008206566809616),(546,1035946125956661367),(553,576527830230720567),(554,569514684613822455750634979375),(556,1040393640490704913),(560,131951596797985),(570,1121502421832769696),(571,450653698544249365975793926175),(572,549504033309073455),(573,1572927),(579,118761685704839),(584,594254742474096616016231710734),(585,70376663965755),(590,4722929499900859998268),(593,14497095825),(596,1080969471201878075),(598,1121502421430042769),(599,576529479699882046),(600,616568194867789439816921628840),(601,4722875425365692899360),(604,4353895519991332724758),(608,117570471175457090184601610),(609,1117026310801514671),(610,14315123789751604543522),(611,14942159955973048975366),(612,73450729886136376067539078),(613,8966135536155247419546),(614,3187043),(615,68727597850684),(616,7969961829223347151000),(618,3318099),(620,864793944873386138),(621,117655663566870),(622,80273610948709),(623,1121502422705299616),(624,3318105),(625,8966158069546815512711),(626,4464621008333423632416),(627,1089941486755962942),(629,80273610948638),(630,12507189738243388162054),(631,1035908187906162790),(632,599221316474133020535635976306),(633,1080944184179867760),(635,282281160218219458583758716934),(636,80273610948636),(638,1053922586415644778),(642,3793251339715486174726322009661454),(643,842269349062525062),(648,725113626947698702),(657,684627416971264024),(663,576529479699947582),(672,391845605254864921),(673,69521167570066619963170950),(685,247715023881977881),(686,74962366776000577105117318),(702,2914864812663677116442),(704,837749804301860922),(706,3793191917080561589023876497850390),(707,927821796849270862),(708,1089987120515678387),(710,98968060395688),(711,8633923006042299809964),(712,8966153571994233585811),(713,8929309605300572397682),(715,16712081568),(717,1094503914618151051),(719,98967590600828),(721,1094493471136735379),(725,131950053294161),(726,4353895520541424082966),(727,102816284008587),(728,1094477526070583435),(729,4722659249284775665693),(731,2287643980713756401678),(732,508942496047554577),(737,4759651827617435426833),(753,594269252609342146939411882022),(763,101166680899713),(780,136904768463029),(784,2287607951916737413137),(808,133605160050886),(809,1080969473349263407),(810,64878166204483),(811,544997684231815238),(812,2287612463763440263185),(813,4353895526037841174575),(814,23878572581377886361215001),(815,69820188958170200666505248),(816,576527830633734206),(817,824242854582894678),(818,3800308532600855978026),(819,72540271836128684525608992),(820,3732416477004858357039596285714449),(823,136354878636151),(824,1094477526137757862),(825,136353804632183),(826,136354878374007),(827,579418204927808232334257676302),(828,102158585702495751690698770),(829,1080966725309087856),(830,1094477525801844870),(831,113811936731166),(832,4169256928722152669222),(833,14430118038),(834,819740354534367366),(835,544997684231585830),(836,73449364836084320577183922),(837,1121515066753458342),(838,450653698544249363225538453530),(839,68727060914236),(840,4722659249833994616863),(841,105558351282222),(842,963850593868234838),(843,516151),(845,16175005856),(846,133605160050823),(847,80273610948732),(848,864771402066083904),(849,869296995013394592),(850,136355683680375),(851,64986515114354248252702858),(853,136353804157047),(854,1117005969500332110),(855,4353823459647710224415),(856,117659958960158),(857,819735405792378934),(858,16711819448),(859,73449143452635238231269527),(860,9187573042176412975271),(861,129206710657163),(862,7121294495598213537916),(863,133605160050895),(864,2398355969803246813198),(865,1117010367815278650),(866,136353804115998),(867,136347428249630),(868,136351656632350),(869,58336611039854194606727196),(870,103366643785867),(871,869297544769192109),(872,106115288719488),(873,265729972281516054),(874,8929093428119875035250),(875,1117025761380720704),(876,1089988770453708864),(877,1085473625686343855),(879,563014832191529022),(880,2398355969803515281430),(881,136902151168153),(882,131951596937240),(883,7969862735736417230984),(884,12483674158),(885,9187564022332975931565),(886,576523981403512894),(887,12483674175),(888,529900599445647248913774854158),(889,70376663900219),(890,8855405529915917942896),(891,4362575931),(892,1035941169831927838),(893,265742616665235481),(894,128649974521917),(896,563014832325795902),(897,70377133752379),(899,62266764043539230660755478),(900,216198623187427342),(901,1035923583082487942),(902,133056343752823),(903,126456320278555),(904,9187568552321285021865),(906,1121502421899878545),(907,292759816382890001),(908,4611978786491785805853),(909,680077630741143566),(910,16712007864),(911,8486430117692468551751),(912,2914864804417272725521),(913,1121515614361501830),(914,113257952690235),(915,102816753819802),(916,355825057190502431),(917,3947882487389488463886),(918,73450877460088965743984778),(919,1094477526070509718),(920,2914864812663609966614),(921,1117025764601888830),(922,9150639008432972570679),(923,265729422391451670),(924,869298643609649198),(926,7600896253739697168406),(927,133054799429734),(928,463043377573878745003681316896),(929,2287661995112265916430),(931,927843786074480655),(932,9150639005139001606187),(933,1085473625417711761),(934,6419746178422087532561),(936,3800308532600788828174),(937,4353895502396998934550),(938,869298094524981419),(939,1035930177266040893),(940,211686776753012750),(941,864757652734271518),(942,4169243409676597600270),(943,118211057508499),(944,4353683833214512390169),(945,1974335),(946,133605092679827),(947,580990743364321294),(948,35666521691354353029759001),(949,14497210528),(950,8633918497494601515146),(951,7674696811761380884625),(952,4353683833214512390166),(953,8892384613398117482668),(954,869298093920878737),(955,8892384613398117556393),(956,1080962878159519873),(957,9187559518733214253185),(958,14430101654),(959,133605092835482),(960,113813011087502),(961,864759852227338299),(962,75263528346769009199554689),(965,14430126230),(966,968389382498336903),(967,37783433413511580656353362),(968,1116998273120706712),(969,7084387452663326171179),(970,136905439903960),(971,8929260077246053302334),(972,6825826766117115674646),(973,136903627563143),(974,136904701575352),(975,106115020226720),(977,4169243409676329164814),(978,1121499123834839191),(979,1094477526070542490),(980,1089933784201289745),(981,869297544030929050),(982,7895891078866071314464),(983,15638134944),(984,134703060852908),(985,133605160050838),(986,4722659249284238778385),(987,4538191809097435963421),(989,103915862581386),(990,3210012709596625584153),(991,1094498968359362743),(992,133051108515864),(994,136903627784342),(995,4464404833902378024992),(996,2914864803867114258449),(997,563012083009732682),(998,1121502422638190771),(999,2914864804417272758289),(1000,15502655534),(1001,38690238422629056153649181),(1003,1099011914909311159),(1004,1121502422705299632),(1005,126450682568729),(1006,1080992561348722718),(1007,842273747041968275),(1008,8966176068551893532811),(1009,869295894494912657),(1010,1121529363625943209),(1011,105561304514607),(1013,1080969472007086127),(1014,1121502422705234089),(1015,1121499123834839212),(1016,837737704572846094),(1017,1090000867967975594),(1018,8634004070833780318346),(1019,126456320450662),(1020,1022381993579307078),(1021,106115221553305),(1022,118761685926023),(1023,106115490029721),(1024,851282596369686674),(1026,8486331036855090659496),(1028,9187573050422951600297),(1029,869295345343209638),(1030,594230866189199762235456700438),(1031,6899915544067912818842),(1032,1094477525197996179),(1033,247715023680618510),(1034,9150548930945954291766),(1035,1121502421899804825),(1036,136355751149778),(1039,115462278439051),(1040,4353900032388126924879),(1041,106114684625049),(1047,4464404833902377828377),(1048,1094478076094898346),(1050,1121530462130938039),(1053,136905439977688),(1056,3210012709046735552537),(1057,3210026236888182112281),(1058,136903627784376),(1059,1094477526137757831),(1063,1094493471136931987),(1064,6899911046515666509959),(1068,1058452027854921882),(1069,1121529363692978356),(1074,102816485294234),(1076,896318591233826874),(1077,1085473625619144864),(1078,4169175850733646520334),(1080,972895730301067417),(1081,133605092581515),(1085,1089975025887764626),(1086,8929066404872709161106),(1089,8929070911221921120426),(1090,134702725259443),(1091,3210089279036695240729),(1093,1121523865061089449),(1094,9187451429043555442858),(1096,128107601912018),(1098,133605830877331),(1099,9039481125597648658539),(1101,1094478076094898330),(1103,116009685147786),(1105,73450729886136926427529384),(1109,1058448728716075162),(1110,837769594638655542),(1111,396364601467789343),(1114,819754099772031030),(1115,1094478076094881962),(1116,1094478076094660755),(1118,73450582312183234219262006),(1119,1121529913046163637),(1120,7121294495598012334134),(1122,127005807689782),(1131,105565801308337),(1133,8966135548799832473746),(1135,133605831139506),(1137,8929066404873044705419),(1138,1040432681274695830),(1139,6161892629038070423602),(1141,73147133372170714242826386),(1147,4169256924873861890073),(1148,4353900032386247614511),(1149,1085473625619234989),(1150,15638126742),(1152,16108069053),(1153,127008023134358),(1154,508942495175229454),(1156,391843406298734606),(1158,79170139185167),(1159,113259361722383),(1162,4353679326865904680982),(1163,968374537145409671),(1165,131953878499355),(1167,134156727894231),(1169,927847080649941007),(1174,7121253958802984001682),(1175,98967590600734),(1176,1094498966681591986),(1181,810742502202212376),(1183,1117026313418776754),(1187,833262149740863630),(1188,134156727500975),(1189,1053941280395296874),(1191,133605092409491),(1192,1053957775351300234),(1197,98967590625448),(1198,1080943078694838302),(1199,1974499),(1202,7600878270131204579382),(1203,869297544769216672),(1204,6494042137350181625991),(1206,869297544567799968),(1207,927840490828922958),(1211,7969961829223346929810),(1213,15503015966),(1214,7114375198),(1215,136905574129848),(1216,16712106168),(1217,136905439510708),(1218,549472143847800858),(1219,481917598943272974),(1222,68723839311902),(1223,12483256350),(1224,9187347846252058771629),(1227,34760565381070958293868591),(1229,16174547097),(1230,1121523865061171383),(1233,752166015937077318),(1237,128655343706227),(1239,103366643605651),(1242,963853886832238615),(1244,136902151209113),(1245,563017031416160364),(1246,963872585039691799),(1247,8892199938323725557814),(1249,963870386016215063),(1251,927841582420713487),(1254,3210012709596625575950),(1256,508942495779250208),(1257,544983389170819097),(1259,810742502202146832),(1260,1117027410715844795),(1261,1117026313418735794),(1262,563017031415767069),(1267,563016481592795165),(1270,1035941172315086919),(1271,1035926881885814886),(1272,1099011915244781735),(1274,8633945524040772264110),(1277,106113676853264),(1281,16309215382),(1282,16309362903),(1283,16309215441),(1285,9150679559526753444023),(1286,74962366987675259633025193),(1288,549472143847866394),(1289,38689795484596856615796783),(1290,8966176069101918019757),(1291,299617156619161784526542594073),(1292,38688024583653881836462105),(1293,463901001410535438),(1294,1121523315305357481),(1299,516143),(1303,1099011913835569335),(1305,124806113878154),(1306,869297544030847121),(1310,806192165813674015),(1311,4929088578576529788140241241473072),(1315,963872580610285595),(1317,136903694680233),(1319,792729753094307879),(1322,1121529912375124149),(1324,14496825489),(1325,828750302635278484),(1328,4612194960923368480800),(1329,833234654902837280),(1332,72846488431829688939323532),(1333,4501523500931586908202),(1334,16711811232),(1336,1089998668676251814),(1337,9150679559526484951190),(1340,136905439510707),(1341,563017031416160363),(1344,136904701304985),(1346,103916131229862),(1348,648544186945208335),(1349,100063813394486),(1350,1121529362619277496),(1351,126456051982423),(1352,864786796167815192),(1353,828762946549137542),(1355,927844337978490958),(1356,55617339886177951920021518),(1357,62264992764290038153609247),(1358,3209999211442194341917),(1360,3712052378168065885312100885331982),(1364,131953878589552),(1365,1117025762320244814),(1368,129204831051806),(1369,131957099815024),(1370,1094478076094881946),(1372,126458199982199),(1373,98967590600732),(1374,4722659249833994739744),(1375,136354877857822),(1376,1080962878159519856),(1378,864793391291850816),(1379,98967926169768),(1382,126456051982451),(1383,8892199937224146821292),(1385,15704998011),(1386,1053955574985613390),(1388,128655343706142),(1390,128655343722619),(1392,12483256427),(1393,8855491099955487432747),(1394,15704481822),(1397,927843781712404495),(1401,16241868923),(1403,9187568547373482696884),(1404,1035927980054863896),(1407,8321769497),(1414,6862837345655286128655),(1418,8929093430319905046642),(1419,9150454359204419666040),(1420,9150548929847785488503),(1422,1117024663345487984),(1426,7121285486748886106257),(1429,13959954585),(1432,1080992565912625264),(1435,8965959893569615552647),(1440,1117019163908300858),(1442,1022435325195247754),(1443,136355684073591),(1448,1053944575707963435),(1453,1080990362393010288),(1455,1089997567486255182),(1463,616568195125877223662843969680),(1464,69520208325863988654358696),(1465,1035937327380496551),(1468,869298094524801169),(1474,117655999504470),(1478,1080990368768385136),(1479,1080992568866095151),(1482,355810211233259542),(1484,73148646126795141430788234),(1489,3800421136337515962385)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573632 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x257c21085910e45 0x1fbc1288851084a 0x6c437584150d72 0x27d20dcc27102ca) (w 0x23c15b841f0db6 0x1bac42881b90e22 0x6c40b28271082a 0x108c17f8616811f)) (q (w 0x276a047c08f0362 0x2b1c0b2c43908fa 0x20142258831034a 0x5920d8c211028a) (w 0x20140d881ad034e 0x596108844b028a 0x1dca0d8c27513b5 0x6c4338804b02e2))) (q (q (w 0x8fc20f816512de 0x257c1a884250842 0x4f20b2c4230422 0x6e60b381b181ae) (w 0x8e01180210e5d 0x26ba00dc01b166d 0x159a17fc7df0346 0x203a20ac54b0dc2)) (q (w 0x4da23ec7a70346 0x1efa24bc831135e 0x1f7c04b82ff1466 0x11f444d44fb8012) (w 0x11f6108825104aa 0x26c05083dd0991 0x1427d825508fa 0x73c07f44fb8422)))) (q (q (q (w 0x101c30885e91062 0xf7400883c30852 0x23c0b380d70142 0x954128825702ca) (w 0x1e0421940ff8422 0xa6c0d683a50816 0x6c01187bf08fa 0x112c117800702c2)) (q (w 0x84412a825102de 0x1efc1d28780880f 0x10cc011c01b0046 0x5840038407142a) (w 0x8bc12a816f08fa 0x1e10882510896 0x59400380f70269 0x3fc12a847d09f6))) (q (q (w 0x10c454b40078422 0x95423e800702ba 0x10542f440078422 0x84426c80e901ae) (w 0x8a07fc08f0292 0xddc3c040238786 0x5040638045007a 0x1efc50582770046)) (q (w 0x10a421683c3100a 0x29427d80ff0862 0x52410884d9028a 0x27c43854045811e) (w 0x51c1198a851292 0x73c088869081ff 0x161c218801109f2 0x35c35084f309d6))))) (q (q (q (q (w 0x3dc27d808f02ce 0x112a0b7c165054e 0x1f84117c3c30f62 0x23c0b787a7026e) (w 0x844003804509f6 0x73c0ad8a3e82df 0x4430885e912de 0x3fc0b7842f085a)) (q (w 0x844047816701ae 0x5940038045054e 0x184450985e882df 0x95c047816701ae) (w 0x14ac3de85ea880f 0x3a416a880d0ac6 0x4420384290e5a 0x95c001808f01ae))) (q (q (w 0x1f1c30a4407908e 0x159c2968275022a 0x6cc218869312de 0x30c12b822d080e) (w 0x1140b788470176 0x59404780d7054e 0x182a022c007014a 0x5be2b3852d1086)) (q (w 0x35c0d984310d26 0x2ec44d80e9011e 0x11402184970186 0x28cc4ed4407800e) (w 0x8440a3814504ea 0x24c2205c8310086 0x10563c882891466 0x10ce2c7842912dd)))) (q (q (q (w 0x17a2011c42d0045 0x10cc50a802302de 0x101c205841504d6 0x125c42380bb0186) (w 0x226c021883101d2 0x35c1088007008a 0xfdc2584023811e 0x5be1f98518808b)) (q (w 0x93a203c4310021 0x56413a82098412 0x102e25587ce82b3 0x99c13582690829) (w 0x80c4188043028e 0x105635b825084d3 0x1052219c8430ad9 0x80c418858f04d2))) (q (q (w 0x211c07f42698292 0x3fe1018269045a 0x9cc101835b018d 0x68c4a5815b0ce2) (w 0xc101829b08fa 0x3fc101822f0012 0x8be14d876d0346 0x1efc1e1880901a9)) (q (w 0x252c101822f145e 0x3aa117c0ff0346 0x9b450686b90762 0x68c4a5822f1016) (w 0x17c2117c0ff0406 0x211c12b87b70d12 0x3d42a884fd0ada 0x8bc3d382a701ee)))))) (q (q (q (q (q (w 0x3dc27e422f8406 0x80c42382510fbe 0x69c4a542698536 0x6c0ae8947038e) (w 0x9a407b80f509fa 0x8bc07f82030536 0x17c450c853484d3 0x95c13682730ada)) (q (w 0x1e9c0c486b71296 0xa9c117826908fa 0x3fc10184ab093e 0x14d4219861c845f) (w 0x55c13985f10d4e 0x62420a894b04da 0x20c402180ff0956 0x80c117889b01d2))) (q (q (w 0x12ac42185f084d3 0x1874368853501d2 0x125c2b680c30176 0x80c021889b093e) (w 0x5cc030851084db 0x183a20ac4ab011e 0x6ec31e80610846 0x10542f884ab0d02)) (q (w 0x5340be889b01d2 0x44418826d0e5e 0x3fc11784ab04d2 0x94207fc56d0406) (w 0x10c07f8847092e 0x125a07fc203045e 0xbfc0cc422f8086 0xf0c09d815f0fbe)))) (q (q (q (w 0x9a6101889f0f7e 0x56c1ee84cb12b5 0x8bc0d1829b0ce2 0x9b6101884704a2) (w 0xbbc4ec83b10911 0xbfe1018847045e 0x5c417f84cb07d5 0x12c1e1844b1146)) (q (w 0x19c4134819304da 0x944423822f0536 0x94413481a90406 0x6a610188470ce2) (w 0x14f2134c0f70d3d 0x2b942ac86251082 0x2ec07f848d0956 0x3a4134826d8186))) (q (q (w 0x123410187a70fbe 0x9d4261426981fe 0x66600181990b3e 0x662136c0e904d9) (w 0x9b444d87270346 0x6a407f848d0406 0x13ec09b419984d2 0x9a410181990326)) (q (w 0x1db4439830884db 0x8bc134829b04da 0x256c13982030332 0x664117822d0346) (w 0x6660d4820304d2 0x237c13b87ad000d 0x44400883c314e6 0x2b942fc815d02c2))))) (q (q (q (q (w 0x3d43688559026a 0x1234255849f01ee 0x11f439781a901fe 0x17c2003c2030332) (w 0xdba07fc5d3092a 0x1c5694161894e 0x158c087850c800f 0x39a0ccc25d0a92)) (q (w 0x68413c858f0eea 0xbac176829f02e6 0x43457241a18216 0x15444a5827f0a6a) (w 0x8b657f853c8353 0x12340d4425d8d7a 0x2b4c15c82b704ba 0x14540878ae48353))) (q (q (w 0x9762a8894b03d6 0x7ac28e810f0ae9 0x97424685590b3e 0xadc15c81a905de) (w 0x2b4c0d08ad30216 0x156408885748343 0x2b920d4c1a10bf2 0x12342f885510222)) (q (w 0x1a7a0d0c1a10352 0x8020d4c4fd091a 0x109411f42018176 0x9760028542847f) (w 0x59a134c4bf0965 0xb34332426d8ef6 0x9e6165874284e7 0xb5213fc2cb0e55)))) (q (q (q (w 0x12fc3e940fb81f6 0xbfe00487f48537 0x6da1eec0d70ced 0x5e43bb43eb85a2) (w 0xb46168862082f3 0x1d4a20ac78502cd 0x11ac2d6443388da 0x1161f68044892f)) (q (w 0x197a258c4bb0cc1 0xb0c33344b3897e 0x130e0248706897f 0x178a114c3470451) (w 0x289c24843478092 0x87610e813c8923 0x2a820b5c2c502d5 0x12f409e42c58586))) (q (q (w 0xc8e02d8322897b 0x132e169816705b1 0x1d42136c26d0455 0x35c0f942cd859a) (w 0x8a602d822883e7 0x1a72191ca270645 0xc2c1e144fd871e 0x2941ad88df06fe)) (q (w 0x12ac1de81030246 0xc2e0d080070406 0x17221bfc3950d39 0x6a407480070616) (w 0x144656980f701ea 0x1444246830b0ba1 0x3d40d480e9000e 0xc2a288cad301ee))))))) (q (q (q (q (q (q (w 0x3dc07a81a901d2 0xc2e54585c88353 0x2b4c10183870899 0x17e412d8740870f) (w 0x1b9a2a1c4ab093e 0xa841db86bd0632 0x14f218cc543024a 0x22bc1c0831913a6)) (q (w 0x684327838706ae 0x1c185851115a6 0xc2c05a81608633 0xfdc2cf4161800e) (w 0xe04244848508ae 0xd5c246831902c2 0xa9415081a30406 0x58612b8ad30a22))) (q (q (w 0x167c14083811495 0xa9415081a3056e 0x58416b836f0bf2 0x2d425384ab093e) (w 0xd5c0d0848d0632 0xc2c28882a1054e 0x1db20b0cad3000e 0x150e5698387885e)) (q (w 0x68c2cf871509b1 0x152e56982a50542 0x1546030842d0c2d 0x152c15b85f90a0a) (w 0x64c00884211566 0xc640d084ab0a86 0x2b4c28882a50542 0x12ac217874c8633)))) (q (q (q (w 0x150e2dc8ab28a0b 0x68418c85050a39 0xc66003830b016a 0x127c15b82d90bf1) (w 0x7241538ad30956 0x17e42a1851c85b3 0x77e0ee81df03c2 0x12ac00885510eb1)) (q (w 0x1c18580b50342 0xb640ef859e83c3 0xc640f081a3054e 0x144415282a10342) (w 0x58422741df95a6 0x80c32181df0786 0x127c02682a082c3 0x1362888ad30342))) (q (q (w 0x6842118b950c1d 0x1234003830b016a 0x1340e78ab302c2 0x1360b0848d0be2) (w 0x183c1a6802d00f9 0x2c0f582bf00c2 0xae415b803f0076 0x13415082a50eda)) (q (w 0x144456981a10956 0x58424680070616 0x188428a403b8366 0x2d40b0848d0076) (w 0x68425580070616 0xfe25587d10077 0x129c21884b90c1d 0x18cc101844f06ae))))) (q (q (q (q (w 0x123405a803f0786 0x44003830b02c2 0xf0a01dc4ab0076 0xfe10188df085e) (w 0x1dfc15280470ed9 0x6a401f8ad30406 0xec091830b15a6 0x12343274007800e)) (q (w 0x1c572403b8c82 0x18a424a85da800f 0x180424a85d4807f 0x1360a982ae808f) (w 0x24320b0c75b0abd 0x16c0dd41a18946 0x6a6030827880b7 0xec414a81a104f1))) (q (q (w 0x2dc435141a18216 0x77c16f843883bf 0x106c0d083b70636 0x10842528011011e) (w 0x77e007822b014e 0xbb413381e902d9 0x6840f0c22b05d6 0x29c2f381a183be)) (q (w 0x15642528011011e 0x3c11584b506a2 0x60e0c182a283bf 0x502080c4b50201) (w 0xec408084870d9a 0x5b40858125024e 0x23c19a823503c2 0x10e2080c00f0456)))) (q (q (q (w 0x167c133c1ed07ea 0xa34080841b0572 0x12d41a881df13ea 0x3c115808f066a) (w 0x2c5c20d82668203 0x121c410862283bf 0x60c1f2818d026e 0xd44250808f0872)) (q (w 0x7840f483b1024e 0x60e007822b046a 0x9241bd85c30c45 0x694151829f0742) (w 0x14ec14a851b0306 0x49409383b111f6 0x77c11a81e102da 0x116c3eb864b0776))) (q (q (w 0x23c19a89f5051a 0xf0c31c83510c82 0x3c11581010842 0x179405381a08307) (w 0x4042ab83510306 0x8ac252808f0022 0x3c1158425001e 0x3e007822b083e)) (q (w 0x1fc2053c05904f1 0x1b2c2a641018216 0x63605582d08307 0x68628e84b50a35) (w 0x29a20d2c86d0021 0x179a0efc1ab035a 0x14720f0c5e5096a 0x49c29e85750b86)))))) (q (q (q (q (q (w 0x12dc007808f0dc6 0x99e1198980846b 0x3ac157c4df0d46 0x3c1388235057f) (w 0x36006800e846b 0x53425280d10349 0x15d400782710412 0x49c28e41a5896e)) (q (w 0x129408084b7034a 0x8cc41a4101896e 0x9c431286a3071a 0x40400784df01d6) (w 0x15d2080c4b7046a 0x23c0d2c127050e 0xa1e0308574846b 0x3c1388235055d))) (q (q (w 0x6940754235896e 0x23c25b8101046a 0x11f421f40eb801e 0x41405280e904a2) (w 0x3c13880e1020e 0x49c28b80590216 0x3ac252856f011e 0x3ae0078271057e)) (q (w 0x4062ac84b70aa5 0xbbc0d382670019 0x69600784df04e2 0x69211ac397001d) (w 0x15a20d2c00f059e 0x5424b854d0da6 0xabe1e6800e802b 0xafe4c7849b0ae9)))) (q (q (q (w 0x1ce428e81d10cd1 0x9c40478231091e 0x3bc3654231801e 0x3c138808f03aa) (w 0xa9c15f82310216 0x5da118c1270216 0x5de19a890f06ce 0x263c4fd83230ad5)) (q (w 0xba40ec86e902ee 0x92c157800d0462 0x23c08586e301d6 0x9c4244883508a2) (w 0x6940938367001e 0x2bcc3cb4177846a 0x5de0bb836701d6 0x144c38787cf0ad5))) (q (q (w 0xabe38d81bc8463 0x1643e7810b148e 0x75215fc10b011e 0x1474167c0ef0562) (w 0x5dc13882bf0a02 0x3ac0d2810b024e 0x10ac20642bf801e 0x15d411480111376)) (q (w 0x114411882bf13f6 0x42c0938235106a 0x23c00780eb034a 0x123c50286248453) (w 0x12240bb822915e6 0x5de0078271046a 0x69408580eb055d 0x8a44de87208453))))) (q (q (q (q (w 0x5dc285856100b2 0x42c00786e3011e 0x17720bbc1a5024e 0xb2c285805907d2) (w 0x5dc00b808f024e 0x10ac2ef4229834a 0x20d422889bb081e 0x179c11485d9071a)) (q (w 0x5dc16584ab0dde 0x123c0ea4177801e 0x15bc48d82b10596 0x5dc2a985e10c92) (w 0x694085800f04e2 0x694070808e82ef 0x1264213840c81c3 0x1c8429f85750562))) (q (q (w 0x6f441a80a508a2 0x3ac007808f071a 0x3ae0bb81a50216 0x109c2b6802f0fa1) (w 0x6f604780e102ee 0x42c0c180a7011d 0x1c6c4724183811e 0x3ac0c181bc83ab)) (q (w 0x19a437440eb834a 0x9c407084590216 0x6942b08177001e 0x158402c81d5011e) (w 0x42c007827101d6 0x3860478177034a 0x2b4a075c42f0ddd 0xb3c4fd4183884e)))) (q (q (q (w 0x384280850b0a3a 0x9c40bb80eb0306 0x694093810b001e 0x2214367800c81c3) (w 0x57c0ad848316de 0x3ae00782710412 0x26443ec82b70019 0xf64075415b801e)) (q (w 0x38410481a5024e 0x6d2075c00f04e2 0x3ac070800f01a2 0x94427d872281a3) (w 0x1fbc4c181711116 0xae415b815b10a2 0x38410480d105c6 0x3460078271034a))) (q (q (w 0x12a070c3d90911 0x34400782710842 0x3ae21280d08097 0x12a0adc1270e95) (w 0x1582025c0d103ca 0xe041c68015172a 0x1e9412682e70d16 0x3c085808f014a)) (q (w 0x440f681e9001a 0x3440d2876303ca 0x444878a990096 0x23c19a81c903ca) (w 0x1d8c007827102b6 0x11ac2b4400d81a2 0x1f3400740158ad6 0x6b41f884388097)))))))) (q (q (q (q (q (q (q (w 0x1f64113804b0576 0x12e00780d1001a 0x12c1da84370911 0x3440d2800f04e2) (w 0x1c8c27d82ba8097 0x1f644ce861915ee 0x944127801f001a 0x3600782710096)) (q (w 0x34400684250705 0x12c128824f003e 0x2012006c00f04e2 0x1084006814501d6) (w 0x3c13880d10096 0x3e231813c801b 0x7e329890f07d5 0x236a025c0a91729))) (q (q (w 0x1d8429b4085810a 0x11ec00682f8811f 0x16ec23685dc81a3 0x15bc030861081d7) (w 0x151c15985e682b7 0xd8c1d3415f8dee 0x5de02483f882e3 0x60e2e380b50ad5)) (q (w 0x17420d2c3c51729 0x107c56941ad915a 0x2240068122836b 0x14f424785288113) (w 0x19e41ab8084837b 0x2bcc21d84a706e6 0x21625384d50ff2 0x21427a8133079d)))) (q (q (q (w 0x129c5708af30876 0x21604481ad015a 0x10a4085873d131d 0x4418b831b076e) (w 0x7562558ad30856 0x75405289a304a5 0xf9425381bd010a 0x2b4c214871f0fee)) (q (w 0x2bcc1f68a050112 0xdc41b28388810b 0x138407180a506e6 0x4cc44a84f50146) (w 0x11c425383cf0772 0xc6c1f28ae10876 0x10a438f87f7063e 0x115c1f68a050112))) (q (q (w 0x2b4c4bf80850196 0x23e4008408595e6 0x6b425384ab0856 0x10a4044871f010a) (w 0xf941f68a050fee 0x175a042cad315e6 0x21438e40a38e4a 0x38e14181bc810b)) (q (w 0x42c0878a590a39 0x6f40af82c08267 0x147425184350bf2 0x263c07781330816) (w 0x123c2ac80a3093e 0x46c25f4133872e 0x10ac2fc81bd0022 0x4cc0d6800d04ee))))) (q (q (q (q (w 0x2b4c255849f0ab2 0x21412b848f036a 0x174a099cad30852 0x29450140e381c6) (w 0x6d648481070112 0x280c0d682771379 0x128c5868010835b 0x174a0eac4ab0856)) (q (w 0x2b4c25581d50e32 0x6b20eac98f0bce 0x12ac08381b5014a 0x95c0ea898f15e6) (w 0x4cc1cb8547010a 0x47408c80e2835b 0x6b40858a590a16 0x4cc1cb8547010a))) (q (q (w 0x151c2478558810b 0x22bc4b2818281c7 0xdb437c836f06da 0x19d41c8869c8267) (w 0xcbc04a8b450272 0x2844074877f1406 0x112422683c303ea 0x123c1ad849b08a2)) (q (w 0x98c2b941838942 0x211c26441ad8a42 0x756101813c836b 0x114400689dd0ac5) (w 0x2afc23684810abe 0x2814038853f0ad6 0x79625385750716 0xfb424088970ae9)))) (q (q (q (w 0xe5c4bd84a70942 0x15bc0f280150d8a 0x275c0878aba83cb 0x7ac01680388453) (w 0x2d434685c0805b 0x221c29540398206 0xb9408042318bd2 0xa8c1068172846b)) (q (w 0x9ec4b3424d8542 0xabe030816a84e3 0x15220c3c4d7030d 0x19f445542b184f2) (w 0xb0615b8ab4857f 0x144a167c2b7116d 0x46c08e8533086a 0x108c34786348237))) (q (q (w 0x18ec08ec4290c66 0x18ec159811c85b3 0x46c14d411d8a9e 0x122208dc54f0c76) (w 0x1a6c1f8810b01ca 0xe5c159811b0c6a 0x59c161863b0a9e 0x10b42f740e585a6)) (q (w 0x34161c46b0237 0x75216fc00d0bd6 0x59c19a80d70852 0x4f20eac00d05be) (w 0x35c011842901fe 0x7540068167066a 0xcd40d841d585be 0x340dc41b182ce)))))) (q (q (q (q (q (w 0x15c0b541b98406 0x1c340dc42df839a 0xcd40118429085a 0x145c02b856e8373) (w 0x1774530863a85cf 0xc6e1c6817a8633 0x11ac21880e50021 0xc7e044833501ae)) (q (w 0xc6c0dc80850361 0x10b40ea831f001a 0x2b4a0d8c31b0372 0x75610180070422) (w 0x2dcc1be431b8852 0x6640858a58863f 0xc8e00682d5071e 0xb521a8c11109f1))) (q (q (w 0x341b1c199086a 0xd461a886a086cf 0x57a1b8c45d0e01 0x57a1c4c2a70086) (w 0x155a1d8c2a70546 0x254400437186e2 0xeee1c683b6876b 0x48c31d87570305)) (q (w 0xa2c234807508de 0x17320c1c46d046e 0xf3623d800d0d2e 0x286c39f436b86d6) (w 0xfae05482d0879f 0x15c00683cf0b99 0x12c29c43cf83a2 0x342e683f1824a)))) (q (q (q (w 0x16d41e786130216 0x184a1fac5190ae2 0x15c400685cd07e2 0xf3408343f18216) (w 0x191421183f087f3 0x14e21f8c5b507ea 0xbbc12b86d50ec2 0xf3c322859310d6)) (q (w 0xf3e00685cd00ea 0xfd6006804b0b99 0x296c36a88590519 0x184c3d483f50a72) (w 0x16d428c83f1079e 0x25404c857103ea 0x872146c0910416 0x21ac42c864b0406))) (q (q (w 0xf3403a86d50506 0x2c94015421d8242 0x13c2015c121043a 0xf3403a8799164a) (w 0x342e685390152 0x244146802b024e 0x7d404c80950416 0x54c31b402b8ae2)) (q (w 0x2e54309842d0b0a 0x42c05483cd00ea 0x15c417582e90392 0x89443d85cd0b6a) (w 0x246006802b0436 0x1312105c31307f1 0x6ec0db814f0396 0x3b447584c102fa))))) (q (q (q (q (w 0x18142ca820b020a 0x342e683cd0c5a 0x146402b85550626 0x14e417581210ae2) (w 0x87c43d85b50122 0x34015821b044a 0x2a45bc85388123 0x342e683cd0206)) (q (w 0xf340b7831301d2 0x89443d85710b6a 0x3a4006802b0436 0x2c52015c3130122) (w 0x28d436a82eb0fc6 0x43c1f940918242 0x3b4048851881db 0x3b62aa85b5079a))) (q (q (w 0x18dc1e484210c89 0x15c00685cd059a 0x244152817d0a32 0xac07680e90b6a) (w 0xf342db40918ae2 0x15c429c800d0b9a 0x1932076c3130122 0xf341fe4121896e)) (q (w 0x80c24e863e82df 0x5bc1508429054e 0x191401581210c9a 0x184c00685cd0152) (w 0x3b42b880610626 0xae04885390b6a 0x15c2076c0570b6d 0x342e683cd0cba)))) (q (q (q (w 0x16d404883130a72 0x4f2015c02b040e 0x1d41e68af303c6 0x59c1b5402b8056) (w 0x184c0e782ae80eb 0x165420f84290c8a 0x59c2da862d0c0a 0x15c401585f50626)) (q (w 0x24410180748123 0x80c1b5402b8056 0xae215802a80eb 0x2caa048c27704a1) (w 0x78c03a4121824a 0x10bc2d2402b8056 0x44c3104075801a 0x1a82024c0490a1a))) (q (q (w 0x30600680c30182 0x1a5c293800d08f5 0x149c34b813c8227 0x14ec22f84b5001a) (w 0x14f42998535091a 0x109454884ae82df 0x14f425a853502de 0x107c299853b08be)) (q (w 0x10945ca852482df 0x1ecc052810b0a5a 0x20ec34d85210716 0x1084211816f0716) (w 0x72e3bf802a82df 0x78e01581670925 0xb5428f82ab0965 0x14dc0f184650a66))))))) (q (q (q (q (q (q (w 0xac295811302de 0x2943d941e38a52 0xd1429e4207972a 0x14ac2178525039e) (w 0x5bc29b82d50a52 0x62e0c581e28417 0x1ecc46f83d30911 0x4421583c3140a)) (q (w 0x14ec0c5852d040e 0x14840b3813d08be 0x14cc1c5811305aa 0x62e0f181bd0416) (w 0xe2c3d980a500dd 0x14d2037c5210226 0x5bc29b868f084e 0x78c273853283c7))) (q (q (w 0x1f0429e81670226 0x148a037c06f03c7 0x1a742d182110b5e 0x134445582fe840f) (w 0x4c4008820712ee 0x1ecc18080a50a5a 0x148416a865106b6 0xe2c08980e90316)) (q (w 0x147a037c06f03c6 0x14ac29e806f0566 0x54c02c87a280df 0x10ac299852d0a4a) (w 0x149c08984270852 0x5bc29b806f001a 0x14dc36f853c8317 0x149c231811302de)))) (q (q (q (w 0x62c29a806f001a 0xe2c251418b8a76 0x1482103c06f03c7 0x62e10384ff0316) (w 0x14b2103c7cf0a59 0xe7c390801d0606 0xde40528097018a 0x343ca831111fa)) (q (w 0x42c1c581130316 0x148409384ff0766 0xb844d7401d80de 0xd6c3d98977108a) (w 0x1bc0c5800d0716 0x281c18a401d803a 0x7410dc3b70417 0x148200ec18b0716))) (q (q (w 0x49c28f84ff014e 0x14b410583b70216 0x74294806f0716 0x10b457c813c814f) (w 0x5bc29b853d096e 0x214037800d0226 0x29c2053c0a7003a 0xc3418b868311ce)) (q (w 0x14a4089802b03fa 0x29c29d8463003a 0x281c037800d0a4e 0x281c154802a8317) (w 0x74294818b0a66 0x14ec0b785370976 0xfcc20340a7814e 0x49c27f810b0226))))) (q (q (q (q (w 0xedc28f852101de 0x29c00e852900de 0x148407782070716 0x42c093851f09fe) (w 0x7429480a7076e 0x1be1c5811300de 0x1702053c8df0055 0x15aa02cc50900b2)) (q (w 0x14842af8573009a 0x14dc05685ca809b 0x41c0778b0c8227 0x5be0838a890206) (w 0x190c25a82e50c81 0x12dc321418b8c7a 0x25b40b3418b8316 0x5e60bc82ee840f))) (q (q (w 0x21ac103816d03da 0xe5c1d781670456 0xb2430b420782fa 0x22d44cb89ee8417) (w 0x8760b3800d04f6 0x1a6a10fc33702cd 0x86c091427b840e 0xa361158167001a)) (q (w 0x145a150c2b90ef1 0x5fa155c51d096e 0x53c0a881ff03f2 0x129425082430482) (w 0x18ac301811302ff 0x7e60b3800d096e 0x182429e80ad02fd 0x172a056c1f90c62)))) (q (q (q (w 0x59c00685d1096e 0x95c14180ac82ff 0x8ac0b3802b066e 0x14f2056c17f051a) (w 0xa3425284a10ed2 0x95c15c89b902fe 0x295420e87790bee 0x9020fcc1670456)) (q (w 0x7d40fc84b70226 0x17dc4dc829f04ae 0x295420e87790572 0x8ac146817f015a) (w 0x1294250820704f6 0x62c0be8167001a 0x12dc2cb85e0815b 0x6040568b5103c2))) (q (q (w 0xb9c2db40ad8316 0x129425b85370ade 0x15d4076853c83f3 0xaac0bf84a503f2) (w 0x18ac25b863081db 0x7fe252862083f3 0x81e2ba84b70add 0x9ee1e280a90039)) (q (w 0x49c092810b01d9 0x14ea076c0ad02ce 0x59c092853d096a 0x76092801c851b) (w 0x7fe056810b03fd 0x7fc09382e50341 0x7fe07680ad02ce 0xa7e2e784b50ba1)))))) (q (q (q (q (q (w 0xabe0b3800d05ca 0x2d409180a90039 0x2b407682af03fe 0x14a200ec167001a) (w 0x7fc054801d024a 0x2b407682af02ce 0xa5200ec18b0302 0x7600e80ed05ca)) (q (w 0x27ba056c1c90ecd 0x3b64df842104e6 0x72400e800d044a 0x62e0b381e903da) (w 0x68416880a9053d 0x42c172828d052a 0xbac0f4c167001a 0x62e0b381ef0316))) (q (q (w 0x1ba0ffc6590555 0x129432c42258152 0x79c15582070567 0x7240b382eb04da) (w 0x81a164c18b003a 0x1294164812703fe 0x62c0e4801d02ce 0xacc0e8808e8317)) (q (w 0xa343b0829e811f 0x59c00684a1052a 0x81c04782aa83a3 0x49c0e882e502fe) (w 0x23e0b384a1024a 0x62c17682e904ae 0x62e00e81f502ce 0xf120e8c4a50375)))) (q (q (q (w 0x1d640ffc0a900de 0x59c006810b024a 0x1d62159c20702fe 0x18d2164c2ab021e) (w 0x402173c63b096e 0x2872164c2070592 0x59c3bc8301872e 0x1cc03d43038456)) (q (w 0xacc16480050012 0xc0c15c81ab1002 0x59c0068123016a 0x1840bf82270366) (w 0x1ce216819f040e 0xdf422383d70901 0xed203dc38d0f8a 0x28743bc807b0572))) (q (q (w 0x89c0b3800d071a 0xa82039c0730456 0x3403982190fca 0x1ce115822702ce) (w 0x1f1409180b51229 0x1fec13d891480f7 0x3425082b904da 0x866103817f02ce)) (q (w 0x200404a809d00f5 0x1cc17381530432 0x1284115817f040e 0x62c0fa8167001a) (w 0x43c4e1875880e7 0x81c0b3800d00ae 0x59c20e838d0736 0x7ac08082ab0456))))) (q (q (q (q (w 0x1cc17181a70ef2 0x1ce0c5822702ce 0xa440f0407b85ca 0x59c24f816d0572) (w 0x89c15381f5003a 0xaea04ec07b0316 0x68210cc145044e 0x49c14682af07d6)) (q (w 0xa7a146c1670216 0x1dc214fc167001a 0xa34177825704f6 0x208c14f800d0942) (w 0x7d410c829502ce 0x1ec039809d0316 0x69c0f680ec80f7 0x59c006807b0392))) (q (q (w 0x1cc0c58227003a 0x1ee24f8a6a80e7 0xaa04ec1c904e5 0x7414f807b127e) (w 0x165c1e583c300e6 0x1ce0b382e1054e 0xb84039859703c1 0x7a40b382ef02ce)) (q (w 0x24bc13d82d080e7 0x24ec08c8167001a 0xa044608abb13ae 0xadc15c800d0506) (w 0x59c0f4807305de 0x108c02d820a80e7 0x1cc14f81a102a6 0x18e202dc01d094a)))) (q (q (q (w 0x1084039c63b096a 0x48a02dc05b05ca 0xbbc4b7821d0776 0x252c03b84230842) (w 0x59c093800d02da 0x49c3cf407786aa 0x77c03b407b82ce 0x1ec1aa8167024e)) (q (w 0x49c0bc407780b6 0x1dc02d835502ce 0xbb409381e880b7 0x74202dc05b02ce) (w 0x7a42cb4077803a 0x1ee0b3805b03de 0xaa039c27300e5 0x72403940ed889e))) (q (q (w 0x1ec02d829f003a 0x74056405b8842 0x190c25b863c80e7 0x1dc11e849080f7) (w 0x95c0858127011e 0x5fc03982e905da 0x1de02d801d02ce 0x40450e8381013d)) (q (w 0x59c15c82b71582 0x180c15581f90456 0x23e19283270a6e 0x17840fe81fb09ed) (w 0x4b411c823d011e 0x5fc0a982e702a2 0x1bc2047c3270c06 0xf8c09182fb0226))))))))) (q (q (q (q (q (q (q (q (w 0x28741f78119071a 0xae415b8ac10202 0xee404782910bc2 0x129424f840107fe) (w 0xa9c00e8167001a 0xb9c0a6807b0456 0xaac0cf817f02a6 0x23e02d85ab0a6e)) (q (w 0xae415b83011581 0x54c173822b02ce 0x52a04fc05b02fe 0x34c0fe84cd006a) (w 0x7dc4c28291098a 0x23c208809f0bc2 0x7424f86030c92 0x1ec0fc8077054e))) (q (q (w 0x10b40a8814f025a 0x16c0bf815305ce 0xaac00e84a50eba 0x105c136407b80b6) (w 0x1ec093807305de 0x6ec02d807702ce 0x122200ec01d094a 0x494141839b0f5e)) (q (w 0x59c115801d00e7 0x16c115401d80b6 0x81c02b82aa80ef 0x7402d81eb00f7) (w 0x49c03d408f82ce 0xa0404782ef013f 0x1dc00e805b02ce 0x16c04f8166811f)))) (q (q (q (w 0x99c175409f803a 0x16c0b3826d0ef2 0x1de04f808f00ee 0x67c176834f0edd) (w 0x1ec030812703ce 0x16c03b8167040e 0x12dc2f3401d803a 0xe3410d405b8bc2)) (q (w 0xd2c5d1819e80ef 0x128c53682ab0686 0xb9c03b8123072e 0x740b3800d084e) (w 0xf14168407785ca 0x3403784ff0a42 0x1dc0b381270216 0x1ec2db8206811f))) (q (q (w 0x49c172808f094a 0x5fc03b810b02ce 0x107c115407785ca 0x1de00e807700f7) (w 0x1dc039807b0039 0x8944da401d82ce 0x129400e829280ef 0x44212822a80f7)) (q (w 0x1214047c4a5003a 0x27e0b382eb0466 0x2b604782e5040d 0xae408086fb00b5) (w 0xbb440b826d0dca 0x2b4047816705de 0x67a069c07b02fe 0x7400884310f92))))) (q (q (q (q (w 0x49403b86e5094a 0x49c155817f015a 0x34e03d816701a6 0x23a089c73700b5) (w 0x1ec0ec87790496 0x440b380d303ba 0x23a08cc4a5003a 0x1cdc080414b872e)) (q (w 0x5fc05680770dca 0x223402d40ad80f6 0x9b404789b9015a 0x7740a581d90ef2) (w 0x74008816701a6 0x87a02dc07b094a 0x4640a5805b05c6 0x1ec06981d904da))) (q (q (w 0x59c252801d0022 0x2814546405b811e 0x4400684150912 0x23c0b384a5003a) (w 0x1ee02d81a304da 0xbbc0ee809f158d 0x440d1826d00f6 0x16c0b384a5003a)) (q (w 0x1ec3aa805a80f7 0x59c252801d0022 0x9b40c48112813f 0x8d41038077013e) (w 0x5fc03d89b90dca 0x59c252801d0022 0x44212805b011e 0x760a584a5003a)))) (q (q (q (w 0x2fc144405b827a 0x23e408802a80f7 0x14f204fc94f0055 0x183a056c535091a) (w 0x18ca069c617091a 0xbf44f68101891a 0x1b7c2f0411381a6 0x13fa08cc5e70bbe)) (q (w 0x148209ec503022a 0x45e09e811f022e 0x17ba08fc34f0681 0xd0418784a3023a) (w 0x1834032832d069a 0x4f600e8452823b 0x14ba0a5c01d0925 0x74007414f803a))) (q (q (w 0x5461ad802a801f 0xaa0b3c20d0055 0x1124015416d8896 0x5fe226802a82f3) (w 0xaa0c5c3c10055 0x10ec1e3419f8cfa 0x68e00e82da8343 0xaa0e4c3610055)) (q (w 0x7424d41d1888e 0x776108802a83b3 0xaa0efc2150055 0x7416b41e18426) (w 0x7a621d86d883cf 0xaa0f5c43b0dad 0x206401541ed8f7e 0x7de397802a83df)))))) (q (q (q (q (q (w 0xaa0fcc01d0755 0x10ec18a41fb8ca2 0x81e451802a83fb 0xaa105c01d0551) (w 0x1afc015420d909e 0x84e10b802a8423 0x23aa10ac8bf0055 0x10ec47142178876)) (q (w 0x86e00e87b48433 0x1bb210ec8bd0055 0x22e4015421f803a 0x89e4a4802a844b) (w 0xaa115ca0b0055 0x74379423393b6 0x8e634e802a846b 0xaa11ec91f0055))) (q (q (w 0x20c4015424b908e 0x9b646d802a84cf 0xaa139c8730055 0x281c015427b940a) (w 0xa26501802a8507 0x29e2146c43b0fe5 0x7438142918876 0xa5600e8abc8527)) (q (w 0x1c3214fc43b1105 0x7433042a18876 0xaae21d87328553 0x2d7a157c43b168d) (w 0x10ec55542b38876 0xb2621d8af28577 0xaa168c35f0055 0xdc01542d7912a)))) (q (q (q (w 0xb6e2ae802a806f 0xaa170c5b10055 0x26c01542e38eca 0xb9621d86a48137) (w 0xaa173c4e30055 0x1c401540438086 0x5ae00e816a80e3 0x2e62175c7a70055)) (q (w 0x7416242ed8876 0xbbe00e85b2858b 0xaa180c89b0055 0x8c015423f847e) (w 0x5960b2802a8047 0xaa181c43b10b5 0x8bc015430d88fa 0xc4e21d887c845f))) (q (q (w 0xaa101c43b0405 0x10ec3e0431586fe 0xc9e27d802a864b 0xaa19bc01d097d) (w 0x10ec0b8401b8036 0x7960f2802a82e3 0xaa126c24d0055 0xe2401541b5836a)) (q (w 0x7600e82de868b 0xaa160c2c10055 0x13f401542cf859e 0xafe15f802a85bf) (w 0xaa1a6c59b0055 0x10ec2c4402b8f66 0xd6e25485e086ab 0x16a1afc46b00b5))))) (q (q (q (q (w 0x141c151436188ca 0x11440ec4225844a 0xdae234805a83b3 0x79a1bcc15112a1) (w 0x35c02d437f84b2 0x1da1cfc2b30713 0x10ac10143ab824a 0xece566805a875f)) (q (w 0x48c233814f0ba1 0x142217cc2f90716 0x434293810f086a 0x2ae21dac5450abe) (w 0x16a1dcc675071a 0x25414443c1810a 0x84e10983c7814e 0x7bc38e807914d9))) (q (q (w 0x54413d82830716 0xf0c10980a703be 0x8e403886b30d76 0x77c0a882890722) (w 0x8e203cc213014e 0x1e40f743c98716 0x1b4c2a2407982a2 0x1acc35d85bb0abe)) (q (w 0xf0c20281cb0126 0x7ec01580a507b6 0x54403c838b0472 0xed45ca4079876a) (w 0xed421a847683f7 0x16840fd83c50596 0x16ec214842b0b82 0x29416241fb80f2)))) (q (q (q (w 0xb2e1aa8950858b 0xf360af87830bf1 0xe2618d83350711 0xf3e19a83210045) (w 0x35c02d842303c9 0x15ac1b0831b066a 0xc6c19a80d7085a 0xf5e032811e87a7)) (q (w 0x19435086c10a45 0xcd406b811f00aa 0x5ec0068097014a 0x1daa08fc0bf06ea) (w 0x10c400887590216 0xdd4052833501ae 0x146a1edc05507a6 0x1c5c27f82630d6a))) (q (q (w 0x35c08b81a304ae 0x2fc1e980a5066a 0x14aa08bc00d0ca6 0x10c400881170092) (w 0x47c1ed84230682 0x34052833501ae 0x1bd2024c0bf07a6 0x10c4211801113a2)) (q (w 0x35c3508523022a 0xf4c0068097066a 0x95c05f837502f6 0x11208ac049065a) (w 0x116242848903a2 0x454549832d0091 0x12604b837502f6 0x2ec331835f09dd))))))) (q (q (q (q (q (q (w 0xd3c0354115812e 0x224083836f0382 0x6c40dc80190cde 0x10c40088115018e) (w 0xd5c052833501ae 0x12404b83d30636 0x2ec1a84115885a 0x3404b811505aa)) (q (w 0x5bc008411587a6 0xf5c19a80d70862 0xf4c1b380a5065a 0x12608a8049079e) (w 0xdca022c2770089 0x10b418780450cde 0x22417d83570862 0x1142338372808b))) (q (q (w 0xd5c05283cf0112 0x25c01080c705f6 0xdca022c04906ee 0x50434a813f1632) (w 0x9dc54941158286 0x11417d8357022a 0x1241bb8021018e 0x1aa022c0a5012e)) (q (w 0x32400c80210696 0x16a00cc045012e 0x57c2e9402195ca 0x6ac03e4049879a) (w 0x35c21683b280d7 0x5441018045066a 0x15d200cc0190852 0x257450d404594f6)))) (q (q (q (w 0x15403684130022 0x3aa036c33501ae 0x11ac16c407d8306 0x25e19a80d700b6) (w 0xd62063c4451571 0xdcc1b2808d09da 0xc402f82fd092e 0x53a02fc1070206)) (q (w 0x82200bc575002e 0x2360a4826b10a2 0x32617a82f70f1d 0xbdc17984030dd1) (w 0x11e2ea83fb008e 0xbc406bc7290ac9 0x122c064411585e6 0xbdc178865a8193))) (q (q (w 0x17ea08bc5ff08da 0x526216811f822a 0x45a06bc0d70bf5 0x169c08a85fb085a) (w 0x53e08f85a6822f 0x57e11b842d00f9 0x18220b7c42b022d 0x16c0b78601091a)) (q (w 0xbdc221416f8d2e 0x10bc2ff417b85ea 0x45e08b816f08da 0x180a0b7c38b00e1) (w 0xbcc21086090f96 0x6ae213860105ee 0xbdc17987cb0c11 0x10940dcc6030c02))))) (q (q (q (q (w 0x10a406b41c18856 0x70417885a705e6 0x11c08a816481af 0x7042d381170b7e) (w 0x35c0dc80d70c02 0x169a06bc17b008f 0xe3424041158292 0x108c30186570c0e)) (q (w 0x10f4228865507ca 0xbd417b82f10636 0x4542ff804708ca 0x5260a781170b7e) (w 0x11cc1f284810c0d 0x11441b686550702 0xbd417b82f1087a 0x4542ff804708ca))) (q (q (w 0x47a08ac1490bfa 0x45c2df81150636 0x32430441158b4e 0x326303804708ba) (w 0x1204052838d09b5 0x19540a683e504aa 0x10f40fa845107aa 0x6ac2ff846501ae)) (q (w 0x11c17a82f705e2 0xebc08b85bf0192 0x256a023c047022a 0x25a2046c08d02b2) (w 0x3dc18940c983b6 0x4441d780f881af 0x12ac07485590aea 0xc6c30b800d0bf2)))) (q (q (q (w 0x1e941e840f98916 0xc940cb8263054a 0x80c06180bf0d3e 0x3e4245800d0bf2) (w 0x456164825707c2 0x65c0c78851026d 0xa5420f87ea822f 0x45c00685f90762)) (q (w 0x95c1f0811504a6 0xb2407c82030916 0x274420f80ce81f3 0x122c00685f90406) (w 0x12ac1f3832301f2 0xd543c540f98406 0xa944328313012a 0x1ff204ac0f90592))) (q (q (w 0x3d434f83a50716 0x122c1648203065e 0x3e406b4095812a 0x35e16480950ebe) (w 0x12ac10b86c10bf1 0x45619282c90916 0x18408a80e90e61 0x29421580110aea)) (q (w 0x2f4214837d0c2e 0x12ac06b869f060e 0x1d7c101848b01f2 0x15d205ec2c9012a) (w 0x122c07485590ab6 0x2f41c983250626 0x1d7c24580f90ba2 0x18ea04ac2c9012a)))))) (q (q (q (q (q (w 0x3e42e88153084e 0x122c25581950022 0x2f616480950406 0x6ec21482870c2d) (w 0x654008817d017a 0x80c164848b0956 0xb4c3f34095812a 0x35e068835e817b)) (q (w 0x1a5202dc0d100b5 0x67c10e80a705ae 0x29c168813881f3 0x11b407c808900f2) (w 0x90207cc46b08ca 0x774598411581a2 0x187a08bc203000e 0x95c177411f877a))) (q (q (w 0x24c00685f304a2 0x3d42f0856f0132 0x98409e40998aa6 0x2642e580f50bc2) (w 0x47c049809e826f 0x2642e5856f01d2 0x10d428b4093826e 0x154c2b78461021e)) (q (w 0x42049c0930133 0xab44c2842f15c6 0x129c16b818b0c92 0x34400685f30bc2) (w 0xd7437a8902813f 0x27c233811f8c3e 0xcc204fc0090b96 0x84c0e5818b085a)))) (q (q (q (w 0x8dc23784690c3e 0x27e0498009013e 0x2e3420c8b5b05c5 0x119c08f85ca826f) (w 0x246c04f411f88d2 0x2408f409f826e 0x7143b6411f826e 0x187c21683788293)) (q (w 0x62c0a485cb08de 0x47c0cf81c901da 0x4dc0498009000a 0x4c41f3409f813e) (w 0x254404c80d10ade 0x2941c5820d0c22 0x72404980090512 0x154c54e856e823f))) (q (q (w 0x172c08f861f0bc2 0xab40ec411f8132 0x340f085f302fe 0x178455486490392) (w 0x1024076411f823e 0xe9c08f8005033e 0x4c600480930392 0x4c407683870785)) (q (w 0x72408f8005033e 0xaaa002c0090126 0x27c02d409381a2 0x87a002c005019e) (w 0x9e42a9409f81a2 0x47e068837e819f 0x642098c0d1142d 0x74008413781a2))))) (q (q (q (q (w 0x40a0a4c04701a2 0x2e41bd410381a2 0x53e06881b68173 0x68a0acc0d10375) (w 0x344265416581a2 0x41e068810682f7 0x422082c0d10209 0x344121410981a2)) (q (w 0x63e06881e68317 0x1c620c8c0d10489 0x11c00041a381a2 0x6ae02384c68003) (w 0x2732008c0d10021 0x34436f41b781a2 0x22e023808a8373 0xaa20ddc0d10e41))) (q (q (w 0x34425841c181a2 0x76e06884bc838b 0x12ca0b5c04702d5 0x11c11141e181a2) (w 0xe6068803883cf 0x72007c0d1001d 0x3441b8401d808e 0x85e068882e841b)) (q (w 0x15f208cc0d10231 0x344026421d81a2 0x87e06887dc809b 0x82111c0d106c1) (w 0x34402f402181a2 0x3441b54047808e 0x34606883c080bf 0x42120c0e90205)))) (q (q (q (w 0x142794243972a 0x19ec13982a4848b 0x5d45604261848a 0x9cc06287ab0726) (w 0x9140b381df0cf6 0xf24144800d04c2 0x16bc0298224818b 0x9cc020801105d6)) (q (w 0x8442798611172a 0x141d3838b0472 0x17cc0a885530222 0x17cc0888241018a) (w 0x15bc0528553018a 0x8dc03e40058512 0x316006823a80fb 0x4c2088c46f0321))) (q (q (w 0x2a3c099413188be 0xb60a2802c8267 0x16a0efcb5b00b5 0x86c2894211971a) (w 0x17bc2a7811d019a 0x4400683350bba 0x224235842d0862 0x16c0a883350046)) (q (w 0x16a066c4230636 0xb0c02d4015802a 0xcb40e580890636 0x47600683350046) (w 0x22418d842d012d 0xd1419a80230396 0x4a204bc32d023a 0x29b41ce8a1110d2)))))))) (q (q (q (q (q (q (w 0x1a40f780490622 0x3a418d800d0696 0x3b40fa83350046 0xf4214842d0786) (w 0x2d6a01ec097019a 0x16c232842d0632 0x44211803d0636 0x119408d40698862)) (q (w 0x17cc2e985f9067e 0x34211803d00d2 0x1df2034c00d06c6 0xcb440f80978032) (w 0xf601e80690642 0x16a034c2af00b5 0xa6c29f40cd959a 0x44208dc5630aea))) (q (q (w 0x2d40fa80570882 0x2b9418580071212 0x1df40cc812300b6 0x10b41d380c70032) (w 0x10c4008803d065a 0x52428440578852 0x4462de857b0b8a 0x2b3408ec20300b5)) (q (w 0x31c214811c8293 0xf419683a7085a 0x906569805a8477 0xd0409083850245) (w 0x64063834b0efa 0xcb41d3842d06ae 0xa1200cc057007a 0x48c5478357086a)))) (q (q (q (w 0x10b40e582fb007a 0x6411d83a707ae 0xd2c0904019865a 0x1940cc80e700af) (w 0x41c02641218032 0x48c1cc8397078a 0x31405a8110809b 0x15aa062c123020e)) (q (w 0x108c062855f00da 0x154218803d0012 0x64216812100ca 0x10c4008804d076e) (w 0x10b41a5812100aa 0xe9a00cc019007a 0x661968019012e 0x13656682131571))) (q (q (w 0x2d42e482350b75 0x3a410981230206 0x3dc21483c3009a 0x1742032c03d0032) (w 0x6407b80e901b2 0x10c40088429007a 0x4f404f85dc80db 0x4f42ef40979356)) (q (w 0x26ac0368097812e 0x6407b842900ca 0x158456c81f880cb 0x27e1e1804d00db) (w 0xf0c00483a104d9 0xf400c80f70852 0x244d580968013 0x10a404f8065076a))))) (q (q (q (q (w 0x10b400c80f7007a 0x147408785588013 0x6611684350aea 0xf631d81c10c9d) (w 0x16a032c42b0021 0x1b1402d40978cde 0x15841df8528813f 0xa8402d40c58bae)) (q (w 0x4463c985f081b3 0x5aa090c42f0021 0x7e6030813d839e 0x5cc14f42138022) (w 0x8b64c7805a82e7 0x39a11dc6c700b5 0x8342a941e383c6 0x1ffc0b9420d8ab2))) (q (q (w 0x133c2858173854e 0x43c28d851d13ce 0x1582087c00d0216 0x15d44f384cf02e6) (w 0x7f4106810f0ae6 0x340f1838f076e 0xe3c085869b0216 0xa0c1db410f83c6)) (q (w 0x78c0878173871e 0x43e0f184350216 0x420f1c4250021 0x4e4053420d8862) (w 0x4e411942618276 0x1f402d413b8276 0x43e087836284c7 0x16a0e3c1c70021)))) (q (q (q (w 0x7ac02d426d957e 0x4ee0a1813a83d7 0x600084e90651 0x45617482570229) (w 0x17a038c39100e1 0x62400841438406 0x9ce51e80068313 0x134a142c2ad03c1)) (q (w 0x7142b742878356 0x194c0b58176838b 0x4bc096815882ef 0x4be55c805a825b) (w 0x7ea0acc2a702f5 0xaec02d417b816a 0xa6e10e812083f7 0x176c09ecaeb0279))) (q (q (w 0x12409b429f8afe 0x4c1438154826f 0x117408e401382d2 0x1d240308904850f) (w 0xa1c00886150c8e 0xa1e2108427085e 0x3c44c3801304fd 0xa6c4918b9501e6)) (q (w 0x160c1e5823700ea 0xa1c0f540138bd2 0x552143c4270406 0x10b4143415589a6) (w 0x3fe07f805a850f 0x1084323842f0425 0x117415d862f0b32 0x18540fc86468427)))))) (q (q (q (q (q (w 0x1782153c62f0b32 0x4f62ed857f027a 0x109c101821300b5 0x174c00985f08427) (w 0x1aaa009c4270426 0x5bc3618b1d050a 0xa9a109c0130842 0x79a0edc01103b6)) (q (w 0x45c04081cf0afe 0x10840ed8ad5007e 0x84c213842f0022 0x6ac0b48154807f) (w 0x3c4059827f029e 0x22414d8b9501e6 0x17a40c0892302de 0x160c2e985f100ea))) (q (q (w 0x109c1e58013007e 0x4e2168363046e 0xa1c009816f0ce5 0x1a2009c4270482) (w 0xfe009841f0406 0x4203aca4f0021 0x16c2f083af053e 0x10a4009803f055e)) (q (w 0x47400982af0296 0x16a01fc013055e 0x4c157803f158a 0x4c5a0805a807f) (w 0xf6009803c81e3 0x1562040c08100c9 0x16a079c5e701de 0x184032414f8cea)))) (q (q (q (w 0x4143a381e282ab 0x20432441698636 0x179c56980a302d2 0xf601e80f30636) (w 0xaa040c1550209 0x2a4044853d071e 0x174408180a5016a 0xf601f80f3007a)) (q (w 0x1602033c0670021 0x72c05b80c3065e 0x10ac56e40a38512 0x2de18d85d70486) (w 0xcf419980350001 0x21c07e80b30752 0x28c044871f016e 0x2b742ee857f01d2))) (q (q (w 0x618d85d7091a 0x4082874700c9 0x4c0788add0636 0x1ba000c03f007a) (w 0xa2405f8557042e 0xfc00980ef012e 0xf400082ad091e 0x7d40ec817e806b)) (q (w 0xab40a8848f1422 0x42478035012e 0x601e803f0026 0x42dd81370bc9) (w 0xf400086750526 0x3bc2a440018026 0x42f480810ba6 0x41d180ff0852))))) (q (q (q (q (w 0x5aa000c3630026 0xd60e78013825a 0x58a01ec26b01bd 0xe4419c403f8722) (w 0xd6030803480df 0x1da040c0d70111 0x48203bc0a501ba 0x1de03b80878e7a)) (q (w 0x52c164800f0bc9 0x162007c00d05ca 0x16ec2a282790946 0x34007805985f2) (w 0x2d439e400f82de 0x4400780890147 0x6a42a2400f885e 0x3c059c5c10b76))) (q (q (w 0x3e006842f0022 0x2de2a289c704f1 0x1c404480a30165 0x3c006842f0022) (w 0x22405a8086801f 0x34007805900ee 0x4944cd400f885a 0x1de1cb84a280b3)) (q (w 0x164294810d0a8d 0x74c2378240810f 0x3c1da80a3821e 0x52a007c427001a) (w 0x88c2e340c3959a 0x30e00680c281af 0x22a06ec429121d 0x1740c8818b0442)))) (q (q (q (w 0x61a018c03102a6 0x286c019819d0356 0x2bc05880fd059a 0x41a019c011043a) (w 0xca018c1030062 0x17742bf83fb0856 0xce00685bb001e 0x175c0198b9500c9)) (q (w 0xce00780c30852 0x2940bd82890111 0x192019c00d0066 0xce21480330e7a) (w 0x34019810f025d 0x4340de405d801e 0x22e02e803301c6 0x42414784330e1d))) (q (q (w 0x10d4487809908aa 0x74c05a800f0116 0x3401983b5021e 0x10ac008842900ba) (w 0x123c57f81bc8117 0x1740198059010e 0x13412040338116 0x3c00680330786)) (q (w 0x16a019c67f001f 0x2e2019c03302be 0x3c11d404d86ba 0x21e03e81b880bb) (w 0x482036c6c700d9 0x2f805e 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136352328269855),(2,1080982120619196528),(3,15704932475),(4,1695883),(5,98967590600843),(6,1581239),(7,12953534495),(8,1425454),(9,30225543783293934394138638),(10,126458199490590),(11,7919788062),(12,1015841),(13,842273745229897842),(14,30225543778783187941187601),(15,72543150100206415264432159),(16,15704440862),(17,102816619053134),(18,8633913991687494156302),(19,62870636635062723996123271),(21,118761685434482),(22,936854836707852433),(23,8522904727640879882257),(24,2393606614691834101841524385112086),(25,113812407009335),(26,34155844108748123940323359),(27,9150602976892342558834),(28,62266394973562410019053594),(29,136355146326136),(30,1121514516997644435),(31,9187523510829668032686),(33,846779546564911218),(34,549502933797789726),(35,2393606614692904121077043770417174),(36,12886425661),(37,2914833287466285522969),(38,118761685459091),(39,842273747646120104),(41,475426103545983900172021776518),(43,13893116057),(44,16174817433),(45,999542),(46,1116998822943211575),(47,8188223543),(50,1925166),(51,79724190687278),(52,136354877882483),(53,62871116281949231200190600),(54,1117021362931032094),(55,136905372655731),(56,136904701567090),(57,16711688345),(58,792727002435403815),(59,16711688337),(60,118209714733110),(61,614083246332735893521032347799),(62,126456320417847),(63,16711999703),(64,117660227420263),(66,16711630971),(67,8486340012164145569847),(68,14362820694),(70,9187320822454533054599),(71,842266599142613106),(72,1121496924475826326),(73,136355548913776),(74,14429413491),(75,136354878636154),(77,124255217016946),(78,797193762584780842),(79,136353804140574),(80,1859759),(81,128655343149089),(83,124259243802738),(86,128653062004760),(89,62266542718633644600328223),(91,62266394590738300757344287),(94,67078128672815),(96,968374535333167168),(98,62266542583543798929244207),(99,126457998655607),(100,6457139642003507781767),(102,126456052007027),(103,8854941590976591028238),(104,16711630966),(105,128656685883470),(106,16645005501),(107,1035927978041565238),(108,126458199490675),(110,129202280325135),(112,1121523315305283751),(114,1121522757898084399),(115,10201727009),(117,1035930181091385402),(118,124258908258418),(124,1017889391081611367),(125,810745250981281825),(128,1053968765031506022),(129,17594266632214),(130,17594266632206),(131,17594266599438),(135,1761313),(136,8633941019883402027051),(137,8634112167668318134343),(138,58337607564875981765623830),(139,1080992565711298672),(140,1080992565912584250),(141,864753254016483358),(142,15704440947),(143,292766964819165209),(144,1892398),(145,14362787926),(149,80273610948643),(152,4464575984431777832985),(153,8486430115491096485970),(154,91819019944070),(156,98416089710726),(157,1116972981198831730),(158,594273485399174246638800863263),(159,92918531571846),(160,95117554827398),(161,15704416311),(164,128658296979571),(167,136354878374010),(168,14430134386),(172,103908211294240),(173,1080977167783157775),(176,864791192133902366),(178,35737886392352),(179,102816485367922),(182,134155586650226),(183,15503908978),(184,963881381267652723),(185,118208238657650),(186,118760209195161),(187,326702976636968838868216727473602678743054),(188,134155586912370),(193,126451823632439),(194,15771598926),(196,102815948431406),(197,531455546046595094),(198,3209945155602215018513),(199,35738154893344),(200,531454995955236886),(204,12886081569),(205,842273747645841542),(207,842271545871089778),(208,15705333875),(209,562985691307573277),(210,64684246648816068347559967),(214,1116976274834137118),(215,819738705199775883),(216,136903090692231),(218,69520134538887693346193522),(219,391830761847857166),(220,68727396507755),(221,355801964828868625),(224,8188272743),(225,136904768684147),(226,1080930988899229726),(227,792727004046802990),(228,14161174642),(229,118211057238130),(232,134704335839346),(233,14362001441),(234,15704973435),(238,102816619585650),(239,1080990362594336880),(240,1040393640692121632),(241,1974318),(242,131949382221854),(243,2494983993135695768517623094181919),(244,963875881360449600),(245,1116998268892373056),(246,1017928977057505394),(247,136354610167922),(248,1116998272919207993),(249,7600896311467748999200),(251,842273746773524594),(252,279804674938864631319263182879),(253,1117005965473767502),(254,16711819379),(255,819738698756382743),(256,824242854582894622),(257,15704481907),(259,69520134538887693346340978),(260,1121499123901980838),(261,7718363195),(262,1695790),(264,1080990368768409712),(266,1121520564580032626),(268,6899902034917157068915),(269,292766414593564689),(270,355810211233259546),(271,131957099773982),(273,8188223591),(274,6936818041062712983666),(275,134152365400178),(276,6641602578039986987039),(277,9150602976892477169778),(278,12483215390),(279,6936818045460558168178),(280,510089330233120222221636468767),(281,1117016964482875506),(282,7919722555),(284,118761685311602),(286,134155586953330),(287,132503701987442),(290,131950657454192),(293,842274297670066290),(294,7121289991996908454002),(302,8486470650642897944723),(303,475423986523432632772171399199),(304,968354193495605362),(305,126456320442423),(306,968375087236792473),(307,846779546565165170),(308,508942496047685664),(310,136354877882398),(311,869290946692645017),(312,1121502422638174368),(313,8633630217082751082527),(316,265729972281516046),(317,15638126706),(318,1121498023584948377),(321,14430118002),(324,14429634674),(326,1062978718233084019),(328,136901547155571),(330,292766964349526048),(336,126458199466099),(343,136354877857907),(344,7083837987118360289294),(345,1035941171979771982),(346,4169428079254035619857),(351,71031291772857637833588850),(352,869297544567668850),(354,55310754540297489769226254),(355,1035933479626268736),(357,579418204780693711235117564019),(359,869297544567799922),(362,12886147105),(363,124257096065138),(365,74960300722629581623836786),(366,72544183180948034036293662),(367,118207768748146),(368,842273747377414258),(370,136351656632435),(371,8523364138790316728434),(373,842273747041992818),(374,70730056581745549841088627),(383,1053955575052951699),(384,846779546565034098),(385,1121523862913581171),(386,113254932684861),(388,117657945956491),(389,128655075270710),(390,842273745968218226),(394,1121514514984001650),(396,69520097325599434847150112),(397,13893034107),(399,69521204589650608743833750),(403,102816619323506),(411,1080899648455303200),(413,35968753227335446456164366),(415,68727396507707),(419,72542633375163836296192038),(420,8486466146491433795616),(422,1058448729051324530),(429,1080969476168351805),(433,1572897),(435,1499169),(436,1121528812863414441),(439,531473140380483606),(444,8634044613675988369522),(449,9187564044322335940742),(452,13893034102),(462,136904768413849),(463,1035941172181098574),(469,869283242459783191),(470,1035941176207663182),(474,12214255649),(476,126458401308791),(477,136903627767968),(481,15705358563),(482,117659959230487),(483,124259243548786),(494,70729761343726589921583118),(500,4169428079254035374094),(538,1253521),(570,1121502421832769696),(572,549504033309073455),(593,14497095825),(598,1121502421430042769),(609,7600923345158597246998),(616,7969961829223347151000),(620,864793944873386138),(622,80273610948709),(626,4464621008333423632416),(629,80273610948638),(631,1035908187906162790),(633,1080944184179867760),(643,842269349062525062),(672,391845605254864921),(707,927821796849270862),(710,98968060395688),(711,8633923006042299809964),(727,102816284008587),(809,1080969473349263407),(825,136353804632183),(826,136354878374007),(834,819740354534367366),(835,544997684231585830),(854,1117005969500332110),(855,4353823459647710224415),(856,117659958960158),(861,129206710657163),(866,136353804115998),(868,136351656632350),(892,1035941169831927838),(894,128649974521917),(900,216198623187427342),(903,126456320278555),(907,292759816382890001),(910,16712007864),(913,1121515614361501830),(922,9150639008432972570679),(926,7600896253739697168406),(937,4353895502396998934550),(943,118211057508499),(950,8633918497494601515146),(954,869298093920878737),(966,968389382498336903),(973,136903627563143),(974,136904701575352),(975,106115020226720),(978,1121499123834839191),(981,869297544030929050),(989,103915862581386),(1005,126450682568729),(1013,1080969472007086127),(1014,1121502422705234089),(1022,118761685926023),(1023,106115490029721),(1026,8486331036855090659496),(1033,247715023680618510),(1034,9150548930945954291766),(1041,106114684625049),(1058,136903627784376),(1074,102816485294234),(1080,972895730301067417),(1091,3210089279036695240729),(1093,1121523865061089449),(1096,128107601912018),(1122,127005807689782),(1131,105565801308337),(1147,4169256924873861890073),(1149,1085473625619234989),(1150,15638126742),(1152,16108069053),(1156,391843406298734606),(1159,113259361722383),(1163,968374537145409671),(1165,131953878499355),(1169,927847080649941007),(1174,7121253958802984001682),(1192,1053957775351300234),(1197,98967590625448),(1198,1080943078694838302),(1199,1974499),(1207,927840490828922958),(1211,7969961829223346929810),(1214,7114375198),(1218,549472143847800858),(1222,68723839311902),(1223,12483256350),(1237,128655343706227),(1249,963870386016215063),(1251,927841582420713487),(1256,508942495779250208),(1293,463901001410535438),(1306,869297544030847121),(1317,136903694680233),(1324,14496825489),(1328,4612194960923368480800),(1329,833234654902837280),(1334,16711811232),(1344,136904701304985),(1346,103916131229862),(1357,62264992764290038153609247),(1368,129204831051806),(1369,131957099815024),(1372,126458199982199),(1383,8892199937224146821292),(1385,15704998011),(1388,128655343706142),(1393,8855491099955487432747),(1394,15704481822),(1453,1080990362393010288),(1474,117655999504470),(1479,1080992568866095151),(1482,355810211233259542)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573632 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x286a045c08504c5 0x15d204cc95d121e 0x3c2b0856f067e 0x55c008407d80fa) (w 0x2c60ca8010815f 0x4205cc15d0021 0x18c00840c38326 0x37e0df801080c7)) (q (w 0x81a050c0a10021 0x86400840e38366 0x3ce496801081e3 0x4207ec2270021) (w 0x1fb400840ff922e 0x4360d983828213 0x130a096c1b31009 0x6cc012412f8366))) (q (q (w 0x4de0d9825c804b 0x1db20a5c7750021 0x14c00841558366 0x55e137801080a7) (w 0x420aec1b30b1d 0x6cc0da415f8b5e 0x5a60d9831e82c7 0x420b5c2bf0021)) (q (w 0x141c008417b85c2 0x606112801082ff 0xfa064c0c90021 0x11d4008403f8366) (w 0x61e08781d28023 0x1f6213841f00f9 0x17603e8ad300b9 0x15b403b802f0a05)))) (q (q (q (w 0x3c2b085670ade 0x174045807d0066 0xbc210808a805f 0x34007855f00ba) (w 0x15ac1058560801f 0xce0078001005f 0x42b5841f0389 0x3c000898f001e)) (q (w 0x22c00780010ae6 0x15bc530857480bb 0x64e0fe83ba80fb 0x17a02ec42700b9) (w 0x13202fc05d1356 0x4840754195872a 0x3ac02e811881d7 0x21c2ef40eb846e))) (q (q (w 0x48a043c05d0bce 0x16c237811980e2 0x2b4c27285e5010e 0x17402f823701d6) (w 0x28c2f0800f0ba6 0x174036408780ba 0x60a02ec00f0002 0x172036c46f0232)) (q (w 0x8dc02e806d01a2 0x17202fc08700be 0x17602f84210116 0x15ac2b9831b0381) (w 0x3c000805d0abe 0x1b6042822280bf 0x147a043c00104d9 0x3c043408b84f2))))) (q (q (q (q (w 0x28e0078110810f 0x174202fc42d00bd 0x16ec2de8a6100ba 0x1742e5800f076a) (w 0x17ba075c423041a 0x17c042800f0446 0x21423c820c8223 0x119418c411980be)) (q (w 0x91410681110232 0x24075805f0362 0x466111856a8223 0x13ba0c1c0d100bd) (w 0x6c400482d701f2 0x10a41e1805f01d6 0x17e21681830222 0x3aa07cc04904d1))) (q (q (w 0x17e211805f06ce 0x122201fc3ed007d 0x23f40e140eb94c6 0x1b40194111871a) (w 0x15ac387810280db 0xcc08880a500da 0x60e21a834880db 0xcc042806d01b1)) (q (w 0xe421a89c280db 0x22455c80ef008e 0x157c2e080790a8a 0x17c02e85bb0af6) (w 0x2244124871c81df 0xe341448151014e 0x21c040819d8142 0x2b62040c06d01de)))) (q (q (q (w 0x204042800100ca 0x86c2a74081801e 0x6740c1851303ae 0x15ac2f785dd0002) (w 0x17400780810b8e 0x674108408180da 0x172c2b78001010a 0x1b402e800f0102)) (q (w 0x158c49182b080db 0x20602f800f0ba6 0xd2019c0d10065 0xacc2b585ef0c4e) (w 0x3c019846516b6 0x158a019c06d00be 0x3c000856100fa 0x1f6068806d006b))) (q (q (w 0x1b402f813d0ac1 0x3e2077c06d0102 0x56c06740f9801e 0x3e4077806d00be) (w 0x1f40f2806d0102 0x1b609080338066 0x1742dd82351189 0x109c56c407d8066)) (q (w 0x3c000856308f2 0x3be2138032819f 0x33e01980cf00d9 0x33c02d80ef022d) (w 0x1b203ec0d100fa 0x2dc2af4035806a 0x2de02f805d0b76 0xcc21381a1007d)))))) (q (q (q (q (q (w 0x1f4233808900da 0x1c401940cf806a 0x1522067c0cf006a 0x174c2b1852b0a82) (w 0x18404540f9801e 0x9a407c408b910e 0x33c044800f0092 0x7a024c43500da)) (q (w 0x17c00785630146 0xb7419d83dc803f 0x3c32980cf0112 0x109c024805f121e) (w 0x28e03e806d0066 0xd0c1db8a810251 0xd4019800f0146 0x28e024806d016e))) (q (q (w 0x17c296818d0a1d 0x221c2988012816f 0x9402f890f016e 0x243c00f80a30736) (w 0x17c00780490ca6 0x1b421380cf0112 0x2612009c033006a 0x129c007891b06b6)) (q (w 0x3bc571807d0bc2 0x8b2009c06d0026 0x4009810f0d8a 0xe6c52c401f801e) (w 0x3c0cc402585aa 0x42c00780250026 0x2b62009c013003e 0x40098087083e)))) (q (q (q (w 0x60098421001e 0x4a00fc1e30025 0x5a412940258842 0x1740594033817e) (w 0x344000403580be 0xce13b80328093 0xcc044846b01c9 0x20401a83690092)) (q (w 0x4c000801f0736 0x3c07285ee8027 0x29439e403388ca 0xe3402480330056) (w 0xce02f801f0002 0xd602f800f0461 0xd4062808b03e5 0x224009801f00be))) (q (q (w 0x9ec07540138066 0x15841c6802f0aea 0x4009800f0ac6 0x40428013002a) (w 0x60078363004a 0x3c4165400f8516 0x4e0008865054a 0x200ac2050001)) (q (w 0xadc000401f82ce 0xbe0cb8000804b 0x2019c0b10001 0x3dc0004035833e) (w 0x17607a80008093 0x202fc29d0001 0xa8c000406d8532 0x206152800080fb))))) (q (q (q (q (w 0x2042c1dd0001 0x30c00040878312 0x22e15c80008113 0x2051c20f0001) (w 0x7b400040b1852e 0x2de3d580008167 0x2061c1f70001 0x23c00040c581c6)) (q (w 0x33e10a8000811f 0x2068c22b0001 0x1aec000404f809e 0x3ae133800081c7) (w 0x2077c8fb0001 0x4dc00040f1946a 0xde01b800081eb 0x207bc2db0001))) (q (q (w 0x10c00040f985ce 0x45e26c80008087 0x209bc1550001 0xbfc000413d85d6) (w 0x5760ae800082ab 0x20b3c3010001 0x8c0004169847e 0x57e0af80008047)) (q (w 0x20c1c2090001 0xc3400041898f4a 0x65e1178000831b 0x200dc01b0001) (w 0x58c0004199849a 0x676160800082c7 0x20cfc2cf0001 0xd34000416b82d6)))) (q (q (q (w 0x6ae13880008353 0x20d9c8650001 0x92c000417b82f6 0x5fe0bf8000836b) (w 0x20c0c1810001 0x234000419b8336 0x6f63af8000811b 0x20dfc3270001)) (q (w 0x3c0184001800a 0x3e0328148800b 0x5fc01a81c901d9 0x123412d85f88063) (w 0x7060a881ee8293 0x24240c8805500e9 0x7540344075816a 0x9d405781828323))) (q (q (w 0x1940ea805a815f 0x2e400d81c68387 0x57c15e8141034e 0x2c406a80fc8037) (w 0x17c003805a8173 0x11b402d405f8cea 0x5062af80fd8ad6 0x236043808d02fd)) (q (w 0x4720afc0650025 0x8340af86750066 0x57e101814e8067 0x7bc1e180e302d5) (w 0x5ae0a8838b0ffa 0x4ca018c0890061 0x19d410f8075102a 0x3cc00588230246))))))) (q (q (q (q (q (q (w 0x6cc0b5820d016e 0x4e40f1835703ea 0xf0c0188081011e 0x204029803300ca) (w 0x60403283c30062 0x242418541338066 0x4cc02a805b15ca 0x1940b581230cea)) (q (w 0x60406a81790066 0x15601980650786 0x2b9408986af0615 0x5ac0918675029e) (w 0x154001895106ae 0xce019820d00ca 0x5b202ac0250ffd 0x35a06ac0b101aa))) (q (q (w 0x88c28940d78406 0x80c08c41138406 0x4ce032815e8233 0x17e032805f0065) (w 0x87c01c81270295 0x14fa09cc6750246 0x5842b185750346 0x1eec09c414b8ae6)) (q (w 0x12410680e90466 0xcc02f81c1033e 0x17e09980650786 0xe408184350789) (w 0x40e09180e90073 0x17e201cc0390245 0x52439a4139891a 0xf0c0e081028293)))) (q (q (q (w 0xcc099820d00ca 0xce0f1805f0296 0x17e08580b90331 0x55c07383530059) (w 0x67402f80810b1a 0xd8c08581990116 0x7ba019c0330266 0x19409983c30742)) (q (w 0x444ad40338066 0x44a008c0870356 0x4409383ab0376 0x83408c80d7073e) (w 0x4603282030066 0x194008820d0025 0x1c063805a8023 0x256c08480b101da))) (q (q (w 0x284032819d010e 0x17e0a888448027 0x2b9403ac0750615 0x2040fa806500b6) (w 0xa0402f81231572 0x2040ce80b70b1a 0x4c047808101e6 0x460198011033a)) (q (w 0x2941e2838d0055 0x23e1c682388027 0x7d403680f30229 0x19402d80070616) (w 0x44050809b019e 0xcc00780730026 0xee406389768163 0x26c03980b11572))))) (q (q (q (q (w 0x3c00880330142 0x29b406d84d08023 0xa24053805f0506 0x60202fc38d02a2) (w 0xc044804100a6 0x12040e883a712a2 0x1941068117062e 0x9a001c0a1019e)) (q (w 0xc406f895b00a2 0x9e05080870112 0xaf446b802900d5 0x45c013807d00a6) (w 0x18c0338034804f 0x256a013c117004e 0xa6043827d1496 0x235c0fa807500b5))) (q (q (w 0x4a4014821f00fa 0xc1db8117004e 0x33c03281e30022 0x28402f8ab90246) (w 0xcc1cb8033001e 0xd404780388007 0x83407483a101da 0x3c00180490142)) (q (w 0x1142b740118066 0x1144008856d15ca 0x1940f183a102f2 0xe001800f0142) (w 0xd8c03b807301cd 0x14b2001c0330006 0xa42007c305023e 0x1940c84011848e)))) (q (q (q (w 0x3540b340278006 0x1941e18003004e 0xa4034813c8053 0xa6001806503aa) (w 0x256c0df803d01b1 0x1940ea8087011a 0x71a018c003015e 0x5c417680410022)) (q (w 0x62402781a70222 0x2bc03e80810146 0xc0148031027a 0x1ea008c065041a) (w 0x341278255150a 0xdc04d80f68053 0x1941e18003004e 0xa2019c0110112))) (q (q (w 0x25c07f8135027e 0x214075809b02f6 0x440ea83c3004e 0x9e03280030066) (w 0x70c00140298062 0x17402484ee8063 0xc4150846501fe 0x6a018c0110006)) (q (w 0xc407580cf0136 0x4403283c3001a 0x6e0148003004e 0x324094819301b1) (w 0x75400680490336 0x9dc008802900ca 0x2bc0278291048e 0x6c0018027010a)))))) (q (q (q (q (q (w 0x24245c240038242 0x5f404e4011812a 0x4403081848037 0xc066848b0406) (w 0x1744066848b0aea 0x25ba008c0cd0916 0xa32013c4ad01e2 0xa014c32f005e)) (q (w 0x109c0084031972a 0x9e0d580268067 0x15ba019c0330285 0x7428440358372) (w 0xb9401f8122803b 0x68400181b908ce 0x109c2e885c90b96 0x4601980110842))) (q (q (w 0xbc014890100f9 0xb145ca40298092 0x1a2017c1cf00c2 0xfdc4454033812a) (w 0xe60608110806f 0x137409581f909e5 0xa401c879b0b0e 0x109c019800301ea)) (q (w 0x1fac0f340298022 0x167431886170bf2 0xa8402d80030916 0x109c008800d0052) (w 0x15ac23280168053 0x7ea00bc4270052 0xfc0014029805e 0x2ac21a852a8067)))) (q (q (q (w 0x7a42f5810702ee 0x342c185ed0066 0x4400b82030342 0x44017800300c2) (w 0xc140f0402f8006 0x44006802f0bd2 0xbe00b8003171e 0x5c101800d03d5)) (q (w 0x440148011005e 0xbc00b82030006 0xf6400a83028053 0xcdc12b818304a2) (w 0x17cc0018107014a 0x56c0ef8093001a 0x80c00180110052 0x3408d4015802e))) (q (q (w 0x4400180150ade 0x47200bc421002b 0x1bc1504029883e 0xa600a80170052) (w 0xabc08e841f0029 0xe2400ac029002e 0x10b400a40178022 0x3d400484ee8053)) (q (w 0x5c23280290542 0x4400a81b10006 0xc6c0148068802f 0x4600b8011002a) (w 0x5629e84350a39 0x119c02d848b0031 0x60a008c011030e 0xcac0de401784ee))))) (q (q (q (q (w 0x16f402585e88033 0xa014c52b0ac6 0x3a40c6402f93a2 0xc5ca8105014a) (w 0xc03080110046 0x157a019c0110046 0x183201cc52104b2 0xa4001403d800a)) (q (w 0x7fc03c89c28053 0xfe0088003172a 0x18341d681ff0009 0xc008803f0b82) (w 0xa241e2403f884e 0x15ac0a9818b014a 0x4401f855f1562 0xe2020c4270006))) (q (q (w 0xd8c0148041007e 0xa401985628053 0xbc20f856e8073 0xdc0df8722805f) (w 0x6b40628163036a 0xe4019802f04ae 0x4401484270006 0x271c083402986c6)) (q (w 0x16a01bc46f005f 0x5540d7403981a6 0x2f201fc28906f2 0x1060018b9501a6) (w 0xc2022c0ad00b5 0x16f42f4804983fe 0x16f40ff812e8097 0x14e0ff8b94809f)))) (q (q (q (w 0x440278079001e 0x104025400f8006 0xdc00783c50052 0xc0078123078a) (w 0x1c42b5400f86c6 0x8436486b108da 0xa4007855f0022 0x2144af80a6801f)) (q (w 0x3c0878032806f 0xde00880368083 0x10a020c0410ac5 0x2e3c07c84eb02b2) (w 0x401981cf037e 0xc0878011006e 0x6014800f0082 0xc0c68309026d))) (q (q (w 0xa01bc011010a 0xd8c0088023043a 0x3c000803701d2 0x46c2b740418052) (w 0xe8405940438006 0x4416a804312be 0x104014800f006e 0xc2c02d40018002)) (q (w 0xa6008816e801f 0x17bc054846d0009 0xde2b1852b0b7a 0x2020c4290001) (w 0xdc0014043885a 0x4400083350046 0x15ac0988572806f 0x23dc55980bc8097)))))))) (q (q (q (q (q (q (w 0x11bc022846f0006 0xf1c1c88976808b 0x4419a802302a2 0xdc022800e809f) (w 0xf0c02781231572 0x419a80230082 0x421180430022 0xde0218036808b)) (q (w 0x10c02083c30381 0x2f202ec011008a 0x8c33a800304e6 0x1040078011066a) (w 0xdc0f8805d0246 0x8c02280430cea 0xde0088001066a 0x54400c878d09d5))) (q (q (w 0xf1402d8ae50012 0x15ac0a9818b014a 0x10c33a80370abe 0x8c001804503e2) (w 0xb540088001066a 0x72c20283c68003 0xac11c89770d0a 0x440a88001001a)) (q (w 0x445ca803c8013 0x6dc29340198006 0x22015c55f138e 0x49c01340098716) (w 0xf1400c4027921e 0x109c00680091572 0x1dc28140198002 0x159c2b5856f056a)))) (q (q (q (w 0x48c21380030032 0x420f800d0012 0xdc017855e806f 0x3400483c50006) (w 0x12c290402f8002 0x48c21380030032 0xbc000800d0012 0xc00481230056)) (q (w 0xc2004c001001a 0x9c08340198152 0x400180a90032 0x64029852c8033) (w 0x660008003001a 0x15d403f86b10069 0x1084004800d0ada 0x4c5ca40278002))) (q (q (w 0x3401380190b82 0x4e00880010006 0x11fc0778acf05d1 0x29c11e897700da) (w 0x5a4006803f02a2 0x440008b8f078e 0x18ea013c3c30006 0x2ae4023402b8202)) (q (w 0x171c0138123078a 0x3400c857b0b82 0x2400880010026 0x400681408033) (w 0x24009801915ca 0x6635680388027 0x64000800d0091 0x40098009001a))))) (q (q (q (q (w 0x170403c81a48033 0x4001800d0032 0x1b2401040198022 0x400680190043) (w 0x10b4004c0130012 0x7d43a9802a8027 0x2b9400380ad0152 0x10a40098003094e)) (q (w 0x6602d80078012 0x64013c04f1571 0x2421483c3001a 0x3400780130002) (w 0x9c00080090852 0x400684290786 0x53c007c0130012 0x1c000800d0026))) (q (q (w 0x440028002800f 0x9e00680788033 0x20541b7835703dd 0xf0c0138123078a) (w 0x3c33a80070852 0x3400880090026 0x14404140078002 0xb418e800b01f6)) (q (w 0x39c07884a306a6 0x2600080070216 0x67a005c7db0a65 0x42c008879f0036) (w 0x40068007076a 0x1c00580090006 0x940ae400b884e 0x39c0788009003e)))) (q (q (q (w 0x1c08580110006 0x982000c00b0002 0xc540a8819501c6 0x2422003c0110002) (w 0x12004c0031246 0xaf2002c123016a 0x65c0968147028a 0xc04882770176)) (q (w 0x109c00880850002 0x16f421480088017 0xa004c0070246 0x374384400f81ca) (w 0x421a80030ca6 0x4c2118a9a8027 0x109c001800f02a6 0x72009c001086a))) (q (q (w 0x4c00dc57b0b8a 0x421a80030012 0x1702003c0070246 0x171c28485cb07d2) (w 0x421a83468013 0xc2de85ef02a6 0x10a421385e9083e 0x134071813a8027)) (q (w 0x4416f838f02a2 0x10d454d401f8002 0x72012c0030002 0x942bd85c5086a) (w 0x48c21480010006 0x1e0038013003e 0x140c0e6898d0529 0x15d400084350006)))))) (q (q (q (q (q (w 0x1a1a003c0070ac6 0x15a406186f9029a 0x40d4801f0402 0x15bc2b98023066a) (w 0x109c2b58011083e 0xd8c003800b0066 0x11bc05e8002800f 0x4e163805a8017)) (q (w 0x8200ec1490075 0x4e42f8401f800e 0x59412b879c8043 0xe6c21a84210ca6) (w 0x1bf2012c0010006 0x63c38b8015091a 0x740148123016a 0x40658003004a))) (q (q (w 0x5600380210616 0x1400883c300bd 0x5401584a70022 0x1600180070616) (w 0x2d45ca842301a5 0x7044e881231566 0x541e18005003a 0x44001830b0042)) (q (w 0x160038ae5000e 0x6a00ac25f0245 0x10d409180150016 0x44002800300e2) (w 0x1402d400b8002 0x2e00580290ce6 0x4a00ac4350001 0x17a009c00b000a)))) (q (q (q (w 0x64007401d8022 0x48c55c801b016a 0xc00583c3003a 0x53c0098015000e) (w 0x1ac2005c0050016 0x3f4008805b00e2 0x14005855f003e 0x3845c7400586c6)) (q (w 0x5c1ce80bb021a 0xc1cd809104ee 0x8c19a80850002 0xcc002400b8022) (w 0xf7c068400f86c6 0x2fc13288710186 0x440428001071e 0x2c0ea809f0016))) (q (q (w 0x9b40078007000a 0x140ea800b001e 0x1640044005800e 0x49421a81730246) (w 0x1400680010022 0x1402b8000800f 0x1c0dc88c48013 0x5cc33985cb0ba2)) (q (w 0x164039800d024a 0x2400880050002 0x26401a897c800f 0x4940b986730aea) (w 0x4402c8073001a 0x10d4004890f000e 0x2e00180050002 0x22c1cc81750451))))) (q (w 0x242440980e90332 0x243c003800b016a 0x10d40b981230012 0x49400680110006) (w 0x800500aa 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h79 h95 h97 h109 h110 h111 h112 h114 h123 h125 h128 h184
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u46 := (R u110 Z2329 110)
  have u106 := (R u112 (R u110 (R u109 Z2356 109) 110) 112)
  have u102 := (R u112 (R u110 (R u109 Z2357 109) 110) 112)
  have u126 := (R u112 (R u110 (R u109 Z2358 109) 110) 112)
  have u78 := (R u112 (R u110 (R u109 Z2359 109) 110) 112)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u100 := (R (R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u102 102) u106 106) u114 114)
  have u36 := (R u100 Z1799 100)
  have u55 := (R u119 Z2806 119)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2573632 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1259,(R (R Z2724 u55 55) u181 181),Z4093⟩,⟨Z404,Z1438,(R (R Z3118 u123 123) u128 128),Z404⟩,⟨(R Z746 u143 143),(R u100 Z1777 100),(R Z3896 u78 78),(R Z746 u143 143)⟩,⟨Z1038,Z2223,Z3986,Z1038⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1290 18),(R u127 (R u119 Z2837 119) 127),Z4121⟩,⟨Z472,(R (R Z1496 u95 95) u125 125),(R u63 Z3233 63),Z472⟩,⟨Z820,(R u100 Z1850 100),(R Z3919 u79 79),Z820⟩,⟨(R u82 Z1103 82),(R u110 (R u109 Z2309 109) 110),Z4017,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1364 u155 155),(R Z2935 u185 185),Z4160⟩,⟨Z554,(R u63 Z1560 63),Z3317,Z554⟩,⟨(R u82 Z902 82),(R Z2006 u111 111),(R Z3942 u78 78),(R u82 Z902 82)⟩,⟨(R u119 Z1162 119),Z2525,Z4038,(R u119 Z1162 119)⟩⟩,⟨⟨Z320,Z1410,(R u63 Z3024 63),Z320⟩,⟨Z614,Z1644,Z3633,Z614⟩,⟨Z963,(R u109 Z2109 109),(R Z3965 u79 79),Z963⟩,⟨Z1215,(R u119 Z2639 119),Z4061,Z1215⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1265,Z2745,(R Z4101 u126 126)⟩,⟨(R u1 Z420 1),Z1446,(R (R Z3122 u123 123) u128 128),(R u1 Z420 1)⟩,⟨(R Z750 u143 143),Z1790,Z3901,(R Z750 u143 143)⟩,⟨Z1051,(R (R Z2249 u36 36) u48 48),Z3995,Z1051⟩⟩,⟨⟨(R u100 Z174 100),(R u82 Z1322 82),(R u127 (R u119 Z2846 119) 127),Z4143⟩,⟨Z518,Z1501,(R u63 Z3239 63),Z518⟩,⟨(R (R Z824 u78 78) u79 79),(R Z1877 u45 45),Z3924,(R (R Z824 u78 78) u79 79)⟩,⟨(R u82 Z1115 82),(R u63 Z2399 63),Z4022,(R u82 Z1115 82)⟩⟩,⟨⟨Z244,Z1370,(R (R Z2959 u123 123) u125 125),(R Z4164 u126 126)⟩,⟨(R Z564 u79 79),(R u63 Z1568 63),Z3327,(R Z564 u79 79)⟩,⟨(R u82 Z910 82),Z2027,(R Z3946 u78 78),(R u82 Z910 82)⟩,⟨Z1182,(R u34 (R u18 Z2551 18) 34),Z4045,Z1182⟩⟩,⟨⟨Z333,Z1423,(R u63 Z3031 63),Z333⟩,⟨Z618,(R (R Z1654 u95 95) u128 128),Z3665,Z618⟩,⟨(R u18 Z971 18),Z2175,(R Z3970 u79 79),(R u18 Z971 18)⟩,⟨Z1223,Z2665,Z4067,Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1274,Z2762,Z4110⟩,⟨(R u65 Z440 65),(R Z1469 u157 157),(R u63 Z3135 63),(R u65 Z440 65)⟩,⟨Z780,(R u100 (R u98 Z1828 98) 100),Z3907,Z780⟩,⟨Z1059,(R u100 Z2257 100),Z4008,Z1059⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1331 82),(R u127 (R u119 Z2852 119) 127),(R Z4151 u126 126)⟩,⟨Z529,Z1510,(R u63 Z3246 63),Z529⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1901 u97 97) u102 102),Z3932,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1126,(R u112 (R u110 Z2474 110) 112),Z4029,Z1126⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u102 102),(R (R Z1390 u95 95) u123 123),Z2965,(R (R (R Z298 u66 66) u78 78) u102 102)⟩,⟨Z585,(R u63 Z1573 63),Z3496,Z585⟩,⟨Z934,(R u112 (R u100 Z2054 100) 112),(R Z3956 u78 78),Z934⟩,⟨Z1192,(R (R Z2616 u55 55) u179 179),(R Z4049 u126 126),Z1192⟩⟩,⟨⟨(R Z347 u79 79),Z1427,Z3071,(R Z347 u79 79)⟩,⟨Z630,(R u34 (R u1 Z1663 1) 34),Z3756,Z630⟩,⟨(R u82 Z1000 82),(R Z2195 u171 171),(R Z3978 u79 79),(R u82 Z1000 82)⟩,⟨Z1230,(R u100 Z2690 100),Z4074,Z1230⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1283,(R (R (R Z2800 u102 102) u114 114) u126 126),Z4116⟩,⟨(R u65 Z449 65),Z1479,(R Z3199 u190 190),(R u65 Z449 65)⟩,⟨Z788,(R u100 (R u98 Z1838 98) 100),Z3915,Z788⟩,⟨Z1072,(R u112 (R u100 Z2267 100) 112),Z4013,Z1072⟩⟩,⟨⟨(R u65 Z221 65),Z1343,(R Z2911 u128 128),Z4156⟩,⟨Z542,Z1528,(R u63 Z3268 63),Z542⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1982 u55 55) u167 167),Z3937,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1154 u55 55) u151 151),Z2488,(R Z4033 u126 126),(R (R Z1154 u55 55) u151 151)⟩⟩,⟨⟨Z309,Z1400,(R (R (R Z3016 u106 106) u114 114) u126 126),Z309⟩,⟨Z596,(R Z1630 u160 160),Z3553,Z596⟩,⟨Z951,(R Z2089 u45 45),(R (R Z3960 u78 78) u126 126),Z951⟩,⟨Z1210,(R u119 Z2627 119),Z4054,Z1210⟩⟩,⟨⟨(R Z378 u136 136),Z1432,(R Z3094 u188 188),(R Z378 u136 136)⟩,⟨(R (R Z665 u78 78) u79 79),(R (R u34 (R Z1729 u2 2) 34) u36 36),Z3854,(R (R Z665 u78 78) u79 79)⟩,⟨(R u82 Z1011 82),(R (R Z2217 u111 111) u123 123),Z3982,(R u82 Z1011 82)⟩,⟨Z1239,(R Z2695 u114 114),(R Z4078 u126 126),Z1239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1260,(R (R Z2726 u55 55) u181 181),Z4095⟩,⟨Z405,Z1439,(R (R Z3119 u123 123) u128 128),Z405⟩,⟨(R Z747 u143 143),(R u100 Z1779 100),(R Z3897 u79 79),(R Z747 u143 143)⟩,⟨Z1039,Z2227,Z3987,Z1039⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1299 18),(R u127 (R u119 Z2840 119) 127),Z4122⟩,⟨(R (R (R Z510 u66 66) u78 78) u106 106),(R (R Z1497 u95 95) u125 125),(R u63 Z3235 63),(R (R (R Z510 u66 66) u78 78) u106 106)⟩,⟨(R u112 Z821 112),Z1852,Z3921,(R u112 Z821 112)⟩,⟨(R u82 Z1107 82),(R u110 (R u109 Z2311 109) 110),Z4018,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1366 u155 155),(R Z2938 u185 185),(R Z4161 u126 126)⟩,⟨Z558,(R u63 Z1562 63),Z3318,Z558⟩,⟨(R u82 Z903 82),Z2011,(R Z3943 u78 78),(R u82 Z903 82)⟩,⟨(R u119 Z1165 119),(R (R Z2537 u97 97) u114 114),Z4039,(R u119 Z1165 119)⟩⟩,⟨⟨Z329,Z1413,(R u63 Z3025 63),Z329⟩,⟨Z615,Z1646,Z3639,Z615⟩,⟨Z964,(R (R Z2114 u97 97) u106 106),(R Z3966 u79 79),Z964⟩,⟨Z1216,(R Z2644 u123 123),Z4062,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1267,(R Z2751 u125 125),Z4103⟩,⟨(R u1 Z423 1),Z1447,(R u63 Z3125 63),(R u1 Z423 1)⟩,⟨Z777,Z1792,Z3902,Z777⟩,⟨Z1052,(R u112 (R u100 Z2254 100) 112),Z3996,Z1052⟩⟩,⟨⟨Z184,(R u82 Z1323 82),(R u127 (R u119 Z2847 119) 127),Z4145⟩,⟨Z519,Z1503,(R u63 Z3240 63),Z519⟩,⟨Z830,(R u109 Z1892 109),Z3925,Z830⟩,⟨(R u82 Z1119 82),(R u63 Z2401 63),Z4023,(R u82 Z1119 82)⟩⟩,⟨⟨Z262,Z1375,(R (R Z2960 u123 123) u125 125),Z4165⟩,⟨Z565,(R u63 Z1569 63),Z3328,Z565⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u112 (R u100 Z2042 100) 112),(R Z3949 u78 78),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1185,Z2594,Z4046,Z1185⟩⟩,⟨⟨Z336,Z1424,(R u63 Z3035 63),Z336⟩,⟨Z619,(R (R Z1655 u95 95) u128 128),Z3704,Z619⟩,⟨(R u18 Z972 18),Z2190,(R Z3975 u79 79),(R u18 Z972 18)⟩,⟨Z1225,Z2678,Z4068,Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1277,Z2767,Z4111⟩,⟨(R u65 Z443 65),(R Z1470 u157 157),(R u63 Z3137 63),(R u65 Z443 65)⟩,⟨Z782,(R u100 (R u98 Z1829 98) 100),Z3912,Z782⟩,⟨Z1063,(R u100 Z2258 100),Z4010,Z1063⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1332 82),(R u119 Z2855 119),Z4153⟩,⟨Z530,Z1516,(R (R u63 (R Z3247 u55 55) 63) u191 191),Z530⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1906 34),Z3934,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1129,(R u112 (R u110 Z2476 110) 112),Z4030,Z1129⟩⟩,⟨⟨(R (R (R Z299 u66 66) u78 78) u102 102),(R (R Z1392 u95 95) u123 123),Z2966,(R (R (R Z299 u66 66) u78 78) u102 102)⟩,⟨(R Z588 u140 140),Z1606,Z3505,(R Z588 u140 140)⟩,⟨Z935,(R u112 (R u100 Z2055 100) 112),(R Z3957 u78 78),Z935⟩,⟨Z1197,(R (R Z2619 u55 55) u179 179),Z4050,Z1197⟩⟩,⟨⟨(R Z352 u79 79),Z1428,Z3085,(R Z352 u79 79)⟩,⟨Z632,(R u34 (R u1 Z1666 1) 34),Z3765,Z632⟩,⟨(R u82 Z1007 82),(R Z2196 u171 171),(R Z3979 u79 79),(R u82 Z1007 82)⟩,⟨Z1231,Z2691,Z4075,Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1285,(R (R (R Z2804 u102 102) u114 114) u126 126),Z4118⟩,⟨(R u65 Z450 65),Z1481,(R (R Z3200 u46 46) u190 190),(R u65 Z450 65)⟩,⟨Z789,(R u100 (R u98 Z1839 98) 100),Z3916,Z789⟩,⟨Z1076,(R u112 Z2268 112),Z4014,Z1076⟩⟩,⟨⟨(R u65 Z226 65),Z1350,Z2912,(R Z4157 u126 126)⟩,⟨Z546,(R (R Z1551 u78 78) u126 126),(R u63 Z3269 63),Z546⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z1983 u55 55) u167 167),Z3938,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1155 u55 55) u151 151),Z2499,Z4034,(R (R Z1155 u55 55) u151 151)⟩⟩,⟨⟨Z310,Z1401,(R (R (R Z3017 u106 106) u114 114) u126 126),Z310⟩,⟨Z597,(R Z1631 u160 160),Z3560,Z597⟩,⟨Z952,(R u109 Z2102 109),(R Z3962 u79 79),Z952⟩,⟨Z1211,(R u119 Z2632 119),Z4057,Z1211⟩⟩,⟨⟨Z400,Z1433,(R Z3096 u188 188),Z400⟩,⟨Z679,Z1746,Z3866,Z679⟩,⟨Z1021,(R (R Z2219 u111 111) u123 123),Z3983,Z1021⟩,⟨Z1247,Z2700,Z4079,Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1262,(R u119 Z2738 119),Z4097⟩,⟨Z406,Z1440,(R (R Z3120 u123 123) u128 128),Z406⟩,⟨(R Z748 u143 143),(R u100 Z1780 100),Z3899,(R Z748 u143 143)⟩,⟨Z1044,Z2233,Z3988,Z1044⟩⟩,⟨⟨Z146,(R u82 Z1316 82),(R u127 (R u119 Z2841 119) 127),(R Z4123 u126 126)⟩,⟨Z512,(R (R Z1499 u95 95) u125 125),(R u63 Z3236 63),Z512⟩,⟨(R u112 Z822 112),Z1855,Z3922,(R u112 Z822 112)⟩,⟨(R u82 Z1109 82),(R u109 Z2320 109),Z4019,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1367 u155 155),Z2947,Z4162⟩,⟨(R Z559 u79 79),(R u63 Z1563 63),Z3321,(R Z559 u79 79)⟩,⟨(R u82 Z906 82),Z2014,(R Z3944 u78 78),(R u82 Z906 82)⟩,⟨(R u119 Z1168 119),(R (R Z2538 u97 97) u114 114),Z4042,(R u119 Z1168 119)⟩⟩,⟨⟨Z330,Z1414,(R u63 Z3029 63),Z330⟩,⟨Z616,Z1649,Z3641,Z616⟩,⟨Z966,(R u34 Z2119 34),(R Z3967 u79 79),Z966⟩,⟨Z1217,Z2647,Z4063,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1268,Z2753,Z4108⟩,⟨(R u1 Z424 1),Z1456,(R u63 Z3126 63),(R u1 Z424 1)⟩,⟨Z778,(R u100 (R u98 Z1826 98) 100),Z3903,Z778⟩,⟨Z1057,(R u112 Z2255 112),Z4003,Z1057⟩⟩,⟨⟨(R u100 Z186 100),(R u82 Z1325 82),(R u127 (R u119 Z2849 119) 127),Z4147⟩,⟨Z522,Z1504,(R u63 Z3242 63),Z522⟩,⟨(R u18 (R u1 Z833 1) 18),(R u109 Z1893 109),Z3928,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1120 82),(R u63 Z2402 63),Z4026,(R u82 Z1120 82)⟩⟩,⟨⟨Z276,Z1381,(R (R Z2961 u123 123) u125 125),(R Z4166 u126 126)⟩,⟨Z573,(R u63 Z1571 63),Z3488,Z573⟩,⟨Z917,(R u100 Z2044 100),(R Z3950 u78 78),Z917⟩,⟨Z1190,Z2614,Z4047,Z1190⟩⟩,⟨⟨Z342,Z1425,(R u63 Z3036 63),Z342⟩,⟨Z620,(R (R Z1656 u95 95) u128 128),Z3706,Z620⟩,⟨(R u82 Z997 82),(R Z2191 u171 171),(R Z3976 u79 79),(R u82 Z997 82)⟩,⟨Z1226,(R u100 Z2681 100),Z4071,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1280,Z2768,Z4112⟩,⟨(R u65 Z446 65),(R Z1471 u157 157),(R u63 Z3139 63),(R u65 Z446 65)⟩,⟨Z783,(R u100 (R u98 Z1836 98) 100),Z3913,Z783⟩,⟨Z1064,Z2259,Z4011,Z1064⟩⟩,⟨⟨(R u1 Z212 1),Z1337,Z2859,Z4154⟩,⟨Z531,Z1519,(R u63 Z3265 63),Z531⟩,⟨(R u82 (R u65 Z859 65) 82),Z1958,Z3935,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1151 u55 55) u151 151),(R u112 Z2479 112),Z4031,(R (R Z1151 u55 55) u151 151)⟩⟩,⟨⟨Z300,(R (R Z1393 u95 95) u123 123),Z2977,Z300⟩,⟨(R Z590 u140 140),(R Z1628 u160 160),Z3517,(R Z590 u140 140)⟩,⟨Z941,(R u112 Z2057 112),(R Z3958 u78 78),Z941⟩,⟨Z1200,(R (R Z2620 u55 55) u179 179),Z4051,Z1200⟩⟩,⟨⟨Z353,Z1429,(R Z3092 u188 188),Z353⟩,⟨(R u109 Z663 109),(R u34 (R u1 Z1668 1) 34),Z3773,(R u109 Z663 109)⟩,⟨(R u82 Z1008 82),Z2200,(R (R Z3980 u79 79) u126 126),(R u82 Z1008 82)⟩,⟨Z1235,(R u100 Z2692 100),Z4076,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1286,(R (R (R Z2805 u102 102) u114 114) u126 126),Z4119⟩,⟨(R u65 Z452 65),Z1490,(R (R Z3201 u46 46) u190 190),(R u65 Z452 65)⟩,⟨Z791,(R u100 (R u98 Z1840 98) 100),(R Z3917 u126 126),Z791⟩,⟨(R u18 Z1077 18),(R u100 Z2269 100),(R Z4015 u126 126),(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1355,(R Z2933 u185 185),Z4158⟩,⟨Z547,(R (R Z1552 u78 78) u126 126),(R u63 Z3271 63),Z547⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1984 u55 55) u167 167),(R Z3939 u126 126),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1156,Z2512,Z4035,Z1156⟩⟩,⟨⟨Z317,Z1404,(R u63 Z3019 63),Z317⟩,⟨Z598,(R Z1632 u160 160),Z3613,Z598⟩,⟨Z960,(R u109 Z2103 109),(R Z3963 u79 79),Z960⟩,⟨Z1213,(R u119 Z2633 119),Z4059,Z1213⟩⟩,⟨⟨Z402,Z1436,Z3112,Z402⟩,⟨Z735,Z1763,Z3868,Z735⟩,⟨Z1023,(R (R Z2221 u111 111) u123 123),Z3984,Z1023⟩,⟨Z1248,(R (R Z2721 u55 55) u181 181),Z4081,Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1264,(R u119 Z2739 119),Z4099⟩,⟨(R u1 Z417 1),Z1441,(R Z3121 u123 123),(R u1 Z417 1)⟩,⟨(R Z749 u143 143),(R u100 Z1781 100),Z3900,(R Z749 u143 143)⟩,⟨Z1048,Z2239,Z3994,Z1048⟩⟩,⟨⟨Z173,(R u82 Z1319 82),(R u127 (R u119 Z2843 119) 127),Z4141⟩,⟨Z517,Z1500,(R u63 Z3237 63),Z517⟩,⟨(R u112 Z823 112),Z1868,Z3923,(R u112 Z823 112)⟩,⟨(R u82 Z1113 82),(R (R (R u109 Z2328 109) u111 111) u125 125),Z4020,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1369,Z2948,Z4163⟩,⟨(R Z560 u79 79),(R u63 Z1566 63),Z3325,(R Z560 u79 79)⟩,⟨(R u82 Z907 82),Z2021,(R Z3945 u78 78),(R u82 Z907 82)⟩,⟨(R Z1176 u95 95),(R (R Z2539 u97 97) u114 114),Z4044,(R Z1176 u95 95)⟩⟩,⟨⟨Z332,Z1421,(R u63 Z3030 63),Z332⟩,⟨Z617,(R Z1653 u95 95),Z3644,Z617⟩,⟨Z967,Z2170,(R Z3969 u79 79),Z967⟩,⟨Z1222,Z2652,(R Z4064 u126 126),Z1222⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1273,Z2755,Z4109⟩,⟨(R u65 Z434 65),Z1466,(R u63 Z3128 63),(R u65 Z434 65)⟩,⟨Z779,(R u100 (R u98 Z1827 98) 100),Z3906,Z779⟩,⟨Z1058,(R u112 Z2256 112),Z4006,Z1058⟩⟩,⟨⟨(R Z188 u66 66),(R u82 Z1329 82),(R u127 (R u119 Z2850 119) 127),Z4149⟩,⟨Z524,Z1507,(R u63 Z3243 63),Z524⟩,⟨(R u18 (R u1 Z836 1) 18),(R u109 Z1898 109),Z3929,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1121 82),(R u112 (R u110 Z2472 110) 112),Z4028,(R u82 Z1121 82)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u78 78) u102 102),(R (R Z1389 u95 95) u123 123),(R (R Z2964 u123 123) u125 125),(R Z4167 u126 126)⟩,⟨Z574,(R u63 Z1572 63),Z3495,Z574⟩,⟨Z922,(R u112 Z2046 112),(R Z3955 u78 78),Z922⟩,⟨Z1191,(R (R Z2615 u55 55) u179 179),Z4048,Z1191⟩⟩,⟨⟨Z345,Z1426,(R u63 Z3037 63),Z345⟩,⟨Z621,(R (R Z1657 u95 95) u128 128),Z3730,Z621⟩,⟨(R u82 Z998 82),(R Z2193 u171 171),(R Z3977 u79 79),(R u82 Z998 82)⟩,⟨Z1228,Z2682,Z4073,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1282,Z2783,(R Z4113 u126 126)⟩,⟨(R u65 Z447 65),Z1478,(R (R Z3198 u46 46) u190 190),(R u65 Z447 65)⟩,⟨Z785,(R u100 (R u98 Z1837 98) 100),Z3914,Z785⟩,⟨Z1069,(R u112 (R u100 Z2266 100) 112),Z4012,Z1069⟩⟩,⟨⟨(R u1 Z213 1),Z1341,(R u119 Z2891 119),Z4155⟩,⟨Z541,Z1527,(R u63 Z3266 63),Z541⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1979 u55 55) u167 167),Z3936,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1153 u55 55) u151 151),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z4032,(R (R Z1153 u55 55) u151 151)⟩⟩,⟨⟨Z308,Z1394,Z2995,Z308⟩,⟨Z592,(R Z1629 u160 160),Z3524,Z592⟩,⟨Z948,Z2064,(R Z3959 u78 78),Z948⟩,⟨Z1202,(R u119 Z2626 119),Z4053,Z1202⟩⟩,⟨⟨(R Z377 u136 136),Z1430,(R Z3093 u188 188),(R Z377 u136 136)⟩,⟨(R u109 Z664 109),(R u34 (R u1 Z1669 1) 34),Z3774,(R u109 Z664 109)⟩,⟨(R u82 Z1009 82),Z2211,Z3981,(R u82 Z1009 82)⟩,⟨Z1236,(R u100 Z2693 100),Z4077,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1288,(R u127 (R u119 Z2834 119) 127),Z4120⟩,⟨Z460,(R (R Z1495 u95 95) u125 125),(R u63 Z3232 63),Z460⟩,⟨Z794,(R u100 (R u98 Z1841 98) 100),(R Z3918 u78 78),Z794⟩,⟨(R u18 Z1081 18),(R u110 (R u109 Z2307 109) 110),(R Z4016 u126 126),(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1363 u155 155),(R Z2934 u185 185),Z4159⟩,⟨Z548,(R u63 Z1557 63),(R u63 Z3273 63),Z548⟩,⟨(R u82 Z901 82),(R u119 Z1994 119),(R (R Z3940 u78 78) u79 79),(R u82 Z901 82)⟩,⟨(R u119 Z1159 119),Z2513,Z4036,(R u119 Z1159 119)⟩⟩,⟨⟨Z318,Z1406,(R u63 Z3023 63),Z318⟩,⟨Z612,Z1643,Z3632,Z612⟩,⟨Z961,Z2106,(R Z3964 u79 79),Z961⟩,⟨Z1214,Z2636,Z4060,Z1214⟩⟩,⟨⟨Z403,Z1437,Z3113,Z403⟩,⟨(R Z745 u143 143),(R Z1770 u36 36),Z3895,(R Z745 u143 143)⟩,⟨Z1027,(R (R Z2222 u111 111) u123 123),Z3985,Z1027⟩,⟨Z1251,(R (R Z2722 u55 55) u181 181),Z4091,Z1251⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
