import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2522541 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 105565330604086) (lf 90119) (lf 90119)) (lf 15637815465) (lf 1504253957890457670) (lf 66528306159701)) (node (node (lf 5301723143) (lf 136354877866086) (lf 5301723143) (lf 5301723143)) (lf 91882494582086001678942224) (lf 9003002018649834406036) (lf 3285391)) (node (lf 100615582834823) (lf 16711606425) (lf 990912328639266970) (lf 3522881)) (node (lf 1318945) (lf 11806492703664571285536) (lf 128108608643271) (lf 3539321))) (node (node (node (lf 13355835527) (lf 1523770) (lf 13355835527) (lf 13355835527)) (lf 3288703019) (lf 16175079629) (lf 2039929)) (node (lf 11879456905) (lf 8855234388183685070992) (lf 118761685827734) (lf 3375385)) (node (lf 14563877015) (lf 33539064487963) (lf 105181121531399715324264476) (lf 3539279)) (node (lf 88521223381137) (lf 47834057990151) (lf 13282160193960348811304) (lf 85771570872336))) (node (node (node (lf 10403029131) (lf 119860592590926) (lf 10403029131) (lf 10403029131)) (lf 8707709976289488486540) (lf 63227757748243) (lf 1794235)) (node (lf 12013723795) (lf 133602945163411) (lf 66526963769369) (lf 3326245)) (node (lf 85232590957988797898440714) (lf 68723839311931) (lf 8265136760400524181660) (lf 3318163)) (node (lf 1482921) (lf 7047159881) (lf 139104396091597) (lf 100065759117336))) (node (node (node (lf 112710479126669) (lf 123159932829786) (lf 112710479126669) (lf 112710479126669)) (lf 96768768688294) (lf 6241820755) (lf 8658067577)) (node (lf 1237015) (lf 170427993702422) (lf 136903761928345) (lf 3359031)) (node (lf 85837127663781805736280076) (lf 139100906021045) (lf 12986944728738600517664) (lf 3285391)) (node (lf 100617059360903) (lf 120410416439435) (lf 16175145137) (lf 113260167282716)))) (node (node (node (node (lf 1204363) (lf 123157516910646) (lf 1204363) (lf 1204363)) (lf 32438747504683) (lf 13893198023) (lf 68727597867061)) (node (node (lf 96216999387275) (lf 2031736) (lf 96216999387275) (lf 96216999387275)) (lf 106114751783081) (lf 12617996333166656897094) (lf 3449251)) (node (lf 118209782145159) (lf 12953395353) (lf 68725987057755) (lf 3227973)) (node (lf 6509830173) (lf 12953460897) (lf 127558852821158) (lf 3391869))) (node (node (node (lf 7305658333200028598407) (lf 138550948364346) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315267629) (lf 15101141137) (lf 1693423836756607064)) (node (lf 1543675923) (lf 63225610018867) (lf 66526426882133) (lf 3522845)) (node (lf 1269787) (lf 1414163272303001626) (lf 123709890977949) (lf 3408215)) (node (lf 123705863938193) (lf 118211393167559) (lf 136904835915977) (lf 105562780467216))) (node (node (node (lf 11476787339) (lf 131955220676686) (lf 11476787339) (lf 11476787339)) (lf 26941189316623) (lf 133605092925651) (lf 68727329366077)) (node (lf 7748434236364146507923) (lf 1482805) (lf 123709622509769) (lf 3195179)) (node (lf 120407060603019) (lf 68723570860077) (lf 6510338139) (lf 3490145)) (node (lf 30239724216359) (lf 15638012103) (lf 138554573168812) (lf 117657945423896))) (node (node (node (lf 918828892453707914) (lf 133055537627226) (lf 918828892453707914) (lf 918828892453707914)) (lf 1450033) (lf 7852499029) (lf 8658034801)) (node (lf 5838675991) (lf 12282388631) (lf 51133398212635) (lf 3522871)) (node (lf 8117414157133615939724) (lf 139101174472885) (lf 15101305049) (lf 3539313)) (node (lf 819750800968704134) (lf 6241755211) (lf 1666395641519816786) (lf 126454307012636)))) (node (node (node (node (lf 1543626759) (lf 136351656640566) (lf 1543626759) (lf 1543626759)) (lf 102816082665643) (lf 16174932173) (lf 136905641320661)) (node (node (lf 113811198713999) (lf 138554572243056) (lf 113811198713999) (lf 113811198713999)) (lf 132504104607919) (lf 119311441748167) (lf 3383707)) (node (lf 963870386017198214) (lf 864791196094234776) (lf 68725987057749) (lf 3211591)) (node (lf 4362346513) (lf 1679561) (lf 1908841) (lf 3359103))) (node (node (node (lf 1812045835) (lf 123158187999296) (lf 1812045835) (lf 1812045835)) (lf 11611234445) (lf 1008919579920498832) (lf 16712114393)) (node (lf 5570224147) (lf 63225610002451) (lf 66526426882121) (lf 3473695)) (node (lf 50031738724379) (lf 12685107371) (lf 139103322218709) (lf 3539287)) (node (lf 123708011454617) (lf 118211393151111) (lf 1080992019110232232) (lf 123154966773776))) (node (node (node (lf 13624500363) (lf 119861129461846) (lf 13624500363) (lf 13624500363)) (lf 1360113478899417102) (lf 120410953375891) (lf 14020102025498287898684)) (node (lf 86321931657363) (lf 1482931) (lf 119311441666201) (lf 3457327)) (node (lf 837755303000948874) (lf 68723839311917) (lf 6376087639) (lf 3309923)) (node (lf 56628540203047) (lf 15638143177) (lf 62129722695729) (lf 1245208))) (node (node (node (lf 1140973575) (lf 1835104) (lf 1140973575) (lf 1140973575)) (lf 62125695688745) (lf 16443416787) (lf 8657969217)) (node (lf 47832446984211) (lf 12953510069) (lf 12765570287955624935450) (lf 3522875)) (node (lf 2214813711) (lf 139100905971869) (lf 1859683) (lf 3539315)) (node (lf 1035927981531652230) (lf 15906480331) (lf 16443662563) (lf 136349911810076)))) (node (node (node (node (lf 4764917767) (lf 117660227125306) (lf 4764917767) (lf 4764917767)) (lf 95669055742090) (lf 13893181585) (lf 1135043461982863540)) (node (lf 10035244966473436872716) (lf 132503030833297) (lf 118761685926086) (lf 3522833)) (node (lf 10330573015638421454868) (lf 1116998272919339160) (lf 68725987057693) (lf 3342667)) (node (lf 35736342732817) (lf 1630279) (lf 66527500755017) (lf 3473791))) (node (node (node (lf 2885902347) (lf 133053792796736) (lf 2885902347) (lf 2885902347)) (lf 15906250925) (lf 50033618231379) (lf 2072795)) (node (lf 10403094675) (lf 11289920815357093109778) (lf 53332287332377) (lf 3195173)) (node (lf 6107127819) (lf 1548349) (lf 139103322218653) (lf 3539291)) (node (lf 1008911880453062800) (lf 1035941177416278150) (lf 68727060930637) (lf 133050571571216))) (node (node (node (lf 42333143965709) (lf 131955757547606) (lf 42333143965709) (lf 42333143965709)) (lf 97318524510351) (lf 1089988771796639890) (lf 16980484285)) (node (lf 117110136348821) (lf 2007221) (lf 136903762026649) (lf 3162419)) (node (lf 981886983751221386) (lf 106115557187757) (lf 778327) (lf 3457383)) (node (lf 10847144912192706764806) (lf 1486230763086635018) (lf 1657395039200673840) (lf 138548666662936))) (node (node (node (lf 3154239499) (lf 138553498501216) (lf 3154239499) (lf 3154239499)) (lf 62126769446957) (lf 14564368533) (lf 3195139)) (node (lf 47832446984199) (lf 12953510041) (lf 14832853195) (lf 3408193)) (node (lf 1288081172622163990) (lf 1581121) (lf 1982691) (lf 3408249)) (node (lf 11879653543) (lf 15906611405) (lf 16309313715) (lf 1425454))))) (node (node (node (node (node (lf 141838208024582) (lf 113261912113206) (lf 141838208024582) (lf 141838208024582)) (lf 1384585) (lf 1504253957890457614) (lf 66528306159669)) (node (node (lf 43433863536647) (lf 138553901154406) (lf 43433863536647) (lf 43433863536647)) (lf 106114751783085) (lf 1761367) (lf 3293443)) (node (lf 118207768879239) (lf 12953493657) (lf 1810525) (lf 3547567)) (node (lf 2214830105) (lf 1441222253865205792) (lf 128108608413863) (lf 3187075))) (node (node (node (lf 11208417415) (lf 131953878499386) (lf 11208417415) (lf 11208417415)) (lf 4094009387) (lf 15101173905) (lf 66528306077785)) (node (lf 11879587985) (lf 8855301943827363070096) (lf 118211594469526) (lf 3522841)) (node (lf 10805780629) (lf 33539064422427) (lf 123709890978005) (lf 3293523)) (node (lf 106113677893785) (lf 56630687883271) (lf 136905372803303) (lf 95667175669776))) (node (node (node (lf 11476770955) (lf 123159127523406) (lf 11476770955) (lf 11476770955)) (lf 1433647) (lf 12470404365078758055954) (lf 138554707230906)) (node (lf 14161207443) (lf 837769598330101906) (lf 123709622509781) (lf 3162407)) (node (lf 102814874558611) (lf 33539064504349) (lf 9298167940976811344028) (lf 3375457)) (node (lf 1482925) (lf 7047028745) (lf 139104396091565) (lf 102264782405656))) (node (node (node (lf 112711552966797) (lf 126458467762266) (lf 112711552966797) (lf 112711552966797)) (lf 96768768688270) (lf 5704933397) (lf 8658067569)) (node (lf 1677910035) (lf 170427993604118) (lf 9150562459341049888920) (lf 3408183)) (node (lf 6936696433977169445004) (lf 103916399599773) (lf 106390194929471084095537184) (lf 3375473)) (node (lf 127005875364007) (lf 113263389532298) (lf 132506990739632) (lf 117658213859356)))) (node (node (node (node (lf 9799024774) (lf 126456051843126) (lf 9799024774) (lf 9799024774)) (lf 32438747488267) (lf 13893165199) (lf 13724918087124272185396)) (node (node (lf 113809185431691) (lf 2064508) (lf 113809185431691) (lf 113809185431691)) (lf 97318524493969) (lf 12617996333166656897046) (lf 3482023)) (node (lf 819738705199775878) (lf 16711688361) (lf 53332555816989) (lf 3260741)) (node (lf 2214797329) (lf 106115489988768) (lf 1044962122311188646) (lf 3416479))) (node (node (node (lf 900812294115631238) (lf 113262583201856) (lf 900812294115631238) (lf 900812294115631238)) (lf 7315365933) (lf 16174882961) (lf 1693419988130267224)) (node (lf 3422724115) (lf 63225878454323) (lf 53332287348809) (lf 3359007)) (node (lf 3959660571) (lf 1414163272302936090) (lf 121510733455517) (lf 3424599)) (node (lf 123708011454621) (lf 127007486189767) (lf 136904835915945) (lf 113259361976336))) (node (node (node (lf 13624270987) (lf 133054732320846) (lf 13624270987) (lf 13624270987)) (lf 25841409253391) (lf 118211795902611) (lf 14020102025498824900700)) (node (lf 1220629) (lf 4094074931) (lf 136904298930391) (lf 3244331)) (node (lf 120409073885339) (lf 68723570860061) (lf 6510338135) (lf 3514795)) (node (lf 56628003282983) (lf 1777865) (lf 131957301805228) (lf 119856968712216))) (node (node (node (lf 918828892453732493) (lf 136354072559706) (lf 918828892453732493) (lf 918828892453732493)) (lf 35737416622125) (lf 7852433429) (lf 8658034785)) (node (lf 47832447000599) (lf 12282290327) (lf 50033349713947) (lf 3359035)) (node (lf 8117414155484147122316) (lf 106115557073053) (lf 15101304993) (lf 3359091)) (node (lf 1035927981531660455) (lf 7315628109) (lf 1666395641519816754) (lf 1277980)))) (node (node (node (node (lf 2617368583) (lf 138550679928886) (lf 2617368583) (lf 2617368583)) (lf 96218878664843) (lf 13893214353) (lf 139104933028053)) (node (node (lf 113811198697611) (lf 136355683172466) (lf 113811198697611) (lf 113811198697611)) (lf 132503030849681) (lf 119311441748119) (lf 3162383)) (node (lf 963870385950048390) (lf 1116998272919437480) (lf 53332555767837) (lf 3342663)) (node (lf 6509830161) (lf 1745097) (lf 66528037642343) (lf 3383707))) (node (node (node (lf 1812062219) (lf 126456722931776) (lf 1812062219) (lf 1812062219)) (lf 15906218155) (lf 1080977173958426768) (lf 16712016089)) (node (lf 3422773267) (lf 63225878437907) (lf 48934106505241) (lf 3490079)) (node (lf 3959644179) (lf 12550824107) (lf 123709890928797) (lf 3359067)) (node (lf 123708011454609) (lf 127007486173319) (lf 1117020816129196200) (lf 126453501706256))) (node (node (node (lf 7453250302387237781643) (lf 123159664394326) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1360113478899384334) (lf 133605092909203) (lf 16980549869)) (node (lf 99516339626131) (lf 12148170901) (lf 136903762043033) (lf 3506479)) (node (lf 981870491076804746) (lf 68723839311901) (lf 6376087631) (lf 3342691)) (node (lf 56628003266567) (lf 1663051) (lf 1657395039200706664) (lf 131951596797976))) (node (node (node (lf 3154255887) (lf 131956428636256) (lf 3154255887) (lf 3154255887)) (lf 35737416622097) (lf 14295916693) (lf 8657838145)) (node (lf 3691175943) (lf 12282405017) (lf 12765570287405265141786) (lf 3277117)) (node (lf 2214780943) (lf 139100905906333) (lf 23757373539) (lf 3342709)) (node (lf 1384489) (lf 1810637) (lf 16443662547) (lf 138548935098396)))) (node (node (node (node (lf 13355786375) (lf 119859250413626) (lf 13355786375) (lf 13355786375)) (lf 102266125508746) (lf 16175079631) (lf 1117027414004367540)) (node (lf 10035244966473436872712) (lf 106114751733905) (lf 972895731106496662) (lf 3178773)) (node (lf 10330573015638421454856) (lf 1116998272785121432) (lf 68725718491165) (lf 3359055)) (node (lf 53328528777233) (lf 47834058006599) (lf 66527500754985) (lf 3506559))) (node (node (node (lf 5033385995) (lf 136352327729216) (lf 5033385995) (lf 5033385995)) (lf 12684992653) (lf 63227757764691) (lf 2072763)) (node (lf 12013707411) (lf 102816619602099) (lf 66526426865689) (lf 3227941)) (node (lf 6107389979) (lf 35738222026805) (lf 139103053717661) (lf 3178845)) (node (lf 1008911880453030032) (lf 1035945575462789254) (lf 68727060930605) (lf 136349106503696))) (node (node (node (lf 86321394720907) (lf 133055269191766) (lf 86321394720907) (lf 86321394720907)) (lf 97318524477583) (lf 1089990970819895442) (lf 1139544861982818492)) (node (lf 954862087250813074) (lf 12685058197) (lf 136904298930377) (lf 3277107)) (node (lf 1286173) (lf 106115557187741) (lf 778319) (lf 3211625)) (node (lf 100617059377319) (lf 1486237360156401674) (lf 16175177961) (lf 100066027552796))) (node (node (node (lf 5301723147) (lf 1884262) (lf 5301723147) (lf 5301723147)) (lf 35737416572945) (lf 16443482325) (lf 3219847)) (node (lf 84023517546404981246148614) (lf 16711688375) (lf 14832853147) (lf 3440961)) (node (lf 1288081172622163982) (lf 35738221944865) (lf 1892455) (lf 3424633)) (node (lf 1384615) (lf 15906480269) (lf 1099011914909499570) (lf 131953073193006))))) (node (node (node (node (node (lf 1138823) (lf 117659958689846) (lf 1138823) (lf 1138823)) (lf 1908905) (lf 1504253957890424846) (lf 68727329415253)) (node (node (lf 5301985295) (lf 1966192) (lf 5301985295) (lf 5301985295)) (lf 97318524526737) (lf 48934106587159) (lf 3326211)) (node (lf 118209782161559) (lf 16711688373) (lf 53332555817045) (lf 3178821)) (node (lf 2214830097) (lf 12953559217) (lf 127008828350631) (lf 3219847))) (node (node (node (lf 13355901063) (lf 133053390143546) (lf 13355901063) (lf 13355901063)) (lf 7315234859) (lf 16174915729) (lf 13872528070710125199448)) (node (lf 6493974569610265067656) (lf 1466419) (lf 1777753) (lf 3244315)) (node (lf 14563942553) (lf 32439015923739) (lf 123709890977997) (lf 3342675)) (node (lf 123705863938201) (lf 12027736546106405347334) (lf 132506789404873) (lf 100065222246416))) (node (node (node (lf 13624254603) (lf 126457662455886) (lf 13624254603) (lf 13624254603)) (lf 26941189349415) (lf 12470512453668838203410) (lf 2072701)) (node (lf 14161240211) (lf 1089971177462849682) (lf 136903762043093) (lf 3211559)) (node (lf 120407060603027) (lf 68723570860085) (lf 9298167940976811278492) (lf 3408225)) (node (lf 12081004712) (lf 1646791) (lf 132507057627309) (lf 105563317338136))) (node (node (node (lf 918820095555379338) (lf 1785946) (lf 918820095555379338) (lf 918820095555379338)) (lf 96768768655502) (lf 6241853525) (lf 8658067553)) (node (lf 1677910023) (lf 1396146124410372118) (lf 1794139) (lf 3424567)) (node (lf 8117288054694580748428) (lf 139100906021037) (lf 12987084341976450695200) (lf 3457393)) (node (lf 127005338427527) (lf 119860459298954) (lf 1990771) (lf 119857237147676)))) (node (node (node (node (lf 1105927) (lf 1490998) (lf 1105927) (lf 1105927)) (lf 1342097980676988938) (lf 113813011087502) (lf 13724936101522781667380)) (node (node (lf 96216999387271) (lf 133057014022256) (lf 96216999387271) (lf 96216999387271)) (lf 132503030849705) (lf 12617996333166656798742) (lf 3514795)) (node (lf 963853893275631750) (lf 16711688345) (lf 68725718605901) (lf 3293509)) (node (lf 4362346521) (lf 696397) (lf 127558852591782) (lf 3441021))) (node (node (node (lf 900812294652502150) (lf 117660629778496) (lf 900812294652502150) (lf 900812294652502150)) (lf 11879686315) (lf 16175079569) (lf 1693423836756508760)) (node (lf 1812127763) (lf 32439284424723) (lf 66526963769431) (lf 3408159)) (node (lf 6107144219) (lf 1414162721943142426) (lf 121510733389981) (lf 3473751)) (node (lf 106113677861009) (lf 127008023060679) (lf 136905372803273) (lf 117657408552976))) (node (node (node (lf 11476885643) (lf 136353267253326) (lf 11476885643) (lf 11476885643)) (lf 11142049619144025096206) (lf 133604958691475) (lf 14020102025498824900668)) (node (lf 15944596496403) (lf 7852171315) (lf 123709622509721) (lf 3309867)) (node (lf 120409073868947) (lf 35738221977629) (lf 6510338127) (lf 3539297)) (node (lf 56628540153895) (lf 1908937) (lf 138554371571884) (lf 123155503644696))) (node (node (node (lf 1171471) (lf 138553095848026) (lf 1171471) (lf 1171471)) (lf 62125695688749) (lf 14564368595) (lf 8658034753)) (node (lf 3691175955) (lf 100617327796375) (lf 12765570287955625001034) (lf 3391803)) (node (lf 8117414157133615890572) (lf 139101174472877) (lf 15101272225) (lf 3391859)) (node (lf 1035923583082487942) (lf 1679563) (lf 1666395641519685682) (lf 131951865233436)))) (node (node (node (node (lf 4764852231) (lf 105565599039546) (lf 4764852231) (lf 4764852231)) (lf 102816082649227) (lf 15101190345) (lf 139104933028021)) (node (node (lf 113811198697607) (lf 138555109113976) (lf 113811198697607) (lf 113811198697607)) (lf 106114751766673) (lf 119311441649815) (lf 3244303)) (node (lf 48929945346069) (lf 1116998272919437464) (lf 68725987057741) (lf 3162443)) (node (lf 6510092321) (lf 1745101) (lf 62129454243913) (lf 3408255))) (node (node (node (lf 2885804043) (lf 1572928) (lf 2885804043) (lf 2885804043)) (lf 12685025453) (lf 1080987069563076752) (lf 136905574121688)) (node (lf 5570256915) (lf 11289668611578937106450) (lf 66526426882073) (lf 3522847)) (node (lf 6107127827) (lf 12550758555) (lf 139103322218701) (lf 3391835)) (node (lf 864779649611399312) (lf 127008023044231) (lf 1117024664621220008) (lf 1179664))) (node (node (node (lf 15944059559947) (lf 126458199326806) (lf 15944059559947) (lf 15944059559947)) (lf 1360112928808026126) (lf 1089990970954121427) (lf 16980549853)) (node (lf 117108525670547) (lf 1548469) (lf 136904298930389) (lf 3522863)) (node (lf 981886983818403986) (lf 95509714816837451367415836) (lf 778331) (lf 3359079)) (node (lf 56628540137479) (lf 50033081294923) (lf 13577380161132188991536) (lf 133051108442136))) (node (node (node (lf 5301739535) (lf 133055940280416) (lf 5301739535) (lf 5301739535)) (lf 62126769446959) (lf 14832836821) (lf 3162371)) (node (lf 5838659591) (lf 16711606453) (lf 14832853203) (lf 3350935)) (node (lf 1812127759) (lf 9298023808194401697964) (lf 1884387) (lf 3252619)) (node (lf 3288670247) (lf 1941709) (lf 134706483716307) (lf 100067235512366)))) (node (node (node (node (lf 10134610055) (lf 123157785346106) (lf 10134610055) (lf 10134610055)) (lf 102266259726474) (lf 15101190289) (lf 1135041812513849524)) (node (lf 10805715087) (lf 132504104607913) (lf 118761685926038) (lf 3277077)) (node (lf 10268893333) (lf 1531963) (lf 105180088500219139439820828) (lf 3457359)) (node (lf 53330676293661) (lf 56630687899719) (lf 66528037642313) (lf 3539327))) (node (node (node (lf 5033517067) (lf 138551351017536) (lf 5033517067) (lf 5033517067)) (lf 15906349229) (lf 63228026216531) (lf 1990875)) (node (lf 14161191059) (lf 102816485367955) (lf 66526963769417) (lf 3260709)) (node (lf 50031738707987) (lf 35738222026797) (lf 139103053652125) (lf 3244381)) (node (lf 160532187676712) (lf 1646665) (lf 1639371844329504812) (lf 138548129792016))) (node (node (node (lf 95118293049483) (lf 136353804124246) (lf 95118293049483) (lf 95118293049483)) (lf 96218744414351) (lf 1089990970954113170) (lf 1056863)) (node (lf 954862087519248530) (lf 1499191) (lf 123709622395033) (lf 3309875)) (node (lf 33537051025421) (lf 139101174472891) (lf 1843297) (lf 3342697)) (node (lf 127005338443943) (lf 120410416455883) (lf 132507057856689) (lf 102265050841116))) (node (node (node (lf 43433863536651) (lf 131956831289446) (lf 43433863536651) (lf 43433863536651)) (lf 62126769446953) (lf 14832803989) (lf 3227907)) (node (lf 100615582834835) (lf 12282306713) (lf 14698569931) (lf 3473729)) (node (lf 1288081172622131214) (lf 1441222253865304112) (lf 57731273482279) (lf 3449251)) (node (lf 15637749927) (lf 1695823) (lf 2007157) (lf 138550143057966))))) (node (node (node (node (node (lf 1204359) (lf 119858981978166) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 12322848423038629232654) (lf 68727597867093)) (node (node (lf 81605370723237347941498886) (lf 1982578) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 132503030849709) (lf 48934106488855) (lf 3350935)) (node (lf 118209782145171) (lf 16711590041) (lf 53332555817037) (lf 3195205)) (node (lf 4362346525) (lf 12953559201) (lf 127558852821190) (lf 3375485))) (node (node (node (lf 13356032135) (lf 136351925076026) (lf 13356032135) (lf 13356032135)) (lf 4094042157) (lf 16175079625) (lf 1693423836756607080)) (node (lf 1204243) (lf 32439284441139) (lf 53332287348821) (lf 3391773)) (node (lf 7969714099905612644488) (lf 1414163272303001642) (lf 139103322218715) (lf 3359063)) (node (lf 106113677893777) (lf 12027736550504451858438) (lf 132506789404841) (lf 102264245534736))) (node (node (node (lf 10403045515) (lf 1687630) (lf 10403045515) (lf 10403045515)) (lf 26941189349391) (lf 120410953392339) (lf 68727329366109)) (node (lf 14161436819) (lf 1089973376486105234) (lf 119311441764505) (lf 3162411)) (node (lf 102814874558603) (lf 33539064438813) (lf 9298154428528259072156) (lf 3440993)) (node (lf 1368103) (lf 14564270279) (lf 139104127393965) (lf 113259898847256))) (node (node (node (lf 918828891648401546) (lf 131956025983066) (lf 918828891648401546) (lf 918828891648401546)) (lf 96218677297294) (lf 7852466261) (lf 8658067521)) (node (lf 3691192343) (lf 12282388647) (lf 51133398278219) (lf 3506487)) (node (lf 8117414157133615939732) (lf 106115557138589) (lf 12987084341976450662432) (lf 3482023)) (node (lf 127005875298439) (lf 1679437) (lf 64329148424243) (lf 123155772080156)))) (node (node (node (node (lf 2617319431) (lf 131953610063926) (lf 2617319431) (lf 2617319431)) (lf 1342104577746755594) (lf 15101190349) (lf 139104933028083)) (node (node (lf 113809185431687) (lf 136355548954736) (lf 113809185431687) (lf 113809185431687)) (lf 106114751783057) (lf 12617996332616565440534) (lf 3547567)) (node (lf 963870386017198226) (lf 16711491737) (lf 68725718605853) (lf 3342661)) (node (lf 6509830169) (lf 178126521466952) (lf 127008761233574) (lf 3539325))) (node (node (node (lf 1138699) (lf 119859653066816) (lf 1138699) (lf 1138699)) (lf 12684992683) (lf 1080987069697327304) (lf 16712114409)) (node (lf 3422740499) (lf 63225878470707) (lf 53332287348761) (lf 3440927)) (node (lf 50029725442067) (lf 12685107379) (lf 139103053766813) (lf 3490135)) (node (lf 123705863905425) (lf 127008023109831) (lf 136905372803241) (lf 119856431841296))) (node (node (node (lf 13624369291) (lf 138552290541646) (lf 13624369291) (lf 13624369291)) (lf 1360113478899417126) (lf 133605361377491) (lf 14020102025498824769596)) (node (lf 10182981059645553156114) (lf 7852236853) (lf 136903762043081) (lf 3359023)) (node (lf 120409073868939) (lf 68723839311925) (lf 794719) (lf 3162467)) (node (lf 30239724199943) (lf 1646729) (lf 1974385) (lf 126454038577176))) (node (node (node (lf 1140973579) (lf 126458870415456) (lf 1140973579) (lf 1140973579)) (lf 35737416622121) (lf 14832804051) (lf 8657969249)) (node (lf 5838659603) (lf 100617260679318) (lf 12765570287955625000986) (lf 3440955)) (node (lf 2214813719) (lf 139101174472861) (lf 123709823844512) (lf 3424627)) (node (lf 1035927981128999046) (lf 14832738507) (lf 1666395090623021106) (lf 133051376877596)))) (node (node (node (node (lf 2617434119) (lf 113262180548666) (lf 2617434119) (lf 2617434119)) (lf 102266259734699) (lf 16174932169) (lf 136905641074869)) (node (lf 927820697673220230) (lf 132504104607917) (lf 118211661586583) (lf 3457297)) (node (lf 48929945346057) (lf 1116992775226982552) (lf 53332555702301) (lf 3293515)) (node (lf 35736342732825) (lf 14228750536) (lf 62129454243881) (lf 3441023))) (node (node (node (lf 5033287691) (lf 131954281152576) (lf 5033287691) (lf 5033287691)) (lf 11879686285) (lf 1728595) (lf 2072819)) (node (lf 5570453523) (lf 11289920813158069854226) (lf 66526963769429) (lf 3178789)) (node (lf 3959644171) (lf 846779546229620890) (lf 123709890863261) (lf 3490139)) (node (lf 1008894837687255184) (lf 963883583378350214) (lf 1941613) (lf 131951059927056))) (node (node (node (lf 24740957921293) (lf 1753174) (lf 24740957921293) (lf 24740957921293)) (lf 97318524510375) (lf 981902380739747986) (lf 16980484317)) (node (lf 117108525703317) (lf 1482901) (lf 123709622493337) (lf 3211569)) (node (lf 981886983818403978) (lf 106115557187765) (lf 6376054863) (lf 3424615)) (node (lf 10847144907794660253702) (lf 50033081278475) (lf 1657395039200706608) (lf 136349643374616))) (node (node (node (lf 43433863553039) (lf 136354475212896) (lf 43433863553039) (lf 43433863553039)) (lf 62125695688721) (lf 16443449557) (lf 3187075)) (node (lf 5838921751) (lf 12953510057) (lf 121510733439131) (lf 3375425)) (node (lf 1288047087359016974) (lf 9298010295745849426076) (lf 16242229475) (lf 3375481)) (node (lf 7046832169) (lf 1679501) (lf 16309313747) (lf 105564793733166)))) (node (node (node (node (lf 11208351879) (lf 126456320278586) (lf 11208351879) (lf 11208351879)) (lf 1417261) (lf 16174932113) (lf 1135043461982617780)) (node (lf 11879456909) (lf 132504104607889) (lf 972895731106496662) (lf 3211543)) (node (lf 10805780631) (lf 33539064487979) (lf 105181121517887267174711324) (lf 3490127)) (node (lf 53330676293649) (lf 56630687948871) (lf 66528037642281) (lf 83572547584016))) (node (node (node (lf 9597722763) (lf 117661569302606) (lf 9597722763) (lf 9597722763)) (lf 15906218125) (lf 50033618214931) (lf 1990843)) (node (lf 10403111059) (lf 102816619585683) (lf 53332287234073) (lf 3309861)) (node (lf 50031738707979) (lf 35738222026781) (lf 9298167940976811344076) (lf 3342685)) (node (lf 1417385) (lf 5973286983) (lf 1639378441399271468) (lf 85772107743256))) (node (node (node (lf 95118293082253) (lf 138552827412566) (lf 95118293082253) (lf 95118293082253)) (lf 792729753094504590) (lf 1744981) (lf 25636634718)) (node (lf 954862087519273109) (lf 170427993702438) (lf 136904298930329) (lf 3326259)) (node (lf 85837127663781805736280084) (lf 103916399665309) (lf 12987084341976450695256) (lf 3244397)) (node (lf 127005875314855) (lf 113813212455051) (lf 16175177905) (lf 105563585773596))) (node (node (node (lf 3154239495) (lf 133056342933606) (lf 3154239495) (lf 3154239495)) (lf 62126769446929) (lf 16443416725) (lf 3260675)) (node (lf 118207768879251) (lf 16711606441) (lf 14698504347) (lf 3506497)) (node (lf 1288081172219478030) (lf 1441222253865304096) (lf 1612345848116068390) (lf 3506553)) (node (lf 1450153) (lf 43435743043599) (lf 68727597867123) (lf 102266795671606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fde13b827f0fed 0x1fdc3d182750f51 0x225e2a684008fef 0x103244cc3cb072d) (w 0x1cc128489b878a 0x1aae3c986aa913b 0x22860bc889f8dee 0x228e437859310ed)) (q (w 0x1bda452c4c10f9d 0x227c1c048a78f26 0x21cc26087d29153 0x4ec0bc48ab911e) (w 0x209c2a48195115b 0x1a3c38048af90d6 0x2204452886e8e03 0xe0c34686fe914b))) (q (q (w 0x1df43bd48b18d66 0x207237dc6fb1167 0x13441cb48b58276 0x1b3e3c986ce916f) (w 0x1dec45cc77d0e8d 0x22ee31485670ef7 0x65445ec54f0acd 0x218c09d881e917f)) (q (w 0x230e35587429183 0x1a4634887910cbd 0x1d0a462c7930eed 0x1e4c3c848c78f26) (w 0x197c465c7431193 0x1baa467c567119b 0x23463a186eb8f26 0x1dda3acc68b0eb1)))) (q (q (q (w 0x231437048c99192 0x234e1e685b4918b 0x2a46ac1fd0b69 0xfb444c48d78096) (w 0x236e3c9876291b3 0x10641cb48dd8f22 0x1a3c35a48df8826 0x1c243ba875e91c3)) (q (w 0x93a2dfc38f0b7e 0x9d41c148e383a2 0x239e3cd865e91cb 0x1ad432f868f0f39) (w 0x1b443b386b08d6b 0x23ae19f87ec91d3 0x23b61bf833f0fc9 0x1032477c13b02f5))) (q (q (w 0x6443d848f191b2 0x1bdc1c148f3832a 0x1b663c186d891eb 0x23de0de82b70d6e) (w 0x23e61e485830b65 0x187a47dc34106f9 0xd14326461f85b2 0x178a47ec6610c12)) (q (w 0xf2c25048ff87ea 0x236c3aa4901878a 0xee420883968eab 0x39c0be4903878a) (w 0xb441614905831e 0x241e37586f68587 0x242634086bd0379 0x1c2246cc46d11b1))))) (q (q (q (q (w 0x14741c7873d0eea 0x242e0f185888a3b 0x243633b86c70419 0x243e1c0889f02f9) (w 0x1c2e340870b071d 0xa0c488c3030389 0x85400549138612 0x1e243c58744922b)) (q (w 0x24663a58748922f 0x24762b2891b8dfe 0x1f3238ec7670e39 0x1c7a48fc7c50ce6) (w 0x2486369871f8e96 0x1b92491c3690389 0x230c2b246898d12 0x1e243c586f88dcb))) (q (q (w 0x52400549258702 0x50c0a3800a924f 0x1cce3c987329253 0x1e2c376492b8e86) (w 0x21e2496c6ad0ddb 0x1ccc3c3492f8cce 0x247648e83809263 0x24360de890d0d6d)) (q (w 0x1b041c786870e1d 0x24d620a83969267 0x15bc49bc5350a62 0x24d629289349273) (w 0xe5a3cbc7970cbd 0x137426b893b881e 0xe5a49cc939127b 0x244249fc5350a62)))) (q (q (q (w 0x131c45b49418612 0x250e0f18260916f 0x1b424a2c44f0931 0x240aa49478d16) (w 0x156441f415582ae 0x24f42b741578ab6 0x1b863c986e0927b 0x1a3437349498dee)) (q (w 0x253635982e31297 0x1abc4a7c77d0e55 0x1c9e3c9872692a3 0x1a2435749538eee) (w 0x1b443b3879892ab 0x255e12986d18cbe 0x98a36ac68f0da9 0xa0c1c549598426))) (q (q (w 0xbba4aec36d12b7 0x12b4408495f83c6 0x1d0a4b0c809100a 0x1e2c3c449638e4e) (w 0x259e34686b292cb 0x1d2634687490ac9 0x7124b4c3591281 0x1a34369496b8506)) (q (w 0x1b6a346c6b304a6 0x1a0635e82b90d02 0x1b02359c705071d 0x25aa343c1bd0d0e) (w 0xd5c0e246bd8512 0x19ec35c81bc8d83 0xcdc31f82c48cf7 0x25ae48d83808d73)))))) (q (q (q (q (q (w 0x1b8a4b6c4510939 0xb94194896f8dda 0x25ce15f800a92e3 0x1d0c4bac7930e35) (w 0x25e6213893e92ef 0x1ca44bdc78b0e69 0x183c31a472989de 0x25f638e86b08c1f)) (q (w 0x198443b497f880a 0x19bc43b49818cca 0xa5c1c549838cd2 0x7144c3c36d130b) (w 0x23e24c4c2f705e2 0x78c2c648f983fa 0x26360f182669317 0x263e1a0833f0fe5))) (q (q (w 0x197c1c088a70f21 0x20bc21e8838914f 0x222a41cc6410c7e 0x15fa4c8c7eb06a6) (w 0x22c40be49938b26 0x26562a788709163 0x265e3f3812d10c1 0x24c4ccc21504c5)) (q (w 0x2676225849c9337 0xf342d9499f898e 0xa2413249a18bc6 0x4ac3f449a383b6) (w 0x1d2c3cd49a5903e 0x269e35a817c8f37 0x260c439866b111d 0xf2c1f684349307)))) (q (q (q (w 0x1a2c3b249a9881a 0x21e428788609357 0xe5421a49ad8fce 0x70418a49af8726) (w 0x70c18b43158632 0x9cc1c14319837e 0x1dbe3be876e9363 0x2924d9c3ed07c9)) (q (w 0x1daa4dac0430092 0xfd42e6476b8f26 0x8144dbc5e30f27 0x26ee3c989a09373) (w 0xe5a0f5c1fb03d5 0x1e2c37149bd888e 0xdda4e0c76d137f 0x1ddc31649c385aa))) (q (q (w 0x1de64b28778938b 0xca24e3c6f706fd 0x272e1bf89c9920e 0x1adc4e6c7830ce9) (w 0x18a24e7c1bd0006 0x1e2c3b649d18982 0x19dc33a80028edb 0x19de1e283ba8ceb)) (q (w 0x18b24e9c5ff0bd9 0x1032462c2e3118a 0x8b410d46778cee 0xe5a4eac26704ca) (w 0x2fc00549d7882e 0x1a3e34786f093b3 0x1c6a378c77b0c59 0x1a2c37e471b91b6))))) (q (q (q (q (w 0x25bc16f468b8eca 0x1d9623b861a8dfb 0x98a46dc3b10015 0x98a4b7c22f046a) (w 0xabc19449db83f2 0x277e13187f893bb 0x172a4f0c47108b1 0x1e0c38a45df8bbe)) (q (w 0x278e2ff884e8e2b 0x15bc49ac5231269 0x1fec13987b693cb 0x279e12182750ff7) (w 0xee23fdc7f70ff5 0x128c24e89e9878e 0x13241d484a093d7 0x1d5e3be875693db))) (q (q (w 0xe5a3bec3af0819 0x14941cb49ef8752 0x8c01384a293e3 0x127423a839693e7) (w 0x27de1f989f59202 0xe5a46cc8d90941 0x13241cb49f988ee 0xec425144c98986)) (q (w 0x27f626d839693f7 0xe5a4dfc9bf0e69 0xb6430e49ff88de 0x148c4f84a018c6a) (w 0x280e25a862893e3 0x281631a82050b61 0x19742ec87550afd 0x24ee20a893a8eab)))) (q (q (q (w 0xbbc0f6c1fb03d9 0x105420789fe940f 0x282e16a838a9413 0x28360e081c30542) (w 0xe3c00189cd0e09 0xa9c15689ce8e0b 0x1741b58162855b 0x1274237856e939b)) (q (w 0xe2c0ff8316941f 0x284e21383969423 0x138c50ac3f30add 0x2a50bc391072a) (w 0x24cc0de4a19803a 0x286e1e5856e9267 0x287633286731079 0x158a50fc3c7076d))) (q (q (w 0xe542a2496b92d6 0x13c20645438a86 0x27264e483808a8b 0x1e92510c2050c69) (w 0x6f23fac7f500e6 0xa3c13146818d02 0x289646185629447 0x289e2ac80e902f1)) (q (w 0x1ab2514c2f10d79 0x23243144a2b8f16 0x28b62ff88c98cbe 0x1e52466c8cd0ac5) (w 0x26fc1704a2f92f6 0x26fe21e82af09de 0xf561ea83d70e09 0x28c61e683c50b19))))))) (q (q (q (q (q (q (w 0x4ac513892d0655 0x28d6265849c9467 0x28de170895502f9 0x28e6333835306fd) (w 0xe4c2b781a90865 0xfe42e64a3b872a 0x28f614e85e287f3 0x28fe24689630acd)) (q (w 0x1c1239aca2b0e69 0xe5a515c43f0872 0x27f226ec4dd09ae 0x108450949fd89aa) (w 0x290e10981c49483 0x29160f281dd0016 0x5ec523c8c30acd 0x4ac0bc4a4980ea))) (q (q (w 0x1e7c0c287be9497 0x293e1d784a2949b 0x158a4edc9db04cd 0xaa495c4ef1256) (w 0x1bd438c402b8406 0xf6600183d90d0a 0xb8238cc94b0e5d 0x22e42b1494b92aa)) (q (w 0x291c0bc472b8e56 0x77c2d385889173 0x197c3cd872e948f 0x197a528c48d0f37) (w 0x14644664a538f2a 0x295e28488cc94ab 0x197c3c4878b0f29 0xe3a3cac64b0f13)))) (q (q (q (w 0x176c31a470f8e1e 0x1e44463855e94b3 0x1cbe3a5872e8f23 0x1e72463c0f714a1) (w 0x197c1968a518d1e 0x1d343808a38865b 0x1ba638186e894b7 0x297632f82e10f3a)) (q (w 0x9424e4a5f81d6 0xd2c1944a618932 0x299637482e494c7 0x299e53083b90931) (w 0x5e2534c4cb1409 0x237432f4a6b81ee 0x16ac0fd858891bb 0x29be0ef858894db))) (q (q (w 0xeda384c709071d 0x29c62c38589004e 0x163a539c3b30b1d 0x18d246ac58711aa) (w 0x4ec2784a758b46 0x1c36386838e94ef 0x16fa53cc5550cbd 0x132c53342298452)) (q (w 0x1e463c8865e94f7 0x197a39bc74b0e6d 0x3dc170474b94a2 0x29f6033816a94a3) (w 0xca252dca5b0ac5 0x232c2b2474b8e96 0x13ba465c50914f2 0x1262517c65f145e))))) (q (q (q (q (w 0x1d40bd4a79875e 0x1d44bf817a94ff 0x1fee1bc87fa92ff 0x241245fc673117d) (w 0x3fc4cf49058a9e 0x274633589d0933f 0x159a456c5551159 0x14cc51d4a818cde)) (q (w 0x28fe2a58a3e9477 0x29224b5c67312d5 0x152452b4a498ab6 0x22e62a788b894af) (w 0x25fa495c5491255 0x153c465497f8ab6 0x2a0e33688f49197 0xa542c18b1159))) (q (q (w 0x1a1400146838d06 0x19e633c80028d0b 0xa33ec67d0005 0x1adc0de40038cfe) (w 0x1ade35d81bc8cff 0xe3a0dec6bf0379 0x1e7432f438f8e0e 0x197e3cc865e8d77)) (q (w 0x1a5a353c78b0d4d 0x1c0c34c46978ece 0x1a8e38186a28d33 0x1d3a354c7030d51) (w 0x1e0c34946bf8f06 0x1b0e3c186c28d27 0x1b22363c7830d8d 0x1e1433c46c98f0a)))) (q (q (q (w 0xe3e3c2838e8cf3 0x1ada33ec7750cf9 0x1dd438446b78eea 0xe3b080028e07) (w 0x1c8a383c7410e2d 0x1d0434147098e82 0x1c363a0870c8d07 0x1a1236fc6f50dbd)) (q (w 0xfd42ef46858dea 0x1bd633388fa8bbf 0x28ca38bc55914d5 0x64c52447238306) (w 0x1d3e3328a568e83 0x26fa3b0c559118d 0x199446547678aa2 0x12c4254870c8eeb))) (q (q (w 0x123c0ba84068f07 0x25ec4a7871d09e6 0x1e1652987970cbe 0x189a3c5c13114c5) (w 0xbba3ccc6910eee 0xcfc1bf479d803e 0x16642cd8932918f 0x1c0618a068b37)) (q (w 0x23ee34886f69197 0x122a36ec6830db9 0x1c5a4dfc62912a6 0x3bc3424a33825a) (w 0x295e0be8a4981ea 0x29d2531c3510d0d 0xe6c3824a6b8c22 0xdac1c54a878742)))))) (q (q (q (q (q (w 0x2a2e4bd8a529513 0x862546c6850ea5 0x23ec1c14a8f8092 0x2a4e14b81c49523) (w 0x289a54ac06d02f5 0x4240054a97825a 0xed42514a99820e 0x2a7626a8a6a9537)) (q (w 0x2a7e473896702f1 0x26fa550c70106fd 0xc2c0e249bf81d6 0x23ec1bf4aa3860a) (w 0x1e2c2f384ee954b 0x24943274aa78c9e 0x24962ff850f06a6 0x122a554c0e10941))) (q (q (w 0x7c0054aab81d6 0x2abe14e81c4955b 0x2ac61d0839b07a9 0x1682559c2f70389) (w 0x15ca3adc67b0eb6 0x4040054a8d951a 0x2ade1b381c4956b 0x16ee2dd85b91265)) (q (w 0x2ae614b83590715 0x2aee34287130749 0x127255ec5a314e1 0x4c45534abf886e) (w 0x1a2c2ec4aa78a1e 0x143c277468b8706 0x31c4654ac1825a 0x2b0e134838a9197)))) (q (q (q (w 0x2e60b480b901b5 0x842514ac582da 0x2b2600a83a6958f 0x14ee29d853d072d) (w 0x128424c80c308b5 0x16f63af85bc8a7b 0xeb43afc5a50b0d 0x2b362b885ea9597)) (q (w 0x161a567c29f0715 0xf342f14ad1875a 0x100c564840095a7 0x2b561f484009593) (w 0x100401b80110d09 0x2c42228725080a 0xf8a222c489091a 0xa9456643f187e2))) (q (q (w 0x2b36061800a8e4b 0x147a14dc29b0389 0x110a381c7030e7a 0x2de2f585e9016e) (w 0xf6a39ec7510ae5 0x2b5e2028401006e 0x8a254dc1091535 0x164c2e985d907d6)) (q (w 0x2b661cc84a08453 0x158a56dc3ad0931 0x162248bc64f122e 0x128256ec58f0792) (w 0x1b940bc4adf876a 0x2b8613e86f48dcb 0xf52571c341114d 0xe7c2444ae581ea))))) (q (q (q (q (w 0x2ba607489a695cf 0x181c2dd827d06f9 0x2bae328864f0c12 0x15ba576c5b90ba5) (w 0x14f2577ca410986 0x14f2578c393078a 0x2afa579c393075a 0xd940e24af581c2)) (q (w 0x14b4295839686cb 0x2bde550874c8a5b 0x1b2c1064af98aca 0x2bf615985ec95f7) (w 0x7a23a4c74911cd 0x2bfe2c48587004e 0xb1e17782d1058d 0x110622080ef091d))) (q (q (w 0x2c0626784c5072d 0x2b42581c5a90b0d 0x42456f4ad18b52 0x161c1e38a7095bf) (w 0x138426c8396960b 0x2c1e23d8a0089c3 0x2262584c5a314ea 0x280244cc47507e6)) (q (w 0x712585c3930b5a 0x45c0be4b0d85aa 0xd041bf4b0f8136 0x2c4e1a083809623) (w 0x8c0fd82eb03d1 0x280258ac4a10b16 0x17a258bc393079a 0xbba2f4c7970ede)))) (q (q (q (w 0x16442bf4b19857e 0xbfc0e24b1b8c6a 0x16c40e0861c963b 0x16c61b981c48383) (w 0x10f45734b1f86e2 0x5e23cdc79b15cf 0x8dc0b64b2181ce 0x165e2cb85ba9647)) (q (w 0x161a553c34b154d 0x7d44994b25875e 0xa0433d86d69267 0xe4c3098a048503) (w 0x1b5e045800a8cf7 0x17c0b14b27811e 0x12bc5554b298342 0xe4c1d4853c9557))) (q (q (w 0x2cb60838a4e9657 0x158a597c5ff0c9d 0xe3c388477b8ef6 0x1c461b68922871f) (w 0x248e13c827d0d0d 0x7a2598c0f702f9 0x16442c64b33803e 0x114c083849c966b)) (q (w 0x2ce620889d6966f 0x22b259dc2e90bf5 0x8f41c54b3d81ee 0x1b6e36d82b4967f) (w 0x163257dc67d15f5 0x116a5a0c1e70766 0x30c53c4b4388da 0x293a5a2c3af0942)))))))) (q (q (q (q (q (q (q (w 0x2c0a5a3c0c5017e 0xfd41cb4b038756 0x2d2e21e848a9693 0x17625a6c43d0911) (w 0xa5c5574b4f8b26 0x2d46347832a955f 0x25c25a9c5c31545 0x168c2c34b55855e)) (q (w 0x2d6620789fc96af 0x18725adc63d1401 0x146448b4b5d88ee 0x182430385ba922f) (w 0x2d8609884ee96bf 0x1282566c0231599 0xcfc57b4b638762 0x2d9626684a095ef))) (q (q (w 0x25aa52dc51914b5 0x9925b3c3530a32 0x104c1f24b69851e 0xd2c3284b6b881a) (w 0x128423688f096db 0x16ea5b7c9fb0762 0x7122ddc59d0b3e 0x1a125b8c36306be)) (q (w 0xdfa5b9c133026e 0x9bc33f4b75869e 0x4e43414b7784d6 0x14cc1cb4b79826a) (w 0xcec1bf4b7b8a6e 0x9ac13781bc96fb 0x236046826496ff 0x10325c0c28704c5)))) (q (q (q (w 0x11b422b4b838126 0x276c0f78266970b 0x2d3421e8728970f 0x2e2601b83d88e53) (w 0x138a5c5c1dd0b11 0xdac55b4b8d9436 0x2e4614a81c4971f 0x992544c2951511)) (q (w 0x7f40f74b938122 0x2e5e0ee8260972b 0x19a360c3590d81 0x2e660b281670476) (w 0x2e6e096855502f5 0x2e7605f80470015 0x2812583cb070c69 0x2a0e0ca010382))) (q (q (w 0x12825cfc093012a 0x2682566c499159a 0x12825d0c1bf050e 0x3040054ba39686) (w 0x7bc0df821a974b 0x2e1c02689d5170e 0x2ea611981c4974f 0x7a25d5c3e30a01)) (q (w 0x7a62c3858f03fa 0x2eb619f81990701 0xec44fd846d0941 0x2ec620f87b0975f) (w 0x2ece13a827310e6 0x163a5dac6fd0651 0xeb41cb4bb7875e 0x2eee1d781e89773))))) (q (q (q (q (w 0x128a0f6c1ed058d 0x72c4e74bbd9746 0x9dc3d341cb83a6 0x2efe15785ec83a7) (w 0x17b25e0c3f30869 0x1b541274bc38eda 0x2f1615782de849f 0xebc3be88d9149d)) (q (w 0x11b424888f091b3 0xf441e484a0978f 0xb541c383108793 0x844f44bc99442) (w 0x20d24f4c4a3093a 0x7c1634bcb86fe 0x129456c4bcd83da 0x7c010858e979f))) (q (q (w 0x22cc2ff862697a3 0x2f561398b1297a7 0x16223bcc7790c99 0x14cc49d4bd78b46) (w 0x10325edc56f17b3 0xfbc1f24bdd87ca 0x2f7e2f2857887df 0x165a1e3c3c70775)) (q (w 0x15c4e745958b2a 0x3340af405580aa 0x1cc3d54057825e 0x132c0ab40cd810a) (w 0x2144d3412f932a 0x273e07b848a8b2f 0x2f8641881930f51 0x2f8e40b812b0fc1)))) (q (q (q (w 0x2f96411812b0fd9 0x2f9e40e812b0fcd 0x2f825f4c5190ac5 0x19bc2e94be191e6) (w 0x2fb6042882a97d7 0x86a5f7c6830d99 0x2ab25f8c261045e 0x2ab61318261008e)) (q (w 0x116a5f9c3590389 0x189a27bc4f708de 0x114424d47798ef2 0x2fde3bd862897eb) (w 0x7ec16882e70625 0x2fee56e83b697f3 0x2ff60ff81fb04c1 0x2e825ffc46f08ad))) (q (q (w 0x15e42c54c018b86 0x301618781c49807 0x301e284850b0fe5 0x712604c2110ff1) (w 0x13043df4c0b85ea 0x13043e54c0d8fe2 0x15e42c44c0f90d6 0x128e20584a29823)) (q (w 0x304e40e850b0fb9 0x5b260ac1fb03dd 0x2fda60bc53707ee 0x7841774c198bfe) (w 0x2d143198b249837 0x307618281c4968b 0xbdc60fc2f10389 0x1f9428c886c9843)))))) (q (q (q (q (q (w 0x278c4254c07980e 0x30962ff88869847 0x309e3de85ff0f71 0x2ef2614c4c10fa1) (w 0x28542a34bbd8c7e 0x8b40e24c2b8ade 0x1ae2617c1ff185b 0x2d2a060c3370182)) (q (w 0xfdc034472b8e56 0x8445514069814a 0x30ce19a82669863 0x7141ab82bd066d) (w 0x96612c82830512 0x151a61ac33117f9 0x26b261bc3910726 0x30dc50d49ad980e))) (q (q (w 0x140c252856e9873 0x1274530810a9877 0x2f440f28264987b 0x304631f8c10987f) (w 0x31062118429072d 0x310e00e802304c9 0xa34622c2870389 0x31261ca8430988f)) (q (w 0x312e13280490435 0x7fc0fd81bf17fa 0x313e1c98a40989b 0x196a628c5a30bc5) (w 0x315649f8c5394b2 0x315e30a82d50cb5 0x30aa62cc42b072d 0xee262dc56f08f6)))) (q (q (q (w 0x317622d853d000e 0x18cc10283d10b69 0x317e2d5858887a3 0x31861db800708ad) (w 0x26fa490c92104a5 0x19ac44a49bf896a 0x20c24c0c98110f2 0x1582497ca1d125e)) (q (w 0x19742858a971186 0xdcc32d48c3895e 0x12d43e14a1d8a76 0x9c5664c63904e) (w 0x12d43e64c65800a 0x12bc43b4c67895a 0x1f22634cc670fae 0x10ca635c8530982))) (q (q (w 0x2172636c393072a 0x2a637cc6918d6 0x12745308c71820e 0x21c425787d098e7) (w 0x1241304c7590ae 0x31e62e5865a98ef 0x2682298c3950a62 0x8bc11e826103c6)) (q (w 0x16ec2eb4c7b837e 0x31de63b826498fb 0x31fe20d842d0199 0x320610081fd04c9) (w 0x320e1c883e51135 0x2c82642c5af136d 0x4ac3ed4b218306 0xa6e14a829a990f))))) (q (q (q (q (w 0x1762644c4c31275 0x67448e4c7d98fa 0x8e42ef491d867e 0x13de06284f68473) (w 0x2c4a2efcc6718d5 0x155453b4b138cce 0x2cbe3308b2e94ef 0x2d2a4e7c559139d)) (q (w 0x42460d4b4b8aa2 0x2b062aa8ac09837 0x2bc253fc55b14fd 0x15544774af18796) (w 0x2b9e2a98ae691df 0x1102633c4cf15e5 0x60c54b44418ab2 0x2dd63308b74952f))) (q (q (w 0x1592598c5591661 0x154c3cd4c6b8cde 0x2d9e0ce8b668f37 0x3212461c1831185) (w 0x19845164c85837e 0x24963308924945b 0x295a3c8c66f0f21 0x156c3c24a578ab2)) (q (w 0x1e6633087988f0b 0x43e08780070221 0x2aaa088c66315d9 0x15445a6454b8a96) (w 0x2bb62678b2a9557 0x2ef2595c54d0805 0x15346354b4d8c82 0x2d6e31c8b5a977b)))) (q (q (q (w 0x1e425eac66717a9 0x154439447918a9a 0x2b8e3338ae28e53 0x2be2114c6690451) (w 0x8cc2e54af98ce6 0x19f434a80868b97 0x21e40c487f28d2b 0x2b1e00e8ac698d7)) (q (w 0x542645c1e1058d 0xf520a8c005000e 0x32040e244398872 0x9c2c18b94991b) (w 0x3246119821a991f 0x31dc6484c9380a2 0xdac6104c9184c2 0x163a64bc38b192b))) (q (q (w 0xee42504c998816 0x78c0ed89a09937 0x312e6258260993b 0xeea58ec2f51639) (w 0x14433b43bb9906 0x327e0268aac9907 0x32862c48add0b69 0x328e44185931129)) (q (w 0x32961c5836d1841 0x2a515c39d1455 0xd2c5974ca78126 0x21fc2c988929953) (w 0x21ec2c988889957 0x2fee5fd858e995b 0x21d44308b4b10a5 0x32c62c9887a995f))))))) (q (q (q (q (q (q (w 0x32ce42d85ff10bd 0x12723bdc77b0c59 0x7404b4cb588e2 0x193a65bc26518ee) (w 0x6da498cac11262 0x132265cc41f0836 0xa546104cbb8a6e 0xd646104cbd8716)) (q (w 0x902660c38b197f 0x78c6504cc380ca 0x331e15d81c4998b 0x2232664c4710c39) (w 0x21aa665c8910bfe 0x1bca666c7f10a1e 0x17fc40846f39212 0x333e0748b4a9213))) (q (q (w 0x189a668c47b0381 0x3943424cd38b26 0x335e149826299ab 0x33661ad8143066d) (w 0x2d2a5cec01d1739 0x306c6384cdb896a 0xd861b0836498e3 0xd963308789165d)) (q (w 0x2ab266ec289172d 0xe7c2224cdf829a 0x12d407588c4888b 0x338615782e0918b) (w 0x2d7430e847114c1 0x239c38f84068c3b 0x21140e8880296bb 0x339609587e499c7)))) (q (q (q (w 0x1a34673c17b11de 0x33a62d18afe8d1b 0x15ba672c13b19c9 0x16b43198ceb927e) (w 0x33b61c283870bc6 0x18bc2d6863318a9 0x18d42b4865a98ab 0x178c1c4856e99df)) (q (w 0x315467786310caa 0x184c5204c5599da 0x17044fe863519db 0x315662a85db18aa) (w 0x4c4397854b0fcd 0x10f467087670dce 0x258c2b0454b81d6 0x158607584af1696))) (q (q (w 0x178a3b3c9ff14c1 0x87466149ff8c5e 0x330e1578820843b 0x33be07b80e70f91) (w 0x1f5442d88c30e91 0x265443a87ef10d2 0x152c2b0881c9187 0x215c3e88865132a)) (q (w 0x11bc53388c3101a 0x140c0d3841f0a82 0x28740db818107e6 0x2b4c1c585a30c66) (w 0x18ec31c86550bc6 0xa5c62a830d05f6 0x2d4c551836d0c6e 0x152e4ff865a8a83))))) (q (q (q (q (w 0x2a8c14b836d0a82 0xb640e2454196a6 0x178c32d82970ac3 0x19ac3a448c3947a) (w 0x19ac26088cc93ff 0x24444ca88710fa2 0x142c3f54b539112 0x33c6432887118ab)) (q (w 0x5b40b3804100cd 0x33d616b81c499e7 0x30a467bc66b119d 0x222467881a310e2) (w 0x2d4e4ca818116a6 0x1f44614c4c11111 0x33c467b888899e3 0x6045a9830910e2))) (q (q (w 0x86c1314b53932a 0x2c82678c005003e 0x33e609d8bc512aa 0x33e267dc12d0fb9) (w 0x1fac4328cf98aaa 0x221c41087d1101a 0x15e42c481c719fb 0x7ac67881ee99ff)) (q (w 0xb8c40641eb83f6 0x1f0c07488189a03 0x1f0407488049a07 0x39c3e7480599de) (w 0x4ec4bf4cef83a2 0x33bc3ff88030f4a 0x38440284a10732 0x207c157887e9a0b)))) (q (q (q (w 0x341440681d1146e 0x31fc432855519fa 0x33fc0f58c910ff2 0x15b4610842d0836) (w 0x6045a981b10356 0x230c2e182390716 0x18dc31c863b0a82 0xe1432c85e283d7)) (q (w 0x62c0c787b09187 0x1304335855e96a7 0x178c14b8c2099fb 0x33fe46181eb0cae) (w 0x1f3c682c1d11789 0x33f43e187d50f82 0x1aec47386e91232 0x26543fc88890cd6))) (q (q (w 0x25e443847c18aba 0x2bfc0e283030f82 0x178c148829719fe 0x7ac2818657147a) (w 0x15e431d85411186 0x259c47741eb8c6e 0x230e03987b48f83 0x2202127c24f0d75)) (q (w 0x251251ec81103a2 0xb8a4a2c3c50796 0x4ac5904cfd81ee 0x187e23b861e99ff) (w 0x2a683c18d06fd 0xbd408541038206 0x34260048005060e 0x32ba685c0851085)))))) (q (q (q (q (q (w 0x1cc4584caf8e5e 0x10f45df4d0d84e6 0x182c36f8772977f 0x21ea15bc2cd056e) (w 0x1b7e202860b873e 0x1fde4f387f7106d 0x94c40681d110f5 0x222c37a88349a1f)) (q (w 0x15bc32a8c5a8deb 0x316e29b84dc8cab 0xe2a688c18d0f9d 0x199c4984d13851e) (w 0x3012498c3530a1e 0xa541c54c05860e 0x345e1cf84049a2b 0x5ea68cc9db0ff1))) (q (q (w 0x1c3268dc13b00e6 0xd3c5314d1d8a22 0x1dce491877294c7 0x347e142828b0389) (w 0x144628a85110e1d 0x3472690c4bd0acd 0x5c0eb4d1d8a2a 0x16246408ca083af)) (q (w 0x189c32485d49a47 0x16fe1f585be8bab 0x98a324c0891331 0x2f445fd49998126) (w 0x1a1438983a69a4b 0x349e04a89d4874f 0x317a694c1370ce9 0x1adc2de4c5f83ba)))) (q (q (q (w 0x314411989b68b7b 0x2d465a886ba8d6f 0x34ae2a781951549 0x13742b785331881) (w 0x2a745204d2d8846 0x34c603682649a5f 0x1d22699c1c704bd 0x198c4ca88530a32)) (q (w 0x34de07986749a6b 0x153c09d85090dc9 0xb440e24d398cca 0x34f600f8b949a77) (w 0x83269fc50b16c1 0x1b0c33f4d418d9a 0x290426a856e9a87 0x351e23c816c9a8b))) (q (q (w 0x35262b784d71881 0x196a5e0c89b1781 0x19a46694d4b8472 0x1ad635a8a7e9a9b) (w 0xb7a6a7c6ed13b9 0x4cc6944d518392 0x34da6a9c67f1a53 0x14944fe4d3781da)) (q (w 0x355e284864e9aab 0x1afe33f86bf0ae5 0x17aa6acc6131671 0x1d440de85730c06) (w 0x1fc03c86829ab7 0x357e69b867e9abb 0x2dfa6b0c08116e5 0x109462c4d1d9a3a))))) (q (q (q (q (w 0x290e5218262884b 0x1eb262cc0e11159 0x3f40054d6380e6 0x29be1028a6e81fb) (w 0x189c31684670c19 0x183613a8ae288cf 0x15ba6b2c08511dd 0x10a449f4d6793fa)) (q (w 0x6be0d78d489ad3 0x274a6a4c4ad1111 0x1b7415c4d6b887a 0x2254284886a8dbb) (w 0x35be38b880c9adb 0x2a6b8cb311019 0x1a940a04d73829a 0x23a412a41418cfa))) (q (q (w 0x1a0c5bf46a582fa 0x35de13287f89aeb 0x203236ec0b30db9 0x2ab43fc4d7981ee) (w 0x35f613087f89af7 0x1c5a6bfc27b0705 0xd524a5c0f71296 0xe3c1d243558de6)) (q (w 0xe964cd87f8871f 0x1f82379c073121d 0x24543fc490f86a6 0x266e0428846922b) (w 0x360603d80810281 0x360e11e823518a1 0x269a6c2c09504cd 0x9cc3794d8780e6)))) (q (q (q (w 0x1a0c366820e8de7 0x29ce2bc8a729b13 0x222a6c5c0730f41 0x1fe26c6c7eb0a32) (w 0x259c6b84d8f8d7a 0x36462d5858c9ae3 0x98a6c9c0730ff1 0x1f426cac211050a)) (q (w 0x26343fc4d9781d6 0x366e042817c9b33 0x76c1324d9d81d2 0x9d44534d9f8516) (w 0x28cc2858a249b43 0x1cdc24284ee944b 0x237646e85d89b47 0xf626d2c0730f6d))) (q (q (w 0x7444ab4da787d2 0x36a6285874892af 0x3ee07d86790d3d 0x1b7233ccda90fd5) (w 0x368c54f469f859a 0xfc26d1c8cd11ce 0x14243d743f180a2 0xfcc2184dab8f7a)) (q (w 0x23ee47d89b09b5b 0x36be3f6812d10cd 0x144e28b85130e1d 0xd9228bc4b70d65) (w 0xd044454db186a6 0x368e09d8da29b67 0x21c26dac13b153d 0xcfc3f54db78ce6))))))))) (q (q (q (q (q (q (q (q (w 0x7444908d169b73 0x36ee18381c49243 0x1f826dec637110d 0x1ed26dfc8410262) (w 0x91c4774dc19a36 0x239c5718b5112ce 0x2dda6e1c13b0682 0x230c3fc4dc59a52)) (q (w 0x371e07b88569187 0x372642880f7100d 0x1faa6e5c9671735 0x141c3a44dcd825a) (w 0x35ce0a78d729b9f 0x1ffa6e8ca630a21 0x1840b24dd38276 0x37560708a9e80c3))) (q (q (w 0x14ae29580d702c9 0x36826e1c6671b85 0xabc3a54da18ce2 0x6740cf87a09baf) (w 0x376e13a88849bb3 0x377633984ad0c59 0x377e23a847d024d 0x3786157843d0bdd)) (q (w 0x378e2f1823d136d 0x3796445850910c9 0x4f609e813f0d05 0x4fe2458a2b0919) (w 0x141438785990c59 0x5cc07788cd0d0a 0x12b403f8079027e 0x1e5c4a786910eee)))) (q (q (q (w 0x4fc283855e827f 0x4fe25686910e86 0x1f7a2afc1890fbd 0x8f42f145998a16) (w 0x211c573887a9457 0x21c4332888a95cf 0x37a6095817a9bcf 0x222214dc29b0715)) (q (w 0x222c4428deb8a82 0x37be33586651bdb 0x1eaa6e0cdc11041 0x334c4134df19a36) (w 0x1ed2669c81f1046 0x64c3d04df38326 0x9dc3da4df58312 0x6b41c54df7910a))) (q (q (w 0x37ee47788289bf3 0xe2a6a4cd4910ad 0x21440b496992d2 0x74e0e988229bfb) (w 0x292a6ffc12b14fd 0x321c3ff4e018312 0x380e0c287e6990f 0x38163d3812b0f41)) (q (w 0x2192703cbe504ee 0x6243f54dc19b82 0x239c4b38dc09c13 0x28960c48a249c17) (w 0xada706c3591a29 0x2a9c32780ab08c6 0x25940af878b1582 0x1ab435386ed12f6))))) (q (q (q (q (w 0xd2c03981851736 0x6540c787c4856f 0x63c0c487be88c7 0x383e2cb8848954f) (w 0x21f2708cbe3153d 0x4ec4134e13873e 0x13044134e1590d6 0x238434c8b0e9c2f)) (q (w 0x386603987a6961f 0x386e3ec84c11129 0x269a70bce170f85 0x2f8c5134e1d819a) (w 0x142470d4e1f8f8e 0x12bc42f4e218aca 0x38842b34e238fb2 0x289c039879e9c43))) (q (q (w 0x3a43e84e2582f6 0x45608a815e9c4f 0x1f6442f8a970fe5 0x64c0c7879e9c53) (w 0x210403b87ae9c57 0x13c627888410806 0x217c42e8cb30c9d 0x5a423e80da9c5b)) (q (w 0x69c1c5447d82c6 0x38be3f581c506d6 0x3842567c1a7159d 0x22cc3164e118b2e) (w 0x1272718c7970b26 0x2145f1447788ee 0x303a719c17d02f2 0x21b271ac5671c42)))) (q (q (q (w 0x125c2c74dfb9bf6 0xfcc29f4e3785d6 0x20a409d886c9c73 0x38f6094816a9c77) (w 0x714544c1a71511 0x39062fb88d49c7f 0x390e52783af1202 0x1cc3d7813b0f4d)) (q (w 0x233a722c17d02f2 0x30a617d818f1852 0x2102723c1490a01 0x2ce26f8c8171be2) (w 0x293c1d784a108da 0x392e516885a9c93 0x393641188ef10cd 0x22364488a2d1119))) (q (q (w 0x393e4258a2d109d 0x7b2728c8d31649 0x128446582c7004e 0xf442c54e53893a) (w 0x393e727884c8b17 0x2eda446c88d111d 0xebc2504e558af2 0x271634889c49caf)) (q (w 0x2146fe813b1081 0x162a72cc17d02f2 0xda463c458b892a 0x304c40d43698386) (w 0x1d9465a861a98f3 0x396e2d389b6996b 0x1f4272ec1bf053a 0x125450f4c299852)))))) (q (q (q (q (q (w 0x4b440d4a1f804a 0x2332730c7dd1cbf 0x4ac15b4d8d9b1a 0x209c3dd87f110d6) (w 0x12b442b42b7912a 0x39960398de89cc7 0x58a46ec59311b9 0x1f92733c043009a)) (q (w 0x30a2734ca4b115a 0x12bc40c4c2985f2 0x12bc3f14e6b8f86 0x17e45e84e6d8f7e) (w 0xa5c515838a9cdf 0x1644738c1c51457 0x2941e7802c9ce7 0x2961b58984805b))) (q (q (w 0x345a3fbc2430fed 0x152469f49858aae 0x34fe2a78e009a2f 0x3482472c67111c9) (w 0x684696454d8a9a 0x34b62ab8d9c9a43 0x1bca512c5491449 0x64468646f38322)) (q (w 0x22ee33588ba9a1b 0x1b9248ec6731239 0x154436f454f8a9e 0x1b7e33087788aa3) (w 0x296a372c6731a55 0x156c2cb47798cca 0x1cae2a4872a8b2f 0x1ad22a9c55316b9)))) (q (q (q (w 0x62c58746b58ab6 0x2c3e3308c7c94b7 0x36a2575c67115d5 0x19ac2a645498a92) (w 0x2d763328d568a9b 0x346a58bc3cb162d 0x19b45484c7d8aaa 0x6760ce87789523)) (q (w 0x3122222c5570889 0x2ae461045578726 0x312620288468ef3 0x223c42c8ccb1405) (w 0x845d14d1b8fa6 0x261c5594ac7958e 0x34ae61488709747 0x2140398bb11085))) (q (q (w 0x1cc57487d89aaf 0x2ba26cecc270bfe 0x1e843df8ae980e6 0x1ed457487d09b53) (w 0x3804725885e9c03 0x1f5c574885c9c97 0x392e7258ae98f76 0x4ac3e5864118c5)) (q (w 0x1aec4708e251736 0x12d43df879f00e6 0x9dc52d86ba9ceb 0x1f243d6885900e6) (w 0x296e5748e4b1cea 0x215a725c4b50fa1 0x6cc0d88e019c02 0x1e7a73ac1811a56))))) (q (q (q (q (w 0x1e9a73bc7bb096a 0x38940958d031b0e 0x215c4738da912ce 0x36a60748a4a9b0f) (w 0x10ca712c34b0e45 0x30ec5164e79942e 0xe2c19c8c3b86ca 0x143c1b24e7b84d2)) (q (w 0x21744288b8f0fc6 0xa6a73ec33910be 0x2a2c5b0429b97e6 0x21ac6668827087a) (w 0xe2c1788a929517 0x22525b0c2f71527 0x1402545c7f11516 0x33362b78bf388da))) (q (q (w 0x1f340748caf11cd 0x3362429c85318de 0x28b46514cd9857e 0x62c5744ca3938a) (w 0x21b2574c7bb0fae 0x62c3da4e299c52 0x296e52d8e7f8fa2 0x351e2998d470add)) (q (w 0xf436286c9041d 0x94412984f103b2 0x24ec50d80cd0a06 0x24a40068d47072e) (w 0x296c66c847d0252 0x2ba42ec859f0b26 0xa8410f8237045a 0x285c18e82dd0486)))) (q (q (q (w 0xe2c13482f105ee 0x251c529897b0ec6 0x1ddc68d865f0e3a 0x39d461488530d22) (w 0xbc417b838b1722 0x62c3e544f19cea 0x2a5c3f746c58f5e 0x1e82364c7d510b6)) (q (w 0x32fc2784a5b8316 0x2a5e0c28b9a89e3 0x21b43f98e8180e6 0x3a043f74e838f7a) (w 0x13c2740c7b910d2 0xd1458744f185f2 0x30ec63184a9068b 0x3a45424e85945a))) (q (q (w 0x1f64414886d150b 0x31f2743ce850f7a 0x1eb440c88510316 0x2a144344c7d8f92) (w 0x3a1c3ea87b9104a 0x71414a8ae918fa 0xbdc17882691a36 0x214c2788e750716)) (q (w 0x1a443bb87631852 0x38a2542c8e712ce 0xce447389671876 0x2e3c5454e29971e) (w 0x1b22545ce7d1c52 0xbdc5458869171e 0x39d44738967150a 0xbe4614885309e2))))))) (q (q (q (q (q (q (w 0x1b260c187f289e3 0x28b2429c64109e1 0x21dc542c87918de 0x12ec1a24a8b9852) (w 0x28b474287c91032 0x367450143459876 0x217c3de87d90316 0xe2c1348d1b068a)) (q (w 0x2ba434887770ec6 0x1f643648d86868b 0xbc45598c3b06d6 0x2a2c57483450672) (w 0x14721a2ce7510a6 0xe6c0748e330306 0x21243e98085080a 0x216225dc3eb0b76))) (q (q (w 0xb241b384bb161e 0x138c312845f038a 0x15bc50d841d094a 0x17fc1b2864d0a06) (w 0x1a443c387770ec6 0x239c4b3865f0e3a 0x12ee11a82690672 0xd9c3f986c91495)) (q (w 0x1f6441481c501d2 0x259c11a84bb10be 0x1b246d4436791ce 0x217c3ec88290fe6) (w 0x282c5598c3b1512 0x30a465e833906ce 0x239c4b384f109ca 0xd1417b88531516)))) (q (q (q (w 0x60c52543679cea 0x1f265448ab68977 0x32f407484bb0fe2 0xd9c42e87d7104e) (w 0x259c73a834505ee 0x33ca1a2c85311ce 0x32541c58cbd1646 0x15bc50d84e308f2)) (q (w 0x3a425d87ef0a52 0x1f5442d8825142e 0x39d4614834510ea 0x214c473896709e2) (w 0x2a1443a434585f2 0x60c52d436790ee 0x13c670084bb949a 0xd1414f82f7171e))) (q (q (w 0x1fbe73a834516c2 0x2acc052842d09e1 0x30a41b387ef1416 0x29021a2c3451cea) (w 0x135e2b7836789ae 0xd1617d82f90689 0x12345a5839f10c5 0x392c573886489e3)) (q (w 0x259c67347ef9112 0x1d946a5485391ce 0x24dc3f74a4d8ade 0x259c63e8797129e) (w 0x3323f7c52711ce 0x32840e38253126e 0x197c4a385790fde 0x21c452681c5052a))))) (q (q (q (q (w 0x18ec61482f904d2 0x39d417882f70716 0xbdc3888887068a 0xd141788ba3068a) (w 0x2c3a1a2c2fb1cea 0x1f4450186090c0e 0x1d8c444888b10ae 0x1fbe44286910eee)) (q (w 0x39d41c582f904d2 0x296e73a82f71526 0x32fc4104a85870a 0xbe43f74a5b94b6) (w 0x1c3428d8b6c8fdf 0x27140de859d0b76 0x280c25a86090c0e 0x1ed442b8e2f0fa2))) (q (q (w 0x222c34887870eee 0x9dc138826d1112 0x39d417c82f71416 0x2a1452d87ef110a) (w 0x177c45189c484db 0x6f428d870c84e3 0x16ee72588568a37 0x28ac4448591138a)) (q (w 0x9b473a82f7038a 0xd12136c2f905e2 0x1fe2136c26d0c6e 0x190441043458512) (w 0x31bc0c088ce8bbf 0x20723f7c87105f2 0x339a40cc819095a 0xc36d4a2b91c2)))) (q (q (q (w 0x27146518caa8007 0x215425a87ce8db7 0x1f542ff87d894b7 0x164c3138cb3096a) (w 0x1ddc68d86db14b6 0x22243f781b10d22 0x1f5465487d88fdf 0x33143fc4a858f7e)) (q (w 0xbdc13687ef0af2 0x1f4c6d487ec8fdf 0x21e451688749517 0x6044448c6f119e) (w 0x8f44dd4a9385f2 0x76c6254ab79342 0x32e404b4ae7838a 0x7841738337008e))) (q (q (w 0x714108826104c6 0x6c40d582f705e2 0xe1c574c2910366 0x2e842bc8bd0961f) (w 0x31dc20d8233012e 0x21fa591c26104ca 0x253c38e885b088a 0x1e5c32f8a2d1c9e)) (q (w 0x22242dd8a4108be 0x190c2728cb91116 0xbc40e28b2303c6 0x6cc0d881ab05ee) (w 0x9b43fc8b0f0522 0x3302222c7ef1526 0x9b422287f91452 0x37d470187b08fdf)))))) (q (q (q (q (q (w 0x223436d888890b7 0xbe4117894318de 0x28a4505838b06ee 0x2a4e5148c969287) (w 0x9b43fc87ef1286 0x28a43fc4943888a 0x1b6c4464b0f84da 0x318c25a8a848db7)) (q (w 0x15bc28187891c5a 0x222419c86db094a 0x1fbc4a18ab306d6 0x2c3c17c838b1416) (w 0x15e466246db888a 0x1fe417b86db0f13 0x282c0e246db84da 0xbdc3fc82910fdf))) (q (q (w 0xe2c63d87f89287 0x111436d8943052e 0x16ec718444584da 0x1f3c6d487e88db7) (w 0x208a42ac855103e 0x1fc2542c8591516 0x21743eb88271b52 0x2a1642a8a850db6)) (q (w 0x38c2545c8cf10e1 0x18f44334b0f98de 0x60444888730e9e 0x604467886e9647) (w 0x2e8e540887696c3 0x31bc5918b61161e 0x2c3e34887430302 0x239c4b38da90fd5)))) (q (q (q (w 0x6ac41087d110ae 0x11140c0863f161e 0x2a2e0c08a8a961f 0x21c2591cd350fc5) (w 0x68c0c08b23095a 0x12b442f4b238362 0x2a2c5918b6190f2 0x12b44674a8b8362)) (q (w 0x2a2c42c88731647 0x2c3c44481b10302 0x2c3e28485629517 0x17e417780e1134d) (w 0x99403682f7198a 0x6041c48a8b03c6 0x2a2e222826d0ff2 0x1f2261dc22f0389))) (q (q (w 0x146a3e4ccbd05ee 0x2d7c0e28b6d043e 0x1824303881f0fd2 0x18a4718859f0b3a) (w 0x1ddc17882f70c5a 0x111431f86910f0e 0x146c36d8a5a8a37 0x1b6c441451b9112)) (q (w 0x1fe4549851b112a 0x146e4428a8b04da 0x2fc236dc36b12b5 0x28a40f1838b18ee) (w 0x256c17c851a92b7 0x9b431f87f91516 0x7f4625451b888a 0x1e3a545c9b71376))))) (q (q (q (q (w 0x1fac2878b6d1456 0x21940c0888b00da 0x21bc286859a8f1f 0x17ec21b856709de) (w 0x18b431485fd0c0e 0x2c3c43b456791fa 0x259445987430ace 0x1ab435786ab12f6)) (q (w 0x6ac63788ef0276 0xb9c41088650f1e 0x8f4445838b0302 0x8cc648826300da) (w 0x2a2c10f8ba10b6e 0x18fc3fc82910c7a 0x111428d826d0aea 0x310c73782ee8acf))) (q (q (w 0x1e3e14881e304ca 0x1dee413877b1039 0x1e063c088e102f9 0x21dc4358d391129) (w 0x140c3bd87810c5a 0x35407080bf02d6 0x32e459c82ef18de 0x2c04b82c10836)) (q (w 0xe2c0c0809d0f1e 0x1b42c8822f0462 0x31dc13285e30436 0xa440f18c9104c2) (w 0x159c31e863f0ff2 0xbe4222851b04da 0x111661286268463 0x222c34887771962)))) (q (q (q (w 0x1f9a28dc889110a 0x62c3dd45678306 0x1e0631f851a8ef7 0x21ea47ec3991551) (w 0x1272515c26911ba 0x30343f34a939676 0xd2c28781149553 0x6ac3f5813b1cd2)) (q (w 0x17ea08ac8650302 0x1fac224878b054a 0x28542b7836b0a8e 0x18f443281150716) (w 0x130431388710bfa 0x1aa43478777094a 0x1aec3488e3111c2 0x8c441087d1038a))) (q (q (w 0xbc428d87810aea 0x164c51582f705f2 0x2dbc4ac800a822b 0x39a43fe884f01c2) (w 0x1ef4741806d00ea 0x6040d981ab1bf6 0x112454946a99052 0x28542b7836b0a8e)) (q (w 0x17f431e86a90716 0x386c3138b3710f2 0x38c44708777094a 0x4540e286bb0d22) (w 0x1e042ba82310b26 0xbdc17c82f10a36 0x2224442887b1456 0x146e4a28c38822b)))))))) (q (q (q (q (q (q (q (w 0x132429b80b9182d 0x2edc0fe8e508173 0x71c6504537964a 0x1b543da827704a6) (w 0x1aa606685790d76 0x14dc61488710366 0x4543fc82f70af2 0x19046d747818462)) (q (w 0x1edc35d88e114fe 0x212461488730366 0x15e429b81810f02 0x33123c0c231022a) (w 0x4542bc878105ee 0x26c08b87d08f03 0x381c3da8887145a 0x1aec470869902f6))) (q (q (w 0x1ad204dce1d019a 0x213c3de81178256 0x14dc04d88290fe6 0x21c40d9809b8af2) (w 0x8c43fc8c2905f2 0x1e243c08181022a 0xca234cc11505ee 0x29e23c0c34b0256)) (q (w 0xebc2b684151c82 0x1e2c06688528f17 0x21c40d988210c7a 0x18fc3fc8c290302) (w 0x1e2e11881150d32 0x31dc2fc8a9905dd 0x78c17b8389198a 0x45411886990f16)))) (q (q (q (w 0x285448084328d33 0x223470784a501c2 0x12ec354878b90e6 0x1fe461482f705f2) (w 0x45434c85790a6e 0xbc434c829b0462 0x12ec04d429b85ee 0x31042648a0e8137)) (q (w 0xd9444346a98846 0xbac2c5856f0a06 0x2e441c583390d52 0x222c2bc82f705e2) (w 0x1a6408a88710136 0x1fe4614823105f2 0x60c3e8409b8536 0x16341758e428537))) (q (q (w 0x4ac4bf458b875e 0x16343f587b50732 0x1a323fec821108e 0x37dc3fe8821038e) (w 0x3122346c0cd0976 0x5fa3fec6b10e3a 0xe6441087fd19ca 0x310426484490932)) (q (w 0x384084802d00da 0x270c11d84230d52 0xbe41788b910716 0x1a34614887105ee) (w 0x146c2da858b0c7a 0x30a417c82f710e2 0x8c404d863f0ff2 0x270a04dc699022a))))) (q (q (q (q (w 0xe2c1308331045e 0x1a6404d81e31452 0x6ac695409b822a 0x116c54d800a8477) (w 0x52c0a388711a8e 0x8dc1168cd908fa 0xbdc17882f90542 0xd6c11d8c290716)) (q (w 0x18fc17882f71c7e 0x8ee04d81150462 0xc942cf86831ab5 0x5ec313820b0412) (w 0x1db407280e304a2 0x269c36a88e10eee 0x17fc35d869114a6 0x82e0d588708413))) (q (q (w 0x1f4223ecc290136 0x208473f88870412 0x9dc3dc4209819a 0x1e2a104c2091cf6) (w 0x146e3e987b70316 0x1fe4614820910e1 0x15e429b851b1116 0x1fe41188c290af6)) (q (w 0x45411d847d05f2 0x8245448c208413 0x13bc43242098136 0x2b6c1cb423b92f6) (w 0x36c2fb8c170992 0x36e17581071942 0x2e42508a151771 0xa8411b8d4701b6)))) (q (q (q (w 0xbc44388b8f0716 0x8c461482f705f2 0x11f410487c9022a 0xbdc3c4409b8136) (w 0x36e04d81150173 0x256c1c48c771531 0x36c2fc863f05de 0x26c0f182f7198a)) (q (w 0x26e44481150462 0x21e206dc4a5157d 0x319417741159852 0x10dc2f682a5140e) (w 0x17fc51684a5093a 0x8243208e808413 0x32e406689a701c2 0x239c4b381b10302))) (q (q (w 0x34ac3fc8a530eda 0xa86445809b0462 0x1db44d380e10411 0x1ec443a8a5300e6) (w 0x6ac08a87f91852 0x4560c082310542 0x1de408a81b31a55 0x31fc0be41158136)) (q (w 0x8240708e528413 0x239c4b38a2d094a 0x34ac44382098ff2 0x39943de42a18302) (w 0x6cc15088290fe6 0x239c4b38d2b0356 0x26c11881810ff2 0x355c0bd42a1822a)))))) (q (q (q (q (q (w 0x11f640e812b0306 0x1f9c28dc0a5183d 0xbe44b387cd08fa 0x26c17b8c2911ce) (w 0x221c25d820888fb 0x11f404d82f9085a 0x4543fc82a10462 0x1ef420f884e8413)) (q (w 0x1b240bd8073010a 0x20a43f987d90256 0x26c47389670412 0x45608a87f905f2) (w 0x45404d80a51841 0x210208ac8890542 0x10143ca87e10a1e 0x161c2f183990b6e))) (q (q (w 0xe243138591164a 0x1c7c7408e830bfe 0x1a44473877712ce 0x190443881b318fe) (w 0x26c08a8c290af2 0x1fe4614820b0462 0x8262238a40822b 0x38446484a5093a)) (q (w 0x31fc0c085ff134e 0x20a46f487f28543 0x190c150888688fb 0x31fc473896708fa) (w 0x26c1188d2b0302 0x30a410581150ff2 0x39cc31341159112 0x259c23e85ff05e2)))) (q (q (q (w 0x221c34888e70eee 0xbe417b8c7f0976 0x454695842d0ef2 0x45417b851b0136) (w 0x1494509420b8136 0x10b415b42a18a46 0xa84281877905ba 0x30a443b823115de)) (q (w 0x1fe4105851b0136 0x45604d82f7022a 0x1f743d380731735 0x604705420b9036) (w 0x1fe4695863d0366 0x382a15bc1150c7e 0x34ac17c842d0976 0x26c31f863d0ff2))) (q (q (w 0xadc17b851b022a 0x373443241158136 0x11f60368c80856f 0x21c428dc7751115) (w 0x604320858b90ca 0x26c08a838715d2 0x167c55c89428b3f 0x167e08a82430136)) (q (w 0xbe4131809d036d 0xbdc4d08a8b0466 0x26c08a859f0522 0x32e410489ea8b6b) (w 0x190c64881e105d6 0x6c414882f71342 0x8c404d81150b6a 0x111c25142098b3e))))) (q (q (q (q (w 0xbac48083970862 0x8cc2e28c9104c6 0xa443218a8b1742 0x167c10481ab034e) (w 0x82604d81150462 0x26841048b3f1285 0x454148824305ee 0x11dc2fd42098136)) (q (w 0xb9c48083970892 0x2e842e28c9105d6 0x82431f85751516 0x26c08a82910462) (w 0x2edc5e880968413 0x114c59644778af2 0x1e3c00580970947 0x8bc1c5809d08ee))) (q (q (w 0x31dc17b82f1038a 0x8240f1826104ca 0x8c404d81150522 0x82a08ac63b0137) (w 0x24dc06684bb19ce 0x149c29c81c5052a 0x239c4b38871149a 0xbc417c82f7070a)) (q (w 0x1fe4614809b0712 0x18e46e04209822a 0x239c4b388710366 0x4543fc8c290136) (w 0x824652820b8302 0x82604d86370136 0x239c48c8a8104e1 0x233c439423198de)))) (q (q (q (w 0x8c6637823104e3 0x31bc1188ba3111d 0x8c647389190302 0xbe411881ab1509) (w 0x60408a88e712ce 0x216425688728463 0x20644134385911e 0x8244ae8ab288ef)) (q (w 0x8c604d823105e2 0x21ba2cfc95d1841 0x2e8a2dac8cf1c62 0x16d447389190302) (w 0x167c0c082710302 0x264a138c09b0412 0x1f422dac399038e 0x21c413884c105f2))) (q (q (w 0x1af452142719112 0x11c400583690b8b 0x1274207893b0896 0x2dbc4f6893f05ee) (w 0x5ec036856d06d3 0x239c070884512ce 0x26943d98a9f0d6a 0x6cc0d581811c62)) (q (w 0x26c104823104e2 0x71c4ea45f7822a 0x17de2fb88888bf3 0x992346c1151041) (w 0xe644c981c70712 0x39a403680e10942 0x259c0c0863910a6 0x1a343cb875711ce))))))) (q (q (q (q (q (q (w 0x17dc25282710356 0x1a3604d82090462 0x21144b38a9506d1 0x2a7c35a88e701c2) (w 0x22221b4c9a50f66 0x8c408a83690d1a 0x6ac0c0809b0412 0x17dc25282710366)) (q (w 0x221404d82090b3e 0x26c10589888463 0x3004610420b8462 0x26c118820b04e3) (w 0x1fac08b87b48417 0x14dc4108117908e 0x6ac0c0820b0af2 0x1fe41368d2b0366))) (q (q (w 0x45604d8637022a 0x14e41b78a4d0715 0xda61b68d148463 0x7141b484bb022d) (w 0x14dc410823105f2 0xbc4695857905ee 0x45431d87f904da 0x26c31b809b0416)) (q (w 0x45431b80b8822b 0x25a05cc09b0416 0x261c010809d0816 0x7142c78c7704ca) (w 0x82414881e305e2 0x2e431b82f70af2 0x31da04dc09b0416 0x41c4b640b983b6)))) (q (q (q (w 0xafc0838a06822b 0xdfc1a08824822f 0xb1a105c5ff0413 0x33da118c2ef018e) (w 0x9b604d8835032a 0x44438789230705 0x21ec0ca8b750b26 0x12dc34886f70ec6)) (q (w 0x9b441a888b097a 0x218a136c8850136 0x210217bc81f1b6a 0x7b217cc8171b6a) (w 0x1a44541459f8c6e 0x65441a45f784ea 0x12dc11484ee8d1b 0x127442b4229897a))) (q (q (w 0x1fe234cc4a5095a 0x65404d88350bee 0x17de442809b106a 0x33dc34c84370451) (w 0x20546da813b01c2 0x239c39b86910ec6 0x8a431c882e8453 0x303a114c6451066)) (q (w 0x3840828e17115a 0xb3c3b984668d6b 0x1794313837f0706 0x164c4c981c7058e) (w 0x248c19d8328859f 0x1c3c33a8a83015e 0x4ec0088dcf0d66 0x207c43182f711de))))) (q (q (q (q (w 0x1ad42508399059e 0x12b425b84bd10ae 0xbc0048cf7094a 0x259c34887770dee) (w 0x1d5c35d868f11ce 0x8a432286390f2e 0x8a6136863b0136 0x1a6425085b50461)) (q (w 0x215c0058107166e 0x1d5c71884a5095a 0x2ca43d942cf8f2e 0x7143f4827f0672) (w 0xbcc68b838306fe 0x76c43186f70e6e 0x2f4228869111ce 0x2cdc34c8231086e))) (q (q (w 0x12b44528857020a 0x2c40f8cf7094a 0x26c31d82cf1066 0x8a42fb826d0aba) (w 0x9b62cc882e817b 0x2fc0628699119d 0x2f4114800b059f 0x8a60ca855e817b)) (q (w 0x20ca233c1951055 0x26c346455f832a 0x222444280bd0b33 0x233406d84ee817b) (w 0xf5206dc8e70e6e 0x18dc30f45b58102 0xe7c42545f78bf6 0xe4c2368c9a8c3f)))) (q (q (q (w 0x1044035477388b6 0x18ec6f2874880d7 0x1f944d68db08ef3 0x45c005478990da) (w 0x1e3e6f288cc8f17 0x142460c47b99cc6 0x21fa3e4c88b110e 0x187e5a5848d0c3e)) (q (w 0x245a580e10b3d 0x209409f88ee8b3f 0x1cbc4b3859f10fe 0x12b44668de511ce) (w 0x4fe3bc87f910ae 0x4fc67b86b503d9 0x1de400488e712ce 0x167e3b989ea827f))) (q (q (w 0x1dce42b84ad19ed 0x166a425c3831069 0x71416489ff0a0e 0x9a411382630426) (w 0x1d5c2bf86e50706 0x12dc34886f70f2e 0x35fc043459b8126 0xcf419d86930d0e)) (q (w 0x1b9400886b30e1e 0x207c17b88ef1b9e 0xff40e381db0b36 0x20d42cf82c70732) (w 0x12dc25e86b50942 0x259c37b8cf7094a 0xbc00488e70d22 0x26c3bc87730486)))))) (q (q (q (q (q (w 0x4ec06d4087827e 0x1d341a08aa081b7 0x222c2848563106a 0x36a17bc4ad027f) (w 0x142447389670d6a 0xbdc42b813f1116 0x1de431b809b1042 0xa3405c4087810e)) (q (w 0x36e59188568173 0x129425089030179 0x233c34c844b020e 0x21c06d800b020e) (w 0xa340ed8260810f 0x21e043886481b7 0x2dd41b284bd1a39 0x1bdc1a08a2d15c6))) (q (q (w 0x1bdc588413f8d22 0x190404342f78d22 0x1a4e09f87d48b37 0x82c32783411041) (w 0x4fe09f88208417 0x222c09f82f71049 0x385c3498e1a827f 0x215c08a81ed020a)) (q (w 0x233c25284ad0982 0x21c04d87f9106a 0x28b410442f78b36 0x2ce2104c6910dee) (w 0x24c33b864f888e 0x166c10488348d27 0x100a104c88b0136 0x2b8c40b87a700ea)))) (q (q (q (w 0xf8466b826304d2 0x1dce1e9804b00a2 0x211c56b810515b1 0x1c7c35987150fa2) (w 0x1454280869311ce 0x13943b9820b0a06 0x1bdc25e84b70982 0x239c38f86910f0e)) (q (w 0x215c25281150016 0xbdc41a8209095a 0x26c05e80870b36 0x232c0f642099116) (w 0x82431c80868417 0x2332104c0870c7a 0x398c0058143180e 0x21a217bc2090f16))) (q (q (w 0x51c33c882f0f12 0x8242ae809b05ee 0x1a6435a885685ef 0x1ad4105459b895a) (w 0x1e3c256859b10ae 0xbde17b88e712ce 0x1f122cdc7c910c9 0x386c3ea8aa9124a)) (q (w 0x398c24e81050f96 0x1340a38aad04d2 0x8242ae809b0012 0x166c26084a505ee) (w 0x1ee44ec849c8cf3 0x166c25282090cf2 0x222c49287ea8b37 0x9a441a8865110e))))) (q (q (q (q (w 0x11c026814704c6 0x26c2cd80c50016 0xbde32182f70412 0x166e41e85190fbd) (w 0x245a33cc1491b19 0x20d43f585ff131e 0x514443888b1042 0x19e66b986790016)) (q (w 0xe0a09fc13f1069 0x1fe441a8aad04d2 0x13434886f7027e 0x12b442b81150136) (w 0x215c08a800b094a 0x35cc33c84a5095a 0x4fe104809b05ee 0xdc432d42f78c76))) (q (q (w 0x300455681c50472 0x13416381ed03b6 0x1a6427b845b08e2 0x55409f81291baa) (w 0x2f410488cf02b2 0x82610482cf05ee 0xb3e02780470ced 0x4fe09f86390411)) (q (w 0x166409f863d010d 0x1f7c0cd87a8810f 0x21c444413f9bb2 0x8262ac88568337) (w 0x265217bc65d1391 0xf744fe437193ca 0x13de0ff82a287bb 0x26522acc1e11a4d)))) (q (q (q (w 0x16664ca840f0992 0x82408483b10942 0x156e2ad88468cf3 0x1f1a349c1910f69) (w 0x19e42ad46b5831a 0x1c564e9888a8cf3 0x219217bc98f05ed 0x116c4fd45558aaa)) (q (w 0x2b1a3b9c007175e 0x19e40054779800e 0x1e2e31e85548f13 0x299a3c7c61114d1) (w 0x1f260e087b9888e 0x277a2ccc5990411 0x5da3eac26904ee 0x71c47082671b26))) (q (q (w 0x1f542ec87550ed2 0x221432e85930f6a 0x14040948789009a 0x3841cc84090816) (w 0x454223849d0932 0x15bc0c0841d0412 0x265449d8599132a 0x13d44f784988eab)) (q (w 0x14964ca85250a46 0x166429287551111 0x14962ad887b0412 0xbec28089270369) (w 0x127424c81050812 0xdc420e893b088e 0x265410484cb022a 0x26521b8c5250cf2)))))))))) (q (q (q (q (q (w 0x26541b885231276 0x2c5c31c87c886e3 0x14941b88157025e 0x4be2aa878b0c72) (w 0x26520abcb170865 0x4be2ad812f0836 0x29e21b8c4471275 0x1402292c5791c6e)) (q (w 0x128233cc9d5009a 0x4bc1d784c90a4a 0x8244ca855b081e 0x13242248a788a4b) (w 0x156c207812f1276 0x4be1048525132a 0x149600480bf1755 0x33843aac0e70fa1))) (q (q (w 0x16662cc855a8ed3 0x1bdc3fa86ab02ed 0x263c17b8381055e 0x2084443812f0cba) (w 0x6c40d288350fee 0x2fc5d38c3d0ff2 0x102c20485010252 0x29e424e849901c2)) (q (w 0x4bc49d844714c2 0x107420d86410c72 0x16642b781810ab6 0x18f42aa8209132a) (w 0x5de0708a4e825f 0x2652097c12f0aa9 0x1554097855b126a 0x8266688a04825f)))) (q (q (q (w 0x215a17bc4b50f8d 0x168c582440981d6 0x156e0fc8c848aab 0x166667485a30b12) (w 0x132c535844914f5 0x29b430b83108cbb 0x11ec2fd478994ea 0x8545c3478b88de)) (q (w 0x1f561e284988f93 0x1fd61c583191385 0x37609382d701b9 0x214e33486611121) (w 0xf1431a85f30931 0x8dc15145f3879a 0x21a6333837e90b3 0x271a11dc12f0475))) (q (q (w 0x74250487f8d56 0xd2c3f5488d8042 0x39a435686ed0656 0x21a2376c12f19ca) (w 0x1aac37b8869931e 0x240603a87a09197 0x240e3308663111d 0x18fc63f87fd1c89)) (q (w 0x1e2a48bc12f085a 0x2e9404b89d50b0a 0x161463b49258c7e 0x20d416182910f16) (w 0x39a435586f710d2 0x245c3fc89250012 0x3845338a150ece 0x30dc216863f093a))))) (q (q (q (q (w 0x30ac23784990732 0x1d9e097856b0c6e 0x21a60c881870f41 0x1e2c2c083031ce1) (w 0x21a441a82c30612 0x18fc3b384bb01fe 0x11bc24c849d14ce 0x15ac6158c37085a)) (q (w 0x160631b888b0c6e 0x2143b3ca230ff1 0x211c097840500da 0x232c103871d106a) (w 0x4bc73486ed0d62 0x2da43fc48cb9116 0x5fa492c06d010a 0x161442389250ffa))) (q (q (w 0xa6c07f82c30f16 0x232c3f58187106a 0x18dc31f839901c2 0x1604219812f19ca) (w 0x299c24c849d142a 0x15ac6158c3708de 0x2c4c41a45818c6e 0x98437b82690522)) (q (w 0x1fe4355820703c6 0x208448b8e690dda 0x12ec445812f0c7e 0x1faa2c2c637085a) (w 0x10cc465829b8536 0x20842c081050b0a 0x126424e839901c2 0x2854615846f14ce)))) (q (q (q (w 0x18fc31b8c370ad6 0x14ce2998a408b03 0x1d43d745858b02 0xbe40978db5134e) (w 0x4ec27742f9825e 0x1cdc43286ed825e 0x1264481843711ce 0x2dec09783c50be6)) (q (w 0x16062c285810a06 0x222a2c2c0750f79 0x18fc41086370b02 0x17ce2ab8e388b03) (w 0x1e2e7158b530f99 0x1ff63c58303155d 0x17ce31b85810be5 0x3844328d3910e1))) (w 0xfcc29f846f093a 0x29fc5810c6e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,17531416866987303042629638),(21,109960827576454),(22,435805674616520401644369838214),(42,15717511525130361974661126),(43,703177750965524787600633831443),(48,66498483964537087903039633),(52,435806883542358030672054009992),(53,8892262983219339722893),(67,614087779472288341232139903070),(70,792729752825897095),(77,1116998822741934174),(82,1085473624679514269),(91,916177787583101432530488442964),(92,1085468127255666827),(94,614090803521052000414520320094),(96,56826413423925238221193367),(102,113259361722383),(109,1085468127255675049),(110,534854175943384603354314457224),(125,25993897478173524536410118),(126,824242854582894726),(129,968358042658816138),(135,117659959230615),(136,1657393389933232205),(138,986407080079843475),(139,69521167570066619963170950),(151,95),(158,1824007880823758854),(159,864776900026572833),(160,27202970889757340920266758),(168,102265051635847),(170,119859250954395),(171,76171514204273410408284304),(187,1040449725517127703),(205,74961887142613322904117342),(206,4612122919274195460125),(215,123709823328401),(222,222104838832168),(224,623997044361407791259610415304),(229,31131758528153741401669642),(233,8855274904080005603375),(235,10847144907794660253719),(244,8523413684433464967302),(245,139104396050625),(246,599232499111764944048062873734),(260,623997044361407791259945992392),(261,599232500034115663481835536518),(270,39216363952735839507381492535377657994),(276,105563586043937),(280,8929174493463661822102),(284,1941681),(285,1878120897555611674),(295,4722789847626051567654),(300,58337570675922776699854991),(310,8043645193034236928064),(312,76473708761179822224761007),(320,33851841631294956146851856),(333,10470228001),(336,132506252452059),(342,17833685210871661313736710),(347,14631010331),(353,102266796662930),(355,8929061901822569136274),(359,8486466158036507517062),(379,7600743172038122463310),(380,539804123670973337397513945110),(394,136352328237208),(396,136351657074840),(406,4722789853673566847002),(418,106114751733806),(426,37478951172067865624117276),(432,139100906021032),(434,4612231017210527318076),(435,132506252419225),(436,1139516820207960209),(440,1013430327111737551),(450,9150666047630171045977),(455,30830707804499984368852998),(466,932347939015188526),(467,30830781564451929039388678),(477,569518312424582741825109966982),(483,1035947225669755014),(484,128107534688406),(488,16108036313),(490,27506161805062804009533446),(492,2878034390303264292870),(494,9187491979034602627275),(503,121510666264714),(504,130305953980587),(508,138554371711148),(516,117651435364375),(530,16174973073),(540,225331384349031170059056332806),(544,1540294300318351379),(546,13873041484916540252264),(561,105563317608481),(563,927847082864787489),(571,9150593984536695742522),(574,128104850071567),(593,8966158069548157690003),(605,85772108693537),(612,123709622509772),(619,1085491220019675289),(622,123709622419609),(624,136903761952921),(632,6937153602757642903437406078885910),(635,1080969475564863632),(648,1837537373954220104),(649,1837521980522823709),(651,14315218390085811142728),(653,138544975405088),(654,29017651170518961222123548),(658,66499000698578074529357971),(661,66196547657538609962229900),(662,121510733349021),(664,76473561182720885484126380),(665,132506252451997),(667,9150666051479267893455),(669,139103053611165),(670,8929206035155875692742),(671,4929172769079147181924997994602528),(672,139104932995265),(673,1135030266232520860),(674,932353984919879819),(676,576514084724539421),(677,76473745654671269990727856),(678,12987052816778052313120),(679,4722803382613182726166),(680,12323460919185893875726),(681,4722776353871411855374),(682,75264524642109967430238414),(683,123159598186640),(684,7637789816663504404615),(685,1135044011469643943),(687,1035933474257379361),(688,16443080872),(691,1008892084880678937),(704,73450545571837270575210702),(706,1134986279256711183),(709,138553499271200),(714,37783101318067910724976692),(715,576504186167099414),(716,76171514199764864320585902),(717,9298023790046486437952),(719,599232500292500697545736077446),(728,1139514621654532253),(730,27506161805062804009533455),(733,117657945710681),(734,4132561606655254822952),(735,4575283473772280610860),(738,7121253956603356496011),(741,131957301805227),(746,7627097173532180577970737516093488),(751,1794106),(756,4722888963654916227154),(761,73450397984372782437875856),(763,9150679559528766914738),(764,837765747488931879),(773,126449676312647),(774,37783101250491923128770592),(775,1139547611231748312),(782,9298262528113656627335),(783,6937183316948720518830955654995990),(804,842269899086766219),(807,1085487921149665487),(810,9039918025895102906524),(814,616567590700005037278085365960),(815,28455207006),(826,213856219643910),(827,8486466158039661658246),(828,4462672394016633341968360865579150),(829,9335174029561080512725),(830,218254266155014),(831,213308745809960),(832,34456525915544702910005266),(833,222652312666118),(834,224851335921670),(835,224853617901608),(836,3449143),(837,4722875446806505193504),(838,12885696545),(839,3547451),(840,27717009502),(841,9664208929),(842,23575750664013640577925126),(843,3481873),(844,945838393240854617),(847,35365286342613526883942406),(849,3547417),(850,28411490944058791521599502),(851,3416349),(852,1013428124396994705),(853,3383583),(857,213310893555784),(858,927825091357057057),(859,76171514199765414411894955),(860,56826413423925238221193362),(861,28992077918),(862,106114953126063),(863,459421591307386920),(864,106115557187752),(865,3186983),(866,981868291314892833),(867,3186987),(868,1134992876326101017),(871,3383599),(872,20335034462),(874,3547439),(875,932325396946477190),(876,3186995),(877,869290946961080477),(878,34456525915544701768908806),(879,4612231017761222754364),(880,3383607),(882,6510092348),(884,3547447),(885,3383611),(886,1558296054712647739),(888,1589841045326987352),(889,38689094508320955268513809),(890,1441290432109043760),(893,3088705),(894,173176772771878),(896,3547457),(897,37480131907821365445066780),(898,3099395317538511470598),(899,3318091),(900,3318099),(901,220457719136328),(902,222656742391880),(903,224306009833544),(904,139101174472872),(906,13651725588179337232434),(907,1288077325875019802),(908,2810167),(909,3023183),(910,3481935),(911,3514703),(913,3210003717241516040217),(914,1666456668710273139),(915,3383639),(916,34760011924706101771681818),(917,2596433184796295188168745448374294),(919,3514711),(921,3383643),(922,2842911),(923,3514715),(926,27112816739),(928,4722803380417313587217),(932,576514084926357536),(933,4722789854223926706202),(935,563003285842886688),(938,10200997911),(939,3449191),(940,3481959),(941,33853797224871843798024232),(943,1085494518957547718),(944,576509136654090295),(946,1117027414004408500),(947,869288196302815278),(948,1396199455086567479),(949,3383667),(950,3416435),(951,3449203),(953,8929206034605582499975),(954,68725987041312),(956,8929206034601757237383),(957,1116971880478416921),(958,1040449725315760270),(960,1414199006430904349),(961,1824024375511933004),(962,38688983926947801589170246),(964,5050916748232006472816148891484312),(965,123155504037921),(967,616567590663134072626495529160),(968,508960090381549647),(969,16913375404),(970,4722929496601989464156),(971,28186771550),(972,563016481660272734),(973,38689869442725882091987023),(974,824256598411174023),(988,69521315274641193637101768),(992,1932094271880691726),(996,69520134529876093897367686),(1002,118761685926089),(1015,869291496649851040),(1018,5111781296717240300404234865836184),(1019,1080969473349263407),(1021,1080959577744744497),(1022,8892339555959286399009),(1026,117659959230487),(1036,8265105217604838694970),(1052,864793938631483456),(1061,1441257442465153056),(1065,138554572284025),(1066,5801338663746843256998559864307744),(1068,8855301943827094438029),(1069,123155772473377),(1076,85771571175457),(1087,1292603466162077728),(1094,118761685377159),(1099,1504255607157899334),(1100,1810649),(1101,113813011112078),(1102,1360113478899417105),(1103,2629919),(1104,1445707159580131350),(1105,9150621011627119288416),(1106,9150621011629736509529),(1107,4722789856972772868128),(1108,10589007594799740878880),(1109,9150666047626010296409),(1110,1288079525166710806),(1111,708176663915671775896394014742),(1112,38689094508314357192114190),(1113,3449209),(1114,1008908577555570715),(1115,119311441690777),(1116,4722803380414159470614),(1117,4464634536727109369888),(1118,1585337444088872992),(1119,193520556769345),(1120,1035947773545725979),(1121,11678121999),(1122,38690090808156164995727385),(1123,11806492703664504045597),(1124,576527280542302296),(1126,4722803383716721393696),(1127,576514084926324768),(1128,2892091),(1129,136355549880488),(1130,9150666051479267770566),(1131,111610229284998),(1132,1040449725315334286),(1133,968387732693991562),(1134,4722911480553876996144),(1135,14228775057),(1136,3547423),(1137,11142297321521979711530),(1138,1441214007527989280),(1139,28723642462),(1140,2482463),(1141,8855139778499468304443),(1142,792347517355773034457530327072),(1143,1288079525166710798),(1144,977397681265098894),(1145,123154966519841),(1146,1855553419583291424),(1147,34456378341592113233592338),(1148,136355079839911),(1149,4722789856971900321809),(1150,118761684787223),(1151,132506722082992),(1152,702640712008826895),(1153,136355549028477),(1154,1288082823433101326),(1155,2629947),(1156,9150404784419448447030),(1157,1044962122311065775),(1158,1918668573440794230794),(1159,7600761188634916823101),(1160,106114416181401),(1161,106114751783065),(1162,842267148361449518),(1164,3514721),(1165,2892097),(1166,29319919527907518688133149),(1167,1008911879848861720),(1168,255044061059638563850640809998),(1169,1842034374364004401),(1172,102814874558598),(1173,316941969902793790644325449754),(1174,2580767),(1175,138553499058305),(1176,4612208486017445404701),(1177,25390246441294180282368039),(1178,123709890977999),(1180,1139534414675706009),(1181,15101231311),(1182,1013430876330262681),(1183,139103322218696),(1184,12953419929),(1186,133605361377481),(1187,3481903),(1188,2629943),(1189,391843407506702362),(1190,157783609884694),(1191,3449175),(1192,2810143),(1193,3088727),(1194,2547999),(1195,38689426680315922522431502),(1198,1139516820342284448),(1199,1040432131183337622),(1200,9150593984536427307062),(1201,2892119),(1202,3416445),(1203,3514655),(1204,869297544232173721),(1205,240188780772721979183956623392),(1207,103915594293390),(1208,18136064257745605194104854),(1209,842273747645841542),(1210,3383631),(1211,2892111),(1212,139104395993309),(1213,3416411),(1214,2744607),(1215,355822855616938001),(1216,138555109933185),(1217,136355549806721),(1218,1504258906229694478),(1219,1139543209829310624),(1221,1044962120432017583),(1222,1040432130981970062),(1223,1134992872366907451),(1224,138548934615101),(1225,13208413754460270542886),(1227,1008926173768187931),(1228,932341891634380939),(1229,13824811023),(1230,972895731307430035),(1231,118211795427475),(1232,9150670557827942449320),(1233,869295345141883022),(1235,576512431497592846),(1236,72543814295617704243101838),(1237,3481969),(1238,1135030266030686301),(1239,131956429463696),(1240,11806492703663698739217),(1241,14631395466),(1242,6494024117452704669832),(1243,1135039612819210412),(1244,1135039609061081257),(1245,76171477306276163790143656),(1246,986406530055766216),(1247,316949224343168704206558650393),(1248,3039543),(1249,1135011022429847708),(1250,576527279736995928),(1253,38688024574646132423262234),(1254,58337054090517623562469515),(1255,1540279456911474743),(1256,1693419988130209817),(1257,13651153631026661179442),(1258,837765749099577482),(1259,132505379922124),(1261,96218677321870),(1262,11585073225236054728730),(1263,96768432914478),(1264,1103514963975757970),(1265,9298086821201158496334),(1266,1013430327178813600),(1267,1080943079768596527),(1268,8486470663288824971407),(1269,8486470663288824971398),(1272,123709890977992),(1273,118211594215559),(1274,995413729243398294),(1275,121510464995478),(1276,134704738697416),(1277,968389382498336903),(1278,136904298930380),(1279,544988887534764064),(1280,9298280542513307254996),(1281,13872528070710125060121),(1282,9187577558973267247304),(1283,8486326530506415587462),(1284,123709890912463),(1285,106115020226720),(1286,8855306449626147848336),(1288,74960522106096258303393944),(1290,123709555318944),(1291,9150598488137598763160),(1292,83022926962826),(1293,123709823721632),(1294,9335151509361906786461),(1295,119310837670039),(1296,136905573990569),(1298,38689205305894383684870173),(1299,1288077324331466777),(1302,563016481593081944),(1303,4722789871818260496410),(1304,15503794342),(1305,10551947485560401297437),(1306,1121520016703504534),(1307,3468235611326839439374),(1308,1441220604597633053),(1309,8855450584058294812829),(1310,9150620988537844391975),(1311,38689205292383033905905686),(1312,16175079636),(1314,8523206506205483950226),(1315,1085494518957400233),(1316,224855966539786),(1317,10551960980964577091606),(1319,1040449725517127830),(1320,170430141227058),(1321,27918336094),(1322,38690238350587407785787421),(1323,15090724729618744590346),(1324,1121530463809020120),(1325,8486466127797655748697),(1326,576512433041326102),(1327,4722789869067065245721),(1328,118761685926023),(1329,1842040971433844776),(1330,1950088878576943126),(1331,8486475169637500305608),(1332,75264635363109005894017224),(1333,9187573055923462799573),(1334,136904701657257),(1335,127008761110697),(1336,8560329705974331457736),(1337,1089998117309563015),(1338,1121530463808970968),(1339,1558296054712582203),(1340,1040450275608510671),(1341,75264118786712700272099528),(1342,4462635249165255837419295248351370),(1343,1288072926284955665),(1347,26297235985448724523532298),(1348,106114483200145),(1350,459421589025406982),(1351,95669055742095),(1352,544987236320804896),(1355,1288079523153321998),(1358,9187573055923462873301),(1359,576512431497625622),(1361,16711688364),(1362,576512433712496672),(1363,85772108308513),(1365,12618090910408166268998),(1368,27506272508047443628711954),(1370,824242854582960266),(1371,76171477306276164662591656),(1372,1085473625619144864),(1373,30830486416546749686562822),(1374,75264524642109967228846280),(1375,118761685434451),(1376,1558314196654506013),(1377,106115489857585),(1378,544757697290793403921059741836),(1380,827042477460491792596377092168),(1381,1085494518957662409),(1382,972895730300936330),(1383,1085473625686122641),(1384,1121523315976626377),(1385,132506990485680),(1386,12322848430735546228806),(1390,127008761258150),(1391,1040450275608289415),(1392,11806479219254303875113),(1393,4612109392530448449568),(1394,225331384385924658206475477010),(1395,6863013053119621095596),(1397,7708107968796173888456230609363004),(1398,9187568539678377894089),(1399,1085491220020125856),(1400,133055538454729),(1401,8929264583050610270409),(1402,118761684885527),(1403,13023977812529334452253),(1404,3579091739246523285536),(1405,1697298636805591089158),(1406,13651113095329265180691),(1407,8560329705972183711912),(1408,136903762043084),(1409,1121523315976560841),(1411,9298280542513307295960),(1412,76171514204273961841959128),(1413,9298280542513911234761),(1414,12684984488),(1416,11806492736650255753248),(1417,11806479192865622065184),(1418,70126220951342823417364654),(1419,138555177189577),(1420,842273746773524627),(1421,108208048433055081739894822),(1422,16711606444),(1423,139100905865373),(1424,10551960978765352484889),(1426,1044962122311327951),(1427,113809252556943),(1429,1504255607157899278),(1431,14020088512500852293692),(1432,1288077325875019790),(1433,819750800968704143),(1434,127006881923177),(1435,1094493471136735379),(1436,16174973135),(1438,10551947485560669921312),(1440,1044962121035997319),(1441,1089990971155439762),(1442,9187519004480523329683),(1443,1040449725315375251),(1444,15906537672),(1445,12618090910408166268950),(1446,968382784086392978),(1447,13577380165530571038768),(1448,4722789854223926640666),(1450,34758831188952051053969430),(1451,1121528813870399686),(1452,136904298930383),(1453,1121523865262686420),(1454,14020088509750865256508),(1456,9298167937122211668057),(1457,972895730904776839),(1458,1013428126947156118),(1459,37782510954694209209499677),(1461,8043712770121613295754),(1463,968387729405624455),(1464,103916399558813),(1465,224854087524358),(1466,11806479223652350337056),(1467,1747432393037717551),(1468,222657211752454),(1469,123709890822301),(1470,11806492703664504217632),(1471,1819489987075645487),(1472,1085463729074946190),(1473,932356186829086859),(1474,981904030141407378),(1475,8486322025257252274310),(1476,2878034390303264333830),(1477,1044962122311000233),(1478,614086269680446730454357508248),(1479,106115557032093),(1480,869293696008650897),(1481,932341891634348177),(1482,1049465169229701254),(1483,1040428282691272873),(1484,544755278406032920444406988938),(1485,1288079523354746894),(1486,10403111055),(1487,113811198722191),(1490,98416425255046),(1492,130304208887976),(1494,96718788228419618215272465),(1495,968391031765778567),(1496,1085490669390921744),(1497,8265073642925665427503),(1498,2213875031463086571546),(1499,1040455773166624934),(1501,69823804979453883109982342),(1502,12987016787981905813536),(1503,111829918476942290041921591),(1504,72543814313632103021019278),(1505,1878064824006098994),(1506,1396179110363324454),(1507,977399330801049742),(1508,75264635255000071962632344),(1509,1441257442465251360),(1510,599232499111764944048062873743),(1511,118207567044679),(1512,127008760782983),(1513,15532735039543343734888),(1514,96718677547955175890878481),(1515,1121528813870399654),(1516,123709890879645),(1517,1013428677307007133),(1518,8043712773423704948874),(1519,1859699),(1520,123158188392481),(1521,927843788289327131),(1522,1080966175620202523),(1523,1008908581582143515),(1524,871548477895258300936769241117),(1525,1657386792527921249),(1526,927847080649941007),(1527,164378196393990),(1529,8117553800061904306330),(1530,8080646800015084404883),(1531,316949224343182218854402818080),(1532,136352328212647),(1533,8523413693231168536710),(1534,11745444009),(1535,995415378779332754),(1536,9335169526511208620205),(1537,1089998668676251814),(1538,16711516313),(1540,102815948431406),(1541,136901479989416),(1543,9150566928848098377817),(1544,127558852501670),(1545,8264979100320718872634),(1546,126456052375686),(1547,8301958174457740894356),(1549,968374537145409671),(1550,136902151078056),(1552,12953510060),(1553,9298248997517256466510),(1555,9298248963432396005392),(1557,76170628652458287555674268),(1558,98967926169768),(1559,12081045675),(1560,1121502422638125227),(1561,842269348727054478),(1562,103916399616169),(1564,9298172442926029996188),(1565,103915929821352),(1566,7969961829223346929810),(1567,1040455770549117063),(1568,15101231249),(1569,96768768532615),(1570,1085466478122492072),(1571,132503232192687),(1573,837766299459616934),(1574,12483682473),(1575,16175079625),(1576,1121528814205984944),(1577,76473745668184817652138172),(1578,85768417288283),(1579,1139547610761887925),(1580,1288112512663248928),(1581,1013431426757140633),(1582,4908912642396202648349303235002568),(1583,1121523315976298665),(1584,65894353330339971014918343),(1585,9150422813659485626426),(1586,118761685573767),(1587,9187568546825404866761),(1588,1117015863091470423),(1589,1135030261869674529),(1590,131955691208848),(1591,1117015867252736089),(1592,7932924208295196156042),(1593,972895731106373770),(1594,123159664853081),(1595,96768768655499),(1596,8265123232005697019962),(1599,132506251026447),(1600,128104850071694),(1601,69521130766643865874161798),(1602,1135044011469701289),(1603,837769596718465051),(1604,123709622509775),(1605,73146875099735434166681735),(1606,1049437680969285774),(1607,128106460790951),(1608,1067455378080784550),(1609,130305752514731),(1612,1040455772629418127),(1614,74962293209700666021634215),(1615,792729752087707787),(1616,9150666051479267508390),(1619,932341339932188806),(1622,136354877808745),(1623,1062225701984066208323351543830),(1626,9150688575523980214422),(1627,7600851288121161212048),(1628,1085481320455569560),(1629,1013431426757615773),(1633,102262299353139),(1634,74962256293718160435437736),(1635,842273747646120104),(1636,1135041812513841332),(1637,9298249016208954138736),(1638,68010194907120753219731610),(1639,12618090910408166268953),(1641,931005871798895159291025457210),(1642,1841985993033531402),(1645,103367622207080622914215958),(1646,1040437628540108969),(1647,8080516174183870578843),(1648,1396179110363324438),(1649,8486430115490425069607),(1650,119857236893723),(1651,86446239585475346231984142),(1652,75264524642109965081100456),(1653,1139534415280013472),(1654,1139547611366039777),(1655,8486186851289478258711),(1656,6862981525173181931655),(1657,544755279439118145865691332752),(1658,11544101013),(1659,544988887534731296),(1660,34759974887084621046194201),(1661,837755298705260571),(1662,170430141227046),(1663,10551960980966120595481),(1664,170436516429846),(1665,963872585039691799),(1666,11437499296285878313007),(1667,1441222253865304089),(1668,136901345599627),(1669,1008919572671488015),(1670,4722789856971900239889),(1671,11142869348493644128270),(1672,1035911484024561697),(1673,869298093920878737),(1676,93469830922286),(1679,98967926202513),(1680,123705595469969),(1681,74962256293718159898493070),(1682,8523413693231168536719),(1683,7637789812264853913735),(1684,213858971246598),(1686,10551929466763308433433),(1687,1121529914053157089),(1688,96768768655375),(1689,792729753094307879),(1691,213858702778378),(1692,4612122917622981591062),(1693,12013895848),(1694,1049465169229701263),(1695,1288082823701569558),(1696,1819479541178261514),(1697,162181455118376),(1698,1121528813467697312),(1699,8301994203254759858316),(1700,136353803935833),(1702,1693419988130340967),(1703,15385102504420222361626),(1704,1396146124410445865),(1705,2176950012070290743302),(1706,1121520017106231513),(1708,1139547611366039759),(1709,1000367381845531651190460612648),(1710,222654258888719),(1711,2029376059480614297610),(1712,1842015682263474191),(1713,963849490866233359),(1714,10551947481162623344672),(1715,1121520017038999712),(1716,139103322218641),(1717,111830250545370408986271794),(1718,9298276025712023183453),(1719,1288129554824822810),(1720,1932144301538803726),(1722,19646963250823611354791942),(1723,96768164479022),(1724,12214525975),(1725,792727003308638254),(1726,96768433111086),(1728,27203745788116975902408719),(1729,1121528813870096557),(1730,932341341542989959),(1732,2140020494574620327942),(1733,702640709861343247),(1735,106114953125934),(1736,1121523314097201318),(1738,842269349196734606),(1739,83568722632727),(1740,1040432130646196270),(1741,10551960991960700026902),(1743,824254950418817166),(1744,4169387534761486311456),(1745,316941969976585272188394233888),(1746,1080943082922696719),(1747,3431445719713805582342),(1748,86441664482177448709169177),(1749,9298140877039728304144),(1750,1008927826391924880),(1751,1080983767806246939),(1753,138542827675707),(1754,4722789871266356789270),(1755,15033442369),(1756,85766269542459),(1757,136900741759129),(1758,2072690),(1759,8043708243427744768027),(1760,86446239720610825192726560),(1761,37782400260706323283697696),(1762,19647221518752543628550150),(1763,14361747479),(1764,981902378725490711),(1765,1932094270068727822),(1766,10469728283),(1767,4722803383716654194720),(1768,37782510950181813489213480),(1769,837769592356388891),(1771,38689869402176441069002778),(1773,131945757810735),(1774,13872496536165609562177),(1775,8154420235271450837128),(1776,111829881506892948957519927),(1777,1135039612819316912),(1778,138553095626845),(1779,16913268865),(1781,139104395731064),(1782,106111194562672),(1783,106111530041441),(1784,5801308950768048714567620959264800),(1785,9664471073),(1787,131951059410991),(1788,869298093987930257),(1789,86447494243346117275418638),(1790,927843781712404495),(1791,10551893426970166534161),(1794,837755302261776400),(1796,10469777441),(1798,869297544030847121),(1800,510087516992149416944947429398),(1801,8855473044873370263623),(1802,1117012566838542363),(1804,837748699420811279),(1805,9298275989428407902297),(1807,708163969013839111175342243872),(1808,7140032177224197023707483073110048),(1809,9298122867041077305433),(1810,4612077864033380966425),(1811,10201260055),(1816,4722911480553876996184),(1818,7140032177226632102028646422396960),(1820,1135030266232520916),(1821,1135026965348057115),(1822,8117414155483744403483),(1826,708167595791243879978815979542),(1827,8117553796212875042955),(1828,1085494518219399318),(1830,86447051521488347440873486),(1834,1089998117846769830),(1835,1040450275608486038),(1836,708167596529302794111547605014),(1837,9298244507665215881385),(1838,1135039612752240809),(1839,981886977240703003),(1840,981886983817609243),(1843,6936745975222539288715),(1844,86446239585475346231984150),(1845,7896044216647773003834),(1846,7895909108658951888924),(1848,8892375584756506886304),(1851,9150269686874108518416),(1852,5030631860934444735308793803636880),(1855,10201727009)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522541,get4 s2522541 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522541 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21c2233c4671085 0x65441748cb8d1a 0x1604465853e922f 0x20c40c687cc8a7f) (w 0x249e10281c4924b 0x2a240d38a0b136e 0x222a49bc637053e 0x150c2f989370a7e)) (q (w 0x8ea29fc6370b02 0x153c3a280e1157e 0x2194442813b177a 0x21c431b892f108e) (w 0x160429f85031196 0x1ccc21b86ec8477 0x15940708743093a 0x219409786651a72))) (q (q (w 0x71229fc50310e2 0xc0c54485f38612 0x64c3e887b50e8b 0x150c29f8871031e) (w 0x160411d888b0c6e 0x8ee31f88210c6e 0x65e3e881970fd5 0x61c3f2453f906a)) (q (w 0x24be0c387ea8b03 0x24de43885690475 0x18dc49b855d1c71 0x228211dc23b08ea) (w 0x22860978d0701ce 0x2a9249bc12f15c5 0x1b4412a4943825e 0x2182368c12f03a2)))) (q (q (q (w 0x1aac6b24917922e 0x4bc34849598dee 0x256e07387da8d23 0x1fe24b6c6631109) (w 0x214c44a49899836 0x2656330888890a7 0x17ca4d2c19510e1 0x68c2f9c3030db6)) (q (w 0x27266b28860938f 0x276641581910f55 0x19b641a866d1111 0x21c24f6c46310e1) (w 0x25340bc42298452 0x3fc09349ef825e 0x9d41be4a0f81a2 0x222433488849427))) (q (q (w 0x21ac33488669447 0x28ae33588709453 0x290e0c08d130f15 0x20da0d3c1a71a25) (w 0x4bc45348eb91d6 0x256e4ad87be914f 0x20d2487c90f109d 0x61c41e4a4d925e)) (q (w 0x2b043f54a818fe6 0x214e48188529507 0x240e3f081830f8d 0x2c82542cb9b12b5) (w 0x1f5c3f88811025a 0x199c4454a8b825e 0x199c4174a93906a 0x2b043f04a9590da))))) (q (q (q (q (w 0x1ecc0e887a49533 0x2a860df8e5a9537 0x3642046c1e50119 0x7942c74aa583ba) (w 0x4bc2024aa9876a 0x2abe0d18316955b 0x2ace237847514cd 0x203a55fc19114fd)) (q (w 0x2812563c87d03a2 0x1d43d34ad788f6 0x4bc4a68d9a95b3 0x2b8e076868495b7) (w 0x21da56dc0e715b5 0x74456d4ae9832a 0x2b6e406887b0fa2 0x28ba506ca0d1421))) (q (q (w 0x2142024a2f825e 0x15944384405825e 0x2acc62e4b05825e 0x2132559c23b14ce) (w 0x32ec5794b0f9846 0x4bc5fb4b2396f6 0x2cb663882ee9653 0x78c17782a51395)) (q (w 0x5e609781789397 0x12220bec12f02f9 0x4bc2b14489825e 0x5ee097817a8ac7) (w 0x13ba0bfc12f02fd 0x4bc27644ef825e 0x1596097856489db 0x123a246c12f0919)))) (q (q (q (w 0x4bc245448f825e 0x13ce09784f28917 0x1002201c12f0805 0x4bc2034401825e) (w 0x269e09789a6880f 0x28da458c12f1161 0x4bc4664a37825e 0x25ae097896a919b)) (q (w 0x292a516c12f1459 0x4bc52e4a4b825e 0x297e0978a5e94bb 0x1e62464c12f1191) (w 0x4bc35d4799825e 0x1e5e09787968d77 0x239a529c12f14a5 0x4bc32f48e7825e))) (q (q (w 0x2b260978ac88cbf 0xcb24dfc12f137d 0x4bc54f432d825e 0x2b560978ad4953f) (w 0x233a57cc12f15f1 0x4bc5b348cf825e 0x17a609785e89677 0x247245dc12f1175)) (q (w 0x4bc3a4491d825e 0x2c860978b208e93 0x339a3cac12f0f29 0x4bc1b24b3f825e) (w 0x1d2e097874a86cb 0x2a425a9c12f19fd 0x4bc67b4a91825e 0x27fe09789fe96bf)))))) (q (q (q (q (q (w 0x93a306c12f0c19 0x4bc6d1424f825e 0x255e097895696cf 0x672490c12f1241) (w 0x4bc6e7419d825e 0x2d460978b5096d3 0x3432379c12f0de5 0x4bc7104b6d825e)) (q (w 0x2e8e0978dc29743 0x375a5d3c12f1b41 0x4bc6e04bab825e 0x2fc60978e309773) (w 0x1a925fbc12f1be1 0x4bc27846a5825e 0x301e0978e6889e3 0x2152606c12f1c89))) (q (q (w 0x4bc6d44855825e 0x2fa60978be89833 0x271260dc12f1c69 0x4bc70849c5825e) (w 0x30960978e58983f 0x26a52ac12f14a9 0x4bc043409b825e 0x23ee09788fa810f)) (q (w 0x2f230fc12f0c3d 0x4bc46e40bd825e 0x30a60978db491bb 0x66a61bc12f1b35) (w 0x372c473412f825e 0x2ace4f88ab28337 0x20b2624c72f0919 0x200263dc85f0cce)))) (q (q (q (w 0x1f6263ec8130cce 0x20ca64ac7c50cce 0x1fe264bc8830cce 0xc147384c9b8522) (w 0x213c333882a9947 0x31f41808c94994b 0x2032654c0f701d2 0x182c2474cab9296)) (q (w 0x253c15285fb086e 0x301c67286af1956 0x152305c8210aea 0x15c15381d5039a) (w 0x32ac4f786a702c2 0x36fc356850f0696 0x1f843d588031082 0x213c3e388171c3e))) (q (q (w 0x18fc42b860b108a 0x6040d588050c7a 0x2a7418682fb0ade 0x10b41c9841b0cba) (w 0x290426a86110c6e 0x5f4519890080ab 0x10dc247873111c2 0x6040da81230902)) (q (w 0x1ec04086dc80af 0x5f4456817914a2 0x123c39888e10dd2 0xb2416b8481086e) (w 0x31f402b81a50622 0x2b6202bc181073e 0xf52091c17d115a 0x100421f84b30026))))) (q (q (q (q (w 0x123c246857f130a 0x1ac44a787570e3a 0x18fc64a81230d5e 0x117c65480570602) (w 0x184431a85911442 0x13542b78181073e 0x329454e8c97085a 0x197431b805518f6)) (q (w 0x221c52083930836 0x15c31e8a9480af 0x15644380550c6e 0x1b463f81c71aed) (w 0x1c743ac89850afe 0x25442474057873e 0x1fa41a5881e8247 0xa9e0d580a483ab))) (q (q (w 0x2014655860b17c5 0x15d42fd82a50976 0xbec53a846f10ae 0x2a4c32a8c2b061a) (w 0x221c31f80550c6e 0x12ce2b5805488bf 0x29411d842d08bd 0x18dc54984b30836)) (q (w 0xc2c0e2888700aa 0x221c31b8a93060a 0x15a4213805513e2 0x25f40be405580aa) (w 0xe7c396848e814b 0x7c0f7405780ae 0x21ec052898488bf 0x1ee442b8805108e)))) (q (q (q (w 0x106c0c081b3019a 0x2964f8856f1482 0x294259c4d51481 0x15041868599189e) (w 0x1fe402a85e50af2 0x25c13240a585f6 0x205a2b4c1ef18ee 0x213c3f087c71c4a)) (q (w 0x207c39187e88aff 0x15c44187cf03aa 0x111c40288570afe 0x2f242c88241040e) (w 0x10dc238863514b2 0x5441f180650a02 0x71417d8569000a 0x6ac0d98395060a))) (q (q (w 0x19044f8856f1482 0x313c2a0830d0616 0x12cc05282910836 0x12742928c3c80af) (w 0x27c452089fd088e 0x16240f188ff14e2 0x313c20d80570b46 0xc342bc80a50522)) (q (w 0x30f202bc0550bca 0x79404b8a710012 0x11c413082630af2 0xc1453a830d1752) (w 0xfd4520842d13fa 0x168c1858c510836 0x84432140a5989e 0x98c55181518a82))))))) (q (q (q (q (q (q (w 0x321405281ef003e 0x54460e40a58a82 0x150464280a504c2 0x1ab44bd84ee814b) (w 0x98469e826282a3 0x1542f280a483ab 0x10435c43e380ae 0xd6412080650012)) (q (w 0x10b421086430386 0x179415380570a82 0x10f454c406580aa 0x90641f884f1082) (w 0x2142259c55110ad 0x12ce2598863130a 0x1ac44bd871d0482 0x29ec402817d0d5a))) (q (q (w 0x31fc52c8a0108e2 0x179420d85db0ada 0xc3402b854100aa 0x19411e838b0302) (w 0x6fc153857919d2 0x1fe462780550bca 0x23840bd406587c6 0x15c2a08642847b)) (q (w 0x33ea153c0550bca 0x338a292c179115a 0x251c38e8255155a 0x7441f187f88aa3) (w 0x39c431838905c6 0x15c0d887cb100e 0x15e405285988aff 0x5f2052c5410712)))) (q (q (q (w 0x15fc03a86e712ce 0x179405281811082 0x39c0d987af00aa 0x15c0d887cb100e) (w 0x2b6c671457f8836 0x1ac4542460b8d4a 0x38425083990aa2 0x2a8c03282070c16)) (q (w 0xe241f187f9019a 0x604052857f0836 0x15c0d981b10356 0xbec26580550bca) (w 0x334402860a80af 0x81c5d48c511972 0x1940e240a58302 0xc2c1828389014a))) (q (q (w 0xbec0d981ab0ff2 0xf8a02bc1b100ae 0x15e17d80570522 0x5f2032c96d1115) (w 0x1cc0be40a580ea 0x154600e877887c7 0x33222bfc8fd1559 0x592305ca7505b2)) (q (w 0x149c578465580b6 0x1a962948b228cbb 0x1ac625c84bf0e1d 0xc4236ec57914d9) (w 0x156c608472385b2 0x33b453a455b8b46 0x29ca396c42113fa 0x227c0bd477983ce))))) (q (q (q (q (w 0x26723dcc12b175a 0x4245b14851820e 0x23fe283856491fb 0x5ea04fc09f0545) (w 0x38c34249018256 0x14004810c92a3 0x1aac3a188bc92db 0x118405a8704933b)) (q (w 0x28ce2288a4e93df 0xe0a52cc61314e9 0x238435d4a6d8e02 0x1e1c5754a7382fe) (w 0xd0435d86910e02 0x2464f4a858cce 0x2a663748cfc952b 0x25de45e89771559))) (q (q (w 0x2a76357868919f9 0x281a44ec2771139 0x2246ca479d8f3a 0x2bae6c28ca695b7) (w 0x1ea4591c18b0f89 0x2eb64d9840c96c7 0x280a035c06b00a5 0x254e66d85ff12a6)) (q (w 0x32260ec1e30b1d 0x280a06fc45501be 0x10f45174a038bfe 0x31f66db883498f7) (w 0x3256157812b1295 0x13ca64bc2af1295 0x19c44424c9f887a 0x1fe2653c835194b)))) (q (q (q (w 0x1cd42794ca9851a 0x32c620d8c7c9957 0x30ee16a8a211875 0x86454780051905) (w 0x320e6588ca6951f 0x19b2658c6391525 0x31f42108c7d13fa 0x8ac112832a9967)) (q (w 0x8ae6418846844b 0x2ed2641c18d1a59 0x32cc6524bb5855e 0x6a42b74ca5906a) (w 0x242c3fc4cb38a72 0x32fe2138cea997b 0x1152623cc470ff1 0x1d43da4c5d98ba))) (q (q (w 0x330663e8ca7085a 0x20c2668c641042d 0x247e48f8463031a 0x183e2d7860f0db9) (w 0x28843098a4118f9 0x2a4c3368ca5194e 0x329465f8a928dbb 0x178a66bc181194e)) (q (w 0xc1c0e285c30532 0x1b743368ca71526 0x336666b891f17c2 0x170c50e86130849) (w 0x33642d68dbb19cf 0x335c5f08229123e 0x1b743368ca71526 0x329c4bc8c7c8b5b)))))) (q (q (q (q (q (w 0x353c406491f9526 0x2e6c41083010d5a 0x1fac31d8339025a 0x10b450e865b036a) (w 0x247c52083930c26 0x329454985c3197e 0x31f402a85ad1982 0x196a2d6cca70cda)) (q (w 0x247e5208613161a 0x176c0e286150c69 0x2a4c2d68979123e 0x19b463e86dd194a) (w 0x8ac6588865194e 0x16b634888f48457 0x13ba336c07302f5 0x10f424746dd887a))) (q (q (w 0x1bfc48c8b0491eb 0x16405483d8923f 0x57c53b801100de 0x20742928b9b02c2) (w 0x21843f387b1132e 0x1a9c48c856506c2 0x1be437f86ab0e66 0x8ac41a837f0dee)) (q (w 0x106c31c833917c2 0x1f9a02cc5b1083e 0x8ac418881d118e 0x2f2c6dc88348153) (w 0x8ac31d891f1042 0x57e20f841b17c2 0x2ce429d861318a5 0x1640af8161882e)))) (q (q (q (w 0x2ce43098a2080b3 0x265c54f405980b2 0x149440d415f8e92 0x238431d8361980e) (w 0x2012353c5650e9a 0x21c248fc0e113ee 0xc1c17a891f0d4e 0x58431c8c5308de)) (q (w 0x16430a8b3905aa 0x107c20d8be10456 0x1f344cb88a080b3 0x58611588311012) (w 0xce443886e504d9 0x18e416a8a210b62 0x140c6ac8c530836 0x16c6036896e84db))) (q (q (w 0x2f7202cc26d00b1 0x164423426d800a 0x1a9e13a868a8c2b 0x228653883c50b0d) (w 0x122a48fc9ab0cbd 0x289a4d5c4b501d2 0x9fc34a49f7831a 0xe0c09c81350746)) (q (w 0x27dc247817d11ca 0x123a1d1c0e9031a 0x61c3f046958e5e 0x2c165e18a529527) (w 0x5fa586c1350ce9 0xffc2474bc3810a 0x69a1ffc4f302fe 0x2dec26b41a786b6))))) (q (q (q (q (w 0xc0c35c4bcb884e 0x301e284856297bb 0x18d2544ca891221 0x117c13047238e46) (w 0x31c162445f84c6 0x31f66b481ae98a7 0x30442bc81fb15fd 0x329e0f28d84994b)) (q (w 0x2f2a3adc1f70eb5 0x1c7c4734bcb834a 0xc601881409963 0x50602b8ab91545) (w 0x3382660c6f117d1 0x1ce639c86e901ee 0x6ac3d28dff0fb5 0x15ba66bc1810366))) (q (q (w 0x37dc1294cd993e2 0x8ac476882e99d7 0x129c255870e91db 0x33ee617838a99ef) (w 0x12bc45e89631695 0x199428c874899ff 0xe7c62488e69a1b 0x34562ff87949893)) (q (w 0x231a652c63f1949 0x2f444c648c7830e 0x346e1158a529a2f 0x1faa2c0c581105d) (w 0x34ae4458d1d8a1e 0x34d65558dc90919 0x23b640d858111d9 0x34e641d81870fe1)))) (q (q (q (w 0x34f6433813b1045 0x1aea6a5c4631061 0xdc33a4a6594ca 0x6fc2e189a09a9f) (w 0x355e157832c9343 0x33826acc28d172d 0x3ac2468d738e32 0x20940758cfe9aff)) (q (w 0x209640d881d0f86 0x19fa21ac3cb0869 0x5d469b83290676 0x1aec34782ad14ba) (w 0x16b2156c3790456 0xdfa67fc3790456 0x8ac0fa82df063e 0x39c614431f86f2))) (q (q (w 0x10be51d842e9b0f 0x3f251dc2670ff1 0x21420340fd8202 0x3dc0918b308203) (w 0x36c62282608247 0xccc1334c458576 0x108c0d48d669b1b 0x10f44324d6796f6)) (q (w 0x23d61cf88f49b23 0x364e49d8b590cf5 0x17b26cdc22b11cd 0x13c44204d9d9b22) (w 0x368e238845a9b43 0x1aea6d4c2690b59 0x19ac594423d847a 0x1f063e088e69653)))))))) (q (q (q (q (q (q (q (w 0x1fce41489010fe5 0x2d9a6d8c0e902f9 0xa143fc4db58a12 0x29ac26c8310850b) (w 0xc460df81c3084a 0x2fec0028bd113a9 0x18ec61144d983c6 0x26341674c238c7e)) (q (w 0x78c3fc42cf809a 0x36e617d809a9b6f 0x17621f6c3ed0819 0x1cc6d8491f923e) (w 0x1f8e3d087bf0fc6 0xbec6d8ca231b71 0x36ec1538de69b77 0x26564ca888a854f))) (q (q (w 0x1f8a153cdb9054e 0x265404d47e39202 0x1cc73b8d629b73 0x5f43f18d029ac7) (w 0x36fe4c0809a8fc7 0x150404d866b1bd5 0x106c6dd82a710e2 0x2132153c8471b76)) (q (w 0x2d726ddc09b0cc2 0xa9a5aec6ed0bce 0xbec6df4dc18c76 0x18ec4294dbf9b82) (w 0xa9e15382fb0136 0x370420d8dbb109d 0xa9e17d82a71b7e 0x16b2429c8691069)))) (q (q (q (w 0x12b42b14dbb9bb6 0x3d40ae80309b7f 0x1d40528099015a 0x7843fc403194fe) (w 0xff458080588133 0x37066ed825282bb 0x18526e1c18910e1 0x15c11546158a82)) (q (w 0x30660c18c1880af 0x45a5f4c66517d1 0x199c5884117800e 0x2c46551822a8ccf) (w 0x301a6e5c66f0ac9 0x19bc45e4c078cca 0x21e33580869b9f 0x156a501c6611405))) (q (q (w 0xe4c3c7455b8c76 0x254e33089528f1f 0xb3a3dcc1870f71 0x199452a42cf808e) (w 0x1a2e338868a94ab 0xdfa46ec66911b9 0x19ac6604dd58ce2 0x34d62418d349983)) (q (w 0x233a217c393085d 0x19c435346738ce6 0x175633485d48ce3 0xe061bc822b0701) (w 0x1a9e0be86ab0dee 0x2fc2043c621010d 0x19bc4bb4bf18cd2 0x34563308d1492ef))))) (q (q (q (q (w 0x233a167c005059d 0xe542174dd78cde 0x9cc454817a885f 0x4c34f48a980e6) (w 0x314418887928027 0x144649185108623 0x34c234fc4ad1651 0x68c67d492384d2)) (q (w 0x226c5a44b298606 0x17d62fa84989693 0x26a698c1ab0add 0x1eda515c8891456) (w 0x36e26ecc7bb0cd2 0x36f46dc4de78c72 0x37ae070817c9bd3 0x2fec6f8c49d11c2))) (q (q (w 0xe642388aad0e42 0x37d61fe858f1482 0x1abc45985bb0c55 0x368c47c84990fc6) (w 0x17f400280091bea 0x15ac210865b043a 0x30842e189a10ada 0x379c15387f90712)) (q (w 0x6cc0d581b10302 0x37a42f285791456 0x36e40f585910c76 0x13642a88096843b) (w 0x9c40f18c7704ca 0xa9c1fe821d0522 0x15e451581b31bce 0x36e431d8de90bca)))) (q (q (q (w 0x22243348885070e 0x9c607487ca843b 0x268210ec21d0135 0xbc40e2826503c6) (w 0x26c6ec82911346 0x1b404280750f46 0xa9c0d98db9043a 0x2e043fc409b9456)) (q (w 0xa0c4b7838a843b 0x26c4c38db8854f 0x19a43f6409b9842 0x339472f42f18fe2) (w 0x208c3348826870f 0x26e04d8db08713 0x39b20edc1db0ff1 0x13664678e231a1a))) (q (q (w 0x26a2ddccb10965 0x1db46ce409b85f6 0x388c28487ca85f7 0x120c45e8565095e) (w 0x2a9c2b387cc8c57 0x1e8e3aa880c8acf 0x5ea378c6f1180d 0x201a39ac4ef0e6a)) (q (w 0x5aa3f1c7cb01ce 0x1040b648f980be 0x712020c15902aa 0x68c36d4155989a) (w 0x2e2c1008b969347 0x28ae6ca87f88403 0x2a9e420813b102d 0x20d25c5c13b1041)))))) (q (q (q (q (q (w 0x118a4c7c821131e 0xc2c49244638616 0x361c40e446388c6 0x249643088090f9a) (w 0x2cfe59f8e6102f5 0x5625cbc2750b59 0x361c3e34159808e 0x1c00480969843)) (q (w 0x343613f85ac9963 0x21cc43b88a30c4d 0xf1421849839306 0x200c61088169b2b) (w 0x26740bd4c219082 0x205403a87c0933b 0x8ac417882b0f52 0x36c6284884e9b3b))) (q (q (w 0x1f426dcc0851091 0x379e4388dd9831e 0x5aa6f4c0ff0191 0x59a0acc03f02b2) (w 0x36c442040418082 0x36c61cf848882cf 0x1eba575caeb04cd 0xc0c3c54df584e6)) (q (w 0xb9438c848e9bef 0x17bc152895e9bff 0x15de2f285710aee 0x1ec2700ce131091) (w 0x4fc3f388310332 0x66623a8ad6827f 0x2b5e3c5830917c1 0x359a1f5c3eb0a39)))) (q (q (q (w 0x10b42174e038852 0x286c4fc442f9882 0x10ba4fcc5391966 0x108c264842f883a) (w 0x381e11d86429967 0x2cdc16086310bf5 0x114c25185750bee 0x2c22229cb370582)) (q (w 0x107443445f79132 0x2c2621e89be90d3 0x382e265841b1565 0x164c4c2871b0bb1) (w 0x383e49c84ba8e37 0x214c708c95d1281 0x384e29c8d690976 0x385e42989110975))) (q (q (w 0x24fc293823b15e1 0x1ecc49087aa9c3b 0x1c6c3f84e1f8f4a 0x6143f687e905e2) (w 0x1c6c0c287e08e37 0x334429809b1c3e 0xc3470e88571586 0x1fe41848e1706da)) (q (w 0x14e425d8e0f10a6 0x9dc490471b9c26 0x16b441a407780ee 0x2d3c41d49218456) (w 0x2b0e11588371066 0x229c34b89670061 0x49a018c65f11ce 0x61c1c1412785ae))))) (q (q (q (q (w 0x4b409d87dc8d2f 0x383e6728e60969f 0x1ed4709c1850fd5 0x5460a881789c2f) (w 0x38763f0833f1055 0x259c4018a7f0f49 0x387e54f88e701ee 0x3886357868919c1)) (q (w 0x1eba711c13b10c9 0x201a712c82f0322 0x32043fc4dd39ba6 0x20ac69687c49903) (w 0x77c102858c9c53 0x1636115837e83bf 0x38ae5cd8b310fb5 0x1faa716c1870fd9))) (q (q (w 0x13245794b9b9736 0x1ad635a882a9c5f 0x21fa718c10f0191 0x1794585487f867e) (w 0x38ce1fa8c509617 0x101a71ac4ad119d 0x10a44f844078e3e 0x20dc0c887b69c6f)) (q (w 0x1ea45e58b229c73 0x6445e5879e9647 0x1bb2591cb23031a 0x992376c43d0e72) (w 0x26c41a4739993a 0x390604d89ec9c7f 0x390e21e813b09e5 0x27dc3e84e4587a6)))) (q (q (q (w 0x393e1398a6c9c97 0x223c439838516bd 0x392e7258856870b 0xd4e44183530fd1) (w 0x1eb23bcc63f0ef1 0x23ec48c8bb30c56 0x1ef2315c8e70b5a 0x2ece3d787bb1ad6)) (q (w 0x17526b5c09b17c1 0x1eec3d987bd0b26 0x2d642b745d58322 0x39460c08b5997b2) (w 0x214c728863b0ba9 0x1ddc6b5837d1c72 0x1a442d687010ec6 0x26c11587f70d76))) (q (q (w 0x13da2eac7791c7e 0x7846c282650422 0x26c2ea87f9012a 0xbee17d8a5289ef) (w 0x175647388cf195d 0x38fc4678e4f0f61 0x13dc20d8d6b0d76 0x1ec23bcc09b0456)) (q (w 0x26c1158caf91f6 0x12b472787ba9ca3 0x1aec71f87791ca2 0x8ac27b841b1ad6) (w 0x393c3d647798136 0x26c11586bb0ef2 0x13dc20d8d6b1c7e 0x18ec180862a8ef3))))))) (q (q (q (q (q (q (w 0x8ac20d8d6b0ef2 0x13dc3208e3f0136 0x363417744f78ff2 0x2540f08bad004a) (w 0x13de320800509ee 0x18ae1778205198d 0x1f5a3bcc7fb0b59 0x2174449886b199e)) (q (w 0x21760c687d68ff7 0xe12449c41f09ed 0x8ac35d870111ca 0x157c45143858136) (w 0x8ac13a891f11ba 0x65443948a395d2 0x224c20e83851146 0x1fe427b8e3f0136))) (q (q (w 0x107c0ef88d2870b 0x13dc1c283b31682 0x38fc72085ac83bf 0x26c115826504d2) (w 0x13dc04781df03c2 0x30b21c2c4f7083a 0x367c132838505e6 0x23c0ef81e11b0a)) (q (w 0xe1618081df89ee 0x26c449c22b1b75 0x3904701853e9147 0x228c3fc491f8136) (w 0xe1448f8e3f083e 0x15e21c2c1df09ee 0xbd468f48a38c7e 0x77c1c281e104ca)))) (q (q (q (w 0x349c0efc4f7011e 0x222a1c2c00503c2 0x183443c44f7926e 0x27da48fc81d10e6) (w 0x208c5be8b771a52 0x259c38082750fa6 0x8ac6cd86bb0b5a 0x16b63fc800d0136)) (q (w 0x38fa27bc27509ed 0xe1418088570b5a 0x1cbc2454b4183be 0x199c44f88ac999f) (w 0x322e0038c8a9a4f 0x16b22acc0050ab1 0xc0471f88570836 0x2d6429f45ad8ab2))) (q (q (w 0xc0404d85ad0302 0x35ae26588fc8b5b 0x16b66b581df0b5a 0x35ae2088b0111f9) (w 0x1d3438089b10f69 0x38fc20f809b0456 0xc0472083850ff2 0x1e7a6c6c5ad1ad6)) (q (w 0x363445e84af11f6 0x107c04d822b195e 0xe143fc88571c7e 0x16b46b583011c82) (w 0x26c1158778995f 0x237a3bcccaf0486 0x2d043bc8109175e 0x4245b74779995e))))) (q (q (q (q (w 0x26a405080289683 0xe1447e81090762 0x16b404a81e104ca 0x1de43fc4029995e) (w 0x3902014ce3f0052 0xa62d680290602 0x8aa1c2c10913f5 0x24c3e445ad9bde)) (q (w 0xa1c1304779800a 0x1aa20f0c1e10422 0x41411488530302 0x214a354c09b0a7e) (w 0x26c3e4c229083a 0x27ee2148cd89353 0x1fe25d7c6eb064d 0x9fc0184c439886))) (q (q (w 0x2f440f28d228063 0x16241028ca0995f 0xdf42e8864c99b3 0x1ed413f883486fb) (w 0xf142fa8aca9ad7 0x2c045358a75072e 0x178459245f59c66 0x2ccc0118b6e9597)) (q (w 0xe5a599cbb71776 0x11245334b6f87da 0x36362658a41084e 0x22b23eac7d514cd) (w 0xebc5b74dbb81ce 0x37be53c844916df 0x1d4430285730bd1 0x18161eb868307aa)))) (q (q (q (w 0x365250fca1f0e45 0x18fc2bc85870816 0x2ae45c0845f013a 0x26dc1fa81bf0422) (w 0x1ae26cac09b0bc6 0x7c04b8cb1008e 0x8441ac82611702 0x2e6a00fc09b0386)) (q (w 0x244435d88e108fa 0x7c6ca81810346 0x7c48885af1302 0x204200fc9691b2a) (w 0x20243ed89611982 0x38ac357868919fa 0x71c0368e5710ae 0x2e040ea811f024a))) (q (q (w 0x164404d821104c2 0x25a40d181811b2a 0x244223ec645061a 0x365400f847d040a) (w 0x1304378401f8c8a 0x111444442058fa2 0x19145d087471166 0x18fc322898110e2)) (q (w 0x60400f8d950b22 0x30c422f401f8c8a 0x26c00f8c850b46 0x249a00fc6451b2a) (w 0x21d2222ca0b1572 0x2c8431f86af17a6 0x20243e68877132e 0x11f632289810fce)))))) (q (q (q (q (q (w 0x260423e82051111 0x6042c8809b1546 0x111400f81ad034e 0x69e32284e51b2a) (w 0x84418c85a303a9 0x7c0d6809b034e 0x7e3228d95088a 0x34a20d3c5fb110d)) (q (w 0x1c60be817900e2 0x27e46a3805f0a61 0x354a102c4231882 0x12b45f4447d96fa) (w 0x15bc21189fc8a63 0x17ee1ad8ace8b5f 0x135e21389f109ad 0x30da150c2a11a89))) (q (q (w 0x1ac446746f181ce 0x21d6473891911fe 0x26da00fc291003d 0x24b4480492784ae) (w 0x6c449e47818f02 0x10fc07783fe925b 0x25a6168895e87ff 0x260620680511759)) (q (w 0x1ada4a8c9510d61 0x78c58c46b78b46 0x168c205858693f3 0x1bfc48c88bc959f) (w 0x106c4504b219626 0xc8452e4b818b46 0xde41158a9f1286 0x2e6e294856e8643)))) (q (q (q (w 0x262c0f18b93076d 0x62c052408d811a 0xdd66c183749727 0x2ce25d0c2730f3d) (w 0x25144f84bd38726 0x2fa629c856e928b 0x30c613f8191126d 0x8ea61bc1e318ed)) (q (w 0x15fc0524945928a 0x1974219457f80ea 0x31a20abc3f302ae 0x1aca32ec4a50e46) (w 0xc9a359c5050a0e 0x32161578bc5048a 0x1f4a31ec63d110d 0x19ac33787d70a82))) (q (q (w 0x200a660c6650fb2 0x21323d2c7a500ea 0x20226a3c7bb00ea 0x1f326cac80f0cde) (w 0x19bc4304cc19982 0x26c5064e2b90ce 0x390604d880c941b 0x21aa335c66b1179)) (q (w 0x123c21e87cb096a 0x145fd4e4f891a 0x269c0958e189ca3 0x362e4d38d8b153e) (w 0x4ec70cc63910c9 0x10743da4e5382fe 0x21403988471cb3 0x16b633785ac9cb7))))) (q (q (q (q (w 0x25c272fc30d0455 0x4c41a58e0b0812 0x351429987eb1872 0x16643e8887b03a2) (w 0xa842bc8e5f10ca 0x15c6f685e5055e 0x90c310854100aa 0x21c4115809b101a)) (q (w 0x394a02ac8850b5a 0x396c0738ce112aa 0x21c4115809b101a 0x32fa1a5cdbd0b5a) (w 0xd2c3e881b106ce 0x15444486611116 0x16b4438822b1042 0x5044444055910a))) (q (q (w 0x15431d888b0cc2 0x16b4438822b110a 0x20341578dbc80ab 0x8ac31d88210136) (w 0xb8402a86631116 0x39c72986af0d12 0x208404d880d1cb6 0x154331888b0c76)) (q (w 0x1f4411585ad10e2 0x1542e78a23061a 0x1b8435040558456 0x2acc4a285f68283) (w 0xd9e31f88868697 0x26c40786691021 0x390411544098456 0x1886660822a8af3)))) (q (q (q (w 0x204a2d6c5ad10e1 0x8ac04d88090cca 0x19860d98a0a8c7f 0x70c0df8aaf130d) (w 0xc5a331c5410136 0x8ac04d838b0362 0x208c337881c8ccb 0x39c7108dba8cdf)) (q (w 0x6cc6b485ae928b 0xd0c155832892e3 0x1f5c33487d28557 0x1fe462686648687) (w 0x199631d85ad00aa 0xe241788cf91451 0x7aa178c4090686 0x221c0e382f10bb6))) (q (q (w 0x18e432d86371922 0x6c431d866505b2 0x1543fc838b0356 0xe2a178c5ad0456) (w 0x16b4178822b0ad6 0xbc41488a2285e3 0xbc611580550ff2 0x12942658b4b10ad)) (q (w 0xe261418aa28687 0xbc411580550ff2 0x251431d866e8813 0x8ac04d85411b2a) (w 0xbc418686211b7a 0x8ac204838b0302 0x149471088208ad7 0x221c0c0830d0eaa))))))))) (q (q (q (q (q (q (q (q (w 0x6ac17886370c76 0x8ac204838b0ad6 0x38845a944098af2 0x1f943f1881b0f96) (w 0x15ae115809b100e 0x15e6115830505e1 0x7144ae81ab0ad5 0x18ec31c88870af2)) (q (w 0xbc4185830d0c6e 0x102411580550ff2 0x15ac31c8e2a8ad7 0x8ac17885410812) (w 0x102603a898485e3 0x15ae115871105e1 0xd7402a8c4d0ff1 0xbc62b5822b05e2))) (q (q (w 0xbc4032456b932a 0x18de6c1845e8af3 0x19961c5830b1546 0x1884073894d02f9) (w 0x71c2b58181061a 0xa44131806d04c2 0x18fc11580550ff2 0x18dc588462185e2)) (q (w 0x26c310838b0616 0x1fe411582910ad6 0x15c332462180aa 0x1fe404d82910c42) (w 0x1942b5822b00aa 0x8bc551406585e2 0xa44032856b0716 0x15602a87f90456)))) (q (q (q (w 0x15e402a80570b59 0x34843dd40558ad6 0x23ac71688a680af 0x19602a8823106e) (w 0x10744fd823b035d 0x2a4c415422b899a 0x1542ce89c485e3 0x154042823c8ad7)) (q (w 0x21045d18816847b 0x159a2bcc23d109e 0x16b60c08d4b0db6 0x20ca310c0890ff1) (w 0x284a31bc7b30322 0x15460f463f80aa 0x165e02a85968ccb 0x1fe2334c05511cd))) (q (q (w 0x6343cf45698ad2 0x30c440d466f8322 0x1c4643687af10ce 0x2ae41488445136d) (w 0xc602a8030888b 0x17a23ebccad1109 0x239e02a843d0bfe 0xca609d83410651)) (q (w 0x15428685b90f29 0x4e41eb84f28a1b 0xffe09a83fe87af 0x391a2dccab10805) (w 0x29923cac3e10a5a 0x1546ab82af0496 0x113e22788868497 0x221a30dc5e50c35))))) (q (q (q (q (w 0x1541c145f18be2 0xb162f282c48707 0x22f222dc5e508b5 0x1542b148bd80aa) (w 0x18a602a86288ac7 0x1892316c0550c59 0x154313462580aa 0x112622488868c4f)) (q (w 0x1152226c44d110d 0x179422c44558bca 0x11762f2845c88b3 0x174a2ebc0550bad) (w 0x15432545d380aa 0x194602a86508c97 0x1592326c0550c99 0x1794321456580aa))) (q (q (w 0x18662f286188c87 0x221a308c611110d 0x1541bf42c18582 0x176602a85d886ff) (w 0x22c24a2c055134d 0x17944f048b180aa 0x1d962f28764929b 0x28024cac055147d)) (q (w 0x15446649a78bca 0x1d0602a8740919b 0x297a4f0c05514b9 0x15445c4a0180aa) (w 0x24ae02a892a9173 0x14f23b0c0550ec1 0x29ac443453d8bca 0x1e1602a87849427)))) (q (q (q (w 0x2322348c0550d21 0x15435d48c980aa 0x1e5e02a87968d77 0x197a511c05514a5) (w 0x1544df465f80aa 0xcb602a832c937f 0x2bca514c055153d 0x179458b4a3f8bca)) (q (w 0x29762f28af094a7 0x319a52fcb37110d 0x1543cd4a658bca 0x29ae02a8af68f37) (w 0x2df2549c5e515d9 0x17940f64a9f80aa 0xb1e2f282c683db 0x702467c055119d))) (q (q (w 0x17945e641c18bca 0x2ac62f28b06955f 0x309a2f4c0550bd1 0x1543a44aed8bca) (w 0x153e02a854e8e93 0x2312578c5e51995 0x179430e48c580aa 0x1d2e02a874a8c3b)) (q (w 0x154a579c0551a0d 0x154453455380aa 0x93e02a824e914f 0x289257bc05516cd) (w 0x1544d84a2580aa 0x255e02a89569363 0x2d42583c05516d1 0x1543954b1180aa)))))) (q (q (q (q (q (w 0x1bce02a86f28e57 0x334a58bc05516d9 0x1545d54b3780aa 0x2d4e2f28cb496a3) (w 0x27125b3c0551835 0x15447d49c580aa 0x187e2f2861e91f7 0x2f23c7c78f110d)) (q (w 0x179410540bd80aa 0x2da602a8c288417 0x8c22a8c5e50aa1 0x17943b942318bca) (w 0x167e2f2859e8ee7 0x272a097c055025d 0x8ec44349cb80aa 0x1b4602a86d08477))) (q (q (w 0xbe2517c055145d 0x179410442f980aa 0x2c3e2f28b0e8413 0x23fa305c5e50c15) (w 0x15453648ff80aa 0x2db602a8c7a94db 0x31725bec5e51805 0x179406f4bab8bca)) (q (w 0x57e02a815e81bf 0x231a5e6c5e51991 0x1543dc48c780aa 0x300e02a8d568f73) (w 0x209260dc0551b0d 0x3122412c0550bca 0x1541d14c1f80aa 0x66e02a819a8747)))) (q (q (q (w 0x36fa2a4c0550a91 0x1545394c2780aa 0x30a602a8db494e7 0x221a188c311110d) (w 0x15426c4c499a5e 0x2d0e2f28b4289b3 0x3952582c0551609 0x1544544c4d8bca)) (q (w 0x31762f28da29153 0x2672251c4a3110d 0x1542dd499d80aa 0x319e02a8e1e8b77) (w 0x1a5a63dc5e51c5d 0x1544a1469780aa 0x32b602a8d0c9287 0x30823e0c0550f81))) (q (q (w 0x1545844c2180aa 0x249602a89249613 0x21fa229c453110d 0x154425487f80aa) (w 0x32d602a8da89097 0x2e5a2fbc5e50bed 0x15417d4b9780aa 0x21d602a887485f7)) (q (w 0x221a3fdc5e50ff5 0x17946454cc19b1a 0xdf602a837c9917 0x11f2664cdef110d) (w 0x154302447d80aa 0x314e2f28c528c0b 0x17522fac5f5110d 0x2c822eac0550bca))))) (q (q (q (q (w 0x17943524b2180aa 0x332e02a8e348d4b 0x362a0abc5e502ad 0x8ac443405580aa) (w 0x179671b81ae8457 0x20c2443c8eb1045 0x31b422d48eb923e 0x334e3a48870923f)) (q (w 0x21e24dcc1bf1371 0x17fc3134cf99c36 0x2184256886a9a0f 0x31dc5ca89b69a1b) (w 0x2e56002809b0522 0x23225d5cbab14cd 0x18ec3c94d2f894a 0xbd44024d4b8466))) (q (q (w 0x194c5108c051752 0x8cc432864311ea 0xe5422c465390ae 0x18e41fc85cd0a02) (w 0x355e02680090466 0x12a40778ae50f09 0x129432988890962 0x21943cd843d11ea)) (q (w 0x86c42b839f1aae 0x194e334872f0466 0x60440681690d51 0x38409d8b691806) (w 0x190c2cf86590cae 0x18e43c946a990ca 0x10c32986a90466 0x20840028009009a)))) (q (q (q (w 0x211c43d8d4b0436 0x194e1f88233040e 0x18ec41082071805 0x177417a8cc48d53) (w 0x242c53782651752 0x85c0248bdf03c6 0x1aa440647858466 0x2084329813b0f0a)) (q (w 0x23442b246a98c76 0x1e4c354886491a3 0x108c00f46a98466 0x2b96069816a803f) (w 0x7c41a86df1322 0x9942ff800b012e 0x17744448ba9187e 0x16245eb85910b4e))) (q (q (w 0xcd44328bdf0b6e 0x222c2e483f90662 0x86c31d85cd07f6 0x194c35482330432) (w 0x1e344598626803f 0x17fc5728d2b0c96 0x26dc5d488890b22 0x7740f2800b0d6e)) (q (w 0x222c1fd801f04ae 0xcc41fc85cd0b92 0x86c10c863b066a 0x8cc2db88650d52) (w 0x1ba45e2401f8ca6 0x22244e987710433 0xa4463b86b7038e 0x182a1fdc2af1116))))))) (q (q (q (q (q (q (w 0x2bcc44487d109a6 0x1bac3b786f713a6 0x20d41a083270dde 0x10dc40682af07f6) (w 0x1346ab85010f0a 0x20841fc85c91116 0x190431c821b042e 0xfc41198207003e)) (q (w 0x95c35b401f8ca6 0x249c2c443f197ae 0xfee06c816a87f3 0x7c1198dbd0f25) (w 0x3844af8dc8803f 0x8cc20885cc8b4f 0x1bf419345c9803e 0x20bc403833f055e))) (q (q (w 0x1592193c81b0fca 0x20ec3f8850b14d6 0x2aaa2e6c82710ee 0x142c2568c2712c6) (w 0x4c419f8bb48bbb 0x177440e88311012 0xb7c38c8aaa8bbb 0x1f6c3f382af095a)) (q (w 0x17362e685dd0fba 0x203439882191049 0x185425284e11556 0xfec09f83270b9a) (w 0x1df40f18a4510ae 0x18e46de83fd040e 0x242e086570cb2 0x2d2420d8043009a)))) (q (q (q (w 0x1242068399083e 0x71c2ed81eb1926 0x86c00f823918ee 0x8cc2e4863b042e) (w 0x142c468832a8433 0x1fac4108131067e 0xc9e41a813f10e2 0xb8c26081410231)) (q (w 0x222440688710fa2 0x35c0c0849d01c2 0x2b9c065847908e6 0x32e1fd816b02d2) (w 0x574065832710c9 0x31dc0e382190cee 0x107c2ed823903d6 0x10c024841b1692))) (q (q (w 0x85c6498005009a 0x196432b85c10436 0x81c2e4863b0c72 0x172a00fc01f0466) (w 0x1d5200fc01f07ea 0xabc40640498362 0x1cbc4e7880c8197 0x36f470c843d0cd2)) (q (w 0x1f3a0a0c857094a 0xe8c3e841eb81d2 0x10f424581eb0f36 0xc0444288351b7a) (w 0x1cbc38081410136 0x129433486bb12ce 0xf442c48e1910ae 0x28720a0cdbd17be))))) (q (q (q (q (w 0x2e5c44241eb8b8e 0x196c64887f9042f 0x233413483390a06 0x12944388cff1286) (w 0xde44f6863b0c62 0x8660a084d30996 0x1fac10dc1eb0389 0x2494466850b072e)) (q (w 0x18e404d830b060a 0x2c72119c63b1c32 0xe5c3ef880103d6 0x1f1441885491836) (w 0x131426784a50466 0x134c26582190c62 0x304a0f5ce190282 0x233418583050436))) (q (q (w 0x7ac40e8815072e 0x18c426284cf094a 0x38640a084cb0432 0xda455141eb8c76) (w 0x7ac0c089ed0f16 0x5060a084cb09a6 0x7ae4118dd71039 0x5fa10cc2af13c1)) (q (w 0x6c4402421b8102 0x2cbc1f5864c8467 0x253c3cb42398bfe 0xdc64f43279696) (w 0xda60948a288657 0xe8e5ec8c891a61 0x15fa1f5c8e10d75 0x2d621fac6ab12ea)))) (q (q (q (w 0x14a411d45498356 0x17266bc88568b8f 0x6fc16e81c30625 0x2872189c181130e) (w 0x70c3b285c30796 0x6044bc8d448b97 0xc4c2a082288b9b 0x23cc2158ce68bbb)) (q (w 0x150441a83130bba 0xc4e18985cd0626 0x170c29c8ced0cb5 0x233c43845cd86e6) (w 0x18c618984a50bbb 0xbea325ca5d1755 0xff432588571986 0x31441438ce88c9b))) (q (q (w 0x18543268653837e 0x17f43098bdf0c62 0x36f416e863b0cb6 0x173431c83730b86) (w 0xc4c2818cd28c2b 0x172c2e6c6150b9a 0x14ec1e2875e8b97 0x259c456461597be)) (q (w 0x20840708ce10dce 0x22ea318c49d10ca 0x1f0c5e5881d08ee 0x1dc44708b3c8c9b) (w 0xc4c584864d177e 0x196c2e685fd0c76 0x120c2e183730c2a 0x215a326c63910ca)))))) (q (q (q (q (q (w 0xc4c31c864d0c62 0x186c23885cb0c76 0x185432d85cd0386 0x173444485c306e6) (w 0x2684134892086e7 0x1734189866306e6 0x172e039895686e7 0x1fe22e6c56510e1)) (q (w 0xdcc6de4615850e 0xe5c1f9865a86e7 0x170c56981c30c36 0x209c64a87f08c37) (w 0xabc672894a8c63 0x207440c8a248c9b 0x193442b87dd1036 0x186a318c8570c62))) (q (q (w 0x2d4c24e865b08de 0x6c4092811f0c62 0x261c31d8dbd062e 0xb742a0836d052e) (w 0x18e42e181bf0386 0x2662189c3730626 0xcfc5a8436d8426 0x1fac41a88210262)) (q (w 0xc4c1b9863910ca 0x117a098cdbd0c76 0xdfa0dfc1bf0422 0x377a108c6270df6) (w 0x75c16f402b8056 0x37dc5f041d785c2 0xdce1258a728627 0xdbc09d8a430ff2)))) (q (q (q (w 0x14bc4f68861103a 0x10a425d436f8a72 0x14be2b3893f0ace 0x39c0c7863b06dd) (w 0x14e44f6809b101a 0x206a1b7c7d10a5e 0x14be4f08327055e 0x2df230dc37b1909)) (q (w 0x1aec3748cfd038e 0xf341e28c7b10ae 0x6044c3893f0e36 0x203442d85270a6a) (w 0xdba1e6c8530136 0x35a41e688531282 0x1f940c4886086df 0x10ec23485e8879b))) (q (q (w 0x11a623684548877 0x712293c5ff137d 0x11bc22a45359346 0x17a65ef8c5e88ab) (w 0x378407c80f11519 0xa1c2b08a7481e3 0x183c391428d851a 0x183e5cb88728ac3)) (q (w 0x20d2318cd6d10ed 0x31d4246464d9522 0x195e1c086f70e4e 0x123439886e91a01) (w 0x2af42aa8b0a891b 0x16e62dc8aac8aab 0x309a32cc50f0db9 0x33f2331c37f1236))))) (q (q (q (q (w 0x246c1c146a9838e 0x1b7e25686728d6f 0x1dca377c1091915 0x9dc2e546fb8212) (w 0x172e1ad838a84ef 0x2f8237ec1a91735 0x190422e46d78dae 0x2c9c206471986ce)) (q (w 0x24ec5f0471b8186 0x26c07089450e4f 0x25123afc06d0e36 0x214a3b2c06d01c2) (w 0xfc3b2818102ca 0x11cc38d809b008e 0x30c005875f08de 0x251238dc49311fa))) (q (q (w 0x1c6c206475f80e6 0x1d9609d8caa8e37 0x1dc63d787a7181a 0x2d8a3b9c75f0f69) (w 0x28c466447858cde 0x1e143b9478d989a 0x1e4e07081050136 0x99a3b2c7651159)) (q (w 0x2c3f8c05105d6 0x1fe4061849311fa 0x21c23c9c71b0f26 0x235c3c94819825e) (w 0x1c6c24988fd0186 0x124c47e800a8f27 0x1d9440a48258186 0x183c41848d1905e)))) (q (q (q (w 0x27b42388a05025e 0x107c20c878d0ff2 0x26c133841d11be 0xbac082849311fa) (w 0x14441287930116 0x28a2097c71b104a 0x107463744199c1e 0x1e5c4a7848b1ac6)) (q (w 0x215c2ac87f9128a 0x384086802903be 0x3f409780c3086e 0x27b420e866e81fb) (w 0x30c71f80fd156a 0x14a449e40fd8136 0x43436b840c821b 0x1404d83e11352))) (q (q (w 0x15140b2471b8302 0x1436b8be100b6 0x151604d8a4d0302 0x1e36022804f02c9) (w 0x11cc0c0856f0a89 0x1c6c5c28bff08ae 0x21843b2881c8a8b 0x3f402587f08e37)) (q (w 0x25ec27988648097 0x1e4e1b08e0f0d5a 0xce43b886f311a1 0x1e4c3c6816b0342) (w 0x114027804b0ff2 0x26c21b80e107a6 0x11cc5ff896d0a8a 0x4bc07e871908ae)))))))) (q (q (q (q (q (q (q (w 0x1d94432404b8186 0x222a3b8c8210ecb 0x20d45ea87939b7a 0x1aac37b8b830ff2) (w 0x1fe404d8c0d0f6a 0xda40b247f19706 0x208202dc1a100b6 0x12c20c805b0fe2)) (q (w 0x115c22e84730e32 0x25b42a280e117fe 0x12e061812f01fa 0x16e4a2806d0819) (w 0xf844b6854501c2 0x4bc06180fd0096 0x3f634a86688097 0x4be42b8399086e))) (q (q (w 0x4ba1b4ca6f1989 0x12e025849701c2 0x3032097c1a10ca9 0x103220cc7f907d6) (w 0x44c00e802509fa 0x1ed22a2c04b0186 0x2d8444a43e387c6 0x1ed40c988708cab)) (q (w 0x74012826c8d2b 0x115c1ca804b0226 0x1592136c0c30a8a 0x153a2a2c7b11b56) (w 0x59238cc71b1c1e 0x63c3e1471b8346 0x10340618a188fe3 0x23461368497104b)))) (q (q (q (w 0x5f246bc2770f69 0x1edc4398da50326 0x21bc0c9875e91fb 0x235c406475f8f66) (w 0x19a44b388fd0ebe 0x237c5c187f91776 0x38459c88d1000a 0x2f7c22384970096)) (q (w 0x113e27e826d089e 0x2b2c04989811331 0x2e1a3afcbdf1776 0x1d7c0f880931302) (w 0x1d9463c475f959a 0x2eec0f847198e32 0x14dc68481c483e3 0x7c43bc81dd15b6))) (q (q (w 0xa3c4cc47658046 0x7c43b287190452 0xf4c028804f025e 0x1d7c4d7808b081a) (w 0x38456680230216 0x2f7c061804b086e 0x125c29e846f08e6 0x8e227826d0926)) (q (w 0x7c6049898104cd 0x1c66606812f06c1 0x5943c6803f0819 0x13bc1258c788ebf) (w 0x1d7c70783cd02fe 0x13be38c8181101a 0x5fc406824b1041 0x259c39b84ef0252))))) (q (q (q (q (w 0x42c0f887f90cd2 0x30c21b80e1000a 0x125c29e846f08e6 0x9b4011844f0926) (w 0x745d641f18096 0x9b400ec4970016 0x7c622780c303e2 0x14f41ca83e51049)) (q (w 0x113c1368493092e 0x1c660a3875e89df 0x1c641e68a8318d5 0x19a439b81810c76) (w 0x18ec4d6815e879b 0x57c09787b482bf 0x28a44a2812900e6 0x1de408587f9079a))) (q (q (w 0x2edc0f884ef000a 0x2f7c239846f0046 0x30c21b80e10a7a 0x113c24b84930096) (w 0x57e1b3802384da 0x10dc5c183d30ee1 0x3840af88df0832 0x125c0118449089e)) (q (w 0x237c34a415f84da 0x57c13680230892 0x8c227801c8047 0x2e7a00ec0c304da) (w 0xdc45d640238186 0x7413684970046 0x6043b987f88047 0x107449d846f0ade)))) (q (q (q (w 0x9b424980e10046 0x28244964023803a 0x11bc08f856e82bf 0x7413684931276) (w 0x12c01180050216 0x116431e401d8186 0x31a4245402388ae 0x30e5c387f88097)) (q (w 0x7c61ad8b2917b9 0x29e45c382131281 0x24c00e80050136 0x125426388f084db) (w 0x9b6049826d06e3 0x1e541d484d10931 0x207c09d8372879b 0x209a20cc80b10c6))) (q (q (w 0xabc18688231326 0x106440681d105ca 0x26c3cb87570d12 0xa5c0238bc08833) (w 0x8dc14a816302da 0x68c1c5811d1282 0x69e2ba81a682db 0xa5e04d82c30832)) (q (w 0x5b4161c36b1281 0x14089810b0746 0x35c38d416d8136 0xea414b839708f6) (w 0x26c0f884990732 0x13c1e680e114f2 0x9b43fc804507be 0x44c00e816d0216)))))) (q (q (q (q (q (w 0x58a0f8c09b000a 0x2f4c1cb80d70586 0x13c1ef804503e2 0x1408581a302da) (w 0x1408581210136 0x97c3fc40458136 0x68c4e6894081af 0x47404d80050216)) (q (w 0x47604d80050216 0x1ed456382451139 0x1fe40668a728243 0x4a40708a7282db) (w 0x244c13141f1823a 0x1fe406681f0848b 0x11c0268045048a 0x26c002810b023a))) (q (q (w 0x1408583091512 0x40e08180458136 0x290208ec1ab1429 0x3ac17141f1872a) (w 0x5565058154848b 0xa441c5835d0889 0x231c44f8a4a84db 0xf1a14bc18701ee)) (q (w 0x1b6c0aa42c38922 0x29e400e8e5682ab 0x10441b5cb0106bb 0xf36265835c878f) (w 0x5f21efc89906b9 0x1c0447083831246 0xd7426188f08833 0x3a44584445875e)))) (q (q (q (w 0x115e2488c60889f 0x124603d813902f5 0xe9a249c0e319a9 0x39c51443a78076) (w 0x227c1bf44958f9a 0x27dc41f44c382f2 0x2afc3d944d18f8e 0x64467f44ef908a)) (q (w 0x227c1c1457584fe 0x180c3ad471982f6 0xa8a3afc62d0c52 0x26f44fa4235846a) (w 0x1dc64aa8b308ecb 0x21e44398c311039 0x1fe23b9c8310f62 0x1adc6e5478d9896))) (q (q (w 0xdec3a4419f833e 0x9f41aa850b06f7 0x1d8442b46b784f2 0x1ef23d8c399075e) (w 0x63c0c588791966 0x142449546c98d92 0x16323e6c831105e 0x21222c6c6910dee)) (q (w 0x1f433a480b972e 0xe469b407d8106 0x2ddc03e8255047a 0xb7c54880af0596) (w 0x203c563888f05c6 0x1e5c344880b172e 0xde42c6865f128e 0x20e07088d880fb))))) (q (q (q (q (w 0xcc09a80151575 0x251451480fd0956 0x15522c6c43d064e 0x164c316482597be) (w 0xcc56a8704907f 0xf542a984ed09e6 0x13b621e84b10952 0x1aca2a9c4af1179)) (q (w 0x25540bc489f9a6e 0x132421a48d185c2 0x10d620684990116 0x14da46bc9b30ef9) (w 0x366a478c35d09a6 0x1fe247ec4050e3e 0x91c480491392be 0x19a40328b1112ce))) (q (q (w 0x38b444387ed1046 0x1d742d04065906e 0x248e294892c848f 0x1cbc20084e71b61) (w 0x21f470086690e3e 0x1c7c2dc44e79092 0x316c49e49278cd2 0x2e624b1c1a517b6)) (q (w 0x3dc45c40d581aa 0xe1e0ad838692f3 0x8ca022c0090089 0x26c50842338136) (w 0x268e04d8cd69343 0x35120aec54102b9 0xc2429a45338a66 0x15066788c4a8a6b)))) (q (q (q (w 0x5824d9c41b1b25 0x240ac41618ace 0x26f620d8cc082b3 0xbe23fac09b0fe9) (w 0x2d0c52742f9863a 0x263c5d349bf86ba 0xfac48049cd906a 0x9421f5c8150fbe)) (q (w 0x5ec191c3810646 0x1aec4b387010daa 0x178463b49f79b36 0x2222504c1e31216) (w 0x22f42568c750602 0x215c5ea86ff1232 0x106c3be88f310e2 0x17ba479c09b106a))) (q (q (w 0x9345908325090a 0x2f2c2b981c710e2 0x295c3e88753058e 0x1fac454885701d2) (w 0x1bcc07082730f72 0x1dac36786ab0682 0x20d40c88bd50dee 0x193c527424d8136)) (q (w 0x1b437980e1049a 0x222c41a834111e6 0x107c04d802f0012 0x2f7c50487f90af6) (w 0x1ed441083e10c7a 0x5f2126c641083e 0x26c20d864f8dae 0x384334896700da))))))) (q (q (q (q (q (q (w 0x120c33b809303da 0x18f41f08009000a 0x2f84591885283db 0x1b5e45388348d9f) (w 0x1bce25288bd0151 0x166a3b5cbe71451 0x1c0404d874906fe 0x1274070876b0d76)) (q (w 0x1aec48c87010de6 0x26c4c784470cd2 0x2ce42238795027e 0x105c20f809b0836) (w 0x190412681ed10ae 0x2a5413486d6827f 0x2e9c03241ed8136 0x7b43fc8129027e))) (q (q (w 0x1f2471f809b131e 0x2e9c1f541ed8136 0x1ee43db424d8136 0x93441b88230fda) (w 0x22c04987f90fee 0x263c4d4813f00da 0x26c4e6424d8136 0x20840958b1087d7)) (q (w 0x266236bc2070fd6 0x1b5c02989db10b2 0x221236bc09b07c2 0x4fc36b87f907d6) (w 0x93404d898f1352 0x166c3a443eb83da 0x221420e88eb174e 0xfac04d898f1352)))) (q (q (q (w 0x19da2cdc13f0ff2 0x1daa36bc3e1000a 0x27d40708199017a 0x1436b84470a02) (w 0x302a379c39707c2 0x1bcc4c68cc50426 0x104c6cf841d1136 0x9345ef83eb0b36)) (q (w 0x18f41f081ed1352 0x2f43b941ed827e 0x111c49d88df0382 0x8c40f186d70586) (w 0x2e0c44d8795003a 0x26c1f080050126 0x9360f6813f0c7a 0x1e541c883a90869))) (q (q (w 0x7410543a987c2 0x82e31e80050752 0x25b407089630c9d 0x19a40368aaf12ce) (w 0x24002820b0dae 0x161a105c63d0136 0xea61d58b0311a6 0xfae036808b19d5)) (q (w 0x20d44b1866f19fd 0x104e3fc87f7135e 0x104c217812f18d1 0xe642c184890c6a) (w 0x11b40e383eb081a 0x11644a6823108e6 0x1e542968437003a 0x1aec39786d50752))))) (q (q (q (q (w 0x215c5ef8a6f0cd2 0x18f404d83e10012 0x93410587f90292 0x2c9200ec13f03da) (w 0x741ae8bdf07a2 0x18f40f6824d0416 0x7631c8641027e 0x2e1a09fcb511019)) (q (w 0xf843be801d009a 0x21c20f6c093000a 0x208441a87eb123a 0x111c3ca85010a06) (w 0x1de444d8b39172a 0x7b45c382130c72 0x141f0877d003a 0x229a105c2690126))) (q (q (w 0xa3c56187c9131e 0x14b444c8bc10412 0x9a41f086391136 0x1de404986910ec6) (w 0x16542ec424d803a 0x22ac4528cf90bae 0xc4c3a488bd08ca 0x1af418188710592)) (q (w 0x1d8c334891904d2 0x1c9c42543a98d22 0xb0c46f81c10752 0x1c041268501088e) (w 0x2e0c002820b0d76 0x18e43be863d1136 0x9a404983e103da 0x24ec22385008417)))) (q (q (q (w 0x24c44d89f1049b 0x305463b42c387c2 0x140f682c30416 0x7404983e10efa) (w 0x203407b8b5483db 0x18e40a4898f1042 0x18f40268267038e 0x7b442b8129029e)) (q (w 0xb92105c093003a 0x2034157817912aa 0xb0e42b8d791042 0x604189893d0975) (w 0x82c14786bd0586 0x18f454a8267038e 0x1340a4814f09f6 0x7b4049801d0252))) (q (q (w 0x27c4666893a809b 0x24c1f0804d1136 0x282c0aa83768417 0x1712161c28f1a26) (w 0x82c1618ad70626 0x190431c8181054e 0x8c28043a98126 0x104e00489af1782)) (q (w 0x1340f683e10126 0x201463a8994886b 0xa3c1b682c3035a 0x2e0c1cc8871086a) (w 0x215c1f086410c72 0x11661d4801d03da 0x1cc44708a4b0fd5 0x6ac21b848f1042)))))) (q (q (q (q (q (w 0x24b41058501100a 0xe6444d845913e2 0xf8402686411706 0x740f688570126) (w 0x323c4db420b8752 0xa4463b836d0753 0x18e45c1801d0416 0xea463b420b87c2)) (q (w 0xe0c67e88008753 0x258222cc7010dd2 0x1cc4244848f01ee 0x182c22c848990ae) (w 0x71c3ca843708da 0x17841fc858900d6 0x2e0c1cc83a904d2 0x2f7c31c801d10ae))) (q (q (w 0x7b433b8b390c7a 0x106c5f080051136 0xf84026841f0416 0xa1c1b6406b8126) (w 0x8dc029406b80d6 0x276c04f42138426 0x27e049821300a6 0x20d21fcc89917e5)) (q (w 0x58c29f898f0cae 0x30ec09382d7100a 0x28430b811307f2 0xa8c20e88df0146) (w 0x162469185ab191a 0x84c04f804304ae 0x2e0c1cc800904d2 0x190431c80050cee)))) (q (q (q (w 0x2f7c00e81ed10ae 0x24c02683e10c7a 0x8a204fc06b0416 0xb60c0802d0a56) (w 0x4bc402865d0919 0x28642b852d01b2 0x203437b82af175d 0x263c41a837f1042)) (q (w 0x107446f802d0142 0x190431c83991136 0x323c0e3820b0c7a 0x29140ee8b83003a) (w 0x7b433b800918ee 0x98c0218207000a 0x24c1f0804d013e 0x3dc6618dfe805b))) (q (q (w 0x27c42808437101a 0x31dc0e3802d086a 0x190431e806b013e 0xe640f68857009a) (w 0xf840498b831136 0x3dc07e402d803a 0x10341cc880d0087 0x140421b844710ae)) (q (w 0x24ec1f0801d0a46 0x1ae1f08412809b 0x248204fc7011095 0x1fe43fb804d17c2) (w 0x1d243b540a1805a 0x35fc3e840a381c2 0x29d4634880d1042 0x1d9401588570dae))))) (q (q (q (w 0x14b423d81b90146 0x2f8400e80050a06 0x10341cc889b009a 0xfe431e86410822) (w 0x28e1f080a11672 0x222c41a86671041 0x1224093c7010227 0x10dc22386d70c16)) (q (w 0x18f41fc80a30a02 0xe6459c86390c82 0xf845f080a1081a 0x2bc2026c04d003a) (w 0x227444740a1913a 0x2bb43dd40a18142 0x215a050c0a10147 0x111c21b880501fa))) (w 0x27c449d8501125a 0xe6444d804d003a 0x26c3e1081a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,17531416866987303042629638),(9,289712425718690018831466881034),(14,120410416275595),(15,1941675),(17,117661972979858),(20,136903090692231),(21,547233880043450850055872970886),(22,120410416210059),(24,279801652919526560217677692945),(32,544759510679549847462585991314),(33,47834259308599),(34,106113409409163),(36,1013416029835419671),(37,103372308171001239628824598),(38,68010157959556970786701451),(42,6862891436129814577174),(43,9150598456798027382800),(44,76473745654660274002067534),(45,932356186827915286),(48,66498483964537087903039633),(50,72542633564357355064647706),(52,435806883542358030672054009992),(53,4868332968210585514804785045422219),(56,14352854951277199802385),(59,34155954825249060334985233),(62,614090803521155609590000640032),(65,1040449725315268631),(67,1035928528602734689),(70,574474001590606476478321647761),(76,100616522227758),(77,1581239),(79,238057152708640),(80,6125911697044860201535683953025066),(81,9298275985029891776528),(82,1288072926284922897),(84,96722330575308749361905696),(91,916177787583101432530488442964),(92,1085468127255666827),(94,9150666050926625734753),(96,56826413423925238221193367),(97,8486322022506594091054),(101,100063276130355),(102,113259361722383),(106,4462657536921223530864991035064458),(107,792727004046802990),(109,1085468127255675049),(110,534854175943384603354314457224),(111,296761785104262134830914751935056557793395),(120,7504776310391119793763775733227530),(125,25993897478173524536410118),(126,47834259308566),(128,1504245711217672239),(129,7932969232745121374354),(134,8302021235297884545177),(135,117659959230615),(136,1657393389933232205),(137,1441290432110084128),(138,986407080079843475),(139,8486470650642897944723),(142,1013428677173059741),(144,747788327763868571996254494759),(145,3210102802481504583694),(147,1950197190002950176),(152,139104395567159),(158,1824007880823758854),(159,819718358127042586),(160,1139547611030298790),(168,3394610782210772647958),(170,7121280978751346442397),(171,616566683415326501548518932595),(172,544759510679549845812714528907),(174,9335174030109829619916),(175,1013425928528208025),(176,554663031141388825653586690108),(179,9298140911124588765262),(182,927837190413828118),(187,1040449725517127703),(188,157232310468630),(189,157232310468622),(190,157232310435854),(191,157231907782670),(203,85772108046369),(204,9187559539076595622088),(205,50029926785038),(206,563003285641371677),(207,4169401060404110950417),(211,1099004767009914994),(215,123709823328401),(222,222104838832168),(223,8486344547104082747565),(224,623997044287575771271648575603),(229,31131758528153741401669642),(233,8855274904080005603375),(234,8597218666330316988586),(235,93702598165046504173453352),(237,100616656707630),(239,963884132261617799),(240,8892172917275381571719),(244,8523413684433464967302),(245,8855446063957603205152),(248,16175079629),(256,1040455770481967273),(258,76473413541193956875018385),(260,623997044287575774020696080499),(264,4464634540573453680672),(267,131945757794336),(268,63225878470678),(269,1288072925882269703),(270,1085462629361762350),(274,1414190210337841178),(276,123158188490785),(277,8302003195060381950066),(280,7785363769252576936051),(281,1013427576855863319),(282,8855301950424768381072),(284,63140865400600210088290008187105935388),(285,995415378846400626),(286,43433863675930),(288,856730677555863171585989828686),(290,1396163716931960857),(291,15053047625036465766440),(293,34758794277445106273533967),(294,68010194907121853067247770),(295,26391433527334),(300,58337570675922776699854991),(310,1085473625619161248),(312,981868287690989591),(315,508963386433069073),(320,33851841631294956146851856),(322,97318390079534),(326,9187564043225642967215),(331,391848905669009437),(333,10470228001),(336,1121528813467689120),(339,869290946961080462),(341,11585073224685896048666),(342,160950038792278780000107315206),(347,14631010331),(352,100617327632498),(353,76169447916699839395790993),(354,819754100241612915),(355,6863013045421294633075),(359,7896138809287613046923),(376,927847086824210465),(379,7600743172038122463310),(380,8043708236829399711766),(381,981848498159411250),(392,5111783787106088958546264502444146),(393,123157450194977),(394,136352328237208),(396,136351657074840),(399,6491138615640113003696900110884896),(400,292766415063351318),(401,6491118808599484406086204083363854),(403,517963990832963606),(404,11585118278275161350194),(405,104576326557677773400432651),(406,32438948806682),(417,103372345069028722682322966),(418,106114751733806),(421,5111783787105867728240463496986824),(425,9298194926832661831741),(426,37478951172067865624117276),(430,127008090284239),(432,10552519497145680920598),(434,563016481593065532),(435,1532018),(436,9150666051479267631279),(437,1121523315238363340),(438,932341891634405515),(439,9335065932719696273441),(440,8006855315719552426126),(441,4243016879570935824406),(442,623997044324473749823011897524),(445,436899745752391729),(446,940931148534666677370927718460),(447,175926223011872),(448,1441187618913386528),(449,175926222913568),(450,968389382498607239),(451,119859249913883),(452,136902151119023),(455,30830707804499984368852998),(465,1013428127551463581),(466,932347939015188526),(467,252565762686675199870755815430),(468,623994624923087333194286334091),(477,569518312424582741825109966982),(483,1121528813870309583),(484,128107534688406),(486,1121523315909517519),(488,16108036313),(490,27506161805062804009533446),(491,1558295504352829451),(492,2878034390303264292870),(494,9187491979034602627275),(495,127008425828559),(497,1288108661419540502),(501,91282754750383630550687782),(502,113813212414094),(503,121510666264714),(504,76171514199764864320528555),(506,15237983500606403510289),(508,986407629701595290),(509,66498779238556251163148428),(511,104584702257691367991533587),(512,183623744045126),(513,183623744045070),(514,183623744012335),(515,1932087675817869326),(516,1504258906229694481),(524,15975668589031088979990),(530,16174973073),(535,123709554925713),(540,225331384349031170059056332806),(541,517967839459205205),(544,1540294300318351379),(546,1040455223410811022),(548,118211795902578),(550,117112149532786),(551,3210026229191667818510),(553,968387731620257906),(554,995415378779332723),(555,65894464010804413272228039),(557,981901281160478835),(558,981902380672106611),(559,8486322025807343861928),(561,1121519463860207649),(563,1008919579114192929),(564,981904030141407347),(571,9150593984536695742522),(574,792301272364126094733240131590),(580,130573139112364487295516742),(581,1540279456911474710),(583,1540278906820018198),(584,1288079526508888075),(585,224851805790218),(586,8264825944945488822298),(593,8523364149785433104498),(601,12323460989013405065230),(605,85772108693537),(609,292766963275612182),(612,123709622509772),(616,86446092236734625036640282),(619,1085491219952566425),(620,9298122869241979609120),(622,123709622419609),(624,136903761952921),(627,594280739692173385789124313175),(630,471006293541859169428238257925715126272006),(631,86446682532540587306393626),(632,846820508149126327687409426454),(633,1558295504352788506),(635,9297667955645594591264),(646,563013732679770189),(648,309519165554836406650746077233),(649,1837521980522823709),(651,14315218390085811142728),(653,138544975405088),(654,29017651170518961222123548),(658,10552375365460568571926),(659,37783396492984790827851801),(662,121510733349021),(663,65893319875755051472838678),(664,106390084357094681826557981),(665,1121528813467205789),(666,869293695874343065),(667,9150666051479267893455),(669,139103053611165),(670,8043753311868605218931),(671,105563586494497),(672,837766299459616903),(673,1135030266232520860),(674,106394770294026689950515216),(676,1121520016166494365),(677,76473745654671269990727856),(678,12987052816778052313120),(679,436899743537512470),(680,981902925864427635),(681,1585320400987095065),(682,623997044324473768516387455091),(683,123159598186640),(684,932347389729431687),(685,1121528813870080169),(687,1035933474257379361),(688,5132066196709777698117437411999896),(689,1585320401323098144),(690,193520556802080),(691,123155772538913),(692,569514684466392648589430013998),(693,66528037503049),(698,7583834129),(699,111834013960417611940257874),(700,623987673857896919475488555034),(703,100955858448327420265365521),(704,981890282352754721),(706,1134986279256711183),(709,138553499271200),(710,284757040223115861970487869462),(715,43433863675926),(716,76171514199764864320585902),(719,569518312461471699435135221875),(723,69823509827029160740732951),(726,8264929570074625835041),(727,1121520017038639249),(728,103915594293263),(730,27506161805062804009533455),(732,100948663637102303597707278),(733,1035947775424585742),(734,4132561606655254822952),(735,4575283473772280610860),(739,8302030246898272804978),(740,14362787863),(741,869297544232173725),(742,193529079627808),(745,202317723697256),(746,67707889642668919229775894),(748,202317723664432),(750,15033106464),(751,1794106),(754,123709756219537),(756,1121523312553697395),(760,16443531378),(761,869290946088640665),(762,9187564043225575850098),(763,9298280541963484373107),(764,837765747488931879),(765,1085473625619013777),(770,20771520163811004558456401839370944518),(773,76171514199764863649734771),(774,4612194960923368480800),(775,8855446014478036361248),(776,136905641074802),(778,132503030833198),(780,1135043461982355571),(781,6369444173129997105282663248683041),(782,9298262513267900473459),(783,846820507706404471567714803734),(784,79724190720046),(786,1693419988130267224),(787,206716307144808),(788,206716307144792),(789,8597025012095827361942),(790,206716307046488),(792,9298276029017134923869),(795,1035933477075992609),(798,1794162),(799,1441214007528095791),(801,138553096355955),(804,842269899086766219),(805,69521278381153046150889587),(806,105561236832288),(808,1711436585126035516),(809,75264524664630714949877933),(810,9298276029016866521177),(812,104576695600647841765367834),(815,424),(816,1013416031178588305),(817,36573585126071831024336928),(818,7600896313664087523350),(819,1441220604597854240),(820,428),(821,1585333595798175776),(822,1288055334098911249),(823,83572547919905),(824,508963936859971616),(825,53332220059680),(826,213856219643910),(827,8486466158039661658246),(828,4462672394016633341968360865579150),(829,9335174029561080512725),(830,218254266155014),(831,213308745809960),(832,34456525915544702910005266),(833,222652312666118),(834,224851335921670),(835,224853617901608),(836,3449143),(837,508963936859979808),(838,12885696545),(839,3547451),(840,413),(841,9664208929),(842,15033565217),(843,175926222913565),(844,945838393240854617),(847,4464634536726975143968),(849,3547417),(850,8523409193480435769459),(851,2398346971950310670350),(852,170435510198327),(853,3383583),(856,1837521980254421017),(857,1747449987975569480),(858,927847086555775009),(859,2515298594621494354355273763029041),(860,56826413423925238221193362),(861,432),(863,459421591307386920),(864,106115557187752),(865,3186983),(866,981868291314892833),(867,3186987),(868,1135025311919120409),(871,132504037228577),(872,463901001343385614),(874,3547439),(875,8486488679886424752267),(876,3186995),(877,869290946961080477),(878,12765664863547799822362),(879,544988887064780832),(880,3383607),(882,6510092348),(884,3547447),(885,3383611),(886,4243165518152532975671),(887,7932937721842857205875),(888,10551893424772149936153),(890,1441290432109043760),(893,8043748803868984664179),(894,1013430327178403985),(896,3547457),(897,37480131907821365445066780),(898,3099395317538511470598),(899,3318091),(900,3318099),(901,220457719136328),(902,222656742391880),(903,224306009833544),(904,76171182054764001603829825),(906,13651725588179337232434),(907,1288077325875019802),(908,292760366205845518),(909,66498041229166870657138828),(910,3481935),(911,3514703),(913,75264192533143952200892568),(914,1666456668710273139),(916,34760011924706101771681818),(917,284755528881373903497283764246),(918,1139547611097522401),(919,3514711),(921,3383643),(922,3394610782210772647950),(923,3514715),(924,74962293209700666021634190),(926,27112816739),(928,436897547668373521),(930,106113409425553),(932,6510313504),(933,32989308665882),(935,563003285842886688),(938,10200997911),(939,3449191),(940,3481959),(941,33853797224871843798065196),(943,7626485627223284985439337119621164),(944,48384350666807),(947,869288196302815278),(948,1396199455086567479),(950,3416435),(951,3449203),(952,1400667316559282190),(954,68725987041312),(956,8486434621845811880075),(957,1116971880478416921),(958,1040449725315760270),(960,4611951758295341178894),(961,1824024375511933004),(962,105563317993505),(964,5050916748232006472816148891484312),(965,123155504037921),(966,837766299258241070),(967,75264487744117670493724786),(968,508960090381549647),(969,1015922),(970,8080619774019407945867),(971,420),(972,68727597858920),(973,4243215057748501389391),(974,8486326530506415587471),(977,12215058455),(978,927841588460568591),(984,1040445326731444279),(988,2398342468350481932302),(992,50031738748942),(998,4543799551108154024646519560601626),(1002,1035946675981140174),(1003,136355549855849),(1009,981884784526180375),(1015,869291496649851040),(1016,837753100084658209),(1017,86447494099214436525146126),(1018,623996740321928744308330168472),(1019,1080969473349263407),(1021,846825948315760485068392259672),(1022,8892339555959286399009),(1026,117659959230487),(1029,8855364939789139042336),(1036,1117019166458962054),(1042,76171514199764863515476083),(1052,864793938631483456),(1055,1693419987928932440),(1061,175934745739296),(1064,972895731307700371),(1065,105563586428961),(1066,708171223601909577270332014624),(1069,123155772473377),(1070,1116976278525190177),(1076,1013423726081351713),(1082,1837521980388278297),(1087,1292568831142920221),(1091,8855301948774091194429),(1094,118761685377159),(1097,1080969468047646752),(1099,1504255607157899334),(1100,1810649),(1101,113813011112078),(1103,29319882629919619663716362),(1104,1044962122311319758),(1105,1859771),(1107,35738154827808),(1110,1288079525166710806),(1111,708176663915671775896394014742),(1112,292760366205812750),(1113,3449209),(1114,1008908577555570715),(1115,119311441690777),(1116,436897544514256918),(1117,544999333096521760),(1118,193520556769312),(1119,193520556769345),(1120,1035947773545725979),(1121,11678121999),(1122,4464580488031405129753),(1123,175926223003677),(1124,8121122904),(1125,15033958433),(1126,53332488683552),(1127,6510280736),(1128,247725469443768342),(1129,136355549880488),(1130,9150666051479267770566),(1131,8523377664983972298890),(1132,1040449725315334286),(1133,968387732693991562),(1134,66528037625904),(1135,14228775057),(1136,3547423),(1137,11142297321521979711530),(1138,1441214007527989280),(1139,4612231017210795745367),(1140,2482463),(1142,11806898097458479595610),(1143,1288079525166710798),(1144,8855477611153751400601),(1146,103367400792108542871592982),(1147,34456378341592113233592338),(1148,66497856833785376934101137),(1149,35737282281489),(1150,105558418440239),(1151,1585320401255899168),(1152,1288061931168702478),(1153,927827295346475041),(1154,1288082823433101326),(1155,2629947),(1156,9150404784419448447030),(1157,1044962122311065775),(1158,1918668573440794230794),(1159,9298086840439994327101),(1160,106114416181401),(1161,1040432131183132718),(1162,842267148361449518),(1163,1008926176184057889),(1164,3514721),(1165,2892097),(1167,72543592907666668718784627),(1168,12885295136),(1169,8302021235300099137689),(1170,67707889516604967598424096),(1171,3357699280767509741582),(1172,102814874558598),(1173,29319845736440270149648410),(1174,1013430876330533017),(1175,10469515297),(1176,4612208486017445404701),(1177,25390246441294180282368039),(1178,123709890977999),(1179,562985691509030944),(1180,1139534414675706009),(1181,15101231311),(1182,1013430876330262681),(1183,139103322218696),(1184,12953419929),(1185,4362567712),(1186,2147663886),(1187,3481903),(1188,2629943),(1189,391843407506702362),(1190,1103499570611110003),(1191,3449175),(1192,29319734988387194905903110),(1193,37783396492986990186405910),(1195,463901001410535438),(1196,11843219566322291957792),(1197,819740904289173527),(1198,1139516820342284448),(1199,1040432131183337622),(1200,9150593984536427307062),(1201,123708950945945),(1202,3416445),(1203,3514655),(1204,1040432131384664214),(1205,29319845722916825407553568),(1206,117657945956491),(1207,103915594293390),(1208,1139547610023469201),(1209,842273747645841542),(1210,3383631),(1211,34155733468823776454246414),(1212,3579064714899308675098),(1213,3416411),(1214,2744607),(1215,355822855616938001),(1216,981898531509198990),(1217,113648177709826071799431264),(1218,1504258906229694478),(1219,1139543209829310624),(1220,968374537145081902),(1221,1044962120432017583),(1222,1040432130981970062),(1223,1135012671697158205),(1224,138548934615101),(1225,13208413754460270542886),(1227,1008926173768187931),(1229,13824811023),(1230,436897544514256910),(1231,118211795427475),(1232,9150454358654194024600),(1233,86446498006562399360344118),(1234,15032918049),(1235,9298280537014675341427),(1236,113811735674913),(1237,1540297598853333017),(1238,1135030266030686301),(1240,1441187618040840209),(1241,1139547610359275727),(1242,6494024117452704669832),(1243,1135039612819210412),(1244,138554639777961),(1245,76171477306276163790143656),(1246,9187564042676491444338),(1247,69823509831548701609443443),(1248,3039543),(1249,1135011022429847708),(1250,8121024600),(1251,106114617417881),(1252,708169410360348741612343779360),(1253,4685689757393953241241532473016346),(1255,1540279456911474743),(1256,1693419988130209817),(1257,13651153631026661179442),(1258,837765749099577482),(1259,132505379922124),(1260,927847086018904097),(1261,96218677321870),(1262,11585073225236054728730),(1263,96768432914478),(1264,3691397142),(1265,9298086821201158496334),(1266,1013430327178813600),(1267,1080943079768596527),(1268,8486470663288824971407),(1269,8486470663288824971398),(1270,123158188458017),(1271,28110587807869520008265734),(1272,123709890977992),(1273,118211594215559),(1275,58030837683970552075911182),(1276,8523238035801190350995),(1277,1013430327178428561),(1278,136904298930380),(1279,66526963793952),(1280,47832447205401),(1281,13872514559911175839769),(1282,9187577558973267247304),(1283,8486326530506415587462),(1285,106115020226720),(1286,614090802156015478950530842768),(1287,65289927079803932852248712),(1289,9187564043225643262066),(1290,123709555318944),(1291,9150598488137598763160),(1293,123709823721632),(1294,9335151509361906786461),(1295,5050894457754516731096352951566487),(1296,136905573990569),(1297,416),(1299,1288077324331466777),(1300,2147696662),(1301,842268247806033966),(1302,68727597850712),(1303,50583642456090),(1305,8523382168583599734931),(1306,1121520016703504534),(1307,247725469443735566),(1308,1441220604597633053),(1309,93469629595694),(1310,9150620988537844391975),(1311,8523377665534265466995),(1312,16175079636),(1315,1085494518957400233),(1316,224855966539786),(1317,1288061931168702486),(1318,12886179873),(1319,1040449725517127830),(1320,170430141227058),(1321,138555176853619),(1322,563003285641101341),(1324,9335174030110903435477),(1325,8486466127797655748697),(1326,119861197480051),(1327,972895729294139506),(1328,118761685926023),(1329,1842040971433844776),(1330,9187519000082476769395),(1331,8486475169637500305608),(1332,75264635363109005894017224),(1334,238048629882912),(1335,127008761110697),(1336,8560329705974331457736),(1337,1745010702),(1338,1121530463808970968),(1339,1558296054712582203),(1341,75264118786712700272099528),(1342,4462635249165255837419295248351370),(1343,1288072926284955665),(1344,1135012669683630113),(1346,37783396483980339681173563),(1347,26297235985448724523532298),(1349,86447346507247450219020379),(1351,8486466158037782855851),(1352,66524815949856),(1353,9187460451637516640371),(1355,1288079523153321998),(1356,238050106335270),(1357,8486322008206566809616),(1358,157785757507622),(1359,1441187618846318624),(1360,1135039612752101545),(1361,16711688364),(1362,1121523314097250473),(1363,981897980947316763),(1364,1040455773166362759),(1365,12618090910408166268998),(1366,183623744012302),(1368,9298280537015010918515),(1369,69521536658088626178605256),(1371,76171477306276164662591656),(1372,1085473625619144864),(1373,30830486416546749686562822),(1374,75264524642109967228846280),(1376,1558314196654506013),(1377,111230326070596811302109232),(1378,544757697290793403921059741836),(1380,100957333674372041009610824),(1381,8892371099301170503857),(1382,972895730300936330),(1383,9187564043226314301583),(1384,1121523315976626377),(1386,1504253408134668358),(1388,837748700830187535),(1390,127008761258150),(1391,1040450275608289415),(1392,11806479219254303875113),(1393,1842002485707882502),(1395,6863013053119621095596),(1396,1117015860943790113),(1397,932341341542989970),(1399,1085491220020125856),(1402,118761684885527),(1403,3579082731498989117472),(1404,436899745752383520),(1405,1697298636805591089158),(1406,13651113095329265180691),(1407,8560329705972183711912),(1408,136903762043084),(1409,1121523315976560841),(1410,63779392602162),(1411,53332421484576),(1413,9298280541962477576307),(1414,1751950284638208006),(1415,9298276019114752237646),(1417,11806479192865622065184),(1418,70126220951342823417364654),(1419,35737282199569),(1420,842273746773524627),(1421,108208048433055081739894822),(1423,139100905865373),(1426,1044962122311327951),(1429,1504255607157899278),(1430,7932924208295196278922),(1431,14020088512500852293692),(1432,1288077325875019790),(1433,69823804979453883109982376),(1434,127006881923177),(1435,113648177709826069249294394),(1436,16174973135),(1437,4612122915974116933661),(1438,10551947485560669921312),(1439,10552519497145680920590),(1440,968387731620216967),(1441,981904029939548275),(1442,9187519004480523329683),(1443,1040449725315375251),(1445,12618090910408166268950),(1446,968382784086392978),(1447,102265051111451),(1448,517946946456313882),(1451,1121528813870399686),(1453,1121523865262686420),(1454,63145347823026137458639241922992365619),(1455,66526963761184),(1458,1013428126947156118),(1459,106394770402113081544810528),(1460,50031738748950),(1461,8043712770121613295754),(1462,517964540790104090),(1463,8523364152535823220878),(1464,103916399558813),(1465,224854087524358),(1466,11806479223652350337056),(1467,1747432393037717551),(1468,222657211752454),(1469,123709890822301),(1470,1044962120431878259),(1471,1819489987075645487),(1472,9187564043226314449110),(1473,932356186829086859),(1475,8486322025257252274310),(1476,2878034390303264333830),(1477,12482994203),(1478,614086269680446730454357508248),(1479,106115557032093),(1480,869293696008650897),(1481,1288072925815160849),(1483,62126769430560),(1484,544755278406032920444406988938),(1486,10403111055),(1487,113811198722191),(1488,5608458752491461664792),(1489,4612095881731566329888),(1490,98416425255046),(1493,569518312498405754068088193139),(1494,981898531508961418),(1496,1085490669390921744),(1497,7505115550092362133623752429551632),(1499,1040455773166624934),(1500,10552519497144875737120),(1501,69823804979453883109982342),(1502,12987016787981905813536),(1504,72543814313632103021019278),(1505,1288072927291588630),(1506,1396179110363324454),(1507,977399330801049742),(1508,75264635255000071962632344),(1509,132506251927705),(1510,1135041810433212531),(1511,118207567044679),(1512,127008760782983),(1515,1121528813870399654),(1517,1013428677307007133),(1519,1859699),(1520,123158188392481),(1521,927843788289327131),(1522,1080966175620202523),(1524,1139534415279685789),(1525,1657386792527921249),(1526,927847080649941007),(1527,164378196393990),(1528,66528037625944),(1530,8080646800015084404883),(1531,708167596529302821601418797088),(1532,136352328212647),(1533,8523413693231168536710),(1534,11745444009),(1536,9335169526511208620205),(1537,517946396431958042),(1538,16711516313),(1539,12987070831177367224352),(1540,102815948431406),(1541,136901479989416),(1543,9150566928848098377817),(1544,127558852501670),(1545,8264979100320718872634),(1546,126456052375686),(1547,8301958174457740894356),(1548,1288077326143430681),(1549,409860005374984217),(1550,1040455772025577647),(1551,463919145969901590),(1552,65894058065325254806978592),(1553,927844335696650318),(1554,86446239810705904330080278),(1555,12987052816778924843040),(1556,4612122917624860860448),(1557,76170628652458287555674268),(1558,98967926169768),(1559,12081045675),(1561,842269348727054478),(1562,103916399616169),(1563,1040432131049119883),(1564,9298172442926029996188),(1566,7969961829223346929810),(1567,1040455770549117063),(1568,15101231249),(1569,96767157788718),(1570,72844680538322124993282214),(1571,132503232192558),(1572,1121528813870391410),(1573,837766299459616934),(1575,16175079625),(1576,1121528814205984944),(1577,950359589014364275),(1578,85768417288283),(1579,1139547610761887925),(1580,1288112512663248928),(1582,1103501769634365555),(1583,1121523315976298665),(1585,9150422813659485626426),(1586,118761685573767),(1587,7600878292671192629274),(1590,131955691208848),(1592,7932924208295196156042),(1593,972895731106373770),(1594,123159664853081),(1595,96768768655499),(1598,139103321661585),(1599,132506251026447),(1600,128104447197230),(1601,10551929466764516515865),(1603,837769596718465051),(1605,6863013050369096867955),(1608,1067455378080784550),(1611,4243142982560062373914),(1612,1040455772629418127),(1613,132504104607790),(1614,74962293209700666021634215),(1615,12765664862997775466522),(1616,9150666051479267508390),(1617,9187564043773855203488),(1618,1044962119693811886),(1619,1040445325121503367),(1620,132503030800430),(1622,62126769307665),(1623,9150666051479267565703),(1624,113259563843727),(1625,123709487816849),(1626,11878801440),(1627,7600851288121161212048),(1628,1085481320455569560),(1629,1013431426757615773),(1630,1044962122311065646),(1631,1139543211977146528),(1633,102262299353139),(1635,842273747646120104),(1637,66526963752992),(1639,1932092624492707862),(1640,120408201593003),(1644,1117024664487215270),(1645,103367622207080622914215958),(1646,1040437628540108969),(1647,8080516174183870578843),(1648,1396179110363324438),(1649,8486430115490425069607),(1653,11142914363599129722894),(1655,8486186851289478258711),(1657,544755279439118145865691332752),(1658,11544101013),(1659,1837521980254511180),(1661,869298094256513184),(1662,170430141227046),(1663,4362469408),(1665,963872585039691799),(1666,11437499296285878313007),(1667,1693422187489157224),(1669,1008919572671488015),(1670,9150593986729276547159),(1671,11142869348493644128270),(1672,1035911484024561697),(1673,869298093920878737),(1674,563016481593196636),(1675,8523413676186657964167),(1676,93469830922286),(1677,3408064),(1678,85770296336475),(1679,98967926202513),(1680,123705595469969),(1681,74962256293718159898493070),(1682,8523413693231168536719),(1683,4612095881731566206998),(1684,213858971246598),(1685,138548934844507),(1686,10551929466763308433433),(1687,14563614836),(1688,1013430876934512797),(1689,792729753094307879),(1690,103371201177185291808202822),(1691,213858702778378),(1692,1116998271174115361),(1693,12013895848),(1694,1080983769819512859),(1695,1288082823701569558),(1696,1819479541178261514),(1697,162181455118376),(1698,1121528813467697312),(1699,1117005966950203407),(1700,136353803935833),(1702,1693419988130340967),(1703,1751941487941246982),(1704,1396146124410445865),(1705,2176950012070290743302),(1706,1121520017106231513),(1708,1085494515534741673),(1709,1000367381845531651190460612648),(1710,222654258888719),(1711,2029376059480614297610),(1712,1842015682263474191),(1714,10551947481162623344672),(1715,1121520015696437393),(1717,105562780868657),(1719,1288129554824822810),(1720,1932144301538803726),(1721,1544797898066550806),(1722,19646963250823611354791942),(1723,96768164479022),(1724,12214525975),(1725,792727003308638254),(1726,96768433111086),(1728,27203745788116975902408719),(1729,1121528813870096557),(1730,932341341542989959),(1732,2140020494574620327942),(1735,106114953125934),(1736,119854485659731),(1739,83568722632727),(1740,1040432130646196270),(1741,3506368),(1742,65894058092349051057471520),(1744,6937153602761000305435512970862614),(1746,1080943082922696719),(1747,3431445719713805582342),(1750,1008927826391924880),(1751,1080983767806246939),(1752,12618036865563303231567),(1753,138542827675707),(1755,127005875298350),(1756,1080977167783157775),(1758,2072690),(1760,11142914320168420425742),(1761,15032655901),(1762,19647221518752543628550150),(1763,14361747479),(1764,981902378725490711),(1766,10469728283),(1767,1585329197751664672),(1768,37782510950181813489213480),(1769,981886985562406939),(1770,1441214007528095776),(1771,62128917250080),(1772,10201341985),(1773,131945757810735),(1774,13872496536165609562177),(1775,8154420235271450837128),(1776,111829881506892948957519927),(1777,1135039612819316912),(1778,138553095626845),(1779,15033630753),(1780,64987511238522682488291475),(1781,157240296472590),(1784,15975853263563576836110),(1785,9664471073),(1786,8043428983966091583535),(1788,869298093987930257),(1789,86447494243346117275418638),(1790,927843781712404495),(1793,136904298438801),(1794,837755302261776400),(1795,9298154428528460415162),(1796,10469777441),(1798,869297544030847121),(1799,119859250954267),(1800,1139516820342177945),(1801,10469253137),(1802,1117012566838542363),(1803,10470162465),(1804,2072666),(1806,7600923335263932358715),(1809,14630215707),(1810,981890281547448353),(1811,10201260055),(1812,708163969235181989925675720736),(1814,1080949679992610849),(1816,529901812135089093925043077267),(1817,1121528813870227632),(1820,1080969473349779489),(1821,1135026965348057115),(1822,8117414155483744403483),(1823,1499200),(1824,1581110),(1825,12765664862997775466555),(1826,12766061192959392145467),(1828,1085494518219399318),(1829,1288147151373213722),(1830,86447051521488347440873486),(1831,846825948315481241548315213846),(1832,8523413693231168536715),(1836,15101190160),(1838,1135039612752240809),(1843,6936745975222539288715),(1845,7896044216647773003834),(1852,5030631860934444735308793803636880),(1855,10201727009)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522541 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28458280cb1041 0xfdc36a8053040e 0x2ce41cb86bb0382 0x1fe43be8447178e) (w 0x226c3208639005a 0x10dc00e863d07c2 0x64c4618b3080a7 0x2384438880d0f6a)) (q (w 0x1b5c1fc860b0912 0x14c42b806b0046 0x18e40168009086e 0x18f41f0840d0732) (w 0x1e02011c04d003a 0x20843f582af1186 0x216c029c88b101a 0xb402680230f2a))) (q (q (w 0xf8444d86410c72 0x1d22011c01d0c7a 0x140c4f888711c12 0x1361f085010f2a) (w 0x111c42b80f7091d 0x1cbc206839911be 0x741f0880d0cd2 0x226c02684370046)) (q (w 0x22c34a402387c2 0x11cc5c6404d8046 0x14040b28d310a92 0xf8408685290f0a) (w 0x604011803f0116 0x24d4496406b809a 0x1ac42984bb0143 0x1ae011808b009a)))) (q (q (q (w 0x1ac02689350499 0x8cc02d404d87c2 0x15bc36a8d0f0fee 0x7a41fc84470d76) (w 0x14205841b1276 0x1b401687f9003a 0x140402680230116 0x24d41f0863d17be)) (q (w 0x22c09083ea80b7 0x1b546878b3900d7 0x111c5ef8bbb0d76 0xb43fc801d000a) (w 0x32e31e802300da 0x259c44c8deb0939 0xf8406585010cd2 0x32e026802300da))) (q (q (w 0x2ac43f98d151111 0x13428087950a06 0x105c33489670c72 0x176c2db8b3907f2) (w 0x1b4687806b07c2 0x190431e86bb0daa 0x7401687f90046 0x22246658870821b)) (q (w 0x4344a686350243 0x16c02680090bb6 0x343c0358b3907f2 0x215c31e86bb0daa) (w 0xb43fc806d003a 0x4361f080230196 0x16cc18684d910e1 0x2f24025412f9372))))) (q (q (q (q (w 0x5ac0b2871b100a 0x253427a8473025e 0x19a43978639086e 0x1732025c8570c7a) (w 0x20d402585010a06 0x4342f187b504e6 0x1ac59c841707f2 0x246436a8d0f04d2)) (q (w 0xf8400486690d76 0x22c036802d0ff2 0x16c0268023007e 0x19a201fc01d0196) (w 0x10dc091404b9ae2 0xe64029880d0f2a 0x2f7c01f81e90756 0x1431c86410c7a))) (q (q (w 0x8c045806d005a 0x740658857009a 0x259c33687b48047 0x28a201fc7f90cd2) (w 0x14e42b804d9af2 0x208202dc01d1019 0x1ba402d887b1a0a 0xb43fc863d0d76)) (q (w 0xb9202dc023029e 0x107440e406b8562 0x1cc3ee87a70312 0x53c0948a730496) (w 0x3dc01687f90292 0x16c3be8857101a 0x74011804707c2 0x4a4026402d8c7a)))) (q (q (q (w 0x16c3be8857005a 0x74011804707c2 0x12ac2538702803b 0x1c743a488bf15aa) (w 0x8e34887430cbe 0xb65f88bcf1325 0x278433485e7199d 0x154a026c0eb1192)) (q (w 0x16e3488743031e 0x22e31485e705c1 0x32e41984090f51 0x1fe2075cb6910d5) (w 0x320c3e1410d93aa 0x11046c0412f902e 0x1920a4c8f5073e 0x34843e9406597ca))) (q (q (w 0x38e40ca818d10e6 0xe0a0b1c8371c5a 0x89432841659292 0x246445e41898692) (w 0x63c17086e70373 0x63c0dc41e981ce 0x141c2f3892a8373 0x19d438582b90272)) (q (w 0x33c34d869d0db2 0xf0c00780ab08d6 0xb340c7811b0232 0x1a8c3a688bc801f) (w 0x274431682e3001e 0x7a40dc877f0dce 0x3e260818f01ce 0x992055c4690191)))))) (q (q (q (q (q (w 0x46e04d828f182a 0x63e1cf84070cd1 0x6e67198b0114e9 0x6e20f4c0e711a1) (w 0x1aac0bc41ed85b2 0x84e03687188417 0x7fc1348c2d131a 0x7a615781e8844b)) (q (w 0x8ce4ee890706fd 0x2464248854d113d 0x24642b2424b92ce 0xe0c3ad8626849b) (w 0xb3634288748573 0x1c7c20183e90e91 0x20458642d98cd2 0x124424989451452))) (q (q (w 0xa1a4c66912ce 0x12444a28b690102 0x1fe2001c66912ce 0x4ec40a43ab9316) (w 0x19d435943c3905e 0x10042018015077e 0xf86248813509d2 0x23bc456808101f5)) (q (w 0x145c46743eb8922 0x19a44b384911a6e 0xcf40fa828087f3 0xdfc54882df0676) (w 0x79c1da858e8803 0xed6073859683cf 0x1fd2203c509165d 0x118c3f74413853e)))) (q (q (q (w 0x105e3c58181051e 0x209c21aca2d1051 0x118e52e8b7a88b3 0x55a235cd1d06c9) (w 0x9820abca530696 0x11bc31a84990b06 0x10742148ab308f6 0x8bc2658c410b5e)) (q (w 0xb5414783770fea 0xa6a130ccb31a26 0x1b6c625434b9966 0x2e3c14481fb06b6) (w 0x1a9446e87b283f7 0x1eec60b8cf30b8e 0x7143db830505ae 0xe2c13482890522))) (q (q (w 0x60436d818b03f6 0xd2c25d87d10746 0x379a1a5cdd910e2 0x28f214dc29b1966) (w 0x283419c8ceb06ca 0x1b2435d81570daa 0x32ec3528539084e 0x60428185c716f6)) (q (w 0x1f441d180cd0136 0x1fe414d878b0976 0x73c1d341578696 0x2ab42018bf10b3a) (w 0x1edc17082e30166 0x62c0738a730f56 0x1ba4334871f138a 0x1dec06684830d76))))) (q (q (q (q (w 0x15bc57784a50996 0x12ec3c583a302ae 0x1f441a587f90536 0x55e04d880d0302) (w 0x127a022c0450015 0xf3c507891f0206 0x2f2c5bd85c7078a 0x13342b785290746)) (q (w 0x6040ab8e170207 0xd2e70689108537 0xd961b98dfd14e5 0x1794184834b1c0d) (w 0xd2e266856f083a 0xa6c115856f06de 0x34840c08157099a 0x55a115c1570536))) (q (q (w 0x8ac6e141578e8a 0xa6c0ab87ea8537 0xa6e07082e282af 0xd721b7c1d1005a) (w 0x1121b8c8d906e2 0x55c34a404581fe 0x8ae46581578456 0xdce1328c2f04cd)) (q (w 0xd721bbc4cd0add 0x55c41a43a7894a 0x15bc231823a8807 0x1012214c4c917b6) (w 0x32cc526446392fa 0x31da0abc69302ae 0x11b64b481e31a3e 0x69a23dc27d0cfd)))) (q (q (q (w 0x2443fc41a78c22 0x123642e883a8913 0x12741cb80c500c1 0x18607f80d1133e) (w 0x1fe2068c5ff0c49 0xdf431340ff8526 0x100c0ab822a8527 0x8ae1a0894282af)) (q (w 0xdf600283b316d5 0x37e21d9c7450d19 0x376214ac1c5052a 0xece7048df30766) (w 0x100e5148af5145d 0x11624e8a610089 0x19fc3668d510419 0xd41a38d370d06))) (q (q (w 0x3b46018b510556 0x34fc480812b01e6 0xdbc35f420d855e 0x257444287f91aa2) (w 0x222c301821f130e 0x274c58285ef038a 0x11421b83090606 0xabc10687eb0346)) (q (w 0x26c40683b31042 0x1aec34786e911c2 0x288c3b6830d1112 0x146a022c7970eae) (w 0xecc32088650c76 0xecc4674045808a 0x11602284a5041b 0xecc466863d1bc9))))))) (q (q (q (q (q (q (w 0x87e0228dbd008a 0xd9a155c0451b79 0x4ec2014347808a 0x208431e88651bca) (w 0x87c25282ab068e 0xfe2022c0450766 0x1a443a18b6911fe 0xf841fc8a28843f)) (q (w 0x27fc4b3871f0a0e 0x211c6eb8669097a 0x2082155c8850766 0x3dc1d9836716d2) (w 0x26c406804510ae 0xc34444434790ca 0x18ec6f2872b095a 0x26c40680f70766))) (q (q (w 0x11442b8865068e 0xabc09d894a86df 0x21941a3836f1042 0x203402288570766) (w 0x86441043478136 0x215c04d880d01ee 0x18f41a38641008a 0x22344ea4045868e)) (q (w 0x1c3a1a3c00518ca 0xf9c4a28a291ac2 0xf2400e8397108e 0x111c5ad810b0016) (w 0x39c3208821187a 0xb921b7c7d1101a 0x2514374806d0bf2 0xdbc00483c98d76)))) (q (q (q (w 0x12fc25c83b301ce 0x203431e8821055e 0x222432083470136 0x11463a87d10982) (w 0xd1e10684a50aba 0x24121b7c40b0931 0x1f4404d880d00da 0xd243594493808a)) (q (w 0xecc42388750e92 0x1143e884bf10ca 0x7ba1a3c347041a 0xd2604d8c650616) (w 0x124c1a4838904c9 0xd1c1ae866912ce 0x129463a84c11112 0x1143e8855d041a))) (q (q (w 0x1aac3a188bc841b 0xfb403680e702fa 0xd741d7836b094a 0x1f4404d880d0766) (w 0x306c4104347808a 0x1143e883b30c76 0x146c04d8865101a 0x236a1a4c3b310ca)) (q (w 0x7424e84a108a2 0x1aec374829a8713 0x1294467429b8712 0x21ec0e883b30536) (w 0x203410687f9068e 0x222a14dc3490136 0x16c3e843478c72 0x16e022829b10ae))))) (q (q (q (q (w 0x26c40683b30769 0x16c42380450fa2 0x22e202dc20d0ff2 0xecc073800f0276) (w 0x2224260809b101a 0xa6e02287d100b6 0xe2607384c11171 0x16c44484c11191)) (q (w 0x1a821dac0450fa2 0x1a6c06781190d22 0x1fe41d9807f1a52 0x16c44484c1041a) (w 0x1f4404d880d01ce 0x19aa067c133008a 0x46626086ab0e86 0xed43048607019d))) (q (q (w 0xe2408c817d1116 0x2034073805b1112 0xecc02287d10136 0x177c14d88650c72) (w 0xd1a067c29b10ca 0x13041d9834914aa 0x1f44067805b1112 0x32443fc4045808a)) (q (w 0x141c4998bc4819f 0x18e431d88651042 0x1ba430185ff1116 0x46625b84bd0d76) (w 0x2dc5e2857d0ae5 0x1d4c289850706aa 0x6f434387090e1a 0xb8457a85ec816f)))) (q (q (q (w 0x7dc6e880b70552 0x1a443bb81190c4e 0x1aec3748a230eda 0x20d425b84bd094a) (w 0x89c2568857008a 0x20d442589430e92 0x2de34886f7008a 0xb9208cc1351451)) (q (w 0xabc172420d81ee 0x21b459d88608537 0x1fe21a3c7e5105e 0x3a407541e183c2) (w 0x2a943fc40eb896a 0xf0c5b6882e8693 0xed65a5886a8713 0x1fe21f6c2690705))) (q (q (w 0x246c6ea4493995e 0x253c045848a8973 0x21c2045c8b30d12 0xc9c6d0448b8ac6) (w 0x16e02d88708983 0x13261e481c71ca1 0x5ea26cc8b510c1 0x259c5838c9f1712)) (q (w 0x1cf227ac6690e6e 0x2943d3413d827a 0x546096815089f7 0x22e4a7808b0769) (w 0xa6a1dacbdf06d1 0x292467b429b81ee 0x1406467858d160e 0x21f20dfc287037d)))))) (q (q (q (q (q (w 0x1fdc04f45079bae 0x20a204fc6bb0ff2 0x144e4368813167a 0xffc7078605193d) (w 0x1cdc21e872f12ce 0x129419345178cd2 0x140419587c08a47 0x1cdc40487ff1ba6)) (q (w 0x163426c432b8cd2 0x259c19580f70e2e 0x82a195c8570cd2 0x37544e586f701c2) (w 0x82e3f38873067e 0x204a295cde50e91 0x49c35d455392f2 0x12e0258856824f))) (q (q (w 0x158e5de8c271099 0x2cc20ebcd4303ad 0x12944e2458d953a 0x78c4b483728b2b) (w 0x16ce4c789428b37 0x1c040548c550e91 0xdfa054c2290d76 0x20bc3f28701067e)) (q (w 0x8a405486bb1036 0x171611e87f88153 0x5ec070806d0b35 0x171e33489671452) (w 0x2b5438145cd9716 0xe645af89ff096e 0x1c7c3228bdf183a 0x175e33489190a9a)))) (q (q (q (w 0x175c2efc66710d9 0x13642e6881b10d6 0x1aec3808e3f0b8e 0x12dc04087048b9b) (w 0x15341fc88cf128a 0x4d46e988ff104e 0x124448c84d90276 0xfe22ebc66912ce)) (q (w 0x23fc41387ff0a9a 0x20322f1c6691232 0x23fc444854d07f2 0xfe651486691232) (w 0x20242f3c2af0801 0xfe4418881d10ee 0x259c2e785d714fe 0x1aec37487010cd2))) (q (q (w 0x2a40ad85cd0486 0x1424125881287f3 0x19a451487490c62 0x175e252857e8497) (w 0x864200875f1b92 0x1534157837f044e 0x20bc435880719fe 0x17341fc88611036)) (q (w 0x2a40ad85cf0af6 0x19a448c871f12ce 0x1ddc35d86e90e02 0x2a646582430d22) (w 0x19a44b388ef1041 0x2a41fcc7f9010a 0xcec10845cd9196 0x1c3c5bb85a10c02))))) (q (q (q (q (w 0x5c34286750eba 0x64080421184de 0x356c383868307b6 0x9ac1088255064a) (w 0xc8c09b813304de 0x153416c823d184a 0x245c40d882f10d6 0x1fe404285cd10c2)) (q (w 0x246438086d50152 0x1aec3b689670e3e 0x173c2bd8d1b0cd2 0x178c40e401987fa) (w 0x153410f880c8153 0x40633489191112 0x21e200cc0191b79 0x92c05488310cce))) (q (q (w 0x1c045c58a290b8e 0x232c1fc80190d76 0x32cc42b401990ca 0x84663e87548267) (w 0x203210fc8111a8e 0x166c03a85cf0bce 0xf6e3fc80e100da 0xf6c40082111b39)) (q (w 0x1ba43fc859b043e 0x8f437b80e100da 0x1a445b487c10d76 0x208409d801907fa) (w 0x20345e58754843f 0x36721edcb690b66 0x1fe42cd83db085a 0x1f0411e80e100da)))) (q (q (q (w 0x208409d821f16d2 0x1b3a10fc01907fa 0x6410f83db885a 0xfe607089ca843f) (w 0x1aec3808dbd0225 0x6600c83db043e 0x16040c68bcb0f95 0x64432421f905e)) (q (w 0xb1e65882c68033 0x75a2d0c2310d31 0xd0411941d783ea 0xd041fc8d268b9b) (w 0x87c48b43f98276 0x20e03680828bc7 0x2db40778da7193d 0x1e403f88d910ae))) (q (q (w 0x1f0439b80e100da 0x179e09d866916d2 0x11da2fcc019108d 0x1cbc09d8aab0836) (w 0xe6442b86690b8e 0x18060f18c1d176e 0x205447d841f0f4d 0x2f7c2fc86010ff2)) (q (w 0x215c2808bb08c0b 0x1b403c807311b2 0x15ec5b487c101c2 0x18043fc80190c0a) (w 0x17e420d8bdf0bf2 0x136445b84948a03 0x12944068411119e 0x106c2bd832b06ba)))))))) (q (q (q (q (q (q (q (w 0x140600c8501108e 0x213a1d3c3a710ad 0x180641588170cce 0x20e5b480830f81) (w 0x2e8c302c3f90ff1 0x208441a888b0c0f 0x18b62808dbc8c23 0x193e04989811319)) (q (w 0x194640e8477180d 0x193e2ac864f0015 0x2ce2308c62d0c21 0x67400787c3098e) (w 0x106c40e400f894a 0x209c41487ff001e 0x349c43c400f902a 0x112452780e11172))) (q (q (w 0x4ec1ae84a51672 0x5dc2a7419d8836 0x20c43e68509086e 0x20f409d835d094a) (w 0xd74007819d0836 0x18442fc862d0a02 0x37740fb8680801f 0x22cc1a8838314a2)) (q (w 0x4d430487010dd2 0x1a7c3a687470cc6 0x11dc328850912f2 0x106c4138857103a) (w 0x140440a88290ffe 0x5de30885f90c5a 0x67632a855310f1 0x67440680f71a4d)))) (q (q (q (w 0x12b445c419d8276 0x200441d883101ee 0x5dc09d841b033a 0x17e4316800f10ae) (w 0x193a007c8650c22 0xbc20bbc3af0946 0x67635a84671796 0x3c3678019083e)) (q (w 0x1fe41f085c6801f 0x2e5c3a489670e3e 0x20744118dd70cd2 0x1fe200cc81b102e) (w 0xed42e241f78b8e 0x2e5c3fc42f18276 0xbc442483b50893 0x211c09d823c85e3))) (q (q (w 0x8f40fb43b58ff2 0x4140f185a08947 0x332c60787f910ae 0x219c4308dd7172e) (w 0x3c00c82f110d6 0x1dd415486b68033 0x2a44054894313c2 0x209c3ff881d1046)) (q (w 0x9f46af42f1902e 0x2da419e833b006a 0x1d2c1968cff0f82 0x4ec408888f055e) (w 0x116c2398040865b 0x68424e8a3f00c2 0x18600788848083 0x2fac3118afd07a9))))) (q (q (q (q (w 0xe6421b88970b7e 0x215c13c84a1093a 0x1d8c3b6808101c2 0x12f425b8cff0e3e) (w 0x2da43a48ccb094a 0x19a43488d1b0f82 0xcb432280611bae 0x92e09d824b001e)) (q (w 0x1c640cf806f113d 0x14ec02087ab04fe 0x129425e80e1147e 0xce470e8857109e) (w 0x173433988d10f8e 0xabc0f482330dbe 0x92c424884d1006 0x3c00c82f10276))) (q (q (w 0x92e13e82ac833f 0x3cc3e08a9100f6 0xabc11988d1067a 0x210c404887710e6) (w 0x3c178813b033e 0xce4020419f8032 0x1ebc28180e105e3 0x27844a188ed10ae)) (q (w 0x9fc3a484a5181e 0x375c15786df0e02 0x218440386bb1522 0x67c40d886b10ce) (w 0x81200cc00f0032 0x15d43d3819f8352 0x6a619c88231c1e 0x1fe42f5857106d1)))) (q (q (q (w 0x4d416e85970006 0x1c944af40038946 0x3845cb87f906d2 0x20a42ff8b750006) (w 0x1db46ea84a30352 0x208c35d8d1b0e02 0x640078817104e 0x6a609d84a28007)) (q (w 0x33463e8cb309a1 0x375470e85c70ff2 0x1aec3e089670e02 0x181c427813b0cd2) (w 0x3c00181a91092 0x4cc29240038032 0x31f43e1875519b6 0x34542748a288267))) (q (q (w 0x17443c18d371592 0x6f433f87130b3a 0xd3c531850d0c4e 0x4cc41484590bfe) (w 0x9f43bb87a70922 0x259c38f872f04f2 0x2a4434889430aea 0x209c3ff88230cd2)) (q (w 0xcf41254205902e 0xf563d289431522 0x2a4222dcc7d0f45 0xcf41a088130496) (w 0x2041ea845b027e 0x1843e08b6900f6 0xc102813b065a 0x92e2bd800f0032)))))) (q (q (q (q (q (w 0x215c29c81a506ed 0x252c70e87c7109e 0xabc11981e90b9a 0x81409d824b1006) (w 0x64007857b0006 0xd0470c886c8007 0x1c04433881b1baa 0xe00780030d76)) (q (w 0x66252835d08ed 0x7a641185750f4d 0x1b43558c590b35 0x4ec1c187190dee) (w 0x171c2f387f8840b 0x2084001813b07fa 0x19cc40e423390ca 0xcac1ae84a50106))) (q (q (w 0x8cc00183fd0af6 0x1b7c1d386728107 0xc041886b10c2 0xabc3aa88d08107) (w 0x92e1ae880d099a 0x92c42b8c971019 0x8cc00188210276 0x232c001c8650106)) (q (w 0x1a0c1d08aaa8107 0xf5c2b987510f06 0x17fc473850d07fe 0x20a4470872f0e6e) (w 0x1f0c63e86bb0cd2 0x10f440b88270f4e 0x239c21d85208467 0x1a1439d87530ae6)))) (q (q (q (w 0x3484246424b8cea 0x546a743779a72 0xacc07e817f0e76 0x10ec2f780e10a42) (w 0xda42b8857711ce 0x13cc1f486bb11c2 0x2db421e86690e6e 0x12a41c742b38276)) (q (w 0xc9c0bf83bf002a 0x1aec4708bc301fa 0x19a439b84f307d2 0x92a00acb6d087a) (w 0x3d40778251007a 0x1fe413a801502e6 0xfa43da83770566 0x1b5439b876d09e6))) (q (q (w 0x1aec3348d1b16da 0x10f40c38195001e 0x18404182330276 0x55c42b8191031a) (w 0x1f2a0bfc57b0006 0x1604125ce251a42 0xc0c6817f06ef 0x864119417f8106)) (q (w 0x215c07b818d0322 0x86440d423382ae 0x5fc40680f70466 0x215c2bd80610106) (w 0xf620bfc00302ae 0x3d40778251007a 0x1fe413a801502e6 0x1db427982b307d2))))) (q (q (q (q (w 0x346c5b686d50e6e 0x6542bd86bb0cd2 0x55c42b843d030e 0x8ce20e87a6802b) (w 0xff400a841d0f75 0x20c44282330276 0x3c001819102fe 0x1e9c69087c2802b)) (q (w 0x33844e08bb28567 0x215c0c087851272 0x107440682af02ae 0x203407b87eb0566) (w 0x61c0c88857002a 0x5fc0018157031a 0x63404183770106 0xf82001c8350006))) (q (q (w 0x375c3a488e10e3e 0x128c00ac6bb0cd2 0x1122041c1a9103a 0x20e0418aa70b8e) (w 0x4143d7846d0015 0x215c3fc8adf14be 0x2e5c2528c0f195a 0x21844358dd71996)) (q (w 0xb2c35b40838106 0x2a4548894313c2 0x20743ba87ff104e 0x2224155880c8153) (w 0xcf419d847a820b 0x20244a18cff1a6e 0x1f045b4807b020a 0xc03080830152)))) (q (q (q (w 0x2b52054c847001e 0xcfc25087030732 0x12dc42b80e10682 0x250c38f84a5097a) (w 0x375c36f87490642 0x2184403881b0cd2 0x20c054884110d6 0x128a041c0610006)) (q (w 0x67c06640a99716 0xce470e884f0ff2 0x37543e086070b8e 0x1c040548817154e) (w 0x20c00780610d76 0x4160cf87ae8153 0x44a054c0a910c9 0x22241ea880d0422))) (q (q (w 0x20843e08b690102 0x1aec47087010922 0x21b419c810482ff 0x199c1bf857511da) (w 0x18435d87011036 0x1eaa082c00f0106 0x3084300857518fa 0x1aec380810502fe)) (q (w 0x20e03080830152 0xc41086070f25 0x24085400390ca 0xdf446c837111ae) (w 0x19cc43840918122 0x21c2054c35d094a 0x222405488570dbe 0x2446b540a98106))))))) (q (q (q (q (q (q (w 0x1b45cb87190ff2 0xe0a048c13b088a 0xce437b819f1ad6 0x130c35587eb1116) (w 0x3dc59e82971a4e 0x1840488857101a 0x3c410813b0152 0x20d443280030106)) (q (w 0x1a4c69087d08007 0x232c0c68a4d001f 0x166a001c8350006 0x1592030c1e3058e) (w 0x1ac445e40838a2a 0x238438f85d68123 0x2a635d8669119e 0x4160ec803904a9))) (q (q (w 0x1d0c5b9808319ed 0x233c3488a290102 0x204156417f928a 0x251413c827d00f6) (w 0xe6447e41a999fe 0x2f2c22787c683b3 0x1eac13987b90fc2 0x3602108cc7f085a)) (q (w 0x30743fc42978562 0x309c2b1888e8557 0xb1e31c80028563 0x2752165c4970461) (w 0x22f21b8c98d00a2 0x18e4089437799ee 0xdf634886f70006 0x8621c7cb971045)))) (q (q (q (w 0xf5640683a781ee 0x22f21ebc8cb06f9 0x20c2a6870f096e 0x1a4437b88c687b3) (w 0x113e079817c8877 0x116e4a28d611451 0x116e22d80f315c5 0x2252192c32505c9)) (q (w 0x1bdc41386390cce 0x14a42d9446d8d22 0x1fe2239c00307ae 0x5f463f800b186e) (w 0x2904223849d01c2 0x9a4577856d022a 0x259c5ef81e719fe 0x1ce43fc41158cd2))) (q (q (w 0x1fe20f3c06d18fe 0x121c0308aad0422 0x20840f3894501c2 0x1c7c21685db0bc2) (w 0x29c42c889c50cd2 0x313c239811510ae 0xf5c5ef846d058e 0x2e5c44741158006)) (q (w 0x199465980cc83cf 0x846334896702fa 0x5f433286fd0199 0xc8a236c66912ce) (w 0x213a239c17b1b8a 0x11ee6dc80850c1a 0x11ec0bd8ddb0645 0xda43fc838f058e))))) (q (q (q (q (w 0x1bdc4b386d5022a 0x2f7c34886690d76 0x456001863d106a 0x1aec36a899b1b81) (w 0x71c5378ca08647 0x2f7c1b487f90646 0x4541eb83db106a 0xf5a08ac0030c7a)) (q (w 0x7a2191c1150836 0xf5c163841d09ee 0x2f7c1b487f9110a 0x7a641a8323022a) (w 0xb1e41a81911cb1 0x18f408a83d703d2 0xa5c40b41158006 0x8644f089451452))) (q (q (w 0x292c3ef41e982b6 0x1bdc3bb8292852f 0x1b842ff834112ca 0x2084670888b0dc6) (w 0x215c07b88851112 0xf6c08a880d02ae 0xc1eb837d0c72 0xe001863d106a)) (q (w 0x4564b1841d0f09 0x35940708c8b0ff1 0x211c4448b69010e 0x19a44b3886510e2) (w 0x35245af88888647 0xc8e001832286d3 0x201c40481011005 0xc8e31c88210646)))) (q (q (q (w 0x40616e810110c9 0x21dc4e48a7f0801 0xabc423810109b2 0x259c34886f71042) (w 0x18e43cb86890cd2 0x215a080c5cf0646 0x10341d883239996 0xdf6002841107ca)) (q (w 0x23c4778df513ed 0x366c4b3837d00da 0x222404385590ff2 0x203441081010006) (w 0x81c12f408f90e2 0x222405b88ce8203 0x23e31c8871011e 0x1fe40708c8b0179))) (q (q (w 0x259c0f388af1022 0x2e5c69e41e78cd2 0x97c11e880a84bf 0x2034377808684bf) (w 0x79c12f87f90646 0x21aa043c003011e 0x1b408041e7865a 0x7d46a9817b1806)) (q (w 0xcec19e81c7002e 0xdfc16f82690642 0x1f43fc81e71522 0x23c04382dd055e) (w 0x19a44b386910dee 0x1f600187970d12 0x27ac11881c70059 0xe7c276402d8dde)))))) (q (q (q (q (q (w 0x21e077843d1b62 0x180c110831f1219 0x20244c18c031522 0x3840438857005a) (w 0x2da424887f90102 0x210c4e488730f82 0x218426c887710de 0x1ddc37b808f00fa)) (q (w 0x1cbc38f89670d22 0x1d5c34486690e6e 0xb641080030f2e 0x23c05e86fb06d1) (w 0xb6406802d0006 0x222401680b70ce5 0xca2016c63910e2 0x1bac399896516ba))) (q (q (w 0x1f61a086f70df2 0x21e37b86671115 0xb4410808f8d22 0x1fa45e587ce805b) (w 0x1a0c037817a816f 0x1c407280e308fa 0x1be0de867f0502 0x2f2c03a8639167d)) (q (w 0x1c420d87e080e3 0x1c65e58c7d0f42 0x25a05ecc7d0f41 0x106c131842d02b2) (w 0x290406c8639003e 0x15046258c9d0a72 0x1da43f5880d15ce 0x33fc13487970d12)))) (q (q (q (w 0x19a44b380711802 0x9cc21687b4803f 0xcfc67f801f0ff2 0x2084001802d0672) (w 0x2f200fc88b1286 0x174a038c8870aea 0x4ec27740bd8b6e 0x3664318c7d12c6)) (q (w 0x219c4b184e716d9 0x9ec03740e39a7a 0x1f4c0cf89e70f6e 0x4060cf87b280df) (w 0x35342fe80bd0cb5 0x1bc2ba81010b26 0x1d8c37b87eb0a72 0x19a44b386910eee))) (q (q (w 0xcf419d833f0672 0x38c42b406f99fe 0x36425284cd17e2 0x14e40d286390ade) (w 0x259c19f806f00e2 0xb441089430cd2 0x222c001801f1112 0xb62668856803f)) (q (w 0x20d400f822b1041 0x1be3e0882e803f 0x21ba038c3e11779 0x3dc19040b7816e) (w 0x3666de8828817b 0x1ec13e82790559 0x7c6de40e399fe 0x15643fc401f9116))))) (q (q (q (q (w 0x5ea0acc00b0203 0x1294201419f92ce 0x49a0d2c5090e9e 0x33fa00fc01f0c8a) (w 0x1bdc5ba8d5d16fe 0x21fc0bd41278d22 0x23d407a84ec83cf 0x259c3cd839f07fe)) (q (w 0x19a439b872f0e3e 0x8c64d2801e83eb 0x97e44088f510d5 0x23d440d83410471) (w 0x97c25884a91182 0x13c42528be91c76 0x6040b78e0f154e 0x1e1c0ca818710ae))) (q (q (w 0x55c334872f0d22 0x11940b989268473 0x2db447a83ff0f36 0x215c440886b109a) (w 0x19a439b872f12ce 0xc43d426382ae 0x21b42ff8d4c84e7 0x38943e5886718fa)) (q (w 0x9cc0fa8279843e 0x1a443bb818d10ae 0x8c411c826302ae 0x1e6213dc003003e) (w 0x21244f1884f0b26 0x2764422819d18fa 0x8e4131827b0d6a 0x8e6001801f0462)))) (q (q (q (w 0x38ea13dc1910465 0x219c63e85931a0e 0x4ec10f8e250f96 0x6344608e1504f6) (w 0xc34887770462 0x123210fc239003e 0x344213dcd3912c6 0x18dc3f482819a42)) (q (w 0x4540cb42ad830e 0x2db42818181127a 0xab413c815710ae 0x1ddc11c821f04f6) (w 0x7c0c680030d22 0x12c42b541978462 0xa4a10fc15710ae 0xa0431b42398c12))) (q (q (w 0x8c400f8a4d0006 0x63c275848e84f3 0x8cc553418f873e 0x5bc0b8813b031e) (w 0x9e4118819110ae 0x7c0ab86690e5e 0x2fa42528bf082df 0x29340b1888b0302)) (q (w 0x8c413c888907b6 0x1d8447b4233803e 0x62411c839d0962 0xd045708329150a) (w 0x1bdc517843f0566 0x1a3c34887870eee 0x191c31341898d76 0x64442b81890ba6))))))))) (q (q (q (q (q (q (q (q (w 0x1a443bb8763031a 0x8cc442859302ae 0x2934444816f07b6 0x7c13c8231032e) (w 0x14742328bf082df 0x1d8c10f8111150a 0x92a088c5930d22 0x7c526818d02de)) (q (w 0x15c246416f8462 0x7c0c387eb0322 0x1ddc59b40578462 0x44444241898d22) (w 0xf6c27281950312 0x5bc00f8231030e 0x15c11985ff0006 0x20d40b7863d04e6))) (q (q (w 0x1ef471d87408007 0xe5a00fc879109e 0x2cfa02bcb0114b2 0x334562825311d2) (w 0xa1c18087f90376 0x315c0e286531b06 0xfcc1fb826903f2 0x15c1ca8e330b82)) (q (w 0xc5eb81c715a2 0x4462d188a080af 0x2f7c08880570c85 0x131452c40578006) (w 0x190c2d184251142 0x15e0018bdf00ae 0x24645fb857f0a89 0x1bdc37f86ab12ea)))) (q (q (q (w 0x9a414683830ff2 0x17c4450416f8bea 0x36f42d18a7502de 0x20820b7c00300ae) (w 0x38cc38082691626 0x7c45f83970e9a 0x21c40b784a50796 0xc02b8dbd0aae)) (q (w 0x263c57c8870803f 0x4a42bc416f935a 0x8fc3fc816f02d6 0x31444db8de3011a) (w 0x11e46de8cb50622 0x10ac50984c508ea 0x168c02b801f084a 0x78c1b9401f8006))) (q (q (w 0x35ac67f405785ea 0x1252046c01f110a 0x5be40688cf09b2 0x31ca0c4cbdf1215) (w 0xbc2044c2cb0112 0x3843f087c70a06 0x32443178a1c832f 0x16a40f1820b044a)) (q (w 0x7e62d581c5103a 0x82e3e0801101c5 0xdca10fc8090352 0xbd40f18bdf1a4a) (w 0x8ce0f181408463 0x210c430821f10e5 0x2242c74239903a 0x2260f18bdf06e6))))) (q (q (q (q (w 0x393211fc6711109 0x1c8438088e111ca 0x22fa125c085080a 0x1aac48c8c2512a2) (w 0x1bdc37f807900fe 0x1f1c13a88e50e32 0xf9c1258849154e 0x184c29e83970732)) (q (w 0x28fc11f85910c6a 0x2243fc88710602 0x36e44ce408985ea 0x1d3438088e51a7a) (w 0x1fe443884a5117e 0x13d2044c0890466 0x121c2028841154e 0x3bc07a871f119e))) (q (q (w 0x215c3348967184a 0x8c43fc42338c1e 0x2260448233047f 0x38407380410f85) (w 0x304c1f08179163e 0x1d244b3871f0a06 0x206c3ff81eb0cd2 0x1cfc16c851e83d7)) (q (w 0x6a422d846502ea 0x4dc09d88cf0e92 0x203209bc3871ba6 0x8ce3e0808101c6) (w 0x140c07080410fc5 0x1d240d487e50672 0x8cc403843b16a2 0x19142d581eb026e)))) (q (q (q (w 0x17a40f540418112 0x29c62e41eb8112 0x120c07080fb093a 0x1ec04080e312a2) (w 0x233c514896702f6 0xf9c0f581370cd2 0x10431a8613072e 0x2244428a3f0c8a)) (q (w 0x10600f8003011a 0x2d443a481971451 0x2a9c401843b1836 0x2240208841102e) (w 0x106001801f011a 0x2074421821f10c1 0x3ec020844881f7 0x7c0468089110a))) (q (q (w 0x134c0b740418006 0x2340448041094a 0x1c5a020c003003e 0x206c41187ff00e2) (w 0x390c2da87c080e3 0x1cbc4b3880707fe 0x34f207dc6690e6e 0x1c407d8717026e)) (q (w 0x1c7c4b386910e86 0x233c25584a70cd2 0x3ee195884080e3 0x215c07d80710471) (w 0xc32280890082 0x106046801f0af6 0x59c1a0807d1ba9 0x1c64248817109e)))))) (q (q (q (q (q (w 0xfe46ea89590ff1 0x218443c88730682 0xe0a03ec81d1086 0x1c4420408984fa) (w 0x1dd41a0881a80e3 0x1bdc71d8d3d1baa 0x1f403886910946 0x203c1a08b5080e3)) (q (w 0x1f669e88911046 0x23640d87751051 0x204c71d820b1451 0x4ec09f40fb90da) (w 0x23411580fa826f 0x213c1a0813681f7 0x1f404680fb1082 0x7c02080710472))) (q (q (w 0x106040844e803f 0x2194038cdbd0a35 0x152a00fc871003e 0x71419c82870b86) (w 0x140c17a82ff1286 0x211c11e87490ff2 0x190c00188210276 0xd042848af880fb)) (q (w 0x219403e88210f26 0x29c16683ea80fb 0x384008807b0b3e 0x19a45b487c112ce) (w 0x211c41082dd0906 0x7c41083b50dde 0x141c1ce8aaa811b 0x3bc342870f19ee)))) (q (q (q (w 0x2c1c28280370022 0x2bdc7218b690f82 0x19a439787371042 0x1f400f808d10ae) (w 0x21c4432807110ca 0x1a0c19e8d40803f 0x124460189dd01da 0x44423880d1aca)) (q (w 0x259c09d8b690f82 0x208435d868f0cd2 0x222a01bc01f10ca 0x208409d8dbd034a) (w 0x259c6de851280e3 0x1c442b8c290cd2 0x36f42ef40719042 0x1c440d86910dee))) (q (q (w 0x21e201bc01f006e 0xc1c33381c50262 0x3cc0718873061e 0x1a445b487c10dee) (w 0x210c4308809124a 0xc00f8037103a 0x2c045e6849c803f 0x29b201bce330372)) (q (w 0x1014390803704d2 0x2f5c31c82f505d6 0x161c1cc890b0ff2 0x442038c5a317be) (w 0xc00f807117be 0x18e400f4071908e 0x2ef44c784b880fb 0x1c82046c5030a5a))))) (q (q (q (q (w 0x25dc55684a51be2 0x26341b8867881c7 0x221404680e300da 0x78c60e83990596) (w 0x23600185a917be 0x2212071c2cb0b1d 0x2343fc867100e2 0x1f4038801f0b22)) (q (w 0xe642528b14811b 0x1c843a684051b9e 0x1fe4442827514da 0x1c40468bdf1216) (w 0x8c42cb87f8811b 0x22146eb8023090e 0x8e42b84e50c8a 0x3ee07a8b7306ed))) (q (q (w 0x446448817f0106 0x8c0888db31ba9 0x4ac34887430dee 0xc04688570946) (w 0x211c0388821003e 0x299a011c01f0c7a 0x2c2a038c447098a 0x10943da408d899e)) (q (w 0x18e404680710152 0x1c6001801f0046 0xb644a280fb02f5 0x19a44b386910e86) (w 0x3ee11588828153 0x11043428cf7119d 0x1d2407d839f15aa 0x1c7c054808100f6)))) (q (q (q (w 0x1c442b86690e5e 0x8c00f88210c72 0x2ef433388908047 0x1c634887430dee) (w 0x2a7c25f8511126d 0x375c18087d11116 0x1c434886f7110a 0xc011882100fa)) (q (w 0x21c400f863d108e 0x8e2668768803f 0xd82038c7970d12 0x1ee2b78d310092) (w 0x1e9a03eca3f127e 0x209c40d8b930266 0x133403887d10eaa 0x19a4397896700fa))) (q (q (w 0x10a423785468153 0x12424e856f142a 0x47421440fb81c2 0x44607d83610356) (w 0x444252807108b1 0x205a08ec66912ce 0x47403e80a900e2 0x10ba038c66912ce)) (q (w 0x86440d87a70a46 0x1c5c1b08aa7014a 0x259c038885701ee 0x1c604d880d0cd2) (w 0xb0a054ccb305f1 0x2a436d87a71b7a 0x2e4c1b087f90356 0x1f4461087550de2))))))) (q (q (q (q (q (q (w 0x19a44b3807b099a 0x2a6038823b0136 0x47616182f90f4d 0x2943fc86db1b7a) (w 0x383c5538c250356 0x3dc3348a2912ce 0x203403880a910ae 0xeb44f840718136)) (q (w 0x1243aa8b650ade 0x1a2467080a981c2 0x1c401181338f2e 0x982011c7970d12) (w 0x18e43d381b30bca 0x8444a287f900ea 0x1c40548137902e 0x1d5409b413f8046))) (q (q (w 0x1c4011813f099a 0x1f0c631804c8047 0x251403a87a70bca 0xe9c40b882701ee) (w 0x2034038802310ae 0x6cc4fd40238136 0x1c4011863c827f 0x132c03e81108047)) (q (w 0x86470187a680e3 0x1c5c1b08aa7014a 0x259c038885701ee 0x1c672080230cd2) (w 0x1f62658dbd0221 0x1fe405282a70239 0x1b45538dbd0356 0x2cc438b8361184a)))) (q (q (q (w 0x259c03e885701ee 0x203403880230cd2 0x1f631e80718136 0x132c0548133026d) (w 0x2a603e80710046 0x199406684db1acd 0x132414d411188da 0x3dc3cb8689055e)) (q (w 0xb0a08ecbdf10ae 0x2943d381b3054e 0x1fe431c811d102e 0x3dc598806d0222) (w 0x19a44b380a910ae 0x203403e80710046 0x11443840238136 0x3842011c02300e3))) (q (q (w 0xd457d407d835a 0x300c5a8817b0446 0x1362054c0f301da 0x2cfc1d18111919e) (w 0x1b4334896702f6 0xd7425280e111b2 0x47601180f710ae 0x2c099cbdf17a1)) (q (w 0x236408e801d1466 0x8c07080f710ae 0x11142528110823b 0x33843e1411186ba) (w 0x258c5ed84a5009a 0x383c3cb86890356 0x12b42ea41379c2a 0x4dc42b8a2909b2))))) (q (q (q (q (w 0x1b470a811110ae 0x47401189451452 0x1b422285dc826f 0x8c1ae84a5128a) (w 0x91405087c282cf 0xf244ea82af038e 0x2514344806d10e2 0x28642b801d0f2e)) (q (w 0xf241578019119d 0x8c050855d003a 0x6608e813702ce 0x25140398e5910e1) (w 0x643fc811d0046 0x23bc3e14019808a 0x2364269806d0fc6 0x3dc073885706ba))) (q (q (w 0x338440d40a181c2 0x1b408885490656 0x2844a28a2906c2 0x8c1fe857b0136) (w 0x1e5c344866912ce 0x13145b740a18032 0x330c1e4413786ba 0x152420e80550ff2)) (q (w 0x6408e80a1003a 0x6600c805b0046 0x3902050c1b113c9 0x47631e80198032) (w 0x1ec40e38b351389 0x258c3e584b5048a 0x1e5c51486891c1e 0x2da44358ccb10c2)))) (q (q (q (w 0x215c07b811d0046 0xc8c41341679c82 0x4c122416f82ce 0x1f0c6318a011192) (w 0x1a240198b4f12c6 0x20743cb89451452 0x59c413881b02de 0x64011885701ee)) (q (w 0x2182009c11d1c82 0x1f4403684cd0f82 0xd7407080e711b2 0x28a403681108067) (w 0x39040228033128a 0xce011811d0026 0xd74252874f01b1 0x206c01180190026))) (q (q (w 0x2cfa00cc033023a 0x207422283a300da 0xcc33489670032 0x4e011811d0026) (w 0x39aa00cc30d0f95 0x12bc00c813b061a 0x383c2a484d9119e 0x8c42b80f71452)) (q (w 0x6608e80131c82 0x4c1ae84cb00b5 0x135a009c0230032 0xbdc42640198362) (w 0x3ec26687548047 0x1160d581548067 0x4c06cc3b310e1 0x279425287b081f7)))))) (q (q (q (q (q (w 0x60414d81c70b1e 0x215c3cb868917be 0x26c009880d02ae 0x3f2088c82101f6) (w 0x16b420b411d9b22 0x258c7094155861a 0x2d2a0b3c6c50f5e 0x215c07b84a51ae6)) (q (w 0x1bb20b7c80d02ae 0x6040b7856f0a06 0x26c406815710ae 0x1f0c4b187dc82df) (w 0x5fe3d3818b030a 0x5fc088816f02cd 0x44600980fb083a 0xf520b7c30d0975))) (q (q (w 0x5fe0ab88570136 0xfa44f741978026 0x1e441cd83a1139e 0xec334872f0ec2) (w 0xec18684768077 0xd94334871f1656 0x208c6fe881d0fe2 0x203407b8197102e)) (q (w 0x4c0ab88570136 0x1f421a403b8222 0x11dc0c987f10f4e 0x55c0bf881d104e) (w 0x4c1bc81550026 0x1f0a01dc03b0ff2 0x4fc2f284a5009a 0x26c406815710ae)))) (q (q (q (w 0x16441cc8b7c80fb 0x94c2ec8aad038e 0xec03e819383a6 0x65c6fe8823102e) (w 0x19a438f86910ec6 0x44400986bb0daa 0x4d425485b8834b 0x1c7c0d2881b064e)) (q (w 0x203407b83650cd2 0x4c0ab88570136 0x209c0888dfd102e 0x35542d741a5832e) (w 0x64c41141b9827e 0x380c0dc8e0e8327 0x1d8c38f86d50326 0xd9434886690d76))) (q (q (w 0x65c40b8dfd034a 0x26c40680f70302 0x444009815710ae 0x286c21941118076) (w 0x1f0c2f987dc8327 0x6960c0818b030a 0x60403e81b9104d 0x140c7078b6c80fb)) (q (w 0x206c252856f085e 0x6943d3807d0a5e 0xec08887f9032e 0x26c40680f70302) (w 0xee009815710ae 0x1f0c0c5842d0f4d 0xe8428b407d8032 0x32fc40b8b7b1052))))) (q (q (q (q (w 0xefc20d84270ade 0x15ec19380fd094a 0x26c40680f70302 0x3ec03e881b087a) (w 0x55c42b81970076 0x1cc72c403b8026 0x203407b8e2314e6 0x18f43fc815710ae)) (q (w 0x3ec04d803b0026 0x62e01d863c8223 0x3dc7118bc3108d 0x55c42b866912ce) (w 0x383c5e18902832f 0x4440c581968373 0x26c009880d0ff2 0x62e0c081fa8223))) (q (q (w 0x1b415382c31c2d 0x6042f98e0f14e6 0xec6de863d01ee 0x4c406815710ae) (w 0xb5c73341d38136 0x71c0e289d504ce 0x4ec5398cfd00da 0xa24147818b0d8a)) (q (w 0x3dc0c080450db6 0x1e5c344803b0c7a 0x20340ab885701f6 0xb0a022c09b0026) (w 0x12ec5398d130b62 0x36f40e980451c1e 0x3dc0c081110c7a 0x55c42b809b101a)))) (q (q (q (w 0x4e410803b0026 0xb9201dc37902a9 0x233a022c59719c6 0xc9436840fb897a) (w 0x71c171411183a2 0x1e5c344826502ab 0xe41108d8883a7 0x3cc0ba86d112ae)) (q (w 0xec401541e381da 0x57c20a893b093e 0x215c20e84cd0ade 0x1c407b87550092) (w 0x3ac5f8415f81c2 0x34f44608e150f96 0x282075ca2916d2 0x3dc3aa8857099a))) (q (q (w 0x2fd406e40a180e2 0x31b421983cf078a 0x17942668103142a 0x3dc3aa804910ae) (w 0x20fa06ec0e100e2 0x2124422884d0046 0x129409f87a683d7 0x207c40b8c1f0812)) (q (w 0x203442b80f700e2 0x26c0ab86690e3e 0x23d440b413f8026 0x1e9a0fdc81f1036) (w 0x10e453b41a5834a 0xef4281821b145e 0x39e40c9813b07fe 0x60450b86c503d6)))))))) (q (q (q (q (q (w 0x259c0ab885701ee 0x1ddc33487370e5e 0x1dc3d341938d22 0x2e6203bc81f102e) (w 0x82e23c8a290252 0x7420e815f081e 0x6ac294856f1276 0xa9c2a0421b80e2)) (q (w 0x37410c863c843f 0x26c406821b0443 0xabc31e421b9042 0x740af83c90463) (w 0x8ce410809b101a 0x88611982211041 0xa3c08d89a3043d 0x1f6c480806d0f4a))) (q (q (w 0x86c11982211006 0x4c33489671042 0x33ca08dc0710136 0x24ec36d84790316) (w 0x103c49a84dd0976 0x62e0c0841d13ca 0x62c09f83a70c79 0x46c0ab8857101a)) (q (w 0x138a08dc09b00e2 0x286c20e8a170416 0x15245ed83a30142 0x20340d585291246) (w 0x62e00e809b00e2 0x156038841d00a9 0x26c02a80a11019 0x15608d87f90316)))) (q (q (q (w 0x103c26e841d1cfd 0x1c402a818113ca 0x1141188dfc80ab 0x1aec37480dd128a) (w 0x46c3fc80130136 0x11604d880d00aa 0x11409f817f0c79 0x1c420d804580aa)) (q (w 0x7a40bf807c80ab 0x139440687550c7a 0x1c402280190136 0xa443fa407d80aa) (w 0x1d54643817a8143 0x2843fc8665019a 0x6415086390826 0x1543348967008a))) (q (q (w 0x28603e80710136 0x28a45f180a51c09 0x200a06ec66912ce 0x37402487ff1346) (w 0x19a44b380a10366 0x1f4038809b00aa 0xa8431c841280ab 0x1f402a81810976)) (q (w 0x11603880450032 0x207c4118bf1104d 0x26040028b8680ab 0xb8a03ec09b175a) (w 0x1f43fc80731536 0x59c09d8a7300da 0xe6402a80eb083a 0x215c35d87610dd2))))) (q (q (q (q (w 0x2f6c1d18755094a 0x20340d5854912c6 0x4c02280710136 0x1d5407b802c80fb) (w 0x28620e8070805b 0x26c406815f1451 0x37603e80451c1e 0x1f406e80a11c2d)) (q (w 0x1294075805480fb 0x380c2178857100a 0x26c0228cb31a42 0x215a02ac01300e2) (w 0x20343aa80f70206 0x37603881ab0136 0x5e417c84fb154d 0x1f4022805501ba))) (q (q (w 0x21ea02ac66912ce 0x10bc0f584a5183e 0x1ddc03e8d211c06 0x215c07b80130d22) (w 0x26c406805502ae 0x1dc3fc40dd80e2 0x215c0098823034a 0x444460407782ae)) (q (w 0x1ba43fc816d019a 0x2a8c0c940eb8d76 0x1dc07586db138e 0x55c42b80f701ba) (w 0x26c40681ab00aa 0x1f4009804500e2 0x31f41a5885680ab 0x1c4514875501ee)))) (q (w 0x203402280551c1e 0x257448840778136 0x28541848c6d0a8e 0x1d54016803f00f6) (w 0x1c43348a2912ce 0x11402a8e0f00fa 0xfe04d880d00ee 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16644571322),(7,1013396232183488536),(9,15503728826),(10,4169401059855294529563),(12,1085491219952836761),(14,14698537099),(15,67707446821770997436784672),(17,9150512885652033036366),(20,136903090692231),(21,547233880043450850055872970886),(22,123709621198871),(24,279801652919526560217677692945),(25,76170628652457736523931671),(27,5111783787106089062127956420378739),(29,1121519465471008801),(31,1080970025924558880),(32,1288072927828508679),(33,47834259308599),(34,14698422458),(36,1013416029835419671),(37,117659958247438),(38,4464630028179209642009),(41,117659958247450),(42,131954348867741),(43,1121523313090617486),(44,76473745654660274002067534),(45,16711942337),(48,571990564692568890774989701235),(50,8855301948774091194415),(52,435806883542358030672054009992),(53,11437499269896189689875),(55,8043645142454151413774),(56,1835201),(61,5801326286161019994476995313852448),(62,131955288449210),(65,1585335794821341216),(67,1855621589304303648),(68,1441214007527940128),(69,1042420474522404676952757035030),(70,9298280541962410467443),(71,138542827659296),(72,15054128484547243016217),(76,100616522227758),(77,1581239),(79,1080969475363307552),(80,13893116049),(81,9298275985029891776528),(82,1288072926284922897),(84,708136461265514961799219462167),(85,4422102624257213091369524367876211),(91,8892366527523834789912),(92,1085468127255666827),(94,391848905669009440),(96,56826413423925238221193367),(97,8486322022506594091054),(101,100953792304865741613162560),(102,113259361722383),(103,1067455378080710702),(104,13872514559911175979096),(106,4462657536921223530864991035064458),(107,792727004046802990),(108,1835041),(109,1085468127255675049),(111,296761785104262134830914751935056557793395),(113,571996610391704227035112325235),(120,7504776310391119793763775733227530),(125,66526963638304),(126,47834259308566),(127,132503030603822),(128,932347389729103918),(130,50184320121860138040179832348880232454),(134,837760799686606894),(135,117659959230615),(137,1441290432110084128),(138,1013423728498024481),(139,8486470650642897944723),(140,50029926727699),(142,981847946524409878),(144,136354474942496),(145,3210102802481504583694),(147,37783396267782815871025167),(151,708163969013821061041228300335),(152,139104395567159),(153,127003190681715),(155,9187518998432672448654),(158,3763581697431596916742),(160,1139547611030298790),(164,56826829551951518652948248394123624463),(168,3394610782210772672534),(170,170435509936150),(171,1761313),(172,7637789816661558247470),(174,9335174030109829619916),(176,554663031141388825653586690108),(177,131954281152545),(178,170978420588576),(183,1121502420557496353),(187,571994192540046983378253504626),(189,157232310468622),(190,157232310435854),(196,1044962119425319027),(199,846782120068754462747490697230),(203,8043708190099887218721),(204,9187559539076595622088),(205,50029926785038),(206,1085480772779491361),(207,235847391854606),(211,9187514493733734596722),(212,34155069282443335357956118),(215,123709823328401),(220,5801308950768048768642700244426774),(222,222104838832168),(223,8892366574258851537069),(224,623997044287575771271648575603),(229,31131758528153741401669642),(233,792729751214546966),(234,8597218666330316988586),(235,6287799533524680755291466756358183),(236,109414292512815),(237,100616656707630),(239,963884132261617799),(240,8892172917275247042606),(241,3800290518202279223319),(243,2398342459554388983822),(246,9187564043225575891120),(248,16175079629),(250,4464630036425815547983),(251,1040432122323795994),(252,189339823388933407964744253577853058537847910276792346),(253,6937153602761000625204830342168598),(256,1040455770481967273),(258,571983612962863345390659698720),(260,623997044287575774020696080499),(262,1396163716932059174),(264,68010010381118367158501398),(265,644050484063371290),(267,131945757794336),(268,63225878470678),(270,1085462629361762350),(274,571983613147718156169251127322),(276,123158188490785),(277,68723839295520),(282,8855301950424768381072),(286,43433863675930),(287,75264155630656302175117358),(288,856730677555863171585989828686),(291,15053047625036465766440),(294,235851754471456),(295,26391433527334),(300,58337570675922776699854991),(303,6937198172229634782358807857717270),(305,614087780763884681166529503258),(310,1085473625619161248),(312,981868287690989591),(315,508963386433069073),(322,97318390079534),(326,9187564043225642967215),(330,7121289988149154619537),(331,86445280354767020660883478),(336,1121528813467689120),(341,1040455772025577518),(344,871584749913088770774127009824),(347,14631010331),(348,511837851423381643668484300676749035143200),(352,100617327632498),(354,819754100241612915),(355,123708951232545),(359,7896138809287613046923),(380,8043708236829399711766),(381,981848498159411250),(393,123157450194977),(394,136352328237208),(396,136351657074840),(400,292766415063351318),(403,517963990832963606),(417,103372345069028722682322966),(418,106114751733806),(419,623989487689375270816709279792),(420,1121523314097201198),(421,76170628638934840800125073),(425,9298194926832661831741),(426,37478951172067865624117276),(430,127008090284239),(432,10552519497145680920598),(435,1532018),(437,1121523315238363340),(438,932341891634405515),(439,972895731106570383),(441,98967791911054),(442,623997044324473749823011897524),(445,436899745752391729),(447,175926223011872),(448,1441187618913386528),(449,175926222913568),(450,968389382498607239),(452,65893541556454353273544768),(466,932347939015188526),(468,623994624923087333194286334091),(469,1044962120432017454),(477,569518312424582741825109966982),(481,981890284365807643),(483,1121528813870309583),(486,1121523315909517519),(488,16108036313),(492,123323420671536547729367072),(493,132506252214305),(494,9187491979034602627275),(495,127008425828559),(497,1288108661419540502),(502,175933739245600),(503,121510666264714),(504,76171514199764864320528555),(506,15237983500606403510289),(509,66498779238556251163148428),(511,104584702257691367991533587),(513,7969961764346053001242),(515,114852565094406982325723196),(516,1504258906229694481),(524,15975668589031088979990),(541,4362559517),(550,117112149532786),(553,968387731620257906),(554,995415378779332723),(555,65894464010804413272228039),(558,981902380672106611),(559,8486322025807343861928),(561,157785220759599),(563,1008919579114192929),(564,981904030141407347),(565,5755947167478973161532),(569,53175245827218287413376583166511398918),(580,113809185431598),(581,1585390220311461920),(583,1540278906820018198),(584,1288079526508888075),(585,9150666051479267237934),(601,12323460989013405065230),(605,85772108693537),(608,846820508149536170096974290966),(624,136903761952921),(631,86446682532540587306393626),(632,846820508149126327687409426454),(633,1558295504352788506),(646,563013732679770189),(659,37783396492984790827851801),(661,138553095626784),(662,121510733349021),(664,106390084357094681826557981),(665,1121528813467205789),(666,869293695874343065),(667,9150666051479267893455),(669,139103053611165),(671,105563586494497),(673,1135030266232520860),(674,106394770294026689950515216),(676,1121520016166494365),(680,981902925864427635),(682,623997044324473768516387455091),(685,1121528813870080169),(687,1035933474257379361),(688,5132066196709777698117437411999896),(690,193520556802080),(691,123155772538913),(692,569514684466392648589430013998),(698,7583834129),(703,100955858448327420265365521),(704,981890282352754721),(706,1134986279256711183),(709,138553499271200),(710,391843406701395982),(714,14563614824),(715,43433863675926),(716,76171514199764864320585902),(717,1040432130981806222),(719,569518312461471699435135221875),(723,69823509827029160740732951),(732,100948663637102303597707278),(733,1035947775424585742),(734,4132561606655254822952),(740,14362787863),(741,869297544232173725),(746,67707889642668919229775894),(748,202317723664432),(750,15033106464),(753,1085487369849356321),(754,123709756219537),(763,9298280541963484373107),(765,1085473625619013777),(770,571983611118188938019704520736),(773,76171514199764863649734771),(778,132503030833198),(780,1135043461982355571),(781,6369444173129997105282663248683041),(782,9298262513267900473459),(783,846820507706404471567714803734),(784,79724190720046),(786,1693419988130267224),(787,206716307144808),(788,206716307144792),(789,8597025012095827361942),(792,9298276029017134923869),(798,1794162),(799,1441214007528095791),(801,138553096355955),(804,842269899086766219),(805,69521278381153046150889587),(806,105561236832288),(812,104576695600647841765367834),(815,424),(816,1013416031178588305),(820,428),(822,1288055334098911249),(823,83572547919905),(825,53332220059680),(827,8486466158039661658246),(829,9335174029561080512725),(830,218254266155014),(831,213308745809960),(833,222652312666118),(834,224851335921670),(836,3449143),(837,508963936859979808),(839,3547451),(840,413),(843,175926222913565),(851,2398346971950310670350),(852,170435510198327),(853,3383583),(859,2515298594621494354355273763029041),(860,56826413423925238221193362),(861,432),(864,106115557187752),(865,3186983),(866,981868291314892833),(867,3186987),(871,132504037228577),(874,3547439),(876,3186995),(878,12765664863547799822362),(880,3383607),(882,6510092348),(884,3547447),(887,7932937721842857205875),(890,1441290432109043760),(893,8043748803868984664179),(894,1013430327178403985),(896,3547457),(900,3318099),(904,76171182054764001603829825),(906,13651725588179337232434),(907,1288077325875019802),(910,3481935),(911,3514703),(913,75264192533143952200892568),(916,34760011924706101771681818),(918,1139547611097522401),(919,3514711),(922,3394610782210772647950),(923,3514715),(938,10200997911),(940,3481959),(947,869288196302815278),(951,3449203),(952,1400667316559282190),(954,68725987041312),(956,8486434621845811880075),(962,105563317993505),(964,5050916748232006472816148891484312),(965,123155504037921),(966,837766299258241070),(967,75264487744117670493724786),(971,420),(974,8486326530506415587471),(978,927841588460568591),(992,50031738748942),(1002,1035946675981140174),(1003,136355549855849),(1009,981884784526180375),(1021,846825948315760485068392259672),(1022,8892339555959286399009),(1026,117659959230487),(1036,1117019166458962054),(1042,76171514199764863515476083),(1052,864793938631483456),(1061,175934745739296),(1064,972895731307700371),(1066,708171223601909577270332014624),(1069,123155772473377),(1070,1116976278525190177),(1076,1013423726081351713),(1097,1080969468047646752),(1100,1810649),(1105,1859771),(1107,35738154827808),(1112,292760366205812750),(1113,3449209),(1117,544999333096521760),(1118,193520556769312),(1120,1035947773545725979),(1122,4464580488031405129753),(1125,15033958433),(1126,53332488683552),(1129,136355549880488),(1130,9150666051479267770566),(1135,14228775057),(1136,3547423),(1137,11142297321521979711530),(1138,1441214007527989280),(1143,1288079525166710798),(1144,8855477611153751400601),(1146,103367400792108542871592982),(1148,66497856833785376934101137),(1149,35737282281489),(1150,105558418440239),(1152,1288061931168702478),(1154,1288082823433101326),(1156,9150404784419448447030),(1159,9298086840439994327101),(1161,1040432131183132718),(1162,842267148361449518),(1163,1008926176184057889),(1164,3514721),(1167,72543592907666668718784627),(1168,12885295136),(1171,3357699280767509741582),(1172,102814874558598),(1175,10469515297),(1176,4612208486017445404701),(1179,562985691509030944),(1181,15101231311),(1184,12953419929),(1185,4362567712),(1186,2147663886),(1187,3481903),(1193,37783396492986990186405910),(1195,463901001410535438),(1197,819740904289173527),(1198,1139516820342284448),(1200,9150593984536427307062),(1201,123708950945945),(1202,3416445),(1203,3514655),(1205,29319845722916825407553568),(1206,117657945956491),(1207,103915594293390),(1208,1139547610023469201),(1209,842273747645841542),(1213,3416411),(1215,355822855616938001),(1216,981898531509198990),(1218,1504258906229694478),(1220,968374537145081902),(1223,1135012671697158205),(1224,138548934615101),(1225,13208413754460270542886),(1227,1008926173768187931),(1229,13824811023),(1232,9150454358654194024600),(1235,9298280537014675341427),(1236,113811735674913),(1237,1540297598853333017),(1238,1135030266030686301),(1240,1441187618040840209),(1241,1139547610359275727),(1242,6494024117452704669832),(1243,1135039612819210412),(1245,76171477306276163790143656),(1246,9187564042676491444338),(1247,69823509831548701609443443),(1249,1135011022429847708),(1257,13651153631026661179442),(1259,132505379922124),(1261,96218677321870),(1263,96768432914478),(1264,3691397142),(1268,8486470663288824971407),(1270,123158188458017),(1273,118211594215559),(1275,58030837683970552075911182),(1276,8523238035801190350995),(1278,136904298930380),(1281,13872514559911175839769),(1282,9187577558973267247304),(1283,8486326530506415587462),(1285,106115020226720),(1290,123709555318944),(1294,9335151509361906786461),(1295,5050894457754516731096352951566487),(1296,136905573990569),(1299,1288077324331466777),(1300,2147696662),(1301,842268247806033966),(1302,68727597850712),(1306,1121520016703504534),(1307,247725469443735566),(1308,1441220604597633053),(1309,93469629595694),(1311,8523377665534265466995),(1312,16175079636),(1315,1085494518957400233),(1318,12886179873),(1319,1040449725517127830),(1320,170430141227058),(1321,138555176853619),(1325,8486466127797655748697),(1326,119861197480051),(1329,1842040971433844776),(1330,9187519000082476769395),(1332,75264635363109005894017224),(1334,238048629882912),(1337,1745010702),(1338,1121530463808970968),(1341,75264118786712700272099528),(1342,4462635249165255837419295248351370),(1343,1288072926284955665),(1344,1135012669683630113),(1347,26297235985448724523532298),(1349,86447346507247450219020379),(1351,8486466158037782855851),(1352,66524815949856),(1353,9187460451637516640371),(1355,1288079523153321998),(1356,238050106335270),(1360,1135039612752101545),(1361,16711688364),(1363,981897980947316763),(1364,1040455773166362759),(1366,183623744012302),(1371,76171477306276164662591656),(1372,1085473625619144864),(1373,30830486416546749686562822),(1374,75264524642109967228846280),(1376,1558314196654506013),(1377,111230326070596811302109232),(1378,544757697290793403921059741836),(1381,8892371099301170503857),(1382,972895730300936330),(1383,9187564043226314301583),(1388,837748700830187535),(1390,127008761258150),(1391,1040450275608289415),(1395,6863013053119621095596),(1396,1117015860943790113),(1397,932341341542989970),(1404,436899745752383520),(1407,8560329705972183711912),(1408,136903762043084),(1409,1121523315976560841),(1410,63779392602162),(1413,9298280541962477576307),(1415,9298276019114752237646),(1417,11806479192865622065184),(1419,35737282199569),(1420,842273746773524627),(1421,108208048433055081739894822),(1426,1044962122311327951),(1430,7932924208295196278922),(1431,14020088512500852293692),(1432,1288077325875019790),(1433,69823804979453883109982376),(1436,16174973135),(1439,10552519497145680920590),(1440,968387731620216967),(1441,981904029939548275),(1442,9187519004480523329683),(1443,1040449725315375251),(1446,968382784086392978),(1451,1121528813870399686),(1459,106394770402113081544810528),(1462,517964540790104090),(1464,103916399558813),(1466,11806479223652350337056),(1467,1747432393037717551),(1468,222657211752454),(1469,123709890822301),(1471,1819489987075645487),(1472,9187564043226314449110),(1473,932356186829086859),(1480,869293696008650897),(1483,62126769430560),(1486,10403111055),(1487,113811198722191),(1488,5608458752491461664792),(1490,98416425255046),(1493,569518312498405754068088193139),(1494,981898531508961418),(1497,7505115550092362133623752429551632),(1499,1040455773166624934),(1500,10552519497144875737120),(1501,69823804979453883109982342),(1504,72543814313632103021019278),(1505,1288072927291588630),(1506,1396179110363324454),(1509,132506251927705),(1510,1135041810433212531),(1512,127008760782983),(1515,1121528813870399654),(1517,1013428677307007133),(1519,1859699),(1520,123158188392481),(1522,1080966175620202523),(1524,1139534415279685789),(1526,927847080649941007),(1527,164378196393990),(1532,136352328212647),(1533,8523413693231168536710),(1534,11745444009),(1537,517946396431958042),(1538,16711516313),(1540,102815948431406),(1541,136901479989416),(1544,127558852501670),(1548,1288077326143430681),(1551,463919145969901590),(1552,65894058065325254806978592),(1553,927844335696650318),(1557,76170628652458287555674268),(1561,842269348727054478),(1562,103916399616169),(1564,9298172442926029996188),(1567,1040455770549117063),(1568,15101231249),(1569,96767157788718),(1570,72844680538322124993282214),(1571,132503232192558),(1572,1121528813870391410),(1577,950359589014364275),(1582,1103501769634365555),(1583,1121523315976298665),(1587,7600878292671192629274),(1592,7932924208295196156042),(1598,139103321661585),(1599,132506251026447),(1600,128104447197230),(1612,1040455772629418127),(1613,132504104607790),(1615,12765664862997775466522),(1616,9150666051479267508390),(1617,9187564043773855203488),(1618,1044962119693811886),(1619,1040445325121503367),(1620,132503030800430),(1622,62126769307665),(1624,113259563843727),(1625,123709487816849),(1626,11878801440),(1627,7600851288121161212048),(1628,1085481320455569560),(1630,1044962122311065646),(1631,1139543211977146528),(1635,842273747646120104),(1637,66526963752992),(1640,120408201593003),(1644,1117024664487215270),(1645,103367622207080622914215958),(1646,1040437628540108969),(1647,8080516174183870578843),(1649,8486430115490425069607),(1655,8486186851289478258711),(1657,544755279439118145865691332752),(1658,11544101013),(1661,869298094256513184),(1662,170430141227046),(1663,4362469408),(1665,963872585039691799),(1667,1693422187489157224),(1669,1008919572671488015),(1670,9150593986729276547159),(1673,869298093920878737),(1674,563016481593196636),(1675,8523413676186657964167),(1676,93469830922286),(1680,123705595469969),(1681,74962256293718159898493070),(1684,213858971246598),(1685,138548934844507),(1686,10551929466763308433433),(1687,14563614836),(1689,792729753094307879),(1690,103371201177185291808202822),(1691,213858702778378),(1692,1116998271174115361),(1693,12013895848),(1694,1080983769819512859),(1698,1121528813467697312),(1708,1085494515534741673),(1715,1121520015696437393),(1717,105562780868657),(1719,1288129554824822810),(1722,19646963250823611354791942),(1723,96768164479022),(1724,12214525975),(1725,792727003308638254),(1726,96768433111086),(1729,1121528813870096557),(1730,932341341542989959),(1735,106114953125934),(1736,119854485659731),(1739,83568722632727),(1740,1040432130646196270),(1741,3506368),(1746,1080943082922696719),(1750,1008927826391924880),(1751,1080983767806246939),(1755,127005875298350),(1758,2072690),(1763,14361747479),(1766,10469728283),(1768,37782510950181813489213480),(1770,1441214007528095776),(1775,8154420235271450837128),(1776,111829881506892948957519927),(1777,1135039612819316912),(1780,64987511238522682488291475),(1788,869298093987930257),(1789,86447494243346117275418638),(1790,927843781712404495),(1793,136904298438801),(1798,869297544030847121),(1799,119859250954267),(1803,10470162465),(1804,2072666),(1811,10201260055),(1812,708163969235181989925675720736),(1816,529901812135089093925043077267),(1822,8117414155483744403483),(1823,1499200),(1826,12766061192959392145467),(1828,1085494518219399318),(1829,1288147151373213722),(1831,846825948315481241548315213846),(1838,1135039612752240809)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2522541 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x203403880491451 0x383c04d803f00ef 0x34ca01fc04500aa 0xa3c4e182e3045e) (w 0x65c6fe40dd9a26 0x1ba40c080dd0ff2 0x3dc539806d0d76 0x20340ab8e0f10ae)) (q (w 0x26d403440dd8136 0xb5418b820313b6 0x1fe4689828f12ba 0x3744b88c7d0372) (w 0x19a44b3818100fa 0x215c07b8a7300da 0x55c02280551c1e 0x1c404d803f101a))) (q (q (w 0xfe02a803f1c2e 0x30844a282f915b1 0x23040c78aa680ab 0x1a60ab885702e2) (w 0x3343fc829103a5 0x1a4539806d00fb 0x19a439780550d8a 0x2f2c3aa842d0836)) (q (w 0x1c404d8013101a 0x1c2009c03f008a 0x1a601f8055885a 0x377c015801b0935) (w 0x109c65f8c2b08de 0x1d5442b896700f6 0x319c33480e1005a 0x4c707809b1452)))) (q (q (q (w 0x1c4022803f0836 0x6e04d880d00d2 0x29cc036842d00f9 0x55c42b880d01ee) (w 0x1c404d841b0036 0x1140098e0f007e 0x383c04d80768037 0x6c0c080450026)) (q (w 0x6e09e8de08027 0xac431884ad1179 0xc2c2d18ca28057 0xfe25a804c805b) (w 0x1fe2022c28f0ff1 0x7943fc404d812a 0x1de10a87f880d3 0x1fe203dc25d0ff1))) (q (q (w 0x24c3fc407d84b6 0x2560ee87f88127 0x1fe206ec28b0ff1 0xa0c3fc40eb84ae) (w 0x4464b787f88207 0x2eea08dc243140d 0x30cc3fc413d8486 0x57e5fe87f8827f)) (q (w 0x1fe20b3c2590ff1 0x2e7c3fc416d986a 0x5fe1218afe82f3 0x1fe20c5cc710ff1) (w 0x36143fc418f99be 0x45e12181168327 0x1fe20cbcb830ff1 0x2e43fc40db81b6))))) (q (q (q (q (w 0x69612185988173 0x1fe20dccc5f0ff1 0x2cb43fc41d39552 0x7560ea87f883bb) (w 0x33420f2c243151d 0x90c3ce41e98486 0x80e68b87f883d7 0x3292105c45f0ff1)) (q (w 0x35643fc42158486 0x87e65387f88437 0x1fe2110c2cf0ff1 0x31143fc422f95ce) (w 0x8ce32487f88463 0x1fe211ccaeb0ff1 0x90c59942018402 0x91661f87f88477))) (q (q (w 0x1fe2125c7790ff1 0x14d43fc425793f2 0x96e2d387f884b3 0x1fe212ecd230ff1) (w 0x6fc3fc4261851a 0x9961b687f8837f 0x1fe2133c3f10ff1 0x10643fc426d84da)) (q (w 0x9e61d487f884e7 0x1fe204fc243013d 0x8943fc424386e6 0x9ee66e87f8844b) (w 0x1fe20c4c1890ff1 0x15c3fc406180c2 0xa0665b87f880af 0x1fe2141c59b0ff1)))) (q (q (q (w 0x5dc3fc403b8076 0xa1e37787f882ef 0x1fe20fcc1f90ff1 0x55c42b4205840a) (w 0x6045f48a4c8513 0x2c0433d83968517 0x2bc5f7428d9526 0xd40088223041e)) (q (w 0x238c5e282df05c6 0x9d431f81d112ae 0x27f421187848023 0x2a2147c28b09be) (w 0xcec079867f1a52 0x1b9467f8321044e 0x1ea2054c6bb11c2 0x132c65982918afe))) (q (q (w 0xa6e52982088527 0x702153c4cb0ade 0xab651a8a6908e2 0xac641e8775105d) (w 0x1032159c0e704e5 0x332c41842c387a6 0xcec0eb42cb9076 0x250c67f8bc5067a)) (q (w 0x75e15786bb0dd2 0xb363ef8bcb0f89 0x3e607c81cf05c9 0x20c2091c43d0245) (w 0x4c41a42b18562 0xb660098002859f 0x1a4437b80890151 0x2084167888510e2)))))) (q (q (q (q (q (w 0x23e04782ce85e3 0xbc600988cb05e1 0x215c265867b1275 0xbc40098003017a) (w 0x35ac6908754817b 0x10ec67f81a90fd6 0x2f416741a9908e 0x23e410808f1042)) (q (w 0x23c41a81a91109 0x23e00982f11042 0xe009828f0005 0x1ed205ec013058d) (w 0x6a652681911c06 0xbc416c828f906a 0x23e009808f05e3 0xbde16c8013051d))) (q (q (w 0x1bdc442801110f5 0x1aec37486d50d22 0x44a008c2cf011e 0x23e34886f70026) (w 0x15ec16781d71041 0xf407841138022 0x1cdc6018219193e 0x1e5c3b782890cd2)) (q (w 0x3c64b187d0807b 0x44e089801305e1 0x44c0098893059d 0x219400d803c8433) (w 0x18e414487970ede 0x1aec37482af01f2 0x442bd88210512 0x1bd2008c2190226)))) (q (q (q (w 0x4434886f70026 0xb3c410861b1042 0x1aec374868f0432 0x15ba008cdbd0226) (w 0x44445401b8332 0x4616788210456 0x4600882f701b2 0xf60e382690f19)) (q (w 0x21c207cc6f707d9 0x2f140eb81cd0152 0xb3c41086bb0dd2 0x2f1401e8cfe8153) (w 0x4435d86e90262 0x2a60548dbc807b 0x73c19d824908e5 0x1bdc5e2894319fe))) (q (q (w 0x1ba447086d50d22 0x208405488350d76 0xb3a054cdbd0026 0x1eca01ec821007a) (w 0x20d44d881d1085a 0x440098bc5007a 0x1ba434886f70152 0xf66de88210d76)) (q (w 0x10844fe8c050ac1 0x4c054803d0b46 0xb64008813105ba 0xf400180d9007b) (w 0xf606c8003811e 0x4c526853305b1 0x4401e80030302 0x4653182468007))))) (q (q (q (q (w 0x7b43c4811f006d 0x9845c08a410996 0x17dc2aa8d450996 0xc406403d97be) (w 0x12243e087108153 0x237c0dd411380da 0xe5429d8063158a 0x2a4c14683010fd6)) (q (w 0x71408886390026 0xbfc17a87c100da 0x2a470c8943067e 0x47e41082cf05b2) (w 0x47c42b8e450ced 0xa441087c100da 0x19a439b80a91c32 0x24da08fc08f05b2))) (q (q (w 0x8ba098c88b1ad6 0x18f42c5419984ca 0x1faa08fc11f1b7a 0x142c0e280cf143a) (w 0x4ec39a81f9044a 0x36dc31782ff1c7e 0x15c03688210312 0x386442b843d05ea)) (q (w 0xb645ef8b03176e 0x15e08f80a91b6e 0xa0c086830112d9 0x36dc5ef8bb7019f) (w 0x1f4407486a68277 0x221444583411ad6 0x1b424488210602 0x2f7c5db88570276)))) (q (q (q (w 0x2a46db8e3f00ae 0x15e16c811f0026 0x4de1b58391026d 0x36dc31e8177019d) (w 0xb6402b811f0152 0x5f4355808682ef 0x5e4160891301c2 0x38fc410817700da)) (q (w 0x47c05480571b7a 0xcfc4a1405781b2 0x2a4c42881c0810f 0x44c037411f8996) (w 0x15a037c06d0026 0x114451a41139366 0xbac0644177820e 0x294c502847f05ce))) (q (q (w 0xf7427f84fd1276 0x43400581770cee 0x4040898643003a 0x44c16c410d80ae) (w 0x208409882ce8227 0x4342448113110a 0x436054801305b2 0xb64086878f1275)) (q (w 0xeec5d6411380ae 0x9a467f82ce82ef 0x40408981770332 0x43416c863d05ea) (w 0x114c00541138152 0x73e0498101039b 0x251459f89631a05 0x73c03786bb11c2))))))) (q (q (q (q (q (q (w 0x36f431e811300da 0xb1c02b80a9021a 0x9c2037c0570026 0xaaa086c17d11de) (w 0x2a45ef813b0816 0x33a089c06f05b2 0x9fc10240cf9b6e 0x38fc448886d0f7a)) (q (w 0x9fc12d86a68277 0x219c00587af0582 0x38fc09d86050682 0x33c03684890126) (w 0x44c31e8dbd1042 0x1bc02b82d9079a 0x15a037c0a90202 0xe5a02bc06f017a))) (q (q (w 0x1be0468b0110a2 0x14405ec21d1815 0x18e4080867702ee 0x10440ae405180ae) (w 0x21c2028c05700a2 0x4343558743117a 0x18e40ae84e110ae 0x1440368821094a)) (q (w 0xff402b801300b2 0x104405482d905fe 0x14602b841b00ae 0x20d43f5851915f1) (w 0x3544c788711116 0x13fc20f83010376 0x275c037867709f2 0x190c00e800b0026)))) (q (q (q (w 0x40402b82d900a2 0x16602b84110152 0xe4c0a2852d01a9 0x190c00e815880df) (w 0x1efa067c0a900a2 0x4ac0f340d59202 0x208400988350fd6 0x275c18081bb00de)) (q (w 0x33c208801d0026 0x190c02c806d0912 0x2a402b82d900a2 0x662028c0570836) (w 0x15c05c81c50c2a 0x1be0e6817680b3 0xb0459c844d034d 0xbd402c806f02f2))) (q (q (w 0x14416c80290c7a 0x90a028c0a900ae 0xbd41d580598816 0x1446db82d90b46) (w 0x232a028c0570152 0x1460288013058e 0x232a02bc2cf042e 0x45402b806f8026)) (q (w 0x15c05480131352 0x2e608a886880af 0x15c31c841f1771 0x23c028866912ce) (w 0xb3a02bc06f00a3 0x4c02880570172 0x12745d2818a80a3 0x15e6db828701c6))))) (q (q (q (q (w 0x144009801f1069 0x144423401f8152 0x2104011861e80df 0x97c52d84f08047) (w 0x8e7278023073e 0x132c25083c50771 0x20ac1498296811f 0x1c740288013102a)) (q (w 0x2e635d88e10cbe 0x32cc043c0870fd5 0x33c05287b4819f 0x238405c882100de) (w 0xa1c04780e10d76 0xb6400f80510152 0x1f7c25286fc811f 0x1f140748c19183e))) (q (q (w 0x205441580cb0bca 0xdfa05cc0510026 0x5240ad8639131e 0x17946818a29128a) (w 0x4c40b80310f4e 0x1aec380885700a2 0xc627286690e5e 0x1ed2043ce03010d)) (q (w 0x21c065c8470812 0x1c7442b80b90062 0x23c35d88e10cbe 0xc600f82d900a2) (w 0x21e70185e510a9 0x20cc0438cad0f65 0x238400f80130062 0xc616c808f0d76)))) (q (q (q (w 0x215c0fd83011a05 0x21e02886690e5e 0x289c28181af0f89 0x2e600983c30712) (w 0x263c19f8c7d0f7d 0x380c1b080e91286 0x1aec470801f0026 0x215c00f80b9019f)) (q (w 0xb6404786bb11c2 0x14406540b98062 0x21c05c865f0e3a 0xb6404788570152) (w 0x33c27740878062 0x21c419881f1182 0x215c35d88e10062 0xb640288013011e))) (q (q (w 0x21e31e8031910a 0x1bda047c78f1881 0x1ed413f8b1307ea 0x222c1678821108e) (w 0x144265808f1b7a 0x33a047c031003e 0x215c1678821010e 0x2082043c2d9011e)) (q (w 0xb3c6de80870262 0xc644280310026 0x7c7018013013e 0x24043ef408785b2) (w 0x144009881517da 0x259c0438065172e 0xc601880130cd2 0x8fc02b86210485)))))) (q (q (q (q (q (w 0x36f40a08bdf05ea 0x1440098e03131e 0x15e018801f1b6e 0x1440308cb50501) (w 0xc40548e3f1b6e 0x213c2c28dfa80c3 0x36f431e88210682 0x1bdc6ea805700c2)) (q (w 0x144334869112ce 0x15e16c80a91c7e 0x2f9431e8e0300c1 0x7c01881f71a7a) (w 0xc602b82d90152 0x22140188b97059d 0x34b404280d48063 0x4c465803080af))) (q (q (w 0x380c180853e80c3 0x203416c801300c2 0x1e12030c0030062 0x203416c80130602) (w 0xc603080030062 0x18616c83010151 0x23844158e030521 0x14432f871d0d76)) (q (w 0x19616c84cb0026 0x4ac53f842d0f51 0x7c01880650fbe 0x1aec470882b102a) (w 0x1ea2032c01300a2 0x306405287df1c06 0x2384032885701d2 0x205400f82d90d76)))) (q (q (q (w 0x14403087c51056 0x3842cf40658026 0x214414387a705f2 0x26f43ea857f088e) (w 0xc40288e031482 0x1c7435d88e10996 0x10b40da40878cbe 0xb6401880130542)) (q (w 0xcfc21687a0811f 0x23c707894314fe 0xc435d88e11042 0x194030806f010e) (w 0x19616c801f0152 0x23843da8e270149 0x1bc21688570d76 0x19400f80610062))) (q (q (w 0x4c47e806e80cb 0x84407084a10732 0x7c265806500a2 0x4c714408785b2) (w 0x380c5d0408f80a2 0x21402b8d2d13ee 0x4bc0378d9b12ce 0x4c6cd8967011e)) (q (w 0x7c02bc2d900a2 0x184043885700ca 0xc0c4880c80c3 0x25fa001c0310b46) (w 0xdd41cc805d1c7a 0x12643d481b50016 0x214423f82f5038a 0x29d417f860b085a))))) (q (q (q (q (w 0x132c56f8d451482 0x2a439683010bee 0x1444158031003e 0x17616c80610026) (w 0xc02e805710ad 0x18400f80a90602 0x118c3d5405785b2 0x3841cc8b1702fa)) (q (w 0x10b463f8a350932 0xc02884cb0c16 0xb64030801f0e5a 0x1cb441280570062) (w 0xc403082d900a2 0xb6400f8c49003e 0x232a001c03100c2 0x4c0c08a4d0a66))) (q (q (w 0xe16c80030062 0x1f1c3e588f50f9d 0x19a439784c08027 0xc618e8002803f) (w 0xa028c63b0005 0x1f5c68340578c82 0x1a443bb88891116 0x18615d800280bb)) (q (w 0xa032c2bd0005 0xd7c001406f86ae 0x23e0a78002810f 0xa04fc14d0005) (w 0x51c00140a58296 0x2e619a80028153 0xa065c35b0005 0xcdc00140cf8286)))) (q (q (q (w 0x38e018820e81ab 0xa074c0310569 0xcc4001410186ce 0x44e6048002821b) (w 0xa03bc0770005 0xccc001412b86b2 0x4c615f8002825f 0xa09dc32f0005)) (q (w 0xe94001414186c6 0x51641c80028287 0xa0a3cab90005 0x2c6400141498d82) (w 0x4fe09f80028297 0xa0a6cb4d0005 0x1ae400140c18182 0x5666088002829f))) (q (q (w 0xa0adc1670005 0x331c001415d82da 0x5b60c7800282cf 0xa0bcc03106a9) (w 0x24a400141899456 0x63e5b880028317 0xa0ccce0d0005 0x156c0014117822e)) (q (w 0x6be10a8002834f 0xa0ddc2310005 0x8cc00141cd9846 0x75e2fd8002839f) (w 0xa0f3c62b0005 0x77c00141ed8496 0x7860f0800283bf 0xa0fbc2570005)))))))) (q (q (q (q (q (q (q (w 0x6fc00141f9922a 0x7ee2e58002837f 0xa102c26d0005 0x228c001420f92e6) (w 0x84601886b68007 0x712018c03103c5 0x3b440641e39a32 0x8661c08834842b)) (q (w 0x8960ef804d1681 0x2384115c06d02f5 0x9a4425422f8d76 0x1bdc11780d70463) (w 0x326c4dd40d78d22 0x8ce01d8be0845f 0x27ca11fc0271759 0x35dc0138acd1686))) (q (q (w 0x172013c0070aa2 0x68c5b3424780a2 0x846108886c8347 0x92e40387751025) (w 0x26da12bc0510a55 0x21c212dc1bf03aa 0x95e06c805704ae 0x26240138ca902cd)) (q (w 0x352002c1e1000a 0x1dc11081e185aa 0x6240e2817702ce 0x97e01482ff0912) (w 0x302a0c4c4890311 0x1f8a132c2ff0226 0x19a44b3817d0336 0x9c6225893a84db)))) (q (q (q (w 0x363a13fc06d0335 0x106c12342818606 0x25c640428384ae 0x326c11781b3136e) (w 0x7f46bb422f840a 0x32c2143c9b71376 0x8c412b8287085a 0x44c0fc8247045e)) (q (w 0x1a4437b805100ee 0xb12117c2570506 0x1dc013423185a2 0x5f4136895a804f) (w 0x1b4136c66912ce 0x326c0d881ab050e 0x5342e4428d840a 0x310c036802102fa))) (q (q (w 0xa344908269050e 0x259c117800700ba 0x15c08980510cd2 0x57c105402184ae) (w 0xa1e0ad800a845f 0x28ea0c9c23f0325 0x7be4ef834503de 0x27a40e283031009)) (q (w 0x40c1a28045123e 0x5f4070822f02b6 0x19a44b381ef00da 0x14464d825a82b7) (w 0x96c134864c83df 0x222412381ef00a2 0x3172010c1010042 0x64c06140c5818a))))) (q (q (q (q (w 0x247c24e40c383da 0x123c1cc8bac8327 0x8fe1418100845f 0x2194259817116d9) (w 0x140c1448157108e 0x15c00f84a50ade 0xa240c0825701ee 0x19a438f8021101a)) (q (w 0x2945264021847e 0x860108100814b 0x2a8a0b8c2810975 0x3734514423f8226) (w 0x8fc01040498092 0x82c02682868503 0x53a026c1ed0186 0x56c00381c50256))) (q (q (w 0x7bc182830b009a 0x40401080570502 0x28a41868754809b 0x840268129101a) (w 0x3dc036822e809b 0x2194406843d0096 0x215c0f686690e5e 0x107453e81b482b7)) (q (w 0xe5423881f91bd2 0x82430b847f0c3a 0x2a4c1538a690382 0x4bc086815b0996) (w 0x13402881ed0226 0x7b612b802100ae 0x132c54980e10559 0x30c036804b128a)))) (q (q (q (w 0x8412b805103da 0x11c453441ed80ae 0x132c52e87d50c96 0x211c47a887a83df) (w 0x203407b820990ca 0x7bc42b86690e5e 0x15c12b802103da 0x3141b780c283db)) (q (w 0x132c5498a690172 0x7bc02940c382b6 0x95c0f681290186 0x95a061c0570042) (w 0x15a2062c0c30836 0x28842f081d5004e 0x2eac21684710c6a 0x9e2658b0b14f6))) (q (q (w 0x71415983070025 0x1c8a009cca901d6 0x32a42f081c5060e 0x35da0adc1bf04b6) (w 0x56c41a80130d52 0x1ba4334872f037e 0x203400f84a50d76 0x14c0ba806d009a)) (q (w 0x14401388570096 0x95c01080570186 0xa6a009c101018a 0x9e0c0856f00a2) (w 0x9c0df8aa307b5 0x12e12b80210026 0x27f4402840f003d 0x12c02b84a509be)))))) (q (q (q (q (q (w 0x55c14482570042 0x2db2009c1010026 0x250c41a401f9a56 0x26c025c3390043) (w 0x9c406980c8809b 0x77408381db0636 0x1dc12b89630136 0x14e009822503f2)) (q (w 0x1ec0be80e10295 0x7e4029817700da 0x259c02b8077025e 0x14e00982250cd2) (w 0x83c41a83ed0285 0x26c026805301aa 0x4c35d8701044a 0x76c67a80c8809b))) (q (q (w 0x5dc07081dd04e2 0x66c096806d1452 0x1dc09781f910ca 0x15c11282570226) (w 0x14e009804d0fd6 0x26c025c04b01a9 0x3164c888a68187 0x83c41a814304d2)) (q (w 0x13402880530186 0x13600982250136 0x162029c2650025 0x185c51a849905d6) (w 0x2a4c53481c118ba 0x14408084cb023e 0x37c26a801a80b3 0x6d400582f51872)))) (q (q (q (w 0x1b40be80e10602 0x259c028822502ee 0x3540c781010cd2 0x95c02c825f00a6) (w 0x26c02682ff00ae 0x8d40a1401b8026 0xbfc04d80d50036 0x95c02c825f00a6)) (q (w 0x6e009804d00ae 0x6c09882e70471 0x6e009804d00a6 0x95c00d81151351) (w 0x95c20d80130136 0x1fac65987b48037 0x95c4458a390aea 0x1aec3808157110a))) (q (q (w 0x4c028809b106a 0x8240b985ba809b 0x211c334872f0512 0x34e5d987ac80b3) (w 0x392a03ac0750b75 0xd3c1a881bd16f2 0x19a44b3888b1286 0x37e009809b106a)) (q (w 0x41e17780e104e5 0x9f406f80810b75 0xe0c009809b106a 0x20d435d870105e6) (w 0x2a040c0130136 0x2040e241158132 0x2194089810703b6 0x26c41a86bb108e))))) (q (q (q (q (w 0x144026810100b2 0x4c00d888500ae 0x3417e80de8103 0x2040b3820f03e6) (w 0x134080886500b2 0x6c089807700a2 0x167a006c0570026 0x9a46be809905da)) (q (w 0x55c061813119fe 0x13604d8101106a 0x63c4ef827f0fd5 0x41c45381db04d2) (w 0x5740e240598672 0x61c3f580870282 0x20d435d80d500b2 0xa140b340598136))) (q (q (w 0x264107408181ba 0x20604081cf1afa 0xa94423807501a6 0x144026886500b2) (w 0x3408087970ede 0x36009801b00ae 0x1efa026c3391285 0x136c26f879f1ace)) (q (w 0x9c0c681870322 0x13406a402784ae 0x33fc1348d7c809b 0x20d4013804d05ce) (w 0x26c00680530202 0x3ac4dd400d8026 0x1aea026c11303b6 0x7d442b4059820e)))) (q (q (q (w 0x2224423887b10ca 0x13402c820f000a 0x1dc0288057106a 0x34080809b07b6) (w 0x1600d801304ae 0xce44538269156d 0x1b42dd8846809b 0x26417689df0b3e)) (q (w 0x18409881bb188e 0x15c41a804d01aa 0x6c00280db00a2 0x34080809b07b6) (w 0x12a002c01304ae 0x4c12b809b07b6 0x6e006800500a6 0x14c00d82e70375))) (q (q (w 0x16009800d000a 0x8ac4ef400d8172 0x259c41a88a704d2 0x2e7409f401b8cd2) (w 0x264c1a9404b85de 0x2a40cb83991586 0x35ec134800b009e 0x4c11288850136)) (q (w 0x277a026c1c71112 0x4a40bd806d07da 0x19a44b3800d000a 0x26c41a86bb0e02) (w 0x454025404f8026 0x61c3f580cf0152 0x1404d8835009e 0x55c00d404b8026))))))) (q (q (q (q (q (q (w 0x8e4107804d0442 0x14094809b044a 0x1a443b18051001a 0x12c098865f0eb2) (w 0x26406b401b8026 0x7c42b404d8136 0x23c054859f10ca 0x28a4070804d041e)) (q (w 0x14098800d0252 0x4c028804b0036 0x364438a8262809b 0x6c0268289014a) (w 0x1e5c3b7804b054a 0x1409480130136 0x35ea00dc10100a2 0x12c0308131188e))) (q (q (w 0x14009800d0036 0x27c047800a801b 0x13c01388348037 0x40400680130136) (w 0x5ec03680bc804f 0xbfc094866912ce 0x3401383db00a6 0x4c04d8257000a)) (q (w 0x14dc0908856800b 0x3606c8bdf000a 0x34344b0843d0085 0x19a439788571a6a) (w 0x149c4a087d08027 0x2224432888b087a 0x44c0288057101a 0x2f7c002853710ae)))) (q (q (q (w 0x10e1bf8834804f 0x24c44a980f10fd5 0x10f4028888b0bfe 0x22246bc8865106a) (w 0x14dc42b802700ae 0x360068bdf000a 0x4341c580eb19b1 0x3408040278302)) (q (w 0x1424981f8801b 0x55412e404b97be 0x1aec374894500da 0x3dc0198856809b) (w 0x1c402b880d009a 0x9c002805117be 0x732013cbdf000a 0x16440368627155a))) (q (q (w 0x136002815904ba 0xb241088dd106f5 0xe640268095038a 0x19cc2528a3f11aa) (w 0x2f7c002808901f6 0x1aec38086690e3e 0x15c02886910eee 0x1a141ec404d9522)) (q (w 0x212444884910082 0x24644b3804d10ce 0x13602b80510cd2 0x13444a877510d5) (w 0xac12588571286 0x14402b82b110e2 0x3433489190226 0xae013804b014e))))) (q (q (q (q (w 0x21b40de84910d05 0x243c51c834d0082 0x89c6b58cb30fd6 0x22433489671522) (w 0x10635d8701106a 0x215c026c6a917f5 0x203401088890082 0xac442805100ae)) (q (w 0x1aec3748bdf000a 0x12c0538007001a 0x1344064021804e 0x1c01081570512) (w 0x2f7c35d86e90096 0x1e080800d000a 0x20d44a1818f125d 0xc19c82010292))) (q (q (w 0x1e002800701aa 0x3643281231019 0x1a010ca511011 0x68c4d64027825e) (w 0xe2c0d888710aca 0x1940e281030632 0x15c33489190462 0x14413d80070276)) (q (w 0x34ea015c027000a 0xac0c0838b0206 0x1c002827b0276 0x2fe4650402b804e) (w 0x2032020cbdf000a 0x104003404b841a 0x404013815f0056 0xf7c22a8e30800f)))) (q (q (q (w 0x104459c806707f6 0x44c002841f1972 0x5aa013c05700ee 0x6dc2188dad07ee) (w 0x222446287d08057 0x15b45668857101a 0x35dc0e385830056 0x7e401380551962)) (q (w 0x16442d282d7048a 0x5244db830305a2 0x39741028c9b038a 0x44c003800500a2) (w 0x2602013cbdf00ee 0xae1d78bb700f6 0x1066bb85831301 0x26dc020807b1931))) (q (q (w 0x32a4550404d8226 0x222c6958b2e809f 0xdfc37c896510ca 0x101c4454053906a) (w 0x1be44b2887110ca 0xc5202ac83506fe 0x15444440599796 0x1c0445982b880ab)) (q (w 0x12f42b2874d0e8e 0x21c443285091176 0x173c2bd85ff06a2 0x14402781c50592) (w 0x15444580050226 0x14402b8059106a 0x13e4448027000e 0x20d402ac99100a5)))))) (q (q (q (q (q (w 0x14402b804f00b3 0x21e2013c889004e 0xf6c06c404f9996 0x9c030c181040a) (w 0x63c0294027800e 0x86c0a488890672 0x143c0a84053800a 0x20f43ef882f028a)) (q (w 0x15c029406780ae 0x9c003805101aa 0x32c42408b3880a7 0x9646fc81250a86) (w 0x2ec30c83170362 0xb444ef8057018e 0x81464d82310292 0x14003821b00a2))) (q (q (w 0x2e947244075804e 0x140e98acb0286 0x25c44c88f88113 0x2405d821d093a) (w 0xb1462981c50182 0x28da04ac0050436 0x9e4036814d01c2 0x1424126409993be)) (q (w 0x21c4432888b0dfe 0x203404c82690706 0x59441a40a5906a 0x1d5404c82e104d2) (w 0x2c0528bcb101a 0x14404a81c300ca 0x2240e9813b054a 0x14013807500ae)))) (q (q (q (w 0x2260038bdf00a6 0x15641a80551111 0x1d402b80510112 0x3dc033408980a6) (w 0x3e44ef40679002 0x28dc170806d0dc2 0x215c41a880d01ee 0x14c15280750112)) (q (w 0x4040038061004e 0x9e4bd8658800f 0x1c5c356888b10ca 0x1443f5880d00a7) (w 0x25ec36e8d0c80c3 0x3dc35686af0116 0x215c4d6880d0e2e 0x22605c800680eb))) (q (q (w 0x2a04ac21f0015 0x1404f808f0926 0x252047cbdf000e 0x215c03080cf0152) (w 0x1c09480050a6e 0x1860478bdf0112 0xcc438830316cd 0x24640228d8f0f4a)) (q (w 0x1a5c41a40958cd2 0x9a404a818b0fd6 0x215c03681d313be 0x145148d6f02f6) (w 0x2f7c04480070252 0x1c043348967011e 0x18602880610d76 0x23e002821f0035))))) (q (q (q (q (w 0x204c40380270fb5 0x215c0bd858d0d5a 0x62c0e3806d168e 0x4a46be89df1af6) (w 0x1440478005043e 0x1d2013c0070112 0x9c565818b0836 0x4a410f808f00a2)) (q (w 0x140448061000e 0x274102402797be 0x35ec06789df00b2 0x277c6bd88891962) (w 0x9c0308089000e 0x20d2013c05100ae 0x2c0348a3b0426 0x326c02a80cf0152))) (q (q (w 0x15c028802704d2 0x1c094800500c2 0x124c0c540278112 0x1b43b34055800a) (w 0x61400f8a730f5e 0x2034144812901ee 0x5b4022817080b3 0x22402a87eb00b2)) (q (w 0x1c013805117be 0x196400d8580808b 0x4a40c587eb1502 0x19a439b80510512) (w 0x145ef80450926 0x35ea022c027000e 0x1b3c11480ff019e 0x604022820507b6)))) (q (q (q (w 0x4040448007004e 0xc6db8cd8800f 0x132013c005000e 0x7745fd80570bc2) (w 0xaac0b381e7004a 0x1dc5ef8a470b12 0x9c0288db70226 0x22c2012c005000e)) (q (w 0x3fc48986cf01c2 0x35f40dd806d04d2 0x38fc04d80251b32 0x1400380271b6e) (w 0x2ac39140078202 0x10460282d7021e 0x6e40e2830500ca 0x1c02b802b0226))) (q (q (w 0x32012cbdf000a 0x1ec006c58f0732 0xac42b802500da 0x960028bdf00ae) (w 0x9e35d8a991019 0xae2c383d10941 0xac2c18457134d 0xae53280c90896)) (q (w 0x1062c383d11599 0xac0208583143d 0x301416b802710ae 0x1940288077038e) (w 0x6e40e2830500ae 0x1c089800517be 0x2ab43e34027804a 0x259c38f824b120a))))))))) (q (q (q (q (q (q (q (w 0x144701866910e2 0x25c602826d000e 0x163c6bb839900da 0x1dc02b8025004e) (w 0x140038bdf03f2 0x4b402940258226 0x203443280278fd6 0x1764442402b90ae)) (q (w 0x164413486910ec6 0x2f7c01280eb0b12 0x3dc08e4025800a 0x15c42b8399101a) (w 0x1403481d30b1e 0xc1c4f6404197be 0x21c2022c007058e 0x20d4026c1950352))) (q (q (w 0x104012823f00a7 0x42a012c0b9000e 0x2a020c9bf11e2 0x53c0e281110126) (w 0x1401280030402 0x16616880d480ab 0x1860018201031e 0x58424084a512d5)) (q (w 0xd1a03ac33905b6 0x1204252880d004e 0x19c03a80d505a6 0x185c42b8543135a) (w 0xa8c46f8307083a 0x50c1348061060a 0x117402a81c30016 0x14400182010082)))) (q (q (q (w 0x15c0128005000e 0x3046298a4e8007 0xd240e2814101aa 0x1dc41724027875e) (w 0x1b44068d790083 0x1566be89df038e 0x2f04036807d0019 0x15411b816b07de)) (q (w 0x63c06a82a50312 0x3642b8bdf0402 0x277c0e3806d0081 0x20140b582371afa) (w 0x344b1880d16f6 0x63c06a82a50176 0x2f7c1008b03038a 0x14003802710ae))) (q (q (w 0xc0048057004a 0x145a280068013 0x24028802b17be 0x782004c00300ae) (w 0x94001800900ca 0x260c7814e8007 0x5ac28188cd10e1 0x2c0426584a500c6)) (q (w 0x360a08007093a 0x71c35d86e90095 0x2ec006885717f6 0x35406082a518a6) (w 0x80400481c50282 0xc012800517be 0x265c00a8dae8013 0x444036817b10ca))))) (q (q (q (q (w 0x19a44b38847038a 0x1274252848a801b 0x3406a80c118a6 0x8040048051135a) (w 0x2464012800517be 0xe02b80030cd2 0xce40e2812b0085 0x1c040028bdf0402)) (q (w 0x314c51a400d8d76 0xc00680d50182 0x240158025000e 0x12a001c05100ae) (w 0xb5402c4009854a 0x20d2001c0250006 0x277c1348103018a 0x19a44b3817b00da))) (q (q (w 0x2f7c100818b038a 0xc094800500a2 0xc1c3e8400d804a 0x20340948a2901ce) (w 0xe0038003001a 0x3603481331475 0x560c4848903c5 0x8cc163854902dd)) (q (w 0x35200ac007002a 0x71c0c780098012 0x9e14486bb0dd2 0x5ba015c03b0451) (w 0xa3c01dc1810332 0x2fec0e280270056 0x55c5ef8201002a 0x1c012800d0006)))) (q (q (q (w 0xec2c04015800a 0x8040e2818b003e 0x54094801b17be 0x34001828900a2) (w 0x560028007004a 0x6e00383050089 0x71c14480870011 0x2f7c0ab801b17f6)) (q (w 0x6a40154009800a 0x20d435d86e90012 0x340018015060a 0x260038005004a) (w 0x240c583070a7d 0x340018015060a 0x4040028007004a 0x30405f8d7a8007))) (q (q (w 0x294c5678abd006e 0x7146c18615043a 0x4045ef8267034e 0x1ca2004c00500a2) (w 0x106c42b8347135a 0xc4c2ee400d878e 0x4a40c5800d007a 0x3fc25282d101aa)) (q (w 0x26dc551826904c2 0x1a400481c305aa 0x2d5c0ac82670732 0x4042d18bdf00ae) (w 0x1400380510006 0x8e40c983b68007 0x80c0fb82ef0102 0x15c3198add0556)))))) (q (q (q (q (q (w 0x9940808bdf197a 0xc00280071b6e 0xba40c780d48013 0x1c13282ff0012) (w 0x14fc34540098006 0x2f7c65e85910012 0xc0471f809b0202 0x1c1328d7d04d2)) (q (w 0xc44280051b6e 0x27b4701866e8013 0xc0471f809b0426 0x4a41328d7d04d2) (w 0x1c17a82430012 0x3600280031b6e 0x2e740fb805702a5 0x90c0048047001a))) (q (q (w 0xc6db800705ea 0x18540e24009800a 0xbd41328d7d0012 0x1c0018db705fe) (w 0x2a2c4354003800a 0x1e0d98070800b 0x60403881ab0091 0x43402b8cfb10ca)) (q (w 0x11ac4324009901a 0x220413b87ba801b 0x141848148802b 0x222a002c0cb00ae) (w 0x32c002800d801a 0x15c33489670672 0x6e1848294800b 0x1400d80071341)))) (q (q (q (w 0x3400a400580a2 0x219c54b87b6800f 0x20343f580071b4a 0x19a44b383390196) (w 0x17fc00a8908800f 0x215c697849c801b 0x222c00682fb1112 0x3041528c53110a)) (q (w 0x15c002800701aa 0x16001800900a2 0xf8a003c1b300b5 0x33bc4f0400d900a) (w 0x563cb868905be 0xc2c0e280070331 0x28842658468800f 0x3841f1401b979a))) (q (q (w 0x3200fc66912ce 0x12ec00d801f146a 0x4ac0e280710612 0x3633489670196) (w 0xa9418680151019 0x15c003800d01aa 0xc0048051000a 0x2514018817a800b)) (q (w 0x2e5c0028834800f 0xb7a004c8850006 0x14c004400d8552 0x1a002c247000a) (w 0x1f3a003c66912ce 0x34dc1714009861e 0x2fb40068a9116ee 0x3603c87970d12))))) (q (q (q (q (w 0x189c31483c10021 0x4637b877706fe 0x214423841b00e1 0x5643d8003000e) (w 0x1c10a81271069 0x1e5c344888b05c6 0x4200dc88903a2 0x20cc2ff8a9104de)) (q (w 0x5400d88811106 0x5600186910b9e 0x203200fcde301a9 0x960288005002a) (w 0x12845e683991635 0x3dc42b8b01093a 0x9e00181d101c2 0xae63f841f0a89))) (q (q (w 0x264a280e70011 0x2114018c41f0f65 0xb8a01dc08500e6 0x1d6459c8395004e) (w 0x7443cb86890cbe 0x1c04288470006 0x14b443140278006 0x68402f8b7902d2)) (q (w 0xce41a7835316fe 0x23ec4a18cff0f66 0x1f3c046830d106a 0x71407980e710ae) (w 0x244a28b3102f6 0x220c001866912ce 0xc013803b004e 0x2034002802500a2)))) (q (q (q (w 0x61c0c680b68013 0xb8a012c8330abe 0x203401dc0f703a2 0xc3cb86890512) (w 0x1f3c5018880807b 0x220c0e283090616 0xf40128051028e 0x60400286910eee)) (q (w 0x1982002c0090512 0x238c3da807104d2 0x2410380588013 0x1bc32f894704ee) (w 0x20d2004c87b110a 0xf634886f711ca 0x20340048041910a 0x93a004c0050006))) (q (q (w 0x251c128404383a2 0x3b403540458cbe 0xc141118218808f 0x1fc33e86cb01c6) (w 0xd601a81d1008e 0x1bdc002804312ae 0x21ec3cb86890d22 0x12600480150006)) (q (w 0x1fc03c8d751069 0x1a241648047000e 0xc14003c1d10f2e 0x2400280150092) (w 0x2034028800310f6 0x106c6cb80228013 0xc14189830300ae 0x55c0c08a0b053e))))))) (q (q (q (q (q (q (w 0xec01240158512 0xc3cb86890512 0x14334872f002a 0x16200ac009101a) (w 0x794104402380de 0x70c01181e901ee 0x8c029805c8047 0x55c14486690e5e)) (q (w 0x54004880d000a 0x712002c0510006 0x17fc00840098332 0x21f447288328023) (w 0x8e0198070802b 0x1f4403881ad0695 0x28a4073866d0f6a 0x19a44b3871710ae))) (q (q (w 0x9600180050252 0x1bdc42280310029 0xc336823d0d22 0x56094866912ce) (w 0x9c00380350085 0x1a2434886f70036 0x259c012801502f6 0xc3cb81290cd2)) (q (w 0xc0128041000a 0x14da003c80d00a2 0x9245484015826e 0x214415884d001a) (w 0x545e8813c801b 0x643e340158006 0x66298803f1086 0x6e41a80570045)))) (q (q (q (w 0x259c5988857042e 0xc02889450cd2 0x2222011c0031336 0x15ec67f826f0022) (w 0x222c00d80030d22 0x251400181a50b9e 0x19a44b38b3110ae 0x143c201401197be)) (q (w 0x189442084a5025a 0x1ddc0bf859100ae 0x64120401b8d22 0x39743f0801b10ae) (w 0x75c4278b0f109a 0x440668085001a 0x1440038023034a 0x19a448c873717be))) (q (q (w 0x371c4a2400d8006 0xa008cbdf002a 0x2aea00ac885007a 0x4c68683bf0232) (w 0x1ed200cc8570baa 0x5400880730142 0x46003800d0006 0x21b444a8cdb0fb1)) (q (w 0x2c940fe823a802b 0xff400c401b976e 0x1fc03c885701ee 0x15ec4a280570836) (w 0x3dc0288011034a 0x345ef801b10ae 0x1e4068003000e 0x1a006ca630121))))) (q (q (q (q (w 0x2e5c71f40119c7e 0x664428003000e 0x94c094819f0da5 0xa6411680cd01aa) (w 0xbac173803704d2 0x71c17a81c51b06 0x1445eb82ff0aaa 0xc00c800717be)) (q (w 0x20c00689428037 0x21c43e886691232 0xc0467f826f1116 0x764250400d9c7e) (w 0x261442b40238996 0xc04286690e3e 0x165c070887b0046 0x3442380030136))) (q (q (w 0x1c001801b00a2 0x1a0c3618104801b 0x6e1378b7f16ee 0x952011c0511115) (w 0x400b802581c6 0x2b45bb801b0d8e 0x34444400184d6 0x8c5ba8000802f)) (q (w 0x33fc38086d5002e 0xb7435d8597047a 0x1c00180850af6 0x2cc4e940018022) (w 0x28a44a28127016a 0x2c1200bc7970ede 0x211a013c0af0162 0x16f468a40018002)))) (q (q (q (w 0x274c221838d08c2 0x2ddc38486d901d2 0x29b4135826f16fe 0x92018c70116ea) (w 0x9ac5bb81cb0d8e 0x1892012c6d514da 0x274c2f584850afa 0x1b64018825501d2)) (q (w 0x945bb81390072 0x19a44b3817b14da 0x1dbc34887770daa 0x1aec3808b750f2e) (w 0x962ff8017004e 0xc6042888910f6 0x9400b8027024d 0xc4422884d161e))) (q (q (w 0x400880230c8a 0x1c16e8003001a 0xa000c0190b9e 0xb9c00f400d842e) (w 0x9540948269040e 0x168c36a817b14da 0x7e5ef8bd7038e 0x7c011c0730055)) (q (w 0x1aec001800d00ae 0x4334891912ce 0x7e0088051000e 0x2dfc34180e50fa1) (w 0xc044a1888b069e 0x2b408d820f005e 0x25140bd8a6d01c2 0x1aec33489670006)))))) (q (q (q (q (q (w 0x7c00680570046 0x19a448c80510022 0x1c00080290006 0x460278894801b) (w 0x49c0bd801b19fd 0x259c00b80ef01ea 0x1c045ba86d50cd2 0x34441e40178d76)) (q (w 0x16541ae401b9076 0x23ec20f87ba803f 0x12942c8801b003e 0x26c001835d164a) (w 0x1a443bb8bdf00a2 0x2b044d582cc8037 0x15c165882f087a 0x26c41d883d105a))) (q (q (w 0x19a439b872f00a2 0x4442f401f8036 0x4400b88568023 0x6c00f88890836) (w 0x1442bd82dd0006 0x400c800d000e 0x17b447d80a28023 0x10dc0f582a5106a)) (q (w 0x107c1c281091682 0x26c00e86390016 0x106c40c400b822e 0x64001800b0df6) (w 0x3400887970ede 0x2062005c0070002 0x44005841b03be 0x3400080070032)))) (q (q (q (w 0x1e2868a868003 0x20bc25483ff124d 0x20ac5f6883b0116 0x1cdc397896701ee) (w 0x249a005c7970cd2 0xc9c1ff80850952 0x259c4368895109e 0x3633487370e5e)) (q (w 0x724022822302f1 0x33f413a863f0552 0xa2c4398d0b0042 0x6541bc880d0c8a) (w 0x1aec3748701030e 0x4e400340118512 0x17fc2548bc307fe 0x4c2338163122e))) (q (q (w 0x259c1bc815715d2 0x3433487370e5e 0x1e5c04584a50022 0x1e144880d01ee) (w 0x460c0800910b5 0xc340fd8b910f15 0x4e0c083050022 0x55c12082b71785)) (q (w 0x5e334873712ce 0x1b1421983431429 0x5c1868e0314a6 0x20d4028830b0026) (w 0x1cbc40680f70302 0xc00082890cd2 0x234c0d7401380ae 0x14400b81fb03fe))))) (q (q (q (q (w 0x60402b80130016 0x4144880d01ee 0xde4026400b8006 0x16440ac40138002) (w 0x17fc67e8627038e 0x12941458889001a 0x15c009808b000e 0x1ba43bb800b06f2)) (q (w 0xc35d86910f2e 0x4144880d01ee 0xc245058010800f 0x60442d8567053e) (w 0x75c3fe81fa8017 0x12ea005c1810016 0x360c081471282 0x33cc5bd85a5035d))) (q (q (w 0x7c414e831705ae 0x3406581fb1796 0x51c016800b085a 0x40c08003106a) (w 0x168c0d7400b800e 0x2f2c69c400d8006 0x16e42548ae910ba 0xc9c38f8135001a)) (q (w 0x15c2f1866914e6 0x2c1bc819d010a 0x203407b8003000e 0x33f2003c0010512) (w 0x29cc374808519c6 0xa2440680f70d76 0x1409480030002 0x26c4654003800e)))) (q (q (q (w 0x1e71f8002800b 0x3a005c92f0001 0x1c002800b031a 0x2001c0010006) (w 0x1b4161400581b2 0x19a439b8a7309e6 0x41638002800f 0x10740b7400b800a)) (q (w 0x3600080030a92 0x1ebc18183090011 0xe6400340098f96 0x2421e812d01fa) (w 0x3dc0c08183030a 0x1e144809b101a 0x129400a8a2d0ff5 0x1c3f58bdb12c6))) (q (w 0x604334872f001a 0xc028805702ae 0x26c40680f7000a 0x40400082890016) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h53 h55 h59 h61 h79 h92 h95 h104 h117 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3976 u53 53) u79 79) u117 117)
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2522541 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4035,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1009 82),(R (R Z1979 u40 40) u55 55),Z2968⟩,⟨⟨(R u15 Z318 15),Z4156,(R u15 Z318 15),(R u15 Z318 15)⟩,Z1205,Z2166,Z3324⟩,⟨Z546,(R u92 Z1430 92),(R Z2324 u111 111),Z3619⟩,⟨Z777,(R Z1630 u31 31),Z2623,Z3864⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4060 u53 53) u117 117),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1077 18),(R u104 Z2051 104),Z3071⟩,⟨(R u104 Z398 104),Z1231,(R (R Z2221 u111 111) u123 123),Z3432⟩,⟨(R u92 Z601 92),Z1453,Z2355,Z3688⟩,⟨Z814,Z1764,(R Z2670 u50 50),Z3896⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4104,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1126,Z2080,(R u127 (R u125 Z3166 125) 127)⟩,⟨(R u65 Z446 65),Z1277,Z2242,Z3496⟩,⟨Z643,Z1504,Z2377,Z3756⟩,⟨(R u82 Z907 82),(R u34 Z1813 34),Z2793,Z3923⟩⟩,⟨⟨⟨Z288,Z4124,Z288,Z288⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2122 34),(R u63 Z3265 63)⟩,⟨Z512,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2269,Z3572⟩,⟨Z695,Z1533,(R Z2457 u40 40),Z3823⟩,⟨Z960,Z1893,(R u104 Z2904 104),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4041,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1025,(R u104 Z1985 104),Z2978⟩,⟨⟨Z329,(R (R Z4160 u53 53) u117 117),Z329,Z329⟩,Z1213,(R Z2191 u59 59),Z3333⟩,⟨Z558,(R u92 Z1437 92),Z2332,Z3635⟩,⟨(R u15 Z781 15),(R u92 Z1649 92),(R (R Z2642 u119 119) u123 123),Z3874⟩⟩,⟨⟨⟨Z139,Z4064,Z139,Z139⟩,(R u18 Z1089 18),(R u104 Z2055 104),(R (R Z3094 u28 28) u59 59)⟩,⟨(R u1 Z408 1),Z1239,Z2226,Z3458⟩,⟨Z618,(R (R Z1470 u31 31) u61 61),Z2359,Z3718⟩,⟨Z818,Z1777,Z2681,Z3903⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4110,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1135,Z2093,Z3195⟩,⟨Z455,Z1288,Z2254,Z3519⟩,⟨Z653,Z1509,(R u63 Z2385 63),Z3762⟩,⟨Z922,(R u98 Z1828 98),(R (R Z2801 u114 114) u117 117),Z3929⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4130,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1182,(R u34 Z2134 34),(R u63 Z3269 63)⟩,⟨(R u15 Z519 15),(R u92 Z1370 92),Z2285,Z3579⟩,⟨Z721,Z1539,(R u104 Z2472 104),Z3832⟩,⟨(R Z964 u81 81),(R u34 Z1910 34),(R (R Z2933 u59 59) u61 61),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4048,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1051,(R u104 Z2040 104),Z2994⟩,⟨⟨Z336,Z4164,Z336,Z336⟩,Z1217,Z2198,Z3341⟩,⟨(R Z563 u79 79),(R u92 Z1441 92),Z2341,Z3644⟩,⟨(R u15 Z785 15),(R u98 Z1735 98),Z2647,Z3880⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4070,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1108 82),(R u104 Z2059 104),(R u92 Z3113 92)⟩,⟨(R u1 Z421 1),Z1251,Z2231,Z3464⟩,⟨Z628,(R u125 Z1482 125),Z2367,Z3724⟩,⟨Z822,Z1790,(R Z2696 u114 114),Z3909⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4114,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1153 u31 31) u55 55),Z2103,(R Z3201 u61 61)⟩,⟨Z486,(R u92 (R u82 Z1316 82) 92),Z2258,Z3540⟩,⟨(R Z665 u79 79),Z1515,(R u63 Z2394 63),Z3773⟩,⟨Z935,(R u98 Z1839 98),Z2872,(R (R Z3935 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u15 Z305 15),(R (R Z4136 u53 53) u117 117),(R u15 Z305 15),(R u15 Z305 15)⟩,Z1189,(R u98 Z2151 98),(R u63 Z3273 63)⟩,⟨Z528,(R u92 Z1421 92),(R Z2300 u61 61),Z3596⟩,⟨(R u15 Z726 15),Z1545,Z2488,Z3841⟩,⟨(R Z969 u81 81),(R u98 Z1937 98),(R u125 Z2943 125),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4054,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1072 u81 81) u117 117),(R u104 Z2044 104),(R Z3013 u114 114)⟩,⟨(R Z377 u40 40),Z1224,(R (R Z2217 u111 111) u123 123),Z3399⟩,⟨(R Z588 u28 28),(R u92 Z1445 92),Z2345,Z3670⟩,⟨Z791,Z1746,Z2655,Z3884⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4076,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1115 82),Z2065,(R u127 (R u125 Z3153 125) 127)⟩,⟨(R u65 Z437 65),(R Z1260 u17 17),Z2236,Z3489⟩,⟨(R u15 Z633 15),Z1500,Z2371,Z3741⟩,⟨(R Z827 u79 79),(R Z1795 u97 97),Z2767,Z3915⟩⟩,⟨⟨⟨Z262,Z4120,Z262,Z262⟩,Z1158,(R Z2114 u97 97),(R u125 Z3212 125)⟩,⟨Z504,(R u92 (R u82 Z1329 82) 92),Z2265,Z3553⟩,⟨(R Z670 u79 79),Z1528,(R u63 (R u15 Z2401 15) 63),Z3789⟩,⟨(R Z941 u17 17),(R (R Z1875 u33 33) u53 53),(R (R Z2884 u40 40) u55 55),Z3939⟩⟩,⟨⟨⟨(R u15 Z314 15),Z4140,(R u15 Z314 15),(R u15 Z314 15)⟩,Z1197,(R u98 Z2158 98),Z3319⟩,⟨Z532,(R u92 Z1426 92),(R u125 Z2310 125),Z3615⟩,⟨(R (R u15 Z747 15) u31 31),Z1606,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3859⟩,⟨(R u82 Z997 82),(R u98 Z1948 98),(R u125 Z2956 125),(R (R Z4029 u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4038,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u92 (R u82 Z1010 82) 92),(R (R Z1982 u40 40) u55 55),Z2969⟩,⟨⟨Z319,Z4157,Z319,Z319⟩,Z1210,Z2170,Z3325⟩,⟨Z547,(R u92 Z1432 92),Z2329,Z3620⟩,⟨(R u15 Z778 15),(R (R Z1631 u28 28) u31 31),Z2630,Z3866⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4061,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1081 18),(R u104 Z2052 104),Z3085⟩,⟨(R u104 Z399 104),Z1234,(R (R Z2222 u111 111) u123 123),Z3439⟩,⟨(R u92 Z603 92),Z1455,Z2356,Z3704⟩,⟨Z815,Z1766,Z2678,Z3900⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4105,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1129,(R Z2086 u33 33),(R u125 (R Z3175 u117 117) 125)⟩,⟨(R u65 Z447 65),(R Z1282 u81 81),Z2250,Z3498⟩,⟨Z650,Z1506,Z2378,Z3758⟩,⟨(R u82 Z910 82),(R u34 Z1815 34),Z2794,Z3924⟩⟩,⟨⟨⟨Z293,Z4127,Z293,Z293⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2126 34),(R u63 Z3266 63)⟩,⟨(R u15 Z513 15),(R (R (R Z1366 u28 28) u31 31) u59 59),Z2273,Z3574⟩,⟨Z718,Z1534,Z2458,Z3826⟩,⟨Z961,(R (R Z1901 u97 97) u117 117),(R (R Z2907 u119 119) u128 128),Z3950⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4044,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1037,(R u104 Z1991 104),(R Z2989 u50 50)⟩,⟨⟨Z330,(R (R Z4161 u53 53) u117 117),Z330,Z330⟩,Z1214,(R Z2193 u59 59),Z3335⟩,⟨(R Z559 u79 79),(R u92 Z1438 92),Z2333,Z3637⟩,⟨(R u15 Z782 15),(R (R Z1656 u95 95) u128 128),(R Z2644 u123 123),Z3875⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4067,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1094 18),(R u104 Z2056 104),(R (R Z3095 u28 28) u59 59)⟩,⟨(R u1 Z414 1),Z1242,Z2228,Z3460⟩,⟨(R u15 Z621 15),(R (R Z1471 u31 31) u61 61),Z2362,Z3719⟩,⟨Z819,Z1778,Z2682,Z3906⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4111,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1141,Z2094,(R Z3198 u61 61)⟩,⟨Z459,(R u18 Z1293 18),Z2255,Z3521⟩,⟨Z654,Z1510,(R u63 Z2388 63),Z3763⟩,⟨Z924,(R u104 (R u98 Z1836 98) 104),(R (R Z2802 u114 114) u117 117),Z3930⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4131,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1184,(R u34 Z2137 34),(R u63 Z3270 63)⟩,⟨Z522,(R u92 Z1375 92),Z2294,Z3589⟩,⟨Z722,Z1540,(R u104 Z2476 104),Z3833⟩,⟨(R Z965 u81 81),(R u34 Z1922 34),(R (R Z2934 u59 59) u61 61),(R (R Z3956 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4049,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1052,(R u104 Z2041 104),Z3003⟩,⟨⟨Z342,Z4165,Z342,Z342⟩,Z1218,Z2200,Z3382⟩,⟨(R Z564 u79 79),(R u92 Z1442 92),Z2342,Z3651⟩,⟨(R u15 Z786 15),(R u98 Z1736 98),Z2652,Z3881⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4073,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1109 82),(R u104 Z2060 104),(R u92 Z3117 92)⟩,⟨(R u1 Z423 1),Z1254,Z2232,Z3465⟩,⟨(R u15 Z630 15),(R u125 Z1491 125),Z2368,Z3733⟩,⟨Z823,Z1791,(R Z2697 u114 114),Z3912⟩⟩,⟨⟨⟨Z244,Z4115,Z244,Z244⟩,(R (R Z1154 u31 31) u55 55),Z2106,(R u125 Z3208 125)⟩,⟨Z491,(R u82 Z1322 82),Z2259,Z3542⟩,⟨(R Z666 u79 79),Z1516,(R u63 Z2396 63),Z3774⟩,⟨Z936,Z1852,(R (R Z2880 u40 40) u55 55),Z3936⟩⟩,⟨⟨⟨(R u15 Z308 15),Z4137,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1190,(R u98 Z2152 98),(R u63 Z3274 63)⟩,⟨(R u15 Z529 15),(R u92 Z1423 92),(R Z2302 u61 61),Z3602⟩,⟨(R u15 Z729 15),Z1546,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3849⟩,⟨Z970,(R u104 (R u98 Z1942 98) 104),(R u125 Z2944 125),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4055,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1074 u81 81) u117 117),(R u104 Z2045 104),(R Z3015 u114 114)⟩,⟨(R Z378 u40 40),Z1225,(R Z2218 u111 111),Z3412⟩,⟨(R Z590 u28 28),(R u92 Z1446 92),Z2349,Z3680⟩,⟨Z792,Z1751,Z2656,Z3885⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4077,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1119 82),Z2067,(R u127 (R u125 Z3154 125) 127)⟩,⟨(R u65 Z440 65),Z1262,Z2239,Z3491⟩,⟨(R u15 Z634 15),Z1501,Z2374,Z3742⟩,⟨(R Z828 u79 79),(R Z1796 u97 97),Z2768,Z3916⟩⟩,⟨⟨⟨Z275,Z4121,Z275,Z275⟩,Z1161,(R Z2115 u97 97),(R Z3229 u128 128)⟩,⟨(R Z509 u66 66),(R u82 Z1331 82),Z2266,Z3559⟩,⟨Z671,Z1529,(R u63 (R u15 Z2402 15) 63),Z3794⟩,⟨Z948,(R (R Z1877 u33 33) u53 53),(R u104 Z2897 104),Z3944⟩⟩,⟨⟨⟨(R u15 Z315 15),(R (R Z4153 u53 53) u117 117),(R u15 Z315 15),(R u15 Z315 15)⟩,Z1199,(R u98 Z2160 98),Z3320⟩,⟨Z536,(R u92 Z1427 92),(R u125 Z2312 125),Z3616⟩,⟨(R (R u15 Z748 15) u31 31),Z1620,Z2594,Z3860⟩,⟨(R u92 (R u82 Z998 82) 92),(R u98 Z1950 98),(R Z2962 u123 123),Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4039,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u92 (R u82 Z1011 82) 92),(R (R Z1983 u40 40) u55 55),Z2971⟩,⟨⟨(R u15 Z320 15),(R (R Z4158 u53 53) u117 117),(R u15 Z320 15),(R u15 Z320 15)⟩,Z1211,Z2174,Z3327⟩,⟨Z548,(R u92 Z1433 92),Z2330,Z3632⟩,⟨(R u15 Z779 15),(R u92 Z1643 92),Z2636,Z3868⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4062,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1083 18),(R u104 Z2053 104),(R Z3092 u59 59)⟩,⟨Z400,Z1235,Z2223,Z3445⟩,⟨(R u92 Z610 92),Z1464,Z2357,Z3706⟩,⟨Z816,(R Z1769 u33 33),Z2679,Z3901⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4108,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1130,(R Z2089 u33 33),Z3177⟩,⟨(R u65 Z450 65),(R Z1285 u81 81),Z2252,Z3500⟩,⟨Z651,Z1507,Z2379,Z3759⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u104 (R u98 Z1826 98) 104),Z2795,Z3925⟩⟩,⟨⟨⟨(R Z295 u66 66),(R (R Z4128 u53 53) u117 117),(R Z295 u66 66),(R Z295 u66 66)⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2128 34),(R u63 Z3267 63)⟩,⟨(R u15 Z517 15),(R (R Z1367 u31 31) u59 59),Z2276,Z3575⟩,⟨Z719,Z1535,(R Z2459 u40 40),Z3829⟩,⟨Z962,(R (R Z1903 u97 97) u117 117),Z2912,Z3951⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z4045 u53 53) u117 117),Z88,Z88⟩,(R (R Z1046 u17 17) u53 53),(R (R Z2010 u111 111) u119 119),(R Z2990 u50 50)⟩,⟨⟨Z332,Z4162,Z332,Z332⟩,Z1215,(R Z2195 u59 59),Z3337⟩,⟨(R Z560 u79 79),(R u92 Z1439 92),Z2337,Z3639⟩,⟨(R u15 Z783 15),(R u34 Z1723 34),(R (R Z2645 u119 119) u123 123),Z3876⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4068,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1103 82),(R u104 Z2057 104),(R (R Z3096 u28 28) u59 59)⟩,⟨(R u1 Z417 1),Z1247,Z2229,Z3462⟩,⟨(R u15 Z622 15),(R (R Z1473 u31 31) u61 61),Z2364,Z3721⟩,⟨Z820,Z1780,Z2690,Z3907⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4112,(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1150 u31 31),Z2100,(R Z3199 u61 61)⟩,⟨Z460,(R u18 Z1297 18),Z2256,Z3524⟩,⟨Z663,Z1512,(R u63 Z2390 63),Z3764⟩,⟨Z926,(R u104 (R u98 Z1837 98) 104),(R (R Z2804 u114 114) u117 117),Z3931⟩⟩,⟨⟨⟨Z300,Z4132,Z300,Z300⟩,Z1186,(R u98 Z2145 98),(R u63 Z3271 63)⟩,⟨(R u15 Z524 15),Z1381,(R Z2297 u61 61),Z3591⟩,⟨Z723,Z1541,(R u104 Z2479 104),Z3835⟩,⟨(R Z966 u81 81),(R u104 (R u98 Z1932 98) 104),(R (R Z2935 u59 59) u61 61),Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4050,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1063,(R u104 Z2042 104),Z3004⟩,⟨⟨Z345,Z4167,Z345,Z345⟩,Z1222,Z2205,Z3385⟩,⟨Z569,(R u92 Z1443 92),Z2343,Z3661⟩,⟨(R u15 Z787 15),(R u98 Z1739 98),Z2653,Z3882⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4074 u53 53) u117 117),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1113 82),(R u104 Z2063 104),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u1 Z424 1),(R Z1256 u17 17),Z2233,Z3467⟩,⟨(R u15 Z631 15),(R u125 Z1493 125),Z2369,Z3735⟩,⟨(R Z824 u79 79),Z1792,(R Z2699 u114 114),(R (R Z3913 u53 53) u117 117)⟩⟩,⟨⟨⟨Z249,Z4118,Z249,Z249⟩,(R (R Z1155 u31 31) u55 55),(R Z2111 u97 97),(R u125 Z3209 125)⟩,⟨Z492,(R u92 (R u82 Z1325 82) 92),Z2261,Z3543⟩,⟨(R Z667 u79 79),Z1525,(R u63 (R u15 Z2398 15) 63),Z3784⟩,⟨Z937,Z1854,(R Z2881 u55 55),Z3937⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4138,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1191,(R u98 Z2154 98),Z3317⟩,⟨(R u15 Z530 15),(R u92 Z1424 92),(R u125 Z2308 125),Z3613⟩,⟨(R u15 Z735 15),Z1548,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3854⟩,⟨(R u18 Z971 18),(R u104 (R u98 Z1943 98) 104),Z2946,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4056,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1075 u81 81) u117 117),(R u104 Z2046 104),(R Z3016 u114 114)⟩,⟨(R u104 Z388 104),Z1226,(R (R Z2219 u111 111) u123 123),Z3417⟩,⟨(R u92 Z594 92),Z1447,Z2351,Z3684⟩,⟨Z793,Z1754,Z2664,Z3886⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4078,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1120 82),Z2076,(R u127 (R u125 Z3162 125) 127)⟩,⟨(R u65 Z441 65),Z1267,Z2240,Z3493⟩,⟨Z637,Z1502,Z2375,Z3745⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1799,(R (R Z2776 u50 50) u53 53),Z3917⟩⟩,⟨⟨⟨Z281,Z4122,Z281,Z281⟩,Z1167,(R Z2116 u97 97),(R u63 Z3235 63)⟩,⟨(R Z510 u66 66),Z1341,Z2267,Z3560⟩,⟨Z679,Z1530,Z2435,Z3800⟩,⟨Z950,Z1880,Z2898,Z3945⟩⟩,⟨⟨⟨Z316,Z4154,Z316,Z316⟩,Z1200,(R u98 Z2161 98),Z3321⟩,⟨Z541,(R u92 Z1428 92),(R u125 Z2319 125),Z3617⟩,⟨(R (R u15 Z749 15) u31 31),(R (R Z1628 u28 28) u31 31),Z2598,Z3861⟩,⟨(R u82 Z1000 82),Z1958,Z2965,Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4040,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,(R Z1984 u55 55),Z2977⟩,⟨⟨Z323,(R (R Z4159 u53 53) u117 117),Z323,Z323⟩,Z1212,Z2179,Z3328⟩,⟨Z554,(R u92 Z1436 92),Z2331,Z3633⟩,⟨(R u15 Z780 15),(R u92 Z1644 92),(R (R Z2641 u119 119) u123 123),Z3873⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4063,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1087 18),(R u104 Z2054 104),(R (R Z3093 u28 28) u59 59)⟩,⟨Z406,Z1236,Z2224,Z3452⟩,⟨Z613,(R (R Z1469 u31 31) u61 61),Z2358,Z3716⟩,⟨Z817,(R Z1770 u33 33),Z2680,Z3902⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z4109 u53 53) u117 117),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1132,Z2091,Z3194⟩,⟨(R u65 Z452 65),(R Z1286 u81 81),Z2253,Z3517⟩,⟨Z652,Z1508,Z2380,Z3760⟩,⟨Z917,(R u98 Z1827 98),Z2799,Z3928⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4129,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2131 34),(R u63 Z3268 63)⟩,⟨(R u15 Z518 15),(R u92 Z1369 92),Z2281,Z3578⟩,⟨Z720,Z1538,(R Z2460 u40 40),Z3830⟩,⟨Z963,Z1905,Z2922,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4046,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1048 u17 17) u53 53),(R u104 Z2039 104),Z2992⟩,⟨⟨Z333,Z4163,Z333,Z333⟩,Z1216,(R Z2196 u59 59),Z3339⟩,⟨(R Z561 u79 79),(R u92 Z1440 92),Z2339,Z3641⟩,⟨(R u15 Z784 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2646 u119 119) u123 123),Z3879⟩⟩,⟨⟨⟨Z194,Z4069,Z194,Z194⟩,(R u82 Z1107 82),(R u104 Z2058 104),(R u92 Z3112 92)⟩,⟨(R u1 Z420 1),Z1248,Z2230,Z3463⟩,⟨Z625,(R u125 Z1480 125),Z2365,Z3722⟩,⟨Z821,Z1789,Z2691,Z3908⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4113,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1151 u31 31) u55 55),Z2102,(R Z3200 u61 61)⟩,⟨(R Z484 u2 2),(R u18 Z1306 18),Z2257,Z3536⟩,⟨Z664,Z1513,(R u63 (R u15 Z2392 15) 63),Z3765⟩,⟨Z934,(R u104 (R u98 Z1838 98) 104),Z2859,Z3934⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4135,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1187,(R u98 Z2148 98),(R u63 Z3272 63)⟩,⟨(R u15 Z525 15),(R (R Z1393 u95 95) u123 123),(R Z2299 u61 61),Z3593⟩,⟨(R u15 Z725 15),Z1542,(R (R Z2484 u111 111) u128 128),Z3837⟩,⟨(R Z967 u81 81),(R u98 Z1936 98),(R (R Z2938 u59 59) u61 61),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4053,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1071 u81 81) u117 117),(R u104 Z2043 104),Z3007⟩,⟨(R Z348 u79 79),Z1223,Z2211,Z3395⟩,⟨Z574,(R u92 Z1444 92),Z2344,Z3668⟩,⟨Z789,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2654,Z3883⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4075,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1114 82),Z2064,(R u127 (R u125 Z3151 125) 127)⟩,⟨(R u1 Z426 1),(R Z1259 u17 17),Z2235,Z3488⟩,⟨(R u15 Z632 15),(R Z1494 u95 95),Z2370,Z3739⟩,⟨(R Z825 u79 79),(R Z1794 u97 97),Z2753,Z3914⟩⟩,⟨⟨⟨Z261,(R (R Z4119 u53 53) u117 117),Z261,Z261⟩,Z1156,(R Z2112 u97 97),(R u125 Z3211 125)⟩,⟨Z498,(R u92 (R u82 Z1328 82) 92),Z2262,Z3546⟩,⟨(R Z668 u79 79),Z1527,(R u63 Z2399 63),Z3787⟩,⟨(R Z940 u17 17),Z1867,(R (R Z2883 u40 40) u55 55),Z3938⟩⟩,⟨⟨⟨Z310,Z4139,Z310,Z310⟩,Z1192,(R u98 Z2157 98),Z3318⟩,⟨(R u15 Z531 15),(R u92 Z1425 92),Z2309,Z3614⟩,⟨(R (R u15 Z745 15) u31 31),Z1551,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3858⟩,⟨(R u18 Z983 18),(R u104 (R u98 Z1944 98) 104),(R u125 Z2955 125),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4059,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1076,(R u104 Z2047 104),(R Z3017 u114 114)⟩,⟨(R u104 Z395 104),Z1228,(R Z2220 u123 123),Z3424⟩,⟨(R u92 Z597 92),Z1452,Z2354,Z3686⟩,⟨Z797,Z1763,Z2665,Z3895⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4103,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1121 82),Z2077,(R u127 (R u125 Z3163 125) 127)⟩,⟨(R u65 Z443 65),Z1273,Z2241,Z3495⟩,⟨Z638,Z1503,Z2376,Z3749⟩,⟨(R u82 Z906 82),(R u34 Z1801 34),(R (R Z2778 u50 50) u53 53),Z3918⟩⟩,⟨⟨⟨Z287,Z4123,Z287,Z287⟩,(R Z1176 u95 95),Z2117,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨(R Z511 u66 66),(R (R (R Z1363 u28 28) u31 31) u59 59),Z2268,Z3561⟩,⟨Z694,Z1532,(R Z2456 u40 40),Z3813⟩,⟨Z952,Z1882,(R u104 Z2901 104),Z3946⟩⟩,⟨⟨⟨(R u15 Z317 15),Z4155,(R u15 Z317 15),(R u15 Z317 15)⟩,Z1202,(R u98 Z2163 98),Z3323⟩,⟨Z542,(R u92 Z1429 92),(R u125 Z2322 125),Z3618⟩,⟨(R (R u15 Z750 15) u31 31),(R (R Z1629 u28 28) u31 31),(R (R Z2619 u55 55) u59 59),Z3863⟩,⟨(R u92 (R u82 Z1007 82) 92),Z1971,Z2966,Z4034⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
