import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2564869 : Store4 := (node (node (node (node (node (lf 155655) (lf 11879694504) (lf 1089988771796639890) (lf 2040033)) (node (lf 14161436819) (lf 8120639529) (lf 9150593986187708924056) (lf 3473729)) (node (lf 10738720910) (lf 56630687899719) (lf 15101304993) (lf 3359091)) (node (lf 1400875) (lf 7315529805) (lf 15906472108) (lf 113260301500446))) (node (node (lf 13356032135) (lf 133603213615283) (lf 16443482325) (lf 3211535)) (node (lf 47832446984211) (lf 11584834534455804051482) (lf 1810525) (lf 3440975)) (node (lf 123705863938201) (lf 127008023044231) (lf 56631493189671) (lf 3473789)) (node (lf 102816082649227) (lf 44535523106831) (lf 134706483716275) (lf 117659958689846))) (node (node (lf 13624270987) (lf 12416622771) (lf 14430126278) (lf 3227941)) (node (lf 50031738724379) (lf 499765) (lf 123709890977949) (lf 3490139)) (node (lf 56628540137479) (lf 15638143177) (lf 7047274537) (lf 1753174)) (node (lf 12684992683) (lf 5436465229) (lf 136905641320661) (lf 126457662455886))) (node (node (lf 113811198697611) (lf 11437260579666835947542) (lf 103972048106303450790821912) (lf 3162419)) (node (lf 990879889489035404) (lf 4094107697) (lf 6376087583) (lf 3424615)) (node (lf 1384489) (lf 129207314784459) (lf 130307900137643) (lf 126454038577176)) (node (lf 97318524510375) (lf 50033618214931) (lf 16712114393) (lf 136354475212896)))) (node (node (node (lf 1204363) (lf 63225610018867) (lf 7852433491) (lf 3195139)) (node (lf 99516339658901) (lf 136901614297269) (lf 51133398212635) (lf 3178821)) (node (lf 2214846493) (lf 56630687883271) (lf 1013430876934635680) (lf 3342709)) (node (lf 32438747488267) (lf 14832738507) (lf 202317388120144) (lf 126454441230366))) (node (node (lf 109962438189190) (lf 133602945163411) (lf 1761367) (lf 3277083)) (node (lf 47832446984199) (lf 103366643826858) (lf 53332555816989) (lf 3244369)) (node (lf 368681) (lf 1646665) (lf 1612345298024710182) (lf 3408255)) (node (lf 837765199746654346) (lf 12322848423588720590862) (lf 134156727894194) (lf 128655075131446))) (node (node (lf 1171471) (lf 12685090997) (lf 53332287348809) (lf 3162407)) (node (lf 50029859659787) (lf 103916399599773) (lf 123709890863261) (lf 3318163)) (node (lf 96218610196615) (lf 50033081294923) (lf 13282196222757367775272) (lf 1917034)) (node (lf 12684992653) (lf 6510223433) (lf 134706416484532) (lf 119861129461846))) (node (node (lf 113811198828687) (lf 101167352135846) (lf 119311441764505) (lf 3359031)) (node (lf 1302559) (lf 1441185969646010416) (lf 1843297) (lf 3342697)) (node (lf 7046897705) (lf 120410416439435) (lf 1062978719843958954) (lf 86871887822876)) (node (lf 96768768688270) (lf 12470512453668838203410) (lf 16712016057) (lf 133056611369066)))) (node (node (node (lf 2617368583) (lf 63225878437907) (lf 7852499029) (lf 3293443)) (node (lf 954862087519273109) (lf 136901614280857) (lf 12765570287955624935450) (lf 3342661)) (node (lf 6509830175) (lf 127007486189767) (lf 194621209362531) (lf 3424633)) (node (lf 10994520702001000833034) (lf 15906513101) (lf 1990771) (lf 100067235512366))) (node (node (lf 5033287691) (lf 1089973376486105234) (lf 12617996333166656897094) (lf 3359007)) (node (lf 828750302635262088) (lf 12550815914) (lf 6510321749) (lf 3424599)) (node (lf 1482925) (lf 7047094345) (lf 127558852821158) (lf 3539327)) (node (lf 3288703019) (lf 113813078204559) (lf 8121131123) (lf 119859250413626))) (node (node (lf 25840603750407) (lf 16443220149) (lf 66526426882073) (lf 3244331)) (node (lf 85232590957988797898440714) (lf 516143) (lf 995415378645057692) (lf 3490145)) (node (lf 127004935774343) (lf 50033081278475) (lf 136355080093864) (lf 86871619387416)) (node (lf 26941189349415) (lf 114912791199944) (lf 66528306077753) (lf 123159932829786))) (node (node (lf 1812127763) (lf 1515577) (lf 136903762043081) (lf 3326265)) (node (lf 17044242358287) (lf 178126521466952) (lf 12986944728738600517712) (lf 3506539)) (node (lf 15637749927) (lf 981897982156300426) (lf 1941613) (lf 119857237147676)) (node (lf 3288719405) (lf 133605361361107) (lf 7852630109) (lf 3288719405)))) (node (node (node (lf 11208302727) (lf 102816619602099) (lf 14295916693) (lf 3482023)) (node (lf 47830836387863) (lf 33539064487963) (lf 120960977617098) (lf 3162443)) (node (lf 6509830169) (lf 127007083520135) (lf 16242229475) (lf 3219847)) (node (lf 96218878664843) (lf 8707854109071898132620) (lf 1666395641519816786) (lf 133052584837166))) (node (node (lf 9597722763) (lf 4094107701) (lf 119311441748167) (lf 3490079)) (node (lf 972878685320454280) (lf 4094124061) (lf 6510321693) (lf 3342681)) (node (lf 56628540153895) (lf 15638012103) (lf 127008761233574) (lf 1425454)) (node (lf 3288702989) (lf 114363102445710) (lf 7852679221) (lf 136351925076026))) (node (node (lf 9961593097067773902854) (lf 31339772796951) (lf 66526963769417) (lf 3408175)) (node (lf 103914654638229) (lf 4228309039) (lf 6510338127) (lf 3309923)) (node (lf 127005875298439) (lf 12175328513094859710474) (lf 1630362445917470794) (lf 113259898847256)) (node (lf 11142112670088899674150) (lf 1728595) (lf 1693419988130267192) (lf 136354072559706))) (node (node (lf 5570256915) (lf 8120639543) (lf 136903762026649) (lf 3350935)) (node (lf 86441664369572064459407374) (lf 14228750536) (lf 15101305049) (lf 3441009)) (node (lf 12416524425) (lf 1679437) (lf 893005) (lf 136349911810076)) (node (lf 401455) (lf 120410953375891) (lf 208914994659388) (lf 401455))))) (node (node (node (node (lf 141838208024582) (lf 11879678120) (lf 1089990970819895442) (lf 2031840)) (node (lf 115460667506835) (lf 8120639513) (lf 1794139) (lf 3506497)) (node (lf 1302670) (lf 56630687948871) (lf 123709622460577) (lf 3391859)) (node (lf 32438747504683) (lf 5436448781) (lf 7315726385) (lf 117658348077086))) (node (node (lf 891803995215036551) (lf 133602810945683) (lf 14832803989) (lf 3244303)) (node (lf 30238650327047) (lf 11584834534455803985946) (lf 53332555817045) (lf 3457359)) (node (lf 123156108132508) (lf 963883583378350214) (lf 1612345848116297798) (lf 3506557)) (node (lf 129205167055019) (lf 43435743043599) (lf 134706483585203) (lf 119858981978166))) (node (node (lf 13624500363) (lf 12685058227) (lf 1777753) (lf 3260709)) (node (lf 32437673615379) (lf 499757) (lf 121510733455517) (lf 3244381)) (node (lf 10847144907794660253702) (lf 14564270217) (lf 66527500754985) (lf 1785946)) (node (lf 15906218155) (lf 53331750412361) (lf 136905641320629) (lf 128656685744206))) (node (node (lf 96217938911367) (lf 11437260579666835849238) (lf 103972048137830297449857048) (lf 3277107)) (node (lf 990895282853224596) (lf 4094107681) (lf 6376054863) (lf 3457383)) (node (lf 3288670247) (lf 120410282221707) (lf 129207851638955) (lf 128653061865496)) (node (lf 96218744414351) (lf 63227757748243) (lf 16712114361) (lf 128658296356966)))) (node (node (node (lf 9799024774) (lf 32439284424723) (lf 6241853525) (lf 3227907)) (node (lf 117108525703317) (lf 101717107875993) (lf 50033349713947) (lf 3195205)) (node (lf 53328528793629) (lf 12027664488512367419398) (lf 1859683) (lf 3252619)) (node (lf 58827831894059) (lf 15906480331) (lf 202317388120112) (lf 128653464518686))) (node (node (lf 1138699) (lf 133603213598867) (lf 48934106587207) (lf 3293467)) (node (lf 84023517546404981246148614) (lf 103366643826858) (lf 6241869909) (lf 3162451)) (node (lf 160532187676712) (lf 5436416071) (lf 128108608413863) (lf 3441023)) (node (lf 1053937981860438154) (lf 12322848423038629232654) (lf 134156727763122) (lf 136351656640566))) (node (node (lf 25840603750411) (lf 12416622741) (lf 66526963769431) (lf 3211559)) (node (lf 50031738740763) (lf 103915929829532) (lf 1008927827197329612) (lf 3375457)) (node (lf 127005338443943) (lf 58829174317131) (lf 136904835915977) (lf 1982578)) (node (lf 15906349229) (lf 12396644407632502292552) (lf 136355885252788) (lf 123159664394326))) (node (node (lf 783713206178758790) (lf 12349530290) (lf 123709622509769) (lf 3424567)) (node (lf 18144022454295) (lf 1441185969646010400) (lf 53332555800657) (lf 3359083)) (node (lf 11879653543) (lf 129206509461643) (lf 129758144315562) (lf 100066027552796)) (node (lf 96768768655502) (lf 120410953392339) (lf 16711884985) (lf 136355146301546)))) (node (node (node (lf 4764852231) (lf 11289668611578937106450) (lf 14564368595) (lf 3326211)) (node (lf 17044108140563) (lf 136901614182553) (lf 12765570287405265141786) (lf 3211591)) (node (lf 2214830105) (lf 113812943986823) (lf 194621209395299) (lf 3449251)) (node (lf 10994736874783114616842) (lf 15906611405) (lf 64329148555315) (lf 113261375242286))) (node (node (lf 2885902347) (lf 3825639475) (lf 12617996333166656897046) (lf 3408159)) (node (lf 972865490711117960) (lf 1548349) (lf 53332555767837) (lf 3490135)) (node (lf 12081004712) (lf 7047159881) (lf 1044962122311188646) (lf 1245208)) (node (lf 4094009387) (lf 114363102478534) (lf 66528306159701) (lf 123157785346106))) (node (node (lf 43432789794823) (lf 9002857885867424759956) (lf 66526963769429) (lf 3309867)) (node (lf 1286173) (lf 516127) (lf 1008927826794610844) (lf 3514795)) (node (lf 100617059360903) (lf 58829174300683) (lf 128108541313192) (lf 95667712540696)) (node (lf 26941189349391) (lf 123159329751244) (lf 66528305946681) (lf 126458467762266))) (node (node (lf 3422740499) (lf 3825655861) (lf 119311441666201) (lf 3359035)) (node (lf 86441664369572614550798358) (lf 1679561) (lf 12986944728738600517664) (lf 3285391)) (node (lf 12416589993) (lf 1053955576194228362) (lf 893035) (lf 123155772080156)) (node (lf 3288719405) (lf 120410819158163) (lf 7852630077) (lf 3288719405)))) (node (node (node (lf 13355786375) (lf 100617462112403) (lf 14832836821) (lf 3514795)) (node (lf 47832447000599) (lf 33539064422427) (lf 14765744338) (lf 3293515)) (node (lf 88521357631641) (lf 127008023109831) (lf 16242262243) (lf 3375485)) (node (lf 129204361732267) (lf 1695823) (lf 1666395641519816754) (lf 136351119769646))) (node (node (lf 11476770955) (lf 3825639445) (lf 118761685926086) (lf 3522847)) (node (lf 7969822190145161560200) (lf 499771) (lf 105180088500219139439820828) (lf 3359067)) (node (lf 30239724199943) (lf 13490512009) (lf 1908841) (lf 1490998)) (node (lf 7315267629) (lf 113813011087502) (lf 8121131093) (lf 117661569302606))) (node (node (lf 9961593105863866925062) (lf 31339772698647) (lf 53332287234073) (lf 3457327)) (node (lf 121506840682645) (lf 4228309023) (lf 6510338079) (lf 3342691)) (node (lf 819750800968704134) (lf 12175328519691929477130) (lf 1630362445917470762) (lf 117657945423896)) (node (lf 11142112670088899674126) (lf 50033618231379) (lf 1693419988130136120) (lf 126458870415456))) (node (node (lf 5570453523) (lf 66524279136297) (lf 123709622395033) (lf 3375425)) (node (lf 10738720910) (lf 1630279) (lf 123709890961569) (lf 3457393)) (node (lf 15637881001) (lf 5436448843) (lf 892973) (lf 95668115193886)) (node (lf 401453) (lf 133605092909203) (lf 208914457788476) (lf 401453))))) (node (node (node (node (lf 1138823) (lf 1466419) (lf 5973385299) (lf 3162371)) (node (lf 86321931657363) (lf 94300641405253634983526424) (lf 51133398278219) (lf 3522881)) (node (lf 1318945) (lf 47834057990151) (lf 15101272225) (lf 3424627)) (node (lf 58827026571307) (lf 7315628109) (lf 7315529777) (lf 119857371365406))) (node (node (lf 92919001325703) (lf 102816619585683) (lf 16443416725) (lf 3211543)) (node (lf 47830836371463) (lf 11584834533905444192282) (lf 53332555817037) (lf 3490127)) (node (lf 123156108132504) (lf 1035941177416278150) (lf 1612345848116297766) (lf 3359103)) (node (lf 129204361715851) (lf 12322848423588720623686) (lf 133605898215603) (lf 123157516910646))) (node (node (lf 909820592747806859) (lf 12148170901) (lf 53332287348821) (lf 3309861)) (node (lf 50029859659795) (lf 499741) (lf 121510733389981) (lf 3293533)) (node (lf 10847144912192706764806) (lf 15638012041) (lf 8121032777) (lf 1835104)) (node (lf 12685025453) (lf 6510223439) (lf 136355885498580) (lf 133054732320846))) (node (node (lf 113810124955783) (lf 11437260579116744491030) (lf 123709622509781) (lf 3309875)) (node (lf 990895282853224588) (lf 4094042145) (lf 6376054815) (lf 3506535)) (node (lf 3825541159) (lf 129206375243915) (lf 129758144512202) (lf 133051108442136)) (node (lf 792729753094504590) (lf 12470404365078758055954) (lf 136905641107641) (lf 133056342933606)))) (node (node (node (lf 1105927) (lf 63225878470707) (lf 7852466261) (lf 3260675)) (node (lf 954862087250813074) (lf 136901614297257) (lf 12765570287955625001034) (lf 3227973)) (node (lf 2214846489) (lf 12027736546106405347334) (lf 63229100089443) (lf 3375481)) (node (lf 58827026554891) (lf 13758980237) (lf 202317387923504) (lf 133051511095326))) (node (node (lf 1812062219) (lf 837769598330101906) (lf 48934106587159) (lf 3326235)) (node (lf 1253401) (lf 12617998514) (lf 6241869901) (lf 3342675)) (node (lf 1417385) (lf 5973286983) (lf 127008828350631) (lf 3473791)) (node (lf 1053944578930204810) (lf 114912858300615) (lf 133605831098546) (lf 113262180548666))) (node (node (lf 43432789794827) (lf 16443187381) (lf 53332287348761) (lf 3309863)) (node (lf 50031738707987) (lf 516155) (lf 1008927827197329564) (lf 3408225)) (node (lf 100616656707719) (lf 58829979623499) (lf 136904835915945) (lf 2031736)) (node (lf 15906218125) (lf 123709085573325) (lf 2039929) (lf 128657222615126))) (node (node (lf 927828394254614662) (lf 12349530278) (lf 136904298930391) (lf 3506487)) (node (lf 18144022454287) (lf 1441185969645944864) (lf 53332555800609) (lf 3391851)) (node (lf 12416524455) (lf 129207314768011) (lf 1062978719843958954) (lf 102265050841116)) (node (lf 96218677297294) (lf 133605092925651) (lf 136904835801273) (lf 136355683172466)))) (node (node (node (lf 2617434119) (lf 11289920813158069854226) (lf 14832804051) (lf 3350935)) (node (lf 17044108140551) (lf 1116994424494424216) (lf 121510733439179) (lf 3293511)) (node (lf 53328528777241) (lf 127008023060679) (lf 133606435250403) (lf 3473785)) (node (lf 10994736881380184383498) (lf 14832738445) (lf 64329148424243) (lf 117659421818926))) (node (node (lf 5033385995) (lf 4094074931) (lf 12617996333166656798742) (lf 3440927)) (node (lf 972878685320454292) (lf 4094124085) (lf 6510321741) (lf 3539287)) (node (lf 1368103) (lf 14027399367) (lf 1044962122311188646) (lf 1277980)) (node (lf 7315234859) (lf 936862535504150670) (lf 66528306159669) (lf 126456320278586))) (node (node (lf 43433863536647) (lf 1499191) (lf 53332287332377) (lf 3326251)) (node (lf 85837127663781805736280084) (lf 4228341815) (lf 6510338139) (lf 3539297)) (node (lf 127005875364007) (lf 58829979607051) (lf 136355079848104) (lf 100065759117336)) (node (lf 26941189316623) (lf 123159329751240) (lf 66527500640313) (lf 128657491050586))) (node (node (lf 5570224147) (lf 3825655849) (lf 136903762043033) (lf 3391803)) (node (lf 86441664369572614550798350) (lf 1745097) (lf 12986944728738600452128) (lf 3375473)) (node (lf 11879653513) (lf 1053962173263995018) (lf 7315742797) (lf 126454307012636)) (node (lf 3288719401) (lf 133604958691475) (lf 208914994790492) (lf 3288719401)))) (node (node (node (lf 11208351879) (lf 133602945179827) (lf 16443449557) (lf 3547567)) (node (lf 30238650327059) (lf 32439015923739) (lf 14765744330) (lf 3342667)) (node (lf 123705863954589) (lf 118211393151111) (lf 1892455) (lf 3391869)) (node (lf 102815948431499) (lf 44535523139655) (lf 1666395641519685682) (lf 102266795671606))) (node (node (lf 13624254603) (lf 7852204085) (lf 14497276114) (lf 3178789)) (node (lf 32437673631771) (lf 4094124085) (lf 123709890978005) (lf 3391835)) (node (lf 56628540203047) (lf 14564335817) (lf 8121032807) (lf 1523770)) (node (lf 7315365933) (lf 1712209) (lf 8121131061) (lf 119860592590926))) (node (node (lf 96217938911371) (lf 30239992635415) (lf 66526963769369) (lf 3506479)) (node (lf 121508719763613) (lf 4228243487) (lf 6376087639) (lf 3359079)) (node (lf 1035923583082487942) (lf 120410416455883) (lf 1630362445917274154) (lf 119856968712216)) (node (lf 11142112670088899641358) (lf 63227757764691) (lf 1693419987324829752) (lf 128657893703776))) (node (node (lf 12013707411) (lf 3825639449) (lf 136903761928345) (lf 3408193)) (node (lf 1310879) (lf 47834058006599) (lf 15101305041) (lf 3482023)) (node (lf 15637749897) (lf 6241755211) (lf 130307900154029) (lf 100066161770526)) (node (lf 401449) (lf 133605361344659) (lf 778303) (lf 401449))))) (node (node (node (node (lf 1204359) (lf 32439284441139) (lf 6241820755) (lf 3187075)) (node (lf 99516339626131) (lf 101717107974297) (lf 51133398278171) (lf 3547567)) (node (lf 18144022470681) (lf 56630151012359) (lf 15101206689) (lf 3309941)) (node (lf 58827831877675) (lf 14027432139) (lf 7047094321) (lf 123155906297886))) (node (node (lf 109961364447366) (lf 133603213631667) (lf 9003002018649834406036) (lf 3244315)) (node (lf 47832447049751) (lf 103916399648939) (lf 6510321755) (lf 3539279)) (node (lf 123156108116120) (lf 1035945575462789254) (lf 1612345848116068390) (lf 3383707)) (node (lf 129205167022219) (lf 12322848423588720623630) (lf 134156727894226) (lf 126456051843126))) (node (node (lf 112161729912970) (lf 16443154611) (lf 66526426882133) (lf 3326245)) (node (lf 32437673615371) (lf 103916399665309) (lf 123709890928797) (lf 3342685)) (node (lf 100617059377319) (lf 1663051) (lf 8121032745) (lf 1884262)) (node (lf 15906250925) (lf 6510223437) (lf 136355885498548) (lf 136353267253326))) (node (node (lf 113811198697607) (lf 101167352135846) (lf 136903762043093) (lf 3326259)) (node (lf 990895282651824268) (lf 3825606689) (lf 6375989279) (lf 3309929)) (node (lf 3825606697) (lf 129207314800843) (lf 129758144512170) (lf 136349643374616)) (node (lf 96768768688294) (lf 12470512451469814947858) (lf 16712016089) (lf 136354877866086)))) (node (node (node (lf 1543626759) (lf 63225610002451) (lf 5973385237) (lf 3285391)) (node (lf 954862087519248530) (lf 136901614297241) (lf 12765570287955625000986) (lf 3293509)) (node (lf 53328528793625) (lf 118211393167559) (lf 194620672491619) (lf 3408249)) (node (lf 58827831861259) (lf 14832771277) (lf 202317119488048) (lf 136350046027806))) (node (node (lf 2885804043) (lf 1089971177462849682) (lf 48934106488855) (lf 3490077)) (node (lf 119307817394325) (lf 12617998506) (lf 6241869853) (lf 3359063)) (node (lf 1482921) (lf 5973352521) (lf 127558852821190) (lf 3506559)) (node (lf 1417261) (lf 114912858267791) (lf 2007157) (lf 117660227125306))) (node (node (lf 43433863536651) (lf 12685058197) (lf 66526426882121) (lf 3162411)) (node (lf 85232590831888008332066826) (lf 516151) (lf 1008927827197264028) (lf 3440993)) (node (lf 127005875314855) (lf 58829979639883) (lf 136355080093896) (lf 85772107743256)) (node (lf 1433647) (lf 123709085573321) (lf 66528306077785) (lf 136353804124246))) (node (node (lf 1204243) (lf 12282380454) (lf 123709622509721) (lf 3522871)) (node (lf 18144022421519) (lf 1441185969377509408) (lf 53332555735073) (lf 3457387)) (node (lf 11342766217) (lf 1053962173398221003) (lf 129207784521898) (lf 113260167282716)) (node (lf 1450033) (lf 118211795902611) (lf 1121530463204868280) (lf 1450033)))) (node (node (node (lf 4765048839) (lf 11289920815357093109778) (lf 16443416787) (lf 3449251)) (node (lf 30238650343447) (lf 1531963) (lf 120960977617098) (lf 3342663)) (node (lf 6509830173) (lf 118210990497927) (lf 15705358563) (lf 3187075)) (node (lf 102816082665643) (lf 15906480269) (lf 63228563054643) (lf 119858445107246))) (node (node (lf 5033517067) (lf 7852171315) (lf 12617996332616565440534) (lf 3473695)) (node (lf 972878684850651272) (lf 4094124077) (lf 53332555702301) (lf 3211609)) (node (lf 30239724216359) (lf 14564270279) (lf 127558852591782) (lf 1294366)) (node (lf 4094042157) (lf 114363102478478) (lf 7852679253) (lf 128655343566906))) (node (node (lf 43433863667727) (lf 31339772796967) (lf 66526426865689) (lf 3359023)) (node (lf 85837127663781805736280076) (lf 4228341791) (lf 6510338135) (lf 3162467)) (node (lf 127005338427527) (lf 12175256455500821782538) (lf 1925227) (lf 102264782405656)) (node (lf 25841409253391) (lf 123159329734856) (lf 1693419988130267224) (lf 133055537627226))) (node (node (lf 3422773267) (lf 3825655833) (lf 123709622493337) (lf 3522875)) (node (lf 86441664369572614550765582) (lf 1745101) (lf 12986944728738332016672) (lf 3408241)) (node (lf 15637815465) (lf 1053962173398212746) (lf 7315742765) (lf 128653330300956)) (node (lf 3288719401) (lf 133605361377491) (lf 208914994790460) (lf 3288719401)))) (node (node (node (lf 13355835527) (lf 102816485367955) (lf 14564368533) (lf 3383707)) (node (lf 47830836371475) (lf 11584834534455804051498) (lf 14698561738) (lf 3359055)) (node (lf 123705863954585) (lf 127007486173319) (lf 57731273482279) (lf 3416479)) (node (lf 129205167038635) (lf 44535523139599) (lf 1666395090623021106) (lf 113261912113206))) (node (node (lf 11476787339) (lf 7852236853) (lf 14497276102) (lf 3195173)) (node (lf 50029859676187) (lf 4094124077) (lf 123709890977997) (lf 3473755)) (node (lf 56628003266567) (lf 15638077641) (lf 7047274569) (lf 1687630)) (node (lf 11879686315) (lf 53331750412365) (lf 13724918087124272185396) (lf 123159127523406))) (node (node (lf 113810124955787) (lf 11437260579666835947558) (lf 66526426767385) (lf 3522863)) (node (lf 846764701413179532) (lf 4228358193) (lf 6376087631) (lf 3408231)) (node (lf 1035927981128999046) (lf 129206509478091) (lf 1630361895557480490) (lf 123155503644696)) (node (lf 11142112669538808283150) (lf 63228026216531) (lf 16712114409) (lf 133055940280416))) (node (node (lf 14161191059) (lf 8120639541) (lf 9150562459341049888920) (lf 3440961)) (node (lf 10738720910) (lf 56630151028807) (lf 123709890896033) (lf 3506545)) (node (lf 8560118009301034123400) (lf 6241787981) (lf 15906717868) (lf 102265185058846)) (node (lf 11879694508) (lf 981902380739747986) (lf 25636356158) (lf 11879694508))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe923f7c1f90e71 0xbe23f8c3c509b2 0xcd41db47f3867a 0x1c9c36e47f58776) (w 0x18c639386308dbb 0x1fe607987f78cf6 0x1fee3ed853d0fc1 0x1c523fec7270cf5)) (q (w 0x1c5637185d90c32 0x1a0a342c61d0d09 0x1ffe31c82ef0c36 0x19fc400c7130e21) (w 0x1c4438986f89007 0x1c4606587b28df3 0x2a402c5150a5d 0x11cc17c480787f6))) (q (q (w 0x2026393865688e7 0x202e16882cf0f21 0x203608884db09ed 0x1ed2407c53d0bad) (w 0x17fa408c7d30196 0x18e430d88138e5e 0x1c942ff481581ee 0x206638688178c3e)) (q (w 0x1c9240dc7270d95 0x17fc40ec6cb0e4e 0x1c32410c4f7103f 0x1c9c33948238dba) (w 0x1b8e30c86e28ce7 0x8a400548258a52 0x20a640c880e904f 0x149232bc7fd0cad)))) (q (q (q (w 0x9c413547158e2a 0x20b619f85549057 0x2a417c1710aa9 0xe1c3f948318082) (w 0x1bd241ac3b91067 0x9aa41bc7250e4e 0x1fd419348398452 0x187431d483b8776)) (q (w 0x20f60d181ec8c77 0x9aa41fc13d03b1 0x202437a4841844e 0x211611382aa9087) (w 0x176a423c1f905dd 0x5ac0af48199032 0x1e72424c1e903da 0x3d2425c2cd059e))) (q (q (w 0x20d41dd484d8196 0x213e1b4849c906b 0x53c29b817b04d1 0x214e0c581da90a3) (w 0x163a42ac1110e89 0x55c29b48578baa 0x216e115800a90b3 0x18f4330c7170cc1)) (q (w 0x97a42ec12b042a 0x10742d3485f84f2 0xba2430c3ed087a 0x9342e548638576) (w 0x7dc2a3858a849b 0xcd419e843e90cb 0x177437c858a90cf 0x19ea434c5730a7a))))) (q (q (q (q (w 0x104c419486b8ce6 0x1a36385868c9067 0x1b0e25d82f10d86 0x1b32436c1550a61) (w 0x3fa437c71d0e3e 0xb34176487180d2 0x21d636986d090e7 0x21e627a88778d06)) (q (w 0x1a92351c6fd0d45 0x21ee32e86a58da6 0x19f230bc6170cd5 0xbb4335c71d0e3e) (w 0x21fe39386ba90fb 0x1a42440c71f0ce9 0x220e32382f10c2a 0xeca442c3cf05f1))) (q (q (w 0x12fc44248878636 0x1cae39585fe910b 0x10ea239c46908e5 0x1a43de488987ee) (w 0x138c3e4488b8f2e 0x186432d488d89be 0x224634081dd111f 0xbe2449c05f0015)) (q (w 0x1c9c3344895879a 0x225e40185da8cd3 0x98c44cc6690cf5 0x227610282a09137) (w 0x18e4131861b0cd9 0x1ac638986b08cdb 0x1c9c357489f8c6a 0x228630b86348d5f)))) (q (q (q (w 0x17fc32d86fd0e59 0x197a451c1dd0cb7 0x554137465f8c3a 0x1e8422587aa914b) (w 0x1abc36548a78f4a 0x22ae38f871c9153 0x1f8231cc61b0c71 0x13d2456c7a504f2)) (q (w 0x198a30dc61b0da2 0x183e32182170c1e 0x191a321c68905e1 0x1a4430ac12b0c2a) (w 0x1b2a11dc2f10476 0x21dc17646479012 0x22c60d0800a915f 0x40a459c3f90879))) (q (q (w 0x68c2b548b580ba 0x22e60348102916f 0x159a45dc3690015 0x224417648bd8a2a) (w 0x1a7e393869e9123 0x23061d488bf8d96 0x14a2461c71f0d79 0x1a8c31b48c58b2e)) (q (w 0x1dec27287948c6f 0xecc020806a8f2b 0x139c3bd406b8772 0x55429b48c78f26) (w 0x232e0aa81ec9193 0xee41db83270086 0x1ff439248cd80c2 0x1dea467c5ff05da)))))) (q (q (q (q (q (w 0x149a468c2d305a2 0x139c3e348d38a7a 0x13943e748d58f1e 0x1ffc07b47cf8f1e) (w 0x14343c547ff85a6 0x1f7246cc78d11af 0x91404748db8a1a 0x1dcc05f87d091bb)) (q (w 0x1840d081e891bf 0x66c2be856891c3 0x2f43ba456986be 0x1cba471c7b50f12) (w 0x894135472f8da6 0xcf41c383d691cb 0x1bea473c3b90776 0x12bc3e848e98c32))) (q (q (w 0x72c2b548eb8ee6 0xe442c048ed8382 0xbd417b83d691df 0x23ce39386ea91e3) (w 0x1c1247ac31f0771 0xe1c1ba47058e26 0x1c0247bc3b90776 0x1c9e33d87018e4e)) (q (w 0x1baa47cc11b01f9 0xe241b946eb8ffa 0xab23fec49b093e 0x13543a148fb844a) (w 0x23fe33582ea91fb 0x4f43e949018bf2 0x136c39b49038f46 0x241e479871a920b)))) (q (q (q (w 0x1d12484c3eb05f1 0x1944494905920a 0x242e38685dc9127 0xab2486c3bd0771) (w 0x1c3a487c2410492 0x17642fa870f9156 0x244e0df81329223 0x2456175886b0541)) (q (w 0x65c48bc1730265 0x6aa48cc1eb03da 0x246e15682b10382 0x18f448ec7170c09) (w 0x63448fc12b0006 0x16c43c74185830a 0x248638f8702831b 0x1b7a491c7010e19))) (q (q (w 0x2a36fc7030e3e 0xd0c014470380c2 0x249e13c87ea924b 0x24a60ed865705d9) (w 0x99e09a820504cd 0x181630386050005 0x1672303c8ab0ded 0x6fc0d646f78b62)) (q (w 0x19d438f8658835b 0x7b40d681ea8cb3 0x19d620a84d2835b 0x1d9a495c2c70265) (w 0x1e6a496c27704f2 0x8ba497c7b90316 0x187433b49318486 0x19de2d885f88c3b))))) (q (q (q (q (w 0x402294c13d0a51 0x1042b7410180ca 0x9e41774933807e 0x24de29e85dc926b) (w 0x1d1230cc6190d01 0x186437d48fd91fa 0x18c005461985de 0x1cfc26c87448df7)) (q (w 0x24ee1fc849e9273 0xbac49ec89904c1 0x1bbe37e86ee927f 0x1bf60e081c503d1) (w 0xa824a0c16b03d1 0x1c7c3764943841a 0x2516286855e8ddb 0x76a4a3c61d053d))) (q (q (w 0x4f412f48439086 0x1aae38b86aa9293 0x1a439c494b8d12 0x1a6638b8698929b) (w 0x22124a7c09b0ebd 0x13743a14885897a 0x254e22885dc92a3 0x16a24aac5730bf5)) (q (w 0x19408149578b96 0xc3c23282f892b3 0xc924adc441087a 0x110421e895d866e) (w 0x11ac187843e92bf 0x258e1fb849e92c3 0x1b824b2c5730b19 0x8c413546e18e26)))) (q (q (q (w 0x259e18d83ba8e27 0xbe24b4c30f05f1 0x106c17c496b897e 0x25be03483b692db) (w 0x25c600e80210769 0xbe24b9c30f0765 0x4c4101497586ba 0x20ce419843e92ef)) (q (w 0x25e6232846b05f1 0x3f24bdc31d0881 0x4b414a497d8a0a 0x176c491859c92ff) (w 0x105417c49818b62 0x261625e896a9307 0x7fa4c3c4510bb5 0x3fa0ffc201025a))) (q (q (w 0xeb421d42018a02 0x262e377855c9313 0x163244ac3cf1129 0x5b40ae48439086) (w 0x263e137898d84d6 0x264639f84df0e85 0x187e30f871b0bf5 0xbc4001891d0d11)) (q (w 0x81c105891e8d13 0x264e12885ca923b 0x26563e384df0fb1 0x265e3ac84df0eb9) (w 0x1eea4ccc22704dd 0x223644687bd09ba 0x1cfa4cdc2270561 0x220c095499d89c6))))))) (q (q (q (q (q (q (w 0x26764ce87409107 0x267e2b984af0bf5 0x13ca4d0c3370645 0xbdc26749a3915e) (w 0x1b4c37f44cd899a 0x1bfe0b68132899f 0x10fa4d2c3f70879 0x10842d349a788e6)) (q (w 0x26ae1f8849b1353 0x3f24d6c01d0015 0xd9c1d949af823e 0x110419b843c9363) (w 0x183e307812a9367 0x26d60f781e90fdd 0x26de24f83890935 0x14624dcc2270b59))) (q (q (w 0x86c13549bb8a5a 0x18ce38f86328437 0x13ca4dec5b11031 0x230c394481f903e) (w 0x27062ff848d137f 0x1a224e1c4d5094e 0x14da4e2c34906a2 0xbaa4e3c33f066a)) (q (w 0x225c17549c9858a 0x123430f86ba912f 0x1aee2b985588c3f 0x22a621a88a909ed) (w 0x272e06582d701e5 0x1aa2319c6330d79 0xf2e1e582f10d1a 0x1a361f083db0d11)))) (q (q (q (w 0x11de23d847705f1 0x52c00581990265 0xfac1b8419982ae 0xc6c22046a985f2) (w 0x25064a081ec8d7b 0x27361dc801d00d5 0x1a724e7c1790051 0xc1ac86130cf2)) (q (w 0x133e26786d093a3 0x1622368c2270b51 0x9824e9c53f0792 0x69c4cd49d59142) (w 0x27661e184f693af 0x1cbe2ff872f0d65 0x1b3427949db886a 0x277e39485fe93bb))) (q (q (w 0x207a4f0c1c30351 0xa2c13649e38972 0x129c40f49e5829a 0x1c7438f872893cf) (w 0x17d438fc5ff0e3b 0x1a4634882f08e53 0x1e424f4c71b0bed 0x70c2b7479185b6)) (q (w 0x206c27849eb8b02 0x1b4c35947258e4a 0x17fc38e85fa8d67 0x29c16d89da8e3b) (w 0x276e0d3885a9037 0x27b611680090351 0xa944f7c61d0e61 0x1a1c33749f18bfe))))) (q (q (q (q (w 0x17fc13087310cdf 0x27ce08c881e8d0f 0x27d61db801f0765 0x27de2c484cf09e1) (w 0xc9a4fcc1310b01 0x16324fdc3b313ea 0x93413549fd878a 0x280605380f293ff)) (q (w 0x4ca41bc8370bfd 0x14f42914a03851a 0x281e0b9826c940b 0x14c2504c2410265) (w 0x16a2505c54d029e 0x17d2506c5c3043a 0xc8a507c5890c0e 0x14bc508c5310042))) (q (q (w 0x285618f85389427 0x20be297882f0a71 0x9aa50bc01d0771 0x32c1524a198bca) (w 0xd8425f8496854b 0x28760b885529437 0xbc250fc03106b5 0xd8424b468f8d1e)) (q (w 0x288e27085fe9443 0x172a512c50b0b4d 0x289e2d385ad048e 0x17fa383c7070b7d) (w 0xf6c4e247258e4a 0x252c1784a2987c2 0x230646084f69297 0x17fa360c6d30d81)))) (q (q (q (w 0x29c13049ef93de 0x28b617b83d09457 0x10f2213c08b084d 0x10c1b84a2f88ca) (w 0xa82518c5670aca 0x1e443bd49ef93de 0x288c40e84f48ef7 0x26fc2474791894e)) (q (w 0xc0c3f8481d8bfe 0xa9c0e081a8937f 0x28ce13b82ee9447 0x264a46ec07d11b9) (w 0x13844e544218842 0x218e16688629397 0x280242fc2cf10bd 0x17c1004a0185b6))) (q (q (w 0x22a626b88a88403 0x1e424f3c4d513cd 0x1844001479189b6 0x184e30980028c23) (w 0xa304c6090005 0x1834001460b8c16 0x183631e812a8007 0x4aa31ec63f0255)) (q (w 0x1914095463f8c82 0xbc634582f08257 0x17fa320c7310bfd 0x1b4c31745ff8e5a) (w 0x191638b86d68c5f 0x193a324c7170c91 0x1c64304464f8e2e 0x18f638c863c8c13)))))) (q (q (q (q (q (w 0x182a178c71905e1 0x1c2c31f460b8e16 0xe37980028c7f 0x1a52315c6c90c55) (w 0x1b2434d468b8d92 0x1a6e36486c48d2b 0x1a3a308c6c90c21 0x19e4316468f8d92)) (q (w 0x195633c86548c5b 0x19c2333c6790ccd 0x19e430946718cf2 0x19e62728a008c27) (w 0x206a362c0051199 0x111c34746c989ca 0x3c41d546d3889e 0x1ac43518493086e))) (q (q (w 0x277c39585ff1186 0x1bce2e181328daf 0x162c2fb82e10bb1 0x205c47488ab0e1a) (w 0x9ba385c5ff13be 0x7140994717803a 0x1cb615c82ea8e33 0x263a398c32f1105)) (q (w 0x2448d481b800e 0x280640b867a919b 0x199251ac8370b19 0x28de10a86658c22) (w 0x27ea51cc3630939 0x2fc33c4a3b86ba 0x26a620a89a8947b 0x28fe2d484170b59)))) (q (q (q (w 0xee41d9804106e9 0x290e04f86129483 0x1852522c0f7014a 0xbf43444a478586) (w 0xf645124a49860a 0x292e04083fe944b 0x1b6a526c50b0b59 0xfc0d54a4f8c26)) (q (w 0x294e50082ee94a3 0x200e17788030bb9 0x16aa52ac6130d59 0xf645264a5787b2) (w 0x61c4414a4d840a 0x1c762b9871c94b3 0x110251ac5731469 0x18e40794a5b8642))) (q (q (w 0x1c6c2fc4a5d9026 0x15cc1a7861e94bf 0x298650082ea8c3f 0x1592531c1c30b01) (w 0x26c2194a6593d6 0x29a6102826a94cf 0xc14535c2fd1389 0x29be34786e694db)) (q (w 0x220a538c6d30db1 0x1622441c57b0af2 0x15cc2c44a73906e 0x184c34b830c94eb) (w 0x29e61a3849c94ef 0x10f2532c36714c9 0x21f44cf4a7b87b2 0x206a43ec5fd058a))))) (q (q (q (q (w 0x7c220481b8102 0xf9e4a583e6933f 0x1a224e0c34f1381 0x21d42784a7d80a6) (w 0x2a061e2872494ff 0x17d2541c11905d5 0xf6421d4a858ae6 0x1fc42468a8785f6)) (q (w 0x2a2618a852e8fe3 0x289a545c2c30255 0x14542b24a8d8a2a 0xdfc1be83a4951f) (w 0xc400786129523 0xfa2549c3a9074a 0x2a56218843500ea 0x1d41f48a930d59))) (q (q (w 0xf9254bc431086a 0x1ee2cd859900f6 0x287e1d48a1f0749 0x156254cc2fb087d) (w 0x1ba254dc38506fa 0x21bc27946e98c2a 0x2a7643b84f290df 0x127254fc5b11509)) (q (w 0x237405b4aa186da 0x2a9632681429547 0x14c2553caa10015 0x2a92554c5390672) (w 0xe245184aa58c22 0x10fa555c515151e 0x24c41574aad8642 0xc5c17c49318562)))) (q (q (q (w 0x2ac633d82ee955f 0x1272559c1a7055d 0x2ade25f8ab586c2 0x2ae60fe828110c5) (w 0x280615d8a0110e5 0x10c255dc0a51389 0x174c2fc4abd8606 0x233604088cc957f)) (q (w 0x7f41744ac18802 0x16f42dd88830502 0x1622561c5fb0bf2 0x10fa562c3c10af2) (w 0xdcc24e4ac7862a 0x2b2e12486fe9593 0xbe2566c22704d1 0x298a567c4c50986))) (q (q (w 0x298e2b2856f0726 0x6c431f86510325 0x287c34c86428327 0x194618b843e8c7f) (w 0x204a108c2110b39 0x29bc2a4461b8c36 0x2b4602480fe94df 0x14c4297802102b5)) (q (w 0x9b4120823095a7 0x27c21b4ad584de 0x119c17c4ad787c6 0x152c2974ad988e2) (w 0x2a262a58a8895b7 0x2b76258844509e1 0x2b7e29783371425 0x11e623e847905f1)))))))) (q (q (q (q (q (q (q (w 0x11f620d838f0fe5 0xbaa3f9c2930265 0xaec4394ae18576 0x2b96308864c95c7) (w 0x1a72573c5850bf5 0x1340298ae98c26 0xc0c56b83a9143e 0x18343278190943f)) (q (w 0x1cac382859895d7 0x2bbe29d852e95db 0x9ba47dc8fb0015 0x9442e44af1844a) (w 0x2bd647986ba95e7 0x23ea57bc2250015 0x8640994af99566 0x2af257ec14f15f7))) (q (q (w 0x16a2397c72f07be 0xff42d64a199432 0xf142b989f6957b 0x1a7c43f87f093ef) (w 0x2bfe1c782f88fe3 0x29d2580c2270559 0x8842d54a75878a 0x2ba41ad4b038b86)) (q (w 0x169c52585a886b7 0x2ba628a8a889497 0x14ba582ca630939 0xd7424e4b078636) (w 0x2c2e1af82f89613 0xd62586c31d087d 0x299a34cc6430d32 0x9c42f74a67889a)))) (q (q (q (w 0xd9c5824b0f8b5e 0x2c4e12882ac9623 0xeda58acacf0939 0xdac2b78b17807e) (w 0x2c6e18883b29633 0xc2a58ec3670939 0x149417880170d26 0x1a4e17886928617)) (q (w 0x2c7e0fd81fd0c29 0x4e62a181390a49 0x21722a1c0a701ed 0x1a3c3834b218466) (w 0x2c8e1c4896c8e0f 0x2c9611f840d0e0d 0x10f2593c36b076d 0x17042d34b2987f6))) (q (q (w 0x17d2596c3ed1657 0x127a592c5fb164a 0xd7c1d94b2f87fa 0x2cce05389ca9663) (w 0x260a59ac22b0561 0x188c02d49838712 0x2ce60528b378c16 0x16a259dc2050b3d)) (q (w 0x133c27b4b3d840a 0x11041d88498967f 0x2d0e1f9849a9683 0x28525a2c18f0abd) (w 0xff424d4b4782b2 0x56418f85369693 0x2d3620984029697 0x20ba5a7c31b087d))))) (q (q (q (q (w 0x2b6a5a8c52f0682 0xe4417c4adb8622 0x17742c382ee96a7 0x21d4400867b09ee) (w 0x161e409872b102e 0x11a2eec3130771 0x72607080e30392 0x10c25aac3df0865)) (q (w 0x216c1564b5787be 0x2d6e187843a96b3 0xa8a333c6670d21 0x16ec4414b5d8c3a) (w 0xe340234b5f8b7a 0x2d8e28a882e96c3 0x145a4fcc9f90b95 0x2d960d181eb02ae))) (q (q (w 0x2d9e306864f0329 0x8ea5b4c1a1055d 0x59c0dc8383081e 0x10fa06ac0d701aa) (w 0x140407e40d788de 0x11041d8849e8373 0xa0c3d5423b87f2 0x7c4be843e8707)) (q (w 0x110c17d88c0881f 0x230626c843d0882 0x2b8a5b5c1a30561 0x15ba571c4a710f2) (w 0x104c41a4b6d8a2a 0x25ec18e8b6f887e 0x15142a3888296e3 0x2dd603083b696e7)))) (q (q (q (w 0x184a5bbc2c91255 0xbaa5bcc0c3018e 0x17e25bdc27f0582 0x2df616082eb047a) (w 0x2dfe0f881f50c19 0x18425c0c969087d 0xbe25c1c0c50192 0xbaa5c2c4c9098e)) (q (w 0x4aa13ec2b504fa 0xac25c3c1f103ea 0x1daa5c4c2af0486 0x1af25c5c4c9058a) (w 0x142c5774b8d87f6 0x107420985a695df 0x2e460d182ae971f 0x7b25c7c515171d))) (q (q (w 0x106c4b54b938042 0x2e560a5853092d7 0xdc25cbc0690771 0x15bc5ccc5670716) (w 0x2e7611582ac9737 0x38a5cfc2d31025 0x14f44014ba1810e 0x208c293480383f2)) (q (w 0x2a3c28a89ea9047 0x8842e185a893d7 0x2e9600f843e9747 0x79a512ca250d75) (w 0x138407a4ba78296 0x11d43af4ba9817e 0x14e25d5c277115a 0x1b842924bad826a)))))) (q (q (q (q (q (w 0x2ec6106859a975f 0x166236fc6df0b31 0x76a491c80f1246 0x106c24d4bb38cbe) (w 0x9dc49f4bb585f2 0x90c165493f8bfa 0xbba5dcc1c5176f 0x2d3421f489b9136)) (q (w 0x127420a8afe969b 0x91c1164aff893e 0x4ca5ddc5ad0b4e 0x20cc1dc4bbd8386) (w 0x2efe1fc895e9067 0x16b25e0c3f70b59 0x2f0e1fb85a7048e 0x24c25e2c1b3123d))) (q (q (w 0x26dc5da4bc78342 0x2f260aa826c976b 0x21225e5c33515fd 0xee41db831b0086) (w 0x226e13b889a979b 0x14bc29c817102b5 0x2dbe5b78440979f 0x1e92527ca4f0a25)) (q (w 0x104c21f4bab9756 0xa7a5e8c31d12f6 0x159232cc1db0cb2 0x24e24f0c56f13c2) (w 0x2f2c1db48939126 0xc5417c4bcb8776 0x2f5618d8bce97a7 0x574097816d0e25)))) (q (q (q (w 0x193c306471395aa 0x1676490859c97af 0x97a5ecc65f03b1 0x188402c4bdb841a) (w 0x7e451940598c12 0x259c41986bc8c43 0x195c0ec48338636 0x28ce08189048caf)) (q (w 0x110421e801f12b9 0x2f760e5858092bb 0x2f7e389801d15a9 0x14e254cc4431531) (w 0x17625f0c01d003e 0x81437b4be38b62 0x10f418a8bb497cb 0x17f432c4bb58882))) (q (q (w 0x24144498a328cb3 0x224c11d88fc9127 0x1cf2449ca331272 0x77439c48fd8576) (w 0x135c4498740920b 0x100420a849c9127 0x224c3a24939893e 0x1c3e38785f69127)) (q (w 0xa7a519c13d0fb5 0xaf616a8207057a 0x1f5a16ac06511e9 0x14342cd47d78b62) (w 0x159c1c5856e97cf 0x2fa602b87368717 0xc0c1d44beb8e7e 0x196e32d81de97db))))) (q (q (q (q (w 0x2fbe16e82d90ef9 0x1e925f8c0571029 0x29c2194a339466 0x25264a4873897e7) (w 0xe9a5fac0970ffd 0x2f741574bf7878a 0x17ba5eec38b0ace 0x19025fcc33d067e)) (q (w 0x2fee15d8947928e 0x6445fec6110ca5 0x1cdc16d873a97ff 0x1bee02e86fa9803) (w 0x4ca3bdcbef0ef5 0x65c1574bef832e 0x301632285129807 0x1cda387c70f0bb1))) (q (q (w 0x54c1374c0785a6 0x16a451f824c9813 0x303655483229817 0x14e2607c33b0051) (w 0x14542984c118a2a 0x92612482aa9827 0x30560b9816d03cd 0xbec29c4c178266)) (q (w 0x306e20a83fe9833 0x6b260ec2cd0e79 0x1ce260fc1ed0336 0x1bf41574c2185a2) (w 0x30960998c23832e 0x1cea613c6fb0205 0x9041244c29859e 0x30ae0cb87388493)))) (q (q (q (w 0x11763ec845d0eb9 0x179621e85e50b4d 0x1442616cc1f0265 0x30c630a8c2f8db6) (w 0x257a619c34f0749 0x78c1584c3587f6 0x40c614822504de 0x40a614cc1d184e)) (q (w 0xfbc17c4c3780c6 0x30866148c209873 0x1dc2614c90f0265 0x1f123b8c4a70972) (w 0x16c43a54c3b8b62 0x30fe0b98912987b 0x1e9a620c3030f3d 0xc0c3d34c438a1a))) (q (q (w 0x311e16d8736988b 0x11a624c0fd1801 0x68c5cd4047872a 0x312e0d1856e9737) (w 0x1e8a52bc5af14ad 0xbd42684c4d859e 0x1dc44754c4f85e6 0x23ae2b9878a8ee3)) (q (w 0x2f84628c15703d5 0x300e0e58c0298a7 0x59c11c837f0e61 0x17dc2fa8589036e) (w 0xbcc1ea47318b16 0xf1427a43d387a6 0x315629e858a87ab 0xb3c4f94c5783f2))))))) (q (q (q (q (q (q (w 0x124262cc4e91126 0x1b7c2914c5b869e 0x29ce2b98a728dbf 0x17b40bd83410aa9) (w 0x317e0c5855a98bb 0x2012630c4a70f09 0x14c21a0c341066e 0x15545694c638a9a)) (q (w 0x319e096819b18cb 0x31a6191800707fd 0x9b243dc87b03b9 0x9dc5294c6b8bd2) (w 0x20942ff4c6d8232 0x11443aa48258a1a 0xbd45164c6f8f56 0x1d6422687ba945b))) (q (q (w 0x31ce37a858898e3 0x2e25e6c0611799 0x5c40f54025804a 0xdd43fa4c7582ee) (w 0x126c3b84c7785e6 0xbf45374c798942 0x31ee42a873694df 0x39263ec3c50f3d)) (q (w 0x15c3cf438d871a 0x1a44025861298ff 0x25ae235896a9903 0x2e825b0c03d16c1) (w 0x13945f94ba1858e 0x2d5626e8b5497e7 0x213256ec4d715b9 0x139456b484d89c2)))) (q (q (q (w 0x9f6166827c95af 0x2e7a2a1c4e50a85 0x137c3974b9f89b6 0x2f360028bcc8e5f) (w 0x29ba310c2cf0c41 0xbcc51d4a6f8606 0x27de26c89f69477 0x24a2571c4d515c5)) (q (w 0xb34500492985a2 0x226e167889a9403 0x31b25fdc2cd17f5 0x13945224c6d859e) (w 0x200e1688802948b 0x287a36bc4e70dad 0x135c5334a1f89ce 0xb5e16b884c89af))) (q (q (w 0x150a26ec4dd16ad 0x13645fb454385b6 0xf5626c83d4909b 0x2a02533c009178d) (w 0x137c4e04a8189b2 0x255e51f89569383 0x126a5abc15315a9 0x14545084bc78942)) (q (w 0x14342924a11900a 0x320e1b38bca97ef 0x149a642c87509e5 0x4d40f54c878606) (w 0x1b6c2894c898092 0x3236192843e9917 0x2552501c2891405 0x156a647c6cd1156))))) (q (q (q (q (w 0x31dc1934c918ae6 0x324e0f48738864f 0x32562988aa90aa9 0x6a264bc5a50a31) (w 0x32662b385650086 0x9b2374c6e90a91 0x54c0054c9b82ba 0xe2c2c04c9d84da)) (q (w 0x14f43f64c9f8ace 0x14f43f54ca18fca 0x303429c4ca38fc6 0x141b5883a981b) (w 0x146c2d2849e994b 0x1f445aa87ca994f 0xd3c2af4ca98fbe 0x32b616e87369957))) (q (q (w 0x25e2657c2271815 0x105c2e44cb18992 0x1e1416d87a2882f 0x32d62d887aa9967) (w 0x1762637cc6f0f41 0x22dc3d44cb78a7a 0x18a265cc5710ae6 0xfdc2d346298006)) (q (w 0x323e64783d49977 0x259204ac0950c25 0x2bea303c9550c0e 0x32f615882af0592) (w 0x32fe0a68afb04d5 0x25b2660cb1f0d21 0x330e21e8441066e 0x331628b83210a6d)))) (q (q (q (w 0x4ca663c01d04d9 0x24842cd4cc9829e 0x327c0e385669997 0x333e1a3849e999b) (w 0x9b25e3c3d9178d 0x19da57ec26b15fa 0x295c2fc4cd18e3e 0x1b0438d8a57891e)) (q (w 0x1e02669c813102e 0xc0c54b4cd58606 0x297e40b8a5e952f 0x220c5b9844f0bad) (w 0x335e10682608baf 0x1b42124c249182d 0x1a941d54b139626 0x12541d94c179026))) (q (q (w 0x4f43cf4cd98876 0x4f43a34cdb8f82 0x62c3a44cdd8e76 0x1efc1a787d099bf) (w 0x29c04b875a99c3 0x2f6e1668bda8eb7 0x30606080cb0ed1 0x338e26f84e10f01)) (q (w 0x1d6c3aa80990f41 0x1e86376855c8eb7 0x76a672c10f0e89 0x2f6432046478c8e) (w 0x1eac09e87e697b3 0x26dc661849a99cf 0xdfc3444ce987ee 0x33ae1958079080e)))))) (q (q (q (q (q (w 0x98a676c2cd0bfd 0xbc5e24cef814e 0x27ba678c1dd03b2 0x325c15849ef859a) (w 0x325e24f81a70ade 0x18660fc861918ad 0xff415885631371 0x67c42249b9965e)) (q (w 0x107620e824c908b 0xbaa679c1f905d9 0x9b267ac277021a 0x82c1324cbf997e) (w 0xe5e1cb858099ef 0x33e60b2823d0255 0x32a267dc0570f7d 0x15cc62f4ca98d66))) (q (q (w 0x294e13c8a5298bf 0x16aa3f9c2910fe5 0x24f43104cfd844e 0x20421e493d84ee) (w 0x25fe098897e99ff 0x1a3a680c14903d5 0xb045234d038962 0x341658f8708948f)) (q (w 0x652683c22b1579 0x2b9c30d4d09805e 0x12d4258869095cf 0x8f468285be9a17) (w 0x2cf62d78b3c9a0b 0x772686c36d0add 0x2102684c1d91a12 0x11644ec4d0f995e)))) (q (q (q (w 0x340e25a8d0293b3 0x1442688c15904d9 0x16f46184d138db2 0x55c50a4c318b62) (w 0x1ba60b486e8942b 0x7640ed80110289 0x345e10f82ac9a2b 0x55464a817b1791)) (q (w 0x6bc0994d1990da 0x347600a81429a37 0x347e2988c751929 0xaf2690c1a10561) (w 0x17442fb4d238302 0x47407e45d18b16 0x17642f9858a9a4b 0x18343248d148be7))) (q (q (w 0x14f409e85249a2b 0x24cc0d281e89a4f 0x34ae377855a9a53 0x9b2696cbe11819) (w 0x34be2988c9502f6 0x6b21b6c36d192d 0x54c0f54c9780ce 0x744cc4d3180ce)) (q (w 0x34d606386049a67 0x1454631c14b18c5 0x15cc6958cec9a6f 0x2d765ae86409a73) (w 0x136e26d811114c1 0xffa69dc32d0a45 0x295a69ec5ad147e 0x28ea52bc8ab1186))))) (q (q (q (q (w 0x340c0954a3b879a 0x350625f8b089a7f 0x18126a1c13503c9 0xf1c6604d458146) (w 0x351e16688169983 0x250a6a4c6490c19 0x4dc12f4943859a 0x82c4f8427b84f6)) (q (w 0x9926a5c2cd0186 0x247a6a6c1df01e2 0x353409d8d4f826e 0x27c414f80c7057e) (w 0x19bc32f82bd1a96 0x352e16686410c3a 0x353604e80a3123d 0x183469ac0c31a69))) (q (q (w 0x351604e8d449aa3 0x251a6a9c45909e1 0x18424a3c2cd0316 0x7626aac0510096) (w 0xcc42a44d578306 0x6dc0de858d0b16 0x15263ad8782836f 0x295a3c1cd550255)) (q (w 0x2de252bc4a70196 0x302c1354d5980a6 0x356e4998bca9817 0xb34065889d14ad) (w 0xbc435b8460913b 0x6fc0e3856a85e3 0x1ade0c5829e88c3 0xa8c14f80771641)))) (q (q (q (w 0x14342cf4a57859a 0x357e1a383b49abb 0x14344ef86ed0abd 0xbfe17f85229ac3) (w 0x28226b1c1f91401 0x51c13641bf837e 0x359613c876a9413 0x85a6b3c3df0ded)) (q (w 0x129c3ec46658cca 0x35ae5c1812a9ad3 0xab415881c10595 0x182c31380d09adb) (w 0x35be03381ea8c4f 0xfa4068862d0d59 0x68c39c40d180f2 0x35c60f587388c5b))) (q (q (w 0x7bc024813503aa 0x199603b86649ae7 0x31426bac1a30e91 0x29c39d4c5180ce) (w 0x35e625387429aef 0x1ce25d9cbb30c81 0x275433c4d7b83ce 0x15f42b549d5814e)) (q (w 0x35f6162876e8afb 0x18326bfc3030a51 0x308c39c4d8184e6 0x13402986269b07) (w 0x361e16287349b0b 0x7b22bec19f0af9 0x19e439d4d8980ce 0x3636225874c9b17))))))))) (q (q (q (q (q (q (q (q (w 0x1cfa6c7c4b90e69 0x22c41584d91878a 0x36562a685369b27 0x1d2a6cbc0511705) (w 0x22c439c4d998442 0x297e2538a5e9163 0x1d5263fcc7f0ef9 0x1cca1c1c92d0706)) (q (w 0x26c3a84d9b8136 0x1cca6cec4290eb6 0x279c3a14d9f889a 0x368e46587389b43) (w 0x233a6d2c05701ed 0x10b42474da783f2 0x20dc2c74da98d82 0x36ae1be89d0906f))) (q (q (w 0x3202451c13d1145 0x18243124c8180a2 0x9e43a640ab8156 0x36b60a88aa88c4b) (w 0x207c4098da914b9 0x1acc24384329b53 0x121e409881f14ba 0x1d346d7c2790e75)) (q (w 0x27f60fc89fc9b63 0x133e4fe84cf07a9 0x12ce25b84b30d21 0x297225bc0cb1b51) (w 0x21ec5f64da98196 0x8144f7487b827a 0x36d60a7826c9b67 0x2d7431c81d305ad)))) (q (q (q (w 0x32c15d88131402 0x36de69a8b7e83a7 0x36e63e480a70f45 0x2ea26ddc0c50d11) (w 0xcb41864ba98c72 0x230c1bd84909b7b 0x36fe25289df0c36 0x19726e0cb8301e9)) (q (w 0x291c685465d990a 0x370e2a1873a990b 0x1e726e2c0cb0e79 0x24bc3f54dc78196) (w 0xa1c10e826a925f 0x372e19887069b93 0x74a6e6c1f914a5 0x142c60c41d385a6))) (q (q (w 0x373e0b685309833 0x1ce26e8c20d13dd 0x45c39a4dd397d6 0x354e1e18d529bab) (w 0x1f0a643c13d190d 0x35943bc4dd78ae6 0x1e7c13c87c69acb 0x224616888909bb3)) (q (w 0x376e10683df0b3d 0xed26eec4a70fa9 0x54429c4ddf8092 0xf761ee868882a3) (w 0x124a152c18b0549 0x1cda6f0c0c906aa 0x379639d8de38a86 0x379e3da8cb70f71))))) (q (q (q (q (w 0x1cd266fccdf0e79 0x9aa6f4c7370216 0x15c3bf4aa39546 0x4d40bf4deb8f5a) (w 0x6042b8884282ff 0x1c7638e87769087 0x37b608881190ea1 0x2662268099090d)) (q (w 0x42e087810b0e9d 0x42c3a881150ed1 0x45625c876e8217 0x17ea243c44d0ec1) (w 0x108c04647699bae 0xc326f7c0df01ca 0x24cc65246938d26 0x37ce28a8d0e9be3))) (q (q (w 0x127424f85a514c5 0x1104010895e9beb 0xf144104df784da 0x37ee4308a269bf3) (w 0x1d0a6fecb51087d 0x37143a14dff8196 0x380e2d2843c9c03 0x37f2403c8070881)) (q (w 0x20b41dc4dfd8636 0x242e40b890a9c0b 0xc6c41a4e078a7a 0x205c2f88c729c13) (w 0xf1429e88291502 0x2d420c88dc98e7 0x572705c26b087a 0x14f441b4e0d8042)))) (q (q (q (w 0x1d242b98c54906f 0x38462b987289c1f 0x384e3ab844d0f5d 0x2c593c05f164d) (w 0x3446688800a9c2b 0x40a29ac5a50a69 0x7341cb4e1780be 0xe5e1638d16839b)) (q (w 0xa8268bc2551b39 0xb3415142a1859a 0xa7e166829e8547 0x2fb2429c2cd10a5) (w 0x137c6194bed89c6 0x36762708de09867 0x33d2589c2191625 0x13644ec4cf5859e))) (q (q (w 0x26e611589b893b3 0x228a4eac2db13a9 0xb646e648a385b2 0x27c616689f09b9b) (w 0x294a49ec2d91279 0x4a40db4a53859e 0x6de2738bf08253 0x305a5aec2cd16b9)) (q (w 0x135444e4bf189be 0x305e28a85a6913b 0x335a677c2db19dd 0xb444234cd7859a) (w 0x9ee16c827a908f 0x28aa26cc4d91aa5 0x137c62d4a2b85b6 0x1ade16686b698b7)))))) (q (q (q (q (q (w 0x1862152c2cd0549 0xb4c26d461985a2 0x135626a8a5e89b7 0x21ea0dbc2dd036d) (w 0x138c54b42dd85b2 0x105417b8ac889c7 0x2d3243dc7fd0802 0x1c9252fc99f003e)) (q (w 0x15cc3ee47259b22 0x2b2666a8788952f 0x23d25a6cc550e99 0xc0c3e94cd5998e) (w 0x327a6a9c43516aa 0x1be44074de18396 0x143449146f998aa 0x1ebc22587b29247))) (q (q (w 0x242c4de8ca08f5f 0x32865e48738937b 0x1dca6f4cde90e89 0xfb421e4107820e) (w 0x286c4bc843c8ee7 0x1cc644187309437 0xa8270cc3f7092d 0x14d41374e1b817a)) (q (w 0x2b1c17c453598ba 0x192c00081449c3b 0x1ee20a2c63d10ba 0x4d40d64e1f8f5e) (w 0x38861e28bec835b 0x1d5a401c2831005 0x2c4c4ab4e238232 0x2c4e11389d70a2e)))) (q (q (q (w 0x2636113898d1331 0x15ac1db81c711dd 0x6941b5806103d2 0x9bc0408ad4838f) (w 0x3896274860291df 0x389e0c082b31251 0xbb2714c2b1055a 0x2cfc2c746578cae)) (q (w 0x38ae1b389e0967f 0xac2686c1a51a19 0x142c38a4e2d844a 0x16b42d7813504e2) (w 0x1c562d5826f04d6 0x1e22717c1110f01 0x24940584e318222 0x14f438a4925816a))) (q (q (w 0xaec2538ae68e2b 0xb3440b871b1402 0x38ce15b861495cf 0x20ea55ec2291579) (w 0x104c6464e3586ce 0x2c5a646c40305ea 0xf7c6ae4b178086 0x38de6108c069abb)) (q (w 0x279a646cc8d12bd 0x33346944e39859a 0x206c2d64d29834a 0xb345704e3b8452) (w 0x261e141898695c3 0x12c71ec09f123d 0x2449c4e3f80a2 0x23ee5b488fa9c83))))) (q (q (q (q (w 0x9aa721c81b0935 0x206c3894e458102 0x2c4e589800a9c8f 0x2a724c1b110b9) (w 0x16944c74e4b9166 0x393e08c87329c9b 0x31ec728c10501f9 0x39564d484ca9ca7)) (q (w 0x395e157803f0205 0x22721eec3e307b9 0x20ea44ec8810576 0x39661b4806112c6) (w 0x396e39b84e50e81 0x224a72ec9510e81 0x81435b4e5f8c02 0x4d433d826f0ce6))) (q (q (w 0x62c2fe865705da 0x1e2c27287cc9cc3 0x1e1427387bc9cc7 0xae47304ce399c6) (w 0x396c4ac899c9cc3 0x196615d86589ccb 0x2f0c65d84650b95 0x399472f8893134a)) (q (w 0xd745ef83b49787 0x399e4bc889297bf 0x1c73383cd17bd 0x10fc44985171786) (w 0x325a5efce65063a 0x145ef8c9782a6 0x10fc1f58aae97bf 0x39a64498979087a)))) (q (q (q (w 0x1be2401c8030ea1 0x1f0c61d857303f2 0x1f02401c80309ce 0x1cfa735c78909ce) (w 0x1be2736c73709ce 0x1e2c2b981f9031a 0x4343ac46f98f1a 0x200c37c84e71cdf)) (q (w 0x200e5ef8e6c8df3 0x1c043a58c3d17cd 0x1fa25efc9370e1a 0x1c343808bdf0dee) (w 0x26043f24bdf926e 0x9c4102874d17be 0xed44b88cc704de 0x397c73383cd06ba))) (q (q (w 0xf6444985171786 0xc7421f844312f6 0x1be446347e59cca 0x2f9a37cce6b11aa) (w 0x25c63c6878b031a 0x1f0c3e28c3b17cd 0x1c34380897109ce 0x9b41028271126e)) (q (w 0x11bc37c81531812 0x397c46a88930886 0x139c61d46f99cd6 0x1c0440089710bb2) (w 0x14f4423867b0cfe 0xe1c57f497191aa 0x12fc17981050a12 0x25c446349819126))))))) (q (q (q (q (q (q (w 0x9c44c089191cd6 0x9bc13682050432 0x1be421f8021003e 0x397c40187e51cd2) (w 0x1be628b8bc31cca 0x103e449840f0205 0x1be23f2c021087d 0x14e2207ce65081e)) (q (w 0x296c19083f70a36 0x103e732840f02b2 0x103c4498ab71cd1 0x22544fa440f9cca) (w 0x103c72e46f99126 0x10fc1f68aae9007 0x231e4498979087a 0x138639b84e10e85))) (q (q (w 0x21a43ea4971881e 0x137c43487c29303 0x137c3e048699302 0xa0c43449818fa6) (w 0x35c21f89970886 0x7e40818893003e 0x397c4ca88030e72 0x30dc207898112e2)) (q (w 0x25ea434c97112b2 0x25c60038bd10806 0xbbc34088e91c1d 0x1c52f46818506) (w 0xbdc1af86f894bf 0x2abe0818ce28df3 0x6a464f4bc3881e 0x9bc06b85a512fe)))) (q (q (q (w 0x7400f899f1332 0x144498bc3198e 0x200c46386f91cbe 0x231c37c8ce3186e) (w 0x1be64348803081e 0x1be44b88a5f155d 0x1f5a37cc803081e 0x344226fcc3b09be)) (q (w 0xc840ac80050a6a 0x224c55684650806 0x1be452d8007081e 0x62c32c440f9006) (w 0x139402487ef0efe 0xda43ca87411076 0x38ec4c782050016 0x302a29ac40f131a))) (q (q (w 0x14d472c8601104e 0x145c731840f1126 0x1966207800a8a6b 0x145c55e85351c2e) (w 0x8a44c74535933a 0x1c5237cc40f0016 0x2c3c4822907fa 0x18043a087cf09ca)) (q (w 0x103c71a86f900d2 0x127a272c8930a6a 0x13940308df11c9a 0x14d42078e3506ce) (w 0x180451344e5933a 0x224c45d8497097a 0x257c1fb8abd081e 0x145a29ac3f7081e))))) (q (q (q (q (w 0xfdc44985351436 0x14d627084e589ca 0xf3444a83ed12b5 0x936232824c8df3) (w 0x1c5611483fb0b59 0x397438a8e170015 0x1e5629a840f09ca 0x1ee43f58e610ef1)) (q (w 0x20e412685aa8f9f 0x224c11483fb1652 0x145c37c86011c2a 0x397420788930f2a) (w 0x265a126c53509ca 0x3f4082811f0d02 0x2654557805d0fde 0x260444985fd0c02))) (q (q (w 0x39744af83fb0016 0x13941268ce3081e 0x14d449981028a6b 0x39744af83fb0016) (w 0x13941268ce3081e 0x169445a898e8a6b 0x257c1fd800b0a6a 0x934671840f1cba)) (q (w 0x15cc30c424d89ca 0x258461c895a89cb 0x18664c484968a6b 0x399a340c35d0a69) (w 0x257c340849d097e 0x224c32c83f91166 0x176232cce5b081e 0x1e563868681987a)))) (q (q (q (w 0x213c32cc65909c1 0x12f44b082f88faf 0x224c3eb8803897e 0x139c3e247d79cb6) (w 0x1e2c27387c2904f 0x209e413878c89cf 0x11b446a85b11245 0x1b7a434c8930886)) (q (w 0x180446a853d0b62 0xf64434843f05f6 0x396c207889312be 0x139c12688270a1a) (w 0x2992273c7d71cd6 0x14644498b19079a 0x139c32c8e6d049a 0x106405944e789c2))) (q (q (w 0x12741fc88308cb3 0x390a36fc95f0206 0x213c207800b1172 0x6e427347d789ce) (w 0x26743ebc8930fae 0x4b44bf8c9a904f 0x1c4c4c78e57176e 0x47c08e800b116a)) (q (w 0x209c4af80fd07f2 0x93420788930fae 0x1c4e449860109ce 0x33fc4c747d79cba) (w 0x103c44988b912fa 0x1f3e3e7879a904f 0x139c20788270015 0x1f5e2738e170fae)))))) (q (q (q (q (q (w 0x14f417d88230bb1 0x14144ca843f09be 0x137e44688930c02 0x14f42938a99126d) (w 0x19fc400867b0dba 0x3f409a84de8dbb 0x204722826f04e2 0x22344c0895f191a)) (q (w 0x93427387130fae 0x7e40ee424d881e 0x7744a9875289bf 0x19ec33f88091002) (w 0x1f3c09a82ef0a76 0x146c13782710a5e 0x391402483b1119a 0x1fbc1b383fd0102))) (q (q (w 0x40c082811f023a 0x3f445c849d0936 0x18043a0884f0016 0x396c20788930bfa) (w 0x6e444944e7849a 0x267472e8e5b09ce 0x20bc403851a8373 0x11b423589791662)) (q (w 0xc6c1dc8041169e 0x9342078893110e 0xfe424d44e78372 0x1f3e2738e6c8e27) (w 0x20c23ebc1f90b15 0x25f4403c49d1166 0x6e420781031126 0x13ec70e48238f9e)))) (q (q (q (w 0x3f441184bf097a 0x6e412688930f9e 0x2252273c4e71322 0x25e45a747cf87d6) (w 0x224c2738823879a 0x209e72d824d1cda 0x3f428184ff100d 0x139c20788930206)) (q (w 0x224c4118991104e 0x6e60dc84e7049a 0x9362fe88ff0bed 0x224c207c35d12f1) (w 0x125c21c83b289cf 0x139e73684e70873 0xd7444985350015 0x39b44278b0d093a))) (q (q (w 0x1862273ce5b09ce 0x224c27383cd1cce 0x224c27387cf1cda 0xda472043cd9cda) (w 0x13841e68e5a89cf 0x13fe68b8548879b 0x1e6c1628ce71121 0x3362281c1b90ef2)) (q (w 0x12f425f84f912d2 0x15261e68e6d1126 0xf3473688851125 0x1cca1e6ce5b0a92) (w 0xf34270454988ee 0x289c4c18a62879b 0x30f444b44e19352 0xf323cdc5fd0c33))))) (q (q (q (q (w 0x224c28287cf81fa 0x208e0dc8dae900f 0x1e6e08282c50f35 0x15cc287807b0fd1) (w 0x190c12686450d56 0x9342bc85cf0a7a 0x1c0440086810b9e 0x2724162867b0cfe)) (q (w 0x117c24184290bfa 0x1ee082879b08ae 0xb14126c5b10499 0x1d8c3b284578ae6) (w 0xf3408f810500f6 0x47439a89a51126 0x208c1e688930a12 0x1d344498985100e))) (q (q (w 0xfac55b82f880f7 0x201c03d8893087a 0x1cd203dc99d1322 0xe0c4e4445f8226) (w 0x224c2fe8105023e 0x244233fc3cd0372 0x1ddc3ba85730a7a 0x17f461e8901058a)) (q (w 0x1ce45e6800a8d03 0x1b74423479b8372 0x1d1c0dc873b027a 0x1cec08f892d020a) (w 0x14145a781b9079a 0x21f43bc46dd9126 0x7e436e87d90fd6 0x4740828b290f36)))) (q (q (q (w 0x224c2828b0d079a 0x12bc34046dd80f6 0x30f46c3870e895f 0x1a063a3853d0ae6) (w 0x1a043bb84af0fa9 0x24b45a786dd0e9a 0x41408e811f0a0a 0x6e41e6873b00f6)) (q (w 0x2a257c7cf1126 0xd7c29a45059652 0x2c9c449896f0016 0x9343cc4681879a) (w 0x4141568e290566 0x15c42848cff0fde 0x2784531800b0092 0x2c9c1af83b70aca))) (q (q (w 0x14645868893079a 0x14d4449424d969e 0x24b412685028a6b 0xedc02489af0fde) (w 0x1cec340853506be 0x3f408e81050372 0x2c345a785050016 0x93644983cd164e)) (q (w 0xf3403d84af12fa 0x25d424e44af9126 0x12bc4c2843d07d6 0x10e2281c07b1126) (w 0x12bc4c28503081e 0x2a21cc07b1126 0x140e28b84af85aa 0xbe45a189590015)))))))) (q (q (q (q (q (q (q (w 0x2614427849d06ba 0x10e43a089511126 0x290203dc3cd00f6 0x1d04235830f049a) (w 0x254403d82f31126 0x1041b9424d9322 0xf34179849d0206 0x2a9a21cc8930a02)) (q (w 0x10f41fc84391cd2 0x11ac12682f30a02 0x26743e7889300f6 0x10e44b088928873) (w 0x4746c3446b80f6 0x2552282c893079a 0x2cf444b4535858a 0x26c2288505127e))) (q (q (w 0x1cec3a081050bfa 0x2e5c3a946818372 0x2c3b084e50626 0x41423586810ec6) (w 0x140c0dc811f0706 0x2d24257849d06ce 0x1ec1268501109e 0x1d341e684391126)) (q (w 0xb545cb8bce895f 0x1ec1e681b90622 0x141430c407b8872 0xb5608285fd08a2) (w 0x1d8c3b284570e9d 0x47c08e810505aa 0x19ea16ac893079a 0x1fac33f850d15ea)))) (q (q (q (w 0xb543f687790fce 0xd9c257851b00f6 0x1d04280849d068e 0x4742358439049a) (w 0x224c1e6811f0706 0x1ee1e680fd0372 0x15720dccbd31111 0x14d43db424d8ae6)) (q (w 0x397c03d42d58eda 0x10e60d0884880f7 0xf34449850701f9 0x92c047407b80f6) (w 0x1cca047c0b30172 0x1ec40b43cd88be 0xdbe1c4836e88a3 0x123c22bc9550fa9))) (q (q (w 0x117e03d88ab1186 0x1e2a235c1090e69 0x12be3c287811382 0x139603d80cb091d) (w 0x10fc281cba50649 0x41427a45058206 0x33943c3450780f6 0x228a2fecded0ebe)) (q (w 0x1ea43f1861980ae 0x1efa33fc07b0f16 0x4443ee46819c5e 0x117e53d845e8dbb) (w 0x1e2a387c1110f09 0x21fc62d474f8dba 0x316c14d89548ea7 0x1bbc360871b0aba))))) (q (q (q (q (w 0xb346768813102e 0x1d8a3b2c07b0ae6 0xaec22b47998232 0xf1453f87228f37) (w 0x334a391c07b0f36 0x1f3e03d82cd1b66 0x14541c989a909a1 0x25c3fc47e99556)) (q (w 0x28023f6c07b19ea 0xbd426547f980f6 0x2934246480785e6 0xd3c0c586b70abe) (w 0x1ec479887f0ce6 0x1ade72787448ce7 0x32c411c2bb0f9d 0x136c4558abe904f))) (q (q (w 0x20c603d89df103e 0x196e03d813d0cb5 0x15d626c857507cd 0x3952434c70f0fa1) (w 0x21f655585150726 0x17ea43fc0cb0f9d 0x21d406685bb0aea 0x12bc3e784d51156)) (q (w 0xb342c889df1026 0x1da2066c07b0f16 0xd3c3b245758576 0x277c45585750e92) (w 0x1d9603d84a1059a 0x141230fc07b0c3d 0x1e6a446cd25189e 0xb3425087650e3e)))) (q (q (q (w 0xbec619479b80f6 0xf6438d843b0d3e 0x22461e2861f12aa 0x2a0470885cf14e5) (w 0x302449c07b078a 0x1fa415d87cf111a 0x220a060c4a10f36 0x16ec55c8b850652)) (q (w 0x12842fd85f90b7a 0x277c45586410d0a 0x30415d807b059a 0x140c07d40c18e9a) (w 0x13645af4503887e 0x32c28287810f0e 0x1f3c2fd85f91572 0x277c45586410d0a))) (q (q (w 0x1ec166881310ea 0x140c3c744d98576 0x277c573889d020a 0x13643f0807b059a) (w 0x1284060880710fa 0x21f2060c7430f36 0x1d9457487e9170a 0x209c3c044d98182)) (q (w 0x180440385048a07 0xbfa3cdc0c109b2 0xa7c11b87070666 0x15942b5850b0302) (w 0xaec54084d5081a 0x1e1c1a383490726 0x139424684cb0f12 0xb3425083d9082a)))))) (q (q (q (q (q (w 0x140c21e807b0b9a 0x1b843b286010f36 0x277c395861d1186 0x164425084d90c82) (w 0x30603d80c1059a 0xbfe4aa86730e35 0x156453a82fb15dd 0x1a7c47988e91866)) (q (w 0x15cc1e2871b0e42 0x9aa206c34f12aa 0x1ec6a344d9851e 0x306060874289cb) (w 0x1ce2281c07b0fe1 0x13e406046739812 0x1e1c15d80cc8d3f 0x33641180cb0f1e))) (q (q (w 0x1e3c44e811113b9 0x23e406647218fc2 0x1334250873f0852 0x201c20d848110fa) (w 0x3363a180c10d3e 0x1d642ba811910dd 0x1f722bac07b0f7e 0x464571476585fe)) (q (w 0xbfc3b183c503f2 0x1f4217fc2bb0eca 0x9dc54147238e46 0xf1427886d50d0a) (w 0x1cec3a2840d0ec6 0xbfc39c85eb1792 0x11d42ba87230576 0xb34250887d019a)))) (q (q (q (w 0x1ec34f80c10886 0x106c47c8480819b 0x106e43f878685ff 0x106a240c07b0e41) (w 0x31cc718441b8576 0x1204166841b1c72 0x128439f82ff00f6 0x201c26687430886)) (q (w 0x336066869f0182 0x11d422186b71c71 0x30434f80cd0e8a 0x1d744f987d085ff) (w 0x110c16684a105fe 0x30406684750d3e 0x1ec39240c180f6 0xbfe1e287bc819b))) (q (q (w 0x269a20dc34f0d75 0x1e643ee4317862e 0x1ec33680f28903 0x19b604280b28aeb) (w 0xba234fc3c50f01 0x31643ac472183f2 0xe0c17747238f3e 0x1d9603d88ce8e4b)) (q (w 0x1e66368822713fd 0x23cc513850b0835 0xb5430f871b07b2 0x1eb43db876d058a) (w 0x1ec1c18a6085ab 0x23ac02b8e288f37 0x19f445587690bf6 0x1dda3e7c1f905da))))) (q (q (q (q (w 0x123c05f876f1382 0x300425789df1186 0x1e844ef47f180f6 0xb143bb834f0ae6) (w 0xacc15781811afa 0x1e6e03d8c490f36 0x348439c88d10f9d 0x89c00582ad0566)) (q (w 0x3f43cd8b29155a 0x140425080c105aa 0x1e6a3d0c4cd09f2 0xb543d085171a1e) (w 0x133428084a10182 0x140426643cd879a 0x1ec38f87688f37 0x1ec22f89de8f43))) (q (q (w 0x117c05f871c88bf 0x1aea22fc07b0e6e 0x38440fe86ed1862 0xb0c529834f13be) (w 0x35f416287790eee 0x1284624845f1716 0x302a22fc07b099a 0x89c137843f0a5a)) (q (w 0x26bc237851d08be 0x32bc705445f899a 0x145c21e83d90fe2 0x11bc268879b08be) (w 0x30416a83cd135e 0x14d222fc4a1099a 0x1ec084878b0e3e 0x1bb42d78a248e3b)))) (q (q (q (w 0xd3c4ef8e111382 0x1c743b787770e3f 0x1c7603d81051892 0x302c010852d0649) (w 0x1c74113826f087e 0xf3423789af08be 0x313c06084a105aa 0x105466142d5899a)) (q (w 0xb5616a83cd85ee 0x28ba22fc0c10e79 0x1a143924415882a 0x1c7603d880b0c82) (w 0x1dbe4cc87e51319 0x41408f81f90e3a 0x15b42d282b0823f 0x2fac0fc81db0302))) (q (q (w 0x22dc46886410cbe 0x47c03d83930712 0xe4c1c488b70e72 0x10f426684fb09a2) (w 0x1fa420a845f09f6 0x2eca08fc4cd05aa 0x15ac0c08beb03f2 0x117c45b88d10e72)) (q (w 0x105426883930712 0x3f403d82d5099a 0xb44679411f823e 0x47e08f874285ab) (w 0xb5220ac07b0e3d 0x375c2fa44d18cd6 0x1334300811e89f7 0x133602e8044823f))))))) (q (q (q (q (q (q (w 0x2d62110c22117dd 0x884156466b96d2 0x216c48d4221855e 0x1c7e0ac89988e3b) (w 0x28623bbc9c10fb9 0x1416282879b844e 0x185c5d582051291 0xf64395843d0b5a)) (q (w 0x145c3ed87a50eee 0x18643c347cf80f6 0x186603d87db0f4a 0x1f9627c8ac71709) (w 0x25923f4c11f0c06 0x21d437a83d505ca 0x1bc61e286f111e6 0x259401987530de9))) (q (q (w 0x1b6c32a8b1f0322 0x1bc435d855d0a22 0x15cc1e282c30582 0x1edc3d9834f081a) (w 0x10360e7851d0f5a 0x1f7420d890712a9 0x1fc62d282ac8ea7 0x6642a68cc50015)) (q (w 0xb2415881330342 0xfec2d287f1058e 0x1804206843d0333 0x2baa411c4a10b22) (w 0x156c16181fd06aa 0x2df417582ef0d76 0x1b3434288f31156 0x9dc27986d50d96)))) (q (q (q (w 0x1e7c3ac82cf0232 0x1ec3df87c31bae 0x209e19088588d9b 0x1140248d911181) (w 0xa9c26687531bda 0x209c335800b0566 0xe542d5822b0d9a 0x11d456c85e10bce)) (q (w 0x142c0e788230886 0x1644300840d0332 0x178c56640458942 0x6640228cfd02aa) (w 0x12842c88601081a 0x1f0c6eb855a808b 0x13360a58d948333 0x1b3619081570a71))) (q (q (w 0x19ac1648c630265 0x10340228ba30d9a 0xdbc06085910942 0x11608f87e90c02) (w 0x7e41e286f10c0d 0x1edc3d987390836 0x2a74310436f8f5a 0x1efc3cf87590232)) (q (w 0x1bac423440d80f6 0x1bae3ee8bab0836 0x32ac3d486210ec5 0x1b54365868511e6) (w 0x60408286eb09e6 0x110c28582af1bde 0xea2375cb9d00f6 0x1032378c07b078a))))) (q (q (q (q (w 0x128458087390dd6 0x11d42218b030c02 0xdbc21e8ad9072a 0x1fa430080450a16) (w 0x1bae25080c1023e 0x19f4411c8ab1649 0x1034340862108b6 0x1efc6eb879f0eb2)) (q (w 0xdbc3f886ea8cfb 0x1fa430080450a16 0x181a375c4a10182 0x1f0c3c981f91b22) (w 0x1a1417446078f7e 0xbec13886f10d4e 0x16942d0843b0bde 0x12452882b103f2))) (q (q (w 0x1ce4285875301fe 0x7e45f589288de3 0x10f42d282b10302 0x37b439c80c106de) (w 0x1fc6250850b0ea6 0x7e463d8beb1c51 0x1fc414985ef0b42 0x153440587390de2)) (q (w 0x142c060836f0c0e 0x53c13442938942 0xa4c378c2271406 0x1284060850b06de) (w 0x103406687528527 0xacc149844308ea 0x1bc4405873901ba 0x1bac16482c70266)))) (q (q (q (w 0x47c300850b06de 0x1143f484a10182 0x388c23a8502819b 0x15cc4b284cf0dea) (w 0x1ce41a781f9078a 0xa4e3d687b70f66 0x4146c888790c41 0x1ec47c80fd0eb2)) (q (w 0x1c6c2d784fa86df 0x1fcc479854d0bde 0x6040ce81990266 0x13ee5ce82af0016) (w 0x291a268c4d112a9 0x67436d813302c2 0xabc27d800b0a22 0x2ab428e8591173a))) (q (q (w 0xdbc33e868109a2 0x2e8c2e685910f3e 0x2c043c987c30f7e 0xdbc159860686df) (w 0x5fa1b7c6010942 0x197c17781d904e2 0x364428386d50d0a 0x674099854d0e8a)) (q (w 0x7e4013885b0302 0xab4157810503fe 0x9e39c88f901fa 0x10f42d18dcf0bdd) (w 0x216c0ce81330a9a 0xa4c5d182ad055e 0x5fe55684a10c02 0x6763ee8e5109a1)))))) (q (q (q (q (q (w 0x7fe03d88af09e9 0x36440ff88910901 0x1ce447c81f9033a 0x1f7463d84d0833b) (w 0x22443a441ff8e72 0xacc405819d03fe 0x6745058132833b 0xdbc0bf82c91746)) (q (w 0x1284300829306f2 0x7e402b8bf482ff 0x1e945d587870ebe 0x414540819d80f6) (w 0x2e8c38e80091bde 0x110c4058739081a 0x202c01384751602 0x672013cba31602))) (q (q (w 0x6763c3875f021a 0x1243a2865d03b5 0xabc0fc81030302 0x37bc092807b020a) (w 0x1c38f880b0e72 0xe5430084a1004e 0x9e23a84431746 0x13cc36a868505a9)) (q (w 0x1ce407e819d1bda 0x1ec30384750886 0x9c15980dd0f36 0x26a4265829302fe) (w 0x18044038045019a 0x47c06084a10fd2 0x11643a83d4804f 0x1cca013c0270e85)))) (q (q (q (w 0xb7c62a40cd812e 0x270424686bf11d2 0x1ed41a785730c3e 0x12843d687b70f72) (w 0x19445c2417f80f6 0xf640bf866b1962 0x9c28b89a9144e 0x1faa0ffc0c1023e)) (q (w 0x5842fd85f916be 0x4cc45589c10652 0x31244ef87a1170a 0xb2406e84210da2) (w 0xf6425082b3058e 0x1ec28b89a9144e 0x375c62b87c085bf 0x7e433f436f8f8e))) (q (q (w 0x1bd41b789c1072b 0x23443cc8739102e 0xb7c69284a103fe 0x26a451383d902fe) (w 0x47c06080270a2e 0x19aa0bfc60300f6 0x313440b41ff8ca2 0x108422b86d10e36)) (q (w 0xb7e03d84a10566 0x15c0fc88a30f45 0x7fc3c287970f32 0x32c45c282df1a4a) (w 0x1ec3e985171352 0x23e43688cb283ff 0x27dc507845d0b5e 0x7fc3e88893078a))))) (q (q (q (q (w 0x1f643e985730a7a 0x5fc3de87b10faa 0x145c08f80c10942 0x212c20a417f804e) (w 0x309c603841483ff 0x128414981ff0e2a 0x145c30087ad0f6e 0xa4e300817e83ff)) (q (w 0x1c8c40f88f90d01 0x22ac37a89d3164a 0x1e7c16789df102e 0x1ec3df8dd70f82) (w 0x19ac06e80fc85bf 0x300420a436f986e 0x105454087dc882b 0x270220acc010886))) (q (q (w 0xf143c844219802 0x1ddc25784210dba 0x300420a843d07b2 0x132c1bc82df06de) (w 0x7fc14985171352 0x9c0bf85cd0182 0xdbe2508591023e 0x270440984810089)) (q (w 0x10f4022c3d900f6 0x178402285a6882b 0x11628b88f9082a 0xf6421e84431501) (w 0x1f3c02283950842 0xb7c1b7880b0e72 0x5fc2e685910942 0xa4c2658379023e)))) (q (q (q (w 0x11601385171352 0xb7e1138c091b25 0x1e6c28b87150ede 0x3040bf81ff008a) (w 0x2c92022c0270a2e 0x2a0453988ab0a7e 0xf142b98c4d13be 0x1c5416f41ff80f6)) (q (w 0x132c3e8837903fe 0x26a42c884a10526 0x1f4c3ea87bd0b9a 0x5fc06080450f62) (w 0x1c3a149c0270a2e 0xde426781ff0a0a 0x180440384cb0fa2 0x17344d485910942))) (q (q (w 0x1f4c06087b10f7a 0x1f5414987970ae6 0x9c28b817f008a 0xbac15982ae804f) (w 0x2f7470182b0808b 0x68c08f84c912f2 0xe2445b40c1804e 0xf34265417f8726)) (q (w 0x117c01380c102fe 0x13846588ac68183 0x14f42f941ff8a2a 0x376456181f90527) (w 0x19ec4ef88ab0f82 0x1ec40b870d0dea 0x339c02b84de85bf 0x1d1a1b7c7c70f1e)))))))))) (q (q (q (q (q (q (w 0xdc4531850b1a4e 0x9e417482b31566 0x1b8440b867b004e 0xe5603d81f90e56) (w 0xb8c09f8dc10255 0x15c2f981dd0502 0x2b0c16182c10a7a 0x7e41ca87a70efa)) (q (w 0x132422f84a105be 0x22ac39c8b850652 0x19ec409863913be 0x223c40b870d0dea) (w 0x9c06081ff0bfe 0x1ce41b7807b023e 0x3040ff85ff111e 0x3f403d811f004e))) (q (q (w 0x306060880b0a02 0x2e1459486511625 0x47c0608df31962 0x306301845f004e) (w 0x7e45ec411f8c02 0x233a09fc07b19b6 0xabc15987ef0d6e 0x7e40ed41ff80f6)) (q (w 0x7fc0c081030092 0x1ec320865f0e72 0x15c32341ff9016 0x15c0888e2885bf) (w 0x4fc0fc86190e6e 0x16940058ba50206 0x202c39c843d07f6 0xf5209fc1a70302)))) (q (q (q (w 0x7e46f6873705be 0x11d420681ff033a 0x1ce4250813f0886 0x15942b581811016) (w 0xe4c060845f02fe 0x21f41e684cb0712 0x210209fc11f004e 0xe2422f857d1406)) (q (w 0x47c06083cd0996 0x9e3a1813f004e 0x1e3a060c07b0e55 0x207208fc7e10222) (w 0x11ac39b413f80f6 0x67661d87c682ff 0x9bc13882051229 0x3ca0ffc1551792))) (q (q (w 0x1ec07b40f380f6 0xb7e03d843081ef 0x13ca1b7c07b09ed 0x1ec07a438980f6) (w 0x3e603d80f881eb 0x123a1cac07b0921 0x1ec246441580f6 0x10c603d84f48843)) (q (w 0x10d222bc07b09e1 0x1ec21b443580f6 0x10ce03d8432886f 0xe9a22ec07b0925) (w 0x1ec1d443a780f6 0xe9603d83a48753 0x20521d5c07b0755 0x1ec3ff445f80f6))))) (q (q (q (q (w 0x123603d881e8903 0x1a1a247c07b1345 0x1ec40c449180f6 0x12be03d870a8927) (w 0x277a265c07b0c81 0x1ec40944df80f6 0x13c603d85fe89c3 0x27c2279c07b1525)) (q (w 0x1ec54a44f580f6 0x13ee03d8a5c89ef 0x18fa281c07b1521 0x1ec410450580f6) (w 0x15f603d8bfa8a0f 0x20922ffc07b14e5 0x1ec576460780f6 0x187e03d8c6c8c33))) (q (q (w 0x20a230dc07b0c35 0x1ec394463f80f6 0x191e03d8cd08c83 0x294a328c07b13dd) (w 0x1ec676465d80f6 0x19fe03d8d388cfb 0x28d2343c07b128d 0x1ec6b146bf80f6)) (q (w 0x1b7603d8d4a8da3 0x2f62375c07b1ac1 0x1ec25b46f180f6 0x1c2e03d88a2896f) (w 0x36fa16ec07b05b9 0x1ec5ae470f80f6 0x74e03d81d28e2b 0x373204cc07b0131)))) (q (q (q (w 0x1ec6d3471d80f6 0x1c8e03d8dd08e3f 0x381a394c07b1379 0x1ec6a9472b80f6) (w 0x1dbe03d890a8ea7 0x2cfa3bbc07b13c5 0x1ec6fc479180f6 0x161e03d85868f27)) (q (w 0x36a23cbc07b106d 0x1ec6d2479980f6 0x1e6e5d484e080f7 0x1df23d0c6b30869) (w 0x9b227fc75b09fe 0x1f3e1dc875b8042 0x35c2379c6f31495 0x227c21b47e9826a))) (q (q (w 0x57e00e815e8fe3 0x1a423ffc35d110d 0x328222ac45508b6 0x201e16a82eb04e2) (w 0x1bd421883850b19 0xea2405c3c70d96 0x1294218481380ae 0x91c20b4815877e)) (q (w 0x2552123c26b087a 0x2f407a44178942 0x101c03c8688902f 0x20760b281d89033) (w 0xcc00a81651789 0x3d40ee81db00e2 0x8e431d865f01ee 0x207e45f8430802b)))))) (q (q (q (q (q (w 0xbb240ec81d1a29 0x5634282ef002a 0xba2123c2470bdd 0x18440958273056a) (w 0x4dc09d81830312 0x1a1432f81dd03b6 0x18ec2654821859e 0x2b0a413c0f9104b)) (q (w 0x132c22886850e36 0x137a414c2cd0576 0xb4438f48379156 0x1b1e36384ba8e3f) (w 0xea2425c18b09e9 0x21be1e2836f117e 0x263a04cccad0131 0x362438147178e2e))) (q (q (w 0x105e15984168e07 0x4ca2f1c5e30b55 0x21e60d08c231282 0x2c0413581c11595) (w 0x21f611389991336 0x275243fc3df027d 0xef41d2488d841a 0x224e1ef845c9123)) (q (w 0x1d3244bc50d0fd5 0xa8a44ec73b0cba 0x1ce244fc1bd036a 0x1144558486d90da) (w 0x22be42987489147 0x1fb245fc3df086d 0x1fb63d2875f11be 0xbac460c4510cf5)))) (q (q (q (w 0x233e1028a2a918f 0x215a468c8e909e1 0x215e27888a311d2 0x137a46ac6b3086d) (w 0x36746dd459d8b3a 0x230c25684ab08ba 0x137c4e0830505fa 0x230e1ef834f0dae)) (q (w 0x10da46fc05701f1 0x23ce22e80f90746 0x13c247fc367093d 0x129c1c449019316) (w 0x242e6808738920f 0x244615984a101c5 0x27a248ac6ef09e1 0x79a491c57308a2))) (q (q (w 0x8ba0afc1e902be 0x1cc30749298102 0xbac12f8263046a 0x7f40fd86850cde) (w 0x183a49fc8a30996 0xf141b7460f846a 0x25260978976928f 0x1382381c70303d9)) (q (w 0xd3c48049518d4a 0x254e1a7845c9203 0x1e8c3cf87a907be 0x257e41b85fa92b7) (w 0x127c4e383fd1359 0x25a61d983bb15fe 0x77a4b7c88f09e1 0xac44b7897799be))))) (q (q (q (q (w 0x329c39c89c7026a 0x2f3c5b6877b15fe 0x25a4002803f00be 0x1dee1dd80490766) (w 0x1ce21abc37b06ad 0x61c48f49699b12 0x3d4151802f001e 0x2204270863909f6)) (q (w 0x1a42151c2cd09be 0x1e9a4b7c4450892 0x186a49bc7ab126e 0x1e84270497f8972) (w 0x141a4c0c3030f43 0xaec4af4983859a 0xe0c27f848092bf 0xee419b8b229313))) (q (q (w 0x4243964337876e 0x137a4c5c0e9180e 0x24542af498d980e 0x10d46dc8784922b) (w 0x9e43dc498f89ba 0x265608487789323 0x1ce24cbc5b10b35 0x83427a415f82be)) (q (w 0x267e0fc81d8933b 0x268e66b889915c1 0xfa219ec33d07ad 0x269e21a8437080a) (w 0x257c2fb84110b7d 0x16fe228871b0576 0x9d415b8d5101e9 0x1d9431d80a304e6)))) (q (q (w 0x26a6265845f1146 0x351415082b50c19 0x34d46c049ad81e2 0x24744d684fb0922) (w 0x15ba4d6c4cb0c3a 0x26b24dec36b034a 0xadc13a804d00a6 0x19ec17682ef1352)) (w 0xd9c6ad49a988a2 0x1383 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(10,130868507585747370931118094),(18,7969822195093433688199),(19,1094496220117393614),(34,11806758473767080886304),(35,121507578749066),(44,2877827193384122531846),(53,7674777888649368551558),(61,86441110967258649668608022),(71,65289816399338940839116936),(74,15089576277628300705802),(76,391218372223005082049000497177),(85,25993897478173524536410118),(96,3440702),(102,83566574952471),(104,282277532887434866873424109578),(106,386576056749472643801173466243810168381466),(107,123709488152729),(121,10551816850933027127318),(122,10551816850933027127310),(123,10551816850933027094542),(124,10551816850382935736334),(128,113810192195719),(131,8264843959342521901081),(133,711654513232846881),(138,927827291655610446),(143,1117015863494377505),(148,13578425000093626638381),(149,222104838832168),(156,13208413748962376736809),(159,414381199000584218),(162,282281158557949450902709796903),(168,1040455772025462919),(175,8486322025807008301102),(191,10604478497),(194,32340684347767820887670790),(198,1116979576859156510),(201,32038452901873012317683722),(204,13356496664934795034666),(206,1117025762320228430),(214,8633913992243559088167),(219,355810211233259542),(220,73450766923757856256327884),(223,833264349233897640),(227,129206509232267),(228,8117486214727653818506),(230,1941645),(233,409860004838113311),(255,571983612962732738252686753818),(256,1013431426086068363),(264,13651113095329265180691),(269,101167352160403),(272,1094478076094832808),(285,986406529786863759),(291,75264561540096216784109751),(292,842274846889312426),(294,199018785882154),(307,101167351095335),(317,11437526291494759424041),(318,1441184319908610073),(329,113652604392405576507129904),(335,1414163272303001642),(336,1414163272303001626),(337,2170366398229017461856369264246802),(338,94904624852840169098043423),(350,1414162722278776874),(362,175925887361056),(363,10551947470165694996494),(366,255041945181199821217651351566),(367,1540279456911474758),(376,36271058496239748084465688),(383,981897974974726225),(389,59485062437019035034756677438475403335),(395,968386083560824967),(403,4746653365566915461945481910894726),(411,995414828620832910),(414,123159866646732),(416,1094503917571219657),(427,12175256457150223441930),(429,32039854976035745423245318),(438,1058472370967634059),(439,1585320401054597152),(449,136351656902713),(452,1585320401323098144),(453,129207784546474),(454,8117490741968861659293),(458,1558296054712582170),(459,102816485187731),(466,1504246261309063238),(467,1504246261309063182),(468,1504246261309030414),(469,1504245711217672206),(485,3542153209056389070920),(486,14832820437),(489,15034097870),(490,1585320401323024416),(494,34759827421229969580310534),(499,34457559077345613054541842),(518,554659403994859957114383220783),(519,8302021240799134081227),(522,1558296054712647706),(523,208922041884779),(525,1630361895557619791),(526,136355885293753),(528,1558296054712647754),(531,73752592536779443454320793),(536,1585320401323032608),(537,1540279456911474710),(538,1540279456911376406),(539,1540278906820018198),(540,69520134529876093897367686),(552,3383358),(554,1837521980254421017),(555,1585320401323098192),(558,1558295504352788506),(559,279240771163570190),(560,129206173704365),(565,10469253151),(569,119311441690777),(571,123709622419609),(572,136903761952921),(574,14832836817),(576,2066251526631850164238),(579,8486186877131357364311),(582,436899747295903776),(583,29319845722915176140111904),(584,279253966913945622),(585,544999332492329016),(599,544999333834850366),(601,1837521980522823709),(603,240188176272914178472988114975),(613,3539006),(614,1121523314097250473),(615,3984933619667954950176),(616,481935741690437664),(618,522470889196339260),(619,12618009843415447429145),(620,136901480038553),(621,53330340937759),(622,12618090910408166268998),(623,3407934),(624,3506238),(625,56831271426894235342291427456484769871),(626,3383355),(627,1089991520709894283),(632,3473470),(633,123624987840968476690931730),(634,32438948806682),(635,846853145309220565352855535686),(637,279240771163602966),(639,963870386419859479),(641,1504253408134668358),(642,6774587278111916776881606179225670),(643,436897547735777312),(660,13208332681418425950255),(666,208914390679581),(673,10551929453568162258958),(676,123709622419480),(692,8670987641972487217325),(698,153521491862174761384094679062),(702,3959832618),(707,4464548963384239259680),(718,522480784197009458),(735,112434528956207938849431604),(744,114861530212022954393804848),(747,930967483828784874551069016104),(750,936862535436583047),(753,1121529911972405426),(754,9187573047676051800249),(761,113652604392406126262943792),(766,123155906756641),(767,58830852063294),(770,213856219643910),(771,4243233078742872473638),(772,216055242899462),(773,218254266155014),(774,213308745809960),(775,34456636623030742931537938),(776,222652312666118),(777,224851335921670),(778,224853617901608),(779,3449143),(780,522480785270915134),(781,436899746759032864),(782,3547451),(783,53330005327897),(784,1441182120482701337),(786,16643465271),(787,27202970889757340920266758),(788,155582103371782),(789,3318043),(790,129205167022126),(791,3514653),(792,3383583),(793,2842911),(795,2744607),(796,3514655),(797,3547423),(798,216057524879400),(799,544999333499174974),(800,63778922922046),(801,213310893555784),(802,3187043),(803,544998783004950588),(804,3186983),(807,3186987),(808,32989308665882),(810,3350827),(811,18740564029514220810059808),(812,7969952822572371615880),(813,3800308532600788828174),(814,66524144861216),(815,3547439),(816,3186995),(818,34456525915544701768908806),(819,168780672630856),(820,3383607),(821,1094478076094832774),(822,7969714102104837218440),(823,3547447),(824,3350841),(825,100617260425262),(826,1008927826727501980),(827,1711434386572542012),(828,10551929453568162258970),(830,3473467),(831,58830449238058),(832,1008919576832491553),(834,3547457),(835,481918149437308975),(836,3099395317538511470598),(837,3318087),(838,27506272503542194532073478),(839,222656742391880),(840,224306009833544),(841,30830707804499984368852998),(842,3318091),(844,32039633624114613744893962),(845,3318109),(847,927828391167139870),(849,3481935),(850,3514703),(852,64987548258139110620332170),(853,3187027),(855,3383639),(856,3449175),(857,3514711),(859,15033630753),(861,199018786078794),(862,127008023134415),(863,58829241303088),(864,3514715),(865,29017651170518961222123548),(866,64685206127272410331078795),(867,123313975794438577060413468),(868,396364600662482975),(870,1040455773166362759),(872,3959808032),(873,1824024375511933004),(875,225331384312137681361747558431),(878,2176963526168177623071),(879,69521352181640139468169350),(880,3449191),(881,3481959),(884,36271648864101102483046444),(885,4243233078743140909098),(886,3416427),(887,3481963),(888,279249568330498086),(889,616567590146571189319584022696),(891,1666398390298755122),(892,1094498418939273423),(893,96217938935951),(894,103915594293390),(895,101716906573991),(896,3383667),(897,932341341542989970),(898,3449203),(899,36272091640008665385730100),(901,463901001410535438),(903,3579078220201102409754),(904,8264979067335235330075),(905,120960977658003),(906,32989308600346),(907,1035928531555958927),(908,103915929870504),(910,66524144853024),(911,4026916896),(912,1441185969646010415),(913,517946946456313882),(914,96723215973969593140379680),(915,3039553),(916,74962330076133124909547576),(917,544992185666748472),(918,11806195462790361382941),(919,34760417753075723381891134),(920,63145794013751172247063839162172342312),(935,1053965468711075873),(937,846820508149126327687409426454),(941,109413756493959),(946,34088887386144),(948,14020579451587936239676),(951,544992735422562360),(952,123159933321309),(953,133605160050901),(955,436897546527571997),(957,601708682639383818907426406574),(961,15717769847113483886411791),(968,3837359664879322398752),(969,436897547668668448),(970,1855616095504629816),(971,544992185129877552),(972,3357586677029776121878),(973,3357586662186302021646),(976,396364600662540310),(983,8265105217604838694970),(999,7674777880953391005831),(1003,202317388120111),(1010,1040455223813529757),(1012,96766553079847),(1014,37222805897928568520544986850543271967),(1015,1425457),(1016,1292580927314640918),(1017,136901614207129),(1018,113813011112078),(1019,2629919),(1020,3959816224),(1021,1117019166458323040),(1022,1053962723422486666),(1023,8523382168583667310797),(1024,3449209),(1025,1013431426891833551),(1026,1094503917638443206),(1027,11806956639297510801440),(1028,3383599),(1029,1855536377958367264),(1030,1585320401054597151),(1031,1693419988130259032),(1032,8486484160886587252763),(1033,12322785372643577421855),(1034,12986944727088460570656),(1035,86440483764441098257408014),(1036,28110587807869520008265734),(1037,1035943925054292115),(1038,50180425800181940729301195231133532202),(1039,1508759207657734176),(1040,130868396936808676827742222),(1041,1032478264744939676290152759368),(1042,2351166),(1043,279240221072211982),(1044,66526628085819),(1045,12282380345),(1046,136355079921832),(1047,1117019716349132998),(1048,36573585126058086793216031),(1049,127008023109774),(1050,977397681265098894),(1051,3121214),(1052,133603012305043),(1053,8486466158039661658246),(1054,1058448728514674830),(1055,91277699689437103546294314),(1056,133603213639863),(1057,71635163958962045539704846),(1058,8966176069101918019757),(1059,175925618925600),(1060,8486322025257252274310),(1061,481917599077490714),(1062,1504255607157899278),(1063,120960977592459),(1064,1040440377856114857),(1065,11142315338119512449038),(1066,15032655903),(1067,4464512930189173719072),(1068,1044962120431952007),(1069,1094477525801844870),(1070,34456378341592113233592338),(1071,1396182408629731366),(1072,133605831139541),(1073,175925820325936),(1074,1657391190573965353),(1075,14430118089),(1076,1008926173902356513),(1077,2629947),(1078,1044962122311065646),(1079,3579064710502268796942),(1080,113811198836895),(1081,1441184870067208224),(1082,3514721),(1083,2892097),(1084,842272098109997195),(1085,73148646149317541103812746),(1086,16308986039),(1087,4243165518152533000218),(1088,3416379),(1089,490938543704014888),(1090,1013431426891784399),(1091,1040449725382910154),(1092,1094495120471548102),(1093,8043496567099238236206),(1094,284752505349182113926925770778),(1095,3481903),(1096,1504317179809054790),(1097,12765664862997775466522),(1098,123709286916303),(1099,9150638968851158327395),(1100,2629943),(1101,2029358041783033077782),(1102,136351656050720),(1103,1414190210337841178),(1104,2547999),(1105,34088618950688),(1106,127005875388591),(1107,9150593984536427307062),(1108,29319698144468883111936022),(1109,3416445),(1110,1117015865104793657),(1111,11142887295272188502030),(1112,842267148361449518),(1113,120411020517523),(1114,11745353867),(1115,1062978718233223343),(1116,13892968607),(1117,986402131471908998),(1118,1094504467595583658),(1119,12618090910408099020822),(1120,2629694),(1121,34760565327027762765479967),(1122,108203104070562660382826534),(1123,34088887451680),(1124,1044962120432017583),(1125,1040432130981970062),(1126,1053958323832209555),(1127,11437787517865735675935),(1128,3022910),(1129,1612355193964904486),(1130,1932092074401251350),(1131,8633787858466026315806),(1132,8929278060856559296542),(1133,8634085096041432768608),(1134,116560246309013),(1135,86441110967258649601458198),(1136,932347939015483531),(1137,8486340030308973068315),(1138,102816686727315),(1139,1008925627435761806),(1140,3481969),(1141,128653464543262),(1142,129206173802669),(1143,1089987120784138406),(1144,15034130641),(1145,471007626116393116615566973361070117437462),(1146,1040445877024571527),(1147,8634058125027579117706),(1148,10671595673),(1149,846779546565206150),(1150,1523773),(1151,129207314825423),(1152,3984978655114472964138),(1153,8486484158686758821927),(1154,11142617080943813640206),(1155,1585320401255989280),(1156,986406530055766216),(1157,792726452680319022),(1158,113812742193233),(1159,12550873269),(1160,720662261974933565),(1161,98967926169768),(1162,481939041164967978),(1163,101716906614956),(1164,6899915548466227757198),(1165,1053945129088696458),(1166,17833685210871661313736710),(1167,1918659564040838266886),(1168,3416435),(1169,63778855567420),(1170,6789158511833712328838),(1171,1117021357562339383),(1172,1089987120515678387),(1173,851283145454321821),(1174,136349642858551),(1175,9150639005139001606187),(1176,1089973926376063122),(1177,129207784038539),(1178,11806461176817576706080),(1179,113648177664763678119362614),(1180,1089991520709853330),(1181,120410953302163),(1182,2029367053930090143766),(1183,34456673516521639867891744),(1184,96218677321870),(1185,11585073225236054728730),(1186,13355960682153647882282),(1187,1585320401054588960),(1188,1482929),(1189,186372858675272),(1190,113810124955694),(1191,8264825944947636494359),(1192,2744382),(1193,12765628834200420999194),(1194,208914390679612),(1195,1117026313418735794),(1196,13892837511),(1197,7018293144695921571928420030791706),(1198,1035946125889749135),(1199,59379802423355),(1200,123709488226505),(1201,133605361377482),(1202,202317320814640),(1203,1040449725315760270),(1204,932338592495231022),(1205,1013431426891849943),(1206,121510599164104),(1207,1837521980254511180),(1208,1089990971021189255),(1209,968388282987135177),(1210,986404880519880904),(1211,91282533294834617466273806),(1212,123709622509772),(1213,118211594543239),(1214,15101272223),(1215,436893148481060893),(1216,3800425643785434152982),(1217,436897547735752736),(1218,123709890977992),(1219,1693419988130127897),(1220,5030567475054383056063028598661134),(1221,1441184320109928477),(1222,3408030),(1223,6937123890990246386647276030976070),(1224,1116994966062047287),(1225,136355885252797),(1226,1116978477548183583),(1227,1666398390298886194),(1228,133603213631654),(1229,133603213631658),(1230,517946396431958042),(1231,1360121175480811558),(1232,977398780709625990),(1233,4243016880121228558358),(1234,133605361385687),(1235,846853145309220564801958363154),(1236,23878572599396683990958111),(1237,133605831172309),(1238,10302713765686417444850766893100908550),(1239,15100797081),(1240,1058466322915647686),(1241,14430126281),(1242,11409670193),(1243,14698561741),(1244,8966176086144348250259),(1245,133056142303399),(1246,1058470171138973835),(1247,12322888965331752706122),(1248,1058470171944542347),(1249,436899197137535038),(1250,27506161805062804009533446),(1251,127007620407462),(1253,10551947470165694996502),(1254,7674777888649368625310),(1255,109963579039878),(1256,32039412254177976394006534),(1257,1657384043413250121),(1258,26296202859679909463449626),(1259,1094503914618151051),(1260,12987052816778052313120),(1261,8966176068551625236614),(1264,8670987639222433071242),(1266,100616656593031),(1267,436899197540089888),(1269,1094503917571113162),(1270,56221766037669437796352171),(1274,114363102478471),(1276,1117027413668823244),(1277,8486466158589753508040),(1278,1657384043010449455),(1282,1612355193965133894),(1283,100617193595046),(1284,101167352111273),(1286,1121529913046130869),(1288,73450914556265487358607560),(1289,8560329705974331457736),(1290,1040455772629491847),(1291,936862535235461255),(1294,128108541313191),(1295,465561775549407417097021457150760446427167),(1296,1058466873409683661),(1297,851278747542053002),(1299,1117026313418997970),(1300,27506272503543844001349638),(1301,11437373169657520209951),(1302,14295900366),(1304,8707921672962785788108),(1305,8486511180284925698087),(1307,34456378341592111488516102),(1308,120960977576075),(1309,8486515704233438339277),(1310,86441553801710807428620317),(1311,133605831123122),(1312,8634058125577939419334),(1313,15089828482505968271366),(1314,1012721393541556220450100592650),(1315,27448025128),(1316,26297235985448724523532298),(1317,9003105606939157643476),(1319,4206335084793312657414),(1322,186368428949510),(1323,6368958884011645846577117779017768),(1324,264944558653512676857186967592),(1329,129207784677578),(1331,1089973926376104075),(1332,12349530163),(1333,225331384385924658206408327174),(1334,27506272508047443628711954),(1335,297137346941367964621597106216),(1336,1598844394143408204),(1338,1657383493724545103),(1339,30830486416546749686562822),(1340,14765744203),(1341,14497275987),(1342,207997805689110650529914150922),(1344,436899747296043070),(1346,208914994782300),(1347,118761684885575),(1348,1121523315976626377),(1349,222105442877480),(1350,9150679564477508780242),(1351,1094504467595583690),(1355,128657893728352),(1356,14429134919),(1357,1630361895557636173),(1359,1711434386572664924),(1360,129207382007947),(1361,65289816507440175504367752),(1362,30829305680793252013359110),(1364,127008761258150),(1366,127008090284167),(1370,129207382008013),(1371,129207717552333),(1372,175929981100073),(1373,1845914700889494800027447644577810),(1374,1094498968963309715),(1376,73148646126798443791212718),(1377,114859759324583082989174844),(1378,202317119479885),(1379,127008090284233),(1380,8486430102296889712670),(1383,121510733349021),(1384,10738720783),(1385,8560329705972183711912),(1386,1089973376687325330),(1387,12618090908207934595091),(1388,136903762043084),(1389,1121523315976560841),(1390,1585320400987529296),(1391,8560329705974532849870),(1392,175925820325920),(1393,3579078221850168655904),(1394,162179173138438),(1397,17531343052985563827470346),(1400,102816619479187),(1401,134706416484541),(1403,842273747645841542),(1404,1058449279075934342),(1405,842273747646120104),(1406,1040434330609311916),(1407,120410550649032),(1408,133603280773303),(1409,1121529911972421813),(1410,129207784661194),(1411,1044962122311327951),(1412,120960977592525),(1413,1058462474557808840),(1414,118761685901447),(1415,1121523865060548665),(1416,129207784661199),(1418,120410080870557),(1419,114363102224523),(1420,1058470171206344843),(1421,1040445877025063113),(1422,129207382008015),(1423,27447951409),(1424,34456489031063754745643026),(1426,940870701837821535947617566792),(1428,133605160050835),(1429,1121529913046376658),(1430,1121529913046393045),(1431,133605361270931),(1433,86441553801713007995387935),(1434,133603213525139),(1435,2877899250978160459782),(1436,215425142586378732116673421322),(1437,1666430276136091730),(1440,8117553798962191392911),(1441,120960977641619),(1442,13355924648406880313355),(1443,1040455772629557383),(1444,133605428519059),(1445,1044962121035997319),(1446,1657461009562787888),(1447,127008090284239),(1448,1117019716349272262),(1449,130306356682952),(1450,12618090910408166268950),(1451,8929061901823173083271),(1453,972895731106570441),(1455,544999883657510952),(1456,13624508557),(1457,9150679564477508681926),(1458,68613440138143526198296711),(1459,32038674276311596202786826),(1461,129205167079599),(1462,1094503917571096746),(1463,118211393142926),(1464,118211392684167),(1465,544995485342662708),(1466,936862535503962251),(1467,103916399558813),(1468,1842004685268148230),(1469,1441218405373222944),(1470,14020966698481713848352),(1471,213308745850927),(1472,972895731240788172),(1473,1824007878944710662),(1474,123709890822301),(1475,222104838873135),(1476,12550840490),(1478,1094501717474140307),(1479,1094503917571219669),(1480,129205234262191),(1481,896312544523829383),(1482,1044962122311000233),(1484,71032730812578762820239498),(1485,71032730812578761746538634),(1486,133603280773267),(1487,28723388447),(1488,8117409665079062012051),(1489,1121529913046163637),(1490,118761685377159),(1491,1040428282691272873),(1494,127008761233447),(1495,1896072624640639014),(1496,13651113095330338922551),(1498,127008291610834),(1499,103915862720668),(1500,103915862761628),(1501,8966135548799832473746),(1502,130304208887976),(1503,8486488680436113498246),(1504,1094498968963571890),(1507,14697603155),(1508,127005942538415),(1509,120410416431246),(1511,8523413684433464967302),(1512,118211795869831),(1514,69823804979453883109982342),(1515,164380478373928),(1517,11437499272096421175334),(1518,129207784399018),(1520,127008760782983),(1521,1693419988063158328),(1522,1666430276538884178),(1523,13651113095330943262770),(1524,86866720579599),(1525,113260301246479),(1526,12322888959833724805134),(1528,3357663246472329019406),(1529,12617969311018801094687),(1531,13208386729564038815782),(1532,1121530461661241528),(1534,164378196393990),(1535,17531121683048928624328710),(1536,12215107647),(1537,130304678682797),(1538,213862662881379),(1539,1294399),(1540,100617260753031),(1541,1117026313418760370),(1542,8523413693231168536710),(1543,109412682375302),(1544,1094503917571063974),(1545,1094503917638443174),(1546,101716571013289),(1547,1099011915513651410),(1548,127004733890631),(1549,995415378779332754),(1550,1523775),(1551,6862977020473640075402),(1552,1302591),(1554,842272098110210190),(1555,11745353874),(1556,102816753746088),(1557,102815948431406),(1558,56221692228169096970223754),(1559,224308023312483),(1560,4464639043075850993704),(1561,12322906976431257542726),(1562,8966153565948462915718),(1563,11745353863),(1566,16241336437),(1567,101716906614955),(1568,7600878270131204579382),(1569,8486321992267675230262),(1570,8486321976872633163830),(1571,10603716663),(1573,1058470170803527855),(1576,1040445325188653191),(1577,1040455770549117063),(1578,1657391190574424112),(1581,12765628834750780792858),(1582,15638143161),(1583,1630361895557357615),(1584,981871586695684126),(1585,1121523315976298665),(1586,74961924229792541808378024),(1587,614089292400864661346956189867),(1588,65894353330339971014918343),(1589,136904835522726),(1591,9150548930945954291766),(1592,7896134288640320413774),(1594,128104850071694),(1595,8634058125027780444298),(1596,123159396450397),(1597,15033679905),(1598,927841585306673206),(1599,7600878300365559554063),(1600,25390246441291430295126031),(1601,129207314800782),(1602,436900295977967656),(1603,108202698242195238399959087),(1604,96768767614991),(1605,224308023345251),(1606,73148498570861901555843206),(1607,3948040131520535953440),(1608,199018786078762),(1609,96768432914478),(1610,1117019716348870822),(1611,70729798237272470224715911),(1612,8707921672960638042284),(1614,828762948495360138),(1615,129207784276138),(1616,127005942538286),(1617,1117021365884239977),(1618,8671005660219421343883),(1619,1053967122072944819),(1620,1062225701984066208323351543830),(1621,13355924648408021327914),(1626,1116992770998689846),(1627,1693419988130259000),(1628,7453326878976280207414),(1629,1099011914909573335),(1630,842273747042107549),(1631,842274297670369415),(1632,3579046697203405324337),(1633,121510464995532),(1635,101167351849095),(1636,1040432131317530791),(1637,1878064824006230066),(1638,129207784317098),(1639,14698561611),(1642,8523332624588108914823),(1643,11437499272096421175318),(1645,8486430115490425069607),(1646,126456051392551),(1648,8265123242997524987979),(1652,16309248215),(1653,28110587830386968389304326),(1655,11437373169657520111647),(1656,50179614501320403205255507223513284614),(1659,93694038682141518159069203),(1660,1819518574713471015),(1661,8265069139324829949967),(1663,118761685672083),(1664,792729753027199111),(1665,222657614946376),(1666,4427745561524495130673),(1667,1094498968963342483),(1668,6126025544605040431963892701560870),(1669,224306882388040),(1670,1058470171944280203),(1671,1117026313418793143),(1673,222109000056931),(1674,50180425800181033961131493015947657256),(1676,1117019716348993711),(1677,12080971821),(1678,10847144907794660253719),(1679,9150625516330419536014),(1680,102816284008587),(1681,1414224295198384181),(1682,15100797085),(1684,129207784300683),(1685,1914089222441812010),(1686,8523413693231168536719),(1687,1117019716348993702),(1688,932345739992227975),(1689,1094477526070321287),(1690,1751932692720738310),(1691,9187573052624927580329),(1693,13208337187768711716937),(1694,8966135553199758000274),(1695,3579087224650907090984),(1696,123709756661965),(1697,792729753094307879),(1698,1751930493697449994),(1700,162181455118376),(1702,16624648679265192862998538),(1703,136189122091238943172161781766),(1706,1823983689688825871),(1707,91276187042908412123127846),(1708,15089792469102649106447),(1710,111829881547431942942285874),(1711,936862535235256395),(1714,1116992773615460380),(1715,13651135613328006242354),(1716,1117012562409168989),(1717,27504981055796855435386886),(1718,102816418250908),(1719,932341891634348167),(1720,96768164479022),(1721,3288653839),(1722,102816082649194),(1723,100061396852759),(1724,14630527069),(1725,96768433111086),(1726,113260167282749),(1727,108202661326189092844003375),(1729,102815948193838),(1730,222853085496267777941774155791),(1732,932341341542989959),(1733,10552357313124948500506),(1734,136345952133207),(1735,10469777501),(1736,13825220689),(1739,14942272553111431372815),(1740,102816485367922),(1741,83568722632727),(1742,12765628834200420605963),(1743,83569393999959),(1744,981838050986803232),(1745,1040432130646196270),(1749,32039965665507386935296006),(1750,1040455772226789511),(1752,16644489273),(1754,127005942538409),(1755,17833574521401668465287174),(1756,8043744286519219970071),(1758,12027736552154121953286),(1761,10552357313124948500494),(1762,102260688543771),(1763,6863008500583537827867),(1764,133602945179801),(1765,297140974715045566830726447156),(1769,113261375897615),(1770,10469777441),(1771,128656685768782),(1772,1117005969499996217),(1773,111829881506892948957519927),(1774,1053962166686457949),(1775,936862535504150543),(1776,1067482319471222954),(1777,10552249226735435120654),(1778,10552357352161302282254),(1779,113648177664765879021682744),(1780,123155906789409),(1781,7600896314764337471503),(1784,8671005666816961405067),(1786,1094503916765790387),(1787,8486470663288825249975),(1789,1117026313419022546),(1790,1117019716349255887),(1791,119850727104539),(1792,119859249930267),(1794,9150634513085857333390),(1796,8523373161384681005198),(1798,1035937327380496551),(1801,7896044216647773003834),(1803,13892837515),(1804,1094495670428688586),(1805,11584825526706189361181),(1807,9150593984536695742522),(1808,12322888965331752706062),(1810,2031713),(1811,6973639401789924311054),(1813,71032730817082911062605962),(1814,102816619511955),(1816,1035914782559707169),(1817,1842005786659029032),(1819,63),(1822,215417284494804797527227973638),(1823,215417284605503281316334067727),(1826,116010826260627),(1827,73148498539320759702372486),(1828,282266651374322594358569009170),(1829,986407080079474822),(1832,1302561),(1833,1835041),(1847,927825091356794911)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2564869,get4 s2564869 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2564869 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x272600488cd0ff9 0x12024eec07f0391 0x20f2240c277012e 0x277e0d181e902d6) (w 0x2c405a834312d9 0x25b604d893c8687 0x35c24f1c0570755 0x150a4f4c1ef03f2)) (q (w 0x127a3f8c0a70fe2 0x30233ac49d0cea 0x36443a249ef975e 0x27ce1e286be93e3) (w 0x1f0c3e08d5d0f75 0x1f6a3ddc7bd0f8a 0x29d43c047c591b6 0x2f1c21948db8f16))) (q (q (w 0x27de06086b1091a 0x162a4b2c1f912c9 0xc0c45f49ff91d6 0x2346468858e917f) (w 0x1382500cbe70fa9 0x1d4c3de4a0385a2 0x283e63087869417 0x1ee03d863713c5)) (q (w 0x1e2231bc4a70f79 0x283c30d4a1980ae 0x2364665898c9437 0x159a3c6c78d0f12) (w 0x106420048d98346 0x28be41282d6944b 0x30a251ac3310dd1 0xd1c35d416d82da)))) (q (q (q (w 0x3a46238826949b 0x29460aa8738904f 0x294e1dd83870771 0x5760ae8e0d142d) (w 0x287250bca690ca1 0xf6416f4a1d8a56 0x20e40b6826e94b7 0x2c044cd81c1044e)) (q (w 0x4140808c7a8383 0x230646082e894bb 0xe2252fce6f0f01 0xc0c52d4a618896) (w 0x534146826c94b7 0x29ce0a9873894cb 0x20fa53fc007177d 0xb3440b483f85b2))) (q (q (w 0xc5e1798316902f 0x1cb2240c10d0901 0xb444cf472d859a 0x236660188d8933f) (w 0x15d23ccc2cd0f31 0xb344af42db85b6 0x257e002806a8aeb 0x195a25bc2cd096d)) (q (w 0x3a404c465785a2 0x263e214898e8133 0x520ffc2cd03fd 0x1734712401585a6) (w 0xb6616c865a9507 0x21e204cc10f0131 0xb4c418410f80ba 0x196e2e6872885a7))))) (q (q (q (q (w 0x2162394c0671a01 0x19c70243198632 0xc7c42c8c5102ee 0x21e613c877c9063) (w 0x33ba44cc89910bd 0x31d45ca4a919ae6 0x11f44434a938266 0x1fd45a983b688fb)) (q (w 0x22461a388908feb 0x2a563c28d670f1d 0x287254ec1470e71 0x1f144f743398672) (w 0x12323efc7db0fbe 0x129c3ae49ef9b1e 0x28761b78431089a 0x41e08581070ebd))) (q (q (w 0x42e20a863301e9 0x1e8a20ac5811461 0x2e9a319c75d012e 0x1d0a553cb9502ee) (w 0x3644555c73d15c6 0x1ef406587ac955f 0x32c4a94ab18f02 0x2ace532813292a7)) (q (w 0x2afe1fd822b0b59 0x1d12503c16b140d 0x240364aaf955e 0x209407a4acb800e) (w 0x286e6008a1a959b 0x1efc3ee8a971201 0x8cc3324ae78fa2 0x2ba600986048467)))) (q (q (q (w 0x2bb608280e51bd1 0x1e72577c8790f1d 0x32dc3c749919322 0x9cc58f4af58f12) (w 0x2c8e13c8ae09627 0x286c3c34b278fb2 0x2cc667d87869437 0xb7a30fc61f0eb1)) (q (w 0x2ef42b74b3d8606 0x8144524b3f8aca 0x142c28c859f16a7 0x29c3c44b598b22) (w 0x26c3b04b5d8f4e 0x2e2e6ea874496d3 0x2d725cbc37d0a09 0x10cc16f8bf31882))) (q (q (w 0x1d925d4c2df1592 0xf0c6854bab8fde 0x18325d7c38906de 0x59c2fd8b7d0376) (w 0x64a0ddc2ed05d6 0x2ece150829f0066 0x1b0a06ac32f01a9 0x31bc49b4385870a)) (q (w 0x1ea449a87ea926f 0x2ef61a783a6926b 0x2efe181850d1409 0x92e05c824b0165) (w 0x1c525e1c18b0f85 0x2e9c39c4bc58316 0x2f3613b875c974f 0x1ce25e9cdc70f45)))))) (q (q (q (q (q (w 0x261c3ae4bd998ea 0x269a3e4c7c90fb2 0x7e42c64987860a 0xc2e185852297bf) (w 0x12ca5f3c10d0e65 0x12ce218880d0892 0x30d2406c963004d 0x355c3064bef800e)) (q (w 0x2fd6139827516fe 0x2fee0c4804f05b1 0x1562600c0a119ed 0x1492601c37b0702) (w 0x1522611c16902ca 0x152639b8c7b021a 0x10f2614c2291149 0x10fa234c3ed08d2))) (q (q (w 0x1ed261ac3150682 0x1ea261cc7b70a1a 0x112c2834c3b9886 0x310e35283aa9883) (w 0x2daa623c0670e71 0xdec1ad4c4990b6 0x210c2b7435b806a 0xa3c136456f8aca)) (q (w 0x19ac29d83189087 0x2b0c15982e50be6 0x1bd4386871b0e7a 0x1d3422888290cf6) (w 0x2e1425083291b62 0x2b0c17285f28633 0x19ec37a870d0e36 0x3042561c53d08a2)))) (q (q (q (w 0x22541888a41139a 0x1d2409a8c12939b 0x1cfc5f5841b03ba 0x291c36d8511139a) (w 0xba42f9853b0a8e 0x1bd4386888f0dde 0x1fbc22884f10cf6 0x2b0c3a383190e72)) (q (w 0x1d346d88b850652 0x131c26484a1180e 0x5fc63d84c10e86 0xf3c28443198b22) (w 0x179c5a8447b88f6 0xd0417c44c78a5e 0x216439c4341971e 0xfcc567849a8993))) (q (q (w 0x41408085fc8be7 0xf7c065845c8203 0x2736487891890b3 0x54c6c48197197d) (w 0x27360338153139a 0x61415583e31675 0x14343758c230302 0x137c49084f10dc6)) (q (w 0x6bc3a0881d0e96 0xacc15781810356 0x95445187650472 0x616265865f0e72) (w 0x130424d8a250391 0x6140828c7b02fe 0x24e44ac834706ba 0x21f471b89cd001a))))) (q (q (q (q (w 0x6ae0258a42830b 0x273439c81f90309 0xd9c49c41858e92 0x2ca0c2c87d030a) (w 0x1f1435d41af8826 0x140c241c98fba 0x5ec57e4185800e 0x564635882d025a)) (q (w 0x265c38087948dd7 0x9c4102874b0e9a 0x1bac47a8cc704de 0x2d1c29d850b18d6) (w 0x1bae43e81591696 0x1bac0bd85e90aa1 0x153c53285528aa3 0x1d0c6b3874c8a9f))) (q (q (w 0x153a380c74b0aa7 0x331c3ad83b9067e 0x17ba2a7c6eb0aa2 0x239c47882190b92) (w 0xee443e860104d6 0x1d022a8ccc70eb6 0x38dc26f89210e02 0x8142a7855110fa)) (q (w 0x9ba0c2c18504d6 0x19c0a989190432 0x153e0c68af48433 0xba43a682930e8d) (w 0x114434286f50e1a 0xa4e71b81f90996 0xa4c451860114b9 0x9c410c87390fde)))) (q (q (q (w 0x6163758e37030a 0x86627085071951 0x9b4137817b15f5 0x15463f788a28527) (w 0x1bae3b3810d0f1d 0x54c00281851859 0x7342b2470180ce 0x5cc64e456596c2)) (q (w 0x7ac00280070e02 0x7aa380c06702a6 0x54c09780670406 0x1c040338153183e) (w 0x1eca101c185000a 0xd7c4f047018ff2 0x108c06d84d28eb7 0xa3c23c80b70172))) (q (q (w 0x8400e8a530032 0x2aac38040db9086 0x1fbc5fc85a30936 0x9ac122823107ae) (w 0x2dc06d815d077a 0x53423c80b9020a 0x294c003818502b2 0x641018021003a)) (q (w 0x1eca00cc28f1086 0x9c42a840db8da2 0x5760c2873c829b 0x521ebc2bb0541) (w 0x1d4434884fb0356 0x1114224844d1016 0x1f3a0d5c4510996 0x108e71b8507077a))))))) (q (q (q (q (q (q (w 0x202c3a88b7912dd 0x6ae228844d0356 0xb840d58cc70845 0x80c39c8741001a) (w 0x1c7c4ac80191c6e 0x1ce40ae855101b6 0x5340c28e370406 0x2d5a0a6ce370406)) (q (w 0xfdc6d0415d800e 0x2c34221897b1c6e 0x25c20d5c601029a 0xef44fa81ab12ea) (w 0x534586847117a2 0x110c71b85070c02 0x1d14300814d161a 0x11d4586414d8c02))) (q (q (w 0x18040a681010032 0x40620c81ae8033 0x1e420a6c005192d 0x34c439c41ab83f2) (w 0x89c0e08d3c835f 0x80e716800a8383 0x108e1b58b170ad5 0x10e600280610871)) (q (w 0x11c641c85eb1651 0x1fe430d85850ae9 0x2dac5db8b9088f3 0x168e523896e8aa3) (w 0x141a2f5c1f91145 0x1c060fc82d110ae 0x1d9e17d80490fe1 0x1e461fe89ab144d)))) (q (q (q (w 0x1e565f081571a3d 0x5ee298817b1929 0x5f61a2817d0aa9 0x19bc1778a910a85) (w 0x17d21a2c6850c76 0x1a442dd84930816 0x1c6c33d82e9148e 0x1bd42c5854508a2)) (q (w 0x160c2fb45bb88a2 0x175439845f585d2 0x28aa2eac27f0502 0x37842b3473184f2) (w 0x215e46c8c9e8f9f 0x214c41f8d551a25 0xb6428848e78316 0x183409586451aaa))) (q (q (w 0x317c47381f303ee 0x2e3400541f38316 0x305a032c06500be 0x294c17c41f78bc2) (w 0x239e23a843c8bc3 0x38223b9c4670ee5 0xc6c2f0406580ca 0x16dc28786188bc3)) (q (w 0xd3c30889c50db2 0x121c3ed48f186a2 0x55461b8c0c890f 0x9bc50381be91eb) (w 0xea20dfc1e1193a 0x20cc3a041e18092 0x186a48cc049014e 0x1c242df4959894e))))) (q (q (q (q (w 0x15f458f85930b7f 0x1bbc2b982bd0ab6 0x248c265861d0cfa 0x16fa384c2cd0576) (w 0x162a2dfc2cd163e 0x15f438485931b96 0x1bbc47482bd0ab6 0x1044265861d0cfa)) (q (w 0xdfc16682bb1246 0x296215ec5730aea 0x9d41bf82bd0662 0x23a443186bf0b16) (w 0x104426586850cfa 0x15d416682bb1246 0x68c42b42bd8ae6 0x164e4e08e2a859b))) (q (q (w 0x31427d807508b9 0xe9a384c4e10d82 0x126c1a384a1103e 0x18bc06a481f893e) (w 0x13843bb897f118e 0xa6433240d58972 0x1dde1e2897e8c5f 0x226044829104a5)) (q (w 0x94e1f0809f11e5 0xea2148c50312dd 0x1e4c1e28857885e 0x90612088a491e7) (w 0x25c61dd804311ed 0x291c491823d118d 0x9e4463423d963e 0x25ee0098b3692eb)))) (q (q (q (w 0x5ae0bb816b0a6d 0xb340d189bb03cd 0x231c14c84909377 0x32c07c429989f6) (w 0x127420b82ae9383 0x1aec2ad83470302 0x16c449144178ae6 0x27d64a88c32939b)) (q (w 0x28962ec82e70b1d 0x1d2a521c50d0835 0x297617d8a599822 0xb9638a82e50de1) (w 0x190a532c0770b3d 0xa7a252c4a3094a 0x7461068bdb03a2 0x7ca36ec18b0db9))) (q (q (w 0x1bbc10682070416 0x132c27886dd0cbe 0x130c56c81b883e7 0x2f043a544c3898a) (w 0x253e4a787a48dbb 0x357a548c95d0205 0x16b43a54aab85f6 0xf6428585970b5b)) (q (w 0x270602b89c08b2f 0x3092561c06716e1 0x2bee0d18b8913be 0x1d2a57ecb350e95) (w 0x264c5ce4b0d97de 0x2c5e11585a9147e 0x21c06f80471741 0x4140bf8131058e)))))) (q (q (q (q (q (w 0xa0444185d0808f 0x1a4458f82e904fe 0x37e0008986810f 0x2b32174cb6b0e71) (w 0x218c3bf498780ae 0x2cd60538736959b 0x186259dcbe70e6d 0xf5a30cc3df0b62)) (q (w 0x15e432043d78196 0xd4422e4b4b895a 0x3141294b578192 0x2d8650287b484a7) (w 0x2eca536ca6d074d 0x2dae0b3820d04e6 0x2dc61b48acf0931 0x8041878b7512bd))) (q (q (w 0xda44278985110a 0x22f645e874a8403 0x8c21fbc3f70e95 0x8743a542318b22) (w 0x88e111874a843b 0x1d2a2e1c5c30e95 0x169c3a545a98b52 0x16ae2d5874a8b4f)) (q (w 0x171228ac5150e95 0x16442e445c58b22 0x216e42d874a8b93 0x1d2a28dc5910a35) (w 0x16943a545a18b42 0x8be2c8822e8b4b 0x1d2a201c5910805 0xfc43a543ed87da)))) (q (q (q (w 0xfd61fa874a87e3 0x1d2a200c5910801 0xfec3a543fd87fa 0x89e113874a87f7) (w 0x1d2a2e3c5910b8d 0x8ac3a545c18b82 0x8a6114874a8457 0x14624b1c9630e95)) (q (w 0x26ac3a545198b22 0x289e513874a9357 0x1d2a4edc9db0e95 0x2a343a549999332) (w 0x2016402874a951b 0x1d2a41cc8390e95 0x2cb43a54a3f947e 0x2a3e547874a965b))) (q (q (w 0x1d2a444c8890e95 0x21043a54a4b9496 0x2cbe597874a9083 0x1d2a5b1cb630e95) (w 0x164456a4b499692 0x27ae4f5874a95ab 0x299a5bacba30e95 0x16445794a678b22)) (q (w 0x17962f2874a95e7 0x30f25c6cb9d0e95 0x255c3a54b8f8b22 0x2846508874a92af) (w 0x1d2a4d2c9a50e95 0x2c0c3a54b9d9976 0x2e865dd874a9607 0x1d2a422c8450e95))))) (q (q (q (q (w 0x26e43a54ba399d2 0x2ede683874a9373 0x1d2a506ca0d0e95 0x2db43a54bbb9a7a) (w 0x2f06605874a96db 0x1d2a5e8cd370e95 0x164432d4bef9b92 0x2fe66fa874a8cb7)) (q (w 0x391a55ecabd0e95 0x16444774c078b22 0x1be637c874a91df 0x1d2a605c5911919) (w 0x16442734c119a1e 0x9e013874a89cf 0x1d2a335c66b0e95 0x2c043a54c179c32))) (q (q (w 0x886110874a9603 0x1d2a0dcc1b90e95 0x16440ce4b299652 0x2b062c88ac0833b) (w 0x21ea4cdc99b0e95 0x1644123487b8b22 0x178e2f1874a848f 0x1d2a379c6f30e95)) (q (w 0x1dec3a54c139826 0x21f643e874a8ef7 0x24c23ddc5910f75 0x16443ef49318b22) (w 0x1e362c8878c8fbf 0x1d2a612cd330e95 0x164449c4b2b9656 0x2036406874a9273)))) (q (q (q (w 0x1d2a55fcabf0e95 0xd043a54c2d986a 0x196032874a8683 0x1d2a0aec59102b9) (w 0x21843a54c339892 0x275e4eb874a90c3 0x1d2a234c4690e95 0x16444944c299852)) (q (w 0x11c6238874a9253 0x1d2a61acdfb0e95 0x1dcc3a543198632 0x7060e0874a8ee7) (w 0x1d2a10cc5910431 0x7dc3a547918f22 0x16462c889ba83ef 0x1d2a261c4c30e95))) (q (q (w 0x1fbc482474b962e 0x26ee67081c8920b 0x1ff258bcc370015 0x16442204c3d87ee) (w 0x114433d82ed03de 0xacc07e8105059e 0x9541588929055e 0x239c3b145919712)) (q (w 0x231c13c82770fd6 0xac415989290b22 0xb3c12a82af1712 0x16466ba80fd020a) (w 0x20c12780d90595 0x8ac5c683fb032e 0x2c5c07e859115fa 0x3641278090832f)))))))) (q (q (q (q (q (q (q (w 0x10f404180af083e 0x2464f885fe8107 0x17ba057c277118d 0x2b9c57985070886) (w 0x9e43a6860113e2 0x60415988c704e2 0xfbc04082b1055a 0x155c16783f907f6)) (q (w 0x20e04182ac81b3 0xfbe23a8b77024d 0x9e4334867b0089 0xabc1f7874d10be) (w 0x14c45ca813503c6 0x20c102822b0a36 0x3644ae843d12fa 0x3f408288b9059e))) (q (q (w 0x2c5c08181970aae 0x20e1678974808b 0x20c3a686010121 0xb3c04082ad0566) (w 0x14ec07e81051172 0x1d3413c876e8107 0xb3c21e84430bce 0x65c02280830a76)) (q (w 0xacc4634045962e 0x2bc413881e30552 0x1cec4728c21044a 0x2c07e8103020a) (w 0x11645a8c37008a 0x2122041c3f91769 0x246002805d034a 0x366278850d1a55)))) (q (q (q (w 0x65e71b87c10f86 0x8ae3e8844b0fb1 0x5fa154c9010f3d 0xaa43d442cf81fe) (w 0xfbe4528db88553 0x162a20fc53d17ed 0x24322c8c58d146a 0xf2466048a58092)) (q (w 0x1ecc3c987ac91cf 0x25761068490921b 0x3e2425c20d1095 0x18c39c497580a6) (w 0x19dc1c285f692fb 0x1ac406046778b62 0x32e439c4a3596aa 0x2e361ec85a6962f))) (q (q (w 0x29e25fbcb4f09fd 0x14541664a798982 0xf242e98b249843 0x1c6c30d8641091a) (w 0x5a46424c4988a2 0x162c624858d0662 0x1bd43b288a31016 0x16bc2ec416988a2)) (q (w 0x3136024870a9893 0x1dfa627c61b0e89 0x10c2628ccef17b6 0x347412f4c578d96) (w 0xc042914c5984c2 0x1f411743318662 0x91615680e3048a 0x167a573ce3715cd))))) (q (q (q (q (w 0x55c0f64c199832 0x31c43df4c5f80c6 0x31be6cf874498db 0x4ca639cd690fc1) (w 0x9e41754c759712 0x235646a84e0991b 0x303264bc3df0b39 0x17ba64dc1a30a36)) (q (w 0xc8c30182f50b92 0x5dc0b5811d1342 0x2e242a8813301fa 0x22e4606851b0492) (w 0x22e464d81e700c6 0x78c63a411d80c6 0x1f6208ec11d0296 0x4740814177869e))) (q (q (w 0x25522e4c739023b 0x15cc06c4837906e 0x326e0da819498eb 0x32764318d73104d) (w 0x1422654c4c10935 0x112c2c34cad877a 0x35c0664caf84f2 0x414070817e9963)) (q (w 0x32de260884e9967 0x382659c0391965 0x23ac0b4403d807a 0x35e421841698f0e) (w 0x35e430d4cb98e8a 0x15640da8bfe9977 0x15664a48132836b 0x7ce39e81f30e91)))) (q (q (q (w 0x2f2a660c5191265 0x125460d4cc586d2 0x306e4248738892b 0xfa2665ccdd0de1) (w 0x2354202807914aa 0xb402983031302 0xab21f4c45f09f6 0x233e15982e3119e)) (q (w 0x231c3b284111a09 0xea252ac923106e 0xa2465f4a6d94da 0x96c4514cbf8262) (w 0x334e56c8b4e99a3 0x2d9a624c53b1891 0x11b45a74b678366 0x336615c8e1a88db))) (q (q (w 0x1aa61b086a90935 0x20d223ec47d169d 0x119618d8b4f08ca 0x2a3241accbf1565) (w 0x2d8c21f82f507fe 0x1c28a8601098e 0x1454263843e9567 0x159c0f183b8997f)) (q (w 0x27ac525837113f2 0x155441682f305ea 0x20140b886011a52 0x2acc28a8bcf14b2) (w 0xbd4546482d997e 0x2d8a65fc60116c6 0xffa66fc2f50c02 0xd0465f8cdf087e)))))) (q (q (q (q (q (w 0x32fe00485150716 0x155466fc2f313d5 0x32fc0218b3f141a 0x296440281710a2a) (w 0x4c44ab4171905a 0x70400581a90452 0x2acc28a8b51087e 0x5c452c882d02aa)) (q (w 0x8a400541a98c02 0x292a5a8ca3f141b 0xdc41a08b4f13f2 0x6a445e8b6d0716) (w 0x20b40b88b510c02 0x2a320b8c5151566 0xdc400483ff0c02 0x2db417c8311062a))) (q (q (w 0x6a60b885150716 0x84005836b1421 0x16040968c950aaa 0xfd41f6836b8a2a) (w 0x5c41c58b6d117a 0x180428a81a905ea 0x22f421e836a905b 0x5c41c5834116da)) (q (w 0x180428a81a905ea 0x4b4632482d905a 0xec42c08ccd03d2 0x20b4004822906e2) (w 0x5c41c58b6d117a 0x14540d48a3f05ea 0xc4458541a98c02 0x20b6136822c83d3)))) (q (q (q (w 0xc844fcc3fb0015 0xbcc3008a8d18d2 0x5c428a81e91462 0x7a60d48a8f0086) (w 0x88c6338a9313d9 0x276c00586010452 0x28fc51883b1063e 0x10c0f482f505ee)) (q (w 0x6a40b88515151e 0x158417b89ea83d3 0x2b4a4edc1a903d2 0x27b628a812f043a) (w 0x27b459f814f0459 0x20b20a7c5151826 0xce42aa817b025e 0x31920a7c515029e))) (q (q (w 0x53c4ab8bc1025e 0xfec0058d29034e 0x18045468c690642 0x7a42b081710a2a) (w 0x337a0a7c9db0352 0x8b60d481e90ac2 0x1fc639b87f10e75 0x56c09786010b95)) (q (w 0xc7c0f1875b0382 0x292c17c83911632 0x53c3fa85150636 0x7a42b08171045a) (w 0x172a0adc9db0352 0x32520e0c12f0a9a 0x292c29881c10de6 0x8b40a7831b02b6))))) (q (q (q (q (w 0x6a40f481c313b6 0x126a0a7c51502e2 0x32407a415b89a6 0x24c04a4171809a) (w 0x25649582208127 0x167a0d4c6370819 0x14220e0c523150e 0x21dc1c441c38982)) (q (w 0xfac1e6849a83d3 0xf3650c8cda845b 0x1ce21f5c36712c5 0x2064219440d97a2) (w 0x33bc016823289a7 0x19bc33c854304ca 0x31bc6d045618c76 0x1d6e4f387a48b97))) (q (q (w 0xbec18d86c90e81 0x44e089872c8feb 0x2b1a396cc490b51 0x27e2416c2f90682) (w 0x2d8a43bc43d155a 0xc8461688050bce 0x12a417f492b955a 0x2a324edc48d0a0e)) (q (w 0x218628a83fb10c2 0xd0441683ed0879 0x7e45f5856e8683 0x14540a7856f93e2) (w 0x24cc0818739183a 0x69c54783911632 0x21840058043034a 0x14541a0838b1256)))) (q (q (q (w 0x53c081856e8723 0x1ce460e85151266 0xd940d281a71066 0x14541a0838b1266) (w 0x21dc1fd81f6834b 0x24ac1c881a50016 0x169422041a59746 0x7de5568321098e)) (q (w 0x1cea1a0cdd90bd5 0x36c42f543658cba 0x15402786048717 0x1440ea856080ab) (w 0xb4422f84cb1146 0x365c07942d1814e 0x4c53b439181ee 0x2354224802d018a))) (q (q (w 0xf7c51a845f09f6 0x20b602287388adf 0x1a22430ce3712a1 0x108422e802d0a06) (w 0x113c22389c517e2 0x1382344ce3707be 0x38dc26548779c6e 0x2546226836e8997)) (q (w 0x141a412ce371049 0x351425249c59c6e 0x123431c83c302e2 0x27b671b84e10a0e) (w 0x13ac252832d13e9 0x12457d44eb9c6e 0x228407949f98a86 0xcf250cce3704c2))))))) (q (q (q (q (q (q (w 0xcf61d9843b12f2 0x37f21d9c46f18f5 0x280a4bccb4f08ea 0x2d2409c8130d4a) (w 0x11bc090866d02f2 0x67c1574179810a 0x2b2c4ef4a318592 0x69c28a8bdc93bf)) (q (w 0xbac0b38a56834f 0x38dc342861d10e6 0x19ae33587389497 0x38dc3d083a10a0d) (w 0x33e40a086108a0f 0x38dc0538a2b04ca 0x320c3b389b094ef 0x25c08689a28ecf))) (q (q (w 0x38dc05749a384ee 0xc0c281861a815f 0x19344b78143077e 0x14c28386110c26) (w 0x6dc27d845f018e 0x26c671b84e10d4a 0x38dc27086a514d9 0x16ac238841c89c3)) (q (w 0xfec59488390452 0x11c61de84e0883b 0x38dc64687f70a85 0x1fde4fc873889c3) (w 0x76a0eece3703b9 0x38dc0ec41db9c6e 0x77e71b81de83b3 0xbb2177ce3705dd)))) (q (q (q (w 0x38dc07942ed9c6e 0x3de71b80f681e7 0x3e207ace3701e9 0x38dc13040f99c6e) (w 0x98e71b826284c3 0x97a175ce3705d5 0x38dc132425f9c6e 0x117e71b845e84cb)) (q (w 0x123a246ce370919 0x38dc4e1448f9c6e 0x279e71b89e69387 0x1b5a248ce370921) (w 0x38dc22846d79c6e 0x124e71b849288a3 0x2a02257ce37095d 0x38dc06049f99c6e))) (q (q (w 0x137e71b84de8183 0x2912278ce3709e1 0x38dc27d4a459c6e 0x1cbe71b872e89f7) (w 0x2dea540ce3716f9 0x38dc2ff4a879c6e 0x181e71b86068bff 0x18fa30dce370c35)) (q (w 0x38dc684463f9c6e 0x190671b8640951f 0x191a549ce3719e1 0x38dc35f46479c6e) (w 0x1d9671b87648d7f 0x1352378ce370de1 0x38dc38744d59c6e 0x196e71b865a8e1f))))) (q (q (q (q (w 0x3452395ce370e55 0x38dc3b74aad9c6e 0x1e4e71b87928edf 0x1e5a2c3ce370b0d) (w 0x38dc39247979c6e 0x4fe71b813e8e4b 0x207243fce3710fd 0x38dc403481d9c6e)) (q (w 0x228e71b88a2900f 0x25da3f6ce370fd9 0x38dc49f49779c6e 0x26b671b89ac927f) (w 0x26a24c0ce371301 0x38dc46149a99c6e 0x1e6e71b879a9187 0x2452491ce371245))) (q (q (w 0x38dc48049159c6e 0x25fe71b897e9203 0x1e824fbce3713ed 0x38dc03d47a19c6e) (w 0x1f7e71b87de80f7 0x16724f7ce3713dd 0x38dc5d5459d9c6e 0x231e71b88c69567)) (q (w 0x3002085ce370215 0x38dc5174ad39c6e 0x6ee71b81ba945f 0x2fd249ace371269) (w 0x38dc2f54b0b9c6e 0x11e671b84788bd7 0x17d2468ce3711a1 0x38dc2dd45f59c6e)))) (q (q (q (w 0x23c671b88f08b77 0xd1206ace3701a9 0x38dc10c43459c6e 0x1c2671b87088433) (w 0x27023bbce370eed 0x38dc4f949c19c6e 0x2c6671b8b4a93e7 0x261a172ce3705c9)) (q (w 0x38dc11e49879c6e 0x21e71b8086847b 0x27d214cce370531 0x38dc30c49f59c6e) (w 0x241671b89048c33 0x3102479ce3711e5 0x38dc1294b299c6e 0x273671b89cc84a7))) (q (q (w 0x332a390ce370e41 0x38dc6574b3f9c6e 0x2d4671b8c8c9697 0x23525b1ce3718e9) (w 0x38dc4ae48d59c6e 0x28d671b8a3492bb 0x5a25bdce37189d 0x38dc48641699c6e)) (q (w 0x256671b8958921b 0x25d246fce3711bd 0x38dc41b49759c6e 0x36671b80d8906f) (w 0x2302154ce370551 0x38dc62c48c19c6e 0x7ce71b81f296fb 0x29521f4ce3707d1)))))) (q (q (q (q (q (w 0x38dc6684a559c6e 0x5c671b81709757 0x15825e0ce371975 0x38dc2e545619c6e) (w 0x1d6e71b875a8b97 0xd024edce3713b5 0x38dc1c543419c6e 0x2f4671b8c968717)) (q (w 0x15ba1c8ce370721 0x19bc131456f9c6e 0x3a40834bf18996 0x3a418c41078fda) (w 0x11e00480468633 0x205a022c0450239 0x1cdc39a873d104a 0xa6c0ed411d82fe))) (q (q (w 0x38943a247ed85da 0x197c3f680f4902f 0x280c26586390d0a 0x5fc2608c7a97eb) (w 0x5a45fa873c9803 0x5a63f7873910fa 0x5a44f58bf90e2d 0x3004662804900c2)) (q (w 0xbcc70b8369093a 0x476024811c82d3 0x127425084d10e91 0xe4c211873906d2) (w 0x2bfc17c86c511fa 0x30044b1887d02d2 0xda424e849f07e2 0x47466241699c2e)))) (q (q (q (w 0xda424e81690982 0x1d9208ece1710fa 0x414167416983de 0xb3c02f817e859f) (w 0xb3c0308ab2859f 0x2f2a167ccc511fa 0x108e1b4839380c2 0x2dc4179830f0679)) (q (w 0x14603833d86d2 0xda40048939023a 0x1244bb46c5823a 0x25de273811c8e2f) (w 0x9ac07282430461 0x2c1c4bc8c5d024a 0x104c55088950a36 0x221c19e803900be))) (q (q (w 0x25dc4b38b4f08fa 0x2416784230d8a 0x2aca072c11d06d2 0xfc63d82af0566) (w 0x139c70b8bcb0402 0xe4c0728369023a 0x36c417540e586d2 0x4962658685023b)) (q (w 0x106408089cf0169 0x228413240b58826 0x1edc59187ea8403 0x1acc43b42318f52) (w 0x331402f8c7a8487 0x331402f817f196e 0xcf66bb845e859f 0x23c4c443938e82))))) (q (q (q (q (w 0x257c39b81f90676 0x2430084f90a02 0x124211873901ca 0x22144c284c1059e) (w 0x331402f884f097a 0x213c4c2888512e6 0x337448244e786d2 0x12439c84cb0cbe)) (q (w 0x13e60728423198a 0x13e2280c8fd0c8d 0x11f61b4849d08fa 0x132c32f8cdd0e2d) (w 0x21dc31c8de489f3 0x1dec17d87f08c8f 0x331402f80490846 0x24e40728741059e))) (q (q (w 0x127c1ec847d0012 0x13e439c46c586d2 0x1b140728cc50846 0xacc41b87a88847) (w 0x12422f82af014e 0x1d041678cc5007e 0x108c24e84a108fa 0x117a01fc0e506d2)) (q (w 0xfc39b4423814e 0x315a01fccc500be 0x1d9c2a183bd0c62 0x1cdc3a0873b09f3) (w 0xf6424e84a1007e 0x17c167847d093e 0xda40728cc50092 0x126a01fc4e70e8a)))) (q (q (q (w 0x2a641d4405f87ee 0xd3c0da8caa81cb 0x176c2ca8260836b 0x6c459042cf84f2) (w 0x1cf41eb873686d3 0x11f626f88810e86 0x228c16182810c19 0x114433d8a870eca)) (q (w 0x1554179837089cf 0x281c149860108c2 0x30940f385190a6e 0x54c0028b9b0346) (w 0x11f2149c067003e 0x54c149826f040a 0x15f439e429380c6 0xa5614a8c150302))) (q (q (w 0x79c1b8c1ef1145 0x279414a447d8336 0x9c40a9847d0266 0x19f439e4295840a) (w 0x14241de83a70d46 0x11841a3836108ee 0x1304099819b03ce 0x2cec39f817f13ca)) (q (w 0x9bc10e8295020a 0x1240a98601198e 0x574149806700c6 0x4cc0e282ae80c7) (w 0x68c0f38949182a 0x18e663815300c6 0x19e0f5891704d9 0x307c033894903d5))))))))) (q (q (q (q (q (q (q (q (w 0x54c031883d000a 0xc0c56b8d8480c7 0x16bc5c64067917e 0x2d120d1c80f167a) (w 0xcc150429386a6 0x96427d4295853e 0x227c2fd44618ca2 0x2f1c1c442bf857e)) (q (w 0x1a0c35788750866 0x1a439f447d8cf6 0x165628a8ba080d3 0xa7a2edc1110efd) (w 0x185c30e8cd705c6 0x17ee10680c10996 0x207a318c4a110fd 0x15cc48046c5878a))) (q (q (w 0xb1406a87648e2f 0xc0c621887681ab 0x1ba619986e88ecf 0xbb417789470472) (w 0x166a3bdc67b0d96 0x9045e4451f8a3e 0x250c4358b508483 0x16340de877a8fe3)) (q (w 0x5436a41bd8b1e 0x14c18383aa907b 0xcb430284a4860f 0x12241d283a70026) (w 0x2aa1d2c171018a 0x5c416b89cb00a6 0x88c2e185aa85af 0x122641887388447)))) (q (q (q (w 0x1c540c181891239 0x20c6265861d0542 0x23e04786590879 0x1ce21b1c3631629) (w 0x6042b646598df6 0x1bee2378b3a8adb 0x31ec28483171709 0x394459d8e51020a)) (q (w 0x213e7288b3a862f 0xc5e728831702fd 0x1eca435ce310fb5 0x39441d945db8bb6) (w 0xc5e7288b3b062e 0x394459d80d718f5 0x30fc0f6401b8036 0x21841d441eb83d6))) (q (q (w 0x840f5873917d6 0xef406b8ba505f6 0x225439f824b0172 0x41423780b30116) (w 0x394442783170036 0x414427846f011e 0x394463d801b000e 0x23e2218b4e8037)) (q (w 0x1d22059c9b305f1 0xc9420189f5029e 0x6c06b843d05f6 0x219c516846f077a) (w 0x1c8c171895c83db 0xc5e1f6843a8497 0x31ea1d4c1fd0c19 0xce456a43b38c02))))) (q (q (q (q (w 0x91e21f828f048e 0x19b40bc8c0f01ad 0x414237817f0016 0x17620bccc7b0036) (w 0x5e459d43398bea 0x1d343cb874682f3 0x32cc070803b136a 0xef444a8b3b0116)) (q (w 0x18040828b850a12 0x5e45a7896102fe 0xee63d86fb18f6 0x1cfc59d800903d9) (w 0x219c17c8a390e86 0x31ec27e803b145a 0x1f94605408b82f2 0x22c0e18509004e))) (q (q (w 0x6c0828b3b08de 0x5e463d803b0012 0x1e4a004ce5102fe 0x54265401b81ca) (w 0x53201dc1f9002b 0x4041ff408b830a 0xa7a070c009020a 0x1834585818304ae)) (q (w 0x9cc171882100aa 0x15632f82e704ea 0x4fa072c8710e71 0xcac1b7410194f6) (w 0x12d4685896f086a 0x1240d68264829b 0x5e6265845f0cde 0x181a0d6c0c509f5)))) (q (q (q (w 0x24520f6c0110026 0x99214fc033006a 0x5940ec43ff841a 0x10bc27941d982ce) (w 0x5944d84403813e 0x19e466b82650186 0x13362668738885f 0x2ba27ec3e90fa5)) (q (w 0x8142cb45f58576 0x4f46bf82650b2f 0x1bee5aa87d88cdb 0x1e7c3d1872f0f4d) (w 0x141e283845e8f2f 0x1ce23f2c2b710e5 0x4d452e47958f2a 0x218657d8738909f))) (q (q (w 0x25604a82c90441 0x1fac3c788c30f8d 0x322c19848678fb2 0x10ca198ca290c26) (w 0x200430b86b1059e 0x21c66108738859f 0x4c016837f09a5 0x117c24686b30656)) (q (w 0x1f4443b87a109f6 0x271210cca350432 0xb4009848d19d6 0x1acc21984fb08be) (w 0x21ce3d084d390ee 0x2caa443c2bb100d 0x134c21a489f87e2 0x21dc4c086b30f7e)))))) (q (q (q (q (q (w 0x1f0428387da89a7 0x321405744d389a6 0x245e250848c9143 0x12c41e1894b09ed) (w 0x271435886a30a06 0x247606084f1091a 0x1e862698ac90f41 0x26c3588a351415)) (q (w 0x1d9a3cbc7970182 0xf7402680f5006a 0x1a8c28183c3167a 0x2714052863b0d62) (w 0x132c06084f1091a 0x1ce21e1c3031302 0x9c41b849439896 0x1c4638887d086e3))) (q (q (w 0x1bea170c2e116d5 0xffa37dc6b1059e 0x140c50f43ff814e 0x257e1ea83c50606) (w 0xf142228449172d 0x25864df830307aa 0x259e3c78aef0b0d 0x25ce05383c30f3d)) (q (w 0x1e243e98b5d0add 0x25de3c987c08adf 0xa46201829107a9 0x1e82201cd9d166d) (w 0x29f45f647a192e6 0x257c2818ad706a6 0xf5418189bf078a 0x25ce40583dc92bf)))) (q (q (q (w 0x19ec3fc82e115c1 0x262626f888108a2 0x26c63d488c30f45 0x14224d9c6d11311) (w 0x235422180eb0c62 0x21dc359810509ba 0x19e44ad44dd87be 0x256e0f58bc88c63)) (q (w 0x29524e5c2790531 0xaec41b49cf8576 0x283c23c49eb941e 0x287e1478bc89417) (w 0x28a63f383e90f8d 0x2df2516c4d30896 0x7c45254a399a92 0x8d611a862e83e3))) (q (q (w 0x142c2898a710345 0x7e40ee41a3958a 0x554120895a8c5f 0x44e141811292b7) (w 0x1ce2525c8fd118d 0x1244ad4a5d930e 0x29c643b863901ea 0x1fac4f68d4509d5)) (q (w 0x21dc31c81710f56 0x1b6c287861893db 0x181253dc0a50c26 0x58c51c4a7d8e12) (w 0x1fc615d87f082c7 0x7fe06582bb03fd 0x2ace05381a50e81 0x224a57dc0491065))))) (q (q (q (q (w 0x1d0443f809f1b56 0x12402580511066 0x21dc3cc8a2f0d82 0x23c3a04aff8196) (w 0x1f1c591879e811f 0x2bec5174b078f5a 0x2c8634282ec95f7 0x74e0e981ff0e71)) (q (w 0x2d163d98e1f120d 0x29720e9c1d30e79 0x1ce20ffc0cb03fe 0xd643844a5d94e2) (w 0x261c52e43598316 0x2d561e2895894bb 0xad401781fd1a99 0x26a45178799056e))) (q (q (w 0x1eac106865109ea 0x7f44d644f58196 0x28bc5388dd296bb 0x197415b8b5c96d7) (w 0x14c5aec73b024a 0x1cf427a8a2f009a 0x1fc43cf44f583a6 0x1cf406584f50f8e)) (q (w 0x387a0e9c74303a6 0x232a27ac443169e 0x62c40e47f18ac6 0x7e457f827f056e) (w 0x197c39c884705aa 0x14742658a710d0a 0x1d3406582550736 0x232e3a1873d03a6)))) (q (q (q (w 0x1ee44c885870f65 0x23c2c34aff89ea 0x36c439d87451696 0x23e46581d30e9a) (w 0x11bc10680cd1431 0x1cea50ccb4f0e76 0x36c450c8741111a 0x232c0e9873d0196)) (q (w 0x3462047c743011e 0x29ec4e041d396b2 0x254c5ab81d30e72 0x147439f874d04a6) (w 0x248435984cb0c76 0x21dc36080e9131a 0x74e004874107be 0x1862446c3bd09b9))) (q (q (w 0x1a4a465cd190a16 0x3e41968013088e 0x18ec46f88d5146a 0x1b0422e837d0996) (w 0x1a4e43f83df10ee 0x1d0c04781d30e79 0x1cf4065824a83a7 0x27060048741014e)) (q (w 0x1ec43ec827912b9 0x270639d80a71382 0x23c004874103a6 0x76c01b89d083a7) (w 0x3bc052809f10a6 0xdf439c81f90d26 0x197c360845d1196 0x1474265887710fe))))))) (q (q (q (q (q (q (w 0x1d34004874107be 0x74c39e80cb0736 0x243a089c1011e 0x1d0201bc743011e) (w 0x1e6402480a708ca 0x1dec2c7408f945e 0x256c39c41d3878a 0x1dee28a8d1886fb)) (q (w 0x214e3e381ff0f71 0x186c31d86a50749 0x297426588770f26 0x7fe0ff87b3078a) (w 0x2ab434a83591aa9 0x9fc14082b70256 0x17ac38f81f90096 0x132c38787390cbe))) (q (q (w 0x2ac43df8a2f14e2 0x3a442981ff0f5a 0x7fe3a182550a3a 0x27b21accb550f65) (w 0x1d2234ac7ab1566 0x69421e83d912a6 0x110c34a8b290e82 0x1e641e2879307aa)) (q (w 0x21dc36084510d96 0xadc15a83a88d2b 0x1e9446388a31a8a 0x1e640268695115a) (w 0xdc0ff8359145e 0x1b0420187c286b3 0x3c559809d07ce 0x28bc3cc870f10ee)))) (q (q (q (w 0x161c22c84530f5a 0x1e7c1a08dd91696 0xd6455887c70f7e 0xd6601b81ff01d2) (w 0x1ec41f3c2bb118d 0xd643ec87a304f2 0x371452e41ff83fe 0x1eb45588b6a86b3)) (q (w 0xd663a180e906b2 0x12445be80a315c9 0x7ec0fe87090c1e 0x19745a8871d069e) (w 0x1ee43ce89910f6e 0x18ec0b8866f0d0a 0x2d743a644038996 0x5c42018a2f00a6))) (q (q (w 0x1d0c39f84cb0c76 0x14740ff814f06b2 0x1a6453e41ff806e 0xf1c1e484a3094a) (w 0x1c0424680510096 0x13d43bd87390076 0x155c1cd87b90f66 0x1dec368873886b3)) (q (w 0x13d44f3435986b2 0xad40a244038f66 0x7e437881d9056e 0x24bc4038847054a) (w 0x1a1432f861d0e72 0x14743f584cb14e2 0x1d020a2c0cb04aa 0xadc02488331c7a))))) (q (q (q (q (w 0x12c3cc827f0502 0x1c7c0fc8bf500a2 0x51453887390bd6 0xdc1ac84030196) (w 0x38fc3a0414583fe 0xa0415b804908ca 0x7e45fa879904fe 0x29c439c85eb0e3e)) (q (w 0x51439e80cb0e9a 0x7fa0a2c74303fe 0xdc0a7814515fe 0xa960a28db083b3) (w 0xd663d288a70b0d 0x81460988010e59 0x2ccc4ea81350c6a 0x14541ac8ab305b6))) (q (q (w 0x37f415287410196 0x53c28a81d90e9a 0x7660a281ff006e 0x1eac51789190f31) (w 0x1a4471982a2854b 0x1c3c25183c9013e 0x1ea425b8b290f32 0x9e4456827f0502)) (q (w 0x29c3cc42a38196 0x2bec3a082a306b2 0x7640a281ff054a 0x23c39d41d98e7a) (w 0x5140ff873d03b2 0x53c63d408f8e86 0xde047803701d2 0x2f143288b530e71)))) (q (q (q (w 0x1d0c3a480cb0576 0x33ba01bc0370e7a 0x1d0c6d880cb193a 0x1a143a0873b014e) (w 0x1cf400484cb0cde 0x10c201bc08f006e 0x2c52047c3bf096a 0x34620a2caa10d52)) (q (w 0x12402b87390fe2 0x74e37a81d283b3 0x13ec03a85b30421 0x185469a86050d22) (w 0x12c15b89210c1a 0xa041e383c900a2 0xec38f898d04fe 0x7fe07485eb0e02))) (q (q (w 0x1eaa108c3c50e01 0x174c2ea42a39366 0xb6e68c8738854b 0xd66272867b110d) (w 0xadc15a81fd1471 0x2de4047896e8807 0x114427d80530d96 0x26b2218c45f0a0e)) (q (w 0x7ec0fe804d00a6 0x74a229c9a908be 0x1eaa0e9c67b0fca 0x9fc5bf445988a6) (w 0x2fd446380a51a6a 0x119602b81b7130e 0x1aac681832b09ed 0x1acc2588b7f170e)))))) (q (q (q (q (q (w 0x2e7c3fc82d304fe 0x112c15d8b2909b6 0x1f1c4f8870085a7 0xb3e05382ce8657) (w 0x1274251c4a10a01 0xd661ac87b8894b 0x126a252c037094a 0xec39c815511de)) (q (w 0xd643d681d90946 0x9b21acc4a5006e 0x5542b181e706e2 0x1fbc5fa41559a32) (w 0x12940ec81550e72 0x1ee20aac73f06b2 0x25ac56341e78546 0x392a151c037130a))) (q (q (w 0x33406b846f0642 0x1cec550827912ba 0x1cf415180370c06 0x155c0aa81e70c06) (w 0xd661078d848547 0x1cec1b8c0a71395 0x79c15187410e7a 0x2a320aac55702aa)) (q (w 0x145425e8a63092a 0xdac0968c9883cf 0x56452c8aa9192a 0x6944f0800b06c2) (w 0x5663bd8515157a 0x69455e81e71542 0x55428a80370c06 0xa8e28a89aa83cf)))) (q (q (q (w 0x1cf422c89cb0e75 0x79c5d187411aee 0x10da1b5c03702aa 0x19a43578cef109e) (w 0x1e7c6ec8b070cf6 0xa8c54683d906d6 0x79c5d187411aee 0x2c6a0aac03702aa)) (q (w 0xd9c58e8985110a 0x55601b860302aa 0x76448241e790aa 0x271c4648135093a) (w 0x223c1e8833f066a 0x1cf42a4867d0a12 0x5fc26081050e7e 0xdc0aa8ab701d2))) (q (q (w 0x257439e41d983ce 0x29c39d8db10547 0x243a081d90e76 0x5fc2608b1d02aa) (w 0xdc0aa81e701d2 0xbec5d68cee83b3 0x36c406088d50c2e 0x1d046bb873b0a2a)) (q (w 0x5642ca83d90012 0x5fc2608b491542 0xdc074815503ce 0xd8c484415583b2) (w 0x25bc5d741598936 0x1de41068cd883b3 0x76a0f3c7b90f56 0x15c0fc81d31012))))) (q (q (q (q (w 0x1f1c3dc87e1125e 0x8443d943638e72 0x7e45fa42118f5a 0x2cc401d436b80ae) (w 0xd8c10881ff07a3 0x14740748d190e72 0x2a0ffc1550a36 0xa94570415982b2)) (q (w 0x27641ea87930816 0x1c6c37a86cb0cf6 0x834201421188a2 0x1e7c1a084db05de) (w 0x114433d82111bb2 0x84628e80c10c2e 0x834152c40316a1 0x1e94456871d0cba))) (q (q (w 0x185c3a6873d0422 0x7fc22880c10cf6 0x7fe0748c7b0a3a 0x84622582cf0e75) (w 0x1ce4167c6d10e79 0xd060aa851b1a32 0x28aa108c2110181 0x8443d288ad041a)) (q (w 0x185c1a08aff0e9a 0x146c6fe87410182 0x34d20ffc1ff02aa 0x31ec0ff4211814a) (w 0x11844c541ff81d2 0x114433d80bd0572 0x7fc5d1803686c7 0x116615d84da8807)))) (q (q (q (w 0x1ce224acbc904e2 0xdc241849505a6 0x100c3a0873d03fe 0xf420ffc7450e9a) (w 0x31ec0ff42d381d2 0x9e422c41ff81d2 0x28c07b43d18e76 0x1d341e8873c8807)) (q (w 0x2e8c3a043d183fe 0x1e744c882d108b3 0x1ecc45683e6892b 0x50a0ffc1ff07a2) (w 0x1ab432480df0e42 0x7ec0fe8b1f0c1a 0x1acc228867b1182 0x21540ff40df90ee))) (q (q (w 0x117c6ac84fa83ff 0x3a46f5803a87a3 0x3d46db87ec8947 0x12fc4b581b8894b) (w 0x23f440341b9897a 0x18ba25bc4510cf6 0x2f0c17244bf9bd6 0x12fc31780ed00ae)) (q (w 0xb96265865f01d2 0x12ec0c3869b0255 0x19fc54d84110b7a 0xaec55c8923106e) (w 0x1d243a6873d0a16 0x5fc06984831a32 0x263437684510cf6 0x16ec17185d08977)))))))) (q (q (q (q (q (q (q (w 0x7e44b288650782 0x1eb43dc87b70ae6 0xf06228871b0dea 0x7e4265865f115d) (w 0x15c0eb8198897f 0xf044c686ed097e 0x13a425d873905ca 0x12dc0ff803701d2)) (q (w 0x142c69743c182aa 0x1ce417281350782 0x7fc25b84e90976 0xb960aa80e9006e) (w 0x22ec18885f308fd 0x1424263849d08ee 0x13046fe8b09168e 0x15cc3a443c1820a))) (q (q (w 0xf0423fc3bd17be 0x114437a851b08d6 0x146c1a08d190e72 0xb9401b81ff02aa) (w 0x9c466a800a8683 0x1ce423f82bb0e42 0x114425d867b0dea 0xfc2608b4909d2)) (q (w 0xd0425b846b0e7a 0x55401b80e905ca 0xd643d642e583fe 0x2574248845f09f6) (w 0x27340f3434181a6 0xfe40ac41e791fa 0x1b3421f843d062a 0x29c066874108de)))) (q (q (q (w 0x1c7413c87390682 0x79c260873b0e9a 0x132c33d861d0462 0xdc241851b08a2) (w 0x56617281ff02aa 0x2df40a18001042d 0x7f430686490cc2 0x2d4449f8a870586)) (q (w 0x1e744c884950cba 0x56401b851d0f72 0x114433d80c10c2e 0x11bc4d2400185ca) (w 0xdc414c8741019a 0x439d874d04f2 0xb940ff803702b2 0x12742888a4c8003))) (q (q (w 0x305a0acc3d10db6 0xb9439d41e7881e 0x26441a284ca842f 0x146c0008dfd0e82) (w 0xd060aa82e5042e 0x29c1a086250531 0x146c6fe8741042e 0x79a1a0c1550002)) (q (w 0x2cda0dccb4f0372 0x1244008802d00ee 0x24fc168845f09f6 0x189414c80a70736) (w 0x85c0dc8741014e 0x40ff80370682 0x29c31282a28003 0xb9439d80090e82))))) (q (q (q (q (w 0xaec06f41b98002 0x81c00487410e7e 0x124430b8cef0e7a 0x29c241851d0182) (w 0x1d0439d81b90c4a 0xb9401b80010012 0x7cc244800a81bf 0x3a40bf84c11692)) (q (w 0x7fc172873b0372 0x37c01f800102aa 0x6040f24001806e 0x1ce206fc739006f) (w 0x13407a41b99a86 0x79e28681c083cb 0x197413c871d0549 0x114433d87a7041a))) (q (q (w 0xda0f9c0c10c2e 0x1ce42c7855f03de 0x1efc16983a10746 0xde02484510dea) (w 0x156a0ffca691765 0x247a10bc1870aee 0x274c68542a38186 0xb4e11e8573054b)) (q (w 0x1bda172cca30b1d 0xbec1ec88d304ce 0x1b4c3a0843f087a 0xa042bc857b0256) (w 0x12bc54382711322 0x1c3437087050bb2 0x30429e84430cf6 0x16c43da863f08a2)))) (q (q (q (w 0x1cec36881fe84cf 0x9c40b384cb0c3a 0xaec463827f04f2 0x17dc2b987f90e9a) (w 0xaec2d884510e36 0x99e000874d04ce 0xf5206fc1ef01bd 0x3c41f44341874a)) (q (w 0x29c22c43458ece 0x9b410e81ea86b3 0x26b20a9c1531812 0x26a402681fd03f6) (w 0xe961388a1686e3 0x1ce21e0c2810f05 0x6044da43d19586 0x1166221872a881f))) (q (q (w 0x269223fcd0d0015 0xda224ac9470886 0x19444638167013e 0xda63fc84fb0e2a) (w 0xaec1d2c3a5118d 0x12ee70084af8e7a 0x2f4c25fcb230e79 0xea226dc4510cf6)) (q (w 0x19745a88d450586 0x114433d8a870f3a 0x1c5414081928753 0xea415d87f915c2) (w 0x2a1c2ab8987009a 0x3d427d84510cf6 0x21dc31c874d09b6 0x25643d941938976)))))) (q (q (q (q (q (w 0xd7c1db83bd0df2 0x25c3ab846905f2 0x2dbc18787b10f3a 0x1cc01780aa861f) (w 0x2c8c32887150506 0x2c1c18782bb15c2 0x3d4024800f0326 0x19ec31c84db09f6)) (q (w 0x10a425d845110ee 0x68a0c9c74d04ce 0x1ed41818b610a7a 0x1acc228870d0dea) (w 0x1d0406086e110ee 0x29451b8bb28347 0x1f4c1f4828108ca 0x31c06187f915c2))) (q (q (w 0x155c0d182bb0196 0x132c30e874104ce 0x64c228867b150e 0x68e12a874d0002) (w 0x16a2187c2711071 0x379c4da85af0ac6 0x2c114830f1146 0x114438680631076)) (q (w 0xf042f5430f994a 0xc3e024830f0e72 0x181409581fd09cd 0xc3c07b80a51706) (w 0x2a1c43b86390e82 0x11443658b450cf6 0x1d92187c0c50192 0x1ec418781fb0586)))) (q (q (q (w 0x3a40d18ab11bfe 0x99c00081930e9a 0x50433241a3895e 0x19e46778a2b0192) (w 0x1ed43d8879d1322 0x3922187c2670002 0x13ec3288715013e 0x2b84591828117a6)) (q (w 0x68c18782bb0ff2 0x19ec31c8617150e 0x1d0422888770182 0x64e133874d0326) (w 0x129c4f384430201 0x1ee425f879c8347 0xa0625d84510cf6 0xd7e5e980cb164d))) (q (q (w 0x3c59b82d70f45 0x2f142308073005e 0x13ec328871501ea 0x2b841c180ad06be) (w 0x18e421482810576 0x114433d823110ee 0xc3a007c4bb0326 0x362a039c7b9150e)) (q (w 0x3c3a0807306be 0x30433d86390c2e 0x3e25d845110ee 0x189c25082c50375) (w 0x1c4052849d0c0a 0xd141f48347006a 0x114438d867b0906 0x18145c384e680e7))))) (q (q (q (q (w 0x19ec543804b1aaa 0xd6c1d5419388a2 0x3c4052823197da 0x1a943e38a2d0606) (w 0xa063f087e710ee 0x123430d838112dd 0x1242508a450aea 0xa041b38c83093a)) (q (w 0x30c06384830aae 0xa063f088770c72 0x2cf40788a4512dd 0x1b2c3e38a2d011e) (w 0x21dc359863908a2 0x7c2162c7e10fce 0x2c0458739125e 0xf64162803f03e3))) (q (q (w 0x145c55e89ab144e 0x31c12a84830502 0x2e8c26587f90e82 0xd9c0f842818576) (w 0xd1c1a287c7007e 0xa042608b49093a 0x95424187e70ef2 0x2e8c26587f90e82)) (q (w 0x1f6a0f8c2bb017a 0x4aa140c3e9145a 0x198c10a857d0362 0xa0405280030c22) (w 0x231c13f87f902ce 0x2a0c3df40038576 0x6ea001c2550006 0x12425080f70422)))) (q (q (q (w 0xc1b38c83093a 0x30c06382bb0906 0x18e4228871b0cf6 0x64c59b421190ee) (w 0x64e22f88d50026 0x2c252808b0e71 0xfc0c980f1014a 0x289c1ec80030736)) (q (w 0x84428b8abd1356 0x1d0406180c70906 0x21dc31c84510cf6 0x7c413f84cb0cbe) (w 0xe15d8ba3118e 0x132c30e816703fd 0x562045c8c704e2 0x3a41f488e30982))) (q (q (w 0x346c30641598906 0x9ac69a8147043a 0x22c0ac80a504da 0x1fe40b384650e72) (w 0x9c4074898d0dda 0x22e15d88c704fe 0x174c2fb83850bf1 0x2354219832d088e)) (q (w 0x145c4d58a2707b2 0x120c22f80491906 0x114438d88770d66 0x34c4506826a828f) (w 0x3c405284a50e72 0x22c39f803f028e 0x7c413f800309d2 0x19ec31c865f04e2))))))) (q (q (q (q (q (q (w 0x21dc26588c703de 0x2e8c3a087f908a2 0x3c1338001017a 0x1d02001c73d0576) (w 0xaec0018ba306d2 0x3c13382550e7a 0x117c03b8d848007 0x18943d5400f8922)) (q (w 0xc39e82bb118e 0x1dc591873a80ef 0xc39e84510cf6 0x1de2398b808007) (w 0x1a22045c0491905 0xc0c12988bf014a 0x1acc35286390e5e 0xa05ec8770d82))) (q (q (w 0x22fc3ec414790aa 0xaec33b41598fce 0x111c40888bf0f62 0x2ac43a98159089e) (w 0x4243a080e901d6 0x1acc228871b0222 0x11c20acc00910ee 0x1cbc26e840b01de)) (q (w 0xc0c43f88bf04a6 0x1d043f387d90f8e 0x21dc36086b30c72 0x43a341938012) (w 0x2f605e874283e3 0x64c004874103e2 0x4001814702b2 0x14f451241598e7e)))) (q (q (q (w 0x11ec4fd83bd171e 0xd1c004810517ce 0x1d0443f88930942 0x114438686f50012) (w 0x1d1c3a188770d82 0x40ac8e010e9a 0x1a320acc1470006 0x14c0268981089e)) (q (w 0x1d0422e876701de 0x113c55d41938012 0x64c2428b3d11aa 0x1acc12984ad0956) (w 0xc0c43b86c10c72 0x64a0ffc0090e82 0xc0c62d834f0a06 0x16220c9c0090e82))) (q (q (w 0x44469421186fe 0x113c21580f90d1a 0xb9c62a40f9885a 0x856407872b0be2) (w 0x87613f85bd0671 0x3bc052833117d9 0x1a940c9898106a2 0x30437088770d82)) (q (w 0x3e4004874107c2 0x243a08ac506a2 0x14f431c84510dea 0xe5409f80c10dc2) (w 0x371439f88770d82 0xc0ac81f10e9a 0xaec10e808681f3 0x7fc10a87ad089e))))) (q (q (q (q (w 0x1d0407c84ad0956 0x1c6c38686f50cf6 0x7c43a68dc508a2 0x217207cc0030012) (w 0x874180844f0d92 0x2ae41eb8829057e 0x4fc1f0873d0576 0x114438d870d0cf6)) (q (w 0x28920c9c4cb0c3a 0x113c1e585890be2 0x64c25684ab042a 0x1c3437a81110e82) (w 0x14f41cd800908a2 0x5643a68dc501f2 0x3e63a1800303e2 0xf640e18891092d))) (q (q (w 0x130421a84370886 0x125c2218a5a82b3 0x1d9c1de83470386 0xc0c0ac80ef17da) (w 0x1a940048741020a 0x1cfc26088770d66 0x51c074817f03e2 0x248a0acc0f90006)) (q (w 0x16c439e87490576 0x64e28c8b110e9a 0xbe40f8c3f10935 0x13040828b3b08f6) (w 0x5fc0ac81931476 0x400480e9028e 0x269a001c0f90006 0x8c435686a10d62)))) (q (q (q (w 0x3ac07680c316f2 0x3e600487410606 0x51e34188751971 0x5663a289f11781) (w 0xbba0c9c05306e1 0x25643d841ff83fa 0x8c61e287ac842b 0x100a0ffc27503fd)) (q (w 0xa2410d426780a6 0x2b8429d8b0e84ff 0xa0615d85ff1246 0xafe3a0844912bd) (w 0x76210ac2310429 0x10c404780a516f2 0x10c407883a483b3 0x25bc1e142c58576))) (q (q (w 0x2064532861285af 0x24c07b84fb00a6 0x1edc61c8a9b08aa 0x1d5c0158d0d08b6) (w 0x29fc0ae82470016 0x2714221861b0a32 0x1c1443b86390462 0x1acc37682bf0182)) (q (w 0x1ce420586cb0d4a 0x27142288877131a 0x1ed411884a30c36 0xae241800301d2) (w 0x6a049c28d1411 0x6e43b86a5078a 0xaec0dd8d350749 0x6ee228871b0cf6)))))) (q (q (q (w 0x116c3fc8b1f1a15 0x91c140876304fa 0x19ec1e287930886 0x14c23f81bb08a2) (w 0x29fc28c815d0036 0xc0ac84b70056 0x6c1b587388037 0x6e0ac84b70056)) (q (w 0x21dc35288f308bd 0x6c3a08053858a 0x1cfc25b81590056 0xae0ac8ba30037) (w 0xc0c1f482910f25 0x114436587b50462 0x1d0402988770d4a 0x6c25b84830056))) (q (w 0x6e3a2873f02b2 0x12ca007c00f09f5 0x19c30983dd077e 0x112456b88d5009a) (w 0x29c2a1867904ce 0x1eb43ce87a10606 0x114436580e90f6a 0xae43b86b30c72)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,136354945515551),(1,16644522015),(4,1761313),(7,1825612476386348095702638952415254),(10,216198622784774158),(12,136903090692231),(13,8265069188811980013599),(18,7969822195093433688199),(19,995415378846400626),(21,313097000129782311087972194729887992643615),(27,4036739808165791985887622189936601575897423887),(29,25840670990350),(30,8117481711128026448011),(31,14698537099),(34,8523238031402942586995),(35,842272646725001249),(42,8783060808604306422306838868664338),(44,2877827193384122531846),(47,120960977657970),(49,1058469619772547207),(50,69823472938063306794721394),(52,96217938911310),(53,7674777888649368551558),(57,4442129984661722833908910289838107),(59,968390482010407065),(61,23879015370789649801011222),(65,127008291610771),(67,7708226869975078860562607905407028),(68,75264635128894884081279129),(69,129207314800655),(71,1585320400450592800),(72,8671005642625087955083),(73,136901480013993),(74,842269348861288562),(76,3579078225697653907481),(85,25993897478173524536410118),(87,32989040082969),(89,118211728785612),(90,7859263344883545612422),(94,65890921799033715568533535),(96,420),(102,83566574952471),(104,282277532887434866873424109578),(106,53328461668378),(107,123709488152729),(108,517973337956999210),(109,1008908577555210272),(111,747675606757785643),(112,8043730759781178212385),(114,113810192195630),(121,1288047087694594070),(122,1288047087694594062),(123,1288047087694561294),(124,18943649130395890104525148971428175878),(128,972895723186774042),(131,554663030772336848386302378015),(133,27808651527870649867649038),(135,842272098110136459),(137,1441218405171699737),(138,927827291655610446),(142,1441288232414707744),(143,1117015863494377505),(146,136351656149024),(148,13578425000093626638381),(149,222104838832168),(156,13208413748962376736809),(159,50583642456090),(162,71032509456158425936887965),(163,1445778640318627872),(166,1010265470147006238399377178646),(167,1058472921126355058),(168,1040455772025462919),(169,824254948606795890),(170,1117021915707818015),(172,123159933730848),(173,8265127749902600339612),(174,837770147750010995),(175,8486322025807008301102),(177,51509653781110971594074648733632790567),(180,11878760480),(181,127006882013353),(182,102816753746087),(184,10551947481160811274251),(187,9150566911256583331915),(188,4746544413844701197895758948589590),(189,1117019716349010086),(190,16644907145),(191,10604478497),(194,963884132261617799),(198,1116979576859156510),(201,2914851306262841516047),(203,70730646877534465519370282),(204,13356496664934795034666),(206,1117005965138223182),(209,968327252305772570),(210,129208120172658),(211,1058472918575571058),(212,4543799555341497610360748660867119),(213,3837359664879322390560),(214,409845160357314579),(215,932345739991900206),(218,60149737269758787654810196241998233606),(219,355810211233259542),(220,792727002435403815),(222,68462706006793751885182196917301805088),(223,6752305564330484711562),(224,7505377983709173266250119955365938),(225,8302021240248908120221),(227,129206509232267),(228,109416420787301503696896074),(230,1941645),(232,6369444173129812637842476311650351),(233,1020098863909314469027392127008),(236,871539107318122653920235085851),(237,1360113478899417102),(238,1360113478899384334),(239,1360112928808026126),(240,1504280895992488006),(242,10551893412126692425739),(243,7505377983709173266251769289957426),(244,1445708812874612768),(245,833264898855452814),(246,517972787932028935),(248,120960977641586),(249,69519949787682791498407968),(251,1040449723436163186),(255,175925551767584),(256,1292563332980850710),(257,842273747041861766),(264,1657384043480326221),(266,8043708259921694244896),(267,1630361895557357613),(268,4543799557756877097648252462030870),(269,101167352160403),(270,14021219025409131642933),(272,846779546028277874),(273,1121511768084078706),(275,102816619585650),(276,100617327632498),(277,9150593986729276547159),(278,14698602709),(279,819754100241612915),(280,927843784329928762),(281,34456525938062699905761286),(282,4206132396422405898246),(285,986406529786863759),(286,1842031074755280928),(288,127005875413167),(289,343),(290,66497856896849516015362163),(292,842274846889312426),(293,4243016879569996300310),(294,199018785882154),(297,856757880895007686586643243027),(303,1396146674501828646),(304,1396146674501828630),(305,1396146674501730326),(306,1396146124410372118),(307,10551893424771143294983),(317,11437526291494759424041),(319,136901480063123),(320,96723253020555390086504480),(329,13355924648407215857675),(330,1414163272303001611),(332,2176968032515577339926),(335,58830448975883),(336,1414163272303001626),(337,146092642294823502133145452550),(338,15054200548190407368797),(340,70729761325728686972256298),(350,4427700495289705463856),(358,129207784399023),(359,12482633760),(360,282276625233717865230715060255),(361,911156211480180753134780743712),(362,175925887361056),(363,8275507875632336085717309616029727),(364,463901001343385614),(365,1117019716348993582),(366,255041945181199821217651351566),(367,1540279456911474758),(368,777461105199508220569635397678),(370,111230326043575207766655024),(372,129205167079470),(373,175925887434784),(374,175925887369248),(376,36271058496239748084465688),(383,981897974974726225),(387,12322888955435275247623),(389,7261360160768925175141195976376392),(395,972895731307823218),(396,9150580456140795289631),(403,4746653365566915461945481910894726),(405,74961665885246885498052640),(411,995414828620832910),(414,819702963084976142),(416,479173073694514711312470563240277715443739),(417,8154379716069413822612),(427,12175256457150223441930),(428,986350994248163351),(433,265742616732360733),(434,100063678693408),(438,1058472370967634059),(439,1585320401054597152),(440,23878461900905197699457030),(446,127005875093550),(449,136351656902713),(452,1585320401323098144),(453,136351656042528),(454,8117490741968861659293),(456,122414291183444772564230166),(457,963870377963151374),(459,102816485187731),(467,1504246261309063182),(473,16711401505),(486,569514684466311547505743290383),(488,118211392626734),(489,15034097870),(490,1585320401323024416),(491,1414180314733232159),(499,3959881760),(501,1058466323385409650),(502,118211795902578),(503,571994192503022884788084400151),(506,117112149532786),(507,120410953375858),(509,118211661160562),(510,120410684416114),(511,93695994163116321102151711),(512,963886882650996851),(518,9187537021624724111406),(519,9529860139),(522,8670987648019868516524),(523,14021155919493440823394),(525,1630361895557619791),(526,118209782112370),(527,13208413755560050876454),(528,1558296054712647754),(529,391843406298734606),(531,73752592536779443454320793),(535,3457004807909624189105403615391830276984528918),(536,29319661214940391251632150),(537,1540279456911474710),(538,1540279456911376406),(539,1540278906820018198),(540,8486434621845811880075),(552,413),(553,2914851306262841516054),(555,1585320401323098192),(556,119305132630072),(558,1558295504352788506),(559,17594266599438),(560,18136064266755552825303066),(565,10469253151),(566,1121523315909517519),(571,123709622419609),(572,53332488445984),(574,97024377134875824259072022),(576,247724369865023502),(579,8486511163792654278743),(580,1117019715073531950),(582,53332488683552),(583,3579082729847909646368),(584,30790016974870),(585,66528238829624),(586,106393552768328250715398176),(609,75264155662188648540119154),(611,127008761389254),(612,1044962120431624238),(613,432),(614,1121523314097201198),(615,3984933619667954950176),(616,481935741690437664),(617,569520125517628268653828104214),(618,63778184716348),(619,12618009843415447429145),(620,136901480038553),(622,557135886064202096774431907871),(623,416),(624,36573216047057574356574222),(625,56831271426894235342291427456484769871),(626,3383355),(629,117269752542751101043810383),(632,424),(633,123624987840968476690931730),(636,319901816720765743859613968165253381611534),(637,17594266632214),(638,4665493985154719288114523450630166),(639,963870386419859479),(642,6774587278111916776881606179225670),(650,129208120270962),(652,15436898419),(653,15705333875),(655,111829918476949987696984103),(660,13208332681418425950255),(666,208914390679581),(673,10551929453568162258958),(679,113648177664750485791768606),(680,1058448728514723996),(681,13651707627107141738546),(684,11879678120),(688,71946777681972486200700469567958466566),(690,129207784276109),(692,8670987641972487217325),(694,1062978719843958827),(695,38219726894767858523100628846864089120),(698,7248511035),(702,3959832618),(712,911160140673584439623822999596),(713,8670987648569691291822),(715,6644457523),(718,63779392602162),(720,134705409581170),(721,3579069218500345569320),(722,124808731189362),(723,134155586912370),(724,134155586650226),(725,134154512908402),(726,124258908258418),(733,4464598496382667849768),(735,4427732047425400373297),(736,136905641074802),(737,136905640812658),(738,136355885252723),(739,136355884990579),(740,69823362131476081516896302),(741,8265123213310039875616),(747,930967483828784874551069016104),(749,1008908581716049953),(750,936862535436583047),(752,8523364152535823220878),(753,1121511768352768114),(754,9187496480434736799858),(757,3758481440),(762,32439284269081),(765,4243016879570600337430),(766,123155906756641),(767,7181500496),(770,213856219643910),(771,517972787932479526),(772,216055242899462),(773,218254266155014),(774,213308745809960),(776,222652312666118),(777,224851335921670),(778,224853617901608),(779,3449143),(780,544998783407841367),(781,53332488618016),(782,3547451),(783,7600743158843244470320),(784,1441182120482701337),(786,16643465271),(787,27202970889757340920266758),(788,155582103371782),(789,3318043),(790,129205167022126),(791,166029410222094),(792,470998320466051795553780915749505871372314),(793,8043600154838469697559),(795,981897974974750798),(796,3514655),(797,3547423),(798,216057524879400),(800,7785513052),(801,213310893555784),(802,3187043),(803,819741999438757902),(807,3186987),(808,32989308665882),(810,3350827),(811,2213825487468602114080),(812,87420973473838),(813,1035894442466934840),(814,66524144861216),(815,3547439),(819,168780672630856),(821,846779543276372014),(822,7261870192064704909931283600498710),(823,3547447),(824,3350841),(825,100617260425262),(826,1008926726746095772),(828,10551929453568162258970),(830,3473467),(832,1008919576832491553),(834,3547457),(835,481918149437308975),(837,3318087),(838,27506272503542194532073478),(839,222656742391880),(840,224306009833544),(841,2454456319081853858194311482654742),(847,927828391167139870),(849,3481935),(850,3514703),(856,3449175),(857,3514711),(859,15033630753),(861,199018786078794),(862,127008023134415),(863,7181303856),(864,3514715),(865,29017651170518961222123548),(866,8080619713538147221518),(867,123313975794438577060413468),(868,396364600662482975),(870,1040455773166362759),(872,3959808032),(873,1824024375511933004),(875,27506272499040244306853919),(878,1017933926738837618),(879,69521352181640139468169350),(880,3449191),(881,3481959),(884,36271648864110448331882540),(885,1116979579208007713),(886,3416427),(887,3481963),(888,26391433527334),(889,616562451916671906465533198450),(891,1666398390298755122),(893,1042420474522404676952757035030),(894,103915594293390),(895,101716906573991),(896,544988886594871328),(897,932341341542989970),(898,3449203),(899,36272091640008665385730100),(900,409868250168680467),(901,463901001410535438),(904,8265123232001669980187),(905,120960977658003),(907,58829979639850),(908,103915929870504),(910,66524144853024),(911,4026916896),(912,175925887434799),(913,517946946456313882),(914,11807033199947459985440),(915,3039553),(916,932341891634372743),(917,66527366414392),(920,11437526309087281037343),(933,1117016964952383602),(935,1053965468711075873),(941,8264961050187745640480),(946,4026925088),(947,463918595677175822),(948,14020579451587936239676),(951,66527433523256),(952,123159933321309),(953,136903627808882),(955,53331615809565),(961,15717769847113483886411791),(966,70730646661362233630933022),(968,1117016967099867250),(969,53332220174368),(970,1117019716348600366),(971,569518312129322200471960215577),(973,409845160357371918),(976,2564890625063095503373131948253274828727123999),(983,8265105217604838694970),(989,7505070978810781986970028349177906),(994,8634112177563386011744),(996,113648177610738079072419930),(999,129207784415402),(1003,202317388120111),(1007,70730646958599258543751206),(1012,96766553079847),(1017,136901614207129),(1018,8523328116583991533599),(1019,708172733762614003680923615263),(1020,3959816224),(1021,1117019166458323040),(1022,1053962723422486666),(1023,8523382168583667310797),(1025,1013431426891833551),(1026,1058473471284658290),(1029,1855536377958367264),(1030,995413728974946418),(1032,8486484160886587252763),(1033,360331405596942367),(1034,12986944727088460570656),(1035,2031840),(1036,28110587807869520008265734),(1037,1035943925054292115),(1038,6125540257300004097690147737665578),(1039,66196436693305054948753422),(1040,130868396936808676827742222),(1041,1032478264744939676290152759368),(1042,287),(1043,247715023680618510),(1044,66526628085819),(1045,12282380345),(1046,118210050646062),(1047,1117019716349132998),(1048,18136064257743956060880902),(1049,127008023109774),(1050,1121499123834781831),(1051,7181402172),(1053,8486466158039661658246),(1054,13023617514661728215054),(1055,11142297321521979711530),(1056,102816686727282),(1057,136901479940249),(1058,8670816494190054449266),(1059,175925618925600),(1060,8486322025257252274310),(1061,4243233054552609906714),(1062,1504255607157899278),(1064,1040440377856114857),(1067,100948589850123809736286222),(1068,104576326557677776622018591),(1069,842271545871089778),(1071,1396182408629731366),(1072,129205166784558),(1073,175925820325936),(1074,1657391190573965353),(1075,614088989689704316686761353303),(1076,1008926173902356513),(1077,1035951070201561121),(1078,1044962122311065646),(1079,3579064710502268796942),(1080,1058472918575366190),(1081,3579064714897765163030),(1082,3514721),(1083,428),(1084,819742001720664094),(1085,70730241085243671257890931),(1086,12550856818),(1087,517964540790104090),(1088,3416379),(1089,490938543704014888),(1091,1441278886632972320),(1092,986407080079966322),(1093,8043496567099238236206),(1094,557107777653434323411017146399),(1095,3481903),(1097,12765664862997775466522),(1098,123709286916303),(1099,9150638968851158327395),(1100,1445722004530806822),(1101,2029358041783033077782),(1102,136351656050720),(1103,1121520566727778418),(1104,29319882544341879888281625),(1105,3758489632),(1106,113812741693455),(1107,9150593984536427307062),(1108,29319698144468883111936022),(1109,3416445),(1110,1117015865104793657),(1111,11142887295272188502030),(1112,842267148361449518),(1113,120411020517523),(1114,11745353867),(1115,1062978718233223343),(1116,13892968607),(1118,1062978720179241074),(1119,103367400792108542871592982),(1120,4026990640),(1121,4243233072146943696927),(1122,108203104070562660382826534),(1123,4026990624),(1126,1053958323832209555),(1127,93698650494264034789171231),(1128,6979977264),(1130,47834259308566),(1131,8633787858466026315806),(1132,1058470169796796589),(1133,111229809408600771780157470),(1134,116560246309013),(1135,10551893420373029634070),(1136,932347939015483531),(1138,102816686727315),(1139,436895348779548721),(1140,3481969),(1141,128653464543262),(1142,129206173802669),(1143,950361788238839923),(1144,2332729671694044334416522490560518),(1145,100948884998028436179181582),(1146,69823804974949733793915039),(1147,8634058125027579117706),(1148,10671595673),(1149,846779546565206150),(1150,1523773),(1151,129207314825423),(1152,486447589735653418),(1153,8486484158686758821927),(1155,1585320401255989280),(1157,792726452680319022),(1158,8265069188805604884512),(1159,12550873269),(1160,720662261974933565),(1161,98967926169768),(1162,58830449360938),(1163,121502545149984),(1165,1053945129088696458),(1166,282279648729002655303472824352),(1167,1918659564040838266886),(1168,3416435),(1169,7785504828),(1170,6789158511833712328838),(1171,1117021357562339383),(1172,950359589014364275),(1173,1058472920454586482),(1174,136349642858551),(1176,842273197286113395),(1177,129207784038539),(1178,96723216208173269390852128),(1179,931005871429888218025383362614),(1180,986405979695497331),(1181,120410953302163),(1182,2029367053930090143766),(1184,96218677321870),(1185,1058470170803527726),(1186,13355960682153647882282),(1187,1585320401054588960),(1188,1482929),(1189,186372858675272),(1190,113810124955694),(1191,8264961083723387428887),(1192,12986944724889504055321),(1194,208914390679612),(1195,1117016964482875506),(1196,53332421509152),(1200,58492806401818339813118527214350622752),(1201,120410953302130),(1202,202317320814639),(1203,74960116142571912452898846),(1204,932338592495231022),(1205,1013431426891849943),(1206,3209981194295912431641),(1207,1837521980254511180),(1208,8634058125027579355278),(1209,68457574500214252217069010852698472454),(1210,10551893411576601034759),(1211,8486430071511235362848),(1212,1040455773166624921),(1213,2878011856362208878602),(1214,87420772081710),(1215,53331682918429),(1217,436897547735752736),(1220,4243228550952982528032),(1222,3408030),(1223,846816880043695580120248672326),(1225,136355885252797),(1226,1116978477548183583),(1227,1666398390298886194),(1228,102816619479154),(1229,102816619511922),(1230,517946396431958042),(1231,166029410254886),(1232,977398780709625990),(1233,517946396431867929),(1234,120411020517490),(1235,846853145309220564801958363154),(1236,2914851306263915266079),(1237,124259512524914),(1238,1196798353319429846262175928238086),(1239,15100797081),(1240,579421831557859770564293869599),(1241,517972235223752736),(1242,11409670193),(1243,14698561741),(1244,8670956105778502721650),(1245,7342811701981790002521733363228768),(1246,1058470171138973835),(1247,12322888965331752706122),(1249,53332421525578),(1250,53332220182560),(1252,8634062628076712738963),(1254,66528171876412),(1255,540494634628374560),(1256,32039412254177976394006534),(1257,1657384043413250121),(1259,1058448729051324530),(1260,12987052816778052313120),(1261,8043708210992822616093),(1262,66498705523626005490720906),(1263,71031992803187181277659283),(1265,12322780866295170981919),(1266,100616656593031),(1267,53332421574688),(1268,11141234737),(1269,8265123216609245618206),(1271,85768417247264),(1272,15034073169),(1273,58830382293040),(1274,481935193277063238),(1275,8080110801832988901398),(1276,53332488683599),(1278,1657384043010449455),(1279,13577857567431432994846),(1280,916146359274931756155043266610),(1281,3506223),(1282,1612355193965133894),(1283,12282372265),(1285,67707889390457442546221086),(1287,1008926173902381086),(1288,71032952232058840738758770),(1289,8560329705974331457736),(1290,1040455772629491847),(1293,67707889498577370117046302),(1294,106393515591103980252037152),(1295,1121523313090617497),(1296,1058466873409683661),(1297,851278747542053002),(1299,1117016966630621298),(1300,41210733333608800110643659473311490070),(1301,11437373169657520209951),(1303,409860003831472142),(1304,129205167038621),(1305,8486511180284925698087),(1306,517963990832963606),(1309,8486515704233438339277),(1310,86441553801710807428620317),(1311,124259109585010),(1312,8634058125577939419334),(1313,13355960682153648021583),(1314,123623216985036756824997898),(1315,27448025128),(1316,26297235985448724523532298),(1317,12482707488),(1319,4206335084793312657414),(1320,127005875298350),(1321,113813212414094),(1322,540494634628382752),(1323,6368958884011645846577117779017768),(1327,927828394858102817),(1328,12987052816778924843040),(1331,842273197621600371),(1333,225331384385924658206408327174),(1334,826971452515142071626267508750),(1335,297137346941367964621597106216),(1337,100616522227758),(1338,1657383493724545103),(1339,51509958133631061579194132508788801546),(1340,123709756252235),(1344,1711543786435682336),(1346,208914994782300),(1348,1121523315976626377),(1349,222105442877480),(1351,747805852612901954708832616486),(1352,1035946125889749151),(1353,6125438744705404038538038238920710),(1354,916150590515489558540430229534),(1355,128657893728352),(1356,14429134919),(1357,1630361895557636173),(1358,100616656707630),(1359,1711434386572664924),(1361,65289816507440175504367752),(1362,30829305680793252013359110),(1363,1040455770481967273),(1365,936862531476611143),(1367,8265123243002826194976),(1370,129207382008013),(1372,175929981100073),(1374,1017933924591100018),(1375,1017931725836279922),(1376,70730056608798486438461555),(1380,8486430102296889712670),(1381,113260302065807),(1382,11806753963569981030430),(1383,121510733349021),(1384,10738720783),(1385,11437373171306787553299),(1386,837770147146121331),(1387,12618090908207934595091),(1388,136903762043084),(1389,1121523315976560841),(1390,1585320400987529296),(1391,8560329705974532849870),(1392,175925820325920),(1393,3579078221850168655904),(1395,8634085152673193787434),(1396,1751939288917991434),(1397,17531343052985563827470346),(1398,8265132240304597991457),(1399,1116992773749678110),(1400,102816619479187),(1401,134704403030131),(1402,113648177664750485858877470),(1403,842273747645841542),(1404,1058449279075934342),(1406,102815746908274),(1408,103366643867762),(1409,1121511768487010418),(1410,129207784661194),(1413,117276946601783268303298598),(1414,1035946125620830322),(1416,129207784661199),(1417,224853953536049),(1419,7453326878971850571822),(1420,7785373773),(1423,27447951409),(1424,238048294338592),(1426,940870701837821535947617566792),(1428,544988887064903712),(1429,1121520566325100658),(1430,1121520566459342962),(1431,120410080436338),(1432,8265069173412978876431),(1434,86867257516055),(1435,2877899250978160459782),(1436,215425142586378732116673421322),(1437,10604445729),(1439,1035927973074952234),(1440,8117553798962191392911),(1441,120960977641619),(1446,1657461009562787888),(1447,127008090284239),(1448,1441218405239021600),(1451,12765556771658379026443),(1453,972895731106570441),(1455,544999883657510952),(1457,63229100089386),(1458,68613440138143526198296711),(1459,32038784983802034270830602),(1460,8486186877130685997079),(1462,1058472919582457970),(1465,544995485342662708),(1466,1121520564580032626),(1467,103916399558813),(1468,1842004685268148230),(1469,123151476981792),(1470,767611684168065468537604784168),(1473,1824007878944710662),(1474,123709890822301),(1476,12550840490),(1477,15033663521),(1479,8121131123),(1480,129205234262191),(1481,896312544523829383),(1482,1044962122311000233),(1484,71032730812578762820239498),(1485,71032730812578761746538634),(1486,1099002568590942322),(1489,14698602610),(1490,118761685377159),(1491,1040428282355720238),(1492,846820507706706249576388157522),(1493,247724370401951767),(1496,13651113095330338922551),(1497,6368939076971017257972522568499240),(1498,127008291610834),(1499,1017933924859535474),(1500,103915862761628),(1501,8338910223695174844530),(1502,12322906976431257542670),(1503,108203325485547936780312655),(1504,119853277642784),(1509,120410416431246),(1510,981868287690743863),(1511,8523413684433464967302),(1512,522480784801194034),(1514,69823804979453883109982342),(1515,164380478373928),(1516,128104447197230),(1517,11437499272096421175334),(1518,129207784399018),(1520,127008760782983),(1521,1693419988063158328),(1522,1666430276538884178),(1524,86866720579599),(1525,113260301246479),(1527,100617461899378),(1528,30790016876566),(1529,12617969311018801094687),(1531,69823436008529866393845783),(1533,3800385095994014294027),(1534,164378196393990),(1535,17531121683048928624328710),(1537,1630361895557537869),(1538,213862662881379),(1541,69521278376644494291419251),(1542,8523413693231168536710),(1544,1117016964952678514),(1545,1058473471284396146),(1546,101716571013289),(1547,990912328974811250),(1548,111834161457776018038775858),(1549,8486322022506594091054),(1553,1612345298024603689),(1555,11745353874),(1556,1040432130981781618),(1557,102815948431406),(1559,224308023312483),(1560,4464639043075850993704),(1561,8670811983990337093746),(1562,1117016966831947890),(1563,11745353863),(1564,8634112156672665083962),(1565,8634112154473641828406),(1566,8634062633025789837426),(1570,8486321976872633163830),(1571,113809051148334),(1574,644071375254192175),(1576,767579045237236939775961128998),(1577,1040455770549117063),(1578,1657391190574424112),(1583,1040427732599824519),(1584,981871586695684126),(1585,1121523315976298665),(1589,136904835522726),(1590,8265105228602035347534),(1591,123155503587415),(1592,7896134288640320413774),(1593,1117015867520909405),(1595,8634058125027780444298),(1596,123159396450397),(1597,15033679905),(1598,927841585306673206),(1599,7600878300365559554063),(1600,25390246441291430295126031),(1601,129207314800782),(1602,436900295977967656),(1603,108202698242195238399959087),(1604,96768767614991),(1607,3948040131520535953440),(1608,199018786078762),(1609,96768432914478),(1613,10994750418568285085706),(1615,129207784276138),(1616,127005942538286),(1617,1117021365884239977),(1619,1053967122072944819),(1620,123709756686493),(1622,1013430876934242385),(1624,8302003215944525275159),(1626,1116992770998689846),(1628,1585390228767113248),(1630,842273747042107549),(1632,1058472365866967155),(1633,121510464995532),(1636,1040432131317530791),(1638,129207784317098),(1639,14698561611),(1641,1121523315238363340),(1643,11437499272096421175318),(1645,8486430115490425069607),(1646,126456051392551),(1648,8265123242997524987979),(1655,11437373169657520111647),(1663,118761685672083),(1665,222657614946376),(1669,224306882388040),(1679,9150625516330419536014),(1680,102816284008587),(1681,1414224295198384181),(1682,15100797085),(1684,129207784300683),(1686,8523413693231168536719),(1693,13208337187768711716937),(1695,3579087224650907090984),(1696,123709756661965),(1698,1751930493697449994),(1702,16624648679265192862998538),(1703,136189122091238943172161781766),(1706,1823983689688825871),(1710,111829881547431942942285874),(1714,1116992773615460380),(1717,27504981055796855435386886),(1718,102816418250908),(1719,932341891634348167),(1720,96768164479022),(1721,3288653839),(1725,96768433111086),(1726,113260167282749),(1727,108202661326189092844003375),(1729,102815948193838),(1734,136345952133207),(1740,102816485367922),(1741,83568722632727),(1745,1040432130646196270),(1750,1040455772226789511),(1752,16644489273),(1754,127005942538409),(1756,8043744286519219970071),(1758,12027736552154121953286),(1761,10552357313124948500494),(1771,128656685768782),(1772,1117005969499996217),(1773,111829881506892948957519927),(1774,1053962166686457949),(1775,936862535504150543),(1777,10552249226735435120654),(1780,123155906789409),(1784,8671005666816961405067),(1787,8486470663288825249975),(1790,1117019716349255887),(1801,7896044216647773003834),(1808,12322888965331752706062),(1810,2031713),(1811,6973639401789924311054),(1826,116010826260627),(1832,1302561),(1833,1835041)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2564869 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18e410680a7085d 0x14e060861710ee 0x2945bc81e50c25 0x23c218896f15ae) (w 0x14c3d387a10606 0x18e422886cb01d2 0x37a033c8770d66 0x15f4024813519b6)) (q (w 0x8342a183ff0ff2 0x1d0401580670f3e 0x1bd40de87648057 0x2de407a406788a2) (w 0x21dc31c826706e2 0x6ee00d873a81bf 0x9d413981b10545 0x2b842be8723052a))) (q (q (w 0x114433d89a90576 0x18e413384cb0c3a 0x1cf40dec20d10ee 0x239c14041e58376) (w 0x12c43ac827308ea 0x26cc23c87f915c2 0x19ec0f287ad1346 0x6ee00181bb08a2)) (q (w 0x19c0078b1312dd 0x1b2c1188777011e 0x14c007c0a708a2 0x2cda029c0a710e6) (w 0xffc36880c30022 0x19e401680530f5a 0x18e430b873b0a86 0x6ec3a088770182)))) (q (q (q (w 0x120c00185cd0a3a 0xbc2029c01b02b2 0x1eda0ddc40b1142 0xca429f85ff028a) (w 0xf543b684a10376 0x8c43bb808f03fe 0x19ec2e687b5121a 0x1cec21484510d96)) (q (w 0x19ec14089b2828b 0x7963c9844308a2 0x51639d81bd0289 0xb4a0dec23d0549) (w 0x26cc23c87f903fe 0x1cec0a287c10f5a 0x51622886f50cf6 0x30431c86170056))) (q (q (w 0x564001805310ee 0x26dc56c402b8036 0x562029c3f7134a 0x3a123c02b1746) (w 0x1b2c05384fb03b2 0x2c4c0a6400f88a2 0x1eb414c87f908f2 0x21dc36586b3001e)) (q (w 0x1cec05389f708a2 0x173428e82470e82 0xc00d81590906 0x5960b28aa4801f) (w 0x7661b7890705fd 0x11d431989e70ebd 0x112c4fb42478886 0x30c0b2826484fb))))) (q (q (q (q (w 0x27120b2c20d19ae 0x2712148c745077a 0xa663fa845f114a 0xa8e5a784670bc1) (w 0x265a15fc32905f1 0x2e4c42442c58a16 0x150448f42d38776 0x166c0e08075047e)) (q (w 0x1c1437082a10b3e 0x1d6265861d0182 0x25541f284b51295 0x85c14d840914ee) (w 0x14345b18a010b3e 0x1c1430b871b041a 0x31c26f86ed0182 0x15cc4e980cb0186))) (q (q (w 0x1f4a061c4510dea 0x31cc24640cb8346 0x183422182470272 0x166c6a2823f00ea) (w 0x267428681b3031e 0x1c143708723041a 0x13ec04b80a30182 0x342c1ea805a80eb)) (q (w 0x16e30586130c46 0x185c22f8c8904c9 0x128427c40978182 0x23fc024849d07b2) (w 0x2cda09ccc8306ce 0x73c01f8179041e 0x117c0f68c39053e 0x5e61cd87b50f6e)))) (q (q (q (w 0x144132823304c5 0x21320c7c02d027a 0xd602680f5006a 0x19bc079818f01ed) (w 0x110c48b418f8c76 0xd741c78c1683db 0x283c30d42338ffe 0x25843a042478d3e)) (q (w 0x27c44ac429b892a 0xbbe4b087928543 0x293c054866d11a9 0xc0c6bf8bfb15a6) (w 0x132c3378557027a 0x2452178c0c10dc2 0xe7418186d90a22 0x112c530891d1a06))) (q (q (w 0x21dc43a89d91652 0xc3e287859e8603 0x167c1ec8ccf1229 0x1762194c0c10e0a) (w 0x8342d88bdb0a3e 0x235c10681c08663 0x70606087050dc2 0x1e2446b818d1761)) (q (w 0xf6424c43398efe 0x66e0cd8738868b 0x1ce20abc1570e71 0x68439c41498292) (w 0x17602e87388343 0x1ce20f1c1e30e71 0x52c39c406180c2 0x1ae0e7806a8297)))))) (q (q (q (q (q (w 0x1ce21a8c8e10e71 0x1bf439c435b8ad2 0xda64a0873886bf 0x23321b5c1cf1445) (w 0x73c40d436f839e 0xe0645b873886e3 0x1ce21c2cb650e71 0x73c5e7438f94ce)) (q (w 0xe960e78bd4872b 0x1ce21d4cc150e71 0x22e439c43ab9736 0x9261248738877f) (w 0x1ce21e0c1cf0b25 0x22d439c41c7838e 0xf2e47d87388787 0x1ce21eecd290e71))) (q (q (w 0x318c39c42218442 0xf960e7891a87c3 0x2b021f4c6cd0e71 0x2e4439c43f1839e) (w 0x102646c87388807 0x1ce2087c10f0e71 0x73c4e4442b937a 0x10be6908738839f)) (q (w 0x1ce2218cb950e71 0x1ca439c4455986e 0x1196381873888b7 0x1ce2233caa70e71) (w 0x6fc39c446998a6 0x11c647a8738837f 0x1ce2239cc330e71 0x30a439c44398872)))) (q (q (q (w 0xb36166873888f7 0x1ce223fc5510e71 0x309c39c44859ade 0xfbe1f78738892f) (w 0x1ce224ccd1f0e71 0x24439c44a3942a 0x129662f87388123 0x1ce2022c0450e71)) (q (w 0x277c39c4095812a 0x12be50f8738895b 0x1ce20f5c1eb0e71 0x18c39c42418482) (w 0x1a6034873880c7 0x1ce20bcc1790e71 0x24c39c4097812e 0xb4e16987388127))) (q (q (w 0x1ce20aec15d0e71 0x243a0415382a6 0x1eb45688e208967 0x1cda25ac7b50f66) (w 0x95409244b78006 0x12ee2898528824b 0xb6225fc2791495 0x20c414e80fb0092)) (q (w 0x12dc72884be81f7 0x7d407d429d8e9a 0x98c460825f0152 0x21a07dc4cb0cde) (w 0x2bd410e8b5f0422 0x19ec38681fd1052 0x111c22788e91156 0x19f44c684511182))))) (q (q (q (q (w 0xaec3c4853d0e56 0x7d6623800a810f 0x1c2c41f802f16cd 0x2b4c02c42118f6a) (w 0x1eb4184802f01d2 0x14a4385883f0d02 0x19bc32f813d1afe 0x12cc06086e10996)) (q (w 0x7fc139821084bf 0x19ec2f581f90e3e 0x846265865f08a2 0x98e39e85571311) (w 0x155c108c6d10421 0x128457642d984c6 0x1f3c2b881cd0aea 0x8342be81810ace))) (q (q (w 0x394416c85190bb6 0xf8c18741cd85b2 0x185430686050db6 0xa7430081cc85b3) (w 0x2a414a8604839b 0xc26585826515a6 0x96439b808b08bd 0x2b840b382731766)) (q (w 0x19ec2ab82bb0ff2 0x22e265861d08a2 0x160c187c0130a4d 0xb440885bf166e) (w 0x304370845f08c2 0x2b8413982bb0ff2 0x1e1a227c4510cf6 0x82c22784bf9416)))) (q (q (q (w 0x9cc5d9825704b2 0xaec3fc8ae102ce 0x17342ab839b0116 0x114433d873d039a) (w 0x22e14e84cb0c3a 0x1f0214dc29b0f25 0x114c59b8583061e 0x1fe406086e10b7e)) (q (w 0x1184063845f04e6 0xaec228867b15c2 0x2ecc105825904ae 0x59c265861d04e6) (w 0x114433d8ae10ff2 0x5343a0420b8576 0x1e0458f8479092a 0x2ecc12c820b0f0e))) (q (q (w 0x1fe4570816704e6 0x1b2c33d85570576 0x1acc265861d08a2 0x1734045815910ee) (w 0xb3c39e81cd053a 0x320a045c29d0c02 0xa6c3d64167929a 0x1b2c2ab87b30f6a)) (q (w 0x120c43b86a508a2 0x144c29287468417 0x16fc58f85830db6 0x95c06086e10aae) (w 0x2b8413a82731766 0x59c10582bb0ff2 0x22c0e685cd0aae 0x132c30e84510cf6))))))) (q (q (q (q (q (q (w 0xefc0454167853a 0x82e10a87b28117 0x14943ed89590fa5 0x16142c186db0a26) (w 0x30437085bf163e 0x9cc5d982570ff2 0xaec3fc8ae104ea 0x18740b3808b0416)) (q (w 0x155c22884cb0cf6 0x8440e6829d0b9a 0x22e14e86010aae 0x414072816798f6) (w 0x15e4282420b8116 0x138c27684490aea 0xc0c088869f15ba 0x288415f42118966))) (q (q (w 0x17e42bc84a10d86 0x120c2d785c10bee 0x9940a080f8842b 0x8542d582050ca2) (w 0x1b2446a83d9080a 0xaec1088787014e 0x1c6c36585570906 0x1a94265866f08a2)) (q (w 0x5fc06988770d66 0x12cc340886b0606 0x15ac691870681f3 0xd1c1a485710892) (w 0x26fc2ba89f915ba 0x444630869f09aa 0x187422886cb0966 0xaec43b86a50996)))) (q (q (q (w 0x1ae429f84628423 0xf6c02686130a46 0x235441389750b2e 0x1c441eb82530d92) (w 0x21a41088787014e 0x1a04056830301f2 0x173443585db0bfa 0x18ec04584b3039a)) (q (w 0x1b0435984cb0c3a 0xa7406086e110ee 0x23e435b404d8416 0x22c728804c815b) (w 0xb9c62683ba809b 0x4f429480fb05f6 0x30437084b3020a 0x142c39e82bb0e8e))) (q (q (w 0x13404583c106ce 0x41425a40f982ce 0x3e40b388770d4a 0x97a105c08b0966) (w 0x3ec1738b0b180a 0x197c0828557027a 0x82c15d81670996 0x22c259804d01f2)) (q (w 0xccc21a4211839a 0x1544418a6f0142 0x163c2bc827504e6 0xf144fe872115ba) (w 0x8443ed87c103f2 0x173407c820b0576 0x1b2c33d808b0966 0x132c30e84510dea))))) (q (q (q (q (w 0x13414e88770d66 0x191400984ba80ab 0x1c2c0c48b0b00b2 0x2b4c07d82e7107e) (w 0x197c2598105027a 0x30437084cb0cde 0x155c3a3805981d2 0x73439e82bb0736)) (q (w 0x3e60b3804d0116 0x15c41a3850b0ad9 0x27f44df8d7f133e 0x1ecc3da87ad027a) (w 0x132c32f84510dea 0x30437088770d4a 0x13404584b301f2 0x155c178805881f7))) (q (q (w 0x112438340598966 0x2b7422b857904e6 0x27f439084a709aa 0x1643e987c1078a) (w 0x1b2c33d84b30b9a 0x16622882bb0dea 0x1643ed82f10f7d 0x59c02a80f901f6)) (q (w 0x12cc0e6829d009a 0x13614e86010116 0x33a02ac3470775 0xa5405080a90c52) (w 0x132c30e84910ca2 0x1e1c225896680b3 0x259c3c3408b8f1e 0x1340aa873681f3)))) (q (q (q (w 0xadc15a816281f7 0x19bc46388a317b6 0xa520b1c20d0996 0x192c304863d056e) (w 0x151c2da8c510286 0x220433780a90142 0x132c248876f0926 0x1bda0a1c20d131a)) (q (w 0x12440a18921085a 0x95443c84b3131a 0x98a0a1c77f041a 0x267207dc0fb1ca2) (w 0x4ac0eb8611005a 0xad45ed827b1042 0x19bc05480a1056e 0x132c24884b31182))) (q (q (w 0x1dfc2f581f9041a 0x59e12a878f10f2 0x62607d871d0f71 0x6260c486d101f5) (w 0x55407d8e5102cd 0x218a07dc189009a 0x1a14337861d03a2 0x4ec13241678576)) (q (w 0x60c16c40a98152 0x15f413a8273052a 0x6260b384ca8307 0x53a0e6cb9916d9) (w 0x1e54301800b0f22 0x1c740e8c51507ba 0x1ee2105c04d01f6 0x3ec0e8820b0da2)))))) (q (q (q (q (q (w 0x55439b8e51009a 0xac3bf40fb809a 0x7e403341558f66 0x5520e8c7ad0462) (w 0xb8c0c141558bb6 0x187438280a90312 0x12cc26580c10cde 0x155c167873d041a)) (q (w 0x394c131804d0a3a 0x2caa0c1c0fb0c02 0xd6c17c418987ea 0x2c0d281890de6) (w 0x2c4420684a30856 0x1efa105c51515b6 0x16420c9c45f0326 0xf2437a84451106))) (q (q (w 0x279c16082c304ea 0x1c7c2f5895908a2 0x173428e87b103f2 0x36c368804d01f6) (w 0x2c4410581a50e82 0x60c02680fb0a2a 0x8461fe85ac8417 0x11a45d9800b040a)) (q (w 0x2b840f7827304ea 0xf742ab82bb0ff2 0x1874228867b0a2a 0x66c45e42158996) (w 0x6242df86f30ae2 0x9cc234800b034a 0x8543fc8ae103de 0x10342e684510cf6)))) (q (q (q (w 0x3ec39e851507ba 0x7420c1c183009a 0x82c0c180db0da2 0x13407d85cd0a3a) (w 0x31ec026c0fb0c02 0x1804026810501fa 0x14f40e0404d81f6 0x22c07c87410886)) (q (w 0xc3c787890efe 0x19e206dc04d04aa 0x18ec3bf80a702f2 0x3e63a0804d0996) (w 0x1d7a07dc4751165 0x1fe42ba8761037a 0x26240ff85730bea 0x3ec22886f50cf6))) (q (q (w 0x36c1e8873d0016 0x3e607c80fb807e 0x5941a381871289 0x31c008883b135a) (w 0x150c33c83ff0092 0x132c337863b014e 0x5e63a084df0dda 0x85c0c1c9d31a7d)) (q (w 0x1e3447584790b72 0x61e3c4878711ae 0x19ec4c481ff02f2 0x137c37684510dea) (w 0x143410b4189841a 0x19e40638165135a 0x19bc31d80a70a86 0x61c26f86ed0996))))) (q (q (q (q (w 0x114437a867b03fe 0x262410684df0dda 0x61c0068188830f 0x13407d874101f2) (w 0xd2c20386c681f3 0x7242ba80df0b3e 0xd8c54b87bf0f8a 0x137c3768255028a)) (q (w 0x304382820d0906 0x14fc0dd40df809a 0x11e43c981ff011e 0x1e243c3878111b6) (w 0x1b2c33d842901be 0x36c2e684510dea 0x64a06fc04d02aa 0x792015c02b014e))) (q (q (w 0xac3c387810d3e 0x5544c480df0e82 0x1d2015c0db01f2 0x1d602682550186) (w 0x1d4061c8110195 0x36e1eb87d080eb 0x1d040bc800d030d 0x26240ff80db00ea)) (q (w 0x132c30e84510cf6 0x1cf4106802b009a 0x564015873d097e 0x31c125402b8056) (w 0x132c33780a714ee 0x16203ac20d0966 0x1d415d82bd05ce 0x1bb42d882170b72)))) (q (q (q (w 0xf8c2cd8ddb09be 0x304382850d0b3e 0x34c03ac4b3041a 0x1d3c435873d1bd2) (w 0x1f9a015c04d0056 0x12841a240db83e6 0x1d3206fc59f068e 0x95431280db0662)) (q (w 0x132c33784510e1a 0x60a07cc0c10e0a 0x85c2b984790b72 0x1bb437a850d0b36) (w 0x304382820d09be 0x3ee228867b03fe 0x29d40a2c1fb0dd1 0x25dc3e081d304e6))) (q (q (w 0x114437a80fb02c6 0xefc07c85cd1312 0x15d207cc73d0056 0x2a5c3e281c901be) (w 0x1bb4060870501f2 0x1cf4106804d09be 0x3ee1df802a81bf 0x3ec4c480f91375)) (q (w 0x137c376873d01be 0xae0158e51009a 0x36e12a860101b5 0x63206fc5f50e65) (w 0x14342cd86010006 0x36c10680c10e0a 0x36e39e89890056 0x36c01589af01bd)))))))) (q (q (q (q (q (q (q (w 0x2d443a640db8e7a 0x1804001833881bf 0x39608280e5009a 0x206203ac10900e9) (w 0x25541a581410a7e 0x1aec30385230e46 0x1e0456482930576 0x1c6c286859f00ea)) (q (w 0x137c37686e108a2 0x304382820d0966 0x41407e87490e8e 0x304382802b01ca) (w 0xae02680db0e7a 0xef402483b50f59 0x18bc17d83470746 0x4f429486bb12ca))) (q (q (w 0x1bd43da8c390f6e 0x1b84265865f08a2 0x13426f86ed0182 0x1b4401540758056) (w 0x62c2be40db80ea 0x12ca07cc20d01cb 0x59c15d813d0612 0x83407c87e301b6)) (q (w 0x19bc30e802b00ea 0xae02684cb0cbe 0x19e4063801102c9 0x461ff80a70a86) (w 0x1de203ac2fb13e9 0x24b457782b911f2 0x9e412a8001024a 0x1cca06dc51d02c6)))) (q (q (q (w 0x1d421f40f992f2 0x251c0e9844305c2 0x1d613c86cb078a 0x463a080110e6d) (w 0x600081430f1d 0x114c0fd82951a99 0x3c3df82bd0576 0x834265861d0056)) (q (w 0x236c0a28946801f 0x3c3c387810ff2 0x1bd4365802b0a3a 0x9cc13c804d08a2) (w 0x3e4008400f84ea 0x19bc31d851b001e 0x9dc02689890996 0xac39e851d02c6))) (q (q (w 0xac39e80db0c02 0x1ddc03a80ce801f 0x18ac034806f0e8a 0x6040958c93092e) (w 0x1c8c14a81ef03f6 0x114415d87f90afa 0x83407484cb0c3a 0x14740b1827504e6)) (q (w 0x99447987448023 0x324c09a804900d2 0x15f40f781811af6 0x1a94265866f0ff2) (w 0x443a0820d10ee 0x3e39e800f0056 0x1cf4007860101b5 0x27343a6400f8056))))) (q (q (q (q (w 0x1cf415d804d0e92 0x16424189ea8023 0x16e415e82e71456 0x132c33784b31246) (w 0x83415d8de901a6 0x1343a480110b9a 0x2008c00f0e7a 0x1804007802b0a3a)) (q (w 0x60078e510022 0x3e2b982c30b21 0x211c38f871d04e6 0xac28e87b703f2) (w 0x422886f50cf6 0x3944d94011809a 0x460008011041a 0xad415b80a11a9d))) (q (q (w 0x1a1c01685fb133e 0x1d24457818b1096 0x19bc10680a90cbe 0x7e4259804d0996) (w 0x600880010e7a 0x1642008c09d1525 0x114413982c30dea 0x1c740fc85eb0e3e)) (q (w 0x3214592848c8057 0xf241e382750e36 0x1afc2f5871f08a2 0x1a62b9871d03f2) (w 0x334c5a782f700c9 0x1d623a8b4e80cb 0x114433d862515c1 0x2a631285ea8143)))) (q (q (q (w 0x180c2e689cf0e91 0x33e026873d0002 0xb9c2df820700b1 0x20dc27784a70d7e) (w 0xaec08b81110ae6 0x17343a287490966 0x134000873d0c06 0x28439e4001819e)) (q (w 0x1dba02cc0010c02 0x2a6c36986910a8a 0x2c7c09584111862 0x255428e81fb1246) (w 0x2b3455c82bb043a 0x2bbc3c7878b010e 0x1bb439e82550006 0x1c3433d898d1156))) (q (q (w 0x13402c84b308a2 0x16472880010c02 0xe25f877e8003 0x25a2026c0010e75) (w 0x1c53981af037e 0xefc25b4059800a 0x66c6668c92810f 0x64005827f0266)) (q (w 0x12451787428143 0x71c28c80a0819f 0x24c001873d019e 0x13404385191622) (w 0x308c0de4003877e 0x2862b987f908f2 0x2b641ae8291076d 0xfc00588b30886)))))) (q (q (q (q (q (w 0x36e02680870032 0x1fe2072cddd08f1 0x394074cb63081e 0x1f72061c0c301cb) (w 0x36c06187db01d2 0x2d02061c0030e7a 0x33c1fc88b303da 0x30c03087450016)) (q (w 0x21c026873d0032 0x9c4722849a8187 0x19ec23c8ae10942 0x6401f800b08a2) (w 0x36c07287d281b7 0x20ec1a381c910b2 0x1bb443b86c10032 0xc026873d09be))) (q (q (w 0x36e0618741010e 0x1d242b982a508f1 0x114437a8a450e8e 0x132c31d80f5018e) (w 0x1d0406d80490e8a 0x30e001873d0186 0x1e2c46b80a107cd 0x1cf406187890f0e)) (q (w 0x114406086f50dc2 0x295a001c3bf0006 0x7f40fd89b50302 0x187415d87f915c2) (w 0x422884cb0cf6 0x9aa050c0030e7a 0x2c11483fd0bc6 0x33c39e40c38032)))) (q (q (q (w 0x13403080c30e6e 0xefc05080870006 0x244c1448ca08007 0x29440498da31ae2) (w 0x328413883e6810f 0xe001804d0e7a 0x28666982f30545 0x12dc3008e530005)) (q (w 0xc9c47b4003877e 0x31e1de8aaa8187 0xe39e86d10005 0x33e41783cf0771) (w 0x36e0018e51096d 0x36c3008c7b0005 0x202c592838881b7 0x3a072c6cb0e36))) (q (q (w 0xfec111400f8472 0x36c728800281d3 0xc00d87368007 0x1b7c65c401b809a) (w 0x114430d86cb0942 0x6c0ae80db8006 0x2b8c44540f9809a 0x35ec43781ef0f5a)) (q (w 0x11040cd844305f6 0x1240998083087a 0x21c1208ad511de 0x24c00180f914a2) (w 0x27c4026801b1c4a 0x23e408a40838006 0x23e4243408798e2 0x25644bf89610eea))))) (q (q (q (q (w 0x1b2c4e2861b010e 0x3e643b86a508a2 0x384a07dc00313e1 0x271407c84af110e) (w 0xc228867b01f6 0x155c04187410036 0x36a041c04d1c4a 0x6c0ae800313e2)) (q (w 0x17b421e40db809a 0x2944650886d11de 0x146c712804d01b6 0x21c30d40db8106) (w 0x6c4f88003138a 0x8f2043c00301b6 0x3e44f98d0b03fa 0xf143c983d50892))) (q (q (w 0x11c422886cb010e 0x20c28d80db0e82 0x1d14026801b0006 0x1c040334083859e) (w 0x1eb2043c3c503f2 0xa1206dc0030da2 0x19c4b785410ce2 0xf143c988d112a2)) (q (w 0x17ac38f82391016 0x54a08bc1f908a2 0xf0c005412592fa 0x20c026841d024a) (w 0x19641be41258036 0xa0439e414388f6 0x19ec4e280f90886 0xc3a0845101f6)))) (q (q (q (w 0x50c00d81251c4a 0x6e041801b009a 0x288447e84a1091d 0x179405984430a2e) (w 0x1dcc1fb89a51bee 0x38940fc8aaf0006 0xc00d8083009a 0x14f44f881aa809b)) (q (w 0x2ce3e387c10896 0x1ebc3da853d0355 0x36344c140f98f72 0x2cc1e280f9078a) (w 0x1343a080030036 0x280c43a81168167 0x173406d80018002 0x6c02687410166))) (q (q (w 0x6c001832a809b 0x13428e801b010e 0x7e45d18aae809b 0xe04180030036) (w 0x2041c0db0035 0x1d0402680830b9a 0x63a2801b0006 0x26bc39a81130e65)) (q (w 0x1d34272867b0002 0x12dc39e80011a4a 0xc30080008007 0xe25b8e510003) (w 0x9b200dc0ad1715 0xecc001404d94e6 0x180400d40838002 0x600180010106))))))) (q (q (q (q (q (q (w 0xe24f83711271 0xb3200dc2970001 0x7d2041c0010a32 0x10e41b382d3165e) (w 0x146443e80010c5a 0x21e00083671286 0x207c3a240ad8e7e 0xba402485a513e2)) (q (w 0x2b4000808710c2 0x31ec0008083059a 0x2ce5b187e6815b 0x1fac651892717c5) (w 0x36e228870d0f52 0x3663ed8a9701b1 0xac41c789290ff9 0x2f2a07cc0011712))) (q (q (w 0x2b645ad40fb868e 0x1c4c1fc835d159e 0x41e888b11276 0x12407d855c8227) (w 0x2d8c3d385430ae6 0x13c437784cb0c76 0x2d8c3c440fb8e82 0x60408980fb022f)) (q (w 0x1c4c25085348227 0x1c6c1e887351162 0x60407d800108a2 0x2b43a481170226) (w 0x1f72089c1810c06 0x2d8c43540d981b2 0x2b408981178e92 0x87c00041138302)))) (q (q (q (w 0x50e6cc8000824b 0x20a2c2c70001 0x18b40004153833e 0x57642d800082ab) (w 0x20b1c2ab0001 0xab40004165855e 0x5e6158800082cf 0x84a0c1c01b0329)) (q (w 0x6c0c841878036 0x62e11380008313 0x20c6cc2b0001 0x89400041918342) (w 0x65615380008327 0x20cdc2c90001 0xd44000419f91ca 0x6ae4cc80008343))) (q (q (w 0x20d7c36f0001 0xe0400041bd9082 0x7061c28000837f 0x20e3cafd0001) (w 0x2dd400041c997ba 0x74e1c7800083a3 0x20f2c01b17fd 0xeac00041ed95e2)) (q (w 0x7d66c1800083e7 0x20fec90f0001 0x2c5c0004207997a 0x83600d8aea8417) (w 0x2109c01b151d 0xdb400042159606 0x87e4228000842f 0x2111c2490001))))) (q (q (q (q (w 0x26e40004225872e 0x8a65db8000844f 0x342118c01b0c4d 0x2ddc00040d18036) (w 0x9066088000847b 0x2124c3cb0001 0x2c04000424b8cd6 0x886110800084af)) (q (w 0x212ccd6d0001 0xfc4000425f87ca 0x9ee4cd800084c7 0x2140c4030001) (w 0x1024000428585d2 0x43e08780008523 0x20e7c1cf0001 0x10bc000429390fa))) (q (q (w 0x5b60b68000852b 0x214bc9310001 0x11cc000429b957e 0xa8e4eb8000853b) (w 0x2152c4390001 0xb3400042038406 0xaae23f8000854f 0x20c2c1850001)) (q (w 0x1d2c00042ad882e 0xac65c48000855f 0x2023c0470001 0x91400042b59162) (w 0xade00d8c9a848b 0x215cc82d0001 0x17240004045808a 0xaf646780008577)))) (q (q (q (w 0x215fc8710001 0x20d400042c795ee 0x25604a80008593 0x1582166c8610001) (w 0x6c16842cf8036 0xb4e57c800085a3 0x216cc7f70001 0x12b400042e19462)) (q (w 0x60d3800085cf 0x1ca0d3c01b0369 0x6c0c740738036 0x63e05687488037) (w 0xf541a384a10939 0x1b2c2b981970aba 0x36427886ef08a2 0x44c0c080ad031e))) (q (q (w 0x3660568181022e 0x117a089c3690265 0x330c06e834309fe 0x126c4db83a90092) (w 0x24a403e81330226 0x5940bc82970336 0x8ec00541178562 0x63e01f83d11836)) (q (w 0xac4089c1f50225 0x7d62a18049036b 0x1ea43b584b90a69 0x63c3a081f50f4a) (w 0x18ec228871b022e 0x1cdc05680d90996 0x36605680d901f2 0x1d24435850d0559)))))) (q (q (q (q (q (w 0x13c438d86ef01b2 0x84206cc0ad08a2 0x1faa08bc2b502ba 0xc4c011418f849a) (w 0x227c5e5835d05f2 0x311c22d814902ea 0x74409982290016 0x36405685170c06)) (q (w 0x28a2011c191031a 0x52624180a704fa 0x1e043c783010f15 0x5260c084830292) (w 0x1f6c3df80730cf1 0x5243a240738f0e 0x64461e87410e76 0x52605680d90046))) (q (q (w 0x8463f189610f85 0x157429083a30f81 0xb3c1088573055a 0x1ff41ec88d50026) (w 0x120c053854309a6 0x18ec228871b0d96 0x13c437786a30996 0xf5429f8c848423)) (q (w 0x1e243c588db14aa 0x1b2c39d82110f02 0x1e92108c4510dea 0x132c31d821100e6) (w 0x64461e87410302 0x74409981610b9a 0x8c0a48517031a 0x30d2011c0d9015a)))) (q (q (q (w 0xf440ae407387ee 0x1cea0a4c03f0dba 0x132c31d873703ea 0x2b428b81490e82) (w 0x6e20a4c02301b2 0x3645d141b98092 0x112c05384d283eb 0x1cec3a687450e6e)) (q (w 0x6e413242118e82 0x19bc31d80a70a86 0x8ee0f782ec8373 0x29543c5427d8566) (w 0x6e452a87a885d3 0xacc102827d05d2 0x9f62e6816502f2 0x1d0206ac0d50ed5))) (q (q (w 0x132c228867b04fa 0x8c0a481f50422 0x8e63d80d9015a 0x4d413782050651) (w 0x1f740c087c50fbe 0x526339800a81b3 0x1fec06c818b157a 0x8c05685171c4a)) (q (w 0x16410140d98322 0xa0c22c41f5807e 0x1c414f80ab087e 0xbec01b80f508be) (w 0x281409a80170f96 0x1fec3e2841f177e 0x1f843ed87bf0fba 0x1b8c3778e250f0e))))) (q (q (q (q (w 0x95426584f10c76 0x2af414a8148802f 0x3640fa80170316 0x5e05680230a2e) (w 0x4ca01bca9d04d9 0x63416482b504fe 0x1c601180170126 0x6601f80190405)) (q (w 0x81c39a87770e7d 0x5c03880930032 0xad200bc7450046 0xa3c103819f009a) (w 0x17f46f486030126 0x47200bc023002e 0x66228867b0566 0x32d42cc402382ce))) (q (q (w 0x225c3f340719876 0x8447b40ab8b62 0x1e9a010cc47090a 0xacc0b240ad96c6) (w 0x2c623811281b3 0x1e8a089c1c70562 0x1faa0a4cc7d12b2 0x5de0c787c702ee)) (q (w 0x7d60c0815515cd 0x80e14d83d10569 0x36e2108c65d0ef9 0x21dc27d86c11126) (w 0x25cc46a42558e82 0x3401082fb03de 0xb422480c311ee 0x29c2a182190092)))) (q (q (q (w 0x866265863b08a2 0x3d4018809f1671 0x18ec3a0825501e6 0x74c0f940318996) (w 0xf141a08792813f 0x114436584cb0c76 0x792079c8770d4a 0x27445b188370366)) (q (w 0x110c21e83d91386 0x25644f384a7078e 0x3141cd845f0146 0x231413241e58192) (w 0x16c1a381411386 0x25641de83c9076e 0x12407888f705f6 0x132c33782a503ca))) (q (q (w 0x13c437184510d96 0x3240628519054e 0x68c3a3873b0e86 0xd34333405b8e86) (w 0x11242228237030e 0x1d6c6ae86bb0b32 0x86406287a91876 0x1d04018856f07be)) (q (w 0xa941cd874300b6 0x30438284f10dde 0x5c39b8519054e 0xa940aa81128063) (w 0xde4346405b8062 0x3417d837511aa 0x12406188f7076e 0x132c31d80a70a86))))))))) (q (q (q (q (q (q (q (q (w 0xf1c2b98b248283 0x3240a041878f52 0xef422481870cf2 0x1d0c4ac89e7094e) (w 0x263426588ab0c76 0x17341018741054a 0xf2441141418a2e 0x23ac4c6848d078e)) (q (w 0x44c0a08a0f1436 0x5c152803100b6 0x622018c6030b9a 0x274c0d886430c9e) (w 0x2d8c2b989f30962 0x1f5404783d5006a 0x132c31d87bd0fa6 0x1a9422886f50d96))) (q (q (w 0x375c0cb403590ee 0xc2a0a0c3c500b7 0x8fc2db820d0a82 0x190428681878366) (w 0x1f046eb87c30ed2 0x146415380f3078e 0x13c437184510e36 0x62606484a712b2)) (q (w 0x25ea0cbc4290346 0x3242108437073e 0xf7c0538543018a 0x5040cb87410c62) (w 0xd44ac84a7065e 0x1b2c35986c103b2 0x114443b81490c76 0x146412382a70996)))) (q (q (q (w 0x6ec1998d3a818b 0x1ef43e9808f07aa 0x7fc27886e30d96 0xa8422884cb0d0a) (w 0x142c22886cb03b2 0x5242e68429054e 0x23e30180170062 0x23c3a0882505b1)) (q (w 0x23e01880170292 0x2c920a0c69f1435 0xcbc1e283c71bae 0x1d0c4838959094e) (w 0x114438d86cb0b9a 0x6ee27e87bc832f 0x3140a0808f032d 0x31ec30180170062))) (q (q (w 0x146404f40318e8a 0x35cc5c180f4811f 0x98442f864d0146 0x19bc31d827916fa) (w 0x1f0c6ee83d4813f 0x14641538748818b 0xd341e481868283 0x2d8c41b8a8506aa)) (q (w 0x1c6c25386bb12b2 0x13c437786e308a2 0xacc0b141878a1a 0x20dc10281978302) (w 0x61c6ae84a716c6 0x1d0c06087050736 0x164445141878282 0x2a0416185b711ce))))) (q (q (q (q (w 0x25642b98837150a 0x1d0c0a08187094e 0x114434286f50e36 0x205c63d85cd0996) (w 0xa241364141802e 0x24c0c681e30266 0x5060a08744830f 0x22fc16b825309e5)) (q (w 0x1f341e288150606 0x18ec3f187d50f86 0x1acc35286cb0996 0x76622888770d82) (w 0x16c0d189d30311 0x114437a84291bae 0x13c4377850d0836 0x114436580c5006a))) (q (q (w 0x1f0407980ca8313 0x32e12380350312 0x16c10281970ed1 0x2ba2079c7bb0c6e) (w 0xf545de84eb0e12 0x1e4c1a789f502e2 0x1a9438280f3078a 0xd431d86cb0e36)) (q (w 0x21dc06080cb03b2 0x5c12384cb08a2 0xd628c82a70282 0xd3c2868307034d) (w 0xf7c1a786d68197 0x21a434087370606 0x3ce259874910d6 0x1a9437781710195)))) (q (q (q (w 0x21dc38484f10c72 0x1f443ee8ce10f7e 0x3cc01a87870fb6 0x5c28c82a70282) (w 0xefc00bc0310526 0xd6254887e8063 0x24414e897d0599 0x32e15980de8123)) (q (w 0xa144be805d058d 0xa4464f40df859a 0x5c0aa80910a32 0xbcc1b9867481e7) (w 0x4bc22180b70052 0x23e43f9825913de 0x1fc39d84d70e66 0xad43fe83d90102))) (q (q (w 0x180c07c81d3031a 0xae443b86b30e82 0x1fe01880f3002e 0x5741fe82b502f1) (w 0x1fc081805d0ffa 0x115401880f3002e 0x242018c745002e 0x1e5a02ec3bf011e)) (q (w 0x27c430d407f889a 0x3f4399811b0ee2 0x1d0401883bf00fe 0x31203fc0170572) (w 0x5742d485af1246 0x1fc12582b30786 0x17428b84510d96 0x115400b8031077e)))))) (q (q (q (q (q (w 0x5c7288745002e 0x1761e182c68063 0x231c138819f092d 0x9240c682c880ff) (w 0x180c03f82b302ca 0x5c7288031002e 0x5c4018712802f 0x1c3443c854e8063)) (q (w 0x36c059845101f6 0x21c0c082b50062 0x6600c81648063 0x93406d40318062) (w 0x6041a384f10dde 0x1c62382971796 0x1ff2018c0870062 0x1fe0aa82b507f2))) (q (q (w 0x1c406d8b510165 0x19ec38281670566 0x114406083d90102 0x6040aa82b50ffa) (w 0x32a2047c03103a6 0x5e414882cb1252 0x23c07c82b102ca 0x23e0188519002e)) (q (w 0x27341598be502cd 0x30438280db0166 0x6040aa87fd07b2 0xc40478007052e) (w 0x177417c403183a6 0x12f40f8408f912a 0x28ec623808e8123 0x44c28b8073022e)))) (q (q (q (w 0x5c048803f010e 0x17c4b5843c80e7 0x32a2043c01707ee 0x71415582a70b4a) (w 0x85c14e801d1af6 0x55416682850502 0x64408b401d802e 0x2ee4096815e811f)) (q (w 0x10424e84c10596 0x3160bc82b1036a 0x145c04781c70016 0x5c018824b003a) (w 0x3ce0248646811f 0x21dc22186b31751 0x45e4c985a881f7 0x7428b809102ce))) (q (q (w 0x2a1208dc031002e 0x12742508b250b9e 0x162c1a3837b065e 0x2ea42b9855d0b1a) (w 0x1c6c35986ef126a 0x21dc278867b0dea 0x4cc48581ef08a2 0x1ff41ec811b0286)) (q (w 0x23c002818d0302 0x1cc0438741003a 0x21c3a080f30062 0x1cc439d40058062) (w 0x1d0439b84cb0cde 0x36c4515401d8e9a 0x5e4102801c811f 0x160188087000a))))) (q (q (q (q (w 0x18e407b879b0c65 0x2d8c3c5401d90ee 0x273405940318f12 0x6040b382b301b6) (w 0x2d8c3ea40f78106 0x150c038411b8fa6 0x1d0406183df0092 0x30438288770c72)) (q (w 0x110c29e81e680e3 0x197413c865b013e 0x58406d80b3015a 0x3dc10281250266) (w 0xad4018811b00e2 0x132c0c8818d0302 0x30438284f10dc6 0x2ca038c0050106))) (q (q (w 0x840f780db06ca 0x604002808300e2 0x290c3a340718322 0x16c27886ef0e92) (w 0x20c0c0811b00e2 0x3644e6405b800a 0x16c3a680db00e3 0x82c154405b8106)) (q (w 0x27e07980c28107 0x19bc39d87310e99 0x27c3a040c38996 0x64402d82b50536) (w 0x27e00281550a2e 0x1ab44d3848b0499 0x235401680790c26 0x18e405386790a86)))) (q (q (q (w 0x13c437788770d66 0x1e6228867b126a 0x1cec03c82110f1d 0x7bc17d831d0e82) (w 0x34623802112e2 0x6440c0805b013e 0x376203cc155000a 0x19bc67782cf04ce)) (q (w 0x1243f4409f814e 0x1e8a04fc543013e 0x1d0404f80838106 0xddc0c082b50536) (w 0x45a07bc19102aa 0x7c6584117832a 0x20c00b890b012e 0x45c1108167040a))) (q (q (w 0xddc0c08c3507da 0x18e403c80f70322 0x55428b84cb10ee 0x27a04bc00500b6) (w 0x1d0426588770c72 0x60402d80970106 0x554002807906ee 0x23ac48040838322)) (q (w 0x25e3c587810f0a 0x92c04fc2b30ec9 0x2dc09088dc81ef 0x5cc392846f004a) (w 0x45c110816702ea 0x960f78c3507da 0xbb445182731515 0x19e40dd8b8303fe))))))) (q (q (q (q (q (q (w 0x340128741014e 0x20c0f7873b01ee 0x19ec31c8079012e 0x1400b845110ee) (w 0x55428b818100b6 0x361528112800b 0x1ea2002c0050031 0x2d8c3a34019815a)) (q (w 0xd4c48f40258e92 0x1eac4e687a880b7 0x20e15980cb00f3 0x2b60ba816f1af5) (w 0x124205bc0a70401 0x2cd4102873b04f2 0x1cec259874d050a 0x2c459d40cb800a))) (q (q (w 0x2cc15e89cc8163 0x1d32018c4b30062 0x19bc018818100e2 0x1439d80db0996) (w 0x109451340318196 0x2cec07080e30b4e 0x4cc63b8175170a 0x50c0ca8c470042)) (q (w 0x5fc1578bbb0016 0x4140068073031a 0xa9406585170012 0x360188017000a) (w 0x64408b838d06e5 0xe1c07d85088043 0x840b280c506e6 0x1304654849d07b2)))) (q (q (q (w 0x12cc08280170122 0x32c006817f0a2e 0x23a006c0050062 0x1cdc1578bbb040a) (w 0x2400684cb0cde 0x145c002873b0966 0x1cda002c0310196 0x1cea006c0490726)) (q (w 0x592010c4cb0372 0x1c615980318302 0x1600b86010009 0x366c49b407381fa) (w 0x23e228870d0e82 0x8140b382b305d5 0xe0c047893704c2 0x1a14337870d135e))) (q (q (w 0x5c15c84cb08a2 0x4140394005800a 0x1600b8601000a 0xa1413d8cc1058d) (w 0x1400b8063059a 0xdc099406382aa 0x5140cd88c704e2 0x1402c82490566)) (q (w 0x96410d82b4806f 0x7bc0d082c702f2 0xacc463876504e2 0xdc00280590492) (w 0xacc41588c6806f 0xa2c59d407382c6 0x6540998a9d04d2 0x6d403082c6811f))))) (q (q (q (q (w 0x5140cd808f02f2 0xdc39b846b0492 0x167201bc00500b2 0xf64102859f0156) (w 0x64403f87fd0ce6 0x1404380c10e0a 0xcec11e8aa280b3 0x35c1368325153a)) (q (w 0xa0c399804d08de 0x59415988c704e2 0x2411680590e9a 0x9ba02cc005002e) (w 0xad41638e4502da 0x6443fe818d000a 0x902043c03700c6 0x644043800710f6))) (q (q (w 0xdc02c8517000a 0x1040da408780c6 0x5e40c9893910f6 0xdc02c808704f6) (w 0x9202cc00500c6 0x45a012c18100c6 0x940c58257147e 0x960318517000a)) (q (w 0x814031c5530e81 0x9c40268c0a810f 0x13406c88c6809b 0x9ec00480730326) (w 0x1340438178809b 0x9413d80c10e0a 0x1804002803700b2 0x78c0f64017802e)))) (q (q (q (w 0x1422a82b50206 0x115402e8179002e 0x35c2002c017000a 0x63a00bc14b0476) (w 0x2f2c1a3807916a2 0x13c434286ef01e6 0x37f43a081810996 0xacc142851b000a)) (q (w 0x273408f402582ce 0x59c15980250e92 0x28f44534025850a 0x8f44c78d650456) (w 0x231c4b882fb002e 0x18e404582b301e6 0x132c34288770d66 0x5e28d8dfd0e82))) (q (q (w 0x229c1ef80a711a9 0x1acc3a0898f0456 0x5c0b3403790ee 0x140128c7b050a) (w 0x964e6878a802f 0x5fc26089dd1951 0x92026c1051a82 0xbec1d7874309ba)) (q (w 0x52c24c85390e9a 0x63400282250266 0x59c159817f0a36 0x8c0c88285009a) (w 0x146fe8741002e 0x155200bc2850a36 0xee4299833f17b2 0xad40ab831f188e)))))) (q (q (q (q (q (w 0xa14002851b002e 0x1bbc6488748802f 0xad4157850b09e2 0xa1400280170912) (w 0x1e5415a40178302 0x136142851b000a 0x7ec0c7826700b5 0x2d446ec892704e6)) (q (w 0x1e40ff88c70eca 0x18e40c082b30e6e 0x1bbc265868510ee 0x1bc142801709e2) (w 0x1c5c3a14059809a 0x59a02dc7490e7e 0x244454f405980b2 0x37a408f8085139a))) (q (q (w 0x41414287490bfa 0x33bc09a8c0c80bb 0x146c002802504f2 0x2652012c4b30012) (w 0x943c7818f14f2 0x604159805b050a 0x13c437784cb0cde 0x1cec02e8167050a)) (q (w 0x1c6c026800700b2 0x1ff2012c01708a2 0xab402d404d87fa 0x1c6c0c080598e92) (w 0xa1427886ef08a2 0x5fc0a289570a16 0x5c012802302ce 0x1246f1401782f2)))) (q (q (q (w 0x494099814b0932 0x63400b8795056a 0x146c0028dfd0e82 0x8e0aa88770c72) (w 0xf641ef849b0f45 0x1ea454f86f70942 0x8c38d87050f56 0x5c10284510182)) (q (w 0x146c0028dfd0e82 0x128c15a402382aa 0x960aa851b000a 0xad41f4887b00c5) (w 0x1400b8191040a 0x8c06087050a36 0x11bc67f405b82aa 0x124451580cd0e82))) (q (q (w 0x5dc04b873b04f2 0x180c02d80810ffa 0x132c278866f0dde 0x6440c082050046) (w 0x2c2011c155002e 0x52c218817b02fa 0x9403e81250266 0x55428d818d000a)) (q (w 0x9e40bb4025820a 0x21ec02dc0971456 0x12cc00481910302 0x13c437784cb0cde) (w 0x1ff402d405d82aa 0x19bc377805d0102 0x1cec01284cb09e2 0x60410280230966))))) (q (q (q (q (w 0x8e00b819102aa 0x7dc3a080c3012d 0x12243ca85a50ffa 0x5540c8802302ba) (w 0x5c10280050302 0x2d443938a948047 0x1af43a0873b09c2 0x1243a6820511fe)) (q (w 0x24a414082b3059a 0xa5c003806d0562 0x5c00282cd03a6 0x20c0b240258046) (w 0x132c342802300b7 0x66c0bf4025804a 0x940b282b10266 0x1f4058405d8046))) (q (q (w 0x4bc1d480ad045e 0x5c012810500ba 0x19bc42f40258046 0x5c10284cb0e76) (w 0x7146bd81350e9a 0x227202ec02302ca 0x1740998ba703de 0x1401280170286)) (q (w 0x268405c405d8046 0x11940b58b3b003e 0x52c5d383a9015a 0x240bf819b0266) (w 0x5940da805d020a 0x8c01281c70286 0x25c200bc005002e 0x8e0aa8d710a56)))) (q (q (q (w 0x1415a83e910f5 0x960aa851b0322 0x2d4202ec9b10f3d 0xd43d240639132) (w 0x13ec05383ef0ed6 0x281c09940358e82 0x35ec4a48165038a 0x294416d851b02aa)) (q (w 0x6aa036c005002e 0x1400b806d14a2 0xfcc63c8b7a802f 0xee452983bd05f2) (w 0x14bc29c81e30046 0xf8409982250c02 0x1400b8adb031a 0x2d0a036c1550a36))) (q (q (w 0xd742f782f9066e 0x35c45e5852b075a 0x2fdc22f4073800a 0x48c39b85e70176) (w 0x1240f185310052 0x7f4112860100e6 0x4940b38251049e 0x6341f08133056a)) (q (w 0x1ce002801715b6 0x1d042218243131d 0x1cdc05d801c80f3 0x8c02480290246) (w 0xc6c03980790bde 0x180456d806d05f6 0x93c112873503fa 0xad4092816704a2)))))))) (q (q (q (q (q (w 0x55428d83e10266 0x760c68005002e 0x3c405380d50f49 0x1b64b78a968047) (w 0x1b459b83a10b11 0x13ec009802d0c26 0x370c01188d50866 0x1bd443b86b30c72)) (q (w 0x236c3c3401388a2 0x152c17c83790026 0x1bd400b80050a76 0x2b7c2f7401388a2) (w 0xf641f987410026 0x1bc0c887fd00fe 0x94411281fd0c02 0x4cc15a812502ce))) (q (q (w 0x1400b851b07c2 0x4e0aa801d031a 0xbfc22180bf0201 0x25c0fa861b13b6) (w 0x1e92011c1550302 0x1b63d4879f191e 0xd430d80bf05fd 0x1dc404b81f50046)) (q (w 0x89439a801d0026 0xad409281810c02 0x55428d83e10266 0x4e0c68005002e) (w 0x4c0c683e10ab1 0x140aa851b002e 0x1f542b9858a8027 0x17405388d507be)))) (q (q (q (w 0xbec22880970dea 0x943a081ef0a76 0xfa423485310a72 0x1400381570946) (w 0x1e0aa851b0302 0x1c15a80470025 0x55428d83e10266 0x1e0c68005002e)) (q (w 0x6d44948bb50019 0x1c00282b102f2 0x4cc0cd8164801b 0x1ad2009c31b099a) (w 0x17bc221898f1642 0x6fc2c082f715e6 0x2e9c17d83b103de 0x8f411184cd0a9a))) (q (q (w 0xb3414082e10566 0x119c11e8164803b 0x1d0400e80238a36 0x1c00280170026) (w 0x2dc16c4013801a 0xf7c05f810a803b 0x4d439b801d0f46 0x1dc435e8d7b0e82)) (q (w 0x81449480491772 0xb3414086010e6a 0x1c0028017050a 0x131a00ec013001a) (w 0x146c0028b4f0636 0x8145dc8020804b 0x1d040bc81650e6e 0x4c00e8007004a))))) (q (q (q (q (w 0x4ca009c0070562 0x8c170829705ce 0x760098007000a 0x863b889f116f5) (w 0x360068013003a 0xac40068601002d 0xecc00b4007800e 0x5a46b84007800e)) (q (w 0xba4159833d0092 0x1d0415985cd001b 0x5c266814b0636 0x4e0028007057e) (w 0x27c44f4814705d9 0x5c0a586011596 0xacc009804d000a 0x1c15f82b50496))) (q (q (w 0x140c681330322 0x59c159800c8027 0x363a085cd0b4a 0x764f88bc115cd) (w 0xc8400e800d0ff9 0x13340a58013063e 0x6340c8813307c2 0xafc00b86010302)) (q (w 0xe62006c005000e 0x17bc4d08ad9101a 0x13342a683a90b42 0x66c11e857f07c2) (w 0xf4c01c804102ca 0x5e40ae80610c02 0x2a22009c005036a 0xc5c21d82f90b4a)))) (q (q (q (w 0xbe200ecad9000a 0x742968315165a 0x76002880d0732 0x2e439b8c6f17e5) (w 0xa426385e90486 0xbcc03683231426 0x127433a83d90942 0x843a08ca7093e)) (q (w 0x4b40e58d7b003a 0x4c09182cb1772 0x184020803907a6 0xafc00b860102ba) (w 0x6d40b282b302f2 0x4e0038005001a 0x7c6bd84cd0e31 0x5940da801302ae))) (q (q (w 0x31ec0028017001a 0x41a006c0170c02 0x48c49287370b96 0x2c07483fd0e82) (w 0x6440fe82150c02 0x88412782b30562 0x5c006812f012a 0x27c1104013800e)) (q (w 0x179c5d28392803b 0x12400f87370992 0x4c00e81ef0382 0x744002812f0562) (w 0x4e0038017001a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,129208119550066),(1,69521315265626845542768687),(2,1884206),(3,100066162270254),(4,1761313),(6,100067639017518),(7,111225603105064813681123376),(8,411071235719622812321058979655455657353222),(9,100066161704992),(10,216198622784774158),(11,16644292654),(12,8634112154473641459754),(13,1072090532207275337998464704534),(19,995415378846400626),(21,486444838540402720),(24,1540139),(27,5030592244737567310704912154279967),(29,25840670990350),(30,8117481711128026448011),(31,14698537099),(34,1040426082593824814),(41,136903896260722),(42,113812742193227),(44,14021155927741053026346),(45,96723216208173273686368288),(47,120960977657970),(49,4464382312055279239200),(50,9187518998432672112754),(51,36271538161123061611757600),(52,4206339587295911731232),(53,7674777888648294613039),(56,499755),(58,1121523315238363289),(59,968390482010407065),(61,23879015370789649801011222),(68,75264635128894884081279129),(72,123709756711026),(73,136901479964718),(76,3579078225697653907481),(80,1121523315238363278),(84,136343133216800),(87,32989040082969),(90,7859263344883545612422),(94,65890921799033715568533535),(96,420),(99,932323193627697223),(102,83566574952471),(103,74961924229806287381643406),(104,34457706651298199509360650),(109,9150639029328794247274),(111,129204898488366),(114,8356649896772287498568842283974688),(122,1288047087694594062),(124,70730241049201681709817902),(135,98966717947950),(138,927827291655610446),(142,1441288232414707744),(143,1117015863494377505),(148,13578425000093626638381),(149,222104838832168),(156,581898014790141573661959913503),(159,50583642456090),(161,12148170866),(162,12685058205),(163,1445778640318627872),(164,8043708257722670956576),(165,127004935774254),(166,1010265470147006238399377178646),(167,1058472921126355058),(168,1040455772025462919),(169,15772000427),(172,123159933730848),(173,8265127749902600339612),(174,98415552807026),(177,12617924778),(178,1540266),(179,1540274),(188,1458346),(191,10604478497),(193,1342130966025822218),(194,117661637206151),(195,1121496924005982254),(197,12282388594),(198,11611234350),(200,11476754478),(201,12282388627),(204,13356496664934795034666),(205,12684992669),(206,1117005965138223182),(210,129208120172658),(212,4543799555341497610360748660867119),(213,12282282098),(214,409845160357314579),(215,128657021624367),(219,355810211233259542),(222,12349530226),(225,8302021240248908120221),(227,11409711218),(228,15772434602),(230,581901642269121693334019063922),(231,1053962723153567791),(232,136904365744242),(237,1360113478899417102),(238,1360113478899384334),(239,1360112928808026126),(240,1504280895992488006),(244,1445708812874612768),(245,833264898251276334),(255,175925551767584),(259,100616723824797),(265,91284894117780385517895718),(270,14021219025409131642933),(271,1058449278807416946),(272,103365368234030),(274,12147990675),(275,1058466321237434482),(276,124259511984242),(280,3320540048901900681222),(281,8523382168583600185458),(282,4206132396422405898246),(286,12684951709),(290,8117414169228445196403),(293,103363086532654),(297,856757880895007686586643243027),(300,12081053852),(303,128654806958127),(305,8634040113378720899119),(306,1396146124410372118),(317,12282314866),(320,15772123182),(322,15772041262),(329,1499250),(331,100066967830643),(332,571990863640075441368765554710),(333,124259243548786),(337,129204898324594),(344,1482922),(347,1342132619454013450),(348,14429708334),(349,8523359626942741372974),(350,11437373172406299140127),(351,129208119345198),(354,1666456664817950770),(355,100617327558790),(358,15771746350),(359,8782565635006296249892509514383366),(360,34457595844717575797997599),(361,129205234229382),(362,175925887361056),(366,255041945181199821217651351566),(367,1540279456911474758),(368,15772000413),(370,111230326043575207766655024),(375,7140235156471965309218570082312224),(396,9150580456140795289631),(427,12175256457150223441930),(428,986350994248163351),(431,103915459821614),(437,851278747340455983),(440,1035943925054070831),(449,136351656902713),(453,136351656042528),(456,122414291183444772564230166),(458,8523413684433464639535),(466,69823804979453883109654575),(467,1504246261309063182),(479,13892837422),(486,569514684466311547505743290383),(496,1121523315976249390),(501,1058466323385409650),(507,120410953375858),(512,963886882650996851),(522,8670987648019868516524),(528,1558296054712647754),(529,391843406298734606),(531,73752592536779443454320793),(537,1540279456911474710),(539,1540278906820018198),(552,413),(554,10671415342),(558,1558295504352788506),(559,17594266599438),(565,10469253151),(566,1121523315909517519),(571,123709622419609),(574,97024377134875824259072022),(576,247724369865023502),(584,30790016974870),(594,1040424983082360878),(601,704545),(609,75264155662188648540119154),(611,127008761389254),(613,432),(614,1121523314097201198),(615,3984933619667954950176),(616,481935741690437664),(620,136901480038553),(622,557135886064202096774431907871),(632,424),(637,17594266632214),(639,963870386419859479),(650,129208120270962),(652,15436898419),(653,15705333875),(690,129207784276109),(718,63779392602162),(721,3579069218500345569320),(722,124808731189362),(724,134155586650226),(733,4464598496382667849768),(737,136905640812658),(738,136355885252723),(739,136355884990579),(747,930967483828784874551069016104),(757,3758481440),(766,123155906756641),(771,517972787932479526),(774,213308745809960),(776,222652312666118),(779,3449143),(780,544998783407841367),(781,53332488618016),(783,7600743158843244470320),(784,1441182120482701337),(791,166029410222094),(796,3514655),(800,7785513052),(807,3186987),(810,3350827),(811,2213825487468602114080),(815,3547439),(822,7261870192064704909931283600498710),(823,3547447),(832,1008919576832491553),(834,3547457),(837,3318087),(839,222656742391880),(841,2454456319081853858194311482654742),(847,927828391167139870),(850,3514703),(856,3449175),(857,3514711),(859,15033630753),(861,199018786078794),(862,127008023134415),(863,7181303856),(864,3514715),(866,8080619713538147221518),(880,3449191),(885,1116979579208007713),(886,3416427),(887,3481963),(888,26391433527334),(893,1042420474522404676952757035030),(895,101716906573991),(898,3449203),(910,66524144853024),(911,4026916896),(946,4026925088),(947,463918595677175822),(953,136903627808882),(961,15717769847113483886411791),(969,53332220174368),(996,113648177610738079072419930),(999,129207784415402),(1003,202317388120111),(1026,1058473471284658290),(1029,1855536377958367264),(1033,360331405596942367),(1038,6125540257300004097690147737665578),(1043,247715023680618510),(1047,1117019716349132998),(1049,127008023109774),(1054,13023617514661728215054),(1055,11142297321521979711530),(1057,136901479940249),(1059,175925618925600),(1064,1040440377856114857),(1067,100948589850123809736286222),(1074,1657391190573965353),(1075,614088989689704316686761353303),(1076,1008926173902356513),(1077,1035951070201561121),(1078,1044962122311065646),(1082,3514721),(1083,428),(1085,70730241085243671257890931),(1092,986407080079966322),(1094,557107777653434323411017146399),(1095,3481903),(1098,123709286916303),(1101,2029358041783033077782),(1103,1121520566727778418),(1108,29319698144468883111936022),(1110,1117015865104793657),(1120,4026990640),(1121,4243233072146943696927),(1123,4026990624),(1130,47834259308566),(1131,8633787858466026315806),(1135,10551893420373029634070),(1141,128653464543262),(1142,129206173802669),(1144,2332729671694044334416522490560518),(1148,10671595673),(1153,8486484158686758821927),(1155,1585320401255989280),(1172,950359589014364275),(1173,1058472920454586482),(1177,129207784038539),(1182,2029367053930090143766),(1187,1585320401054588960),(1190,113810124955694),(1191,8264961083723387428887),(1196,53332421509152),(1201,120410953302130),(1202,202317320814639),(1206,3209981194295912431641),(1207,1837521980254511180),(1222,3408030),(1231,166029410254886),(1237,124259512524914),(1243,14698561741),(1254,66528171876412),(1265,12322780866295170981919),(1266,100616656593031),(1267,53332421574688),(1272,15034073169),(1275,8080110801832988901398),(1279,13577857567431432994846),(1281,3506223),(1287,1008926173902381086),(1288,71032952232058840738758770),(1294,106393515591103980252037152),(1305,8486511180284925698087),(1306,517963990832963606),(1312,8634058125577939419334),(1315,27448025128),(1316,26297235985448724523532298),(1320,127005875298350),(1327,927828394858102817),(1328,12987052816778924843040),(1333,225331384385924658206408327174),(1334,826971452515142071626267508750),(1352,1035946125889749151),(1355,128657893728352),(1356,14429134919),(1359,1711434386572664924),(1370,129207382008013),(1387,12618090908207934595091),(1399,1116992773749678110),(1410,129207784661194),(1414,1035946125620830322),(1416,129207784661199),(1420,7785373773),(1432,8265069173412978876431),(1437,10604445729),(1439,1035927973074952234),(1446,1657461009562787888),(1447,127008090284239),(1451,12765556771658379026443),(1460,8486186877130685997079),(1465,544995485342662708),(1474,123709890822301),(1479,8121131123),(1486,1099002568590942322),(1489,14698602610),(1493,247724370401951767),(1500,103915862761628),(1510,981868287690743863),(1512,522480784801194034),(1515,164380478373928),(1520,127008760782983),(1524,86866720579599),(1525,113260301246479),(1527,100617461899378),(1528,30790016876566),(1529,12617969311018801094687),(1534,164378196393990),(1537,1630361895557537869),(1542,8523413693231168536710),(1545,1058473471284396146),(1548,111834161457776018038775858),(1559,224308023312483),(1565,8634112154473641828406),(1566,8634062633025789837426),(1570,8486321976872633163830),(1578,1657391190574424112),(1589,136904835522726),(1590,8265105228602035347534),(1596,123159396450397),(1597,15033679905),(1599,7600878300365559554063),(1600,25390246441291430295126031),(1602,436900295977967656),(1603,108202698242195238399959087),(1620,123709756686493),(1622,1013430876934242385),(1636,1040432131317530791),(1641,1121523315238363340),(1646,126456051392551),(1655,11437373169657520111647),(1665,222657614946376),(1682,15100797085),(1686,8523413693231168536719),(1706,1823983689688825871),(1717,27504981055796855435386886),(1720,96768164479022),(1725,96768433111086),(1726,113260167282749),(1727,108202661326189092844003375),(1745,1040432130646196270),(1750,1040455772226789511),(1752,16644489273),(1754,127005942538409),(1758,12027736552154121953286),(1771,128656685768782),(1772,1117005969499996217),(1775,936862535504150543),(1780,123155906789409),(1784,8671005666816961405067),(1790,1117019716349255887),(1811,6973639401789924311054),(1832,1302561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2564869 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x5fc2fe81450111 0x340a185c30026 0x1e00b80070c02 0xa1414082071771) (w 0x146c635886c801b 0x9ec0498d7b001a 0x9b414481eb030e 0x1c002801714a2)) (q (w 0x1c6928602800f 0x11422a815d04b2 0x1c002818d0322 0x25341af8164801b) (w 0x35ec09a80628027 0x1cec15981c5040a 0xaec3a68165050a 0x14003800d0572))) (q (q (w 0x114433d805a802f 0x1c728800d002e 0x71c087800a802f 0x342528017003b) (w 0x472006c007000a 0xacc228867b1ca2 0x4bc09880450442 0x360038005001a)) (q (w 0x186c35283a70f7d 0x1244f88c7910ee 0xb343008929068e 0x59414282e111da) (w 0xaec098818d0026 0x3e40ac40178572 0x4c00680170c02 0x1c15c82bb031a)))) (q (q (q (w 0x4e0038e51000a 0x35c200bc3bf000d 0x1bbc0f7819903c2 0x21dc27887650d4a) (w 0x5c4f881810566 0x92c16588f90d6e 0x52c28582fb08aa 0x180409983e1099a)) (q (w 0x1400982bf001a 0x16200bc18d000e 0x13c437784510e36 0x5c0e8850b077e) (w 0x4c15f800d0302 0x72006c007000a 0x1400684a50562 0x231a006c013000e))) (q (q (w 0x146c69640138566 0x6346d180df129a 0x294400382b90576 0x29440d58005001a) (w 0x722002c005001a 0x7e459f40078a32 0xf32006c181000a 0x7e44cf81db107e)) (q (w 0x7e45a68746802f 0x114437a80050ae6 0x1e006800701b6 0x360d98bd70425) (w 0x1f4a00ec031107d 0x2c4427d82c31ad6 0x1bc441f80171756 0x9cc33d81ff0e3e))))) (q (q (q (q (w 0x7e401d80510bd6 0xc4278888f08a2 0x1cec28c871f0566 0xbc3278182802f) (w 0x77416182c10c1a 0x7e438f81ff133e 0x5c3c4877d027a 0x1144278867b111e)) (q (w 0x3c3f140178aae 0x17ac159801d003f 0x114437a81f90e3e 0x31fa00ec4f1111e) (w 0x75c3038049018e 0x1ea401d89650d76 0x743d38c3b0032 0x114437a898d0dda))) (q (q (w 0xd1c6ef87808033 0xbec1de839d03ba 0x181c4b281f90d76 0x1df43c5813d11ae) (w 0x1bd444780190f12 0x263422884f10dda 0x1c00285cd002e 0x5e0c08178800f)) (q (w 0x5a00cccdd0009 0x9944cf8017840a 0x1cec25980a70032 0x30430b84f1111e) (w 0x1e0038737000a 0x267a00ccdb119dd 0x1c7c4238275001a 0x223c0ed400d83f2)))) (q (q (q (w 0x2ff40c1401d89e2 0x19b421b40218066 0x1a9443a82ee8047 0xa60508dfc804b) (w 0xbe37381290255 0x140148be10749 0x2b5c6de8bf28053 0xbc3458d5507c6)) (q (w 0x9d413986b30dea 0x17ac38f887708a2 0x108c3a0403580a2 0xd638e80348073) (w 0x7740ef81b10041 0x2fac01d80048043 0x82022c737000a 0x142c1ec859f04ba))) (q (q (w 0x3d43a080290d7a 0x1c1404e80a70146 0x30422f86390cbe 0x155c00288770996) (w 0x146c01480388043 0x20cc02240218042 0xd2014c049000e 0xa43a080050736)) (q (w 0x1c02280210a3a 0x2982010c73b0e6e 0xf240078547190a 0x2594423871f0fae) (w 0x1a1443b887503f2 0x15cc22886f50996 0x1e4c54c88128053 0xa346da4035878a)))))) (q (q (q (q (q (w 0x4d45f5862e8073 0x3a022c00504da 0x11442f5871f0dea 0x1d22026c7c3008f) (w 0x17ac38f81f9001e 0x1422886f50b9a 0x4d4018899e80b3 0x1c7c13882b304da)) (q (w 0x132c32f80050bd6 0xb1c12f40218042 0x2b5a018c005007e 0x8c410783e31832) (w 0x77401981350276 0x1a0459888df003a 0x21dc3598639014e 0x30438284cb0cbe))) (q (q (w 0x44424186010966 0x1401081f90212 0x14ec15b858a8067 0xbec30885370ca6) (w 0x32446a81350276 0xf7c129801d03ba 0x1a044348b3111be 0x1b043598639014e)) (q (w 0x1bd4265865f10ee 0xcc30084b308a2 0x8439d811103f2 0x2922019c557000a) (w 0x1a4c3e3405b9632 0xaf4460405d8f7a 0x44439d88ad03f2 0x18625984cb0cde)))) (q (q (q (w 0x158c09981510729 0x51417d892902f2 0x127412288d505c2 0x18465484c107b2) (w 0x1cec05381050e6a 0x42401980050966 0x32402d40638042 0x16c422388df04a6)) (q (w 0x47c01b868110d2 0x1b0435986390012 0x29c06086fb10ee 0x32b201bc4b30e76) (w 0x23c421083a70942 0x94c46a832d060a 0x41402b874307be 0x1b0435986a50c72))) (q (q (w 0x1bec221800510ee 0x16e25980a70182 0x82409b8b730b75 0x33bc58c85d9088e) (w 0x6743de87c70922 0xdc02d8dd903f2 0x304337870d0df6 0xcc03184cb08a2)) (q (w 0x84259873b014e 0xa5a019c0050a3a 0x2cc400e8181039e 0xcc08881f90c02) (w 0xa5a031c0050042 0x6bc24e887b0086 0x1cd40308ca90982 0xcc004800500c6))))) (q (q (q (q (w 0x21a2030c0210212 0x1d2430086811186 0x16ea031c0210966 0x7e43de8dd71632) (w 0x16c4677813700b6 0x18c01b886704f2 0xcc265866f00c2 0x84259873b000a)) (q (w 0xdfc21040338a3a 0xc145248a6b14da 0xce0198006806f 0x60410380390c05) (w 0x37a459881f9003a 0x15c1d340398222 0x70c1de873f00b7 0xf6408284330886))) (q (q (w 0x130424e83471952 0x12cc43b86b30d4a 0x10040c9817880c3 0x131c209851b0ac6) (w 0xe9c17d83bd0a12 0xd1c004810513c6 0x7400b859c80c7 0x3bc03181f9033a)) (q (w 0x127443b86a500c2 0x180465484c107b2 0xcc010803902fe 0x210c3014017800a) (w 0x2cc40fc81dd026a 0x444265865f0bfa 0x8401986010073 0x11ac0104061800a)))) (q (q (q (w 0x1f24461876280c7 0x58a036c4b30012 0x142c10281810f9e 0x18640368bd1003a) (w 0x1bac3ae85b103f2 0x43425984510e1a 0x8141628c0c80db 0x24103817913ca)) (q (w 0x740ee8181026a 0x132c32f87d903f2 0x1082037c0c10e0a 0xc1401b88f10816) (w 0x1a9451a88d5065a 0xde1ef88770d82 0x12ac17e888d14d9 0x29422e813f11e2))) (q (q (w 0x94c5ab803701d6 0x1474036806f07be 0x1b0435986a50c72 0x18403184b310ee) (w 0xcc00280170072 0x17201bc73f0042 0xdc02b80ef01da 0x12cc002801700c2)) (q (w 0xa00bc51d0042 0x1a0402b8767068e 0xde259800910d6 0x297a01cc17f0041) (w 0x8f400589e500b6 0x70c071803d077a 0x10041a384130832 0x32a4260800306e2))))))) (q (q (q (q (q (q (w 0xdc43b86a50072 0xcc0108009020a 0x2cea001c005002e 0x1d3201bc045051e) (w 0x197c01b8747017a 0x5c00184b30996 0xe39f80210066 0x20ba00bcc7b0041)) (q (w 0x6bc17a800b063e 0x12741b3851b04c6 0xe43008ca90982 0xfc0108009000a) (w 0xc2019c0170006 0x14645888007030a 0xc01080090066 0x54c0cd81628063))) (q (q (w 0x117402480548067 0xde43b86c1104e 0x7201cc2e30b75 0x8140bc818103f2) (w 0x304382850b0b3e 0x33c5f08394807b 0xbec01b80ed007a 0x143a183df11aa)) (q (w 0xc4259873b014e 0x5c01080030c02 0x2cec05a8426806f 0x13745c28443112a) (w 0x41417d831105be 0xf7c43b86b30006 0x214201ec0210966 0x142c099859f040a)))) (q (q (q (w 0xfc6648538807f 0x66c0a285c7007a 0x240c2860105a6 0x1d0c1ef80c10e0a) (w 0xc400b8063006e 0xfe01084b30006 0x27341bf88650071 0x7e44b28573153e)) (q (w 0x1c6c37a87d90faa 0x514071403988a2 0x2e142e285c7084a 0x18040828311007a) (w 0x290201ec0210006 0xf441782f3079e 0x1401f851b0072 0x5c03186010062))) (q (q (w 0x840048003030a 0x1e0038037806e 0x17e4255821d0bad 0x1d1c3a68b8f18aa) (w 0x4cc159816103f2 0xb1c112803305a6 0x1a1428c8df10016 0x114438d870d0dea)) (q (w 0x240c284b30996 0xb92019c0050e86 0xbec26e403992ca 0x7e401c83bd00d6) (w 0x1c0c287430066 0x2400b860100c6 0xdc22886f50006 0xc401084b3000a))))) (q (q (q (q (w 0x12400e40038e6e 0x1e0b281030302 0x1a00bc0470fb9 0x140fc87650566) (w 0xa00ec003000f 0xe00e810501fa 0x76a00ec38b0009 0x1a1432f82d500e2)) (q (w 0x8e18180228043 0xa4a018c2770bd5 0x8c3b040338006 0x1ac430b800504ee) (w 0x3340db40238dc2 0x2cec002873b0e7e 0x69201bc0330e6e 0x12471340398006))) (q (q (w 0x14081816702f2 0x49c2b280e6807b 0x2340e4815306d6 0xf42d281431266) (w 0x2407e81031522 0x9c00281f90ee6 0xdc01c8b0d1746 0x36b409940278006)) (q (w 0xd840a9800b05f2 0x7240e882291356 0xc28a8001160a 0x24f462288a88073) (w 0x1439983c5089a 0x215c4a3403f8e82 0x1a9c3a083c5007e 0x4140fc80210daa)))) (q (q (q (w 0x25b43d24021800a 0xf410280210ebe 0x1243a0800503f2 0xdc07e81050206) (w 0x46423e86208043 0x1d643cf8c6d0136 0x1401c80210f7e 0x284201ec0270e82)) (q (w 0x105409982f30a9a 0x73428a81d102a6 0x211a01fc5150002 0x132c36786850046) (w 0xf140028149143a 0x9dc5f840238d6e 0x8c3af87a51466 0xb745b44023800a))) (q (q (w 0x1244a783c50292 0x8c07e8103020a 0x8e01b800503f2 0x8c3df8c6d0351) (w 0x9c3a0803d007e 0x8e30180050006 0xf140048147108d 0x59406e80fe804f)) (q (w 0x26dc021804102b6 0xfdc4b1805f187a 0x9c4ac8bcc807b 0x1d7a013c009078a) (w 0x9c30f40418062 0x1dcc39d803d0082 0x1401b800903f2 0x19a004c0030046)))))) (q (q (q (q (q (w 0x5a013c1f9078a 0x9c026401783f2 0x82013c1f9002e 0x173435b80270a3a) (w 0x2600480050046 0x243df80690f85 0x1400186b70e76 0x1adc2f540098046)) (q (w 0x180400280090706 0x14728838a8013 0x260198009006e 0x241a010c01b0995) (w 0x1d7c3ae8023907a 0x8cc23680050902 0x284024800319a6 0x1e92013cb4f0886))) (q (q (w 0x1401387a30046 0x334c119846d0526 0x110c05080490006 0x7a43104023969e) (w 0x1d443be8a0f0f0e 0x8cc22181f90046 0x142368cd3169e 0x8e00180090526)) (q (w 0x11a013c5151621 0x9dc168403783f2 0x1df201ec0050006 0xaa020c7510062) (w 0x1401e87630ae6 0x147400182930e76 0x1d0400280270082 0xc00482930046)))) (q (q (q (w 0x11142bc8c808083 0x117c4ac81ad065e 0x1d7c3ae89e70056 0x1e9201ec005007a) (w 0xf43aa87a30132 0x14740028737029e 0x8c02084ff0e82 0x147402c80030526)) (q (w 0xf601087608047 0x1244028804b0469 0x9dc057845f09f6 0x1401e8003000a) (w 0xa4c39d80cd0006 0x8e39b80230006 0xf61c185eb0009 0x8e00182930046))) (q (q (w 0x8a020c00307d5 0x177c60940239676 0x226c10281350b52 0x145400281f9127a) (w 0x168a021c09b0006 0x1c7c4f3857904ea 0x1d7c3ae802b0bd6 0x147400280270086)) (q (w 0x12013c0030e82 0xdc3b140318062 0x173428e80270062 0x1cec00280650c02) (w 0xc00482930046 0xc149803c8013 0x1c437840098012 0xa4c66e81f90e3e))))) (q (q (q (q (w 0x394400480050006 0x15c36240098046 0x6dc00d87c08047 0x6e00280030996) (w 0x8600180210009 0xea013c00300a5 0x94372403198fe 0xde2628ab4804b)) (q (w 0xc43a080a70035 0x6e01c8027000a 0x291c26782b70cad 0x1b6c0278d030caa) (w 0xb7429f85410db2 0x35fc0fc8c870a26 0x1e0434f813d004a 0x6c3be87870f12))) (q (q (w 0xc01387410072 0x180c00284830aae 0x1cec09c87448037 0x1cdc00d80410e82) (w 0x62c26c80088037 0x87a012c6030006 0x9c414381330026 0xa8c00581bd13ca)) (q (w 0x24001801b044e 0x24ac14d800a8027 0xba005c0030a2a 0x202c22484450d1e) (w 0xa6413a82730dea 0x7e42f5871f08a2 0x1400dc0a70a3a 0xfc3a087370b9a)))) (q (q (q (w 0x9e00180010016 0x25bc40e8655056d 0x8e4161804b01ca 0xec44783c9078e) (w 0x279c0fc85eb0e3e 0x129c22884f112b2 0x155c00280270f46 0x1d0439b851d0b9a)) (q (w 0x9e00180010016 0x9d4139857b0f05 0xb44015803b035a 0x9c3d287d1014e) (w 0x1cdc000800b0e82 0x4c00180050a3a 0x240c1c8802e8003 0x9cc006825b027a))) (q (q (w 0x19ec37a888f04ea 0x13c42f5871f0c72 0x17342ab8a0308a2 0x4009873b000a) (w 0x1804012801d0e6e 0x405480048003 0x31ec000c0330e76 0x9ac5f786fe8017)) (q (w 0x62c13d81530356 0x2a006c0090006 0xb743a340138c02 0x201439f8be903f2) (w 0x70c19f8335077a 0x24423b836705f2 0x142608037093a 0x2c39d84b3020a)))))))) (q (q (q (q (q (w 0x40bf8009001a 0x53c3a340258006 0x185c00c40278006 0x94013813d0182) (w 0x2c259873b000a 0x1cdc0098001001a 0xc261805e8003 0x3601180048017)) (q (w 0x1f0c6be811509a1 0xc03a83f7001a 0x35f2006c0050012 0xb3c0ea87650036) (w 0x6dc265845f00a2 0xc0068741014e 0xaa006c0050b9a 0x140068013952e))) (q (q (w 0x291c3b2400d8a3a 0xb3c18681d50d2e 0xb4068805111aa 0x117c224844504ea) (w 0x27dc16884fb0996 0x14742418003036e 0x1400b800501a6 0xc1ac851d0b9a)) (q (w 0x2e006800b0e82 0x1dc03d8dd70c81 0xbec2d784a1068e 0x2e7402f8963136e) (w 0x2423a83f71112 0xc28b889f000a 0x1f6c01487e2801b 0xd6400687410042)))) (q (q (q (w 0x40058003000a 0x3c3e1400b8e76 0x17ac01a871f0dea 0x2403a81f908a2) (w 0x36002851d0b9a 0x186c3ea83570d75 0x1a740a683910a22 0xb0c523812b0db6)) (q (w 0x12c16781d50eca 0x1b2c358863900a2 0x117c13a82730dda 0x30450184cb036e) (w 0x29c168898d08a2 0x1474001800d0e82 0x140098001000a 0x2e28e800b0002))) (q (q (w 0x7c09e80110041 0x9cc37a888f00a2 0x1144278801504ea 0x140fc85eb0e3e) (w 0x1cec000800b0b9a 0x2e019801d0e6e 0x16ec5238c2f1805 0x2e63d800a801b)) (q (w 0x141c5800f8c02 0x14241bc84768023 0x15cc09b83bd0b76 0x1d243a68cef12ca) (w 0x185c18c81f91b62 0x3c22880c10dea 0x2c0048003020a 0x12cc39d8001000a))))) (q (q (w 0x3446040098022 0x1e3c577853d10ca 0x1bb437a89ff0c02 0x7e44c684510d7e) (w 0x14004878b11d6 0xcc00580010006 0x472880070003 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h8 h55 h56 h59 h61 h72 h75 h77 h95 h96 h126 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3898 u8 8) u72 72)
  have u81 := (R (R Z3899 u8 8) u72 72)
  have u32 := (R (R (R Z3903 u8 8) u72 72) u96 96)
  have u33 := (R (R Z3904 u8 8) u72 72)
  have u97 := (R (R Z3905 u8 8) u72 72)
  have u50 := (R (R Z3910 u8 8) u72 72)
  have u114 := (R (R Z3911 u8 8) u72 72)
  have u62 := (R (R (R Z3917 u8 8) u72 72) u126 126)
  have good : Claims4 f s2564869 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z1233 u72 72) u96 96) u120 120),(R Z2114 u97 97),(R u128 (R u127 Z3296 127) 128)⟩,⟨(R u65 Z452 65),(R u32 Z1412 32),Z2275,Z3617⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),Z1754,(R u128 Z2477 128),Z3833⟩,⟨Z1023,(R u34 Z1917 34),(R (R (R Z2805 u114 114) u120 120) u126 126),Z3969⟩⟩,⟨⟨(R u65 Z130 65),Z1268,(R u98 Z2160 98),Z3384⟩,⟨Z528,(R Z1470 u61 61),Z2329,Z3683⟩,⟨Z816,Z1792,Z2610,Z3877⟩,⟨Z1063,Z1965,Z2947,Z4039⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1316 82),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3491⟩,⟨Z628,(R u62 (R u32 Z1513 32) 62),Z2359,Z3739⟩,⟨Z937,(R u98 Z1839 98),(R u56 Z2654 56),(R (R Z3907 u8 8) u72 72)⟩,⟨(R u82 Z1107 82),(R u56 Z2014 56),Z2994,Z4108⟩⟩,⟨⟨Z342,(R Z1364 u59 59),Z2247,Z3553⟩,⟨(R Z719 u77 77),(R u32 Z1617 32),(R u63 Z2398 63),Z3787⟩,⟨Z970,Z1886,Z2736,Z3934⟩,⟨Z1156,Z2077,(R u128 Z3109 128),Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1239,(R u34 Z2125 34),Z3319⟩,⟨Z497,Z1424,Z2285,Z3632⟩,⟨(R u32 Z780 32),Z1766,(R Z2483 u111 111),Z3849⟩,⟨Z1037,(R u98 Z1936 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3975⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),Z1277,Z2170,Z3446⟩,⟨Z532,(R (R Z1494 u77 77) u95 95),Z2333,Z3691⟩,⟨(R u18 Z890 18),Z1799,(R (R Z2620 u55 55) u59 59),Z3882⟩,⟨(R Z1070 u81 81),(R Z1983 u55 55),(R (R Z2960 u123 123) u125 125),Z4045⟩⟩,⟨⟨Z300,(R u82 Z1325 82),Z2228,Z3498⟩,⟨Z633,Z1534,Z2370,Z3756⟩,⟨Z949,Z1854,(R Z2671 u50 50),(R (R Z3913 u8 8) u72 72)⟩,⟨(R u82 Z1119 82),(R u56 Z2028 56),(R (R Z3016 u114 114) u126 126),Z4114⟩⟩,⟨⟨Z346,(R (R Z1389 u95 95) u123 123),Z2253,Z3572⟩,⟨Z724,(R (R u32 Z1628 32) u64 64),Z2435,Z3800⟩,⟨(R u18 Z985 18),Z1893,(R Z2749 u119 119),Z3940⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2089 u33 33),(R u128 Z3115 128),Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1254,(R u34 Z2134 34),Z3325⟩,⟨(R Z511 u66 66),Z1436,(R Z2300 u61 61),Z3641⟩,⟨(R u32 Z787 32),Z1778,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3860⟩,⟨(R Z1044 u17 17),(R u98 Z1943 98),Z2912,Z4017⟩⟩,⟨⟨(R u1 Z207 1),(R Z1286 u81 81),(R Z2191 u59 59),Z3460⟩,⟨(R Z612 u75 75),(R (R (R Z1499 u77 77) u95 95) u125 125),(R u62 Z2341 62),Z3719⟩,⟨(R u82 Z910 82),(R u34 Z1811 34),(R (R Z2642 u119 119) u123 123),Z3886⟩,⟨(R u18 Z1077 18),Z1997,(R u62 Z2966 62),Z4055⟩⟩,⟨⟨Z317,(R u82 Z1332 82),Z2233,Z3521⟩,⟨Z643,(R u63 (R u32 Z1562 32) 63),(R Z2380 u126 126),Z3762⟩,⟨Z953,Z1867,(R (R Z2695 u114 114) u120 120),Z3919⟩,⟨Z1130,(R (R Z2060 u72 72) u120 120),Z3086,Z4124⟩⟩,⟨⟨(R u1 Z417 1),Z1394,Z2257,Z3587⟩,⟨Z735,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2456 u64 64),Z3808⟩,⟨(R u82 Z1000 82),(R Z1900 u97 97),Z2753,Z3951⟩,⟨(R u32 Z1184 32),Z2096,(R u62 Z3194 62),(R u32 Z1184 32)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1262,(R u98 Z2152 98),Z3335⟩,⟨Z519,Z1453,(R (R Z2324 u77 77) u111 111),Z3661⟩,⟨(R u32 Z796 32),Z1782,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3868⟩,⟨Z1052,Z1955,(R (R Z2933 u59 59) u61 61),Z4031⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1299 18),Z2198,Z3465⟩,⟨(R Z616 u75 75),(R u32 Z1503 32),(R u62 Z2345 62),Z3732⟩,⟨Z926,(R u98 Z1828 98),(R (R Z2646 u119 119) u123 123),(R (R Z3900 u8 8) u72 72)⟩,⟨(R u18 Z1088 18),(R (R Z2009 u111 111) u119 119),(R u62 Z2972 62),Z4063⟩⟩,⟨⟨(R Z322 u8 8),Z1344,Z2240,Z3538⟩,⟨Z709,(R u63 Z1571 63),(R u63 Z2390 63),Z3773⟩,⟨Z963,(R Z1875 u33 33),(R (R Z2721 u55 55) u61 61),Z3928⟩,⟨(R Z1151 u55 55),Z2064,(R (R Z3093 u59 59) u64 64),Z4131⟩⟩,⟨⟨(R u1 Z424 1),(R u32 Z1401 32),Z2265,Z3613⟩,⟨Z750,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u128 Z2473 128),Z3828⟩,⟨(R u82 Z1010 82),Z1905,(R u62 (R u56 Z2767 56) 62),Z3959⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2103,(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u56 (R u32 Z1191 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R Z1234 u72 72) u96 96) u120 120),(R Z2115 u97 97),(R u128 (R (R (R Z3316 u96 96) u120 120) u126 126) 128)⟩,⟨(R (R Z455 u75 75) u77 77),(R u32 Z1413 32),Z2276,Z3618⟩,⟨(R (R (R (R Z776 u75 75) u77 77) u95 95) u111 111),Z1763,Z2479,Z3835⟩,⟨Z1025,(R u34 Z1918 34),(R u56 Z2872 56),Z3970⟩⟩,⟨⟨(R Z139 u75 75),Z1271,(R u98 Z2161 98),Z3385⟩,⟨Z529,(R Z1471 u61 61),Z2330,Z3684⟩,⟨(R (R Z827 u72 72) u96 96),(R Z1794 u97 97),(R (R Z2615 u55 55) u59 59),Z3878⟩,⟨Z1064,Z1971,Z2948,Z4040⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1319 82),Z2223,Z3493⟩,⟨Z630,(R u62 (R u32 Z1515 32) 62),Z2362,Z3745⟩,⟨(R Z940 u17 17),(R u98 Z1840 98),Z2656,(R (R Z3908 u8 8) u72 72)⟩,⟨(R u82 Z1109 82),Z2016,Z2995,Z4109⟩⟩,⟨⟨Z343,(R Z1366 u59 59),Z2249,Z3559⟩,⟨(R Z720 u77 77),(R u32 Z1618 32),(R u63 Z2399 63),Z3789⟩,⟨(R u18 Z971 18),Z1887,Z2745,Z3935⟩,⟨Z1167,Z2080,(R u128 Z3110 128),Z4153⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1247,(R u34 Z2128 34),Z3321⟩,⟨Z498,Z1428,Z2294,Z3633⟩,⟨Z781,(R Z1768 u33 33),Z2488,Z3854⟩,⟨Z1038,(R u98 Z1937 98),(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3976⟩⟩,⟨⟨Z194,Z1280,Z2172,Z3447⟩,⟨Z536,(R (R Z1495 u95 95) u125 125),(R u62 Z2335 62),Z3697⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1800 34),Z2630,Z3883⟩,⟨(R Z1072 u81 81),(R Z1984 u55 55),(R (R Z2961 u123 123) u125 125),Z4048⟩⟩,⟨⟨Z314,(R u82 Z1328 82),Z2229,Z3500⟩,⟨Z634,(R (R Z1552 u96 96) u126 126),(R Z2376 u126 126),Z3758⟩,⟨Z950,Z1855,Z2681,(R (R Z3915 u8 8) u72 72)⟩,⟨(R u82 Z1120 82),(R Z2033 u8 8),(R (R Z3017 u114 114) u126 126),Z4115⟩⟩,⟨⟨(R Z347 u72 72),(R (R (R Z1390 u75 75) u95 95) u123 123),Z2254,Z3575⟩,⟨Z725,(R (R u32 Z1629 32) u64 64),Z2446,Z3801⟩,⟨(R u82 Z997 82),Z1894,(R (R Z2750 u119 119) u125 125),Z3944⟩,⟨(R (R Z1180 u95 95) u119 119),Z2091,(R u128 Z3116 128),Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1256 u17 17),(R u98 Z2145 98),Z3327⟩,⟨Z513,Z1440,(R Z2302 u61 61),Z3644⟩,⟨(R u32 Z789 32),Z1779,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3861⟩,⟨(R Z1046 u17 17),(R u98 Z1948 98),Z2921,Z4022⟩⟩,⟨⟨(R u1 Z211 1),(R u18 Z1290 18),(R Z2193 u59 59),Z3462⟩,⟨(R Z613 u75 75),Z1500,Z2342,Z3722⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1813 34),(R Z2643 u119 119),(R (R Z3895 u8 8) u72 72)⟩,⟨(R u18 Z1081 18),(R (R Z2005 u111 111) u119 119),Z2968,Z4056⟩⟩,⟨⟨Z318,Z1337,Z2235,Z3524⟩,⟨Z671,(R u63 (R u32 Z1563 32) 63),(R Z2381 u126 126),Z3763⟩,⟨Z960,Z1868,(R (R Z2696 u114 114) u120 120),Z3922⟩,⟨Z1132,(R (R Z2061 u72 72) u120 120),Z3087,Z4127⟩⟩,⟨⟨(R u1 Z420 1),(R u32 Z1395 32),Z2258,Z3589⟩,⟨Z747,(R u98 Z1735 98),(R Z2458 u64 64),Z3823⟩,⟨(R u82 Z1007 82),(R Z1901 u97 97),(R u62 (R u56 Z2755 56) 62),Z3952⟩,⟨(R u56 Z1186 56),Z2097,(R u62 Z3195 62),(R u56 Z1186 56)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1264,(R u98 Z2154 98),Z3337⟩,⟨Z522,Z1455,(R (R (R Z2325 u77 77) u111 111) u125 125),Z3668⟩,⟨Z804,Z1789,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3873⟩,⟨Z1053,Z1958,(R (R Z2934 u59 59) u61 61),Z4032⟩⟩,⟨⟨(R u65 Z226 65),(R u18 Z1302 18),(R (R Z2217 u111 111) u123 123),Z3467⟩,⟨Z617,(R u62 (R u32 Z1504 32) 62),Z2351,Z3733⟩,⟨Z934,(R u98 Z1829 98),Z2647,(R (R Z3901 u8 8) u72 72)⟩,⟨(R u18 Z1089 18),(R (R Z2010 u111 111) u119 119),(R u62 Z2977 62),Z4103⟩⟩,⟨⟨(R Z323 u8 8),Z1349,Z2241,Z3540⟩,⟨Z710,(R u63 Z1572 63),(R u63 Z2392 63),Z3774⟩,⟨(R Z964 u81 81),(R Z1877 u33 33),(R (R Z2722 u55 55) u61 61),Z3929⟩,⟨(R Z1153 u55 55),Z2065,(R (R Z3094 u59 59) u64 64),Z4135⟩⟩,⟨⟨(R u1 Z426 1),Z1403,Z2267,Z3614⟩,⟨(R (R (R Z772 u75 75) u77 77) u111 111),Z1746,Z2474,Z3829⟩,⟨(R u82 Z1011 82),(R u34 Z1906 34),(R u62 (R u56 Z2768 56) 62),Z3963⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2106,(R (R u62 (R Z3201 u61 61) 62) u64 64),(R u56 (R u32 Z1197 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1235,(R u34 Z2119 34),Z3317⟩,⟨Z486,Z1418,Z2281,Z3619⟩,⟨Z777,Z1764,(R u128 Z2480 128),Z3837⟩,⟨Z1027,(R u34 Z1922 34),(R u56 Z2875 56),Z3971⟩⟩,⟨⟨Z175,Z1273,(R u98 Z2163 98),Z3424⟩,⟨Z530,(R Z1473 u61 61),Z2331,Z3686⟩,⟨(R (R Z828 u72 72) u96 96),(R Z1795 u97 97),(R (R Z2616 u55 55) u59 59),Z3880⟩,⟨Z1065,(R Z1979 u55 55),Z2958,Z4041⟩⟩,⟨⟨(R Z244 u77 77),(R u82 Z1322 82),Z2224,Z3495⟩,⟨Z631,(R u62 (R u32 Z1516 32) 62),Z2364,Z3747⟩,⟨(R Z941 u17 17),(R u98 Z1841 98),(R u56 Z2664 56),(R (R Z3909 u8 8) u72 72)⟩,⟨(R u82 Z1113 82),(R u56 Z2019 56),(R (R Z3012 u114 114) u126 126),Z4111⟩⟩,⟨⟨Z344,(R Z1367 u59 59),Z2250,Z3560⟩,⟨(R Z721 u77 77),(R u32 Z1620 32),(R u63 Z2401 63),Z3791⟩,⟨(R u18 Z972 18),Z1888,(R (R Z2747 u119 119) u125 125),Z3937⟩,⟨(R Z1176 u95 95),(R Z2086 u33 33),Z3113,Z4155⟩⟩⟩,⟨⟨⟨Z88,Z1248,(R u34 Z2131 34),Z3323⟩,⟨(R Z509 u66 66),Z1429,(R Z2297 u61 61),Z3635⟩,⟨(R u32 Z783 32),(R Z1769 u33 33),Z2499,Z3858⟩,⟨Z1039,(R u98 Z1938 98),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3978⟩⟩,⟨⟨(R u1 Z205 1),(R Z1282 u81 81),Z2174,Z3449⟩,⟨Z565,(R (R (R Z1496 u77 77) u95 95) u125 125),(R u62 Z2337 62),Z3706⟩,⟨(R u82 Z906 82),(R u34 Z1801 34),Z2636,Z3884⟩,⟨(R Z1074 u81 81),Z1985,(R (R Z2964 u123 123) u125 125),Z4053⟩⟩,⟨⟨Z315,(R u82 Z1329 82),Z2230,Z3505⟩,⟨Z637,(R u63 (R u32 Z1557 32) 63),(R Z2378 u126 126),Z3759⟩,⟨Z951,Z1860,Z2682,(R (R Z3916 u8 8) u72 72)⟩,⟨(R u82 Z1121 82),Z2039,Z3071,Z4119⟩⟩,⟨⟨(R Z348 u72 72),(R (R (R Z1392 u75 75) u95 95) u123 123),Z2255,Z3578⟩,⟨Z726,(R (R u32 Z1630 32) u64 64),Z2448,Z3803⟩,⟨(R u82 Z998 82),Z1898,(R Z2751 u125 125),Z3945⟩,⟨(R (R Z1181 u95 95) u119 119),Z2093,Z3117,Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1259 u17 17),(R u98 Z2148 98),Z3328⟩,⟨Z517,(R Z1446 u96 96),Z2307,Z3649⟩,⟨Z790,Z1780,Z2525,Z3862⟩,⟨(R Z1048 u17 17),(R u98 Z1949 98),Z2922,Z4023⟩⟩,⟨⟨(R u1 Z212 1),(R u18 Z1293 18),(R Z2195 u59 59),Z3463⟩,⟨(R Z614 u75 75),(R u32 Z1501 32),(R u62 Z2343 62),Z3724⟩,⟨Z917,(R u98 Z1826 98),(R Z2644 u123 123),(R (R Z3896 u8 8) u72 72)⟩,⟨(R u18 Z1083 18),(R Z2006 u111 111),Z2969,Z4059⟩⟩,⟨⟨Z319,Z1341,Z2236,Z3525⟩,⟨Z694,(R u63 Z1566 63),(R u63 Z2385 63),Z3764⟩,⟨Z961,Z1872,(R (R Z2699 u114 114) u120 120),Z3923⟩,⟨Z1135,(R (R Z2062 u72 72) u120 120),Z3091,Z4128⟩⟩,⟨⟨(R u1 Z421 1),(R u32 Z1399 32),Z2259,Z3591⟩,⟨Z748,(R u98 Z1736 98),(R Z2459 u64 64),Z3826⟩,⟨(R u82 Z1008 82),(R Z1903 u97 97),(R u62 Z2761 62),Z3955⟩,⟨(R u32 Z1187 32),Z2100,(R (R u62 (R Z3198 u61 61) 62) u64 64),(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1265,(R u98 Z2157 98),Z3339⟩,⟨Z524,Z1464,(R (R (R Z2326 u77 77) u111 111) u125 125),Z3670⟩,⟨Z807,Z1790,Z2594,Z3874⟩,⟨Z1057,Z1959,(R (R Z2935 u59 59) u61 61),Z4034⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1303 18),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3488⟩,⟨Z621,(R u62 Z1507 62),Z2356,Z3735⟩,⟨Z935,(R u98 Z1836 98),(R u56 Z2652 56),(R (R Z3902 u8 8) u72 72)⟩,⟨(R u18 Z1094 18),Z2011,(R u62 Z2978 62),Z4104⟩⟩,⟨⟨Z340,Z1355,Z2242,Z3542⟩,⟨Z713,(R u63 Z1573 63),(R u63 Z2394 63),Z3784⟩,⟨(R Z966 u81 81),Z1880,(R (R Z2724 u55 55) u61 61),Z3930⟩,⟨(R Z1154 u55 55),Z2067,(R (R Z3096 u59 59) u64 64),Z4136⟩⟩,⟨⟨(R u65 Z440 65),(R u32 Z1406 32),Z2269,Z3615⟩,⟨(R (R (R (R Z773 u75 75) u77 77) u95 95) u111 111),Z1751,(R u128 Z2475 128),Z3830⟩,⟨(R u82 Z1012 82),(R u34 Z1910 34),Z2789,Z3964⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2109,(R u63 Z3246 63),(R u56 (R u32 Z1200 32) 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1236,(R u34 Z2122 34),Z3318⟩,⟨Z491,Z1423,Z2283,Z3620⟩,⟨Z778,Z1765,(R u128 Z2481 128),Z3848⟩,⟨Z1032,(R u98 Z1932 98),(R u56 Z2878 56),Z3972⟩⟩,⟨⟨(R (R Z189 u66 66) u72 72),Z1274,Z2166,Z3445⟩,⟨Z531,Z1478,(R u62 Z2332 62),Z3688⟩,⟨(R (R Z829 u72 72) u96 96),(R Z1796 u97 97),(R (R Z2619 u55 55) u59 59),Z3881⟩,⟨Z1069,(R Z1982 u55 55),(R (R Z2959 u123 123) u125 125),Z4044⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R u82 Z1323 82),Z2226,Z3496⟩,⟨Z632,Z1532,Z2368,Z3749⟩,⟨Z948,Z1852,(R u56 Z2665 56),(R (R Z3912 u8 8) u72 72)⟩,⟨(R u82 Z1115 82),(R u56 Z2025 56),(R (R Z3013 u114 114) u126 126),Z4112⟩⟩,⟨⟨Z345,(R (R Z1388 u75 75) u95 95),Z2252,Z3561⟩,⟨(R Z722 u77 77),(R u32 Z1623 32),(R u63 Z2402 63),Z3799⟩,⟨(R u18 Z981 18),Z1892,(R (R Z2748 u119 119) u125 125),Z3938⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2088 u33 33),(R u128 Z3114 128),Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1251,(R u34 Z2132 34),Z3324⟩,⟨(R Z510 u66 66),Z1430,(R Z2299 u61 61),Z3639⟩,⟨Z784,Z1777,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3859⟩,⟨Z1043,(R u98 Z1942 98),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3979⟩⟩,⟨⟨(R u1 Z206 1),(R Z1285 u81 81),Z2179,Z3456⟩,⟨Z604,(R (R (R Z1497 u77 77) u95 95) u125 125),(R u62 Z2339 62),Z3716⟩,⟨(R u82 Z907 82),(R u34 Z1810 34),(R (R Z2641 u119 119) u123 123),Z3885⟩,⟨Z1076,Z1991,Z2965,Z4054⟩⟩,⟨⟨Z316,(R u82 Z1331 82),Z2231,Z3517⟩,⟨Z640,(R u63 (R u32 Z1560 32) 63),(R Z2379 u126 126),Z3760⟩,⟨Z952,Z1866,(R (R Z2694 u114 114) u120 120),Z3918⟩,⟨Z1129,Z2042,Z3085,Z4122⟩⟩,⟨⟨Z406,(R (R (R Z1393 u75 75) u95 95) u123 123),Z2256,Z3579⟩,⟨Z729,(R (R u32 Z1631 32) u64 64),Z2450,Z3806⟩,⟨(R u82 Z999 82),(R Z1899 u97 97),(R (R Z2752 u119 119) u125 125),Z3949⟩,⟨Z1182,Z2094,(R Z3121 u123 123),Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1260 u17 17),(R u98 Z2151 98),Z3333⟩,⟨Z518,Z1447,(R (R Z2323 u111 111) u125 125),Z3651⟩,⟨(R u32 Z793 32),Z1781,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3866⟩,⟨Z1051,(R u98 Z1950 98),Z2932,Z4024⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1297 18),(R Z2196 u59 59),Z3464⟩,⟨(R Z615 u75 75),(R u32 Z1502 32),Z2344,Z3726⟩,⟨Z922,(R u98 Z1827 98),(R (R Z2645 u119 119) u123 123),(R (R Z3897 u8 8) u72 72)⟩,⟨(R u18 Z1087 18),(R (R Z2008 u111 111) u119 119),(R u62 Z2971 62),Z4060⟩⟩,⟨⟨Z320,Z1343,Z2239,Z3536⟩,⟨Z695,(R u63 Z1569 63),(R u63 Z2388 63),Z3765⟩,⟨Z962,(R Z1874 u33 33),Z2700,Z3924⟩,⟨Z1141,(R (R Z2063 u72 72) u120 120),(R (R Z3092 u59 59) u64 64),Z4130⟩⟩,⟨⟨(R u1 Z423 1),(R u32 Z1400 32),Z2262,Z3596⟩,⟨Z749,(R u98 Z1739 98),(R Z2460 u64 64),Z3827⟩,⟨(R u82 Z1009 82),(R Z1904 u97 97),(R u62 Z2762 62),Z3956⟩,⟨(R u56 Z1189 56),Z2102,(R (R u62 (R Z3199 u61 61) 62) u64 64),(R u56 Z1189 56)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1267,(R u98 Z2158 98),Z3341⟩,⟨Z525,(R Z1469 u61 61),(R (R (R Z2328 u77 77) u111 111) u125 125),Z3680⟩,⟨Z810,Z1791,Z2598,Z3875⟩,⟨Z1058,Z1962,(R (R Z2938 u59 59) u61 61),Z4038⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1306 18),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3489⟩,⟨Z622,(R u62 Z1509 62),Z2357,Z3738⟩,⟨Z936,(R u98 Z1837 98),(R u56 Z2653 56),(R (R Z3906 u8 8) u72 72)⟩,⟨(R u82 Z1103 82),Z2013,(R Z2989 u50 50),Z4105⟩⟩,⟨⟨Z341,(R Z1363 u59 59),Z2243,Z3543⟩,⟨(R Z718 u77 77),(R u32 Z1608 32),(R u63 Z2396 63),Z3786⟩,⟨(R Z967 u81 81),Z1881,(R (R Z2726 u55 55) u61 61),Z3931⟩,⟨(R Z1155 u55 55),Z2076,(R u128 Z3108 128),Z4138⟩⟩,⟨⟨(R u65 Z441 65),(R u32 Z1407 32),Z2273,Z3616⟩,⟨(R (R (R Z774 u77 77) u95 95) u111 111),Z1752,Z2476,Z3831⟩,⟨Z1021,(R u34 Z1916 34),(R (R (R Z2801 u114 114) u120 120) u126 126),Z3965⟩,⟨(R (R (R Z1232 u72 72) u96 96) u120 120),(R Z2112 u97 97),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R (R (R Z1232 u72 72) u96 96) u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
