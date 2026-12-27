import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2501643 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 62126769446929) (lf 118761685827734) (lf 3326259)) (node (lf 927820697673220230) (lf 16711688361) (lf 1843297) (lf 3178861)) (node (lf 1269787) (lf 1630279) (lf 139104127639757) (lf 123155772080156)) (node (lf 3288670247) (lf 1712209) (lf 16712016089) (lf 138553498501216))) (node (node (lf 11208351879) (lf 8855301943827497320616) (lf 123709622509781) (lf 3375425)) (node (lf 12013707411) (lf 103366643826842) (lf 1013430876934635680) (lf 3375481)) (node (lf 6936696433977169445004) (lf 1035941177416278150) (lf 1892559) (lf 2031736)) (node (lf 10994736881380184383498) (lf 132506252353743) (lf 1139544861982818492) (lf 10994736881380184383498))) (node (node (lf 1812062219) (lf 102266662445202) (lf 9150593986187708924056) (lf 3440975)) (node (lf 954862087250813074) (lf 106115557187757) (lf 66527500754985) (lf 3506559)) (node (lf 53330676293649) (lf 5302231115) (lf 16175145169) (lf 117660227125306)) (node (lf 12684992683) (lf 712787) (lf 3195139) (lf 12684992683))) (node (node (lf 95118293082253) (lf 12282388647) (lf 68725987057693) (lf 3375457)) (node (lf 118209782145159) (lf 9298010295745849426076) (lf 1630362445917470762) (lf 1245208)) (node (lf 1482921) (lf 15906480331) (lf 68727597867093) (lf 123159127523406)) (node (lf 1360113478899384334) (lf 16443482325) (lf 3178789) (lf 1360113478899384334)))) (node (node (node (lf 9799024774) (lf 106114751783081) (lf 66526426882133) (lf 3424567)) (node (lf 114910844690577) (lf 1116992775226982552) (lf 53332287299617) (lf 3375473)) (node (lf 102814874558611) (lf 47834057990151) (lf 139104127393965) (lf 136349911810076)) (node (lf 11879653513) (lf 62127843434569) (lf 68727329366077) (lf 138553901154406))) (node (node (lf 13745036271623) (lf 3959857203) (lf 136904298930391) (lf 3506497)) (node (lf 12013756563) (lf 1548349) (lf 1917155) (lf 3187075)) (node (lf 8117414155484147122316) (lf 7047028807) (lf 1974385) (lf 131953073193006)) (node (lf 102816082649227) (lf 123709085556881) (lf 8658067577) (lf 102816082649227))) (node (node (lf 5033385995) (lf 1482931) (lf 1558297154291384346) (lf 3359063)) (node (lf 47830433718279) (lf 139100906021045) (lf 136905372803303) (lf 95667175669776)) (node (lf 123705863938201) (lf 129206375243915) (lf 7852548179) (lf 131953878499386)) (node (lf 11879686285) (lf 14363033811) (lf 3350935) (lf 11879686285))) (node (node (lf 918828892453707914) (lf 12282405017) (lf 123709890863261) (lf 3539297)) (node (lf 1253401) (lf 1441222253865304096) (lf 1062978719843958954) (lf 117657945423896)) (node (lf 30239724216359) (lf 15906611405) (lf 139104933028021) (lf 136353267253326)) (node (lf 792729753094504590) (lf 1761367) (lf 3309861) (lf 792729753094504590)))) (node (node (node (lf 4764852231) (lf 132503030849681) (lf 66526426882121) (lf 3359035)) (node (lf 7674638256168252850312) (lf 1414163272303001642) (lf 106390194929471083827036192) (lf 3359091)) (node (lf 102265051635850) (lf 12027736546106405347334) (lf 1135037413930401964) (lf 1523770)) (node (lf 1400875) (lf 62128917192781) (lf 14020102025498287898684) (lf 136355548954736))) (node (node (lf 110511187370119) (lf 3959840787) (lf 136903762043033) (lf 3195205)) (node (lf 15944596496403) (lf 68723839311931) (lf 1612345848116068390) (lf 3416479)) (node (lf 35736342732825) (lf 15638012103) (lf 62129722499121) (lf 113261912113206)) (node (lf 1053937981860438154) (lf 132505178546321) (lf 8658034801) (lf 1053937981860438154))) (node (node (lf 13624254603) (lf 1482901) (lf 6510321749) (lf 3539287)) (node (lf 10256632912558071889926) (lf 106115557138589) (lf 136904835670185) (lf 113259361976336)) (node (lf 106113677861009) (lf 1679437) (lf 203417436569650) (lf 117660629778496)) (node (lf 15906218125) (lf 6241853525) (lf 3514795) (lf 15906218125))) (node (node (lf 43433863536651) (lf 16711688375) (lf 1008927826794610844) (lf 3424615)) (node (lf 10268893333) (lf 12953559201) (lf 62129722712109) (lf 136349643374616)) (node (lf 56628540203047) (lf 44535523106831) (lf 2039929) (lf 128657222615126)) (node (lf 35737416622121) (lf 12617996333166656798742) (lf 3244331) (lf 35737416622121)))) (node (node (node (lf 9597689991) (lf 106114751733905) (lf 66526963769417) (lf 3506491)) (node (lf 3422740499) (lf 103916399648923) (lf 123709823844560) (lf 3506547)) (node (lf 88521223397517) (lf 118210990497927) (lf 1974447) (lf 1835104)) (node (lf 58827026554891) (lf 114912858316945) (lf 139104597410012) (lf 58827026554891))) (node (node (lf 756688309946753158) (lf 102816485367955) (lf 136904298930377) (lf 3162439)) (node (lf 117108257235091) (lf 68723839311917) (lf 1908841) (lf 3383707)) (node (lf 53330676293661) (lf 14027399305) (lf 13577312604388730732592) (lf 136351656640566)) (node (lf 4094009387) (lf 1728595) (lf 8657969217) (lf 4094009387))) (node (node (lf 11476885643) (lf 170427993702438) (lf 8389369885) (lf 3473755)) (node (lf 100615582834823) (lf 139101174472861) (lf 59930565173323) (lf 131951059927056)) (node (lf 864779649611399312) (lf 6241787981) (lf 8389599349) (lf 131954281152576)) (node (lf 26941189349391) (lf 16443416787) (lf 3277079) (lf 26941189349391))) (node (node (lf 113809185431691) (lf 12953493657) (lf 6510338127) (lf 3342697)) (node (lf 119307280507017) (lf 1679561) (lf 68727060930605) (lf 102265050841116)) (node (lf 100617059377319) (lf 12322848423588720590862) (lf 1693423836756508760) (lf 126458870415456)) (node (lf 62125695688721) (lf 118761685926086) (lf 3440943) (lf 62125695688721))))) (node (node (node (node (lf 1138823) (lf 106114751783085) (lf 118211594469526) (lf 3391797)) (node (lf 927837190347636870) (lf 16711688345) (lf 53332555800657) (lf 3244397)) (node (lf 3959660571) (lf 56630151028807) (lf 139104127639725) (lf 126454307012636)) (node (lf 7046832169) (lf 53331750412365) (lf 136905574121688) (lf 128658296356966))) (node (node (lf 13355835527) (lf 8855234388183685070992) (lf 136903762043093) (lf 3408193)) (node (lf 10403111059) (lf 103366643761306) (lf 7181492323) (lf 3424633)) (node (lf 8117288054694580748428) (lf 1646665) (lf 1892527) (lf 2064508)) (node (lf 102816082665643) (lf 123709085573265) (lf 1139544861982818492) (lf 102816082665643))) (node (node (lf 2885804043) (lf 4094074931) (lf 6241804315) (lf 3457359)) (node (lf 954862087519248530) (lf 106115557187741) (lf 66528037642313) (lf 3539327)) (node (lf 10625756950164750401552) (lf 7181295691) (lf 132507057856689) (lf 123157785346106)) (node (lf 11611234445) (lf 5839151123) (lf 3260675) (lf 11611234445))) (node (node (lf 112710479126669) (lf 12282388631) (lf 139103322218709) (lf 3440993)) (node (lf 819738705199775878) (lf 1581121) (lf 1630362445917274154) (lf 102264782405656)) (node (lf 1482925) (lf 14832771277) (lf 68727597867061) (lf 126457662455886)) (node (lf 1360112928808026126) (lf 14832803989) (lf 3195173) (lf 1360112928808026126)))) (node (node (node (lf 1105927) (lf 97318524493969) (lf 53332287348809) (lf 3473719)) (node (lf 6493974569610265067656) (lf 1531963) (lf 106390194929471084095537232) (lf 3441009)) (node (lf 102814874558603) (lf 56630151012359) (lf 1135039063399416012) (lf 138548935098396)) (node (lf 1384585) (lf 62128917192783) (lf 14020102025498824900700) (lf 131957099724906))) (node (node (lf 22541666230281) (lf 3557187603) (lf 123709622509721) (lf 3522881)) (node (lf 14161240211) (lf 35738222026805) (lf 1892455) (lf 3219847)) (node (lf 8117414157133615890572) (lf 7047094345) (lf 70926084186217) (lf 136351119769646)) (node (lf 129205167055019) (lf 132505178579089) (lf 8658067569) (lf 129205167055019))) (node (node (lf 5033517067) (lf 12685058227) (lf 1558297154291318810) (lf 3408215)) (node (lf 47832447000599) (lf 103916399599773) (lf 136905372803273) (lf 100065222246416)) (node (lf 106113677893777) (lf 113263389532298) (lf 7852417075) (lf 136351925076026)) (node (lf 15906250925) (lf 14228807826) (lf 3416479) (lf 15906250925))) (node (node (lf 1171471) (lf 16711606453) (lf 139103322218653) (lf 3309923)) (node (lf 48930482233367) (lf 11806492703664571285536) (lf 1941613) (lf 123155503644696)) (node (lf 56628003282983) (lf 15906480269) (lf 138555110105268) (lf 138552290541646)) (node (lf 1450033) (lf 48934106587159) (lf 3326245) (lf 1450033)))) (node (node (node (lf 2617434119) (lf 106114751766673) (lf 66526426882073) (lf 3391803)) (node (lf 7674638256168252833928) (lf 1414163272303001626) (lf 123709890961617) (lf 3391859)) (node (lf 102264984453258) (lf 12027736550504451858438) (lf 1974507) (lf 1572928)) (node (lf 58827026571307) (lf 62128917192777) (lf 139104664527069) (lf 138554572243056))) (node (node (lf 92919001391241) (lf 11289668611578937106450) (lf 136904298930389) (lf 3227973)) (node (lf 29139004497941) (lf 33539064504349) (lf 1612345298024710182) (lf 3441021)) (node (lf 53328528777241) (lf 13490512009) (lf 62129454063665) (lf 126456051843126)) (node (lf 1053944578930204810) (lf 132506252353681) (lf 8658034785) (lf 1053944578930204810))) (node (node (lf 10403045515) (lf 2007221) (lf 6510321741) (lf 3359067)) (node (lf 10256777027746147745798) (lf 139101174472885) (lf 1080992019110232232) (lf 123154966773776)) (node (lf 123705863905425) (lf 5436448843) (lf 203417436438578) (lf 123158187999296)) (node (lf 8707709976289488486540) (lf 7852499029) (lf 3547567) (lf 8707709976289488486540))) (node (node (lf 43433863536647) (lf 12282306713) (lf 1135028616360984732) (lf 3457383)) (node (lf 119307280507029) (lf 12953460897) (lf 68726792478797) (lf 138548666662936)) (node (lf 56628003266567) (lf 43435743043599) (lf 13872528070710125199448) (lf 131955757547606)) (node (lf 26941189333009) (lf 12617996332616565440534) (lf 3309867) (lf 26941189333009)))) (node (node (node (lf 10134560903) (lf 132504104607913) (lf 53332287234073) (lf 3522875)) (node (lf 5570224147) (lf 103916399583387) (lf 123709823844512) (lf 3539315)) (node (lf 121506840682651) (lf 127008023109831) (lf 1925351) (lf 1884262)) (node (lf 58827831861259) (lf 123709085573321) (lf 139104597409980) (lf 58827831861259))) (node (node (lf 900812294115631238) (lf 102816619585683) (lf 123709622395033) (lf 3211591)) (node (lf 99516339658901) (lf 68723839311901) (lf 66528037642343) (lf 3408255)) (node (lf 35736342700049) (lf 15638012041) (lf 13577380161132188794928) (lf 138550679928886)) (node (lf 7315234859) (lf 5839167571) (lf 8657838145) (lf 7315234859))) (node (node (lf 13624369291) (lf 170427993702422) (lf 68725987057749) (lf 3490139)) (node (lf 118207768879239) (lf 139100905971869) (lf 59930564976683) (lf 136349106503696)) (node (lf 1008894837687255184) (lf 7315529805) (lf 8121131093) (lf 136352327729216)) (node (lf 26941189316623) (lf 14832836821) (lf 3490073) (lf 26941189316623))) (node (node (lf 96216999387271) (lf 16711688373) (lf 778327) (lf 3391851)) (node (lf 119307280490633) (lf 1745097) (lf 13429788191944845393964) (lf 105563585773596)) (node (lf 100617059360903) (lf 12322848423038629232654) (lf 136905641238745) (lf 128657893703776)) (node (lf 62126769446957) (lf 972895731106496662) (lf 3457327) (lf 62126769446957))))) (node (node (node (node (lf 1204359) (lf 97318524526737) (lf 1777753) (lf 3359031)) (node (lf 1187857) (lf 16711491737) (lf 53332555800609) (lf 3342701)) (node (lf 3959644179) (lf 56630687899719) (lf 139104396091597) (lf 128653330300956)) (node (lf 1384615) (lf 62127843434573) (lf 2072701) (lf 131956831289446))) (node (node (lf 13355901063) (lf 1466419) (lf 119311441764505) (lf 3440961)) (node (lf 12013723795) (lf 846779546229620890) (lf 194620672491619) (lf 3449251)) (node (lf 8117414157133615939732) (lf 5436416071) (lf 1695919) (lf 105564793733166)) (node (lf 102815948431499) (lf 132505178595473) (lf 1056863) (lf 102815948431499))) (node (node (lf 5033287691) (lf 7852171315) (lf 6241738779) (lf 3490127)) (node (lf 1237015) (lf 139101174472891) (lf 66528037642281) (lf 83572547584016)) (node (lf 88521223381137) (lf 5302214667) (lf 132507057660081) (lf 126456320278586)) (node (lf 15906218155) (lf 679955) (lf 3293443) (lf 15906218155))) (node (node (lf 112711552966797) (lf 100617260679318) (lf 123709890928797) (lf 3490145)) (node (lf 963853893275631750) (lf 35738221944865) (lf 1630361895557480490) (lf 105563317338136)) (node (lf 12081004712) (lf 15906513101) (lf 13724936103172250435636) (lf 128656685744206)) (node (lf 11879702699) (lf 16443416725) (lf 3227941) (lf 11879702699)))) (node (node (node (lf 1543626759) (lf 106114751783057) (lf 66526963769431) (lf 3506487)) (node (lf 7674566190327676371080) (lf 33539064487979) (lf 106390194929471084095537184) (lf 3457393)) (node (lf 85772310036618) (lf 56630687883271) (lf 1135039063399415980) (lf 1425454)) (node (lf 1908905) (lf 53331750412305) (lf 14020102025498824900668) (lf 136355146301546))) (node (node (lf 40133852274697) (lf 3959873587) (lf 136903762043081) (lf 3547567)) (node (lf 14161436819) (lf 35738222026797) (lf 1612345848116297798) (lf 3375485)) (node (lf 1318945) (lf 14027399367) (lf 62129722695729) (lf 102266795671606)) (node (lf 129205167022219) (lf 132506252353737) (lf 8658067553) (lf 129205167022219))) (node (node (lf 10403029131) (lf 16443154611) (lf 1558297153620230170) (lf 3424599)) (node (lf 47832446984211) (lf 139100906021037) (lf 136905372803241) (lf 102264245534736)) (node (lf 123705863938193) (lf 128656552321162) (lf 6644457523) (lf 138550948364346)) (node (lf 12684992653) (lf 14363025554) (lf 3449251) (lf 12684992653))) (node (node (lf 25839664226315) (lf 12953510057) (lf 139103053717661) (lf 3342691)) (node (lf 10330573015638421454868) (lf 1441222253865205792) (lf 68727060930667) (lf 126454038577176)) (node (lf 56628540153895) (lf 8707854109071898132620) (lf 136355885252788) (lf 123159664394326)) (node (lf 35737416622125) (lf 12617996333166656897094) (lf 3162407) (lf 35737416622125)))) (node (node (node (lf 4764917767) (lf 132504104607917) (lf 66526963769429) (lf 3440955)) (node (lf 1204243) (lf 1414163272302936090) (lf 123709890961569) (lf 3424627)) (node (lf 1286173) (lf 118211393167559) (lf 1974503) (lf 1687630)) (node (lf 32438747488267) (lf 62128917192721) (lf 139104664395965) (lf 138555109113976))) (node (node (lf 110511187435657) (lf 102816619602099) (lf 123709622493337) (lf 3293509)) (node (lf 46731190542357) (lf 68723570860061) (lf 128108608643271) (lf 3539325)) (node (lf 35736342732817) (lf 14564335817) (lf 13577380161132188991568) (lf 128655075131446)) (node (lf 1417261) (lf 8855446076609906966728) (lf 8658034753) (lf 1417261))) (node (node (lf 11476787339) (lf 16443220149) (lf 8389402717) (lf 3391835)) (node (lf 100615582834835) (lf 106115557073053) (lf 1117020816129196200) (lf 126453501706256)) (node (lf 123708011454617) (lf 6241755211) (lf 203416228479026) (lf 126456722931776)) (node (lf 1433647) (lf 14564368595) (lf 3383707) (lf 1433647))) (node (node (lf 9961593089371192508422) (lf 16711606441) (lf 794719) (lf 3211625)) (node (lf 10805780631) (lf 106115489988768) (lf 68726792478765) (lf 1277980)) (node (lf 10847144907794660253702) (lf 12322848423588720623686) (lf 1693423836756607080) (lf 136353804124246)) (node (lf 35737416622097) (lf 119311441748119) (lf 3359023) (lf 35737416622097)))) (node (node (node (lf 11208302727) (lf 132503030800529) (lf 66526963769369) (lf 3277117)) (node (lf 5570453523) (lf 846779546229620890) (lf 123709823778976) (lf 3342709)) (node (lf 121508719730843) (lf 118211393151111) (lf 1925327) (lf 1917034)) (node (lf 10994520702001000833034) (lf 132505178595529) (lf 139104597278908) (lf 10994520702001000833034))) (node (node (lf 900812294652502150) (lf 102266796671155) (lf 136904298930329) (lf 3359055)) (node (lf 117108525703317) (lf 95509714816837451367415836) (lf 62129454243881) (lf 3441023)) (node (lf 53328528744465) (lf 8560262142083443769480) (lf 13577380161131920359472) (lf 105565599039546)) (node (lf 7315267629) (lf 696403) (lf 3162371) (lf 7315267629))) (node (node (lf 86321394720907) (lf 170427993604118) (lf 68725987057741) (lf 3539291)) (node (lf 118209782161559) (lf 139100905906333) (lf 58830516477995) (lf 138548129792016)) (node (lf 160532187676712) (lf 7315628109) (lf 8121131061) (lf 138551351017536)) (node (lf 1360113478899417126) (lf 16443449557) (lf 3244321) (lf 1360113478899417126))) (node (node (lf 113809185431687) (lf 16711590041) (lf 778319) (lf 3441003)) (node (lf 14563877013) (lf 1745101) (lf 13429788193594314162220) (lf 113260167282716)) (node (lf 127005875364007) (lf 14027448519) (lf 16712114409) (lf 131956428636256)) (node (lf 62125695672337) (lf 118761685926038) (lf 3522863) (lf 62125695672337))))) (node (node (node (node (lf 1204363) (lf 132503030849709) (lf 53332287348821) (lf 3408183)) (node (lf 114910844559501) (lf 1116998272919437480) (lf 53332555735073) (lf 3285391)) (node (lf 3959644171) (lf 56630687948871) (lf 139104396091565) (lf 131951865233436)) (node (lf 1450153) (lf 53331750412361) (lf 68727329366109) (lf 136354877866086))) (node (node (lf 13356032135) (lf 3691421747) (lf 123709622509769) (lf 3473729)) (node (lf 14161207443) (lf 102816283967642) (lf 1884387) (lf 3473785)) (node (lf 8117414157133615939724) (lf 5973286983) (lf 1080992568866095278) (lf 113261375242286)) (node (lf 129205167038635) (lf 132506252353741) (lf 25636634718) (lf 129205167038635))) (node (node (lf 2885902347) (lf 11363716799950764785684) (lf 1558297154291384394) (lf 3539279)) (node (lf 47830433718291) (lf 103916399665309) (lf 13282196226605859799080) (lf 1179664)) (node (lf 106113677893785) (lf 58829174300683) (lf 1085497268139327664) (lf 128655343566906)) (node (lf 12685025453) (lf 118211795902611) (lf 3326211) (lf 12685025453))) (node (node (lf 918828891648401546) (lf 12953510069) (lf 139103322218701) (lf 3514795)) (node (lf 963870385950048390) (lf 1441222253865304112) (lf 15906726059) (lf 113259898847256)) (node (lf 1368103) (lf 14027432077) (lf 139104933028053) (lf 131955220676686)) (node (lf 11745452175) (lf 9003002018649834406036) (lf 3260709) (lf 11745452175)))) (node (node (node (lf 2617368583) (lf 132504104607919) (lf 53332287348761) (lf 3522871)) (node (lf 7674638256168252850316) (lf 32439015923739) (lf 106390194929471084095471648) (lf 3482023)) (node (lf 102265051635858) (lf 12027664488512367419398) (lf 1080994218401956012) (lf 1490998)) (node (lf 15637749897) (lf 62127843434513) (lf 14020102025498824769596) (lf 138554169589866))) (node (node (lf 84122371432583) (lf 3691405331) (lf 119311441666201) (lf 3178821)) (node (lf 7748434236364146507923) (lf 35738222026781) (lf 1612345848116297766) (lf 3391869)) (node (lf 18143888220177) (lf 14564270279) (lf 70926084186193) (lf 105565330604086)) (node (lf 1053944579064430763) (lf 123709085524113) (lf 8658067521) (lf 1053944579064430763))) (node (node (lf 11476770955) (lf 1548469) (lf 1810525) (lf 3490135)) (node (lf 47832446984199) (lf 139100906021021) (lf 132506789159081) (lf 105562780467216)) (node (lf 123708011454621) (lf 128656686538890) (lf 203417436569682) (lf 113262583201856)) (node (lf 15906349229) (lf 7852433491) (lf 3482023) (lf 15906349229))) (node (node (lf 43433863553039) (lf 12953510041) (lf 139103053652125) (lf 3359079)) (node (lf 10330573015638421454856) (lf 12953559217) (lf 62129722712141) (lf 131951596797976)) (node (lf 30239724199943) (lf 1695823) (lf 138554908508340) (lf 126458199326806)) (node (lf 26941189365777) (lf 12617996333166656897046) (lf 3162411) (lf 26941189365777)))) (node (node (node (lf 4765048839) (lf 132503030833297) (lf 66526426865689) (lf 3473723)) (node (lf 1812127763) (lf 1414162721943142426) (lf 123709890896033) (lf 3473779)) (node (lf 33537319477275) (lf 127008023060679) (lf 1974479) (lf 1753174)) (node (lf 58827831894059) (lf 123709085573325) (lf 139104127525053) (lf 58827831894059))) (node (node (lf 110512261177481) (lf 100617462112403) (lf 136903762026649) (lf 3342661)) (node (lf 86321931657363) (lf 68723839311925) (lf 1044962122311188646) (lf 3359103)) (node (lf 53328528777233) (lf 15638077641) (lf 13577380161132188991536) (lf 131953610063926)) (node (lf 3288703019) (lf 8855378520966094717072) (lf 8657969249) (lf 3288703019))) (node (node (lf 13624270987) (lf 1499191) (lf 6510321693) (lf 3440987)) (node (lf 118207768879251) (lf 139101174472877) (lf 1925227) (lf 128652524994576)) (node (lf 123708011454609) (lf 7315497035) (lf 2007157) (lf 128655746220096)) (node (lf 26941189349415) (lf 14832804051) (lf 3211535) (lf 26941189349415))) (node (node (lf 96216999387275) (lf 16711606425) (lf 6510338135) (lf 3309929)) (node (lf 10268893321) (lf 178126521466952) (lf 68727060930637) (lf 100066027552796)) (node (lf 10847144912192706764806) (lf 12322848423588720623630) (lf 1693423836756607064) (lf 138552827412566)) (node (lf 62126769446959) (lf 119311441649815) (lf 3408175) (lf 62126769446959)))) (node (node (node (lf 10134610055) (lf 132504104607889) (lf 66526426767385) (lf 3350935)) (node (lf 10403094675) (lf 103366643826858) (lf 123709555343520) (lf 3252619)) (node (lf 121506572181645) (lf 127008023044231) (lf 1925295) (lf 1966192)) (node (lf 10994736874783114616842) (lf 114912858284177) (lf 139104060407996) (lf 10994736874783114616842))) (node (node (lf 1138699) (lf 100067639189650) (lf 136903761928345) (lf 3408207)) (node (lf 954848893111279762) (lf 106115557187765) (lf 66527500755017) (lf 3473791)) (node (lf 53330676293657) (lf 1663051) (lf 16175177937) (lf 113262180548666)) (node (lf 11879686315) (lf 5704933395) (lf 3187075) (lf 11879686315))) (node (node (lf 95118293049483) (lf 1396146124410372118) (lf 53332555702301) (lf 3318163)) (node (lf 118209782145171) (lf 9298023808194401697964) (lf 1630362445917470794) (lf 85772107743256)) (node (lf 1417385) (lf 14832738507) (lf 8389566517) (lf 117661569302606)) (node (lf 1360113478899417102) (lf 14564368533) (lf 3326241) (lf 1360113478899417102))) (node (node (lf 113811198713999) (lf 12953395353) (lf 6376054863) (lf 3457387)) (node (lf 7969714099905612644488) (lf 14228750536) (lf 139104396091627) (lf 117658213859356)) (node (lf 1035923583082487942) (lf 936862535504150670) (lf 16712114393) (lf 136354475212896)) (node (lf 62126769446953) (lf 972895731106496662) (lf 3162419) (lf 62126769446953))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e5e0fc82010e49 0x1e5c36481f70d9d 0x1e5e19a82fe8d93 0x17e2337c6b90cdd) (w 0x12ec3bf45f98d4a 0x107437647998ef2 0x1e6e35c86208ddb 0x1e443be841d0ddd)) (q (w 0x18ae2e9862a8f3b 0x1bb63c386ed0ef1 0x18943cfc6a50d45 0x1a8c352868a8c4b) (w 0x1e8e21782fe8f43 0x198a3d2c6b90be9 0x198e24886a30d4a 0x12ec2b946a38aee))) (q (q (w 0x175435b85a68f4f 0x1ea635c86a08bab 0x1ada3d5c6b90cc1 0x169c33087ad8d72) (w 0x18423d8c4910f5f 0xe5436a46118d72 0xe5436347b38f0a 0x173c33947b58e3e)) (q (w 0x1a823dbc4b30ce7 0x1ee62d387ad8f5a 0x18122fac79b0be9 0x1ae434446058f52) (w 0x14f43ddc6b70f53 0xe7c17f47bd8b4e 0x1a7c34147bf8732 0x13ee17b84fb0c66)))) (q (q (q (w 0x1a223e0c17103b9 0x7dc17647a58f4a 0x1f1636085a68f87 0x77a3e3c4750e31) (w 0x1c3438887c9832e 0x1f3631082ec8f97 0xb9a2ffc6a90bfd 0x1e8429b47cf8562)) (q (w 0x1e8627684bb0af2 0x1f460e081c50b35 0x5923e9c6110c41 0xe8424f47d584f2) (w 0x1c4c16c87228faf 0x199633386648fb3 0x127a321c68f0c85 0x16ec38947db875a))) (q (q (w 0x19123efc7190fbb 0x173430446458cce 0x1abc35886228b9b 0x194e35c86528c47) (w 0xb6409547e18cc2 0x174430c47e388d6 0x186635886128ba3 0x1ab22e8c5d10cb5)) (q (w 0x53c3f146538ca6 0xbdc2e486368fc7 0xe6c17f47e58bd6 0x126c24f846708c6) (w 0x1af635e85a68fcf 0xbfc23383970939 0x1fa63f3843b086a 0x1fae233846305fd))))) (q (q (q (q (w 0xb5c2cf81cb05e9 0x1fbe13f87d48fdb 0x1c3a3d1c4250f45 0x173c2fd47f1845a) (w 0x444003810e8fe7 0x1d3c2928724821f 0x1c961cb82fe8223 0x19323fac47d0e29)) (q (w 0x1ae4324464d8d4a 0x16623fbc6a10c93 0x1fe617f856d06ca 0x169c2fd868f0d7d) (w 0x17f23fdc1e10bf7 0x193432045fd8ba6 0x1fe63fc849c8c83 0xb5c3fec20305e9))) (q (q (w 0x20060be82648fff 0x97a401c40d0e41 0x1ac43574805845a 0x20261018164900f) (w 0x592405c62f05ed 0x17242f5480d84fe 0x1a4c2a945c982ba 0x82440445eb8b96)) (q (w 0x203e16282a09013 0xa4a408c2c50545 0x1ae431e4813845a 0x205e1d687ea902b) (w 0x192c40cc6b10ca9 0x206e2d487228c97 0x207639188170e3d 0x207e38985b50e41)))) (q (q (q (w 0x20863b583a10f25 0x208e2d685a90efd 0x209638c85b30e41 0x209e2d885b70efd) (w 0xbd22fcc5f90c11 0x20a616b8609842a 0x1c2a415c47b0e2d 0x1ada416c2b1055e)) (q (w 0x1e6e2d382eb0f36 0x1c72417c4bb0961 0xf1c1fe48318946 0x199c3604833884a) (w 0x1df42d987908d83 0x8d414f4827904e 0x173c3464835857e 0x1c0422c8780906f))) (q (q (w 0xad40cb82948e03 0x57c0b182889073 0x20f60fa82ec9077 0x22a34ac6a50d29) (w 0x1a4202ac04f00aa 0x15642c746918d72 0x163c31182e88d73 0x20fe35886068c47)) (q (w 0x89414f48418d26 0x21160c6833c9087 0x15e2170c24f05c1 0x93c15048478d42) (w 0x1f4c14948498492 0x9623e9c22d05d2 0x16f2425c1e30bf2 0x42f0884d8d52)))))) (q (q (q (q (q (w 0x64c0cc884f82ba 0x214e2ad857690a3 0x1c8242ac41d0aed 0x1ac434948578ab2) (w 0x2106420825a8d27 0xbaa42bc8570e45 0x22fac1df0bea 0x154a2dec5bf0b7a)) (q (w 0x18142bc45bf8ab2 0x1ac42fb460584ba 0x96a42dc61310b3 0x65c395485d845a) (w 0x8b414b472b8e96 0x174e2e9861a90bf 0x1ab230dc1710965 0x11842c546118c22))) (q (q (w 0xe540fc853c90c3 0x219625d857890c7 0x189a31ec7a90c79 0x184c42f45cf8b9e) (w 0x173e2e7868c8c27 0xaa42ce462785da 0xe5429e468d8aae 0x217e27f85988f53)) (q (w 0xfea433c3dd0ad9 0x1672434c7a301ae 0x21b6227886b8aae 0x15b2437c68f0cfd) (w 0x9542b64871849a 0x138a439c59f0b32 0x1ac433d4875832e 0x143a43cc60710ef)))) (q (q (q (w 0x174c14845458a8a 0x1e963d281de90f7 0x184a33dc8590cf5 0x167a2e5c5f70b96) (w 0x12e4256461387c2 0x21f62ac876a90b3 0x1b6243fc3a10931 0x1ca6364872903ea)) (q (w 0x1642432c5a510c9 0x108417f488189da 0x220e20183fd062a 0xff4442c32f0641) (w 0xc5420048878806 0x141e54889884e 0x2236276853a9117 0x1bea338c6a50ce1))) (q (q (w 0xf6c17f46a5856a 0x224605183fc911f 0xd32449c3dd05fd 0x109c17f434d80b6) (w 0xc7420148958842 0x226621c82fe912f 0x99232ac83f0ca9 0x146c253483f844a)) (q (w 0x94c2b744a789d2 0x104c2bb489b8b06 0x128c3ab489d8ab2 0xf5c1e5489f8eaa) (w 0x160c0c684d29143 0x1c961cd87249147 0x5fa452c7f303bd 0x229e132817f830a))))) (q (q (q (q (w 0xbd2454c37d07f1 0x58c11188ab849e 0x213431748ad82c2 0xa4317c2f70002) (w 0x3bc05a80b1005a 0x482014c12f01da 0x126a02fc05f05aa 0xf2a058c3fd07ae)) (q (w 0xeb417f40b58156 0x22be1ea83ca909b 0x8c458c4030802 0x127c1b1849a9167) (w 0x22de2878598916b 0x57245cc2c10545 0xcd424d47e58fca 0xf742cc48bb893a))) (q (q (w 0x1b440fa872687bb 0x160a393c7290a2e 0xdc17f44d189a2 0x1ca61ca8490806f) (w 0x127245ec18d0b05 0x15da45fc1570752 0x15643d6c5a70f5a 0x230e3d7848c9183)) (q (w 0x111c462c8190d75 0x195412d48c78b4e 0x19561e0822d0892 0xd061a083450c5d) (w 0xba21a2c42907f9 0xeda464c5af0576 0xbec24c849b029a 0xda428848cb85fa)))) (q (q (q (w 0x233627684de8a23 0xeee1e183bb0c5d 0xf0e21d843505fd 0x213244cc4331131) (w 0x1a3c32c484d874e 0xd0c27284470cfe 0x93412a829e8cff 0x1074331857884ab)) (q (w 0x6401e46638976 0x100a00cc093011e 0x1f84246403d8636 0xe2c29a468f8892) (w 0x234622b88c2919f 0x193a1c3c3870921 0x169a360c5a70d82 0x118446148d38d76))) (q (q (w 0x235e22a88c291ab 0x169c35786b10d75 0xbda35dc58b0d5f 0x1ab42c646378c6e) (w 0x236e0aa87e891b3 0x1ade35b87ab0915 0x1b0a327c6670c9d 0x169c14b87ab8ba6)) (q (w 0x183e316860e91bb 0x18b62d3825b0d86 0x941fe48df8196 0x4fc46148e187f2) (w 0x239615a829291c7 0x239e470832107f1 0x14ea474c40507f1 0x10a445148eb8716))))))) (q (q (q (q (q (q (w 0x23be214849891db 0x12623dcc7b90f4d 0x169a478c36906ca 0x12ec25647bb8f76) (w 0x18ce31982f691e7 0xbda264c4c90b05 0x6f427d46358c6a 0x23d621488e689f7)) (q (w 0x196a35bc6b70b4d 0x1eac2d3465b8cce 0x23de05e83e68f57 0x14f23d5c7ab0525) (w 0x112247cc1eb0702 0xa82462c5a7118a 0xc1c1ba48fb8586 0x23fe18d83f891fb))) (q (q (w 0x20ca3d3c5b10f4d 0x16cc42a483381ae 0x1c9e171872690ab 0x232a394c5b70e51) (w 0x11d446b48cb88ca 0x1a3e23a868e91af 0x1f32331c5b30cc5 0x171400049018b6a)) (q (w 0x171e2e380008b8b 0x22e0c5c10001 0x17840ae40018b86 0x17862f1815c8b87) (w 0x5722f1c5e502b9 0x17a40ae45e58bce 0x91e301824682bb 0x169a17bc63105ed)))) (q (q (q (w 0x1afc2d345e78d86 0x91e35882468b4f 0x18e22edc6670bb5 0x1aa42f645e98d52) (w 0x17be35485ee8bdb 0x17822e0c6ab0b81 0x1aac17b45e18d56 0x178e34f85e285ef)) (q (w 0x2301c69f0c65 0x1a1c2f240018d0e 0x171632f85c48bcb 0x177a318c65f0c69) (w 0x187c30045df8c3e 0x171e30f85c68c03 0x151230fc3d910e1 0x16bc3e7454586ca))) (q (q (w 0x18d62d688d68c67 0x23f231cc47b0ca9 0x206431f46558686 0x199e08188e48cbf) (w 0x1754343c6a10ae9 0x1aa601082648d3f 0x1f92355c2af05d1 0x6c225fc4bf0982)) (q (w 0x29c45346b180b2 0x16408646bf800a 0x7040d846c38542 0x1c05582a70542) (w 0x21c62ea86208f9f 0xfba46bc7bb0a75 0xdea3fbc5770fee 0x73c28748e58c82))))) (q (q (q (q (w 0xae42e448fd8b3a 0x1644329844a9207 0x194e15a84590206 0xbb2482c2d505e9) (w 0x171c336490790e2 0x24260a6849c8cdb 0x15e2485c4690752 0x592312c2ed0c4a)) (q (w 0xb142cf490d842a 0x235e27688d6921f 0x7ac488c2a905e9 0x2456357858e9227) (w 0x5923fbc0cb0fed 0x246613d89178502 0x1aea48dc87105d1 0x13642c5491d89da))) (q (q (w 0x247e40384470a9e 0x1122490c64306f5 0x248e2c786670a96 0xfba492c2cf0b39) (w 0x155c2a749278196 0x19de31886769253 0x1f92336c66d0949 0xbd227cc4f909ee)) (q (w 0x14d2495c2150582 0x13b429a492d8f76 0x23f647e8598925f 0x248e22c81031245) (w 0x173e17685cf0a79 0xa8235fc0ad0d7d 0x24ce0808931844a 0xbd249ac6950cad)))) (q (q (q (w 0xf2c201493783d6 0x231e1a188c69273 0x1ada189c0110625 0x11bc17f46b78716) (w 0x1724342493b88da 0xf761ed83dc927b 0x4fc174493f90e6 0x250e276858a9283)) (q (w 0x251618083b907f1 0xfe44a3c0a70795 0x87c17a49498802 0xdd24a6c2d91297) (w 0x1002189c3770626 0xd541ba494f81ba 0xb6c0b2495186b2 0x129633584a492a7))) (q (q (w 0x13ea168c2d102c9 0x12ec29a853d06ba 0x19ae180840089f7 0xd561ae835509bd) (w 0x250a1aec5c90cf1 0xb340d849438ab2 0x92c11f4955854e 0xa8a4abc2a70546)) (q (w 0x256e0d689598216 0xfb24aec84d0939 0x2b43e7495f860e 0xa840df86b08f9f) (w 0x13e40ff82e692c3 0x16442c785630ac2 0xb040d382a292c7 0x2574210849a92cb)))))) (q (q (q (q (q (w 0xbec196894892cf 0xbec18b894892d3 0x8941dc855292d7 0x178c2f8819e92db) (w 0x178e3d7848e833f 0x9023d7c5050b31 0xbfa120c2650492 0xbfa211c42d0846)) (q (w 0x230a21bc43f086e 0xf8444d443f880a 0xf6c1b1879692df 0xbec265889a8f2f) (w 0x25ce0c3816492e3 0x167a4bac2b105d1 0x167a4bbc4eb05b2 0x8fa4bcc503059a))) (q (q (w 0x25ee14f82a30152 0x25f617d83371135 0x25fe35e86950a9d 0x8ec13249818946) (w 0x15ba4c2c0df1307 0x5924c3c4d302c2 0x257a4c4c2db05ba 0x1b06360895f8782)) (q (w 0x16724c5c2170a8d 0xe2c497498d839e 0x263e030808a925f 0x248a4c8c5070b35) (w 0x159c4514923856a 0x1e4004499385f6 0x166a4cbc07d132b 0x103c49349998a06)))) (q (q (q (w 0x157c1138550924f 0xfb400a83109337 0x1404439431187de 0x25224cfc2ff133b) (w 0x2ba4d0c2fb062a 0xbdc31d40af8172 0xb5c16981648173 0x18ee17d847085ef)) (q (w 0x7ee0fd81ff0b91 0x1306260816d095d 0x1fba4d1c35f111d 0xb1417a89a58426) (w 0x26a619584ac934f 0xf20cdc19b09c9 0x21ca01ec0ab0146 0x143a439c2fd0a0a))) (q (q (w 0x14cc17649ab85fa 0x1e7c31084910af2 0x1f1435e85d50cca 0x26be1e083ee935b) (w 0xa524d8c3c107d9 0x32c12e49b38ba2 0x267e3f5899e936b 0x180611986010c6d)) (q (w 0x10e43f54245848a 0x26e624f849d136f 0x9724ddc5d30529 0x32c31c49bd8c1e) (w 0x27062838918937f 0x166a4e1c3971131 0x28c07249c58396 0x271e081844881cb))))) (q (q (q (q (w 0xabc334862b05d1 0x272e21584009393 0x13e24e6c0590011 0xba227cc4c3098a) (w 0x7c42e149cf856e 0x119417f49d183da 0xaac17449d388d2 0x7b40f8815c93ab)) (q (w 0x2766231859e93af 0x239618388e512bd 0x24124edc3a30939 0xb5416849dd8426) (w 0x7dc25d862485a3 0x49c04f812a8c4b 0x63c19d8018813f 0x8c20040198126))) (q (q (w 0xb0415f8164831f 0xa8c054829e8677 0x278609b86f493bf 0xad441c86111101) (w 0x25be4b785829073 0x228a4f1c22d0aa1 0x8fa4c3c89b130e 0x75c27049e5849a)) (q (w 0x19cc4378537095e 0x77a4f3c5a5106e 0x65c3d249e98bfa 0x8b412c47a5911a) (w 0x216e42d829493d7 0xbaa4f6c1970ef5 0x10024f7c2af026a 0x27c618e889707aa)))) (q (q (q (w 0x77a4f6c9ed0e85 0x19ec27145cb8b96 0xee42aa467b83be 0x27d60bf824093e7) (w 0x5ce0b9816b109d 0x154a4fbc4a30a9d 0x17bc2e149f9845a 0x2e605c830e93f7)) (q (w 0xa42187c5fd03b9 0x22124fec25903ae 0x221620183fd0046 0x864fa80210481) (w 0x15d2335c4050cd5 0x11041fe49ff8ab2 0x25564aa82a08883 0x280624f84650e49))) (q (q (w 0x167a014c5db0051 0x270c4dc4a038a12 0x20fe0b3883e940b 0x154242cc8590b05) (w 0x1bc3634a078946 0xde2505c7151413 0xe3c29e4a0d860e 0x2846230848c941f)) (q (w 0x233a509c38b06ed 0x21ec2f348cf8b6e 0x17ca50ac2b110f7 0x285e0ce85f38b8a) (w 0x1a3a32fc65f06ed 0x8fc150468f881a 0x286e11f829c9433 0x167c2cd83e10ad9)))))))) (q (q (q (q (q (q (q (w 0x287e0d18164943b 0x1a3a510c24f053d 0xb344bd468f8782 0x184e309856c9447) (w 0x143a018c03101fd 0x166c0d883690a32 0x12a2512c7d10b3a 0xf2a513c4b70a36)) (q (w 0x28a6200832105f6 0x7a2510c2491441 0x15aa0c2c187030a 0xe543b3456b8c26) (w 0x115c3854613871a 0x14242cd4a2b88aa 0x22be4578a28945b 0x198e09e83950cc5))) (q (q (w 0xdd2514c17b0481 0xd0c1bb4a2f8686 0x28ce4b582fe9463 0x11a424e83670255) (w 0xc044908658946b 0x5ec1324921888e 0x28e61e382fe946f 0xbe417e83cb0881)) (q (w 0x28664248a188883 0x22c048836700d1 0x28ee1b4850e80d3 0x11ce17c82fb08e5) (w 0x22ea380ca2b0e01 0x13b438e4a2b88e6 0x166c51d859c947b 0xff447080e29477)))) (q (q (q (w 0x1ec03b8008947f 0xea41d782fe9483 0x1c8c4ec884c9487 0x29162dd85af0e32) (w 0x24ec1b187eb08e1 0xe2c247447187c2 0x292625d8536948f 0x8740b24a4b83ee)) (q (w 0xd407f4a4d842e 0x29462658546949f 0x11c62cd84710b3d 0xee41fc83c10e2d) (w 0xddc31f8819088e 0x1c3438e8a0b0686 0xcd41c085190a26 0xeb43e383b1065a))) (q (q (w 0x167c227839d0e2a 0x65c2fa4a538a0e 0x1c3438e8a0b03ea 0x4dc28c85130b76) (w 0xb5c38886f50e26 0x294c15482cd05ba 0x1b1c1d68719073a 0x144c38e41378762)) (q (w 0x16ec2fa8197073b 0xb3438882a90e32 0x282c16e86f5026a 0xb5c38986c703ea) (w 0x17d6283813708e2 0x27bc31087f50ba9 0x21342cc8567103e 0x1c440fa85f50fd6))))) (q (q (q (q (w 0xb7437a86c7059a 0x4dc23882d70e26 0x146438645f58a0e 0x123a2fac5f513df) (w 0x294e3e2866508ae 0x272622b89c9091d 0xe843e387190b76 0xe0436381350bea)) (q (w 0x1c4438982dd0dea 0x4dc23882d7059a 0x4e44e445f58a0e 0xecc3e387190b76) (w 0x1c4437a87130bea 0x11c416682dd05ae 0x4de2838381026e 0x13562a3851509a9))) (q (q (w 0x17d62b482c90b35 0x146451086b11091 0x238a4e4c5f509fe 0x238e24087c70b76) (w 0x13442c981870a8d 0x16143f5881d0872 0x178a268c4cd0a52 0x151c522813f0702)) (q (w 0xa140c387130dc2 0x22f42c985950502 0x1c643e3844f099a 0x183c4da459589a2) (w 0x1c6c334871702e2 0x145424684230e1a 0x16ec09f85050a32 0x1c4c370870f0a8e)))) (q (q (q (w 0xa041428275030e 0x1c643e3844f099a 0x16543cb840509a2 0x165642684988847) (w 0x18a433284570919 0x1bd42dd813f05d2 0xaa416787130dc2 0x10142ce8281050a)) (q (w 0x108c2bf84810f8e 0xb3c0ac89b88c53 0x151c2cf890f149a 0x226421e83a70a0a) (w 0x108c26686290e32 0xee41fc87168c53 0x12cc2a78301060e 0x19cc349883102e2))) (q (q (w 0x234c38687150e36 0x146428b85150b4e 0x1f1c38c85bb0cd3 0x9d4389870f0b2a) (w 0x22f42ab85670502 0x59421186290a26 0x1f7433446299392 0x144c45e85570502)) (q (w 0x9d438784810f8e 0x16542b388bc8cd3 0x1346334871909a2 0x160a334c3c10aa9) (w 0x1fac2ce47dd8ad2 0x8b44f983e6936b 0x1af441882ff0d2a 0xf9e42f85a30a0a)))))) (q (q (q (q (q (w 0x1bd415781030fa5 0x16ec09f83e71276 0x1c3c4da87c70e32 0x9f413587130dc2) (w 0x1c6c127825104f6 0x1f7426585690992 0x18a438884d102ca 0x2264471871887cf)) (q (w 0x1c4c22784050a0a 0x166c13e86e104f6 0x59213ec569049e 0x9f61f3827d0846) (w 0x1c4c2dd813f1235 0x1b843e387190502 0xaa428284371132 0x5942bf859d0b32))) (q (q (w 0x16721f3c27d07ce 0x9f41f38569049e 0xf9e418871a84fb 0xbfa211c3430895) (w 0x155c48a44378762 0x2524002832089a3 0x13b449646298796 0x65c27047d38b56)) (q (w 0x1fde20987f68fbb 0x1f9242fc05b0225 0x1e52015c02d0056 0xb641187810b66) (w 0x1ede25187b70b4d 0x208e20684130dd5 0x208c378840f0efd 0x1db420e86e88de3)))) (q (q (q (w 0x208e20e86e08dd3 0x134e19b851909a5 0x238e17d82fd076d 0x1ba637886e90ee9) (w 0x1bc61fc833111cd 0x168a496c3d90795 0x26d617e84630a1e 0x1c5a4a2c9450899)) (q (w 0xf0c3ed49c981ba 0x86c48649f385f2 0xe841d98a0a948b 0x295e199803a94ab) (w 0x296636381410e31 0x296e24e84210e49 0x151252ec895093d 0x2ac45045458396))) (q (q (w 0x297e52c87129143 0x1ae2446c5ab1119 0x16ac44046b98b52 0x26be23d89ae9103) (w 0x195251bc0e1146d 0xcd44b4465588fa 0x257e23e895e92d3 0x291a4e7c5a9139d)) (q (w 0x16c45254a478b6e 0x25062dd89409497 0x1b02497c5b7125d 0x16ac41c46c188fa) (w 0x1ee62d887b89073 0x19fa460c5a91181 0x16dc35b467f88fa 0x188e2d786228d6f))))) (q (q (q (q (w 0x249a530c5b1108d 0x11ec4d8447788ee 0x10b621689a0924f 0x291a4d8c4791425) (w 0x16c44a14a1388f2 0x291e2dc87c29287 0x231a35bc4790d6d 0x11fc47248c788fa)) (q (w 0x28562d78a1491cb 0x1e92312c5b90c49 0x16c427d47a58b56 0x298e0e2850e89f7) (w 0x1ae2311c2bb0c45 0x128c2574a6588b2 0x1dac1c686dc94cf 0x29ae133816494d3))) (q (q (w 0x257c38b4a6d84da 0x1c640ab86c694df 0x29ce1c5838f14e3 0x29d63c484bb0f29) (w 0xbf41eb83b70931 0x156c31b4a7785f6 0x1b4c1c7876094f3 0x198432489ae8da7)) (q (w 0x29ee15a86b88c93 0x1e3253ec9af0e2d 0x1dda53fc7830976 0xd0c2724a818ab2) (w 0x2a161ec83fc9507 0xa82543c0050219 0x1ac41504a898146 0x2a2e15f8163106a)))) (q (q (q (w 0x167a4e4c9c90dc1 0x52c37a4a8d8a0e 0x141c2b58990951f 0x2a4e23488949523) (w 0x9860f48261053d 0x1e4a54ac23502c9 0x179430e4a978ab2 0x187648c87208bcb)) (q (w 0x277c151805b0219 0x2a6e25188f29533 0x25ea54ec3e1130d 0x12ec2ba4a9f8346) (w 0xa8c1658a949543 0xcfc2534aa3854e 0xb0c084829c954b 0x2aa60fd8636954f))) (q (q (w 0x22555c3430e39 0xd0c4664aad80f6 0x2ac64188550955f 0x1672559c4590de9) (w 0x223a450c61f1142 0xcbe1fe8403065e 0x25ea447c413135d 0x26ac2b64ab59442)) (q (w 0x94c4d5ca3b143a 0xf9c2a84ab79476 0x2aee06e86e09573 0x2af64d581cb1439) (w 0x2255fc1f90d8d 0x193c4d74ac18146 0x16a435786b89587 0x20c425d84ae8d5f))))))) (q (q (q (q (q (q (w 0x4cc13f86e0958b 0xafc0b282c30dea 0xc1c38a4ac78582 0x2b2e35787209593) (w 0x230a566c51d0e39 0x134445e4acf8b5a 0x2b2c2d68acf080a 0xafc0b282a9158e)) (q (w 0x1c6423087c70582 0xb0c37a82c50e46 0x104c065860489a3 0x2b1e16482a08c0b) (w 0x2b2e3e2864506f5 0x1cc2567c1a313bd 0x1d82568c76302e2 0x1fac24d4ad38686))) (q (q (w 0x1f7443c825895ab 0x21e611684a302e2 0x19da56bc2c5053d 0x60c2638357079e) (w 0x13942aa85510652 0x21e40ee84af0966 0x19cc3f984a3032e 0x181c349860b10de)) (q (w 0x181e0b8822d04b2 0x166c2be81370a8d 0x270448c821505ae 0x1cb40cb87348cef) (w 0x21e606283fc8e5b 0x19a4e0c5b30bc5 0x19e0958125009a 0x1bd256cc5b30f61)))) (q (q (q (w 0x28c43984adb8206 0x5c44f547358e6a 0x7742fc89ea9463 0x179a2fcc71b02e2) (w 0x189c525430f861e 0x7dc175462783ee 0x27e61e089f885d7 0xddc18383430f05)) (q (w 0x6241104a4b86f2 0xbd20c4c08f011a 0x2941fe4221841a 0x2b7e10982f495bb) (w 0x2b862d5838f11ad 0x23a4d9c9b30895 0x18c20e8c1d10396 0xadc4814ae388b6))) (q (q (w 0x2b9602181a09207 0x82e102820b02c9 0x116e22e845b0c6d 0x2b960ee8ae503c1) (w 0x2b8a1c3c419070d 0x130c31b4ae388ba 0x77c007817695cf 0x4c0ba417783ba)) (q (w 0x2ba6084800882eb 0xa82575c5890aa1 0x162429b4aed8212 0x17b40bb4aef8aea) (w 0x21bc27041778b86 0x2bce22a848e95e3 0x127a4ddc9bb0bcd 0x11945214af58746))))) (q (q (q (q (w 0x242c1e1849f0936 0x2be61008a0e95ef 0x2bee2c884db0895 0xbd457ec2d51019) (w 0x202257fc14704f2 0x7a257fcaff04f2 0xe545794b0182ce 0xe5c1e14af38b56)) (q (w 0x2c1612481649607 0x12621c8c3911551 0xf3c2b24aa98e4a 0x170e2f685c28acb) (w 0x17b64ae84330935 0x2c1e3e386e90f59 0x290a1efc3df0255 0x2c2624d849d086a))) (q (q (w 0x160a3d5c22d0f55 0x16c45504b0b8b26 0x12cc19484c6961b 0x642a34b0f895e) (w 0x2c4613d81648033 0x127a43dc19710f5 0x119423487251132 0x127c23488989627)) (q (w 0x15942aa4b15893a 0x4142e245658aa2 0xecc4844b17820e 0x2c660ab89da9213) (w 0x126a58dc4050931 0x65c0bb4b1d8afe 0x13362668164963f 0xa4221bc3ab086d)))) (q (q (q (w 0x93c2cd4b21832e 0x128c2aa4b2384a6 0x1f0e43887c2964b 0x21c6154844f0b39) (w 0x13f249ec93d09f9 0xcfc1bf4b2786ae 0x1ef625d87bc9653 0x128c469887709c9)) (q (w 0x172433c8b0e9657 0x21d61a188748cf3 0x1faa596c8990935 0x54c5844b2f875e) (w 0x11944268b149613 0x65c42d87c89663 0x59417b8ade90b7 0x2cd61e085be9667))) (q (q (w 0x59259bc4550e45 0x154a59cc2c70596 0x18d43914b3b8782 0x25660d48958967b) (w 0x2a8a59fc0c5135d 0x179415e4aa38216 0x1796183861a857b 0x184c368838b0db1)) (q (w 0x1754310883c8c27 0x2d062d5877c907b 0x1b8248ac4551229 0x234437a4b438196) (w 0x1fee0b887fa968b 0x2d1e227886b0aa5 0x277a468c40d11a1 0x2d2611f80070362)))))) (q (q (q (q (q (w 0x2d2e0b883070f6d 0x22f25a6c38b0f61 0xb345464b4f880a 0x95612a823e96a3) (w 0x432475c1f711d5 0x277c0864b5380a6 0xb745464b558546 0x2d5e0308126951b)) (q (w 0x2b1a543c003150d 0x44a5acc165152a 0x74a5adc003000a 0x18c0914b5d8552) (w 0x2d5e16e8b5696bf 0x27e1b6809f10bd 0x217e05d82db0249 0x78a395c72b0f19))) (q (q (w 0x16d43e14b618bf6 0x2bb611d8aec8f87 0x2325b1c4f90a79 0x27c0934b6580ba) (w 0x1d42e085d6813f 0x17060b8871a80eb 0x1e3a2ebc22d0cd1 0x8b44fe4b6788aa)) (q (w 0x2da643a871c93fb 0xdfa5b5c0ab0541 0x6fc0b24b6d80d6 0x2dc60b88a6696df) (w 0x5945b9c2d71521 0x2dde2518a8296eb 0x2de638c85ad0e45 0x1e0c3c58aa10f19)))) (q (q (q (w 0xbdc304816496f7 0x58c1698a3a96fb 0x2afe55f871e96ff 0xbd25c0c5fd03c2) (w 0x16b43c94b8382a2 0x65c3c54b858b6e 0x27843634b878e92 0x2bf613c8afc93c3)) (q (w 0x5925c4c21302c9 0x11845094b8b9256 0x2e3e52282f4971b 0x1b825c8c2c115bd) (w 0x864535413f827e 0x1bd25c9c2f50426 0x1da2099c6e10266 0x1b125cac6e7083a))) (q (q (w 0x2e541c686db083a 0x1e52362c48d091e 0x29a25cac6f3083a 0x29a6248848d08aa) (w 0x29a436284551729 0x1b7c5c686ee8d8b 0x4f609e86e094d3 0x198c3b14b8d8d8e)) (q (w 0x1b9c3b486d10ece 0x1dd4540858e8cc7 0x52c4a546d18eee 0x2dce0b18b72972f) (w 0x27725ccc67714d6 0x23043c949dd8296 0x1d340cb878e9737 0x90401389f4973b))))) (q (q (q (q (w 0x8d454540278d7e 0x1106220850a9517 0x10025cfcb9b0f21 0x1754423431b8636) (w 0x2e661368b98908f 0x26624e2c9c51475 0x12ec423499985ae 0x140c2b589989743)) (q (w 0x2a142b6456b85ae 0xb5c287499990ce 0xdfc49f859d06c2 0x16721b0c3f710ce) (w 0x5924ccc999065e 0x23043904a8584da 0x1c825d1c72304e2 0x2e8e5d1841d04e2))) (q (q (w 0x2cf6390841d1679 0x75455f8a0b0f95 0x4f44ee86c6974b 0x131438f413d8266) (w 0x18c42d1815d0a0e 0x230c195844f06b2 0x6d43e286650922 0x155c2ae82d7027a)) (q (w 0x214c42387ad02ca 0x1754350826704da 0x1c8420e8ba301d2 0x72c111413d84e2) (w 0x18c65b1853a8657 0x283a429c4eb094d 0x218a3ddc1f90f76 0x13b452448638976)))) (q (q (q (w 0x292636e86d70db2 0x2d8e3c58a97140d 0x4f45d1c26f0dc1 0x2e9e28b8714827b) (w 0x7425d4c7b31119 0x746286850b06ca 0x1da2286c2d50c11 0xd32304c6db00de)) (q (w 0x11fc506434d86be 0x28be23e8a2e941b 0x2dca57cc5b915f1 0x58c2b54b738cee) (w 0x2a260528a888ad7 0x21821c3c479070d 0x11d457944798b5a 0x218e2d8886290c3))) (q (q (w 0x29da548c1631521 0x51457b43d587aa 0x1a8e2d986a294ef 0x292a313c5b90c4d) (w 0x16b448a447b88f6 0x11fe23f8b4a922b 0x18c2525c47d1595 0x16e44b146318b52)) (q (w 0xe1e2d9838692c7 0x25f2211c47d0845 0x16e44754335866a 0x23ae2da890688fb) (w 0x245246bc5ab11ad 0x2d8c3c2447588ea 0x7140b249078f22 0x25f60df81b0922b))))))))) (q (q (q (q (q (q (q (q (w 0x2392565c4ed0ef5 0x247a472c76115a6 0x151a48fc8190d26 0x12b40f583810972) (w 0x1bc18387c9141a 0x14f431e8a0c95a7 0x2bce09e87188c7b 0x1c6a57bc8570f59)) (q (w 0x2bdc3904b4b8a36 0x2d8e20986e095ef 0x1c8457b8bab8e2e 0x2eb6579815515ef) (w 0x1f12564cac90e35 0x8943344ac39586 0x19a6270819115ae 0x1c7c38a8a730a75))) (q (q (w 0x1c6c28a8521157e 0x287427586691062 0x55c0ea82c51516 0x2b4c38a46698e3a) (w 0x2b4e3638abf0a2e 0x249c4bf830514f1 0x77c03685c70782 0x1f74275835715a6)) (q (w 0x104c36388311656 0x193c32287170dc2 0x19cc2f385fd0f8a 0x1c740cb85a710de) (w 0x14542908ba480db 0x19a4388806d0e36 0x17f42ea868902ae 0x1a542d3886f0bce)))) (q (q (q (w 0x324063871d0d7a 0x2eb439084131586 0x4f438c81550dc2 0x147438a406d8e2e) (w 0x3262b58a6c818f 0x2452036cbad00da 0xb1450e881104da 0x1c542768acc860b)) (q (w 0x1b1c55f8a0f0a6e 0x9c403645c78e46 0x404112829c80db 0x129c28e834a8cd3) (w 0x2a9e11d8aa694f3 0x2b0e42388c114e9 0xf7e23283df0935 0x2bda559cab30d5d))) (q (q (w 0xf0c24f4acd84de 0x126c21a895c95a7 0x2cae1388acc95ef 0x2b5a3fcc7eb0ff1) (w 0x2af42818915152a 0x12ec58f4bad943a 0x1dec2ae87f3098a 0x15ac58385a7108e)) (q (w 0x1d0c0b286e9036a 0x1672583c77f0efa 0x271258fc49b10ce 0x15ac5d7c4630ada) (w 0x7ac5838b1f02ca 0x2eb412b813d04de 0x1b4133826d05ea 0x2cac13682f71656))))) (q (q (q (q (w 0x2df61368b7c960f 0x2df45834bad84ce 0x9c40368b2b04ce 0x2c1e1c78a0c80db) (w 0x20e23d2c38f0f49 0x148c38648398206 0x1dec47287789657 0x147c386476d8eda)) (q (w 0x2df611d800891cb 0x1d0a5cdcac31735 0x1c8a3a0c741081a 0x1c7c38d87b90ab2) (w 0x27864f087188f73 0x1c0a5d8c06d0e19 0x1ec446a87b30296 0x235609687890ef2))) (q (q (w 0x2ece3c0840d0eed 0x171a3fec2d50ff9 0x25a417f45c78d12 0x22d424f849b08ca) (w 0x15643cc869e976b 0x5c05c469f8f02 0x12ec2e34017895e 0x1c7c38d87210baa)) (q (w 0xf2a5dbc1570b8f 0x1a7c3bf43d587aa 0x2e4c2e3469f8efa 0x1a7a2e3c2f305de) (w 0xbd25c9c13d176e 0x171c5c98bb78676 0x74a2e3c70d04da 0xa7c08c82630882)))) (q (q (q (w 0xbd40ad8aa71172 0x2b1438d41198346 0x29a437344418e3e 0x46420e814b00fe) (w 0x2e6c3308acd0d3e 0xbd409681a304c2 0x202413681650582 0x1fe2e385d504ce)) (q (w 0x14c131818f0101 0xb0429288b9053e 0x98403f81570346 0x1014566880905ea) (w 0x5940d182c11736 0x1c8c2e3826704da 0x9bc2e3851f0e42 0x20637688d480ff))) (q (q (w 0x466277816b0fc9 0x1c42040c14f0101 0x2064491407f80fe 0x1ab42f385d30dea) (w 0x1c8c03f88d30baa 0x12ec35089fe80ff 0x51c04085d502d7 0x1a7c2028bb48103)) (q (w 0x1fc040813d1586 0xbd2040c71f159a 0x1a7c0a7849f11f2 0x5942028b9505aa) (w 0x99c137826d0af2 0x29d42ea86890d42 0x1c8403f80810f26 0x1564380891c80ff)))))) (q (q (q (q (q (w 0x20609e851b0ef6 0x2afc3638ae10e29 0x2040ab818f8e3a 0x1c3403f851b0a42) (w 0x1fc291871f0e46 0x63e0c787228103 0x20e20fcc1f90f49 0x1c4438e86f508b2)) (q (w 0x171e55987228af3 0x1484386818f0e3d 0x5920c7c07f0a36 0x99c040818f1722) (w 0x2254058408184da 0x171a058c3a91486 0x1c8c38886f5056a 0x20603f85230102))) (q (q (w 0x4f4040814f0e31 0xf7c45a8a32831f 0xbd446081c9080a 0x4f4168871902ca) (w 0x2040c7826d04ce 0x1c843918acd00fe 0x5cc12185c680ff 0xc0400487b7007e)) (q (w 0xff41fc88e101be 0x1eb40b28405036a 0x2741dc826704da 0x215c41885510a9e) (w 0x234c349871b0e3a 0x1fc56685130e1a 0x2040a78af28103 0x2042868a6a82e7)))) (q (q (q (w 0x1c8403f817304da 0x29ea040c07f0a2a 0x1464040417388b2 0x22844cc407f80fe) (w 0x142448a8ad704c6 0xc144d58a1d02be 0x324040c2c51516 0x29aa0c7c07f1762)) (q (w 0x153e162826d1522 0x20d22e3c07f031e 0x1a7e1628abd03ca 0x1a8c40a847b0ee9) (w 0x167424885570cc2 0x1db408d86630c26 0x1ba4004807b02b6 0x14c0358acf025a))) (q (q (w 0x46c0a7810c8237 0x2b3c13080530a4a 0x28740b28305122a 0xbcc133826f04da) (w 0x46e2e3807f058a 0x98413188a11109 0x2874182891515ae 0x149434f826704da)) (q (w 0x2af20adc51f058a 0x56c08d82f504ce 0x1fc2e3851f058a 0x1c7208dc5c70a32) (w 0xc16505815b8f96 0xbbc38c8baf163d 0x4f403f82f304ce 0x12bc2ae811888f7))))) (q (q (q (q (w 0x15d420b841f0fba 0x6d43cc8ba10946 0x1de43bf86eb0ef6 0x21dc3a181650efa) (w 0x1af4338879f11a6 0x107c27780b88233 0x1f74479800f082e 0x110455f8ba10f96)) (q (w 0x1c4438e86e11062 0x17f4386871f0e42 0x19c446988770bce 0xdf424c40b98d7a) (w 0x15b41ec846307f2 0x26843f5441790ce 0x149c20b859d092a 0xdbc05c871a883f))) (q (q (w 0x55c38e8ba507d2 0x9b42f385fd0232 0x1b409e826704de 0x2a12036c11b0e1a) (w 0x1b417a826705ae 0x1fc064807f08f6 0x1bd409786c680db 0x3265c480b98dc2)) (q (w 0x1c8408ccba10e35 0x1c845d5871f027b 0x10343be426f84de 0x1d2a220c7910ee6) (w 0x1ffc536447b8e82 0x198e5d087788b8f 0x1a7e2ae855b0fc9 0x6d442387ad098a)))) (q (q (q (w 0x1ec41ac839302ca 0x1c22331c6631186 0x1ca436d814b08ae 0x1994096877f1186) (w 0x99c33146a38f8a 0x1c7c09686a304da 0x198e03f806d0b8e 0x1a8e1808167105d)) (q (w 0x1c64331841d1745 0x155441f84b28cc7 0xff420083b90602 0x198e33187208967) (w 0x115c50987e10845 0x46c38846e78206 0xd0c4a288f28dd3 0x1c74418871515b6))) (q (q (w 0x1af432d86710a4a 0x198c0a786e90f8a 0x9bc28f813d080a 0x171c38d872100da) (w 0x1b638f807f00da 0x8a415980b3048d 0x13941ab893d0aba 0x7bc0f981970fba)) (q (w 0x1c7437086c71062 0x145c505815b0dea 0x53c38685290b0a 0x21dc289815702aa) (w 0x17f4388871b0e42 0x1b403f85e711a6 0x1fc5d68af30236 0x1b6036851900da))))))) (q (q (q (q (q (q (w 0x99c1628abd05e9 0x1c342fd8ba48237 0x146c290813d8e3a 0x63c579815700da) (w 0x11ac16c8b1e82b7 0x7be16b8ade831f 0x9b42908165027a 0x146c0ad811b04ce)) (q (w 0x167a03fc07f00da 0xb6424e82f50a8a 0x148c03f411b88d6 0x1b6036851500da) (w 0x1fe25d87a91491 0x1fc3c48ba90f05 0x4f625184b280ff 0x1e720adc4bb13fd))) (q (q (w 0x17543768b9502d6 0xe2c506416b9736 0x4fe09f871283e7 0x229a0b5c48102d5) (w 0x229a123c23b01be 0x9b606e83fd12da 0x9be3ae87510ab2 0x101413781f71201)) (q (w 0x1a4c2ea870d081a 0x240c31b42b391a6 0x29d426284f70d5e 0x15160fb853d0a76) (w 0x9be206840504dd 0xacc24284890a89 0x1a243868419082a 0x234c349826f0baa)))) (q (q (q (w 0x9b422042b380da 0x234c34982b3152e 0x1ee4202816b0902 0x1d540ad875c84db) (w 0x7ec22d894282b7 0x273c2ac82ed16f6 0x1ab435086210832 0x37409e42b38baa)) (q (w 0xacc3c48bb30f1e 0x1b4240851f02b6 0x1a4c2ea86a1080a 0x4f635e867111a6) (w 0x1a842ac891d16f5 0x147c24287230baa 0xee44c0413d827a 0x147c06e83fd0f16))) (q (q (w 0x4f43c28a970882 0x12043dc840504da 0xac423a413d82d6 0x994056824082b7) (w 0x5fe0bf898282d7 0x9b615182cd16b1 0xace1538ac7143d 0xb3c4ac8aed0011)) (q (w 0x9b40d28b588883 0x116e036871284db 0xa822a2c4eb0b41 0x175448045c796fa) (w 0x24ec5ab45fb83ee 0x1b42fd87128cc7 0x254c09245fb8e1a 0xcc01a893b16ae))))) (q (q (q (q (w 0x1ef42448ba08dd3 0x116c0fb85fb0e36 0x136427d445b8e1a 0x113422484830a6a) (w 0x136620c84150976 0x10342fdc3fd0e2d 0x116c38f46eb880a 0xe2c22b89c088b7)) (q (w 0x1bb637d85250e9e 0x1d7c37f84571425 0xb3c48d86ec8dff 0x1b40d482a30552) (w 0x20bc0b382408ddb 0x2aec20083010e36 0x1014206841d0e2e 0x1af433880070232))) (q (q (w 0x116c09e86ed0e83 0x1bfe29286fe8ddb 0xee418084d911e5 0x272437f83fd0802) (w 0x2e84202840d083a 0x1984344865b0ce2 0x13662ea87c50d7a 0xe2c37fc5250ec5)) (q (w 0x136438184571382 0x1d0408085850216 0x1366376845b027a 0x1bb620689850ea1) (w 0x5e43768b4d0221 0x754004823b0566 0x171c15482e88223 0x1b42ea86210222)))) (q (q (q (w 0x1004351816a8223 0x1c5c00480df0dd6 0x19c45d08405081a 0x44438d82b38d7a) (w 0x44626c845b027a 0x1dba351c6eb1741 0x10fc1fe468f8d1e 0x1a8c38184570d1e)) (q (w 0x2ac05181010212 0x10fe08884d90012 0x28c3758b4d0dfd 0xacc08880090156) (w 0x44622d84d9087e 0xace38981390de9 0x10345d0443f8882 0x19ac5d044418e2e))) (q (q (w 0x12ec12081670962 0x592120c6bd0ce2 0x100426cc42f0cc6 0x59c0bc84b10602) (w 0xacc2408a5f025a 0x9020bcc13f01ba 0x4fc21f844101ba 0xb3c2e342418e36)) (q (w 0x5e40b586ea887f 0x19c422082691742 0x4fc06a84bb0d7a 0xacc21f871b00da) (w 0x4f40368241000e 0x12c206ac11108b6 0x14f418081eb1602 0x2e8420284890802)))))) (q (q (q (q (q (w 0x1a24338844101ba 0x4fc25d85d50d7a 0x16602980590e36 0x46209ecae90565) (w 0x2405180ab0dd6 0x116c03680d500b2 0xab425f40598222 0x18844a089d5108e)) (q (w 0x16438f40d58baa 0x101443c40598e42 0x13c1f281288223 0x1b045d3404f8ada) (w 0x1c6c38b840d0233 0x20c20bcc0590253 0x1b8406e84b30a26 0x19c434a8405083a))) (q (q (w 0x1c6c02c86bd1186 0xf9655d84b28483 0xa8c2ce8161009d 0x2cdc37a82cf04da) (w 0x5e4120844f08ae 0x1d4446886fa809f 0xf141ad86008483 0xadc48f86bb0aa2)) (q (w 0x234c3688bb31502 0x175435686bd0d2a 0x107413786e484db 0x1dc4251826c84df) (w 0x103420a84190ede 0x120438088c30bc6 0x904004823b12aa 0x22120c28b04ae)))) (q (q (q (w 0x9bc31a4441848e 0x1574300426f8eba 0x2544bf8555064a 0x2425183c107da) (w 0x114c5b387770f12 0x230c56c863508a2 0x1af434a87c50c9e 0x128c13685e288af)) (q (w 0x2ecc3b7877108aa 0x115c20684150832 0x1204036825704de 0x2c92136c6bd0d2a) (w 0x10fc136426f8782 0x1b4220828b0482 0x146402c8513009e 0x2cfc4fa404f80b2))) (q (q (w 0x9b64af87148483 0x1f1432780070481 0x10fe0278717081a 0x1c4c37080d50e21) (w 0x230c229845101ba 0x1c6c036800713ea 0x107455d89f481ab 0x13c003843f01aa)) (q (w 0x11064578886887f 0x10fe21f851900b1 0x15544bf83250489 0x1f1432783c1124e) (w 0x221a122c6bd0d2a 0x115e06f86bf0a2e 0x114422982450e2e 0x198412b848d0922))))) (q (q (q (q (w 0x1d1c25180950baa 0x11ea122c0590e8a 0x914202841d07ca 0x1af434a86710902) (w 0x1d143a384a30012 0x1c5c28b826c848b 0x9b602c87c50c9e 0xc4408383470899)) (q (w 0xc9440585e90b7a 0x2544d78927002a 0x9b400483c10f06 0x1f1432d864f0e2e) (w 0x1144248843f048a 0x1754330848d08a6 0x115c0044095809e 0x25602c843f012a))) (q (q (w 0x2aec20080270dd5 0x1014206841d0e2e 0x164289804f012a 0xcf2013c0590a32) (w 0xff201bc4cf006e 0x145c220404f9582 0x2d12122c9c9012b 0x9b601380090216)) (q (w 0x9c13681091689 0x164122871684db 0xc46136841d081a 0xc4405180ab0bf5) (w 0x9b42068405004e 0x1c5c28c824084db 0x9b43e2864f00b2 0x16428c80d48483)))) (q (q (q (w 0x90413680270226 0x1c5c20e824481ab 0x35602c80d5081a 0x28c0548519114d) (w 0x9e02c802701aa 0x1c5206ac51913e9 0x56a120c71d0846 0x1c4c391871110ae)) (q (w 0x4fc06e809482b7 0x9a413984d8812b 0x2dc06e86e901fe 0x5e404a824702b6) (w 0x1b409f8a5f0566 0x9c09680590902 0x56e05488a6812b 0x4f6159810b0279))) (q (q (w 0x56c09f80dd01aa 0x25409f812901ba 0x9e013805900da 0x9a04acb770e9d) (w 0x46a013c0590a32 0x2afc3d040d5829e 0x1c7c38e870d0e46 0x21f4503411b8b4a)) (q (w 0x141e588968253 0x20ac07087f513e2 0x5e600288b282b7 0x173a122c5790e45) (w 0x53c2bc426d8976 0x9b2188c70d0f8e 0x2b6c42d426d8b4a 0x1c3438e8711157e)))))))) (q (q (q (q (q (q (q (w 0x1f8c312871287cb 0x1274154812d07ca 0x1c7c3e387eb0b3a 0x1fac24c43e58e1a) (w 0x13b4313443f8f8e 0x14944fa44578e26 0x220c2848a8488b7 0x99c20b86bf0b32)) (q (w 0x37c44487eb0a4a 0x11ee3e3882b0fea 0x1fe4275812d0c4d 0x8dc1fe8421127e) (w 0x149438688a70d7e 0x22243f5871b02b6 0x1c843e387f501be 0x222451c8882846f))) (q (q (w 0x11ec11b87128963 0xe5c477882b0e3e 0x37c44487eb0962 0x56c3e387f50012) (w 0xee447442379056 0x23cc4fb85730602 0x1acc33786910f3e 0x12ec25185a50d5a)) (q (w 0x5fc188845688f7 0x4b438d815b0e1a 0x12c41cb849d0a4a 0x1c8c3e387f501be) (w 0x91222bc71f1056 0x1c7c292870d02fe 0x12c438e845708d2 0x37c0ad87f50f8e)))) (q (q (q (w 0x56c00482371056 0x1c842148986848b 0x222425882fd048a 0x8dc3fa800901be) (w 0x8de415815b0f8e 0x8dc122c51d0fe9 0x115e23d8942846f 0x115a23dc3b913ed)) (q (w 0x219c1f244578ab2 0x2fc0ac881104ce 0x1fd439284050e42 0x6bc1b0806b0f8e) (w 0x204133810f08b6 0x18943898b19029e 0x14241b5849d025a 0x109c44a893f0e4a))) (q (q (w 0x56c202842b0842 0x1c7c38d8237000e 0x20ac3fa85250e1a 0x22da040c7210f8e) (w 0x99c20f841705ae 0x9b205fc7c70a4a 0xe5c05f87130d92 0x126409683810746)) (q (w 0x1c7c38d80810fce 0x1f1c41587f50a4a 0x109c4d040818e42 0x2fc3f58080817f) (w 0x2063e3882b0fea 0x18943898b190235 0x149424e870d025a 0x1f1c20284210e4a))))) (q (q (q (q (w 0x1c7c3fa871b1056 0xfe208dc0810e42 0x1fd41be855908f6 0xe0429a86890d22) (w 0x12ec3e385a50932 0x1c84415811b09da 0x1c7c04087230e36 0x113c22b411b8e3a)) (q (w 0x1c84040811b0e46 0x1c7438f871b1056 0x264c392843e8103 0x22a4477411b8f8e) (w 0x46c4c383e107b2 0x2fc040842911da 0x14743e3882b0fea 0x65c38840818fea))) (q (q (w 0x56e19a83b68237 0x14843fa85170101 0x55c38940818fea 0x206040870e835f) (w 0x1c3211bc5170fe9 0x1a9c4f3826d8a4a 0x13b42ac87f50f4e 0x1c6c251871f0976)) (q (w 0x1f1c11b85211636 0xd8638e87210fea 0x14d4345879f0ae9 0x1484276871b0976) (w 0xd841c083a10e3e 0x1fd43e385a50e3a 0x1c8c12287210ab2 0xd8629087f4848b)))) (q (q (q (w 0x22a21f2c9eb0e21 0xcd41b088a307b2 0x1f1c41584290e4a 0x10a4477887f0fea) (w 0x1fd441587c7048a 0x12bc0b8826c848b 0x219425d86a10cde 0x1c6c25185170e3e)) (q (w 0x1fd424c84050a42 0x1c8438e87c70102 0xd8641587c711de 0xdf447e83d907f1) (w 0xe841cb8725112a 0x9143fa882b06c2 0x9163fa851d0f8e 0x6ba1b0cb430e2d))) (q (q (w 0x115c38d41af83ee 0x1c7411b871f0a42 0x1fac3918721089e 0x91441587f5017e) (w 0x2fe3fa851d0f8e 0x1c3211bc3150fd5 0x2a7445143978356 0x7840d78abe882f)) (q (w 0x1c7c04087c702e2 0xa7c3e789cc835f 0xc4417883fd0542 0x96438980c5044a) (w 0xdfc18e8a4704ba 0x17f430781af00d6 0xbfc35a835f0c56 0x155c1f081710b16)))))) (q (q (q (q (q (w 0x228c38d870d09da 0x145c29085250e3e 0x1fd422785a50e3a 0x10a424f812d0102) (w 0x1fac39180bf1056 0x1fd428e87c7048a 0x2fc21487f51342 0x228a040c82b0f8e)) (q (w 0x1c941eb83e111fe 0x10a404083a10736 0x91441587f5017e 0x1bc0fc40818f8e) (w 0x6be18c83fa817f 0xaa0fcc2bb1101 0xae07680ef0166 0x23b2059c9d30935))) (q (q (w 0x10a41eb83e111fe 0x3be19683f881db 0x91617a883b05c1 0x1e4a170c0810ba9) (w 0x1002188c5b10b52 0x1c32011c023003e 0x16ac3c8431d9416 0x231c38e43a18b52)) (q (w 0x4ec37043e18e2a 0xfee5c687188277 0x26ca20fc9131101 0xd0c0408103056a) (w 0x107e20f888c887f 0x115e040817116c1 0x2c5222dca3d0e3d 0xc443ca447b829e)))) (q (q (q (w 0x12be565877c8623 0x127a258c4ed10e9 0x54c24f44b3875e 0x16d43b444d9875e) (w 0xacc38c45098e9e 0x2dc06b80fe8567 0x15e617c863a8ae7 0x162e38a838b0e3d)) (q (w 0x19fa2d2c1f705cd 0x16c43b345cf832e 0x16c43c545d58ed2 0x16c438f45fb8f1a) (w 0x16cc3bd46018e42 0xa2c38681970e56 0x12ce0ab84b28c4b 0x189e3c385b10f09))) (q (q (w 0x18d6096822107f5 0x88231dcadb0525 0x4c437a46638296 0x151a337c7130dc2) (w 0xc4233fc4d5031a 0x5c436543118742 0x2b7451f43a18daa 0x10041dc89208d17)) (q (w 0x127a347c08107fa 0x2abc38f46918856 0x1e02351c7230e3a 0xf6c47344af895e) (w 0x2d043c046a787ae 0x4d436346b3970a 0x20ec51d41358dea 0x1b0c56b46b5858a))))) (q (q (q (q (w 0x20446246bf858a 0xd0c32f84468d87 0x1a9c314465f8102 0x184433346a791ce) (w 0x2a4c4b5417382e6 0x2041f6461193a6 0x1246040849087db 0x112a246c0810919)) (q (w 0x204224444b8102 0x111e04084468893 0x122a247c081091d 0x2041f8448b8102) (w 0xfce04083f287e3 0x11321f7c08107dd 0x2041bb444d8102 0xde6040837886ef))) (q (q (w 0xdea1bac08106e9 0x204461437b8102 0x1b2604087288ccf 0x18b2368c0811181) (w 0x20446f462d8102 0x1ba604087ac8dcb 0x1af22f3c0810bcd 0x20446946bd8102)) (q (w 0x1bb604087c48dd7 0xc4a2d3c0810b4d 0x2043fb43138102 0x1c0604088dc8dff) (w 0x194a394c0811245 0x2044a846538102 0x1db604087b08e83 0x271a3b7c0811429)))) (q (q (q (w 0x2043e947758102 0x1e0604087b68eef 0x178a3cec08112fd 0x20439a45e38102) (w 0x1aee04086ba8e6b 0x26ca357c0810d5d 0x20447547a18102 0x1e9e0408ae08f4b)) (q (w 0x27023d4c08115b1 0x20457d47ad8102 0x1ede040887a8f63 0x1e6a3dcc08111ad) (w 0x204529479b8102 0xc3e040830e8f8b 0x1fea3e3c0811235 0x2044dd47cb8102))) (q (q (w 0x1f0e04087c28fa7 0x2e823d5c0810f55 0x2045cf47e18102 0x1fd6040891c8fc7) (w 0x28423ddc0810f75 0x20436247f78102 0x1fe604088468d8b 0x9a036c08100d9)) (q (w 0x20441e40278102 0x16604080588ff7 0x26b2404c0811699 0x2043de48158102) (w 0x1ef632d86ec8103 0x1c3a415c64f07e1 0x85c18e436186c2 0x1c8c2d78712863b))))))) (q (q (q (q (q (q (w 0x61c2888546906b 0x26f4328483982be 0x2b2438783f302e2 0xf041f946518e36) (w 0x1c5c1e08650907b 0x20fe28b86a68ca3 0x16541ec85410b05 0x145c47a86a711de)) (q (w 0x10a433b89710a2a 0x145428b86508a83 0x1504138870d06c2 0x1c7a2a0c51902aa) (w 0x211e39186518b56 0x216e162827b12f5 0xa0442d827b143d 0x5e600f817890cb))) (q (q (w 0x48a43cc1a303a5 0x3b4392487b80ba 0xbac59540ed8736 0xb2c030887890fb) (w 0x13262b384c890f3 0x220e07f87970125 0x258a043c0870255 0x179c170862b0d5a)) (q (w 0x2d92442c5af0562 0x201c375407980f2 0x48c07d8092912f 0x65c38048a180c6) (w 0x22be54c84a69153 0xa9a354c6a9114d 0xdda11dc23b0146 0x19044af48b38686)))) (q (q (q (w 0x14741a64641941a 0xf04361434d86fe 0x22de1e0844c8d87 0x22e638985b90e3d) (w 0x22e2460c27d0e41 0x24d43ba48c38a2e 0x1ac59448c593f2 0x1d3c2dd876091a3)) (q (w 0xf744ae47619186 0x1f7c44c881e87bb 0x119c2bf87ae91a7 0x1f7c40f883511a6) (w 0x16e43b347af9172 0x126a469c8c30e9e 0x160a46ac46b029a 0x1f6c56a48d78de2))) (q (q (w 0xf2631483c891bb 0x159c2c146298ace 0x151c28c831c91bf 0x23043f585070996) (w 0x22e44618835092e 0x237a18ec81f0ae2 0xbfc0af84c909a6 0xeb41d385711182)) (q (w 0xc7424c8a550e1a 0x22e440f87af106a 0x127c40e849a863b 0x1ebc41a8585063a) (w 0xc763ef88b90a52 0x173a1d3cb0b0a8d 0x1c5c38884a30782 0x9dc3478a230e36))))) (q (q (q (q (w 0x81c0ac870d01ea 0x113c2358217037e 0x1f6c2ca83a70a2a 0x1ebc17d84cb075a) (w 0x58c40f87df063a 0x3d61a188b9106a 0x1ebc3f581370931 0x3d445c88350fbe)) (q (w 0x20d413e88b9073a 0x166207ac8b9103e 0x1ebc41a85950ace 0x234c46185090ec2) (w 0x1d8424c853f01ea 0x81e3d780f511a6 0xc7607a851911a5 0x59439f81bf1445))) (q (q (w 0x160c0c385690c0e 0x16d4398831d0e1a 0x125c1d3874f0b72 0x144c3b287eb0996) (w 0x1d8446e8509040e 0x1d8c41a88d30f5e 0x56218ec8c301ea 0x9ac0b28277042e)) (q (w 0xe9c235831d04ea 0x1fac26588dd092e 0x230c28482070ec2 0x20d43d780f511a6) (w 0x3d607a88d30a2a 0x11220acc2e10f99 0x1a5435e42078782 0x564389431d8aa2)))) (q (q (q (w 0x14f41708688874f 0x1bb4327888e875b 0x134e1668a028993 0x562284c0f50dd9) (w 0x2d1c1f0453d83ee 0x1c5c37583c10d26 0x17ac375453f81ea 0x289a2dac3c10b2b)) (q (w 0xb0c33145cf8602 0x181e32185a68bd7 0x2202331c2a90d5d 0x11a45af468f912e) (w 0x27cc4e98af68ec3 0x1f3600f80fe8f5f 0xeae03183ab0125 0x48a3efc5190105))) (q (q (w 0xf8c061481d816e 0x1c7c373871c8187 0x1bd438a87110e32 0x1b9e43785a687c7) (w 0x13b42d582e111b1 0x20d6056823e903f 0x13621cac395091d 0x2c243f584d98876)) (q (w 0x14f62dc853c9173 0x230e55a81c51439 0x1c92469c1bf1569 0x236624c859d0ace) (w 0x1536541854d0899 0x237e080893104bd 0x23a60b185691475 0x138a475c3610c59)))))) (q (q (q (q (q (w 0x23d62d3886f0686 0x1a823d7c1490f5d 0x1bc45948f985c2 0x240e49589189203) (w 0x1ac615086b1053d 0x1c82489c4370a8d 0xd0c226481b9036 0x246e38a871d0782)) (q (w 0x1aba48ec8970b21 0x181c32a491f8576 0xe241c286368cab 0xbd40c38b6e870b) (w 0x103c32484908713 0x16b423085e28c93 0x1fac24a833c9243 0x20ac3764923892e))) (q (q (w 0xad4357482b860e 0x2476158891c924f 0x1a9a35dc5590d75 0x562498c8ef0852) (w 0x14c153494183d6 0x1baa0c2c1a9030a 0x1b9c27241a981ea 0xe9e07a83a68dcf)) (q (w 0x14460e785970a21 0x7722cbc22d0e01 0x16ac37641dd83ee 0x250e0a28a4e8e03) (w 0x12721dac8cb0769 0x2d4a4a2c46b0292 0x42409049518152 0x10d421d899e92a7)))) (q (q (q (w 0x21e0448086886b 0x1c62044c4a30639 0x2ae218ec71f0b6e 0x1b1a4aac1a90d26) (w 0x1c624aec71f141e 0x24bc391413f827e 0x24be38e87150e3e 0x2cb2446c1f71119)) (q (w 0x257e4e9890b029a 0x1c7c391845b0a6d 0x258e50287e68a6f 0x1c12269c46709a5) (w 0x6b44574705940e 0x25b60d281d2915f 0x1c621a4c349094d 0x42c43d4971966e))) (q (q (w 0x25fe09682b314be 0x184e30986d30ef9 0x22e096808b14bd 0x199a369c9710bc5) (w 0x1fc4834981881e 0x169c35e88370d2a 0x18942d9874280ff 0x291c38f46258e56)) (q (w 0xe3c1bc472b8c56 0x261629287149307 0x261e300827100d9 0x15a45bf499984e2) (w 0x206c036456982ca 0x26b6016806c9343 0x266638a85171331 0x2a224d9c5a90ed1))))) (q (q (q (q (w 0x229a11dc23b0382 0xf7c39240e581ca 0x4b4337808b162a 0x179c39587129377) (w 0x6c00f89bb137b 0x179a00dc51701ea 0x26ec38985170e56 0x994354801d01ea)) (q (w 0x148413b80e50036 0xa7c0df81c30e2a 0x6e38689990542 0x1d5c3aa826f0ea1) (w 0x1e2c1378784803f 0x1d5c044875481cb 0x58c511408981ea 0x996531850f0387))) (q (q (w 0x1b5a246c40d0919 0x7dc0fa878b1226 0x1b5e09a87128d53 0x1fda2a0c54101e9) (w 0x14123472b8b5a 0x1d462d78974848f 0x3d2175c5b905d5 0x16dc1ca47f79232)) (q (w 0x1d860a68760872b 0x5fa013c5b3004d 0x324337417f800a 0x10fe22c843e8193) (w 0x20e244ec5a91139 0x2b41fe418d831a 0x234e0e388d29073 0x142a21ac43d0869)))) (q (q (q (w 0x16ac3fa426584ca 0x2062d880808a17 0x21f201bc2fb006d 0x51445045b98b72) (w 0xed617d83b48feb 0x63a2ddc5bb1029 0xb34461418f829e 0x21f64ad88ae902b)) (q (w 0x2bba354c1eb0d51 0x15ec31448a18b62 0xae097802a8c53 0xc4203fc5b300fd) (w 0x15c4013412f8fee 0x1f862d887e0804f 0x1aea3fbc0a51071 0x16bc48e46bb8b52))) (q (q (w 0x20262db88088b5f 0xed201bc3b1006d 0x58c40a43b585fa 0x1fe2b8807e902b) (w 0x181241cc30107e5 0xe22302c1710976 0x126a457c279028e 0x2e644d648c3829e)) (q (w 0x151a489c06d104e 0x153414b491d899e 0x18fc2e9881910ee 0x1bc0cb83770c8e) (w 0x2254537454d8686 0x19f424c864d080a 0x20c42a68a830702 0x65c26b881b10e6)))))))))) (q (q (q (q (q (q (w 0x244c08185190e1a 0x14544cc871b00da 0x15342a787108a9b 0x29c41ce806d1036) (w 0x244c0a786f50902 0x151c2678b74873b 0xbcc24b82670fd6 0x244c1ce806d1036)) (q (w 0xe742838a84873b 0x261c036881b04ce 0x1b742d486da84cf 0x1c6c564882e873b) (w 0x125e38b87210e3e 0x660e681cf0031 0x20a42868a2b0cfd 0x73610a82f5039e))) (q (q (w 0x133e3a585a90e99 0x29b413388291341 0x153659a872084cf 0x1dd22a7c56b02c9) (w 0x1bac1e0844f1032 0x1c242d887068c7f 0x1d242d8874a8c8f 0x1b413386008cfb)) (q (w 0x1c2c2d5870680db 0x1b6138806c84cf 0x9c609681250cdd 0x19fe3708b3d0e31) (w 0x44c087804d0255 0x1b6e0a387fc821f 0x44a2ccc98d0b31 0x15c1a7411380a6)))) (q (q (q (w 0x4b409382b2869f 0x1dfc3cc85748e0f 0x1c82384c8270efa 0x23e4385c71b1542) (w 0x1c7c10086c68e97 0x15ca3bec7130403 0x1b4c38c477f8f46 0x1be415d874c8da7)) (q (w 0x43c09246f9905a 0x1e6618383ec821f 0xfe21a6c9510699 0x9e41fd4237846e) (w 0x1d641c5874e905b 0xfb656483ec90e7 0xa4402381b7033d 0xabc31d42938526))) (q (q (w 0x238402748f98dea 0xb14167866e809f 0x1464485850e9227 0x4fc337846b0b3e) (w 0x4b4489851f0442 0x155c142874a92a3 0x1464291871f1476 0x3d415982cf0a3e)) (q (w 0x1fbc0af89511172 0x1fe24a8c15f12a2 0x117424281fb15ce 0x201c310888105ce) (w 0x6a417085630ac2 0x1c4c07a871d103e 0x1c8428c851f0e3e 0xaa42b0c723050a))))) (q (q (q (q (w 0x158e13f871912a2 0x1ec09e81e70545 0x1ee20f3c27f0e32 0x1c4c391856105ca) (w 0x2441c085190e3e 0x158c28f871d03ce 0x9fc01989510e32 0x7e20f3c12d0416)) (q (w 0x1c7422786f5112e 0x147c5848a770e3e 0x3d44a887230a32 0x79e0f3827f0e26) (w 0x158638e8857103d 0x11945218a5d11d5 0x28438782710ec2 0x1c15085c7044a))) (q (q (w 0x884337810901ea 0x23d2050c005025a 0xbd409f42718322 0x15862b0872288cb) (w 0xa0428c851f0e3e 0xaa415f82c102ca 0x21dc4188aae8ac7 0x1c5438d871d0dd6)) (q (w 0x146429285230e3e 0x1d862ac881e8b8f 0x1c5c1b084131055 0x3d428f85c6912f) (w 0x158e48987230ac6 0x171e58a83af12bd 0x97438f80eb0fc1 0x5ec048870f0766)))) (q (q (q (w 0x1ec0968167003a 0x116c47a8714803b 0x7a428c85250322 0x206c35e85cd003a) (w 0x2403d85c70e42 0x1c74370812d0142 0x1c8c2b189590e36 0x2863f08720803b)) (q (w 0x158c096801d08c9 0x1ba420288d4803b 0x24942e385570e42 0x88407a813f08d6) (w 0x148c2b1812d003a 0x171c050871a803b 0x1c3c31680eb0a46 0x1c7c3708225046a))) (q (q (w 0x83409f80f50422 0x286096801d0416 0x7405081e5053d 0x19ba00ec51f0ac6) (w 0x4b42b1801d0442 0x83413f8bb6803b 0x1a3c28c871e8143 0x147c38e82bb08b2)) (q (w 0x79445c872283cb 0x1bd4050871301ea 0x4b400e80a10566 0x740b081e683cb) (w 0x1c7447a898482c3 0x116c124829f0322 0x1c8c09680a101ea 0x7940b08b390a3e)))))) (q (q (q (w 0x742050c519003a 0x74c5678519155a 0x82c0b281a300c2 0x147c09689590142) (w 0x2860f281611672 0x28ea0e8c0b712a5 0x146428f816304a6 0xbc4c741d39672)) (q (w 0x2b3c004807b80f6 0x25640e9820b02ca 0x5840f28b390142 0x1b8200ec12d003a) (w 0xecc1da40a1912e 0x22ec44941619486 0x5820e9c46b11aa 0x242c52e88950746))) (w 0x2c3 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(11,59485062437019035034756677438475403335),(12,596749970051835241733584781457),(13,5050849886472493506748261000912974),(14,102816082436129),(15,111834272426525269655289906),(16,69520097640890996886749327),(17,118761685377159),(19,1035928528602734689),(20,1062179152878923515043709591562),(21,5679292591859628260814357327429649),(22,138555109933185),(24,65289410570967669760229511),(27,72845750544066088493457553),(30,1040449725315375251),(39,972895731106144394),(42,6494024117452704669832),(44,74962256289190918019350625),(47,58337054090517623562469515),(51,544755279439118145865691332752),(52,435806883542358030672054009992),(54,1581239),(58,2877773149089082458118),(60,62871780292669494613074056),(61,435807790716356108556700885127),(63,5111761502069724527681245322559536),(64,544997684231667760),(67,66498631664601462463430801),(68,8634112159971266789426),(69,67706930240855147390500897),(74,109415387598432267886133290),(79,4787193422950786419182440184782988),(80,64684246648843011349078095),(87,64383048328715367900954771),(88,8302003221998886633617),(89,1013428676837245085),(90,14228807835),(92,85772108693537),(95,37783101309046414865981457),(97,995394484165582994),(99,1925198),(100,6641625096038930120737),(106,1139539363686260893),(114,111834493805477343403892786),(118,75264487721597473333584079),(119,972895731106586825),(122,1572993),(135,66497856892333821558685842),(136,118211593576471),(137,102264984453263),(140,1085437885853401175),(141,102261762416683),(148,916151798998420677817390448690),(151,138554572636289),(153,85772108308513),(154,85771571175457),(155,139104395862189),(157,83567246057489),(158,7084391982655930638369),(159,123158188458017),(172,70373106647072),(173,76171514195249168723312784),(174,222104838832168),(176,1013428124397052049),(181,950361788238839958),(185,563016477834625053),(186,10847144907794660253719),(187,6125540256393235927987932551790632),(188,14429577351),(191,8486344547653704138899),(194,842270998598590603),(196,4868293345967603203088656224075916),(198,9298244509317503516841),(199,9335169517712632610973),(205,13355924648406880313355),(207,32038452888361113923944458),(212,3408064),(215,7969961829224621981831),(225,1139513522277163178),(230,74962293160174815156740256),(232,56826413324833400894414988),(233,76473598008643490063556753),(238,11142342363015744405542),(242,842269348055883809),(247,1139516820207960209),(249,100949475365906288218857486),(252,114852565058373786924490781),(253,1842034374364004401),(256,131951059542065),(259,190221686333466),(261,98967926202513),(272,869298093920878737),(283,76472860120872743933198543),(285,842273747243294867),(288,1558374127755821082),(290,5111781296717240300404234865836184),(291,8486470650642897944723),(298,9039746869315570581650),(304,56826413428426639160983694),(306,8855504637148823773366),(307,1135039057962737692),(310,1695790),(311,1666390692912095282),(312,770185912273166415),(318,139104932995244),(329,6368939076971017257972522568499240),(345,123158188490785),(350,37478951172067865624117276),(360,106115557032093),(368,3383424),(373,11806425149670160719904),(379,139101174472872),(386,747786513489713465411993206831),(391,576487143736950822),(392,138555110064257),(393,827042477460455760500823244872),(397,1040450275608486038),(398,16107962497),(405,8855504605810728960144),(407,995413729243398294),(410,138555176919241),(413,106115557187752),(416,3099408829990284967942),(418,1121520016703504534),(420,1062978718434410635),(422,66800826311596911606595739),(423,128656686538895),(426,1630361895557636173),(430,198465338834984),(432,117659959230487),(442,1504246261309063238),(443,1504246261309063182),(444,1504246261309030414),(445,1504245711217672206),(450,1837530776011939919),(451,12987052816778052313120),(452,869298094256513184),(456,279803768429039432424491483185),(458,12987016787981905428497),(459,129205167022126),(462,1135043455203942416),(464,8486322008206566809616),(467,12885295136),(469,72845344589573134576918664),(470,576522881690370096),(477,3210107309380807507974),(481,123709622419609),(484,8486475167988299972808),(490,8855450581309045489808),(494,76473450484242045187334304),(495,8301994203254759858316),(496,1053955571093045330),(497,72544183262023825264705568),(498,170436785004582),(499,15705358435),(502,12618608887587232473170),(503,1540279456911474710),(504,1540279456911376406),(505,1540278906820018198),(509,123155504037921),(523,76171514195260714602135752),(527,7708226831593123118503808989888592),(529,1558304301116940314),(534,136903627759817),(538,1139539913442271385),(539,132505379938449),(543,4612167947022185611293),(544,8486470661086043586694),(547,190221686292554),(548,190221686292506),(549,190221686226970),(550,190221015138330),(555,4722830383870988599310),(557,131957099831405),(568,1139540462124204220),(569,138553297805468),(570,68727262158908),(571,12618009843415447429145),(572,14020088509751603503133),(573,1121520016233603229),(574,111225344855148633803726895),(575,38689574294818503111663663),(581,12987084341976316444752),(582,106390195037559124419862560),(583,12987084341976316379168),(584,12987084341976047943712),(587,108208011521560239842902054),(594,222108463186019),(595,129758144315562),(599,9298240005718076661856),(600,109412398870107954765848623),(601,1013428676904624273),(607,36573880323514957748928556),(608,13208413748962376736809),(612,576527278595579926),(614,1121528814004240556),(615,1135043458022514746),(616,123158255870139),(617,1139534414541709485),(618,74962293209714411527602344),(620,123708548259985),(636,37783396483989687744757812),(637,61147003124512628533347499552801423432),(644,3506368),(645,563013732679901276),(646,1085473624679514269),(648,130307833176253),(667,111230473644551595707138096),(670,62126769430560),(671,76473192130735374211711026),(672,1121528813467213953),(674,1139544860908814445),(678,1666468209958248498),(679,9335169523210190749864),(688,1135043461243609148),(690,112443752373287389384572978),(692,76473745650166569039659176),(693,1139547060938743981),(697,65289927079803932852248712),(700,123160135016604),(709,131955220553809),(714,70376529477682),(715,576493191587774490),(716,139104597278893),(722,11806492730053185994799),(723,3473536),(727,563009333223759931),(730,70376529518642),(732,11806956600814805155872),(733,4464621025927824416800),(734,213856219643910),(735,1666400589724663858),(736,126447528566823),(737,162181455118376),(738,222652312666118),(739,1121520013012082833),(740,224853617901608),(741,17833685197362511833415694),(742,3449143),(743,127558852329543),(744,2842939),(745,3547451),(746,1117024662808698958),(747,1666385744035799095),(749,3514649),(751,3350817),(752,216057524879400),(753,576514084792041504),(754,108202661326189092844003375),(755,3539072),(756,3187015),(757,869297544165040273),(758,1121528813467697312),(759,3186987),(761,164378196393990),(762,1139547610761617589),(764,8485768016524199977002),(765,1117024664687747178),(766,3547439),(767,3186995),(768,16644964481),(769,218258695880776),(770,316949224232528772159135670297),(771,2744448),(772,9150512881256066572303),(775,3547447),(776,1040455223813529757),(777,1080987069696835665),(780,3416379),(781,13208332681418425950255),(782,12953419896),(783,136355885244595),(785,4612208486566060097565),(786,74962034901242087692312619),(787,1117024664419311718),(788,626472924550627491053938786504),(789,3547457),(790,70372435574806),(791,3099395317538511470598),(792,911161652310523858267926855728),(793,1441220604597854256),(794,8265010643115799937057),(795,224306009833544),(796,3394592755169422950422),(797,1414216048928317490),(798,2596428235152164041324071425015822),(799,995365892232011805),(800,3800425643785501401102),(801,3481935),(802,3514703),(803,1117024659453255708),(804,38689205287875583437643798),(805,2842967),(806,3449175),(807,3514711),(808,16107184253),(809,4722929492201660964893),(810,4722848424660461813839),(813,3514715),(815,3948017608024908226574),(817,103912238424156),(818,3514721),(819,576514084792107040),(820,846779545691775003),(821,118207567044679),(822,3911169165215450349574),(823,105563586494497),(824,3449191),(825,3481959),(827,139104932995265),(828,7261399777570449922909246547361830),(829,32644945066119525420056590),(830,1117024661466521658),(831,1135043460572839968),(835,1855553423341944936),(837,7969961829223347151000),(838,139102985822269),(840,1013428127618302105),(841,3416435),(842,3449203),(847,4464639028780387893288),(849,13356577748428912345167),(850,7084252354570109820987),(851,8486497688185728516296),(852,584378429263391017159820189743),(853,11806492703664504045597),(855,68727597662268),(856,8633923006042299809964),(857,138554573062273),(858,5132063721736688653471193010454680),(859,508960090381549647),(860,1711436585998450748),(861,68727597793372),(862,3440768),(863,9334921798841399476370),(864,576517383058546767),(865,70374918905882),(866,7140032177226189380179675566579744),(868,12987016787981636993041),(872,8389599320),(873,1135030259990265888),(875,105563586428961),(877,869290946961055897),(882,576508584750628889),(883,576519582752784426),(884,70376865300568),(885,3408000),(886,3506304),(888,8597218685024632193230),(892,1135009371148263485),(895,38690090862199362336251929),(896,28723617905),(898,111834272093205015187308572),(899,67707963330606158870315041),(900,113648177709826071799431264),(901,13873068562589598777457),(914,123709286916303),(915,783705505234690097),(916,114860719424489438734409757),(917,12987070831177165439005),(918,8633913996085943459883),(922,100953939941889616323723278),(928,1504253408134668358),(933,1117019160015962225),(936,1441220604597854240),(944,563016481458970684),(950,576514084523606048),(951,562985691509047338),(954,1558296054108479517),(955,563012083009781840),(958,131954281414705),(959,64987289796530653948436616),(960,576519583088295974),(971,14832836817),(972,12618036865563303231567),(973,576496490458251296),(974,70376529608786),(975,3449209),(976,3394534208924291514394),(977,119311441690777),(978,66524815949856),(979,4612194984014454849553),(980,544988887132012576),(981,576493741612130330),(982,544988887400448032),(983,132506251927705),(984,7708172342585058639872488351555610),(985,8855473062466563088465),(986,131951059804241),(987,4722848401019082522671),(988,563012083009585200),(989,4722875446807444709393),(990,2842752),(991,116562259992721),(992,11142297321521979711530),(993,544997681681260576),(994,576514083986341917),(995,70373106745376),(996,11142315338119512449038),(997,4722830383871055749134),(998,65287897906425678936473735),(999,1053958323832209555),(1000,139104596893867),(1001,576493741612023834),(1002,106114416181401),(1003,1085491219751624864),(1004,103914385932352),(1005,1085491219751575712),(1006,13355929156955920621615),(1007,1085480769491648646),(1008,66528037625944),(1009,1135043461646254168),(1010,3099395317540793450536),(1011,1139534415280070816),(1012,1139534414675706009),(1013,139103322218696),(1014,1139531664957218976),(1015,12953419929),(1016,12214296627),(1017,3481903),(1018,4462667441652123926058495919726737),(1019,118761685672083),(1020,70376865202264),(1021,576496489585704977),(1022,869290946961080477),(1023,1139516820342284448),(1024,1040432131183337622),(1025,136345952133207),(1026,1396148323769171990),(1027,3416445),(1028,508960090113040416),(1029,213310893555784),(1030,106114953085081),(1031,1139516821147631770),(1032,1139516821147566234),(1033,1414163272303042586),(1034,1139547057717428397),(1035,1139543211977187537),(1036,3416411),(1037,16913465473),(1038,66496823744058005826723980),(1039,563013732679901244),(1040,9298172437973059895374),(1041,83571004678233),(1042,16644833409),(1043,136355549806721),(1044,1139543209829310624),(1045,4722830402015615115286),(1046,1008912431550955553),(1047,13208413754460270542886),(1048,15704318051),(1049,118211795427475),(1050,116010692018355),(1051,3481969),(1052,1540340479806816278),(1053,136351657074840),(1054,188022327394326),(1055,8892366592952831238344),(1056,203963098349590),(1057,103366643761203),(1058,7969930299079226892424),(1059,16913399937),(1060,12550840474),(1061,2029367053930761338894),(1062,132506252378321),(1063,1918659564040838266886),(1064,32340684347767820887670790),(1065,129206173646957),(1066,1693419988130209817),(1067,16913465461),(1068,108208048433055081740124230),(1069,9335174003719671300266),(1070,170428262178838),(1071,76472675473257231524511897),(1072,12987070839973862440977),(1073,111225640025575111036100625),(1074,9335174003719671300271),(1075,136355885293748),(1076,7933045819780329840787),(1077,139102986403957),(1078,139100838338653),(1079,3481963),(1080,139104596238397),(1081,8855365002463449587776),(1082,13355929156954645553199),(1083,3416427),(1084,71333523232276441975726225),(1085,66496823744058005491163275),(1086,1062978717293699211),(1087,1085491220020134095),(1088,14020088508102268911676),(1089,4482848325663525781442146834940040),(1090,37783396483980339681173563),(1091,8486470663288824971398),(1092,1013428127551529110),(1093,14228807815),(1094,111225787599529898595065903),(1095,1540297598852866070),(1096,972895731106144403),(1098,123709622509772),(1100,136904298930380),(1101,1135044010866049236),(1102,1693422187488927769),(1103,1053968769527603264),(1104,931042135330241528719900909616),(1105,9187577558973267247304),(1106,1914056233065988110),(1107,8486326530506415587462),(1108,4722848400468722704410),(1109,106115020226720),(1110,8855306449626147848336),(1111,869298093652418713),(1112,118210788769938),(1113,1504261104783187982),(1114,123709555318944),(1115,190221350682650),(1116,139103321661585),(1117,123709823721632),(1118,136905573990569),(1119,1013430876196315281),(1120,139104395559032),(1121,1013430876934512797),(1122,35062243361592060141821981),(1123,576519582350196815),(1124,1441220604597633053),(1125,8855450584058294812829),(1126,13356005721448725102666),(1127,13577312604388730871887),(1128,936862535234707471),(1129,102816552460461),(1130,1139534415279661201),(1131,75264635318065312367788238),(1132,76473745582604879591497916),(1133,1139534414675976345),(1134,1139543211977146528),(1135,93698687838108845269540886),(1136,118761685926023),(1137,1080981022584717456),(1138,1925166),(1139,8486475169637500305608),(1140,9335174029561348718773),(1142,75264635363109005894017224),(1143,1121520017039089872),(1144,130307229155533),(1145,13208413754460270772294),(1146,576520133112619050),(1147,73752592536779443454320793),(1148,1414216049263861810),(1149,869297544366366874),(1150,9335151511563212128460),(1151,1040450275608510671),(1152,12322906970383876218897),(1153,1121528811319943328),(1154,869291496716894365),(1155,916151800548483178192161341490),(1156,1085491220019650705),(1157,123708816728209),(1158,1085473625149415592),(1159,1139540462862344379),(1160,106114684551229),(1161,1139514622124163105),(1162,130304208887976),(1163,136902151143596),(1164,16711688364),(1165,1558374127755780122),(1166,8892393607402762928297),(1167,563016480049340445),(1168,563003285104230429),(1169,76473118393306922014220424),(1170,1139544860908806301),(1171,563016480049291293),(1172,203426093613138),(1173,1085473625619144864),(1174,16443400338),(1175,111230473644551600941629537),(1176,75264118786712700137881800),(1177,103366642786331),(1178,3039579),(1179,106115489857585),(1180,968390481405984914),(1181,139103053611165),(1182,37480832969660159670714408),(1183,1139547061006074073),(1184,97315369525280),(1185,65289410557456870878118033),(1186,1139534414742790297),(1187,14228807831),(1188,118761685942470),(1189,1085473625686147217),(1190,9335137974920840192145),(1191,972895730301067417),(1194,1053968769527742514),(1195,842273197286178962),(1198,111230030490289986723242032),(1200,70729097265498520244568235),(1201,1139547610023583904),(1202,1058452027854921882),(1203,1085491220020125856),(1204,14430118089),(1205,127008090284233),(1206,71333560175304735051579531),(1207,1135044010866090200),(1208,16913268829),(1209,12081045676),(1211,1139531664957087853),(1212,1139539913106481325),(1213,846779546498138282),(1214,1053939631262097546),(1215,67707963330605608711839777),(1216,4722803382616873762841),(1217,12322933991431280402446),(1220,139100905865373),(1221,8892393620597372199057),(1223,53199119357155448965939336),(1224,1139544862318100653),(1225,9335174029561080512725),(1226,932325396946477190),(1227,113809252556943),(1229,1666400588180938805),(1230,9335169523212002951373),(1231,9335169523212338495688),(1233,121510599155912),(1234,106114751602833),(1235,9334921798840191492241),(1236,13208332681419164295238),(1237,76473708756678421285077164),(1239,188022394642454),(1240,12322934001327489499150),(1241,1117005965943611470),(1242,626471413208890032881357258924),(1243,1139547610023698649),(1244,1139547610023592096),(1246,1080969472275505184),(1247,3394592755169422950425),(1249,1121520016837714127),(1250,9335151511563211866289),(1253,1013428126947156118),(1255,11806479223652350337056),(1256,1747432393037717551),(1257,123709890822301),(1258,11806492703664504217632),(1259,1819489987075645487),(1260,1139540463198052540),(1261,1013430876330262673),(1262,106114483200145),(1263,103366643761299),(1264,123155772473377),(1265,1666395640378646583),(1266,134702389682322),(1268,1950085030084952078),(1269,170428262178854),(1270,8634085135073625366571),(1271,1974318),(1273,1085491218744606873),(1275,1666395640982986834),(1276,1666395639640449079),(1277,164380478373928),(1278,94912114091322507063074863),(1280,8302030247448095752349),(1284,79170139185167),(1285,113259361722383),(1289,12987016787981905813536),(1291,17531121683048928624328710),(1292,846779546497925266),(1293,56826413423925238221193362),(1294,1139547061005811892),(1296,12550840490),(1298,9335151508261589835914),(1299,127558852591782),(1300,6863013050369096958087),(1301,1135030814645682332),(1302,1139544859902181549),(1303,1504261104783188038),(1304,1396172513293557807),(1306,8301958174457740894356),(1307,968374537145409671),(1309,9335151511563211866284),(1311,7969961829223346929810),(1312,96217066512527),(1313,123709286916241),(1314,132504104632497),(1315,1441214007527989280),(1317,576504187979350030),(1318,132503232192657),(1320,9187564045973885362352),(1322,1085491219280551951),(1323,896308694488260742),(1324,123154966519841),(1325,8302025744398761451680),(1326,1013428127618662560),(1327,123158188392481),(1328,1855549574514278488),(1330,1711436585998188573),(1331,1612347497450889254),(1336,106113677393936),(1337,869283246352506959),(1340,1062978718367301770),(1342,188030850367510),(1343,9150639029324163661929),(1345,1630361895557521450),(1347,10470252679),(1348,103366643605651),(1350,1139543211641249949),(1351,106113677795356),(1352,1139547061341356205),(1354,842273747646120104),(1355,1135039055613829232),(1357,13208413754460539248710),(1359,6936818044912748847277),(1361,6899906535768945041547),(1362,129758144053323),(1364,1013430876934668495),(1365,15704121419),(1367,13356005721448725102671),(1368,1666460512773005362),(1370,103366643859626),(1371,9335169525961721348268),(1373,118209782145048),(1375,131951059410991),(1380,126457662332999),(1383,846779546028318867),(1384,8486430115490425069607),(1385,1013424279059169433),(1386,1139534415280013472),(1387,1139516821147631786),(1389,10469466139),(1393,1824026575072108616),(1394,747805852612901954708832616486),(1397,13651153624428450390066),(1400,1914089222441812010),(1402,1013428677307007121),(1403,1085491220019675289),(1404,13577312602188029632529),(1406,106115556941977),(1407,106114617417881),(1409,1013429227197423769),(1410,12013895848),(1411,100949475365900790123339790),(1412,123709823328401),(1414,1693419988130340967),(1415,891425031574052344718489354278),(1416,136902151078056),(1417,9187491980133442781341),(1418,1121520016233332893),(1419,222655064268806),(1422,1121531012490952864),(1424,11585037196439035723823),(1425,16980476085),(1427,13429788193594314154028),(1429,1892398),(1431,1139534415615631505),(1432,9187564039927443488925),(1433,9334921794992437723281),(1437,203417436479538),(1441,83568722632727),(1444,579412764798981893891615473836),(1445,1925222),(1447,136905573605465),(1448,1139543211641364653),(1450,846779545692635274),(1453,12483518599),(1454,8707655931444491026493),(1455,66498483964537087903039633),(1457,83571004612695),(1460,13356496611057450049583),(1461,950362888019001491),(1462,936862535504150543),(1463,98967926169768),(1464,13208350699117684908079),(1465,139104395731117),(1467,1630361895893065770),(1468,16913268865),(1471,9335151511563211907253),(1472,15975961310911032246286),(1473,869298093987930257),(1475,8855491099955487432747),(1477,8892199941072504553632),(1479,1085473625686311072),(1480,869297544030847121),(1483,1085473625686122641),(1486,9298212957725321977899),(1491,1974350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2501643,get4 s2501643 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2501643 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ba0f3c8070351 0x18842dc83b584ee 0x1c4c15d80f505c2 0x145438f86f500da) (w 0x11963f5872313a6 0x1b42b1c91f0e25 0x1c8439186f50b73 0x274c3f5844f08ca)) (q (w 0x2ad4138871488cb 0x220438882a90a42 0x1ab42e988190e52 0x116c17085e70dd6) (w 0x274c37a844f0e3a 0x1c8c38f85ab08ca 0x2b6c31c42718fd6 0x1dd42e8881288cb))) (q (q (w 0x2bd22e8c2b515b6 0x4d43378639887a 0x8b40b9468f825a 0x9c628d827082e7) (w 0x224e390844f0d5d 0x9c237fc3c10dfd 0x145c50542718a2a 0x7ac107870d0f96)) (q (w 0x9c424a883e912f 0x1c8433182f4892b 0x198c10f88968cc7 0x9c438d844f092a) (w 0x1b8437f87170e46 0x1c843f5881b10ae 0x19bc31144958e1e 0x1c7a311c6f50e26)))) (q (q (q (w 0x113c31184950e96 0x206c138872313a6 0x1a1a24ac7eb10ae 0x2e3a311c4bb05c2) (w 0x2032331c15504f2 0x5544958663057e 0x1254311871f0ac6 0x113c38781730e22)) (q (w 0x1c6c4e986f50e46 0x215c40d872104e2 0x113c39085b90fd6 0x274c37a87eb0e46) (w 0x10a408c871682e7 0x5cc138871b080a 0x9dc33787c68233 0x1c4c15d80f502e6))) (q (q (w 0x1c8c4e986f500da 0x147c38e44958fd6 0x64455245638e1a 0xf040fb87c1088e) (w 0x23b428f87170e1a 0x164438e855709d6 0x17f415d81f90b1e 0xb8435687010cb6)) (q (w 0x1c6c38f85ab0bce 0x4044b2891883f3 0x155c47687170d86 0x1ab4440858f0e3a) (w 0x163e38f85ab05c2 0x1c5c1b088df0d85 0x147435345918e1e 0x1c340b885910852))))) (q (q (q (q (w 0xaa4141860f0a3e 0x1c3c0fc87130b1e 0x1c442278173092a 0x1ab4380865b0e52) (w 0x16ac2f385d305c2 0x1c6c3f587230e3e 0x16464e986f504e2 0x1c5c361866904dd)) (q (w 0x13842ab819111da 0x1c7422d88310a16 0x1c4c2c782a90b22 0x1a4c394871103f2) (w 0x196c35685d310ee 0x1c0417085e70dd6 0x1c8c227871f0b56 0x1c6c4e986f50fd6))) (q (q (w 0x1254387817304e2 0xf0428b83e083f3 0x9c4227883f0e2e 0x7e428981f90232) (w 0x10a43eb86a68a17 0x174448187108b1f 0x15042c787170782 0x1fac391844f0a16)) (q (w 0x5cc13889d30dea 0x12560fc84950e1e 0x1c5c1e0851307c1 0x9c4227858f0fae) (w 0x7e407a811902e6 0x18ac4644119892a 0x1c4c08c812d0bce 0x1fac391849501ea)))) (q (q (q (w 0x18f208cc9d30dea 0x1fa405c41f98976 0xb4c3ff880c84e3 0x28439044958442) (w 0x19bc03689190c02 0x125407a86c28a17 0x1c4456d844f0a16 0x297438b846b03ca)) (q (w 0x1c5423384631486 0x22e433741e58a4a 0x11ac38d81e50ffe 0x1b5c3ff87ee83cb) (w 0x79623581e50172 0x125636b87d50171 0x119c285c96914b9 0x7e4390458f8fd6))) (q (q (w 0x1c5438d871f0c02 0xe0424f41f99416 0x164449b81f88b23 0xf0c141858f0e2e) (w 0x1c3413f849505ae 0x11ac05c82710dae 0x168a0f2c1e508ce 0xde438a41f9963a)) (q (w 0x206040871a84e3 0xf0e0e381cb0b3d 0x1c5a24ac4a30e35 0xf04462458f9292) (w 0x164639f86fd0e62 0x71c0e5857d0b35 0x1bc28d87348b73 0x1a544fc86cb071e)))))) (q (q (q (q (q (w 0x1dd432c86570c86 0x1bba2e8c70d0782 0x40c2e88737137e 0x8b442089f88ba3) (w 0x188e36f86f70196 0x1cdc365806f160d 0x190c34a89f90e66 0xf043ba86590cae)) (q (w 0x188c4b185910ba2 0xa2c38685830aae 0x11ac227828305e6 0x19dc03685b90786) (w 0x1c3a109c2030426 0x192c1f9446588ca 0xf0c23586f48b23 0xf0c10980f50c7e))) (q (q (w 0x40415187108427 0x2cec421873c8b73 0x195c315869505da 0x3242dc84490cba) (w 0x57c0b181eb0782 0x155c235844f037e 0x71c0e583c30b36 0x32603680f504ee)) (q (w 0x32438881bf0385 0xe9a064c7170426 0xcb424f812d05e6 0x7ac06489490fd6) (w 0x108a064c3c308c6 0xc1c54d41bf8f7a 0xf0e12880fe8427 0x9ba2dcc6c30e2d)))) (q (q (q (w 0x174638e891b126a 0x27e2311c167144d 0x1a4c30c88130d1a 0x18fe471899e8c7b) (w 0x20f21e6c0a70799 0x15b447e464b9592 0x1c5a32bc2f905f6 0x16d43af465d9236)) (q (w 0x169c43784de8cc7 0x19a607a87570686 0x1b40d488190cb9 0x226446c468786de) (w 0x89407a86870cc6 0x134c496834500da 0x277c4bc85990aae 0xa7c13182a30202))) (q (q (w 0x1a1e166859f038a 0x14ec072c0e50ee5 0x149c1b783a30e4e 0x1a361c080f50112) (w 0x1a4c34685210a7d 0x3d42d388370352 0x14fc29189548a7f 0x894275855700da)) (q (w 0x141c4bc81c5053e 0x219c24c82cd0b3e 0x14fe0b185990d0e 0x1b4346c0f51379) (w 0xc84291870d0d97 0x14fc47083f906fa 0x195c24c849b025a 0x58c343861f10ce))))) (q (q (q (q (w 0xa7c28389790b32 0xdf6166859f038a 0x113c03680f50b71 0x71416682a30202) (w 0xfdc1a6453f86fa 0x134c29f832f046e 0xa8c14f84630796 0x11ac0e282cd13be)) (q (w 0xdf4231872506fa 0x127c0968a46869b 0x394292870d0c56 0x1af411286950112) (w 0x24b411b801b0bce 0x155c392836f02fe 0x1b407a837d08c6 0x28742cd85251132))) (q (q (w 0x14841668163069a 0x8dc00d40e589a6 0x39411d8263125a 0x28742cd85251132) (w 0xb342698163069a 0x6e28e836f06fa 0x140c0d3887d14f1 0x25b2072c2cd09a6)) (q (w 0x134c02688990192 0x68c151810d059a 0x58c50e8527159e 0x3941be846b059a) (w 0x984293410d8036 0x7145aa82a300a6 0x39400d810d0396 0x14e166837d08d6)))) (q (q (q (w 0x198a086c89512d5 0xa843e882250aae 0x1d7c36181010546 0xb3426987eb021a) (w 0x24cc2ca417f889e 0xb340e5c3c10d86 0x155c03680f5089e 0x1dc211bc71706fa)) (q (w 0x1b0c03680f5037e 0x8dc3e882a30202 0x14c0bf844f059a 0x1b407a801b01ca) (w 0x4343f5401b86fa 0xdf426980530036 0x1fac4268a508037 0x141c44c80c908c6))) (q (q (w 0x134c1be801b1522 0x2d8c390401b859a 0x3960aa89f280a7 0x137a00bc0170959) (w 0x1d120bfc35306b6 0x1db20dfc7470946 0x65c3e04237881a 0x11c185862e8477)) (q (w 0xc941e283bd1506 0x128c211837b02fe 0x190c1a188b3118e 0x1bb432d85a710de) (w 0x98e036813e84c3 0x297a192c54d0e45 0x215c385434d80da 0x2c4c4e1849a86a7))))))) (q (q (q (q (q (q (w 0xf041f3855486b7 0x1b1a1bec71706f7 0x1f8438f413b8276 0xfde22a86ba87cf) (w 0x1c7c39081f70101 0xfbe32783ee8103 0x2d72269c0051451 0x149e17682e903d6)) (q (w 0x2f407f83db010d 0x1840e3808d0f7e 0x9cc0b24087931e 0xbc1598269010e) (w 0x1b4096834d00fa 0x127a03ec26301b2 0x10ac36b812d0162 0x374043c2b30cde))) (q (q (w 0x126a058c06d0cde 0x1afa131c49d1606 0x1c7a1a6c2c516d6 0x127a1edc7230eee) (w 0x3bc473453f8852 0x5860a6816081df 0x74c1ef80611369 0x11ac24e890b1486)) (q (w 0xb0c457829c83a7 0x126c45f8898853b 0x153613d838887bf 0x26422ccc2c3172d) (w 0x16e628385470afa 0x248230fc41d0b75 0x55413146578716 0x68c00d81c28cc7)))) (q (q (q (w 0x4e609c87c48d0f 0x9a36fc19103d1 0x2b4a0bdc17b02fa 0xefc2aa417d82aa) (w 0x1a0c2de86030456 0x14b427e893d0d02 0x11400881bd0306 0x299c0f1830f0652)) (q (w 0x169c33985e70bfa 0x1b9c1ab86eb0d26 0x181c51741bd8946 0xd5e235849a8457) (w 0x2aba1dfc3cb147d 0x25a41db44fd8946 0x13ac43a45bd86c6 0x12141f584488c0f))) (q (q (w 0xdd4243844a87d7 0x21bc303859a86eb 0x108c3d086590552 0xde2225c1970686) (w 0x111c1a080730612 0x102c2448407090a 0x1144229880a80e7 0xfcc04b83ea8613)) (q (w 0x1ce183879900e6 0x2c421f5c1711009 0x1c621f9c28113ba 0x2ada203c7210f52) (w 0x219455a81ab0a32 0x70a0d5c2c500da 0x6ae03681ab0346 0xc7437089810e31))))) (q (q (q (q (w 0xe240968b730e2e 0x2874141890f089e 0x1b40e18163038a 0x16442244453858a) (w 0x2a1c01c89230602 0x20e2224c44f0202 0xe434c89230c9e 0x286411280050aa6)) (q (w 0xd841e08449101e 0xa0c229814f02ae 0x155c4878a1d0afa 0x70c3e881c50712) (w 0x58c162806d0e2e 0x234c17a403982be 0x2462224c2c500da 0x181438d44538072))) (q (q (w 0x1c3c38f87210c02 0x6ac38b870d0dc2 0x2b22243c06d08a6 0x183432783f10a2e) (w 0x1c6c209817104ba 0xd84370870f1182 0xe40d587170e1a 0x25ea0d5c48700da)) (q (w 0x32c39b43f18322 0x1b438744878dde 0x12462d984908913 0x13220d5c5150355) (w 0xd8437087210c02 0x6ac03684530e2e 0x27b201cc0390fde 0x189433b8b870b6e)))) (q (q (q (w 0x23a44bd41ab8e1a 0x13260368453858a 0x6ac3a185ad1739 0x1c740cb81d501ea) (w 0x46e08d871c8357 0x1b408d82c51569 0x259a08dc19101ea 0x10a4213831102e6)) (q (w 0x6340b241738236 0x3d4188892b1442 0x1b455a45538926 0x3d417781910afb) (w 0x14442a3812e85df 0x160417782f50582 0x46c2a9849301ea 0x1bc32042ef8322))) (q (q (w 0x124e1c088210f12 0x1da430486410f0d 0xecc1ce84930b52 0x145428b849d0702) (w 0x1c5c20283110a52 0x154e5c580f48927 0x4ac306802904cd 0x277c11280c104b6)) (q (w 0x121c014c351053e 0xbfc39b86ef0db2 0xa2060c0f500da 0x1bcc36e88990196) (w 0x72406085ab0e76 0x5941608b9105ea 0x10e421982810aa6 0x1c740cc8493087a)))))) (q (q (q (q (q (w 0x1c5c1778a21080a 0x46c07a806d02e6 0x26cc3b540298322 0x304037865e8183) (w 0xecc227839d0782 0xa0424f849b0702 0x592060c7d701ea 0x30407a892b1442)) (q (w 0xa408d871d0322 0x5ce28a86a68183 0x30438b849b0fb6 0x4ba060c0290fae) (w 0x3b40adc15b1722 0x1c5c24f88b50936 0x3d2076c31101ea 0x127c1b1831102b6))) (q (q (w 0x8bc113885082b7 0x96c0b4816f04cf 0x136c22342ef84ba 0x183441b865b0a72) (w 0x32c1e082ef0c16 0xe0432886f31042 0x1cec2d5873685df 0xbba1cec0f500da)) (q (w 0x127c16082f503d6 0xdbc25c8283025e 0x126c227815b12de 0xe74076831101ea) (w 0x46c38e80290182 0x1cfc20287d68053 0x19cc32785e5135e 0x32c12e860b0c1a)))) (q (q (q (w 0x1b8a060c171032e 0x133c07a80c10506 0x5ca060c1970e8a 0x10a44b387db0a2e) (w 0x14540df80c10e2e 0x2e7426785ab0e92 0x1b408d80290e5a 0xa638e819701ea)) (q (w 0x25ca060c90301e9 0xb416282f51442 0xb607a892b0182 0x3063598453104d) (w 0x1b401481ab005a 0x302014c19101ea 0x3d2016c0f500da 0x9ec07a40c18992))) (q (q (w 0x644060884681db 0x1cdc2d887388183 0x95208dc0f500da 0x1ad41628ad713be) (w 0xb40aa80c10622 0xa40c880f500da 0xb638e81970e22 0x206c07a82c50af9)) (q (w 0xa401685410e22 0xa60c8871d032e 0x19dc5bc40c1904a 0xa407a802d0182) (w 0xb633b88248053 0x3d410d82151609 0x1cec2d487388183 0x56e2a0881a825f))))) (q (q (q (q (w 0x8f20b9c0c1108d 0x180407a806d04f6 0x20d434541ab8182 0x1804141842904ab) (w 0x6ac01c89c5049a 0x5cc06080f500da 0x2794003897c8357 0x1b44e288e912f6)) (q (w 0x23a411e42ef81ea 0x1b40d5882705de 0x5cc06081d501ea 0x8f440a8b488183) (w 0x5ce12480f500da 0xc7407a81d50cee 0xe454483448357 0x8f411f883502e6))) (q (q (w 0x5ce12480f500da 0xbbe38d81711095 0x5ce0ea81730355 0x2de440d8541108d) (w 0x5cc07a80c105ea 0x5ce162823c8183 0x8f40d5c2810675 0x30412580f500da)) (q (w 0x3d4036812e847b 0x5cc11e881a825f 0x30412580f500da 0x18542e689ea8183) (w 0x5ce0b8822d0522 0x1cc2097c029025e 0xb4437b843f0a2e 0xa0438e81730e76)))) (q (q (q (w 0xaa4014806d025e 0x3d40d5871101ea 0x16a43c3412f9036 0xafc48b85150f12) (w 0x3d20b9c0f50582 0x151a0d5c5411156 0x13ac1c082d5099a 0x10fc43a88b30e06)) (q (w 0x6ac28b876300de 0xa4430b864310de 0x1d143998783045a 0x1b428a87890daa) (w 0x5cc154802901ea 0x4be40d8b79025e 0x6344b384930941 0x7340b2417396f2))) (q (q (w 0x5ce5bc80f502e6 0xa0c140801902c9 0x3d40ab88ab02e6 0x665bc812f0766) (w 0x2de407a815b05e9 0x3b40b240198032 0x3d400c82150436 0x94c2ce40199036)) (q (w 0x3d40168018825f 0x56e16286b0805b 0xa220b9cb730d61 0x3d403682f502aa) (w 0x6401680f50cee 0x4be0978018831b 0x6456d844b0e39 0x1ac438841ab974e)))))))) (q (q (q (q (q (q (q (w 0x113c23585930356 0x141c06081d5025e 0x4be0c6802d0032 0x77c2fb887716d1) (w 0x2e9c1b780291416 0x4bc10f81eb09d6 0x1bc33d418d81ea 0x6343a386cd0686)) (q (w 0x4bc0f5821f0d62 0x75407a84eb0a0e 0x2e9c00c80c10052 0x63656d8240825f) (w 0x27642cd8b230ad9 0x3d400c802d0cee 0x3d400c82f7025e 0x1fac426891c825f))) (q (q (w 0x86c01684630a22 0x6ae07a8019025e 0x1bc52a8a710939 0xa520e6c48101ea) (w 0x17dc30c871115b6 0x78c2e0870e843f 0x1b428a81cd043e 0xaa40168ba70052)) (q (w 0x3d400c82d9058a 0x8b417740198356 0x145417a81571416 0x6438786b10e22) (w 0xb4097815f0436 0x3d40368ba706de 0x66060802903aa 0x203c35f834d1121)))) (q (q (q (w 0x20ec2bf802d8072 0x1b456b86b10fa2 0x172a097c0f501aa 0x1c3c55f86f50206) (w 0x5540ab812f0e22 0xa40ea806d01aa 0x3d417a80190182 0x73600c831c8357)) (q (w 0x258456b41ab8356 0x2b6c3f882968437 0x1c4407a80d500da 0x7ac0ef85f70c32) (w 0x3040d5821b0052 0x35607a81cd03aa 0x1c7a0d5c019108d 0x7361bb84e30a5e))) (q (q (w 0x73206ac0d50355 0xa0407a41cd8686 0xb4c16b81650437 0x87e07a80d50356) (w 0x175211ec0190c01 0x5c43138521039a 0x1fcc321886f03c6 0x191c08182950c2e)) (q (w 0x87c08d85fb0cfa 0xaa40d582c505b2 0x6401480f501aa 0x282c4b1884681ab) (w 0x6ae10d823c8237 0x6407a8569108d 0x46a0d5c1ab047a 0x1c4208dc0f503de))))) (q (q (q (q (w 0x4bc3878abf0bf2 0xa0c01481d500da 0x55c505852105ae 0x211c06080f50236) (w 0x6406a823d0356 0x32200cc019063a 0xcac11181f9136e 0xa607a82f3030e)) (q (w 0x55c4dc8b2f07bd 0x30445689168183 0x32607a81d5108e 0x32416b802905e9) (w 0x3d442380c103aa 0x62014c0190a26 0x95401640c98a36 0x1b401c842901da))) (q (q (w 0xb601480f5029e 0x164c177819114f1 0xbe42c180070932 0x239c3788a3f01de) (w 0x6428e8a0b00da 0x211c0168711045a 0x3d40ab85410192 0xbba06ac4290052)) (q (w 0xd2c2c984a70322 0xcc400384990b06 0x25241df82f912d2 0x8b4505806d0792) (w 0x10a44c9851d0e22 0x211c00c802d01aa 0xa40ab85410192 0x140c48c40c981ea)))) (q (q (q (w 0x35600c80f50b3e 0xd8406a844f08c9 0x53c03680c90e2e 0x1504423802d0e22) (w 0x3ba016c0f50052 0xbc401640c98792 0x1b4387802901ea 0x144c300402981ea)) (q (w 0x18f2014c0290032 0x9e42a7402d889e 0x64014831101ea 0x35607a802904fe) (w 0x27cc3f583dd11b9 0x3d4014815509fe 0x2bda00cc01901aa 0x6440d40d582aa))) (q (q (w 0x6607a80290506 0xc7407a867716f2 0x6600c88250032 0x29f2014c60113de) (w 0x9b2076c4050852 0x19dc18e411b8032 0x28b2097c0f50052 0x163a0d5c8990afe)) (q (w 0x228c56d85d10662 0x1c44116814f0b06 0x46c036870f0d0e 0x1ffc0d589930e36) (w 0x4bc29180290cee 0x73600c870d01ea 0x14ac03586df09c1 0x100418084ad1306)))))) (q (q (q (q (q (w 0x21740b380c506c2 0x190c339886f07ca 0x154434d86970c1e 0x128c0d581cd0aae) (w 0x46c29187150e36 0x19dc38f82030506 0x1204538871d0052 0x1c3c3438711045a)) (q (w 0x4bc00c870d0ffe 0x59208dc0f500da 0xa433b828111d2 0x1c3428f811b01ea) (w 0xa0407a82f70032 0x1464300402981ea 0x211c00c870d0052 0x6600c870d0a32))) (q (q (w 0x137c46385870f39 0x641a185a710de 0x180c4d4822a8053 0x67450b85f10616) (w 0x1af433883430dce 0x8041d340f58032 0x130c3fc411b8e26 0x64173412f8032)) (q (w 0x73608c8b088357 0xfcc1fd41f993e6 0x18cc38842018266 0x169210dc7130e46) (w 0x64376421f8032 0x8f600c83ac8447 0x1e2a125c1a712f5 0x1bc568425594fe)))) (q (q (q (w 0x21b433342918742 0xa5e00c841d0dd2 0xbb215fc8230e41 0x642bb42d38032) (w 0xbb600c857485cf 0x14d2177c0190a75 0x642c642f18032 0xbde00c848e85e7)) (q (w 0xba2188c0190915 0x6433342e98032 0xcae00c862c863b 0xb8219dc0190dc9) (w 0x6437442e18032 0xd3600c85e68697 0x1baa1cec0190d79 0x642d343a18032))) (q (q (w 0xece00c88c6875b 0x194a1dfc0190e51 0x6436043dd8032 0x10ce00c89d4883b) (w 0x1e0221cc0190ed9 0x643ce443f8032 0x114e00c85e28897 0x1ec2231c0191495)) (q (w 0x643db44658032 0x122e00c879a890f 0xc3a247c0190f89 0x643e3430f8032) (w 0x129e00c87ca8927 0x11fa261c0190fa5 0x643d5447f8032 0x133600c87ba8993))))) (q (q (q (q (w 0x1fe2267c0190d89 0x643fd44db8032 0x16600c80588a07 0xf8222bc01908ad) (w 0x6436143e18032 0x56600c81588a23 0x1aaa295c0190b2d 0x64324452f8032)) (q (w 0x14e600c882a8a6b 0x23d229dc0190dcd 0x6432a45418032 0x123600c848c8a9f) (w 0x14da2a9c01912b9 0x642ca45378032 0x28600c80a08ad3 0x1c2a2b6c0191151))) (q (q (w 0x6436945758032 0x72e00c81ca8aef 0x9822bec0191281 0x642da42618032) (w 0xd4e00c83528b03 0x4e2293c0190a4d 0x6411b41398032 0x6f600c81bc846f)) (q (w 0x1d5200cc0190455 0x11542294095812a 0x160e2ac82ec8457 0x161e1fe83c71135) (w 0x116415a84650529 0x8b419542958206 0xeb42518af088cb 0x163e3b187650b1b)))) (q (q (q (w 0x1f722c8c5fd0699 0x164e38d871d1062 0xdea2cac4bb14cd 0x1c5c1ce8695045a) (w 0x11441c983908b2f 0x124c21c831d0556 0x8b4044439182b2 0x8b42b644518e5e)) (q (w 0x118623089268adb 0x7ea2d2c2a90915 0x3ec04641fb8866 0xdae1b5850e8867) (w 0x143e0d582e10c41 0xa1a0e3c1c705bd 0x14343f742df849e 0x53c52d88c28a1b))) (q (q (w 0x11a41cd8a5c8b4f 0xe6e0a785a713a6 0x11ea2d3ca010935 0x167a1adc14f06b6) (w 0xd96167894506ca 0x2dbc0e485270d9d 0xe041c68547042e 0x132c0af816308a6)) (q (w 0x151a23dc34d0c56 0x149e26585070afa 0xa1a1d8c3b11315 0x20a40af825702c6) (w 0xb74548457d825a 0x58c1668a1c8b53 0x17b440b89b88b57 0x19dc15945ad825a))))))) (q (q (q (q (q (q (w 0x132c1d845b18afa 0xec449d8a8c8763 0x19dc2d88a5f0a0e 0xec62be85ad0afa) (w 0xb74283846b0b3d 0x149c23d875285bb 0x24ec5d386770a0e 0x2a3422782dd0762)) (q (w 0x113c229871888f7 0xb741d8847b0702 0xe0400c42dd951a 0xb7616e85a888f7) (w 0x5542bc847109a9 0x57c0b1859f0512 0x20a410a86770a0e 0xa2616e825705ae))) (q (q (w 0x132216bc4650e21 0x1c6a238c103055e 0x5c418744d596ee 0x2a0c0ec82608a4f) (w 0x145c28c873f0e1a 0x124c154859f089e 0xec4283874702b2 0x19e22bcc3ad10de)) (q (w 0x1c340b885a983e2 0x6d429481590a32 0x1544113839d0ce2 0x15e4166859b0aae) (w 0xe7434a83b10a0e 0x15ec31486f0836b 0x1c5c18786a90996 0xdbc0e181cb0322)))) (q (q (q (w 0x159c3868171174e 0x166c28c844f0aae 0x128c0df82cd0b3e 0x15c42838257036a) (w 0xfc454141b58a26 0xb342518ba70eae 0x144c0da873d0eae 0xeb4437816304ae)) (q (w 0x124c39e41b58512 0x141c54885ab0552 0x72c0da871a8397 0x11c40dac2890762) (w 0x166c2ab84508397 0x40c26482a90a26 0xa2428382570396 0x144c38241cb836a))) (q (q (w 0xfc6283859b0aae 0x1bec1f882a90925 0xe7434a871b0396 0xb741d881b5045a) (w 0x9620dac5150512 0x297a0bac25b02ea 0xf041f041cb905a 0x1c5c2278b2309fe)) (q (w 0x297c49d80350efe 0x145c237813f025a 0x85c030809284b7 0x8743ef80908513) (w 0x145c12d828902ca 0x4fc49d8437006a 0x1c002812d14be 0x1fbc1fd425b88da))))) (q (q (q (q (w 0x19dc387857d129a 0x96e096825b00da 0x15f438c87ef0265 0xacc03686770e1e) (w 0xfea12dc25b0513 0x4b414482d91296 0x97418b85c085bb 0xd34012860f01ce)) (q (w 0x2c8c0628543067a 0x1c6c20e8714804b 0x1c5c28a851701cf 0xbfc09f8405085e) (w 0xcf6144846d08de 0x265c52087cd0105 0x24c048811f00ba 0xf0c012870e8123))) (q (q (w 0x844526870d04d2 0x10dc01a833d0122 0x96c0968a5f027e 0xa24236846f05fe) (w 0x1c3c2be87ee804b 0x94036867705ba 0x1c5c1dc832e804b 0xcac4fc8569018a)) (q (w 0x4b417a89c50aae 0x1a5411682d908de 0x94036870f073a 0x1ff440686348123) (w 0x2443884211825a 0x94c22481648123 0x24417a89c5030e 0x24616c8025025a)))) (q (q (q (w 0x84212dc40d0fc1 0x4b438682210396 0x183c51841cb85b2 0x148438a4211869a) (w 0x252420286b70513 0x113c108871b062e 0x31a16ec71f05fe 0x1c5c1e08b4b00e6)) (q (w 0x193c322871105ba 0x2c8a039c2230cb6 0x1cc55a838909ce 0x9409680910396) (w 0x11bc236806d0e1e 0x11ac38c807385b2 0x19bc048c46b027e 0x1c4408189be818f))) (q (q (w 0xebc52e87170072 0x46437080b90dea 0x244227812d08ce 0x31e063806d0e1e) (w 0x31c081c1330e31 0x12a425b40918122 0x183c1f2856b02ce 0x43401c834d0506)) (q (w 0x5f40f28337065a 0x24409688290fd6 0x1b438789e108ce 0x1fbc04840c78dae) (w 0x462063c0c70dae 0x31c048810d89b2 0x5f413c82b282fb 0xacc13f8b330122)))))) (q (q (q (q (q (w 0x31c048812d02fa 0x72e2bf8866818f 0x79637c86a50eb9 0x220416ec8070741) (w 0xcbe276858c862f 0x3b219bc0e109a5 0xb0c17a40ed86c2 0xec64ca8a5e867b)) (q (w 0x4ec3be806d074d 0xf5c43f84990746 0x3740368713128e 0x228a1d3c3cd07ea) (w 0x187c39043d78a42 0x2aec389871f07ae 0x374036813f0e32 0xfd41d382fb07b2))) (q (q (w 0x29c1e58517079a 0xf3624f813e874f 0x146028805b0245 0x1cf202dc14510f5) (w 0x9720f2c1e50df2 0x314292870d02e2 0x1c3c38d834d0c1e 0xaca1d3c521074e)) (q (w 0x1c4a028c12d00a2 0xe9c1fc43d78926 0x51c02f87ee87cb 0x3c4036800301c6) (w 0x17e036800301c6 0x17c08580c505ad 0x27a202fc06d0e1e 0x38e187834d0522)))) (q (q (q (w 0x223a078c20510f1 0x193c12b86e106c2 0xd8429a42058446 0x1c5a148c6e10e2e) (w 0x2a7c48c4205840a 0x1c44268806d04f6 0xc3e00e8a5885af 0xc6e47f83a70635)) (q (w 0xeda1f8c6730759 0x1fa41b2849d0f5e 0xd9623588bb1172 0x155418083b907fd) (w 0x58409d43f5895a 0x2ba20ec13f0cde 0x4ec38940af878e 0xf1e3be85528277))) (q (q (w 0x18ba098c1310a5d 0x111c22680410e82 0x1044204834108c6 0x103424843418782) (w 0x8de11b8720888f 0x120c18483270031 0x5240c585728033 0xb2c12543098856)) (q (w 0x1126251878a8497 0x169c131843b13a5 0x119c24e41498292 0xae425f426394ba) (w 0x72e12981ca88cf 0x17b202fc00700bd 0x58c12542539662 0x5ce16281728497))))) (q (q (q (q (w 0x1ee2122c06d0489 0x218c390446d8702 0x11be38f86c70e36 0x11c63f0866b105d) (w 0xfba1f8c3f114cd 0xd2c19582230a96 0x14c3f040cb8196 0x120e42b858087df)) (q (w 0x66a248c64b0e2d 0xac4389419b868e 0x12a63cf839c868f 0x1442256c1bd0b19) (w 0xc1c23144b7890a 0x134e31082d28997 0x139e06d802f0785 0x1f64048886b0695))) (q (q (w 0x4cc17186d10e46 0x12041008721057e 0x12cc29186a68123 0x91421483df15ea) (w 0x4b400e8161041a 0xebc44a8ad48267 0x4b409982630752 0x11ac25483528267)) (q (w 0x94451a80670c22 0x83c48c81650e3e 0x19e3fe82f50412 0x1c8436880eb08c9) (w 0x1f6416887110502 0x4cc05c80670586 0x1b438782e3025a 0x19e04887190dc2)))) (q (q (q (w 0x2460b080910e31 0x109c44a8119117d 0x126c259811881d7 0x40c09680eb81d6) (w 0x11a428540918122 0xfec05c812d13a6 0x188c38d41338122 0x260c3f081e10602)) (q (w 0x1b1c38f8abf0e2a 0xd3425c86450bfa 0x1c8450584db0446 0x126c4b384050852) (w 0x2e41fd839b0266 0x4b4033870d0122 0x17e02f800880cf 0x15cc1ea83ff01b6))) (q (q (w 0x1ebc4e9832d0672 0x10ac24d849f0736 0x5f423981188123 0x19c048842b0936) (w 0x24609680eb025a 0x19a099c27f00cd 0x269409982d11706 0x1f54033417d80ce)) (q (w 0x44442e41338266 0x118438841118da2 0x1c840f78b910e46 0x4b413f828302ca) (w 0x1bd4048871900ce 0x5f6033827902fa 0x17a0f7c27900cd 0x5f44f0806701ae))))))))) (q (q (q (q (q (q (q (q (w 0x2bf44f0405f8122 0x2d6c0e4833c8403 0x295c434420d8fde 0x9fc0b280650efe) (w 0x13410680090156 0x19c09681250256 0x7bc048817d13c2 0x2440be89e115fa)) (q (w 0x36c018404d80ce 0xccc2004031885e 0x9fc01d4065885e 0x17c0be806700ca) (w 0x5f410082f48077 0x19609680670122 0xc42092c0910e31 0xb843f086610f66))) (q (q (w 0x1daa100c44f0a42 0x1c7c10086d10d6e 0x24ec032890d024a 0xa0c202842f0e42) (w 0x17c01d80ff04fe 0x5f44f08067025a 0x13422781ef0122 0x1aec125845a8077)) (q (w 0xa0c390844f13c2 0x72410a812116b6 0x1c8c3f782d500da 0x13409680311276) (w 0xec048817d13c2 0x1fbc16a82f500ce 0x5f4033812d13c2 0x2414099403b8122)))) (q (q (q (w 0x27840f78a45025a 0x19a026c09102fa 0x36c02f40658506 0x282c138405f80ce) (w 0xc6c23741258c26 0x88c3448645024a 0x194200830105c2 0x1c3402680fd00be)) (q (w 0xec13f81650db6 0x5f44f081ef00ce 0x2f41e5403b8122 0xec38c404d87fa) (w 0x1764069403b8122 0xc64422405f8002 0x18c03082ff02ca 0xbc011808c80cb))) (q (q (w 0x127c52f4023825a 0xf3401d812d0046 0xf32011c03b025a 0xc2033c03b025a) (w 0xc625089d3023e 0x139c07f80bd00c9 0x36c0188a5f005e 0xec096802300ce)) (q (w 0x8c24f82b28047 0x232011c03b025a 0x18c096802f02f2 0xec52f82b30f46) (w 0x4ea011c0230856 0x4fc018c66f02c2 0x8e01d802300cb 0x297c36b842b0165))))) (q (q (q (q (w 0xce401d812d0276 0x58433740678046 0xbc059c13f0123 0x1c7a033c03b00ce) (w 0xec01840d386a6 0x274c1e581ae8063 0x3fc00280bd0936 0x4b4018842b01b6)) (q (w 0x30c24d40fd80ce 0x10ac1e180ff01fa 0x14096803101b6 0x204389403180ce) (w 0x2f444588e08187 0x4fc03380db01fe 0xc4096803b0566 0x1c6c18f893880cf))) (q (q (w 0x101406d80050fc2 0x10dc38f84310e42 0x19c0118a5f084a 0x8e01d8031027e) (w 0x16c09380bb038d 0x101418d403180ba 0x126c4b489d280cf 0x4b424f40db912a)) (q (w 0x24601d809081fb 0x3fe07f803305bd 0x1c4408fcadb0991 0x5840f280b10e1e) (w 0x24601d80911172 0x10ac09685bd0935 0x24409d86d70f5e 0x20741e540918076)))) (q (q (q (w 0x2c617e836306ce 0x496180847b0e29 0xc84092851b0e39 0x2c2092c32d0046) (w 0xacc0968403016a 0xec09f87a3084a 0x143c0f5808a8163 0x43c09182a90226)) (q (w 0x2c407c80d701e6 0x1e5c09282b3025a 0x24409f87a306ce 0x314232408b8076) (w 0x7a438640b18802 0x1c3c058871081e7 0x4fc092808b129e 0xec389803b0122))) (q (q (w 0x24601d87128117 0x168c47b83a701fd 0x13ac2ab87231276 0x10641788b0d110a) (w 0x136c34486a1090a 0x1c8402c84bb05c2 0x4fc05e8a5f025a 0x2c638d871f0566)) (q (w 0xac423a85571145 0x8c05889930e46 0x24438c803b0636 0xe941cf87bf0f46) (w 0x4fc52f87110732 0x2c604583810076 0xe8c09d81490dad 0x22e01d808b0162)))))) (q (q (q (q (q (w 0x2c6444831507c9 0x4b409d869114bd 0x22c07e40f98076 0x3fe3fb88a681fb) (w 0x35c07f8a310e1d 0x183c01183b101ff 0x1c3401d871b069a 0x1c3401180fe824b)) (q (w 0x4ce013871881ff 0x1c740f5823b0e1e 0x2402e851d011e 0x1494386812501fe) (w 0x4b41a685fd0c1e 0xacc04580f90046 0x3f438d87210e22 0x145c1f340ff8076))) (q (q (w 0x3fc39084050e36 0x22c01d80f90166 0x3e601d80648167 0x3e4045812d0d21) (w 0xb843508b0c81ff 0x49639085590e36 0xfdc17982b10ea5 0x144c38f41798ab2)) (q (w 0x496391812502fb 0xef411484bf05d9 0x13cc27a80290aa2 0x6a4349871d0946) (w 0x49401d87210ab2 0x1c8c39086ad02f2 0x1c5438d82e10d42 0x3fc01d87110166)))) (q (q (q (w 0x130434f8550824b 0xc0c4a7870f045a 0x13bc27888f30602 0x137c1ce86710946) (w 0x1c620d7c4a30686 0xe2c06141e581fe 0x1c5428f870d03ca 0x6bc38e803b0166)) (q (w 0x6a434988770e42 0xec38887150e36 0x30e38f80b301f2 0x1c745bb819713dd) (w 0x1c6c0d488770a26 0x82c04741af8e2a 0x27c1b682db069e 0x137c0cb84eb0e1a))) (q (q (w 0x1c74251834316ee 0x18c38a8711025a 0x24ec4ce82b314be 0x30c212842f0f46) (w 0x6a443b8125035e 0x3fc15987110e36 0x3e4059808b0076 0x24ec28b8416813f)) (q (w 0x4fc21882b3085a 0x2ce01d812d0a7e 0x31406e84650e1d 0xd43bf80c38882) (w 0x8c05986a705f2 0x4fc2188a5f0566 0xd601d812d0a7e 0xf22059c0230185))))) (q (q (q (q (w 0x2dc41988871286 0xacc01180b301ae 0xec09f843114be 0xbfc0558b5e8167) (w 0x35c05b883307fa 0x24b418088588187 0x19c407b83fd0802 0x1e438e84a3073a)) (q (w 0x10b406180090a3a 0x297c15980230166 0xd409f84310e36 0xec096853f0e22) (w 0x23a01ac08b013e 0x43c02d81c70226 0x12d42c3405b80ba 0xa1c1d9871d09d2))) (q (q (w 0x70404780831002 0x4841278165038e 0xcc1dc80ab015a 0x4b42b983fd0802) (w 0x1c01a808b0046 0xec38a80b701ae 0x23e1a386ae80f3 0x148403c84310e42)) (q (w 0x1c8c031836906be 0xec49d82ff0e22 0x1e622780351066 0x62204fc42f1285) (w 0x5e404187230a0a 0x6a438788071002 0x4b427581cf0992 0x2ce01d82a90046)))) (q (q (q (w 0x191432d83750e31 0x2cc1b6833f0446 0x1c8420187150602 0x2ac054803d0e22) (w 0x4ac21584310202 0x1e403180c30246 0x22c096809f05fe 0xd441980d7000e)) (q (w 0x295c2b9403d816e 0x297c21583091396 0x8c01d812d007a 0xec06b808701ae) (w 0x7dc0ff819e807b 0x8f43b781bb0abe 0x8b42d78475062e 0x25bc25c82770e1e))) (q (q (w 0x1c7c2c582b1089e 0x1c6435787210a2a 0x2401f87110562 0x1c8c2278023007a) (w 0xd418d896b1276 0x1c4c01d80fd0566 0x13409540798076 0x132423282a9018a)) (q (w 0x4c02f404d825a 0x13412c885d020a 0x3a41f4870f045a 0x2402e803f0e22) (w 0x297c1598023007a 0x3f41a6860f00f2 0x262402d403f8076 0xf2c05e810f049e))))))) (q (q (q (q (q (q (w 0x4b406e827307fa 0x2452f82b30116 0xec011803d01fa 0x24a01fc03f00f2) (w 0x10ca026c033030e 0x4b4383812b0226 0x23a02dca5f0566 0x16c49d8723089e)) (q (w 0x1c84388842f0116 0xf4004805d0862 0x10ac52f82b30046 0x1c8a02dc03b007e) (w 0xacc227893b0d72 0x13ac2808b6880bf 0x17c1b687f50062 0x4b40d48877100e))) (q (q (w 0x297c159805d0e22 0x44c38a80318e1a 0x22c1d8805700ee 0x1c84212842f05fe) (w 0x8c01e80090862 0xec01f842b14be 0x5e202bc05b0552 0x17e01d84eb03ce)) (q (w 0xacc02e805106d9 0x148c018405194be 0x17c02889a3023a 0xcc07d89890e46) (w 0x15c290808d0e2a 0x1c8402e805b0552 0x297c388800905fe 0x109421784310566)))) (q (q (q (w 0x4b401e803f0856 0xd404580230076 0x482018c03b00ca 0x286a01ac0bb058e) (w 0x2408581a51546 0x57c03082cb03a2 0xc4011812d02c6 0xec52f82b3027e)) (q (w 0xd41398a1a807b 0xeaa01fc12d0062 0x10143684051843a 0x1c8c09f84310e42) (w 0xec1598031059e 0x13ac16e82f280af 0x15643b0871d0692 0x16c45e872080b7))) (q (q (w 0x4fc01980510e3e 0xacc52f803d02ca 0xbf42b7803b025a 0xa1444940518e46) (w 0x13202dc13f12fe 0x16c05e82ff065a 0xb3c02b80510e46 0xf40b2803f0552)) (q (w 0x42c01a8a5f000e 0x4b4018813f0566 0x1154384404d8076 0x15c42ac86af12d6) (w 0x17c142872080bf 0x13401b82e10d42 0x14402d80bd05fe 0xaa4167872300ae))))) (q (q (q (q (w 0x5940038a5f007e 0x4fc159810b006a 0xf409680310076 0xdc0c38054806f) (w 0x42c01a81650066 0xacc09f8031025a 0xde01e803b14be 0x59401981871105)) (q (w 0x35c05b80350246 0x4b401b80090212 0xacc09f80310046 0xd601e803b14be) (w 0xbfc0b28239015d 0x35c05b89430066 0x243d1877f0212 0xf401a805d00c6))) (q (q (w 0x4b409f82b314be 0x2601880230076 0x1b5a011c8b90dad 0x1074215849b021a) (w 0x24096803b0122 0x10ac24f88b501b6 0x2401d812d083a 0x15b438e40098122)) (q (w 0x4421f40318e22 0x12429d400f801e 0x68c3864011808e 0xd607387168067) (w 0x1c7a01bc3731199 0xee38987210b76 0x56201ec3930871 0xf04014403f93a2)))) (q (q (q (w 0x1c5c41887230e3a 0xb8431087508053 0x1362e18174808f 0x276a028c0670e2d) (w 0xbda02ac46b029a 0x13202bc38308ba 0xba415682ab03fe 0x5244ed813a809b)) (q (w 0x15042c7405b825a 0x17e19b802680bb 0x221c0b5816708e1 0x106427d4061866e) (w 0x13ea031c689082a 0x20245098387082a 0x17c38640658716 0x1e943e1804c80bf))) (q (q (w 0x18843c28733045a 0x1361ce85cd05c2 0xa342708b270a75 0x1724342869d0aca) (w 0xe7434a82ab055a 0x60c0c083f080cf 0x128c249815900ce 0x1de0a681d280cf)) (q (w 0x1e60bf84ef05e1 0x1eb2043c0e1004d 0x18e170880900c6 0x2438b8411025d) (w 0xd5c20287e08117 0x7fc169408d825a 0x246023878e811f 0x24a2049c76f0f11)))))) (q (q (q (q (q (w 0x27e47388a30772 0x2ae0b384b90b9d 0x2be24e88bb076d 0x19fa01ec4190079) (w 0x2bfc11083f305b2 0x115c14782588167 0x1c6c0b8834d0c1e 0x2dc0068074816f)) (q (w 0x2b6c08380b30e1a 0x2141b780970e22 0x2cc1f5870c812f 0xd3430787110e36) (w 0x25e3888adb012e 0x2ce067866d0bad 0x9b204bc521012d 0x147404b80318062))) (q (q (w 0x164c2518aea812f 0x123402840b78e36 0x1461118665063a 0x59421c8279057d) (w 0x80c10487b51232 0x1c3415482f5041e 0x25da05dc56d0992 0x114c17786f5089e)) (q (w 0x1ed438f8abf091e 0x186a05ec2e10d12 0x128c0b880c3837a 0xe74338871b0b26) (w 0x35e0cb83a110ee 0x15a427185570a89 0x21dc2278443088a 0x19dc39040db8742)))) (q (q (q (w 0x36c22980510f6a 0xaa40cb858501ae 0xd342e9822d1642 0x145438f40518e22) (w 0x1443918861016e 0x8b405d826d1642 0xd342e982230cca 0xe8443b839d0d2a)) (q (w 0x1c7436387190e22 0x1292028c0970a3a 0x122204bc5d7162e 0x18c30e405180a2) (w 0x114c22785850fda 0x1bd428686e080c7 0x1c8442b846110aa 0x2ee39182e10d42))) (q (q (w 0x1c7c2c580630aed 0x135c38c87150e36 0x8da031c51300a2 0x37638b80db8b16) (w 0x3862c5897108a5 0x16041dc81110e2d 0x183c11685590b7e 0x39e1ce8695069a)) (q (w 0x1b82031c51b00c5 0x172207bc40f0506 0x233c31b855d09e2 0x13041aa855107a2) (w 0x202450984bb007a 0x1c7c390822d1062 0x199438887150e36 0x19c417086890446))))) (q (q (q (q (w 0xe8443b839d0d2a 0x1d8c094876881f3 0x14407c871c81f7 0x3c1dd40fd80c6) (w 0x235c38b81f30816 0x15442aa85570772 0x20c4202819b06aa 0x1c7c11688091426)) (q (w 0x191438887150e36 0xe7434a82230cca 0x3f407fc3a110ee 0x3f603180510e3a) (w 0x3e2061c0c30fb9 0x3f438c40f981fe 0x642f4831281fb 0x41611186451556))) (q (q (w 0x1c844048a13007a 0x199438a871f0b16 0x3f41f484ab0446 0x37402880630e3a) (w 0xc9c51740dd80a2 0x162c4048a13020a 0x191438e87150e3e 0x41e25582230cca)) (q (w 0x1c7c08380f71011 0x18c02880dd0e2a 0x27ba028c71901fa 0x1c6405d858501ae) (w 0x2c8205dc71d0e22 0x8b428c870d016e 0x2ec33b87110e46 0xe842e9869510ee)))) (q (q (q (w 0x145438e834d073a 0x35a028c05100c6 0x1a541168487016e 0x18e1d08877073a) (w 0x1fbc05040b78a2a 0x1b438a87210e36 0x14438740bb8cee 0x12ec00b405180da)) (q (w 0x1c5c18d871b1062 0x111c1e8845f080a 0x1ed437a83950d92 0xdbc0a881470d8e) (w 0xe7433882230cca 0x1c6a00bc71f007a 0x5c15f87e10a42 0xc200bc71f0e42))) (q (q (w 0xc6388814b15b6 0x228c38d85571561 0xe7434a842d0636 0x1bd40a38291007b) (w 0x1ed4364848f080a 0x1c7c03680310d8e 0x88c3328711045a 0x14428e8719002e)) (q (w 0x123c54780bc802f 0x3842c5851f0e1a 0xc600b871900a2 0xc4028814707c5) (w 0x106c0824051802e 0x12ac02886e1081e 0x1c5438f880901f2 0x5c38c858b08a6)))))))) (q (q (q (q (q (q (w 0x144c00bc0310e3a 0x1bd415a811e8063 0x146405b870c80a3 0xc4388871d002e) (w 0x1c4403189ee802f 0x1f9c20284da8063 0x7ac488863a80c7 0x22e421a855306ae)) (q (w 0x2de390871f0976 0x5b40f589110525 0x27ac2a9855d02e2 0x2dc05080eb0aea) (w 0x1a24350860f0ba6 0x1b411682e1069a 0x18c38a84d70e22 0x1c8438f871b0976))) (q (q (w 0x47c438877480c7 0xfd42ab85490dea 0x101438b80c50aea 0x1a8432d86710d2a) (w 0xe743f0833b0656 0x1c4411682e10446 0x1c8438f871b0976 0x18c0aa814f0dc2)) (q (w 0x13c419387e480c7 0x98c1c082f114c2 0xdec2ad855d0e2e 0x5b447980790aa2) (w 0x1c442ca8831045a 0xb84344871d0976 0x21dc1ce86950ce2 0xfd203cc71b0742)))) (q (q (q (w 0x20c4116885d018a 0x1a54338834d0c1e 0x14c38b80b7873a 0x1e40aa87e1080a) (w 0x1c6c39084bb00c6 0x32a031c7110e3e 0x18c00b40798826 0x2afc50584a6817b)) (q (w 0x258c07bc8e501bb 0x2aa207cc0c10e36 0x10a405889930232 0xb601685108163) (w 0x2c407b40fd8e2e 0x3e40a78adb01fa 0x1c4438d80c10742 0x1c5c41885d681f3))) (q (q (w 0x1a5438d87110162 0xf52058c0f9073a 0x10a420083f9014e 0x153c51787170602) (w 0x1b1c0588715071e 0x1c7c38d871d0182 0x29e07c82230c8a 0x34a058c017017a)) (q (w 0x2c405ec2e10d42 0x20c442b89e281f3 0x28207ec7110e36 0x1b1c08c80eb0876) (w 0x29cc1c7849d093e 0x1c5425d83db0702 0x1c7c38d87210e3a 0xd6c02840a180da))))) (q (q (q (q (w 0x1bd42e380f6820b 0x414391871b077e 0x1c8c380865b0e22 0xb84356834d0ba6) (w 0x53c02840f78e3e 0x1c4439180f7020b 0x41e14a86f481ef 0xd84015410986b6)) (q (w 0xd44202842907a6 0x2bc24d881f0dea 0xa0422782a905a2 0x7ac0fe841f05ea) (w 0x1b436387a7071e 0xae38a86e10e3e 0x171c1ef844f0319 0x1c7414181090056))) (q (q (w 0x53c083402b8e46 0x1c44391871d0056 0x174c111865b0bb6 0xb843568689069a) (w 0x2c407c802b81ee 0xc438e40af802e 0x3f2018c0af0a26 0x462057c39d0d2a)) (q (w 0x94c2f680b19456 0x1c8c028871081ef 0x3e633b80f7029e 0x98c07589690c7d) (w 0x10d41ab8ada81fb 0x3f438b8205005a 0x1c84388851d0742 0x3f4073872281fb)))) (q (q (q (w 0xc2073c7210e22 0x2afc18241078a36 0x1c9413141098e1a 0x236c3f382050842) (w 0x5241cd82048217 0x42c39182950dea 0x22cc5048b2a8217 0x1c7413180eb0702)) (q (w 0x43638a82230c8a 0x2b6c3708279031d 0x196c116891b0676 0x42c08687170446) (w 0xd342e982e10d5a 0x1c8438e82230cb6 0x12c4595410d8e22 0x42c38a810d0e46))) (q (q (w 0x1c74390871f0e22 0xd342e982230cb6 0xe8443b82e10d5a 0x43e2918108821b) (w 0x17f408681570a42 0x5c0838111869a 0x7540d841078062 0x20e0ea80828227)) (q (w 0x8208ec1d50f9d 0x28dc386402183aa 0x4863fe870c823f 0x1c32091c1d5048d) (w 0x18d438641258ffe 0x4ae110870c8253 0x1c32097c5eb0e19 0x74386414f830a)))))) (q (q (q (q (w 0x57e520870c803b 0x1c3203dc07b0e19 0x1a1c386416d8416 0x5ce0ea817282eb) (w 0x1c320adc1d502b5 0x3c4386417982f6 0x5ee57f870c81e3 0x1c320c0c2d70e19)) (q (w 0x1843864185861e 0x4260ea810880c3 0x1c7a0c3c0090e2d 0x1c64390871b04b6) (w 0x215c4fc4189830e 0x1f64039859c831f 0x27e4016855715b6 0x161438c818705c6))) (q (q (w 0xb61ce86950742 0x11dc3708a3102f5 0x1c8c02881870782 0x183c38d8711005a) (w 0x1c641ce864d069a 0x4943f7402d802e 0x1b4419587231686 0x8b40c3812d081a)) (q (w 0x40c16a8128824b 0x49439082831232 0x49600b87110e32 0xdaa016c51b0059) (w 0x168c17a8a450392 0x1cc2ab885f024e 0x45c37a818f0b02 0x121c08086e10552)))) (q (q (q (w 0x4b4116856d0196 0x10341ce86950e3a 0x1c440c387190e42 0xb600b802d024a) (w 0x8b419582831685 0xb400b8711030e 0xc200bc06d0e1e 0x145c07e402d8a42)) (q (w 0xb4096801712c6 0x63c1ad86f480e7 0x196c2e98695077e 0x88c1a6839d0d5a) (w 0x1c44039872305c2 0x1ce0168187002e 0x258c28b810d00c5 0xd6c39040cb802e))) (q (w 0x1c8c14a810b0dea 0x4b4388871d0196 0x88c32d82e10d5a 0x5c039834d0ba6) (w 0x4b4073402d805a 0x1ce2898017020e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(4,1761313),(7,58830784421895),(8,58830448975883),(11,15033966778),(12,14315155339691296497743),(13,1139534413333717165),(14,102814068359201),(15,111834272426525269655289906),(16,69520097640877802478755887),(17,9335065916776777981985),(18,1139543211910078497),(19,1035928528602734689),(20,1135035763319955535),(21,623997044287575776218175717431),(22,113812407009335),(24,1035934029649993760),(25,102815948431406),(26,126458200178776),(27,896306371543924375888534757391),(28,139102583791803),(29,9150666030030133067808),(30,75264487762127121200832562),(31,1747432393037701152),(35,68723839295520),(38,594280738806770207593769426976),(39,972895731106144394),(40,85770296057911),(41,136349643120727),(42,1139534414675681425),(43,12987070831176561827872),(44,9150666050926625734753),(45,8302025738899659399201),(46,8634112167667311665194),(47,69521167565563016778620974),(48,487322569096890848313995936134899067314222),(49,626472622134691633110680289335),(50,61151627521332319459823603763085172768),(51,7342539321923554608830255469125664),(52,435806883542358030672054009992),(54,1581239),(57,1117021913157681207),(58,2877773149089082458118),(59,76473413581746696365514897),(60,66526292402201),(61,435807185773817442327222870062),(62,1008920128266493985),(63,5111761502069724527681245322559536),(64,9150666050919712956463),(65,927820147581829167),(67,8486470648441726771297),(68,8634112159971266789426),(69,66528037380129),(70,76472859832590134133186593),(71,1441214007527940128),(72,9298212913740897542176),(73,76170812597398444479758378),(74,109416273105244930240413738),(75,916107669368928827742095630342),(79,7505108120034717828284770453880930),(80,623996742056138889710318239937),(83,626472924366146536767973965879),(85,127000640020519),(87,9298276034515498909751),(88,1135030815987859612),(89,7504754027470264956863247135424522),(90,14228807835),(91,70730130409226750648606775),(92,85772108693537),(93,76473450457214399169437868),(94,138555110064358),(95,37783101309046414865981457),(96,1139547610023469201),(97,492788352769614011234948763533201547542566),(99,139103053250593),(100,69521204589671502216544456),(105,1693492015001370854),(106,1085491220019945625),(107,70730646508234894739955759),(109,9150666037726714454048),(110,8855364976075572961327),(112,9298240000219310465056),(113,69520835506133846121111594),(114,1085491218744877209),(117,1013428126611669137),(118,103372345069028729326846104),(119,8486475169637500330190),(120,8707705471039519727662),(121,792727004046802990),(122,145657968840491532117740717651911742996490),(123,1135044011470102688),(124,9187564039925564653623),(125,916151800548438126794470178866),(127,41377089726535842166114838651278385184),(129,123155772538913),(130,8301904116416455860279),(132,91282754872015458260877359),(135,91282754872029203498746000),(136,614090803668842175818452385847),(137,1053936882281431087),(140,15101305032),(141,131954281414688),(142,1053958323831988271),(143,968374537145081902),(144,869289846577012782),(145,8486470650642897723439),(149,869298092914122798),(151,869297542956982318),(152,1441187618846122009),(153,1035951071879544953),(154,85771571175457),(155,139104395862189),(156,53331683188765),(157,105563317993505),(158,7084391982655930638369),(159,123158188458017),(164,123708950945945),(167,842270998195691566),(172,4362469408),(173,76473192036149335736811567),(174,222104838832168),(175,80274080784430),(176,123709487816849),(181,950361788238839958),(182,98967925956654),(185,76473450475217251531636783),(186,1139534413333635118),(187,6125540256393235927987932551790632),(188,824250549150687278),(190,1925232),(191,1630361895557537869),(192,1121519465470050350),(194,1008909125230641185),(195,704545),(196,1117024664420089889),(198,12766200854579981811771),(212,3408064),(213,175926223011888),(218,139104395567159),(223,1053968769124950074),(225,1139513522277163178),(229,2007257),(230,123708481151121),(238,11142342363015744405542),(252,1085491215993086097),(253,123624471480745503207333920),(259,190221686333466),(264,56628808704047),(265,108203325476540737525571663),(269,1441290432110084144),(271,1441214007528095791),(273,428),(277,68725986951200),(286,62129386946608),(288,1558374127755821082),(297,1121528813467205789),(298,9150666053128802877545),(304,481941791152136206),(306,8855504637148823773366),(307,32340795046248860879224838),(310,1695790),(311,1666390692912095282),(318,139104932995244),(324,1892430),(331,9334899244553942073369),(334,7121285483449277431961),(345,123158188490785),(350,37478951172067865624117276),(351,136349643186265),(368,413),(371,206716307144792),(372,175926223011872),(373,11806425149670160719904),(374,206716307144808),(375,1657386792527724592),(379,1585320401323032608),(398,53332488683552),(402,1666470417235894322),(407,563012083009773610),(410,138555176919241),(416,7018540703383010556353637383290886),(418,1121520016703504534),(421,8121122904),(422,432),(425,1693492015001288817),(426,1630361895557636173),(427,1139534415279685789),(430,198465338834984),(432,117659959230487),(434,9335065914028267380889),(443,1504246261309063182),(444,1504246261309030414),(445,1666460520423284786),(446,1666460520424325170),(450,1837530776011939919),(451,12987052816778052313120),(452,869298094256513184),(456,4169401058205087784992),(459,129205167022126),(462,420),(464,416),(470,424),(474,1121501872613720097),(479,14021083914122044071965),(483,13577884607723579703375),(490,8855450581309045489808),(491,12885393440),(494,563009332015751197),(495,9187491979582747443345),(496,128656685629522),(502,12618608887587232473170),(503,9150269674231335542871),(504,58830852251686),(505,136902150955153),(509,123155504037921),(515,1117015858796429344),(529,1558304301116940314),(534,136903627759817),(540,53332220182560),(543,58830784872486),(547,12987052816778589241376),(548,1080992560946405475),(549,7785431122),(550,190221015138330),(552,70730646814520904912470075),(553,53332488618016),(555,463901001343385614),(557,131957099831405),(561,43435675926542),(562,3959873558),(563,2535600813684069037527286506037300),(566,941321049181347888),(572,14020088509751603503133),(574,111225344855148633803726895),(575,3948067150369521066031),(577,138555108810802),(579,481918149437308975),(581,35738154827808),(584,1540357530760888342),(585,4362567712),(586,15435915363),(587,108208011521560239842902054),(595,463901001410535438),(598,37480648475195075696345126),(599,9298240005718076661856),(603,436898097961115674),(607,36573880323514957748928556),(608,13208413748962376736809),(609,32989308600346),(613,463918595677175822),(614,508963937799495697),(615,871585959134056320822714048544),(616,123158255870139),(617,226503757791264),(618,1630429516126609450),(620,123708548259985),(621,8121024600),(636,37783396483989687744757812),(638,13356005721448725143631),(641,35737282281489),(644,3506368),(647,4362567728),(659,463901001410535466),(661,32439284351002),(667,13577938677313427013680),(668,463919145969901590),(669,58830449360938),(670,62126769430560),(672,59380809195562),(678,1121502422705201312),(681,13577884581332616077360),(688,1135043461243609148),(689,868398),(694,481917599413035034),(699,138553498140704),(704,7785340978),(705,206716575621224),(709,131955220553809),(710,59380809392170),(712,303),(714,13208413754460539248678),(715,1053968771003670583),(716,1085473625619013777),(722,103908211294240),(724,487304290122605574295806762269036482232358),(732,76473745654655874680357037),(738,222652312666118),(739,1121520013012082833),(740,224853617901608),(742,3449143),(745,3547451),(747,1666385744035799095),(751,3350817),(752,216057524879400),(759,3186987),(761,164378196393990),(762,1139547610761617589),(766,3547439),(767,3186995),(769,218258695880776),(775,3547447),(781,13208332681418425950255),(782,12953419896),(789,3547457),(792,911161652310523858267926855728),(793,1441220604597854256),(795,224306009833544),(796,9187491972433707212945),(801,3481935),(802,3514703),(807,3514711),(811,4612194978516896579613),(813,3514715),(814,1558374128293625882),(817,1013430876330533017),(818,3514721),(820,8633940977004730507328),(823,105563586494497),(824,3449191),(825,3481959),(827,139104932995265),(831,1135043460572839968),(838,131954280620064),(839,75263934238194521875161121),(841,3416435),(842,3449203),(849,13356577748428912345167),(861,68727597793372),(869,131953676640288),(872,8389599320),(875,105563586428961),(888,8597218685024632193230),(917,12987070831177165439005),(936,1441220604597854240),(958,131954281414705),(972,12618036865563303231567),(978,66524815949856),(979,4612194984014454849553),(982,544988887400448032),(983,132506251927705),(992,11142297321521979711530),(996,11142315338119512449038),(1006,13355929156955920621615),(1008,66528037625944),(1009,1135043461646254168),(1010,3099395317540793450536),(1012,1139534414675706009),(1017,3481903),(1025,136345952133207),(1028,508960090113040416),(1031,1139516821147631770),(1032,1139516821147566234),(1036,3416411),(1048,15704318051),(1050,116010692018355),(1051,3481969),(1060,12550840474),(1063,1918659564040838266886),(1064,32340684347767820887670790),(1065,129206173646957),(1067,16913465461),(1069,9335174003719671300266),(1079,3481963),(1081,8855365002463449587776),(1083,3416427),(1091,8486470663288824971398),(1094,111225787599529898595065903),(1100,136904298930380),(1101,1135044010866049236),(1102,1693422187488927769),(1103,1053968769527603264),(1104,931042135330241528719900909616),(1106,1914056233065988110),(1112,118210788769938),(1113,1504261104783187982),(1115,190221350682650),(1116,139103321661585),(1120,139104395559032),(1125,8855450584058294812829),(1126,13356005721448725102666),(1128,936862535234707471),(1130,1139534415279661201),(1131,75264635318065312367788238),(1138,1925166),(1142,75264635363109005894017224),(1143,1121520017039089872),(1144,130307229155533),(1145,13208413754460270772294),(1148,1414216049263861810),(1149,869297544366366874),(1152,12322906970383876218897),(1155,916151800548483178192161341490),(1156,1085491220019650705),(1157,123708816728209),(1159,1139540462862344379),(1161,1139514622124163105),(1162,130304208887976),(1163,136902151143596),(1164,16711688364),(1165,1558374127755780122),(1168,563003285104230429),(1170,1139544860908806301),(1175,111230473644551600941629537),(1176,75264118786712700137881800),(1183,1139547061006074073),(1188,118761685942470),(1194,1053968769527742514),(1195,842273197286178962),(1202,1058452027854921882),(1204,14430118089),(1207,1135044010866090200),(1208,16913268829),(1212,1139539913106481325),(1213,846779546498138282),(1223,53199119357155448965939336),(1225,9335174029561080512725),(1229,1666400588180938805),(1235,9334921798840191492241),(1237,76473708756678421285077164),(1239,188022394642454),(1240,12322934001327489499150),(1255,11806479223652350337056),(1259,1819489987075645487),(1263,103366643761299),(1264,123155772473377),(1266,134702389682322),(1269,170428262178854),(1271,1974318),(1275,1666395640982986834),(1277,164380478373928),(1278,94912114091322507063074863),(1284,79170139185167),(1285,113259361722383),(1289,12987016787981905813536),(1291,17531121683048928624328710),(1294,1139547061005811892),(1298,9335151508261589835914),(1301,1135030814645682332),(1304,1396172513293557807),(1309,9335151511563211866284),(1315,1441214007527989280),(1318,132503232192657),(1322,1085491219280551951),(1327,123158188392481),(1330,1711436585998188573),(1336,106113677393936),(1337,869283246352506959),(1354,842273747646120104),(1355,1135039055613829232),(1365,15704121419),(1371,9335169525961721348268),(1373,118209782145048),(1375,131951059410991),(1380,126457662332999),(1387,1139516821147631786),(1389,10469466139),(1393,1824026575072108616),(1394,747805852612901954708832616486),(1404,13577312602188029632529),(1415,891425031574052344718489354278),(1416,136902151078056),(1417,9187491980133442781341),(1418,1121520016233332893),(1429,1892398),(1447,136905573605465),(1448,1139543211641364653),(1462,936862535504150543),(1464,13208350699117684908079),(1465,139104395731117),(1467,1630361895893065770),(1471,9335151511563211907253),(1472,15975961310911032246286),(1480,869297544030847121),(1491,1974350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2501643 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x5c33b851b014d 0x10a407640cb80e6 0x2c5419a81190936 0x1c44036828300a2) (w 0x32c39182230c9e 0x1c8c0828073002e 0x14638880170196 0x2ea031c063002d)) (q (w 0x240168063036a 0x14405740318062 0x44400b40318062 0x1ce1c7890080c7) (w 0x18e02880630061 0xc603185150061 0xb402885910211 0x5c06080a71656))) (q (q (w 0x48458840638062 0x171c36380bf0502 0x1c7455583dd0dea 0x29e391845b0e3e) (w 0x29c53880bf1655 0x1c7438a871f0e46 0x14401684810e22 0xc400b80630056)) (q (w 0x1c3c018801701f2 0x235437a401780da 0x1f8408d82af080a 0xae389871f0926) (w 0x4b41ab80c70935 0x1c6c10888e4805b 0x5c38940318e22 0x68404c85f280a3)))) (q (q (q (w 0x974021800d0372 0x129c3e089eb04b2 0x360fb821f02e2 0x226409d890b0cdd) (w 0x1c8a016c02d087a 0x5342e34047808e 0x4b4589805a80c7 0x266070871880b7)) (q (w 0x1c8438c840d0075 0xee01d8718814f 0x18ca018c51b0061 0x18ac30785d313fa) (w 0x5bc12f40bb8562 0x2ac1bc40bf819e 0x12ec05b40ab83c2 0xec38f8717080a))) (q (q (w 0x1c8438d8711014e 0x1c7201dc031002e 0xec018871901fe 0xf42028390814f) (w 0x1c4c38f837b0e2e 0x8b401d80170e32 0xc41ce86950e22 0x128c2eb403b814e)) (q (w 0x61c38e871b0e22 0xe7434a803b007b 0x1943c1403b8062 0x1dec3c5878d0eca) (w 0x19617086890cc2 0x1e12026c04d0f0d 0x10b447640a78892 0x154413785570e2e))))) (q (q (q (q (w 0x14c42d285a2816f 0x10c2118377089e 0xf142ab80f50022 0x19142aa8551079e) (w 0xe7434a82230cb6 0x13bc27884eb16ee 0xe8443b834309be 0x46c02a88f88023)) (q (w 0xd342e98051002e 0x306388822d0076 0x114405b85590eb5 0x1d543ae8757113e) (w 0x215a065c39d0d2a 0x1c6c2518551016e 0x32c048839d0d2a 0x5c12b803b045a))) (q (q (w 0x2de38880310182 0x1f92060c42911ad 0x23cc260855d0606 0xee41e780c10eb6) (w 0x15542ab84f109de 0x227c2288669003e 0x1d543ac874f0eae 0x1a54116867104ae)) (q (w 0xac39040cb873a 0xae12b804d002e 0x155c01580c10b2d 0x12542aa85510772) (w 0xe7434a822d0e3a 0xec38880b70196 0x1da015c0170062 0x13f43ab404d8552)))) (q (q (q (w 0x1d543ae87590e9e 0x155c06088568197 0x165c2aa85510772 0xec1ce8695092a) (w 0x2dc0658091045a 0xac00b83a110ee 0xf2015c7110062 0xee018839d0d2a)) (q (w 0xaa01ec37b030d 0x28c4049402b8076 0xaa01dc22d032e 0x137405940919656) (w 0x119445b804b019a 0x175c111865b0a56 0x12e1ce8695030e 0x134a049c0170d19))) (q (q (w 0x14f402840b383ee 0x3060498090816f 0xab40668169109d 0x10423281dd0556) (w 0x1a5404b804a8083 0x1f22025c187073a 0x65c2b684870082 0x2fc2fe81f70096)) (q (w 0x61c1a6860f045a 0x12ac02887110e3e 0xae06080910056 0xaa020c3d3097d) (w 0x145406b404b93de 0xac38e87110b0a 0x131a048c04b0062 0x7b43e0409786ba)))))) (q (q (q (q (q (w 0x6d446040bf8326 0x65c0b880c28183 0x19c43ab8755113e 0x30e1ce83a110ee) (w 0x2be0188091015d 0xba40ac82b70b51 0xe7433882e10c42 0x1d143a68171017e)) (q (w 0x5c3a3873d037e 0xd342fe802b0a52 0x1f7205fc0310122 0x227c06184870b12) (w 0xe8443b87570112 0x2ec3c74089845a 0x12c05f80890076 0xd3430780af0ae2))) (q (q (w 0xf40188091002e 0x8b4018839d0d2a 0xae01585150e22 0x23429b40318e1e) (w 0x1c7c25d86d70efa 0xf603e81328077 0x19ba025c09304d9 0x12ec29b808d0fd2)) (q (w 0x1c4c38d81f7007a 0x1a24096871f0e42 0x1474018804b05c2 0x148428b801704da) (w 0x4ec02a866e807b 0x1a3a02ac12d0fd2 0x9dc09f408980b6 0xf40258031011b)))) (q (q (q (w 0x12c3898089002e 0xf628b803d002e 0x2392025c4f50fc9 0x17c38b40898126) (w 0xf439080db1656 0xc8c0fd863680bf 0x1c6c4188355013e 0xb84310871d0e3e)) (q (w 0x1a4c59583d1080a 0x2024229815910ee 0x1c541c580170352 0x1c4402f871f007a) (w 0x22401880510e32 0x103c13b86e08113 0x1c5404487171012 0xf438c805f0e3e))) (q (q (w 0x14438f853d0062 0x22e4118832480a3 0x4c18380530682 0x124438b8497006a) (w 0x1a4c40c805100c2 0xeb433986430352 0x1b1c01882230c9e 0x1c5439084bb15f2)) (q (w 0x1c4438d82e10d12 0x5c389871f007a 0x4c40b086f48027 0x4c06284911576) (w 0x1a243278af90d8e 0xb8411184bb0c42 0x1c4438987150e3e 0xf4028871b0e42))))) (q (q (q (q (w 0x1c72009c031002e 0xc040b388e5087e 0x10a41a2840102d6 0x17e02880130062) (w 0x1c4437a83bf0e45 0xf54378889a80c3 0x10a403081611196 0x1c42030c03d00a2)) (q (w 0x23bc227846b031a 0x23944c983cb01de 0x196c02f80df00c2 0xd3411186ad0ba6) (w 0x10a401e803105c2 0xc638d80510026 0x246a02fc0170235 0x1440318adb11ca))) (q (q (w 0xc4111865b0e2e 0x1c4402f8013007a 0xc61f787208027 0x4a028c4d90399) (w 0x1c7c05b8b2b0126 0x23940d980f28027 0x57c0b6817900f6 0x1c3c13480050006)) (q (w 0x164040812d0056 0x4fc1598a5f0b16 0x4c015870f0e32 0x5c390803d0e26) (w 0x61c02880308007 0xe00180130e36 0xb840018689078d 0x1c6c25d803d0e2a)))) (q (q (q (w 0x143a001c0170e42 0x13c426281770556 0x7dc23e8197047a 0xeb441b87f31656) (w 0x1c642c5851b0e3a 0x1c4c38887210056 0x12ac01e80170e2a 0x146c001405f8006)) (q (w 0x6ac026821a80c3 0xb8431087130cde 0x86a026c0170026 0x2cac0fb804d1172) (w 0x17c03082e10c42 0x13600180170e26 0x1841d687f3021d 0x1c7c01e8003009a))) (q (q (w 0x13600b808c8007 0xac009870f0006 0xac026870e80bf 0x17c2e383b4809b) (w 0x1c3c001812d002e 0x4ea02fc02b0026 0xc00b806184ee 0x17c01580130e1e)) (q (w 0x594010898e8007 0x140018a4d04e6 0x1c3c01780d904d2 0x1c3c01389ef0056) (w 0xc3d787190056 0x145400140138e42 0x11a009c0130043 0x1c44001890908d6))))))) (q (q (q (q (q (q (w 0x102017c0170e26 0x136c0f682ab0706 0x124c203831d0696 0x27bc38c872102b2) (w 0xbc38c82bf0083 0x1c5438880030e36 0x5c3898013007a 0x1c6a009c0030a2a)) (q (w 0x1c5438880030082 0x1c6415f8713007a 0x4c0a28017029a 0x27bc00140138042) (w 0x1c4c28186c6805f 0x4e009802f002e 0x124a020c15303f1 0x1c4400986f5055e))) (q (q (w 0x130a009c0170e26 0x77c26582e50092 0x1764000819500e2 0x17f43cc809b01a2) (w 0x14241a685390c9e 0x2c0c3802b002e 0x1c8438c8027081a 0x1c4c388802b0e1e)) (q (w 0x4c0c3803d0e2a 0x3a400b871b005e 0x1ebc02081348003 0x5c38980030002) (w 0x14c01a40018026 0x4c00481870002 0x60018515007a 0x161428980670e39)))) (q (q (q (w 0x1c442b880030a52 0x6a443b871b0e26 0x18843a88723002e 0x5c389871105c2) (w 0x134009c0210002 0xb407b40218002 0x400180170042 0xa2c000c013025a)) (q (w 0xb140198ab68007 0x279451d40138002 0x70c56b89df002f 0x8600082c50026) (w 0x9e3c3832f0f29 0x1e343c782550b05 0x1c8a015c2e10d42 0x195c3b1402d865e))) (q (q (w 0x1c7c016802f8f12 0x9e0138790807b 0x1063bc84af0b19 0xb8434484bb125d) (w 0x1054025402f805e 0x1cac260822708f2 0x241c54b8057070e 0x1d9c3c28793014e)) (q (w 0x1ab4330802f0e6e 0x1a541d6867305c2 0x216c000402f873a 0x106020877a808f) (w 0x2024c2350001 0x69c000404b8592 0x15e0d68000809b 0x202fc3970001))))) (q (q (q (q (w 0xb0c00040678532 0x1ee14f800080e3 0x2044c2a30001 0xa840004091854a) (w 0x26e16780008127 0x8ca04fc2a70001 0xc0ce40af8006 0xce0198000816f)) (q (w 0x205dc2c50001 0xb3400040bf8582 0x31614d80008187 0x2067c11d0001) (w 0x25e400040d192ca 0x3664ef800081af 0x206dc90f0001 0xc50b40df9022))) (q (q (w 0x3b62fa800081cf 0x2079c8490001 0xc57240f5952a 0x3e6268800081ef) (w 0xaf207ecad70001 0x2e4400040ff8006 0x41e0918000820b 0x2084c13d0001)) (q (w 0x4bc000410b92f6 0x43e47d8000821b 0x2088c14f0001 0x255c000411784ca) (w 0x4760e180008237 0x200ec01d0001 0x244c000401b8036 0x48e49280008243)))) (q (q (q (w 0x2092c5990001 0x203c0004127853a 0x4be5a880008253 0x201cc0390001) (w 0x5cc000413182ea 0x4d60ad80008267 0x209ec9a70001 0xc0c040f181e2)) (q (w 0x5360c28000828b 0x42000c3650001 0x122c43940038006 0x13c40db81b905de) (w 0x39a008c2e10d12 0x200c1f640e78086 0x27dc38e414f8e2e 0x1c7426a871482a7))) (q (q (w 0x21bc0afc19102b7 0x58613688e5075a 0xaa404d82b307ad 0x239401081610112) (w 0x10540bf846682cf 0x1e4c115822705da 0x2a5c48387e3014e 0xb8435087850e6e)) (q (w 0xe7434a83ad10de 0xd34315802b05d2 0x13b45bb8788814f 0x21bc48380fb0a82) (w 0x3ee1ce8695075a 0x51e0a3814b099d 0x894093810d099d 0x198401e86f501f6)))))) (q (q (q (q (q (w 0x53a086c8e505c2 0x240c381278782 0x193c38e810d029f 0x43647280410446) (w 0x13b4278808f01fd 0xba405380fb0486 0x32c1a6862b007a 0x17401383ad10de)) (q (w 0x4340c480278056 0x23940c8804104da 0x7ac03f402b82ce 0x24417a812b044a) (w 0xbc37a8071028e 0x1c8447282e10cc2 0x193c38e8719029e 0xbe13688e50446))) (q (q (w 0x18ac17482a90111 0xeb443780cb069a 0x9b4017818911ca 0xf5a015c1670056) (w 0x4c070402f8552 0x1682009c05f04da 0xbb43d68557089e 0xb84350852d0a62)) (q (w 0x2ddc3b3403d89d6 0xf43d240418f0a 0x1e1c5bb8768807b 0x17404a8041007a) (w 0x4c013858500ca 0xac0c8805f018a 0x4e13683ad10de 0x9b4472802101c1)))) (q (q (q (w 0x36400b807a8043 0x4c08e802f002f 0x9b4070802111ca 0x88c32781268027) (w 0x4c00481870043 0x2462009c71904da 0xae06f80278066 0x22cc0218011016d)) (q (w 0x19144378b770bde 0x114c11183ad0032 0x1c6c2c5871d0872 0x2394015871f0e2a) (w 0x2d2008c01304da 0x39a00cc3fd1326 0xc007809d09e2 0x26c422684df0a76))) (q (q (w 0x51438e87131062 0x1c7c38a8aab0e36 0xeb4322865b10de 0x40413688e50446) (w 0x382008c0130022 0x1c4a008c01104da 0x44015c14d028a 0x464f787190026)) (q (w 0x47a009c0871161 0x84c0018717044a 0x1c8438a88310e26 0x1b42c280650e36) (w 0x1c7c02c83ad0ce6 0x84c390400381c2 0x61c38e871b0e2a 0xeb4339871f0006))))) (q (q (q (q (w 0x9b4472801113de 0x13ac07840038e32 0x4e426f877d0dea 0x1c4c555815902ca) (w 0x1c6c38a858b1062 0x1b41d6856310de 0x9b413a826b11ca 0x1c644f780110006)) (q (w 0x1c72001c0030056 0x4638f871b005a 0x56a015c249047d 0xf5a016c3ad10de) (w 0x4c400b82a90176 0x34c47281610006 0xbe4f782e10d42 0xf6004803900a9))) (q (q (w 0x1c6c42b83c102a5 0xf40c3839d0d2a 0x106001802f11ca 0xc4f780390141) (w 0x2394020802f0012 0x2394020802c80ab 0x26c0118120805b 0xc09889ef002e)) (q (w 0x64402a88e5005e 0x8e4f780bd005a 0x404d80770275 0x7401d402d825a) (w 0x1c5200ec71b0e42 0x1a8a014c71b0052 0x9b438d87151062 0x8a017c3ad10de)))) (q (q (q (w 0x11c0174027804e 0x27bc011802711ca 0xbe4b480c8804f 0x57a01dc8f1022d) (w 0x9c47281a910ee 0xd141be404184da 0x89405280ad008f 0x8c020811b013e)) (q (w 0x23940d486930006 0xf644764041804e 0x10a44b480ef005e 0x25bc1988948805f) (w 0xbc49888ef05f6 0xa6014802f8852 0x8fc0b28111009d 0x264c05180ed0796))) (q (q (w 0x4c421480190076 0x8c001826d0cba 0x9c47281a91032 0x197200cc0410202) (w 0x40400c826d005e 0x23940d488190082 0x27bc01380230006 0x8e03683d68033)) (q (w 0xa013c0090552 0x64472806d003a 0x9c00f8493005f 0x22404f82a9044a) (w 0x1a54170868900da 0x239400c8161073a 0xcc1358164803f 0x27a013c01904ea)))))))) (q (q (q (q (q (q (q (w 0x9c014801b01ea 0x64001801f04ea 0x7e4f788e504da 0x9e02480671355) (w 0x1ec154802f0045 0x7c1708689004e 0x6400d88e502c2 0xaa403d401f8006)) (q (w 0x9b406581610926 0x23941d6886f003e 0xc00e801900da 0x64170868900da) (w 0x215c4aa401d91ca 0x1b400e82250047 0x7600f88e50032 0x6c03d804b02c9))) (q (q (w 0x764f7801c803f 0x5840148275003d 0x239400c8003003a 0x6c014401f84da) (w 0x239400f80f504da 0x6400e82750006 0xaa42b0400393de 0x7624187168033)) (q (w 0x1c8c37a84590481 0xe5958002803f 0x2892013cabf01c5 0xff4443851d0396) (w 0x20d40528005000e 0x4a401c80bb047e 0x1c8c53287208053 0x1bd415482e10d5a)))) (q (q (q (w 0x8fc014810f0126 0x1c40a58388805f 0x1a2019c191004e 0x19fa01dc1570316) (w 0xcc041803b0206 0x86413f802f000a 0x13428e8165004e 0xa40c8800300ae)) (q (w 0x9e01481910022 0x44013804d122d 0x72013c1910052 0x89441a80a5110e) (w 0x46c04f851d000a 0x42a00ec02701be 0x37c11289070032 0x27c00e839d0d2a))) (q (q (w 0x2d3c1f64019804e 0x193c2c083c10aae 0x29444387170446 0x5940028225106a) (w 0x34408d809f0a3a 0xe7434a8046800b 0x33c11280a501f2 0x14085811b013e)) (q (w 0x1600180270032 0x6650e81c51355 0x1c4a00ec2250121 0x27ec07b4027800a) (w 0xc29e80268053 0x2db438a40278e3e 0xce1138258805f 0x1c7c26b800d0e25))))) (q (q (q (q (w 0xeb43f982e10c42 0x1c3c38d839d0b9a 0xc3425e8266801b 0x10fc1f8826f095a) (w 0x1c6c0b8800d0e3a 0x1c7c38781870b0a 0xa01dc1a90d26 0xe04468400d801a)) (q (w 0x23340f083011592 0x5c421f888d03ee 0x1c7439187131062 0x1fcc01d800d0e36) (w 0xb841d688770d12 0x1c3c0c380030352 0x1600280270e3e 0x8fc28980070225))) (q (q (w 0x1e06f812916e6 0xba2006c5130009 0x16342758a1d0552 0x72013c2e10c42) (w 0x9c12c82a90322 0x1c3c38e83d702e2 0xe742e687130e36 0xc0028007001a)) (q (w 0x15c4060870e800f 0x213a003c005000e 0x14ec00784f5008a 0x2e9a007c4570b1a) (w 0x8bc00788510616 0x130430d85510066 0x1c74391883102e2 0x19cc38d88570e42)))) (q (q (q (w 0xe7434a85cd075a 0x14006870f0006 0x29542bb400f800e 0x60c0c98096803b) (w 0x151a013c4a708ae 0xdc426f84eb003a 0x282c38a8a4d06e6 0xca44cd80270a2e)) (q (w 0x20c45b8861b0972 0x1a5438d871d0e46 0xeb41ce867310de 0x1c2948003001a) (w 0x1c3c002800f0ae2 0x1c7423f8ba6800f 0x61c387871b0a26 0x3cc0028003000e))) (q (q (w 0x4d41268b7e800b 0x22941d6400782c6 0x9423580c6801b 0x1c7c13d8352801f) (w 0x7628982e10d42 0x1340b2828106a5 0x9617086a10e3e 0x55c0758281092d)) (q (w 0x3e428e816501ba 0x19cc012810b017e 0x1c6c3878171075a 0x760018513003a) (w 0x7dc04782b90051 0x1c7c0b8803305d6 0x135c38d87230e26 0x1fcc1708621003a)))))) (q (q (q (q (q (w 0x144c1ce85cd075a 0x4f200ec70f0006 0xac07e402582a2 0x362014c1e30322) (w 0x5c422b80290322 0x29c407540298176 0x59201dc0850e32 0x113c13d828101ae)) (q (w 0xec14b8a130e42 0x9437085130e3e 0xa428e8a0b0e2a 0x88c1d686650fe6) (w 0x2ec01c80030e36 0x291c0be401d803a 0x7438982e10c42 0x214200ec70f0006))) (q (q (w 0x13042a88025845e 0x266c22b80270ab2 0x10fc194839d0d2a 0xeb43398b7102e2) (w 0xc34012825e804f 0x5c421f871706c2 0xec57182f6804b 0x2e042998283004a)) (q (w 0x88c332834d094e 0x1c8421f83290b9a 0x64c0ae81710b2a 0x1c8c418899b0022) (w 0x1c7c25e839d0d2a 0xeb4339871d16e2 0x96001871b003a 0x1ac0ec846d06fd)))) (q (q (q (w 0x44466833f004a 0xeb443785170e3e 0x10fc18087231062 0x1c6c0b8801d0e3a) (w 0x248437a40118006 0x28241b8803b024a 0x10fc1858529004e 0x92014c00302e2)) (q (w 0x1c5c014871f006e 0x21bc00887151592 0x10fc3918831075a 0x1c6c0b8801d0e3a) (w 0x5412e40118006 0x10fc1ce85cd004e 0x7640ac402582e2 0x1c541b984e5004f))) (q (q (w 0x21bc29480250a2e 0x10fc1d687231062 0x1c4c38d81710e3a 0xdcc1c0802e804b) (w 0x233444684a7067e 0x1c4c012871f03ee 0x5c421f83010022 0x1c6c38e88310e46)) (q (w 0xeb443782e10d12 0xaa008c003003a 0x10fa012c1330152 0x5c40138029895a) (w 0x8bc00a85c4804f 0x7844eb825904ba 0x183c2fe8033004e 0x10fc0148199069a))))) (q (q (q (q (w 0x47400b401582e2 0x5438980250176 0x1c740b880290322 0x1400885850e36) (w 0x46387801d0006 0x22ca00ac0b30005 0x1c085838914e6 0xb8400a87130176)) (q (w 0xc38e82230c8a 0x145400882890e3e 0x145400840158022 0x763468002802f) (w 0xa04227891501b5 0x42c01d80191426 0x7401c80bb000e 0xb843308a0b0e2a))) (q (q (w 0x5c38f80150006 0x111a003c0110a42 0x146c00340158b16 0x227437040078022) (w 0x4200cc051002f 0x39408c401d8a36 0x6438c402581aa 0x26c401d86c6804f)) (q (w 0x1c740018aab00e6 0x1b1c55f87a68057 0x1914015402f8e3e 0xae38a871f0446) (w 0x55c1f0844f07bd 0x1c5401780990782 0x1c5c001871d0e46 0x9a019c0070056)))) (q (q (q (w 0x1c840158717002a 0x14f4389802f0066 0x1a8411186650e3e 0x7438e800305c2) (w 0x145438a80070e46 0x120404c40158022 0x41400c861c803b 0x1c6401d8a710e2e)) (q (w 0x1c7c29e8713003a 0x1c39182e10d42 0x1c5400a806f1416 0x1e00885150006) (w 0x55433181490161 0x442908006802b 0x4600186cb000f 0x760ec81db0051))) (q (q (w 0x16e2013c5150021 0x114c1c686c7042e 0x4bc0618719089e 0x6e13e81370036) (w 0x1c7438a844304c1 0x98403189708053 0x1c742258029003e 0x7d436382230cb6)) (q (w 0x1c6c418801b02b2 0x442898715004e 0x1c03687130006 0x16342c48492803f) (w 0x178433a8b0f03ae 0xe7433885710abe 0xa60ac81f103da 0xa400f81d902b5))))))) (q (q (q (q (q (q (w 0x21dc00d872302b2 0x144c38e88310742 0x1b438980110a52 0x1c6c0018715000e) (w 0x144c008401b804e 0x4c24c8718803f 0x1c5c275893f020e 0x137c22783810602)) (q (w 0x98445984630996 0x6c39080071556 0x88c32288310e3a 0x1c5400f83a110ee) (w 0x4e013871b0006 0x1c8c009801d02b1 0x1c74003806d0e26 0x9c38d8003003e))) (q (q (w 0x2bc2ff803e8027 0x273c011844b013a 0x18ac00985850ab2 0x1c8400f834d1062) (w 0x1c4c013871b0036 0x1c03682570006 0x1c28b8010800f 0x27840828164800f)) (q (w 0x146c0164011825a 0x18c030401380da 0x18e436b401b80da 0x76096805b0cde) (w 0x1c8c227809b0b3d 0xacc28d845b07c2 0x1a2423e84eb0782 0xc003818705c2)))) (q (q (q (w 0x1c7c38c87130e2a 0x40425b8034803f 0x12011c1870012 0x148400f402784ee) (w 0x8c0138080803f 0x4fc38c87130b16 0x9e00f8003000e 0x1d424280cd135d)) (q (w 0x424021800b040e 0x1425385270202 0x7dc38c81410e1e 0x88c32d864f0e26) (w 0x1c0c380030e3e 0x9c1b7801f0e36 0x1f404680588017 0x1c00f80270016))) (q (q (w 0x3c091400b8e32 0x1b4417387230aae 0x2a007c2e10d42 0x9dc010401f8a2a) (w 0x1c640048023000a 0x1c0c3801f027e 0x1b5a002c00b0a2e 0x2aa005c66f00a2)) (q (w 0x2c5450585530702 0x14096800b00c6 0x88c322871303ee 0xb84344834d0bfa) (w 0x1c5400380030e3e 0x1c8c15d81aa803f 0x19bc36b86f51172 0x18ac38981f7000a))))) (q (q (q (q (w 0x860038003069a 0x13142e483850c61 0xadc45082b90812 0x1b8400087230da2) (w 0x4b43878079043e 0xd3431581f7000a 0x8417086a10d12 0x61c00187130e42)) (q (w 0x5c3904001800e 0xe1427b82ee802f 0x8e2ef85dd0c06 0x1a2401184090da1) (w 0x2ac57c402385c2 0x8c0a1806f071e 0x4c391801701d2 0x22c01081150002))) (q (q (w 0x120438a801f0e42 0x191438981f7000a 0x1a241a685fd0446 0xc38f82e10d42) (w 0x1aea000c007030e 0x172431b863106b2 0x104420484c509f2 0x1b4417682b70572)) (q (w 0x215c39081f7043e 0x401e801d0e46 0xd343158713000a 0x1c7c17086a10d12) (w 0x600381870006 0x18c00d80dd0e1d 0x50a009c0030016 0x22e408a87230046)))) (q (q (q (w 0x3a42a984cd0042 0x1c8401884bb0116 0x1424087150026 0xb84344871303ee) (w 0x1c0c380030e3e 0x34a009c0010e36 0x4009803d003a 0x1400382e10d42)) (q (w 0x1c84029800e8003 0x400582530f5e 0x1c0c3812d000a 0x9ec14080108003) (w 0xfcc14183fa800b 0x1b443904005800a 0x1c640028721081a 0x2401c8723030e))) (q (q (w 0x28ac08c83de800b 0x2401c82830172 0x1c0968001000a 0x1c42a6810a8017) (w 0x1b4096827b0016 0x214a005c001000e 0x1c741778191067e 0xbc1c7800d06ee)) (q (w 0x88c32287151416 0x1b1c38f82e10d12 0x1b8400c8015157e 0x61c17080790d42) (w 0xe4391806d0e1e 0xc00380050012 0xe00587210002 0x1c00080250009)))))) (q (w 0x1e437040038006 0x1c3c00587210006 0x1c0c3800100da 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h31 h55 h57 h59 h61 h79 h92 h95 h97 h109 h119 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u45 := (R (R (R Z3971 u15 15) u79 79) u109 109)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2501643 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1202,(R (R Z2221 u111 111) u123 123),Z3561⟩,⟨(R Z348 u79 79),(R u92 Z1438 92),Z2435,Z3810⟩,⟨Z618,Z1746,Z2787,Z3952⟩,⟨(R u18 Z971 18),Z2011,(R u92 Z3117 92),Z4140⟩⟩,⟨⟨(R u65 Z126 65),Z1230,Z2250,Z3614⟩,⟨(R u65 Z440 65),(R (R Z1496 u95 95) u125 125),(R Z2487 u128 128),Z3858⟩,⟨Z718,(R Z1795 u97 97),(R u127 (R u119 Z2849 119) 127),(R (R Z3979 u15 15) u79 79)⟩,⟨(R Z1048 u17 17),Z2045,(R Z3228 u125 125),(R Z1048 u17 17)⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1286 u81 81) u121 121),Z2275,Z3683⟩,⟨(R Z509 u66 66),Z1528,Z2656,Z3885⟩,⟨Z797,(R u45 Z1854 45),(R u119 Z2891 119),Z4054⟩,⟨(R u82 Z1107 82),(R u57 (R u45 Z2076 45) 57),Z3319,(R u82 Z1107 82)⟩⟩,⟨⟨Z287,(R u92 Z1369 92),Z2345,Z3758⟩,⟨Z558,Z1551,(R (R Z2722 u55 55) u61 61),(R (R Z3919 u15 15) u79 79)⟩,⟨(R u82 Z907 82),(R u98 Z1937 98),Z2977,Z4105⟩,⟨(R (R Z1154 u31 31) u55 55),(R u98 Z2160 98),Z3488,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1213,Z2226,Z3575⟩,⟨Z399,(R u92 Z1444 92),Z2453,Z3826⟩,⟨Z650,Z1764,Z2799,Z3959⟩,⟨(R u82 Z1008 82),Z2017,Z3195,Z4157⟩⟩,⟨⟨Z146,(R u57 Z1242 57),Z2255,Z3618⟩,⟨(R u65 Z449 65),Z1500,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u121 121),Z3866⟩,⟨Z722,(R u34 Z1802 34),Z2859,Z4030⟩,⟨Z1063,Z2052,(R u63 Z3265 63),Z1063⟩⟩,⟨⟨(R u1 Z212 1),(R u92 (R u82 Z1316 82) 92),(R (R u45 Z2299 45) u61 61),Z3716⟩,⟨Z521,Z1533,Z2678,Z3900⟩,⟨Z816,Z1888,(R u57 Z2920 57),Z4061⟩,⟨(R u82 Z1114 82),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3328,(R u82 Z1114 82)⟩⟩,⟨⟨(R Z298 u66 66),(R u92 Z1423 92),Z2370,Z3764⟩,⟨Z565,(R (R Z1629 u28 28) u31 31),(R Z2751 u125 125),Z3929⟩,⟨Z922,(R u98 Z1948 98),Z3004,Z4112⟩,⟨(R Z1176 u95 95),Z2170,Z3495,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1218,Z2231,Z3589⟩,⟨Z404,(R (R Z1469 u31 31) u61 61),Z2460,Z3833⟩,⟨(R (R Z668 u79 79) u109 109),(R Z1769 u33 33),(R Z2804 u114 114),(R (R Z3965 u15 15) u79 79)⟩,⟨Z1023,Z2025,(R Z3201 u61 61),Z4163⟩⟩,⟨⟨Z176,(R u57 Z1254 57),Z2259,Z3633⟩,⟨Z460,Z1504,(R (R Z2619 u55 55) u59 59),Z3875⟩,⟨Z789,(R u98 Z1828 98),Z2875,Z4038⟩,⟨(R Z1072 u81 81),Z2056,(R u63 Z3269 63),(R Z1072 u81 81)⟩⟩,⟨⟨(R u65 Z227 65),(R u92 (R u82 Z1328 82) 92),(R u45 Z2330 45),Z3724⟩,⟨(R Z533 u15 15),Z1538,Z2693,Z3906⟩,⟨Z820,Z1905,(R (R (R u57 Z2934 57) u59 59) u61 61),Z4068⟩,⟨(R u82 Z1121 82),(R u34 Z2128 34),Z3337,(R u82 Z1121 82)⟩⟩,⟨⟨Z316,(R u92 Z1427 92),(R Z2377 u109 109),Z3787⟩,⟨(R u92 Z594 92),(R u92 Z1644 92),Z2757,Z3938⟩,⟨Z935,Z1965,Z3071,Z4119⟩,⟨Z1187,(R Z2195 u59 59),Z3521,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1225,Z2240,Z3595⟩,⟨(R u1 Z420 1),Z1479,(R (R Z2482 u111 111) u128 128),Z3840⟩,⟨Z699,Z1781,(R u127 (R u119 Z2841 119) 127),(R (R Z3972 u15 15) u79 79)⟩,⟨Z1039,Z2041,(R (R Z3224 u125 125) u128 128),Z1039⟩⟩,⟨⟨(R Z188 u66 66),Z1267,Z2266,Z3642⟩,⟨Z489,Z1515,Z2647,Z3881⟩,⟨Z793,(R u98 Z1838 98),(R Z2882 u55 55),Z4048⟩,⟨(R u18 Z1081 18),Z2064,(R u63 Z3273 63),(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1363 u28 28) u31 31) u59 59),(R u45 Z2339 45),Z3738⟩,⟨Z546,Z1542,Z2706,Z3914⟩,⟨(R Z824 u79 79),(R u34 Z1916 34),(R u57 Z2966 57),Z4075⟩,⟨Z1132,(R u98 Z2151 98),Z3427,Z1132⟩⟩,⟨⟨Z330,(R u92 Z1432 92),(R u63 Z2390 63),Z3800⟩,⟨Z600,(R u98 Z1735 98),Z2768,Z3945⟩,⟨Z948,(R Z1983 u55 55),(R (R Z3096 u28 28) u59 59),Z4135⟩,⟨Z1192,(R (R Z2217 u111 111) u123 123),Z3539,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1210,(R (R Z2222 u111 111) u123 123),Z3564⟩,⟨(R Z352 u79 79),(R u92 Z1439 92),Z2446,Z3813⟩,⟨(R u45 Z628 45),Z1752,Z2788,Z3955⟩,⟨(R u18 Z983 18),Z2013,(R (R Z3118 u123 123) u128 128),Z4153⟩⟩,⟨⟨(R u65 Z127 65),Z1231,Z2252,Z3615⟩,⟨(R u65 Z443 65),(R (R Z1497 u95 95) u125 125),(R u57 Z2499 57),Z3860⟩,⟨Z719,Z1799,(R u127 (R u119 Z2850 119) 127),(R (R Z3980 u15 15) u79 79)⟩,⟨Z1051,Z2046,(R Z3229 u128 128),Z1051⟩⟩,⟨⟨(R u1 Z206 1),(R u18 Z1293 18),(R u45 Z2283 45),Z3684⟩,⟨(R Z510 u66 66),Z1529,Z2664,Z3886⟩,⟨(R Z799 u15 15),(R u45 Z1866 45),Z2898,Z4056⟩,⟨(R u82 Z1108 82),(R u45 Z2077 45),Z3323,(R u82 Z1108 82)⟩⟩,⟨⟨Z288,(R u92 Z1370 92),Z2367,Z3760⟩,⟨(R Z559 u79 79),Z1606,(R (R Z2724 u55 55) u61 61),Z3924⟩,⟨(R u82 Z910 82),(R u98 Z1942 98),Z2978,Z4108⟩,⟨(R (R Z1155 u31 31) u55 55),(R u98 Z2161 98),Z3489,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨Z88,Z1214,Z2228,Z3577⟩,⟨Z400,Z1447,Z2456,Z3828⟩,⟨Z652,Z1765,(R Z2800 u114 114),Z3960⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2019,(R Z3198 u61 61),Z4158⟩⟩,⟨⟨Z158,(R u57 Z1245 57),Z2256,Z3619⟩,⟨(R u65 Z450 65),Z1501,Z2594,Z3868⟩,⟨Z723,(R u34 Z1811 34),Z2870,Z4032⟩,⟨Z1064,Z2053,(R u63 Z3266 63),Z1064⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1319 82),(R (R u45 Z2300 45) u61 61),Z3718⟩,⟨Z522,Z1534,Z2690,Z3901⟩,⟨Z817,(R (R Z1900 u97 97) u109 109),(R u57 Z2922 57),Z4063⟩,⟨(R u82 Z1115 82),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3331,(R u82 Z1115 82)⟩⟩,⟨⟨Z300,(R u92 Z1424 92),Z2371,Z3773⟩,⟨Z572,(R Z1630 u31 31),Z2753,Z3931⟩,⟨Z924,(R u98 Z1950 98),(R (R Z3013 u114 114) u121 121),Z4113⟩,⟨Z1182,Z2174,Z3496,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1222,Z2233,Z3591⟩,⟨Z405,(R (R Z1470 u31 31) u61 61),Z2472,Z3835⟩,⟨(R (R Z670 u79 79) u109 109),(R Z1770 u33 33),(R u127 (R u119 Z2834 119) 127),(R (R Z3966 u15 15) u79 79)⟩,⟨Z1027,Z2028,Z3220,Z4164⟩⟩,⟨⟨Z184,(R Z1256 u17 17),Z2261,Z3635⟩,⟨Z471,Z1506,(R (R Z2620 u55 55) u59 59),Z3876⟩,⟨Z790,(R u98 Z1829 98),Z2878,Z4044⟩,⟨(R Z1074 u81 81),Z2057,(R u63 Z3270 63),(R Z1074 u81 81)⟩⟩,⟨⟨(R u65 Z231 65),(R u92 (R u82 Z1329 82) 92),(R u45 Z2331 45),Z3733⟩,⟨(R Z534 u15 15),Z1539,(R Z2696 u114 114),Z3909⟩,⟨Z821,(R u34 Z1906 34),(R (R (R u57 Z2935 57) u59 59) u61 61),Z4070⟩,⟨Z1126,(R u34 Z2134 34),Z3339,Z1126⟩⟩,⟨⟨Z319,(R u92 Z1428 92),(R Z2380 u109 109),Z3789⟩,⟨Z595,(R u92 Z1649 92),Z2761,Z3939⟩,⟨Z936,Z1971,(R Z3092 u59 59),Z4120⟩,⟨Z1188,(R Z2196 u59 59),Z3524,Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1226,Z2241,Z3596⟩,⟨(R u1 Z421 1),Z1481,(R (R Z2484 u111 111) u128 128),Z3841⟩,⟨Z701,Z1789,(R u127 (R u119 Z2843 119) 127),(R (R Z3975 u15 15) u79 79)⟩,⟨Z1043,Z2042,(R (R Z3225 u125 125) u128 128),Z1043⟩⟩,⟨⟨(R Z190 u66 66),Z1273,Z2267,Z3644⟩,⟨Z497,Z1516,Z2652,Z3882⟩,⟨Z794,(R u98 Z1841 98),(R Z2883 u55 55),Z4049⟩,⟨(R u18 Z1083 18),(R u45 Z2065 45),(R u63 Z3274 63),(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z1364 u28 28) u31 31) u59 59),Z2341,Z3739⟩,⟨Z547,Z1545,Z2710,Z3916⟩,⟨(R Z825 u79 79),(R u34 Z1917 34),(R u57 Z2968 57),Z4077⟩,⟨Z1135,(R u98 Z2154 98),Z3437,Z1135⟩⟩,⟨⟨Z332,(R u92 Z1433 92),(R u63 (R u45 Z2394 45) 63),Z3803⟩,⟨Z606,(R u98 Z1736 98),(R Z2778 u50 50),Z3946⟩,⟨Z960,(R Z1984 u55 55),Z3111,Z4136⟩,⟨Z1197,(R Z2218 u111 111),Z3540,Z1197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1211,Z2223,Z3572⟩,⟨Z353,(R u92 Z1440 92),Z2448,Z3817⟩,⟨(R u45 Z637 45),Z1754,Z2793,Z3956⟩,⟨(R u92 (R u82 Z998 82) 92),Z2014,Z3177,Z4154⟩⟩,⟨⟨(R u65 Z129 65),Z1235,Z2253,Z3616⟩,⟨(R u65 Z446 65),(R Z1498 u125 125),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3861⟩,⟨Z720,(R u34 Z1800 34),(R u127 (R u119 Z2852 119) 127),Z4019⟩,⟨Z1057,Z2047,(R u63 Z3235 63),Z1057⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1297 18),(R u45 Z2285 45),Z3686⟩,⟨Z512,Z1530,Z2665,Z3895⟩,⟨Z814,(R u45 Z1867 45),Z2901,Z4059⟩,⟨(R u82 Z1109 82),(R u57 (R u45 Z2083 45) 57),Z3325,(R u82 Z1109 82)⟩⟩,⟨⟨Z293,(R (R Z1393 u95 95) u123 123),Z2368,Z3762⟩,⟨(R Z560 u79 79),Z1620,(R (R Z2726 u55 55) u61 61),Z3925⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1943 98),(R Z2991 u50 50),Z4109⟩,⟨(R u119 Z1159 119),(R u98 Z2163 98),Z3491,(R u119 Z1159 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1216,Z2229,Z3578⟩,⟨Z401,Z1452,Z2458,Z3829⟩,⟨(R (R Z666 u79 79) u109 109),Z1766,(R Z2801 u114 114),(R (R Z3963 u15 15) u79 79)⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2020,(R Z3199 u61 61),Z4160⟩⟩,⟨⟨Z159,(R u57 Z1248 57),Z2257,Z3620⟩,⟨(R u65 Z452 65),Z1502,(R (R Z2615 u55 55) u59 59),Z3873⟩,⟨Z777,(R u98 Z1826 98),Z2872,Z4034⟩,⟨Z1069,Z2054,(R u63 Z3267 63),Z1069⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1323 82),(R (R u45 Z2302 45) u61 61),Z3719⟩,⟨Z528,Z1535,Z2691,Z3902⟩,⟨Z818,(R (R Z1903 u97 97) u109 109),(R u57 Z2932 57),Z4064⟩,⟨(R u82 Z1119 82),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3333,(R u82 Z1119 82)⟩⟩,⟨⟨Z303,(R u92 Z1425 92),Z2374,Z3774⟩,⟨(R Z588 u28 28),(R (R Z1631 u28 28) u31 31),Z2755,Z3934⟩,⟨Z926,Z1955,(R (R Z3015 u114 114) u121 121),Z4115⟩,⟨Z1184,(R Z2191 u59 59),Z3498,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1223,Z2235,Z3593⟩,⟨Z406,(R (R Z1471 u31 31) u61 61),Z2474,Z3837⟩,⟨Z671,Z1777,(R u127 (R u119 Z2837 119) 127),(R (R Z3969 u15 15) u79 79)⟩,⟨Z1037,Z2031,Z3222,Z4167⟩⟩,⟨⟨Z185,Z1262,Z2262,Z3639⟩,⟨Z472,Z1510,Z2623,Z3879⟩,⟨Z791,(R u98 Z1836 98),(R Z2880 u55 55),Z4045⟩,⟨Z1076,Z2058,(R u63 Z3271 63),Z1076⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1332 82),(R u45 Z2332 45),Z3735⟩,⟨Z541,Z1540,(R Z2697 u114 114),Z3912⟩,⟨Z822,(R u34 Z1910 34),(R (R (R u57 Z2938 57) u59 59) u61 61),Z4073⟩,⟨Z1129,(R u98 Z2145 98),Z3341,Z1129⟩⟩,⟨⟨(R Z322 u15 15),(R u92 Z1429 92),(R u63 (R u45 Z2385 45) 63),Z3794⟩,⟨(R u92 Z597 92),(R (R Z1656 u95 95) u128 128),Z2762,(R (R Z3940 u15 15) u79 79)⟩,⟨(R Z940 u17 17),(R Z1979 u55 55),(R (R Z3093 u28 28) u59 59),Z4122⟩,⟨Z1190,Z2200,Z3536,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1227,Z2242,Z3602⟩,⟨(R u1 Z426 1),(R Z1494 u95 95),(R (R Z2485 u111 111) u128 128),Z3849⟩,⟨Z707,Z1790,(R u127 (R u119 Z2846 119) 127),(R (R Z3976 u15 15) u79 79)⟩,⟨(R Z1044 u17 17),Z2043,(R (R Z3226 u125 125) u128 128),(R Z1044 u17 17)⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1283 u81 81) u121 121),Z2268,Z3680⟩,⟨Z498,Z1525,Z2654,Z3883⟩,⟨Z795,Z1850,(R Z2884 u55 55),Z4050⟩,⟨(R u18 Z1089 18),(R u57 (R u45 Z2070 45) 57),Z3317,(R u18 Z1089 18)⟩⟩,⟨⟨Z275,(R (R (R Z1366 u28 28) u31 31) u59 59),Z2343,Z3741⟩,⟨Z548,Z1546,Z2719,Z3917⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1922 34),(R u57 Z2969 57),Z4078⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2157 98),Z3471,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z333,(R u92 Z1436 92),(R u63 (R u45 Z2396 45) 63),Z3805⟩,⟨(R u92 Z607 92),(R u98 Z1739 98),(R Z2779 u50 50),Z3949⟩,⟨Z961,(R u119 Z1990 119),(R u92 Z3112 92),Z4137⟩,⟨Z1198,(R (R Z2219 u111 111) u123 123),Z3543,Z1198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1212,Z2224,Z3574⟩,⟨Z395,(R u92 Z1442 92),Z2450,Z3823⟩,⟨(R u45 Z638 45),Z1763,Z2794,Z3957⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2016,Z3194,Z4156⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1239 57),Z2254,Z3617⟩,⟨(R u65 Z447 65),(R (R Z1499 u95 95) u125 125),(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3862⟩,⟨Z721,(R u34 Z1801 34),(R u119 Z2855 119),Z4022⟩,⟨Z1058,Z2051,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z1058⟩⟩,⟨⟨(R u1 Z211 1),(R Z1311 u28 28),(R (R u45 Z2297 45) u61 61),Z3688⟩,⟨Z516,Z1532,(R Z2673 u50 50),(R (R Z3897 u15 15) u79 79)⟩,⟨Z815,Z1868,(R Z2911 u128 128),Z4060⟩,⟨(R u82 Z1113 82),Z2094,Z3327,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u92 Z1421 92),Z2369,Z3763⟩,⟨(R Z564 u79 79),(R (R Z1628 u28 28) u31 31),(R u119 Z2730 119),Z3928⟩,⟨Z917,(R u98 Z1944 98),Z3003,Z4110⟩,⟨(R u119 Z1171 119),Z2166,Z3493,(R u119 Z1171 119)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1217,Z2230,Z3579⟩,⟨Z403,Z1464,Z2459,Z3830⟩,⟨(R (R Z667 u79 79) u109 109),(R Z1768 u33 33),(R Z2802 u114 114),(R (R Z3964 u15 15) u79 79)⟩,⟨(R u82 Z1012 82),Z2021,(R Z3200 u61 61),Z4161⟩⟩,⟨⟨Z172,(R u57 Z1251 57),Z2258,Z3632⟩,⟨Z455,Z1503,(R (R Z2616 u55 55) u59 59),Z3874⟩,⟨Z788,(R u98 Z1827 98),Z2873,Z4035⟩,⟨(R Z1071 u81 81),Z2055,(R u63 Z3268 63),(R Z1071 u81 81)⟩⟩,⟨⟨(R u65 Z226 65),(R u92 (R u82 Z1325 82) 92),Z2329,Z3722⟩,⟨Z532,Z1536,Z2692,Z3903⟩,⟨Z819,(R (R Z1904 u97 97) u109 109),(R (R (R u57 Z2933 57) u59 59) u61 61),Z4067⟩,⟨(R u82 Z1120 82),(R u34 Z2125 34),Z3335,(R u82 Z1120 82)⟩⟩,⟨⟨Z310,(R u92 Z1426 92),Z2375,Z3784⟩,⟨(R Z590 u28 28),(R u92 Z1643 92),Z2756,Z3936⟩,⟨Z934,Z1958,(R (R Z3016 u114 114) u121 121),Z4118⟩,⟨Z1185,(R Z2193 u59 59),Z3517,Z1185⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1224,Z2239,Z3594⟩,⟨(R u1 Z417 1),(R (R Z1473 u31 31) u61 61),Z2476,Z3839⟩,⟨Z674,Z1780,(R u127 (R u119 Z2840 119) 127),(R (R Z3970 u15 15) u79 79)⟩,⟨Z1038,Z2039,Z3223,Z1038⟩⟩,⟨⟨Z186,Z1264,Z2265,Z3641⟩,⟨Z486,Z1513,(R Z2644 u123 123),Z3880⟩,⟨Z792,(R u98 Z1837 98),(R Z2881 u55 55),Z4046⟩,⟨(R u18 Z1077 18),Z2060,(R u63 Z3272 63),(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1341,(R u45 Z2333 45),Z3737⟩,⟨Z542,Z1541,Z2700,Z3913⟩,⟨Z823,(R u34 Z1911 34),Z2965,Z4074⟩,⟨Z1130,(R u98 Z2148 98),Z3384,Z1130⟩⟩,⟨⟨Z329,(R u92 Z1430 92),(R u63 Z2388 63),Z3799⟩,⟨(R u92 Z599 92),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2767,Z3944⟩,⟨(R Z941 u17 17),(R Z1982 u55 55),(R (R Z3094 u28 28) u59 59),Z4123⟩,⟨Z1191,Z2205,Z3538,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1228,Z2243,Z3613⟩,⟨(R u65 Z437 65),(R (R Z1495 u95 95) u125 125),(R (R Z2486 u111 111) u128 128),Z3854⟩,⟨Z715,Z1792,(R u127 (R u119 Z2847 119) 127),(R (R Z3977 u15 15) u79 79)⟩,⟨(R Z1046 u17 17),Z2044,(R (R Z3227 u125 125) u128 128),(R Z1046 u17 17)⟩⟩,⟨⟨Z194,(R (R Z1285 u81 81) u121 121),Z2269,Z3682⟩,⟨(R Z507 u66 66),Z1527,Z2655,Z3884⟩,⟨Z796,Z1852,(R u119 Z2888 119),Z4053⟩,⟨(R u82 Z1103 82),(R u57 Z2074 57),Z3318,(R u82 Z1103 82)⟩⟩,⟨⟨Z281,(R (R Z1367 u31 31) u59 59),Z2344,Z3756⟩,⟨Z554,Z1548,(R (R Z2721 u55 55) u61 61),Z3918⟩,⟨(R u82 Z906 82),(R u98 Z1936 98),(R u57 Z2972 57),Z4103⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2158 98),Z3475,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z336,(R u92 Z1437 92),(R u63 Z2399 63),Z3806⟩,⟨Z613,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2781,Z3950⟩,⟨(R Z966 u81 81),(R Z2006 u111 111),(R u92 Z3113 92),Z4139⟩,⟨Z1200,(R Z2220 u123 123),Z3553,Z1200⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
