import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit013446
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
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
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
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
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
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
end Cert013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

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
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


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
private def s2481618 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 12685058205) (lf 16712016101) (lf 3441023)) (node (lf 1220629) (lf 119311039013063) (lf 141303956185305) (lf 12080144436)) (node (lf 1319071) (lf 119311307415701) (lf 3547567) (lf 16644735060)) (node (lf 10920940892388331913224) (lf 53332690034775) (lf 3195211) (lf 10920940892388331913224))) (node (node (lf 13221666949) (lf 1441187619047702576) (lf 68726792429645) (lf 16912449543)) (node (lf 86321931657349) (lf 1925339) (lf 1711436585126035516) (lf 116561118134336)) (node (lf 35736342700049) (lf 1117015867454554312) (lf 3375385) (lf 138553766936676)) (node (lf 7449600047) (lf 1585320401457348640) (lf 3473751) (lf 7449600047))) (node (node (lf 110511187435657) (lf 55530236715013) (lf 17114718443) (lf 138548666662936)) (node (lf 153933305774088) (lf 647239) (lf 140754603065566) (lf 16912449603)) (node (lf 106113677861009) (lf 53332555816989) (lf 3522857) (lf 106113677861009)) (node (lf 3557187619) (lf 1876069) (lf 3457381) (lf 3557187619))) (node (node (lf 1695919) (lf 1630279) (lf 1153052362330144976) (lf 139648446742556)) (node (lf 1286173) (lf 15101206673) (lf 17249018081) (lf 15033172047)) (node (lf 55528894308389) (lf 139103053766813) (lf 3350935) (lf 55528894308389)) (node (lf 12617859226) (lf 13208400238713586335814) (lf 3391859) (lf 12617859226)))) (node (node (node (lf 1409359877) (lf 139101174472885) (lf 1925227) (lf 10469212167)) (node (lf 46731190509587) (lf 8560226109437932765320) (lf 16712007896) (lf 116560312827956)) (node (lf 1826975) (lf 188024407908422) (lf 3227913) (lf 15301640278)) (node (lf 1342130966160039970) (lf 69825498701855) (lf 3178833) (lf 1342130966160039970))) (node (node (lf 581639) (lf 106115489988768) (lf 16980484331) (lf 98966247473176)) (node (lf 117108257235077) (lf 7315497029) (lf 140754468700348) (lf 126456722931776)) (node (lf 87045020344130017658339344) (lf 1794139) (lf 3490073) (lf 139653412798566)) (node (lf 16040452267) (lf 141302345375905) (lf 3277149) (lf 16040452267))) (node (node (lf 1946296333) (lf 97926681079912863791333380) (lf 17114718383) (lf 105563585773596)) (node (lf 14563877013) (lf 1695943) (lf 141304359002337) (lf 116561655005256)) (node (lf 8265006124671624773776) (lf 68725987057749) (lf 3440941) (lf 8265006124671624773776)) (node (lf 1387141674136125460) (lf 13134568224772871192612) (lf 3408231) (lf 1387141674136125460))) (node (node (lf 2214731789) (lf 126457663258823) (lf 1153052362061512880) (lf 13422362664)) (node (lf 85837127663781805736280084) (lf 1744981) (lf 3162371) (lf 15435874383)) (node (lf 125906229436579) (lf 139103322218701) (lf 3506497) (lf 125906229436579)) (node (lf 35738221977629) (lf 130857454854342) (lf 3187075) (lf 35738221977629)))) (node (node (node (lf 4630814725) (lf 69823350956079) (lf 109412288176133265261609002) (lf 13422362631)) (node (lf 29138736029701) (lf 745551) (lf 8389615707) (lf 126455917625396)) (node (lf 35736342749209) (lf 123709622493337) (lf 3326221) (lf 17046683734)) (node (lf 7315267621) (lf 140202833862875) (lf 3391829) (lf 7315267621))) (node (node (lf 40134925950981) (lf 140750441808032) (lf 16980484301) (lf 10201194520)) (node (lf 117110136348821) (lf 14027432133) (lf 69826975096895) (lf 13422362691)) (node (lf 106113677910169) (lf 1810651) (lf 3391773) (lf 106113677910169)) (node (lf 35737416622121) (lf 9445746397716005126304) (lf 3440993) (lf 35737416622121))) (node (node (lf 647199) (lf 112713432342661) (lf 16040960209) (lf 13892812828)) (node (lf 88520954912905) (lf 53331750395977) (lf 17249067233) (lf 126457259802696)) (node (lf 1400995) (lf 68725718556749) (lf 3391797) (lf 1400995)) (node (lf 103366241058964) (lf 129757943210148) (lf 3539303) (lf 103366241058964))) (node (node (lf 5436219409) (lf 44535120453641) (lf 974899) (lf 704552)) (node (lf 121508719763613) (lf 186923151433748) (lf 3252619) (lf 16912449615)) (node (lf 1892515) (lf 121510330736797) (lf 3227975) (lf 1892515)) (node (lf 68723839311901) (lf 57731273269289) (lf 3416479) (lf 68723839311901)))) (node (node (node (lf 10000375941) (lf 1581121) (lf 130857723322538) (lf 15033171975)) (node (lf 46731190509573) (lf 1794253) (lf 1711436586065690716) (lf 12885450816)) (node (lf 53328528777241) (lf 136904298930377) (lf 3260687) (lf 138553498501216)) (node (lf 11068532865974057336844) (lf 1144036915530023070) (lf 3539285) (lf 11068532865974057336844))) (node (node (lf 40134926082057) (lf 1613893) (lf 69826438324327) (lf 123155503644696)) (node (lf 1302681) (lf 13758931085) (lf 14093884496544902398014) (lf 15033172035)) (node (lf 123705863938201) (lf 1794203) (lf 3375401) (lf 123705863938201)) (node (lf 35737416572945) (lf 7181475939) (lf 3539297) (lf 35737416572945))) (node (node (lf 1433745) (lf 125908377247941) (lf 17248919729) (lf 125354795368476)) (node (lf 1270064574955216914) (lf 14027432137) (lf 141304224751841) (lf 14227767375)) (node (lf 3557072931) (lf 123709890978005) (lf 3522869) (lf 3557072931)) (node (lf 103366241058964) (lf 1892455) (lf 3309935) (lf 103366241058964))) (node (node (lf 14027071633) (lf 12101532526851584983048) (lf 1666398940256026674) (lf 2031656)) (node (lf 8117414157133615890572) (lf 14564368581) (lf 3350935) (lf 14227783764)) (node (lf 1333091880732491784) (lf 8265136760400524181660) (lf 3457353) (lf 1333091880732491784)) (node (lf 8389107741) (lf 128108608659657) (lf 3539325) (lf 8389107741))))) (node (node (node (node (lf 1327236) (lf 16980091061) (lf 15638241481) (lf 3506559)) (node (lf 29138736029715) (lf 114912455598217) (lf 140754200363224) (lf 109963242962996)) (node (lf 14966595743) (lf 990910679573102740) (lf 3383707) (lf 138552693194836)) (node (lf 1400875) (lf 69825498701915) (lf 3244363) (lf 1400875))) (node (node (lf 13221798021) (lf 1441187619047702560) (lf 8389501029) (lf 17046683655)) (node (lf 99516339658901) (lf 128657491869900) (lf 141304224653501) (lf 12885606464)) (node (lf 53328528744465) (lf 1008925627771322520) (lf 3408153) (lf 139653278580836)) (node (lf 1450159) (lf 12986944728738600452128) (lf 3490135) (lf 1450159))) (node (node (lf 83572548509828) (lf 55531042086981) (lf 16040943791) (lf 139648178307096)) (node (lf 153933775577096) (lf 778319) (lf 17114710238) (lf 17046683715)) (node (lf 123705863905425) (lf 68725718605909) (lf 3309867) (lf 123705863905425)) (node (lf 3557187603) (lf 13134568226422340206660) (lf 3506533) (lf 3557187603))) (node (node (lf 113261375897744) (lf 56630687899719) (lf 1153052362330144944) (lf 12080021544)) (node (lf 18143888187405) (lf 8265082710607389065360) (lf 17249018049) (lf 15034081376)) (node (lf 3557072901) (lf 123709890928845) (lf 3375425) (lf 3557072901)) (node (lf 1392794) (lf 13208400242012188368966) (lf 3539315) (lf 1392794)))) (node (node (node (lf 2483101701) (lf 139101174472861) (lf 7449976939) (lf 327687)) (node (lf 46732801122323) (lf 8560262142083443769480) (lf 140754200363224) (lf 12080300084)) (node (lf 1318945) (lf 1540295950055694406) (lf 3178765) (lf 15435874390)) (node (lf 15771984035) (lf 69825364451415) (lf 3211601) (lf 15771984035))) (node (node (lf 1122313) (lf 140750441906352) (lf 139104127639781) (lf 105563317338136)) (node (lf 117110136316053) (lf 5167947789) (lf 1153060608667254972) (lf 16644571200)) (node (lf 87046200935750735069642768) (lf 6376104027) (lf 3522841) (lf 16913465468)) (node (lf 1958063) (lf 9445746397716005191888) (lf 3318163) (lf 1958063))) (node (node (lf 1946263557) (lf 97926681115943859833552900) (lf 140203773485287) (lf 10469531676)) (node (lf 10805780617) (lf 1827023) (lf 17249067257) (lf 13422477384)) (node (lf 1335331) (lf 53332555767837) (lf 3457325) (lf 1335331)) (node (lf 1387137825643986964) (lf 13134568226422339960868) (lf 3424615) (lf 1387137825643986964))) (node (node (lf 2214731785) (lf 15436726471) (lf 1153051262549885104) (lf 647208)) (node (lf 85837127663781805736280076) (lf 51132995510293) (lf 3187075) (lf 15436734566)) (node (lf 125906229436549) (lf 123709890863261) (lf 3522881) (lf 125906229436549)) (node (lf 68723839311925) (lf 1908841) (lf 3219847) (lf 68723839311925)))) (node (node (node (lf 10000343173) (lf 69823350956063) (lf 16040960235) (lf 1695751)) (node (lf 46730922074117) (lf 876623) (lf 8523833451) (lf 16644472884)) (node (lf 53328528793625) (lf 136903762026697) (lf 3162383) (lf 125359358771296)) (node (lf 11068316686594471133196) (lf 140202833862815) (lf 3424597) (lf 11068316686594471133196))) (node (node (lf 22541666230281) (lf 565315) (lf 139104127590605) (lf 13892780056)) (node (lf 117110136283269) (lf 14832771277) (lf 69826438225983) (lf 1695811)) (node (lf 123705863954585) (lf 14832853147) (lf 3490077) (lf 123705863954585)) (node (lf 4362477609) (lf 9445746397715736690848) (lf 3473761) (lf 4362477609))) (node (node (lf 647215) (lf 125908377215173) (lf 16040927409) (lf 116558702215196)) (node (lf 972865490711117960) (lf 53331750363153) (lf 17249067201) (lf 16644636744)) (node (lf 1351717) (lf 68725718556701) (lf 3424565) (lf 1351717)) (node (lf 12617949348) (lf 127558718357668) (lf 3457387) (lf 12617949348))) (node (node (lf 10805715081) (lf 57729796874309) (lf 1007715) (lf 15033172008)) (node (lf 8117288054694580748428) (lf 186922681532436) (lf 3285391) (lf 16913129596)) (node (lf 1892527) (lf 139103053717661) (lf 3375433) (lf 1892527)) (node (lf 4094074909) (lf 57731139051561) (lf 3441021) (lf 4094074909)))) (node (node (node (lf 11074117765) (lf 35738356260897) (lf 1941613) (lf 15301640199)) (node (lf 46732801187861) (lf 1925325) (lf 1711436586065690684) (lf 109964048269376)) (node (lf 35736342732817) (lf 123709622395033) (lf 3293455) (lf 139653010145376)) (node (lf 4228259887) (lf 1843297) (lf 3359063) (lf 4228259887))) (node (node (lf 79791760533807327459983364) (lf 55530505183301) (lf 69826438291503) (lf 125354526933016)) (node (lf 1294488) (lf 15906611405) (lf 140754603065566) (lf 15301640259)) (node (lf 106113677893777) (lf 1810525) (lf 3408169) (lf 106113677893777)) (node (lf 12953460911) (lf 6778806307) (lf 3375461) (lf 12953460911))) (node (node (lf 1695889) (lf 125908377182341) (lf 15906513073) (lf 126454307012636)) (node (lf 10671595675) (lf 15101206733) (lf 141304224751809) (lf 14228774996)) (node (lf 3557105701) (lf 139103322218715) (lf 3211583) (lf 3557105701)) (node (lf 1540266) (lf 61029942616135) (lf 3342703) (lf 1540266))) (node (node (lf 14027202705) (lf 12101532530700077023240) (lf 8523800679) (lf 16912449576)) (node (lf 4228128799) (lf 14564368533) (lf 3449251) (lf 123159530176596)) (node (lf 1333122667527872548) (lf 9298167940976811278492) (lf 3490121) (lf 1333122667527872548)) (node (lf 12953559221) (lf 16712016103) (lf 3359103) (lf 12953559221))))) (node (node (node (node (lf 1089541) (lf 16980091037) (lf 136904835899593) (lf 3539327)) (node (lf 46730922074131) (lf 8560262142083443769540) (lf 17181909224) (lf 12080242740)) (node (lf 1302683) (lf 1540295950055694406) (lf 3178761) (lf 139652204838996)) (node (lf 7181000739) (lf 69825498701911) (lf 3260747) (lf 7181000739))) (node (node (lf 7231862348606289805445) (lf 11806208975238779502624) (lf 8389501005) (lf 85772107743256)) (node (lf 117108525703317) (lf 5436448837) (lf 140754468831452) (lf 123158187999296)) (node (lf 53330676293657) (lf 1117015867454554264) (lf 3424537) (lf 16644882534)) (node (lf 16040468655) (lf 1585320401457250336) (lf 3539287) (lf 16040468655))) (node (node (lf 1155085) (lf 55531042021381) (lf 17114718439) (lf 10469310492)) (node (lf 1261025489527668744) (lf 909391) (lf 141304359002361) (lf 13422420040)) (node (lf 123708011454617) (lf 68725718605853) (lf 3326251) (lf 123708011454617)) (node (lf 1482805) (lf 13134568226422340206628) (lf 3539301) (lf 1482805))) (node (node (lf 1187857) (lf 98531217785703672605851654) (lf 1071986469257216176) (lf 12885426216)) (node (lf 33537319477269) (lf 1794261) (lf 141303956119745) (lf 15301640271)) (node (lf 6778429477) (lf 139103322218709) (lf 3408193) (lf 6778429477)) (node (lf 1548349) (lf 16040927463) (lf 3252619) (lf 1548349)))) (node (node (node (lf 1409392645) (lf 139100905971869) (lf 7315742819) (lf 12080021511)) (node (lf 29139004497941) (lf 8560262142083443753096) (lf 8523849851) (lf 123157382692916)) (node (lf 35736342749213) (lf 123709622493385) (lf 3195149) (lf 2031702)) (node (lf 128654538793122) (lf 52232909938719) (lf 3244369) (lf 128654538793122))) (node (node (lf 22541666164741) (lf 140750441906336) (lf 16980484325) (lf 10201096216)) (node (lf 99516339626117) (lf 7315628109) (lf 139104060407996) (lf 138551351017536)) (node (lf 106113677910173) (lf 12765696389844770185242) (lf 3195163) (lf 17047683198)) (node (lf 1450033) (lf 8302034753247350751392) (lf 3375457) (lf 1450033))) (node (node (lf 9887797112474236461060) (lf 117111747322053) (lf 9372022478413690945710) (lf 109961632350236)) (node (lf 14563942553) (lf 1958095) (lf 141304358969569) (lf 123158724870216)) (node (lf 1351843) (lf 68725987057741) (lf 3522861) (lf 1351843)) (node (lf 11363464594523139899412) (lf 130307766132901) (lf 3457383) (lf 11363464594523139899412))) (node (node (lf 5435957257) (lf 1646665) (lf 1007735) (lf 1695784)) (node (lf 85837127663781805736230924) (lf 186923151433796) (lf 3195139) (lf 2031695)) (node (lf 98967120789636) (lf 139103322218653) (lf 3547567) (lf 98967120789636)) (node (lf 4362575901) (lf 57731273498697) (lf 3375485) (lf 4362575901)))) (node (node (node (lf 11074084997) (lf 1432179870104141854) (lf 15906726059) (lf 14227767303)) (node (lf 46732801155093) (lf 12175328519692063703106) (lf 8523833435) (lf 138550545711156)) (node (lf 53330676293663) (lf 119311307448473) (lf 3211535) (lf 126458870415456)) (node (lf 11068532865974057386020) (lf 140202699612319) (lf 3473749) (lf 11068532865974057386020))) (node (node (lf 40133852274697) (lf 581699) (lf 1135037413930598604) (lf 116558433779736)) (node (lf 954848893111279748) (lf 14832738501) (lf 14093884496544902529118) (lf 14227767363)) (node (lf 123708011454623) (lf 1827035) (lf 3522845) (lf 123708011454623)) (node (lf 3288670225) (lf 9445746396616225063072) (lf 3490145) (lf 3288670225))) (node (node (lf 9961593105864873607174) (lf 117111478853765) (lf 15906709713) (lf 10469687324)) (node (lf 1269787) (lf 12396576851988690042896) (lf 141304358772929) (lf 138551887888456)) (node (lf 29139809902627) (lf 68725718491165) (lf 3473717) (lf 29139809902627)) (node (lf 12617949332) (lf 129757741613220) (lf 3211631) (lf 12617949332))) (node (node (lf 11879456905) (lf 12101532530700077023300) (lf 1007667) (lf 15301640232)) (node (lf 8117414157133615939732) (lf 1531274456545656852) (lf 3293443) (lf 17046683727)) (node (lf 15436464290) (lf 139103053652125) (lf 3408201) (lf 15436464290)) (node (lf 8389107765) (lf 15638257893) (lf 3473789) (lf 8389107765)))) (node (node (node (lf 13221601413) (lf 35738356162593) (lf 68726792478821) (lf 15435874311)) (node (lf 46732801122309) (lf 1794255) (lf 1711436586065559612) (lf 12885549120)) (node (lf 53328528777233) (lf 136904298930329) (lf 3326223) (lf 126459138850916)) (node (lf 7449485359) (lf 53332690051153) (lf 3408215) (lf 7449485359))) (node (node (lf 79791760605864921497911300) (lf 55531042054213) (lf 13503516619794991923246) (lf 126454038577176)) (node (lf 1253401) (lf 1695823) (lf 17181958382) (lf 15435874371)) (node (lf 123705863938193) (lf 53332555817045) (lf 3424553) (lf 123705863938193)) (node (lf 12953460881) (lf 7181492323) (lf 3391845) (lf 12953460881))) (node (node (lf 1433759) (lf 954875284611965060) (lf 17248886961) (lf 16644276252)) (node (lf 14698127515) (lf 15101206729) (lf 17249050849) (lf 704591)) (node (lf 6778331173) (lf 123709890977949) (lf 3244351) (lf 6778331173)) (node (lf 1540250) (lf 108203214782563847118798918) (lf 3482023) (lf 1540250))) (node (node (lf 3422724115) (lf 12101532530700077006856) (lf 8523800663) (lf 17046683688)) (node (lf 6375612447) (lf 121510599237829) (lf 3482023) (lf 125358553464916)) (node (lf 1333122667058069512) (lf 9298154428528259072156) (lf 3539273) (lf 1333122667058069512)) (node (lf 12953559197) (lf 15638257865) (lf 3383707) (lf 12953559197))))) (node (node (node (node (lf 872488965) (lf 106115557138589) (lf 16712016073) (lf 10200743943)) (node (lf 29139004465171) (lf 7969930299079227113608) (lf 17181909208) (lf 13893009460)) (node (lf 14966579355) (lf 188024407965783) (lf 3211529) (lf 15033172054)) (node (lf 58827026554915) (lf 53332690001951) (lf 3342667) (lf 58827026554915))) (node (node (lf 73735) (lf 1441187618913386528) (lf 15906726117) (lf 10200875032)) (node (lf 99516071190661) (lf 6241787981) (lf 140754468831420) (lf 125357211287616)) (node (lf 53330676293649) (lf 1117015867454455960) (lf 3473689) (lf 138553901154406)) (node (lf 1433771) (lf 1585320401323032608) (lf 3359067) (lf 1433771))) (node (node (lf 1140957189) (lf 97926090784102505085681668) (lf 16040911023) (lf 98966515908636)) (node (lf 10805780629) (lf 1712335) (lf 17249067261) (lf 13893173320)) (node (lf 123708011454609) (lf 53332555767885) (lf 3391789) (lf 123708011454609)) (node (lf 1387141674136125476) (lf 13134550210374361710628) (lf 3359079) (lf 1387141674136125476))) (node (node (lf 1140957193) (lf 13826064583) (lf 1153052362329948336) (lf 548904)) (node (lf 51131384602653) (lf 1786068) (lf 17248821441) (lf 15302516836)) (node (lf 55528894275589) (lf 123709890928797) (lf 3440961) (lf 55528894275589)) (node (lf 4362575925) (lf 16040911047) (lf 3449251) (lf 4362575925)))) (node (node (node (lf 4630618117) (lf 1135012671898681500) (lf 7315742763) (lf 12885426183)) (node (lf 46731190542357) (lf 647245) (lf 8389615723) (lf 125356405981236)) (node (lf 53328528793629) (lf 136904298930389) (lf 3244301) (lf 16912449622)) (node (lf 3288637453) (lf 69825364418591) (lf 3375445) (lf 3288637453))) (node (node (lf 40133852209157) (lf 1153027620096835744) (lf 15906676941) (lf 109961363914776)) (node (lf 117108525670533) (lf 7315496973) (lf 2089087) (lf 139650862661696)) (node (lf 123705863954589) (lf 14967087323) (lf 3277083) (lf 139654889193596)) (node (lf 4362477615) (lf 9445746397716005191840) (lf 3408225) (lf 4362477615))) (node (node (lf 647185) (lf 125907840344261) (lf 17248936173) (lf 10469629980)) (node (lf 14563877001) (lf 1712209) (lf 141304358969537) (lf 125357748158536)) (node (lf 11476967587) (lf 68725987057693) (lf 3375413) (lf 11476967587)) (node (lf 1387141674136010772) (lf 129757943210180) (lf 3506535) (lf 1387141674136010772))) (node (node (lf 5436088337) (lf 44535120453701) (lf 974947) (lf 14227767336)) (node (lf 121508719730843) (lf 1531274456545656852) (lf 3227907) (lf 2031823)) (node (lf 125355399856260) (lf 139103053717709) (lf 3227973) (lf 125355399856260)) (node (lf 8389140541) (lf 57731273498665) (lf 3391869) (lf 8389140541)))) (node (node (node (lf 13221568645) (lf 1432213954964602910) (lf 16040943787) (lf 704519)) (node (lf 29139004465157) (lf 1695949) (lf 2072701) (lf 139650057355316)) (node (lf 35736342732825) (lf 136903762026649) (lf 3244303) (lf 16644833376)) (node (lf 11068532865973654683660) (lf 1008928926708908190) (lf 3490133) (lf 11068532865973654683660))) (node (node (lf 40134926016521) (lf 811075) (lf 1957999) (lf 10201251864)) (node (lf 954862087519248516) (lf 15906480325) (lf 14093884496544902529086) (lf 704579)) (node (lf 106113677893785) (lf 14967070875) (lf 3178785) (lf 106113677893785)) (node (lf 4362477585) (lf 6913040483) (lf 3514795) (lf 4362477585))) (node (node (lf 1302673) (lf 125907571875973) (lf 17248919761) (lf 123155772080156)) (node (lf 1270031589472165906) (lf 12396644407632502292496) (lf 17249050873) (lf 139651399532616)) (node (lf 55528088969251) (lf 105180088500219139439820828) (lf 3506485) (lf 55528088969251)) (node (lf 12148048020) (lf 1062977070777794724) (lf 3285391) (lf 12148048020))) (node (node (lf 11879587985) (lf 12101424440460528091144) (lf 811059) (lf 15435874344)) (node (lf 8117414157133615939724) (lf 14832836821) (lf 3326211) (lf 17047347326)) (node (lf 26940786647049) (lf 9298167940976811344076) (lf 3424585) (lf 26940786647049)) (node (lf 68723570810909) (lf 136904835916005) (lf 3506557) (lf 68723570810909)))) (node (node (node (lf 11074183301) (lf 11806208975238779502624) (lf 8389501035) (lf 2031623)) (node (lf 83418980732527781374738436) (lf 1925327) (lf 14020088513050138345532) (lf 13893107776)) (node (lf 53330676293661) (lf 136903761928345) (lf 3178773) (lf 16644866148)) (node (lf 4228243499) (lf 1585320401457348688) (lf 3424599) (lf 4228243499))) (node (node (lf 110511187370117) (lf 46734143692805) (lf 16040943847) (lf 16644243480)) (node (lf 153933775577108) (lf 663631) (lf 17181958366) (lf 2031683)) (node (lf 123708011454621) (lf 68725987057755) (lf 3457321) (lf 123708011454621)) (node (lf 105564995960976) (lf 6913024035) (lf 3424613) (lf 105564995960976))) (node (node (lf 1695903) (lf 1026932878649892996) (lf 15638077617) (lf 138548935098396)) (node (lf 119857371906203) (lf 14027399313) (lf 17249050817) (lf 1695830)) (node (lf 29139809902597) (lf 139103053766869) (lf 3277119) (lf 29139809902597)) (node (lf 12617859226) (lf 13208400242012188368994) (lf 3359091) (lf 12617859226))) (node (node (lf 3422773267) (lf 119310502125765) (lf 7986798679) (lf 105565196386356)) (node (lf 6375858207) (lf 121510599237781) (lf 3514795) (lf 126458065109076)) (node (lf 1333122667527872520) (lf 1826911) (lf 3162443) (lf 1333122667527872520)) (node (lf 16980123837) (lf 136904835915977) (lf 3408255) (lf 16980123837))))))
set_option maxRecDepth 65536 in
private def p2481618 : Prog := (q (q (q (q (q (q (q (q (q (q (q (w 0x1cc61a083810741 0x4be09e812f00c5 0x154a09ec5f10aa1 0x824253473389f6) (w 0x1cde1b284a48e6b 0xa5427785e50b05 0x2040ec47398002 0x1cf62f885908e77)) (q (w 0x17022b5c5010ad5 0x1d062aa873f8bba 0x13c42774743878a 0x17ac28a44ef8002) (w 0x13c6000805509da 0x171a3a2c5e70acd 0x1d1e2dd85c78bfa 0x121a3a4c2e10761))) (q (q (w 0x17c42f7474b862e 0x12743a7c5650e9b 0x1d3c11147518446 0x1d4609287508ea7) (w 0x17ca2cbc4ff0b2d 0x5940e347558e66 0x1d660ad81c68eaf 0x14723adc34f0741)) (q (w 0x76227cc05509f2 0x54c1e8451d8162 0x177e2ef84788ebb 0x12723afc14300c5) (w 0x165c2ab476186a6 0x1d962f885228ec7 0x14042ac45518aa2 0x1d9e2fe85628ab3)))) (q (q (q (w 0x167a3b4c4330545 0x1db6300876b8bce 0x5a43b7c16b0005 0x1dce1c283a08ee3) (w 0x140e281859b060d 0x18023bac01f0005 0x7722e5c5cb0bce 0x1dde05d8203020a)) (q (w 0x17f42fd4779817a 0x1df610181d48ef7 0x1dc40e9477f8156 0x1e0e3b881d68f03) (w 0x47c1d047858156 0x8240ea47878696 0x1e2e10181d28f13 0x17ee25b87670bf5))) (q (q (w 0x16ba3b3c565044d 0x17be2f7878d8be2 0xc5c244478f8742 0x16d62db85b48f23) (w 0x1d3c11347938ad2 0x1e5e1fb84848f2b 0x120a3ccc3730951 0xa841bd479b8802)) (q (w 0x14542f585808f3b 0x1dd23cfc055052a 0x1e8e0ea87a1829a 0x41c06f47a583a6) (w 0x7663b881d88f4f 0x120a3d4c77b0b59 0x10ac3b447ab87ee 0x17ee2fd82208ed3))))) (q (q (q (q (w 0x1a4a3d6c31f0e19 0x1ebe33f869509b6 0xed22dfc5e70b7d 0xc5438047b185ba) (w 0x4f42b247b3863e 0x1ede20284888f6b 0x15223c6c78d0b21 0x151a3dcc5530bce)) (q (w 0x17ac29645478be2 0x7dc1a9849e8a5b 0x1ef627d85b08f77 0xf4a2dec5f10b79) (w 0x17742a547bf84a6 0x14d23e0c5f50a97 0x13f42aa45358a02 0x1f162db85f68f87))) (q (q (w 0x1f1e2e085dd0b29 0x126a3e4c5dd0be9 0xe923e0c1990f82 0xea40a447cb8b5e) (w 0xea6211849a8293 0x111425e47cd891a 0xadc15a84a48f9f 0x1f4e19d84a48fa3)) (q (w 0x1ed40e747d58836 0x14c23ecc2270faf 0xc7c24545318be2 0x1f763b182f28fb7) (w 0xed23efc3b7078d 0x12a23f0c2dd0636 0x120a3f1c3730416 0x103c0c447e5880e)))) (q (q (q (w 0x12a20c4c1930332 0xe1425c440f840a 0x13fe27f85328fcf 0xf3a299c5810529) (w 0x36c0ee47e984a6 0x1fb623a849c8fd7 0x164a0a4c1010291 0x1fc62f987ef8bce)) (q (w 0x137437d42f585ea 0x1a4c0b0871e8fe7 0x1fde3a081c68feb 0x11cc23a87f9878e) (w 0x11c423a84b88ff7 0x1ffe04a82f28ffb 0x1b613c806d04e9 0x126a400c5e70be5))) (q (q (w 0x15fc14a4803891a 0x69403144eb89d6 0x10c4151407780ee 0x18a402c4290aff) (w 0x12a2403c1bd0376 0x109c1e7480983fe 0x203605c80629017 0x1182407c43f07d1)) (q (w 0x10b425248118852 0x205622084bc9027 0x12a240bc3f90f7d 0x17a428f48198412) (w 0x27e000809f09d2 0x147e28c85d70abd 0x74a2afc055042e 0x7d40e3481b83f6)))))) (q (q (q (q (q (w 0x166e2fe859a903b 0x126a40fc095039d 0x1212410c1250f2a 0x2096200882389c6) (w 0x78c172810501bd 0x11d423885fa904f 0xf14239849a8bf7 0x1d7e099875e9053)) (q (w 0x20ae24f84730789 0x13ec27e85f30b82 0x149227dc5530aaa 0x16dc294482d8e8a) (w 0xa542798584905f 0xc7424344f38b52 0x16a601c80c48b0b 0x8f417748318232))) (q (q (w 0x20d611e82f29067 0x26c41bc34b1065 0x20ee09280be9073 0xf0a41ec31f0911) (w 0x16f429d483f876e 0x1d963b285909083 0x210e29f85dd0a4d 0xbca2c1c5830529)) (q (w 0x15da422c3c70f8e 0x1d1429e48478e8a 0x212626c871a8e8b 0xf42418c08f1061) (w 0x6cc0c0484b87ea 0x14f62f3853c909b 0x1212427c7450301 0x13f429f485189b6)))) (q (q (q (w 0x214e18f848689fb 0x75242ac0b103a9 0x154406248578156 0x145628a805490b3) (w 0x1492280c5010a55 0x1f1429445258bce 0x14ae3e485c08a53 0x98c1f045c18932)) (q (w 0x1f263f882f08f8b 0x1f0c29f485b893e 0x1f0e2cd85388a7f 0x20fa42ec59105e1) (w 0x17c42ba483f847a 0x122a42fc59104f2 0xbc2430c4070632 0x14ac1e248638692))) (q (q (w 0x11d423b849f10cb 0x218c3f8849c90cf 0x21ae169827a90d3 0x21b61b3830d0605) (w 0x21be06285510391 0x21c6061882d044d 0xa52439c4070911 0x23443745878b0e)) (q (w 0x21de0f586ae90eb 0xbc243cc34f0939 0x1d8c178487b8136 0x14e243fc1c910fb) (w 0x34402148818b8e 0x1292009c0730026 0x1ef42cf40d18862 0x15ca3dec3a10b3f))))) (q (q (q (q (w 0x9d4441c3050b36 0x221e22283e8910b 0xbb2284c5e50a11 0x17942b745918b22) (w 0x17a427480008adf 0x222624684b889d3 0x632445c3810609 0x200424e488d882e)) (q (w 0x20060e485538aa6 0x19ca447c47110fd 0x100c1e7489182b6 0xdde15083769127) (w 0x7722c8c5f10b21 0x164c176489583fa 0x12842c9c5f30bce 0xb341638468912f))) (q (q (w 0x5940ad86749133 0x219c27d81c69137 0xad41598284913b 0xaec20982a28567) (w 0x154a44fc46908d6 0xf6c1824553891a 0xdf6070837c9143 0x228e1fe844508d1)) (q (w 0x1462199c33303b9 0x147c02a45198bae 0x175e246849c8a3f 0x229616582c70765) (w 0x20060fb809b1001 0x14de28985e90a6d 0xc12094c0550252 0x152137c39f04de)))) (q (q (q (w 0x8f417645378a6e 0xe3c1c5879e914f 0x22a606f81dc871f 0x22ae31381610c75) (w 0x127242ec5f110b9 0xcbc25f48ad8f92 0x22c62f9849c915f 0x22ce18d82dd0759)) (q (w 0x10f42c085eb0ba9 0x17f42ef4295852a 0x17561c884be8b03 0xf7a2efc37f0985) (w 0x8f413c48b5886e 0x13b62768000916f 0x13ba28fc51f0429 0x22e60e181c102be))) (q (q (w 0x152400c3531001 0x134c11845198a32 0x6a60d4888c9177 0xe5a226c2cd0899) (w 0xb2c1cc43978596 0xb8e16382e28733 0x218203bc2cd00ed 0xafc16b486189c2)) (q (w 0x996014826485af 0xf201dc0270075 0x8cc123403d804e 0x92e119824a848f) (w 0x92221ec2c50879 0xafc16a42498466 0x1e603c814885ab 0x227a0a4c2c50529))))))) (q (q (q (q (q (q (w 0x13dc00042959132 0x627a800089ef 0x15227ac51700a9 0x146c02a45138a26) (w 0xcb62d3832c80ab 0x11e2208c5d30821 0x178c23c45178bc2 0xcb62fe832c88f3)) (q (w 0x173228dc5dd0af1 0x177420845798bba 0x15ee2db857a8823 0x145a2d1c5b70b45) (w 0x179c2bb45178be2 0x15362b6854c8aef 0x144a2a0c56d0a81 0x17ac28645138bd2))) (q (q (w 0x13b62f584ec8a1b 0x15c2299c5eb0a65 0x16ac000456d8bca 0x1562d580548003) (w 0x1512288c5610a21 0x158427b45458ac2 0xb0411a826489ef 0x9a6164826884cb)) (q (w 0x9aa133c2c904cd 0x58432c426b8592 0x36c0ef45618c8a 0x70c27741df80c6) (w 0x37444a45718382 0xb8426883b48b4f 0x16de0ae81808b57 0x135c2e6c3fb0905)))) (q (q (q (w 0x177641680c48ba7 0xf4c1e882b704b9 0x1a922f0c3f7056f 0x12fa2f1c4db09b2) (w 0x54c39d45e586fe 0x17a61fd84848bcf 0xfcc45b45eb89ae 0x17f628d82788be3)) (q (w 0x1d6239dc0950391 0xa446c565027a 0x1240cc4895815a 0x48c0624049836a) (w 0xe243cf41238066 0x15dc30041b58706 0x13d42b68264913f 0x15b623e87e684cb))) (q (q (w 0x6d616982d10369 0xc123f3c23d078d 0x22de25a876d8eda 0x22c45ec09d0e71) (w 0x230611c83c6917f 0x1c22461c3f707a1 0xd2c17848c582ba 0x166c29048c7811e)) (q (w 0x232e41d83071193 0x233609281170cad 0xa8a467c15d0789 0x15040bf48d18d0e) (w 0x148c39e883291a7 0xf1c2de857491ab 0x236611e88d784f2 0x23c1a588d51061))))) (q (q (q (q (w 0xb5427585889063 0xedc1f783c491ab 0x84410984f491b7 0x237e0ad87d891bb) (w 0x984470c43707d1 0x3c155804c91c7 0x9c06042ab8ffe 0x239e2cb87fe91cb)) (q (w 0x23a640f85510b51 0x1c52475c69f0545 0x239c2e148ed918e 0x1ed40e348e7878e) (w 0x23c623e870c91df 0xe92127c24f1125 0x19b415148f385aa 0xb1416184b491eb))) (q (q (w 0x3ec07e84b891ef 0x23ee11982f291f3 0x5fa073c0e705e1 0xb0c1d248fd8072) (w 0x137438d48ff857e 0x9c0614901898e 0x241619e83a09207 0x312483c03902f9)) (q (w 0x2372484c0330242 0x70c0af890b89de 0x15c42c1490d8382 0x2446216868e921f) (w 0x23aa2bfc6e70afd 0x10b42bf49138862 0x245636d82a28aff 0xa8a48bc1250445)))) (q (q (q (w 0x48427a49198de6 0x24762cd83089237 0x1b9435d861b0f3d 0x239447d879e923f) (w 0x248611982ec91f7 0x248e15f82c3073d 0x89a1abc4f306ad 0x1e7a279c1b90242)) (q (w 0xbca492c6190d72 0x882493c73d048a 0x88a494c1b10422 0x24a43cf81110426) (w 0x160c1dd84ee9257 0x24ae279892a925b 0x2492497c1b31041 0x1e5424e49258dc2))) (q (q (w 0x1d461a487509263 0x11f4499c385060d 0x24de28d8594926b 0x8cc340885f0ffd) (w 0x164c24e485f846a 0x45c2d449398686 0xc641da493b811e 0x30249ec4e105ba)) (q (w 0x75249fc2f30eca 0x108c4674941840e 0x17cc3f788a69287 0x251e1a48945893a) (w 0x1dec18288e30969 0x71a471c47d0b36 0x252e24d89498eaa 0x253623e83850969)))))) (q (q (q (q (q (w 0x253e39f85f50935 0xf724a8c9430846 0x8e41e74953886e 0xfc4131827912ab) (w 0x256629285b092af 0x13d23cac7950941 0x20321c6c583071a 0xb74146480d82e6)) (q (w 0x166428080be92b7 0x138c243495d85e2 0x21160ae884492bf 0xbca473c16111cd) (w 0x21123b2c93b0eca 0x1c841db823d011e 0x1004393867b0daa 0x21161f583fb080e))) (q (q (w 0x239c23b87dd0395 0xe406048e782c2 0x258e48e852092c3 0x2d24b2c2630611) (w 0x101c1344967803e 0x9a6270848307f6 0x72a4b4c1510319 0x69c4b4496b82ce)) (q (w 0x89c00585dc92d3 0xf2a005c0910fb2 0x8f41f988330f8e 0x25be0d584bc92db) (w 0x7224b8c74f0935 0x45411149738ec6 0x213e427822692eb 0x12ea3a2c74502fd)))) (q (q (q (w 0x146c2d9495392a6 0x25de26284868b67 0xe40c088430185 0x131425e484387e6) (w 0x25ee2d185ce92f3 0x2fa4bec42d094d 0x232405f497f8232 0xc3c2434981860e)) (q (w 0x26162c0854e9307 0xe624aec11712b9 0x25447349878206 0x26263e382ec91cf) (w 0xbc4182873d0b39 0x173c2d183049317 0x15e41f0498d87ba 0xd7c254498f8b42))) (q (q (w 0x264e3da81c89323 0x263e1f683b7131d 0x22fe19e8347117d 0x113246dc16111b5) (w 0xac42358461034a 0x23a20d2c401079e 0x171c1ee48e9812a 0x265e0cf855e932b)) (q (w 0x1e7a4ccc0a303a9 0x9042b84495892a 0xf742e385729337 0x124c24a499d84ea) (w 0x12563c682ec8927 0x1e36289850b0099 0x245a3c9c7930749 0x7bc11049939326))))) (q (q (q (q (w 0x268620083d2933f 0x268e1c283870abd 0x7941e2852b0941 0x26960eb81d502a6) (w 0xe7a2cfc59f0609 0xbb24d3c4990bde 0xf8a4d4c5b504de 0x21742d745cb8b96)) (q (w 0x9f649b827c9357 0x30a49bc1190eb5 0x22224d6c223105a 0x1e3c24e49af8ef6) (w 0x26c604a88628f1f 0x722434c34910d1 0x12224d9c1cf1172 0x84c3cf49b58626))) (q (q (w 0x1f740e749b78422 0xf2c3fd894e9373 0x8f4473494f82c2 0x26ee2b8858091cf) (w 0x1cea4dec41d0b05 0x1f2404a87ed10fa 0x100424247c9812a 0x114e22984bc937f)) (q (w 0x13b42b880830391 0x1f924e0c51509ea 0x2442b849c38626 0x271e0e781c7138b) (w 0x45c42cc859039d 0xdfc4a949c9811a 0x272e2bc859492a7 0x27361c383810f3d)))) (q (q (q (w 0x16724e7c59f073d 0x8f444249d18e9a 0x2756270879a93a7 0x6e44ebc127044d) (w 0x276e1fb848893b3 0x58411e87fb128d 0x16442e449dd87e6 0xab419f858293bf)) (q (w 0x12724f0c49d0936 0x13342c249e38922 0x222c4e8849c93cb 0x132c24249d18922) (w 0x27a63bd894c93cf 0x1e7a4f5c74d0a75 0x24c27649ed8686 0x55c39c49ef810a))) (q (q (w 0x14043024157883a 0xcbc14a49f18186 0x1cc03a893d0766 0xa1414580170086) (w 0x1ce18c84e105ba 0x49403ac3490741 0x24f62b585a48517 0xc2a4f9c1e503a5)) (q (w 0x98c18549f58b36 0x27e639e886293ef 0x89a4fdc10b0461 0x107c24d49fd824a) (w 0xfd444349ff891e 0x280e26984bc9403 0x4b609d812d00c5 0x4ee1ba84310959)))))))) (q (q (q (q (q (q (q (w 0xf3a502c1610795 0x11dc1e34a0787ea 0x21c0e44a09838e 0x283626387ce9417) (w 0xe8403880ff09e9 0x126a507c19b074e 0x594211881d08ea 0xd141aa89bc9423)) (q (w 0x7043f684ef0936 0x71c043809708ea 0x278a043c1f7039e 0x21943e64345868a) (w 0x278e2228a02937b 0xe82496c3b91259 0x126a1a0c3410706 0x1ec2501c48f083a))) (q (q (w 0x5a40e947b1861a 0x201637788049427 0x22da3b4c6ef0ed1 0x11f41c2898d08e6) (w 0x8c001498d84c6 0x285e24a839e942b 0x21e2328c6510545 0x7a43564879891a)) (q (w 0xd3c3c74a1983ee 0x26c04686349437 0x239e1f988e6943b 0x127250fc35305e1) (w 0xbc0624a218692 0x41405d402f8122 0x16a609285a8820b 0x288e16682cb0975)))) (q (q (q (w 0x21a2512c4e30d49 0xe82434c1e50102 0xdfc18349ab9356 0x28a62628484944f) (w 0x1c62515c5030b59 0x138c3514a2d8bc6 0x73643e81cc945f 0x28c627184cb0d5d)) (q (w 0x28ce27184d70d59 0xe8251ac4d70e05 0x21a40e94a379456 0xd3c312486983ae) (w 0x28ee0f787cc9473 0x77251ec4d70e31 0xd4c4564a3f8406 0x752521c08f1483))) (q (q (w 0xd2c4d54a458402 0x10ec25b49ab823e 0x1aa2523c47b0422 0x106c1e74a4991c6) (w 0x293620b81e29497 0xc2213ac26304e9 0x75a4bdc3e112f6 0xf1c0408a4f82a6)) (q (w 0x8f43f785bf1066 0x78a528c3ed076e 0x17bc2504a53820a 0x17be1a7811f074e) (w 0x29561a9808f10b5 0x12d252bc74707b9 0xedc4bd4a59891a 0x296e131897b87da))))) (q (q (q (q (w 0x278252ec3850609 0xedc3e24a5f9406 0xb4c1d247c587da 0xb4c09383a694c3) (w 0x2996047883694c7 0x7fc533c10503b9 0x9f613e82ec94d3 0x2472535c2f9079d)) (q (w 0xfb41e24a6d84c6 0x7ac3e44a6f876e 0x140014a718692 0x29d637b82a294e7) (w 0x59e1208167078d 0x2fa120c2030951 0x14ac24f482d905a 0x29e6004809e94ef))) (q (q (w 0x29ee04d834b0399 0x16ea53ec54102f5 0xfb411e83c7123a 0xbca53fc263076e) (w 0x98c11e83e11396 0x14fc0e349cb876e 0x2a0619783988a7f 0x25f2541c35312b9)) (q (w 0x5440ba4a858412 0x2a2637782a2950f 0x2892503c42d140d 0x10bc1274a2589c2) (w 0x2a2e1fd8886849f 0x20fa546c4d312dd 0x124449c483f87da 0x1ce20380729273)))) (q (q (q (w 0x27220efc1fd03bd 0x7c42f749c983d2 0x22de23e88b68bdf 0xe321c7c2c3071d) (w 0xb0c4e6438d8586 0x268e16189a2939b 0x6d2547c47d14b9 0x11fc53f41b58586)) (q (w 0x114e22e84529523 0x24d222ec8ff141d 0x123424e85ed0b36 0x10bc0d24a0f8692) (w 0x253e0f5894e834b 0x21fa541c08f1505 0xf1a549c34b0136 0x16642e282f30bce))) (q (q (w 0x16de1f985b68bcf 0x4aa54ac14d0005 0x109c48c412b8a6e 0x5542774537885e) (w 0x13944c1491982be 0x2a6620389b4952f 0xa54dc0a31489 0x2a7e0538a9d82e2)) (q (w 0x73c0e389c514bd 0x27160f5813d0e9a 0x1274210833f0f3d 0x297e2468a031006) (w 0x1594550c1b313f9 0x1ad436c8615138a 0x2a82551c16103d6 0x11d40e387330ace)))))) (q (q (q (q (q (w 0x271a552c16103d6 0x13d452f85f90ab2 0x2a9e108821309e6 0x271a551caa51545) (w 0x26bc2b149c783d6 0x10a425349af922e 0x105620a81da954b 0xf42554c0dd03b9)) (q (w 0xc742454aab884e 0x12e40d084b4955b 0x2abe21285828973 0x2ac6211815d0f81) (w 0x249a559c57113c1 0x25417849278126 0x2ade04b8570956b 0x73c0e381b911ba))) (q (q (w 0x2ae60f482270446 0x7223cec29b0f39 0x2aee09e874d0fda 0x21aa1bbc29b06ed) (w 0x134438b486b806e 0x11b424d4abd8e5a 0x129c15d84a8957f 0x99a561c4c51583)) (q (w 0x45c3ec4ac5863e 0x1d040e74ac7811a 0x2b2e246856c9593 0xa3414383ff04d5) (w 0xeb61b383ac959b 0x13b2567c0950c7d 0xf12568c9210116 0x11f43454ad38b7e)))) (q (q (q (w 0x15462a880be95ab 0x127256bc1eb141d 0x17cc4144ad985d6 0x20a62aa87330e7e) (w 0x2b6e38e81610d21 0x7bc4cf874f0f99 0x7bc1a4879495bb 0x2b864da826695bf)) (q (w 0x236a571c31701a5 0xfa23fbc1610fee 0x652164c2cd0592 0x25a2572c1b302b6) (w 0x131c5114ae7853e 0x2bae0db879e95d3 0xb3424684c30ded 0x7ac40142cb8596))) (q (q (w 0x17062e0883e95db 0x37a577c4d70909 0x17c0ed81e3040a 0xa5c1e08435053a) (w 0x13c202fcae7053e 0x49c0e081c3001a 0x89c40e81cf0426 0x15ac2ac8a470442)) (q (w 0x1f042f685f90ef6 0xaf4343815b15da 0x7bc0d986b30c26 0x89c08f8650801b) (w 0x17e4319856b1536 0xa7c14b88031042 0x24f418242bd853a 0x1bdc15e800c886b))))) (q (q (q (q (w 0x226427084cb0dc6 0x1a7c0df81b303de 0x18402d82cb1046 0x14dc20082c90dd6) (w 0xa7c02f86e70afe 0x36336841b053a 0x288a02fc1451149 0x140406142bd89a6)) (q (w 0x1bba278c0390593 0x4dc116400d801a 0xa5c0f281f90ca2 0x75214bc29d053e) (w 0xa7610481d312ce 0x27a14fc0b11281 0x814255461382ce 0x56c0e7465186da))) (q (q (w 0x1ace12b80028d0f 0x6fa44cc8b9103d 0x1194030846109c6 0xb1c16686ef0802) (w 0x2542452c05b001a 0x24f616588b983de 0xb3426b81bf08cd 0x34030805b058e)) (q (w 0xedc49e44678dde 0x1b9c33686eb07de 0xe143c7493d914a 0xfec0df84649283) (w 0x16c16382cd127a 0x1bbc10c800d00c2 0x98c4c7830480b7 0x1b7c49ec38500c3)))) (q (q (q (w 0x16c23386f292cf 0xb2c4a8405b8432 0xedc33683eb052e 0x138c23083fb0dd6) (w 0xb1c006805b0d3e 0x229437386ef059a 0x22944b386e6852f 0x1bdc23d84070d8e)) (q (w 0x1bac14b86f315d2 0x1a7c271846107f6 0xb34163800d00b6 0x29a434f42978dde) (w 0x16ea14bc29700b6 0x11fc1db894313ea 0x1bca165c38504c6 0xaf437b82cb052e))) (q (q (w 0x19b41f588a50dce 0x101c36383fb0dd6 0xb3437784e308c2 0x16c34f82c7001a) (w 0x236436d42978dbe 0xedc1f58039152e 0x19b445286e702ba 0xa5c37186df04c6)) (q (w 0x101c36383fb0dd6 0x16c34f84e308c2 0x1bbc16682c7001a 0x18cc18e805e801b) (w 0x138c14b86e3001a 0x36377805b0d3e 0x79c2fd888d0441 0x17e106899880b7))))))) (q (q (q (q (q (q (w 0xa5e17687f10931 0x74c15ec0ad1529 0xb2e0a6816e858f 0xb2a166c3851355) (w 0x3940734467803e 0x39e55b81ce81cb 0x299a06fc0e101bd 0x4dc11445fb817a)) (q (w 0x7c3b882ca826f 0xd243e442cb83a6 0x19b60ff84a68c67 0x8f43ff469f89b6) (w 0xe8415383a48d8f 0x19741b9872a854f 0x23bc11346db8e02 0x6cc0f386df88e2))) (q (q (w 0x1c22371c15b024a 0x11f438346e782c2 0x602377c6e30dd7 0x25f229fc4710a7e) (w 0x1c242ac873b03ca 0x1b2c3ff88e70b32 0xc3c18c84d90df2 0x174c23e84710e0e)) (q (w 0x1c22379c6e30472 0x1be436588e7140e 0x174c383830f0632 0x1c2c371847d0de6) (w 0x1c3c23e847b11e2 0x218436546f388fa 0x1bde371847d0e0e 0x1fc623e847b0e15)))) (q (q (q (w 0x2bb4452c2391495 0x1ccc2cb85f305e6 0x11c404a873b0aae 0xb6c48a48d983d6) (w 0x118c2358329087e 0xfec0d685671256 0x106c20e842109c2 0x185435a853f0e66)) (q (w 0xfcc0e388290db2 0x7ac238816111ce 0x1fc437b80390de6 0x23661fb88d88653) (w 0x11f419487090df2 0x1c4a194c7f10de6 0xca437d88e711b2 0x1bdc37986e30fe2))) (q (q (w 0x1bbc18784888653 0x21d2194c3fb0652 0xca438546e3822e 0x11f4386847d08f6) (w 0x1bbe0a988c28653 0x5f2379c47d0d45 0x21d62aa86f789fa 0x11c42a9c553038d)) (q (w 0x28bc2f4870a91b3 0x1c34194847d08f6 0x11f4338432988fa 0xdbc54443298652) (w 0x8143cc48ef86be 0x259e3b186c69257 0x20ea00bc01704bd 0x259c39d4999812a))))) (q (q (q (q (w 0x3419982a292cf 0x21de43b872e9447 0x286432f81eb0c91 0x79c0fa86ac9497) (w 0x2b9e0fa872e956f 0x2ba639381eb0d51 0x4ba3a1c743038d 0x34031412f801a)) (q (w 0x1d7e006875e80c7 0xa8a403c00d100d 0x340ef42a3801a 0x2036006880c83bf) (w 0x30a006c00d0259 0x230c20d8abf0a52 0xdc61b88302825b 0x2afe387847f0e4d))) (q (q (w 0x1c72578c2e511e9 0x1c1a579c70908fe 0x2bde38a8af588fe 0x2be633b847f0ce1) (w 0x1b4217ec2fd079d 0x19da57dc3f307de 0x2bf657d866907da 0x1b2a57fc03910e1)) (q (w 0x196a580c6d108fe 0x30a581c65508fe 0x71c582c557105e 0x4b2584c471160f) (w 0x4b60928b0902a6 0x1aa2584c33b0605 0x1b8a585c6a308fe 0x129455f46e388e2)))) (q (q (q (w 0x2bcc0b083c50836 0xc6457b4b0d88de 0x1bfc23f86f8961f 0x56c0d9853e9623) (w 0x1ca423f87108a7f 0x26d426587049627 0x1cba58ac4070652 0x2c661948b1789ae)) (q (w 0x2c6258dc1e514cd 0x7d44564b198996 0x2c5404a8b190692 0x133438c4b1588da) (w 0x21243974b1d898a 0x138438d4849963a 0xca458a84cb163b 0xca40f58a30962b))) (q (q (w 0x2c8629180c2963f 0x1c8c0b08b23938a 0x188c2368125025a 0x11fc39486f50d86) (w 0x1c4458f8a310652 0x4b619486d70072 0x19f2573c49715cd 0x2c6458a8329025a)) (q (w 0xca458e412d8996 0x1c6a096c4cb025a 0x2c2258ac4e5099e 0xf9425e4b098472) (w 0x2c6609685e887cb 0x2c3258ec12d137d 0x165c39f82f10676 0x5840e585570aaa)))))) (q (q (q (q (q (w 0x2be4579809514e2 0xfac23883131622 0x2c740968487090a 0x11fc5744b0d9632) (w 0x7940f587990e1e 0x27245818b070432 0x2c04579803902c2 0x494096847115f2)) (q (w 0x2c1e5868b19163a 0x25443f87d50fed 0x1b2436786d10daa 0x14fa3eac4710cd2) (w 0x19ba29fc3eb0072 0x1f5429f867512ce 0x2a8c37e453f88e2 0x79c29f8a710cde))) (q (q (w 0x121458e8b0d160e 0xa8a29fcb19025a 0x2c3c58047d586c2 0x2a8e4c18af68fef) (w 0x2c74588896715e5 0x79c58c8aa30fee 0x4b424384710a7e 0x1fde05e8b1a8a7f)) (q (w 0x19f439188e70e09 0x288e2158a2292cf 0x14fc05e8a691615 0x20fc3e386c69547) (w 0x2a8e58c8aa28f8f 0x2c6455181f5157d 0x2c364b78174960f 0x1cfc4a1882515e5)))) (q (q (q (w 0x11bc23887590aaa 0x4b4583848507d6 0x2a8c55f853f1616 0x4b658c8af91632) (w 0x18a29fc9670dad 0x4b439649678892 0x28343924aa38652 0x2a8c096870d08fe)) (q (w 0x2c3e1338a00960f 0x244a58cc4c71025 0x106c4a549138852 0xfe440b87e902a6) (w 0x1c324a5c46d08e2 0x2c763928b1b88fe 0x162c479494b9296 0xcfc3cf853301fe))) (q (q (w 0x17cc24e8a03069a 0x1ccc0dc81b10446 0x71c36f85650b5e 0x252c38f87f5138a) (w 0x714236847104da 0x4b430f86bf0dda 0x2c3c36fc1eb024a 0x4b43558aa3163a)) (q (w 0x1c7c3fa8b2291e7 0x1b7c369803911e6 0x1aac38b872b024a 0x11b437686bf0c3e) (w 0x1b7e583812d038a 0x221a12ac2550605 0x1b7c33c488787fa 0x20bc4cc46df825a))))) (q (q (q (q (w 0x11c40f3873b0aae 0x4b435587170e02 0x17543b446df8dbe 0x2c1e264873711e7) (w 0x223c19d88f30949 0x2c1c38080950992 0x4b4355812d03ce 0x2012479c6df1546)) (q (w 0x2c7e39b8b0785ca 0x2012591c1e50951 0x111425d84610722 0x13241f583ef0e4a) (w 0x11141fe8460964b 0xf1420d8b1d164f 0x11bc16e8b25078b 0x155439f88e70da6))) (q (q (w 0x2c7c38080950396 0x1b7c55184c90e3e 0x4b433c88f30fea 0x2a220e5c471038a) (w 0x302479c36906b6 0x1ec258fc557105e 0x19741b3886d0026 0x94c4ad802b0dc6)) (q (w 0x2c72371c12d061a 0x1b8a4adc12d161e 0x1c0455e895b0806 0x1b7c1cd8aa30652) (w 0x1aac0e5872b03d6 0xe443a446e3825a 0x68c54481bf025e 0x2c9c451842f084e)))) (q (q (q (w 0x1b4a0d1cb1d05ba 0x197455e81a312c2 0x155c19d8353105e 0x1b8c04a873b111e) (w 0xe6c551832908e2 0x1cac0f586790dbe 0x68e09686ab0396 0x1ec418180130519)) (q (w 0x127c1e4833b0472 0xfbc3928b270836 0x19e4237846d07d6 0xb741e282dd061a) (w 0x5f2009c70108de 0x4c369803907e6 0xca438f8abd1546 0x1cfc27e86df0736))) (q (q (w 0x71c39985f30aaa 0x71433c81a30fea 0x72c39581eb08e2 0x1c92009c12d0d56) (w 0xf1433c83ef0f9e 0x4c47386d305ba 0x71c55e85550e7e 0x11c40d1871f0fea)) (q (w 0x2a8c19481c508de 0x7ac33c86df0736 0x4b435581cb0e56 0x68e41481c68027) (w 0x12a4560835f1511 0x72e0fa894a837f 0xca623f89e30e49 0xf161b784330949))))))))) (q (q (q (q (q (q (q (q (w 0xa8a36fc2590545 0xca2371c42b0baa 0x2a8c096870d025a 0x8140ee40138026) (w 0xca61b782a2825b 0x1d261b083751511 0x1ec635081eb0e05 0x223e321847d0c6d)) (q (w 0x11ec31e48a38026 0x1fc4589494b8c86 0x1c3c0f58a2e8fe3 0x23624adc87708fa) (w 0x113c1a4884b02a6 0xc5c56283e90df2 0x258623e83fb13b6 0xd244b086e711b1))) (q (q (w 0x1c3c33887070df2 0x1b9e23e83fb0f22 0x228a46cc5930bad 0x1b9e26b895b0dce) (w 0x12742fc85590eb1 0x1c6c39789618692 0x1e4437387050cfa 0x11c41fd895b1146)) (q (w 0x1b9e3f884d708da 0x1b9c24283fb0fe1 0x1bce37986ae8dcf 0x1c3a2e6c4e10b99) (w 0x1384373495b88fa 0x1b9c451831d090e 0x11bc1f987e68dcf 0x276e478872c9147)))) (q (q (q (w 0x10403146e78dce 0x2a8e05c8062945f 0x1b9a589c4cb137d 0x3741734b2593ce) (w 0x11bc23887f8964f 0xf9626283e48ff3 0x18f2592c3fb1649 0x1fe2594c63708fe)) (q (w 0x2bcc0b0823d03ce 0x2c441f58b010802 0x25dc3a58485063e 0x4c5948af9098a) (w 0x1ccc1a488b08ff3 0x5843a581c71622 0x7ac5898af30996 0x2bdc59487f9157e))) (q (q (w 0x11b42388af91616 0x1fe63738b250026 0x4c59285851651 0x1fe637387f9099a) (w 0x7ac236847112c1 0xea2458c6ab0e56 0x7ac0e387330be6 0x1c7c3fa84c70e56)) (q (w 0xea60e2846d08e2 0x1b9c39581cb161d 0xea426387f9163a 0x72e3fc86e70d56) (w 0x72c38084c71161 0x2af43fc86e70cf2 0x1f3c3fc86e7095e 0x72e3fc86e7163a))))) (q (q (q (q (w 0x288203dc07b08c5 0x109c54443a988da 0x256c3974463885e 0x1b9e375871a88e3) (w 0x2ca2375c4e30395 0x8c2009c0130bd2 0x6ac031814108a6 0x1fc424284bd0172)) (q (w 0x72c37585e90026 0x50409880628027 0x1bae432849a8283 0x72a3fcc01311e1) (w 0x4c3fc872d13c6 0xf5a009c013163a 0x26c4d541cb8d66 0x4c56a869687af))) (q (q (w 0x1b5c23e86ca8ff3 0x1c1423e86f890cb 0x1d44258878e9163 0x23c6092846d0692) (w 0x73a4adc3fb0911 0x1d8c0e7496183d2 0x23741c488888ec7 0x27427684ef0a2a)) (q (w 0x71c0e7807d0382 0x17e42ac85ed0ef6 0x12340f58349093a 0x26c24688ac89db) (w 0x237e0d988de9443 0x68a55fc0310ae1 0x7ac45c842308ee 0x2bce17b80f895ab)))) (q (q (q (w 0x9420d80450f81 0x2b52012c25b07aa 0x2bca57bc15b07e6 0x2bdc38f80250036) (w 0x33c0f581b302b6 0x12340b88003019a 0x283c3d987010da6 0x242a00dc70d03d6)) (q (w 0x9603e81c1013a 0x158c3ac81cf0442 0x1f60ad81b30a9e 0x16942cd856b13ae) (w 0x1bb4067c1b3060e 0x1c341c2861f0d7e 0x242e33c81e70e02 0x1a4c38b86ab0e5a))) (q (q (w 0x2bce58384ac93af 0x1cac4eb8af986e6 0x19e439687170036 0x6e06486930d56) (w 0x275e34983d70e01 0x2372580c48d1435 0xe943fe857105a6 0x1dec09e85b50eb2)) (q (w 0x158c2b28569012e 0x6cc0ad82270fb2 0x1afc376811f03d2 0xc5436983850c3e) (w 0x6c04bc65d13ae 0xe1434986ab0cf2 0x6e38b872d0e1a 0x17cc52c89ff0879)))))) (q (q (q (q (q (w 0x20742a787330ef6 0x13e427a85db0ae2 0x267c1138213024e 0x13e60ad81b31252) (w 0x1d343ac89ff1565 0x1427c8565027a 0x5c43958003091a 0x1afc37683d9040a)) (q (w 0xe1434981e50c3e 0xe1400d80970e1a 0x1aac39686790e1a 0x13b200dc6930e2e) (w 0x24a4531844f0dde 0x1e5c2b585b507d2 0x1c242fc85f707ee 0x1be41a489dd093a))) (q (q (w 0x185c36e86b70d96 0x8c0b64097891a 0xfa422788c3079e 0xfdc3cb817109f3) (w 0x1b2457b86fd0bb7 0xc7c2468097141e 0x4b2377c317158a 0x2ace38789d7964e)) (q (w 0x1c0a583c5030ac5 0x1b0431086f1019e 0x2acc4eb8b0f870a 0x1bbe0f383170dde) (w 0x19bc4eb8ad70cf5 0x1bbe18b86ef0ce2 0x180c39e85a31351 0x238452c49a98bfe)))) (q (q (q (w 0x1ab41a483fb1352 0x1a8434d83850bd6 0x2b1418f86ef0d46 0x17ac34a46ef862e) (w 0x2b2c10d8a3691c3 0x238450783491352 0x1a2c3418689070a 0xc5c18f86ef0cfe)) (q (w 0x1c4c27c87968ddf 0xfec339868d15ee 0x12e40a484b489f3 0x12340b884f88293) (w 0x1b3435289d70e32 0xc5c562831f0dde 0x27742ed872289f3 0x1c142f5872f10ee))) (q (q (w 0x1a5c38d867d0dae 0xc5c562831f09f2 0x19c4507866e89f3 0x1bbe1c283d68bb7) (w 0x2386338866f0c8a 0x26a636586ef0c99 0x1c3c38186ef0cbd 0x2c024ebc3170bd6)) (q (w 0x283c3298ab3823e 0x275c0f58097070a 0xc5c562831f11c2 0x58411e89b8812f) (w 0x1c642468a4091c3 0x2384389879709ae 0x1bec32b81e90136 0xc7c04b86730d9a))))) (q (q (q (q (w 0x12743974097862e 0x1fbc3cb85f309ae 0x238417884750e46 0x7a404d834b1526) (w 0x19f436b87050cc2 0xc5c18f80970e36 0x292c50786ac812f 0x1a8c35286a10bd6)) (q (w 0x13e418b80970d5e 0x26e61a58a36812f 0x191c1c289d7823e 0x19fc34b868b0d12) (w 0xc5c27c80970d1a 0x283c36a401b8036 0x13e629583ca812f 0x1c24295c48d128d))) (q (q (w 0x1dbc4614a378e1e 0x12140b883e9089e 0x29c001476f87f6 0x8f424a83a09497) (w 0x1b54390811f0696 0x12561c28a0f0cbe 0x79424a8a370d95 0x125618f8a4b03aa)) (q (w 0x28de1a781f10f1d 0xe14588c11f091a 0x1be43298703163b 0x17ac18b876f092a) (w 0x250a24acac502e2 0xbb423985950e7e 0x1c8c1f9823d128e 0x1cbc1a581f10ede)))) (q (q (q (w 0x19f436b87050cc2 0xc5c562831f092a 0x113c1f444958bd6 0x8e411e8713079e) (w 0x12742f987ef05da 0x1c64246835303e2 0x1c6c36686fb0cae 0xc5c562831f092a)) (q (w 0x12561fd84850bd6 0x7943b7c0c903a9 0x1a843568a0f164b 0x125435786a30d4a) (w 0x125618b8a9b0bd6 0x752190c2e90641 0x2ca60518b2783ca 0x251a595ca9b0035))) (q (q (w 0x1d6a596c48d03e2 0x80c3958a2b9456 0x2ac0ea870d070a 0x47c39683210e02) (w 0x1c5c3558b2b0cba 0x26e2597c01b092a 0x2cbc3d687b3070a 0x1cb4595865d023e)) (q (w 0x6c24a87170d56 0x974011884a8037 0x164224aca07085a 0xeec45f49b9847a) (w 0xf1c4dc88350772 0x198c0f5867a917f 0x79c0f786949657 0x1cf40b088be965f))))))) (q (q (q (q (q (q (w 0x125245fc23d0b7a 0x39c0e34b31856a 0xa4184861681cf 0x99616082649667) (w 0x5e24bac21312e9 0x70c45e4b358076 0x27fc0e78b378382 0x39a59cc15b0eb2)) (q (w 0x46c27a4b3b9232 0x6e446e410d821a 0x21ee1a5887a967b 0x1c3a08ec11d14c1) (w 0x176c33d4a61870a 0x80c52581d4967f 0x2d0e0d982209683 0x1df25a2c1b3044d))) (q (q (w 0x47c51b4b478192 0x2d260648782946f 0x3d25a1c1e71685 0x22fc32c4b4b86c2) (w 0x182432786530c9a 0xf42325c6470c96 0x2b925a6c42d0806 0x7a45a24ae583ce)) (q (w 0x2d3e3458655023e 0x19325a8c0290615 0x19325a9c65b04c6 0x2d561c2865b13ee) (w 0x4aa5abc37514e9 0x10b4256406b80d6 0x8d452e86b696b3 0x1b541318a8e96b7)))) (q (q (q (w 0x86c1d04a8f8e1e 0x6e4095421b9112 0x4a25aec2210446 0xe841cf88f900de) (w 0x69c543406f8972 0x1d6225cc1db0253 0x15943bd813d0ffa 0x23e610284b88ffb)) (q (w 0x6cc11087fd0ac5 0xe142ce83068ffb 0x2d7e00d88f8950f 0x2d8638683170df1) (w 0xe8419083850f59 0xd2c04d885d0b5e 0x2d3a190c65d023e 0xd2c04d885d0aca))) (q (q (w 0x26fc3254b4f8caa 0x98c52e84d70b3a 0xe141eb865b07e2 0xc7c4d48b4f05d2) (w 0xc5c32943218642 0x10d4113464b8cba 0xe140f4811f0366 0x1b4c386843584c6)) (q (w 0x1b224d4c7b30e4a 0xc5c5b086ff086a 0xc843d9864b1352 0xf1a190c01b16be) (w 0x16f41db823d1136 0x12142ce867507d6 0x98c26b8305137e 0x19c4334866f070a))))) (q (q (q (q (w 0x19e433b831f062e 0xf82190c01b0642 0x2a4c42e84770b92 0x19840f4834b0136) (w 0x1ca41f8826311f2 0x1c4436b87050cfa 0xc84396831f062e 0x2b4443143218036)) (q (w 0x13b428a815502be 0x16d4523897514c6 0x17dc3bd856b0fde 0x10d62f685f90be6) (w 0xd243d685d70da6 0x1cac0f5848d141e 0x1afc30f87250cf2 0x10d42eb44ed8dda))) (q (q (w 0x1c2c0f5848d0692 0x1b7435b86cb0e1e 0x283c58744358c2e 0xc7c21a82e9165e) (w 0x1c9c5748a0e91f3 0x13b647c84ec9353 0x13b447ccb2b167d 0x1f0c0bd44ed85d2)) (q (w 0x56c531c30b0f87 0xe1433c83f10366 0x2a4e392870d04c6 0x1d640c08abf13c1) (w 0x16742ac85410e9a 0x6cc182815b0b4a 0x2afe1c2848d03d6 0x2a4e3d98a930da5)))) (q (q (q (w 0x16d43cf82d1073d 0x27442fb8115024e 0x12341c285d70f1e 0x2afe21c8abe95a3) (w 0x1b2413183f1131a 0x1c0c36c86150d6a 0xc5c5b0866f0dfe 0x13b627687b31526)) (q (w 0x6cc0ad87c30611 0x98c1f8867d0f87 0x1ca418f87110dae 0xc84276872d0cfa) (w 0x263c34743218036 0x283c1a4821a89db 0x13b44df84d70d2a 0x166c3b585ad0c02))) (q (q (w 0x1a241c28263060a 0xc7c18b868b0d06 0xc8434986970d22 0x10a43ea421b8036) (w 0x19ca549cac10643 0xfc438382630f86 0x19cc38a831f0d9a 0xd4c51047c38e2e)) (q (w 0x86c3e1868c9443 0x2864037421b8036 0x28cc2468a0f0692 0x180435389bf09ae) (w 0x166c3b588bf0b5a 0x98c1f883050b3a 0x1a8c34d86a1070a 0x1a94354831f062e)))))) (q (q (q (q (q (w 0x1a6430786af0cca 0x86c33f86ab0d3a 0x2d1c10dc01b017a 0x7c4594865c8d33) (w 0x1f0e386872b141e 0x1d6a45fc21b0d32 0x192c587c11f0b3e 0x2ac13181d50402)) (q (w 0x1cac3d987010da6 0x2d1c38683850e4a 0x192e10d801b117e 0xf7a3c1c0a30f05) (w 0xe9c0da83bd0872 0x1e0c32a811f0eb6 0x171c3bd85b5148e 0x251c2f685f70e12))) (q (q (w 0xd241f881e50bae 0x1c2c365876f091a 0xc7c38786170d6e 0x1ef452e4783968e) (w 0x197c131811f0696 0x2c9450787270daa 0x2d1c3c183851536 0x2c3c3294783863e)) (q (w 0x98c10187031536 0x1dbc36486ff070a 0xc7c18b878316c2 0x192e10d801b0c96) (w 0xe144d580810ef9 0x86c02f86450ce2 0x2a6c32247838c96 0x1e0c33d85db03e2)))) (q (q (q (w 0x176e325821b05d2 0x80433d8ab30c89 0x7541c281e50406 0x176c33780ab0ce2) (w 0x1c5c2edc64b0436 0x8f44c483c68c97 0x24742f64783876e 0x1f343b887128f7b)) (q (w 0x98c184859d0e9a 0x1c54383831f0d9a 0x192c3b781e50036 0x176c34c87190436) (w 0x28c5208656917f 0x123445f81d70102 0x1dbc34c81e50e32 0x176c32583170df6))) (q (q (w 0x39403745db8436 0x12341a48a0f0742 0x263c35389bf1466 0x1dac39e85ad0c02) (w 0x98c182859d0b36 0x1a8c34d86a1070a 0x1aa4355831f062e 0x176c34e860f0d4a)) (q (w 0x1cb4072c01b017a 0x1e0c3b887228bb7 0x1ca41f881d702a6 0x1cbc1a480c90cfa) (w 0xc5c36b8705168e 0x39438d85db063e 0x9e200dc01b0436 0x10e44a640e584c6))))) (q (q (q (q (w 0xa9c108879f0926 0x88c4ba8341023a 0x16942cd856b0b5a 0x98c185811f070a) (w 0xe14131876d070a 0x166c4448a8e823b 0x283c395421b8ef6 0x2d121a0c05f1652)) (q (w 0xe0c482449383ce 0x192e20187be8bb7 0x7040e1802714f1 0x56c3ac8181039e) (w 0x81457c46998366 0x1c7c3fa87de8edb 0xcec181823904a6 0x1bb408e83a10da6))) (q (q (w 0x47c1c2861f0d7e 0xb943b488928f7f 0x1efc380476984a6 0x1da438f47bf8e1a) (w 0x1efc1f883ef0da6 0x100c3f447698e02 0x1e7c09384928f7f 0x24a42eb834d067e)) (q (w 0x228434c47df92ea 0x166c2ac85411143 0x10e43ef85ed0bf2 0x187c35f86ed14b2) (w 0x22fe34983850cf2 0x241612989f70da5 0x1fd41db83ef078d 0xc0c11c89050e3e)))) (q (q (q (w 0x1d342d185d70676 0xe142ff86030b7a 0x4f429e88a0920b 0x158c2b285670b36) (w 0x1a4c33c86bf117e 0x237a450c38514b2 0x1a4a45fc6930102 0x1c32485c90b0efa)) (q (w 0x25d6380872b15ae 0x25d434987c30e01 0x79c34347c39216 0x2626499868a9217) (w 0x1bb434981e7019d 0xe1433c861f0d7e 0x26ac32e40cf8e02 0xe14067805f1357))) (q (q (w 0x1f0c040870d0e02 0xe1405189aa80bf 0x1c044ba870d0d26 0x17e3e1808100be) (w 0x15a42de85b50ed1 0x79c08f84930aca 0x1df43b686930cba 0x6c33c805f05d2)) (q (w 0x2f448288a0819f 0x1a4c0f5867905d2 0x1fd23b4c70d01c2 0x156455c81530c96) (w 0x21e436985f90ad6 0x1da432e811f023a 0x1afc376869303d6 0x1da638686790c3e)))))))) (q (q (q (q (q (q (q (w 0x1db61a7848d1281 0x1f0e12984030509 0x22861db83ef1285 0x79432e811f0ed9) (w 0x1cac3b481d51536 0x17c00d870d019e 0x47c0f488be819f 0x29433c86930cba)) (q (w 0x1aac02f80cf0156 0x33e1a78aba80bf 0x4341118b3d044d 0x70c505410d9252) (w 0x7a408687699676 0x17e02f87168edb 0x1b7430b86b70ed9 0x24161008644917f))) (q (q (w 0x4f446e85710eb1 0x2d0c2498a87024e 0x1c3430f86bf0dda 0xe1400281e7160e) (w 0x17c3928a9d0e1a 0x2d0a093c6790d26 0x25060f3815b0fae 0x1db62b585590ed9)) (q (w 0x7844bac33905cd 0x2d0410181d3029e 0xd061a0870c83c3 0x1c041a089d70cb9) (w 0x209a1a0c70d070a 0x8c181879d031a 0x2a6c0b981710006 0x2ac0ea820303ae)))) (q (q (q (w 0x6c39281270682 0xa8a02fc6ab00be 0x93c213812785ca 0x17c38b43418fd2) (w 0x15ac45f865480bf 0x135c243479d8ab2 0x2a42413c01b00be 0x1c8436a88bf82c2)) (q (w 0x10d621a89a915ae 0x1c0c4d4c48d15ed 0x100421a86fd0d92 0x26ae49e868a886b) (w 0x10d4348868f0d06 0x101c02f88270802 0x6c02f848900be 0x17c4ad882711f2))) (q (q (w 0x135c3a544358036 0x1b2a47cc05f086a 0x275e38787091352 0x1b3c4c68263157d) (w 0x1c74372861b0d76 0x184c36a4a0b8e42 0x7040e186c10c42 0x1d640e78a1108ee)) (q (w 0x14ec09e85bd0e9a 0x58405e81b302f6 0xba40708a0b165e 0x12e2309c79107d6) (w 0x184e4eb8613041e 0x1a3c1db848d1171 0xfac30986910d2a 0x59c2b846138f22))))) (q (q (q (q (w 0xc142ce85bd0a2e 0x2b4419f834d0b06 0x263413184390876 0x19a42468385076e) (w 0x2cac33886770cea 0x199c30586630cf6 0x100454c86130cd6 0x1e441f588f907f6)) (q (w 0x28ca0b3c05f086a 0x17c00d8487092e 0x7cc324443582ce 0x184e17288ea8a2f) (w 0x1ba475ca33090d 0x166c3b585ad0c02 0xe145078a19060e 0x183c34e80bd0d46))) (q (q (w 0x1a841a4848d0cfe 0x1be0b384350d5a 0xedc3568ab712a1 0xfec20086a90d4e) (w 0x1234037879107d6 0x199433f84350d5a 0x782037c05f02ce 0x10d603781678efe)) (q (w 0x1be43848b2d0ca9 0x2d5247cc70f0d96 0x19643268b53131e 0x29442d849d78cb6) (w 0x1c8436a834b0f0e 0x275c58887030e4e 0x23e654d88f9070a 0x123443481531521)))) (q (q (q (w 0x1aa4353869b0d46 0x121c47c8a330d42 0x23e61db895090d3 0x1c3c338870b0e12) (w 0x1c744fb86ce93af 0x1c3c24689d69417 0x1c8403086d493af 0x1d6a50cc3850e4e)) (q (w 0x282c08f859b0b5a 0x23e432d475b8cb2 0x12343ad8a370c8a 0x275c1c28a9b1432) (w 0xfac05581d503ca 0x123447c475b8912 0x199451986a90d4e 0x2ac0ea81e50eb6))) (q (q (w 0x256c200840710d2 0x122424383eb086a 0x1be02f801b00de 0x10d623a84730e85) (w 0x4aa3a1c16115a9 0x8442b5822700d2 0x1f0456e85f90426 0x12340d98a3b0846)) (q (w 0x1d6e1db88b88257 0xfac38a84010e26 0x1c64246848912b6 0x1bc33986a5104e) (w 0x1cb402fc01b00be 0x1f060b281ce80df 0x1c8c413c4010911 0x1ca41318309131e)))))) (q (q (q (q (q (w 0x17c00d806f0e22 0x21a420386d690d3 0x17c00d806f0912 0x6e00d806f12b6) (w 0x129a02fc1e70ff9 0x54c1e3406f879a 0x1ff606e8b4a879b 0x1b4a434c1b3133d)) (q (w 0x23e639288b987e2 0x22360f3888d1685 0x24b2505c56b10d1 0x97a50cc2ad0656) (w 0x1d4c2eb425f803a 0x7b4110475383e2 0xd7c1944a478366 0x294626b897c8653))) (q (q (w 0x129c1b0842911a1 0x296626b813b0952 0x245252ec3ff1079 0x2b0425383610852) (w 0x135c3cd4a798952 0x129c1b08912950f 0x145e1b08516951f 0xa8a559c1e70eb1)) (q (w 0x8143fe4ab98852 0x2afe04582f28ffb 0x21fa4b5c09d12d5 0x1f744b54ad58116) (w 0x3aa122c09d048a 0x146429780d9031e 0xe9c22e807101ce 0x125c51e8aa480e3)))) (q (q (q (w 0x36456087d481b3 0x2ae206cc2050952 0x25cc55f40e78862 0x1dc440b40eb8116) (w 0x7460b581d088bb 0x7c459380a30cc1 0x14be28089988a33 0x254297859905e1)) (q (w 0x6c31f87170e02 0x1f563fa86788a5f 0x20ea3eec1c315a9 0x20bc41d48178a46) (w 0x1c5c04a81cf0aae 0x8145ac81e70faa 0x14bc19d834b0cba 0x6c31f87170e02))) (q (q (w 0x29c4395452f838a 0x14bc00d87170c7e 0xc84253452f8e02 0x4ee26b813b0952) (w 0x1894190c6ef0c6d 0x81400d852f0276 0x4ee00d83210c4a 0x88c2b385251075)) (q (w 0x25a2190c125012a 0x217419d84ad082a 0x12b609d81db012a 0x205a1bcc33306f1) (w 0x12b609d8095095a 0xd2c26b88130ac1 0x4f442e881f0676 0x7941028817012a))))) (q (q (q (q (w 0x14bc09d8095095a 0x125c51e80d88277 0x12a4560837881b3 0x14bc24b8a3d01b2) (w 0x1f5c10f40d98276 0x281a1bcc1b302b6 0x73a256c8131662 0x19cc0ad85518aa2)) (q (w 0x79404a8205119a 0x6c09d80d90c72 0x49446f866e81b3 0x19ba09dc1e9011a) (w 0x81453c456182b6 0x1bbc09d86528ddf 0x36431a8a350df6 0x4ee297801b092e))) (q (q (w 0x18e43208ad70c6d 0xe1446547d78036 0x1f5c53880950e1e 0xd0c48748178276) (w 0x232e09e8abb0392 0x14ca487c02d0189 0x1454156840b0686 0x13cc57685d70222)) (q (w 0x17cc25b82231252 0x153c399877b0ace 0x1d4a4b5c1eb091a 0x2544a0475386a6) (w 0xbca4ccc67312e7 0x1c4c2008a0792aa 0x84c04a89251406 0x106c2ab85970422)))) (q (q (q (w 0x175c1a18aed055a 0x24960f587330be6 0x159c49284f30ce5 0x24960f5881f0e66) (w 0x249251acabb0a45 0x205c38c89991122 0x14be09d852f0fae 0x13dc2b880831325)) (q (w 0x160c4e3815902c6 0x175c20582ad0b0e 0x4f43a684b715da 0x158c2b283830ef6) (w 0x1ad430a8917135e 0x27821c1c48d0db2 0x15943a684f793fe 0x12344e388dd09e6))) (q (q (w 0x2fc04889ba8faf 0x2bb43ef88dd081a 0x20bc2b385f313b2 0x1f5c2a785570e66) (w 0x49436c86b50c2a 0x2baa206c703091a 0x1034337481793fe 0x1bec3d887030706)) (q (w 0x4ec29785610c6a 0x29cc2b8413b8036 0x10362b686a28707 0x12a425385171225) (w 0x56c332451783ca 0x158643e881e8a5f 0x103a2b6c13b0d55 0x8142b68a33151e))))))) (q (q (q (q (q (q (w 0x15822b6c4970276 0xd2c3558a330a2e 0x192228bc497012a 0x1a8431585170ada) (w 0x14bc09d801b0d4a 0x123420645178276 0x2541a4885d0bfe 0x14be4a686a2881b)) (q (w 0x48c307869d0a3d 0x18ac04a885d0a46 0x147e0d0852e8247 0x1d61c480fb00e9) (w 0x21742ff851f0245 0x103403a862b012a 0xd2442e85af091a 0x18ac04a86a50d5a))) (q (q (w 0x1a8428b86650036 0xb2c3be40758276 0xdc0c041238406 0xb2e09186288277) (w 0x1a2a1c4c01b00ea 0x6c533440d870a 0x14942b38b448a2f 0x23c166868a8a3f)) (q (w 0x145c166c2050c8e 0xe261c480750d1a 0x2fa28bc1b30b6d 0x1c3c6452f811e) (w 0x15b607080b48ac3 0xe2410187a50711 0x183e0c181948713 0x1d4624681ef0ea1)))) (q (q (q (w 0x18da14bc23d052d 0x1034145478d941e 0x166c4c4440d8d2a 0x6c314840d0b5a) (w 0xb1e16381d4881b 0x7bc3c647b18402 0x1e361c4801b0c82 0x1e32448c093121d)) (q (w 0x12bc10c82e90ea2 0x2c9c040883a8ea3 0x16bc280874d0bae 0x65a487c3490b72) (w 0x6d42b0841f030a 0x24c4f7803d05a2 0x142441d80c3011e 0x24840d988dd0a2a))) (q (q (w 0x15343f789fd1206 0x17e42f9856b0a02 0x84424681ef093a 0x4941d388ff0426) (w 0x13ca049c28b0692 0x19c40f7849d0e9e 0x243c14583850126 0x123403a8389081a)) (q (w 0x86417487510692 0x864174878d095e 0x29841d04093895e 0xd2c41d8959024a) (w 0x19043d8865f011e 0xe2420680930036 0x12bc10c82e900ea 0x2040f288ac8127))))) (q (q (q (q (w 0xd2424681d703a6 0x30a0c2c09302a6 0x15ac28089fd02ee 0x4941a485d70bf2) (w 0x24c3318497165e 0xba403a81850c52 0x5de10c84af0036 0x159c076818f044d)) (q (w 0x20ec29185250a62 0x1904466865f0696 0x2040f282030402 0x3b60a981d703a6) (w 0x3b20c2c5b511fd 0x24c25782190036 0x294434740ed82ee 0x18a433182cd02ba))) (q (q (w 0x5dc34a801b0126 0x12bc10c82e900ea 0x1d4076869301da 0x24e10c84af05d2) (w 0x3b60d983531261 0x7941008657119a 0xe2438c848d0f4a 0x24c346801b0c72)) (q (w 0x12bc10c82e900ea 0x63e0b483d082ef 0x19ca0cbc1210a29 0x19020bbc09302ee) (w 0xfbc46741b58246 0xc6c14242cd876e 0x13842c2438985ba 0xa8615088a8881b)))) (q (q (q (w 0x18ea298c3ed1395 0x26fc317863714b6 0x17a23a7c4e110c2 0x1d3c0bb475189c2) (w 0x1e2c3ba877c8f1b 0x1e3431e864102e2 0x1e361a1849c8eeb 0x19e23b0c1f10ec1)) (q (w 0xd6c402483b87e2 0x80c454c4a9094e 0x2a7c0eb48cf89ba 0xd4c2c98760921f) (w 0x108c0ae84f88b27 0x13642c244f99476 0x243e3b8890e9227 0x108c2f985bf107d))) (q (q (w 0x1d3c31e49259476 0x5bc00a80d28e9f 0x560b981710ebe 0x12343b685f90ec1) (w 0x24c6100878082df 0x2fa3a9c1170ea5 0x3f45ae45298a52 0x232a4acc9290446)) (q (w 0x89c3ec856502be 0x1fc39d48cb83d6 0x17e4196855901ae 0xd0c296849d0bda) (w 0x232c09089b70a2a 0x2540b781eb091a 0x207a03fc2130422 0x1564279873b121a)))))) (q (q (q (q (q (w 0x2aec2fc856501af 0x2540f5848d093a 0x149448489c0865b 0x159c0af8155027a) (w 0x7ac11387d90aca 0x14561098211012a 0x11e42b8802d0181 0x73c2ab8559105e)) (q (w 0xb604a81eb091a 0x5542b889851381 0xef401680c182be 0x145409088dd136e) (w 0x84c10881eb091a 0xb6196834306a2 0x165c17988910491 0x73c4748557105e))) (q (q (w 0x15bc1de80c1012a 0x6e410e88dd136e 0xcb41a88343005a 0x7ac24682110426) (w 0x442b8402d9282 0x13cc01985dc8023 0x226439d40c18242 0x15ac4ac888888f3)) (q (w 0x14562f685f90ef6 0x147e08b851f1275 0x281a06bc56b01ad 0x16642fc88030836) (w 0x177629e817e8a5b 0x1d3a3ecc1111235 0x1d440bb84e10b0a 0x1384242474f82ee)))) (q (q (q (w 0x232e200889982ee 0x45c04785290ec1 0x19345a9897a91d3 0x196432a890d8cb6) (w 0x123447484b90402 0x15cc259899491d3 0x98c276827913ee 0x1a3c11e83ef076e)) (q (w 0x1a4434180390d16 0x243432c48e991d2 0x754040893e921b 0x246e01c823d0402) (w 0x123448d875b0da1 0x5dc270848507d6 0x6cc3a288689237 0x24323a2c6cf0072))) (q (q (w 0xaf44f9491b9236 0x246c32a89d7164e 0x138424283eb0e8a 0xc2215ec75302ee) (w 0x1a44345826309da 0x1d3c47482bd0d06 0x255c20d8802857b 0x234a3a2c57d0bf2)) (q (w 0x13844df47538366 0xaf646582bc91d3 0x5dc15e826b00e5 0x226215ec74f017a) (w 0x19d215ec2bd07f6 0x121433b8401124a 0x5dc33484e10ea2 0xc6413480729133))))) (q (q (q (q (w 0xaf4206889900e7 0x4ec03e426982ee 0x25942d2859b0a82 0x181c1f881b302b6) (w 0x1f631e86310c5a 0x250444689ff166d 0x7ac03e413b83d6 0x13842c286370bd2)) (q (w 0xb0c45b407d82ee 0x18ba15ec2c1058a 0x5dc270807d0b0a 0x186c016407d84d2) (w 0x1d1244cc0950e3a 0xe430b88e50a02 0x239c04a81eb005a 0x229440147458802))) (q (q (w 0x35c2cc85f90ffe 0x25040f5861d0802 0x239c04a88990e8a 0xaf615e86dc8e8b) (w 0xe435e83f110bd 0x123415e874490bf 0x1f623a2c1c510be 0x35c111892908f2)) (q (w 0x23ea23cc56b0ab2 0x844109841d1212 0x25ac414882f0b2e 0x58457e881f0aae) (w 0x1f241a18351012a 0x254016485f83d6 0x217c35886110d8a 0x1b1435886110da2)))) (q (q (q (w 0x2c7c40f402d8e8a 0x226c01c80950e8b 0x5dc270879703d6 0xd444f6485f805a) (w 0x84c19684f31406 0x25ac2b385f30422 0x7ac0b0881f0e66 0x1b3c23c852c865b)) (q (w 0x1b143588611065a 0x25401683fb10be 0x218413481eb00fa 0x1034313402d82ee) (w 0x28ea03ec02d02ee 0x8f43ff87ef0be6 0x1ef2196c6690cea 0xa6c0d2447984c6))) (q (q (w 0xf441e7802304ba 0xba423c88030836 0x10040f58669095e 0x5dc196867109c2) (w 0x1d7440f44798cee 0x374079475d8802 0xf4c47a8021003a 0x4bc0a9842f0bc2)) (q (w 0x111c21f881f0eba 0x11e429683e90ab2 0xba4196840104ce 0x2884322809502ee) (w 0x21840f587c90676 0x5dc134802d00fa 0x862068176803b 0x9e40d988d30af9)))))))))) (q (q (q (q (q (q (q (q (q (w 0x1d44393870f04c6 0xb611e83f30072 0x121401684010e41 0x1cc016c6d509c2) (w 0x7401086410cf6 0x1dd4314401d82ee 0x7426c84970b0a 0xdb4207402182ee)) (q (w 0x1e2c101806e80fb 0x37603e862480df 0x2b04214835b0545 0x3ce10184a70952) (w 0x13640e78a1d01b9 0x286447140dd83ce 0x3ac17682450c6e 0x11dc1db863d07f6))) (q (q (w 0x165c39f8a05078e 0x3742a785570aaa 0x22ac1f9823d0ff6 0x740f382e90c76) (w 0x18c4316860702ee 0x6940b8816c81bb 0xf3c011825d0536 0x1364200842d07a2)) (q (w 0x8c06e862e8047 0x5dc00e8021038a 0x13642c282e9095e 0x3ca010c177003a) (w 0x23c3b240dd89b2 0x1a3c11e807d0c8e 0x5dc00e84d901ba 0x4bc0798682825f)))) (q (q (q (w 0x840bb801d09b2 0x4be26c89be81e7 0x8c26c806f0909 0x7425782e901e6) (w 0x226c4e4406f82ee 0xe4011807d0cb2 0x136425782e911ce 0x740378021038a)) (q (w 0x25446f402382ee 0x45c010806f03ce 0x8426c807d0c9a 0x21840118177003a) (w 0x37400e402182ee 0x226c40f402382ee 0x1b1c334406f83ce 0x1bc2ab859700e6))) (q (q (w 0x1d3c05e80230cc6 0x4bc01081770cea 0x65a00ec177003a 0xf340eb40218222) (w 0x14c453680810b76 0x1aa011c23d076e 0x45c297406b804e 0x1ce2848b3480df)) (q (w 0x72206ec11b044d 0x97a045c08b0386 0x139455640f38572 0x65e2168536825f) (w 0x9920d2c47f0f89 0x11fc4fb40298052 0x97e23f853084bb 0x3aa132c92b0ddd))))) (q (q (q (q (w 0x137445440eb8386 0xae623f8a6c84d3 0x16a196c1e9158d 0x11fc030405b8366) (w 0xf360f388de80c3 0x158223cc2371259 0x8dc50c406780ce 0x14260fb8b00846f)) (q (w 0x27421bcc1e706f1 0x7bc40b452d867e 0x14c60f587de8a5f 0x1c229bc47d15a1) (w 0x137c54240718336 0x19e01380668ac3 0x1e0a2f0c1f51421 0xb0c11b46c787da))) (q (q (w 0x14be0d7852e846f 0xa1a377c1f51671 0x25d451f474f945e 0xf3433c475d85d2) (w 0x1fe400e47658d26 0x1e0e3a8863e8eeb 0x1e2e3f8875113b5 0x1c3c2368a370e0d)) (q (w 0x1ef43d886548f7b 0xfac1c447bd8ff2 0xefc13183df0da6 0x26411c84ef0612) (w 0x18fc52085930112 0x166c0f886bf0c3e 0x12cc3b085ed0b8e 0x434246801d02ee)))) (q (q (q (w 0x7c400e86ed0c3e 0x12343b085f90ad6 0x1c941358679060e 0x1d842f6859b0e1a) (w 0x18fc0b3872b091a 0x38c5204389803a 0x1c7c0d98ab1044e 0x15ac1c4890f0cf2)) (q (w 0x12340f887610bf2 0x7431f81670e56 0xe2654d865c82cf 0x74349863f02ce) (w 0x252c3c187bc82cf 0x12c423e84af0596 0x1e2c0f087bc8597 0x11f425782e90596))) (q (q (w 0x59c25787f90962 0x17e4505867882cf 0x123400e83890ec2 0x7431f869302ce) (w 0x59c467872a82cf 0x59e00e869302ee 0xfa4176844f12a9 0xea438485f30fde)) (q (w 0x1c1c38789470692 0x2b143b7886503ca 0x1224242888f107a 0x12bc3f883fb0ea2) (w 0x1fe40b3847d08da 0x1fc20f0c167095e 0x59c25781e10bd6 0x59e257816713b6)))))) (q (q (q (q (q (w 0x1ae109806b02f1 0x29e053816b03ad 0xe820f0c4e11305 0x18dc13183850b3e) (w 0x18e408f834f08f6 0xb2e54c862f03c2 0x18941c4c20110a9 0x18d431f82cb0753)) (q (w 0x1d6a165c1c502ce 0x1dc438f43bf87de 0x1c0405581d7077e 0x11ec165801b081a) (w 0x7140b384af0432 0x28dc1d442cb891a 0x18e431b8385091a 0x18d431f863d0ea2))) (q (q (w 0xea616581c502ce 0x11f43f88b6112b5 0x12c6257840d0036 0xc443b880150e49) (w 0x6a00ac0ab03ae 0x12c4380801513b6 0x12bc10c82cb0752 0x6d400ac1c502ce)) (q (w 0xb2e206801a836b 0x6d41d4c2190961 0x1caa258c1c502ce 0x6d425887010efe) (w 0x560e28167002a 0x7140b383a90c4e 0x2b7200ac0150cf2 0x201439b41678366)))) (q (q (q (w 0x2ea0dac2e509ba 0x26a431743a98202 0x7431a863b0626 0x7a408e44b18026) (w 0x17ac132863d0c4a 0x181c258864109ae 0xc3c31c86310c5a 0x18d4189862f0c6e)) (q (w 0x298a258c013003a 0x5b22c9c3f104c6 0x113c46183cf04b6 0x164c31e817107d2) (w 0x18bc13381b302b6 0xe144df84010626 0x18d418786390c6e 0x18a42588013003a))) (q (q (w 0x21ac42389d882db 0x26342968439136e 0x2bdc31d44b184c6 0xd3429b4593891a) (w 0x98c4c684b10872 0x164a258c21107e2 0x1224439862f0802 0x87a29bc62902da)) (q (w 0x1240cc88dd01c6 0x73c31287690366 0x15ac2ac854d1256 0x129420d88db0b8a) (w 0x22ac318862d0c0e 0x174c31e40e38c76 0x13641b281e701c6 0x204c009801d0c6a))))) (q (q (q (q (w 0x7431a84d906ca 0x2c8c07145938026 0x4c00e863509ae 0x18bc08e863681c7) (w 0x18940f484d71386 0x181c31e80e306e6 0x7431a86310c5a 0x174c2c986390026)) (q (w 0x5b429b8641150e 0x38e00a86270c52 0x47618e87f90035 0x86416584af0ff1) (w 0x38e00a80e3095e 0x71a0b6c5cb096d 0x171c09e83e108ee 0x56c0bd85390a76))) (q (q (w 0xb2e0f580130366 0x16ec1b9c5c70349 0x1b4c386823d078e 0xf861f783b70636) (w 0x1a4c0f5848d12a1 0x201229bc01501c6 0x197409c86510ffa 0x13740e780810136)) (q (w 0xa1c015884c8b27 0x18fc00d82dd04d6 0x1a4c00984af0432 0x8f4369801501c6) (w 0x13f439f83c70472 0x1cac0f385930aaa 0xfbc1db83d90a6e 0x1c0433c816107c2)))) (q (q (q (w 0x4c25782190036 0x38c31f80150d26 0xf1c3a08592850f 0x26c328865c87c3) (w 0x38c143871e8a6f 0x7ac0b7812a850f 0xe6c376861f0d7e 0x12bc10c863f0036)) (q (w 0x1c7c0b087010026 0x167e00a80e30d26 0xbb41228237060d 0x4c30f870d01d6) (w 0x166c23b823d0796 0x1cfc2ab85970a9e 0x8f41f085930aaa 0x167c395816103ce))) (q (q (w 0x86400d870107e6 0x1a4c31f8013095e 0x3ae071871f002a 0x111c3af88f30769) (w 0x237211bc4dd087e 0x1974024804b00e6 0x6640858139043e 0x106c402835b0fc2)) (q (w 0xff40d9823708c2 0x3ac369831b05ba 0x1ccc27e854b0ace 0x13740f385930aaa) (w 0x187c0b0859f0e56 0x86431f801b0dda 0x543498013095e 0xa1c392871f0e02))))))) (q (q (q (q (q (q (w 0x126071867901c6 0x171c12e84b307b9 0x73a025c2630b36 0x1ce2a785ed15b2) (w 0x98c2468013123a 0x71c036802481d7 0x12c2a78573039e 0x2a8a012c2630026)) (q (w 0x16042b884f500ca 0x1234009823f00e6 0x1941c188dc8097 0x1afc2c080b900c6) (w 0x4c24686ed0c3e 0x38c31f80150d26 0x153c2f686ee80db 0x24e446c835100da))) (q (q (w 0x12e10982110096 0x1454036c3510275 0x3ac49c802511b2 0x187c0b7839b03d6) (w 0x86431f801b0e02 0x1bb435f8013095e 0x1c3400a80e30d26 0x38c33c86d31076)) (q (w 0x19e40f5804a804b 0x18fc35f86ed0c3e 0x38c38080150d26 0xfa421b844700b6) (w 0x19e4369826702e2 0x1c941fa80150d26 0x9601280e30092 0x24a40d9806b0925)))) (q (q (q (w 0x159c2aa84fd111a 0x7ac23b81c70e66 0x11dc40086790097 0x6c1cd86ed004a) (w 0x4c25782190c7e 0x123400a86930e02 0x56c349402581c6 0x38c33c801501c6)) (q (w 0x622012c02500b7 0x23740dc822700d2 0x27400085710a86 0x15ac2ac854d039e) (w 0x154c2fc81c10386 0x1bb430f81eb0bae 0x38c34987010d7e 0x22f2000c211002a))) (q (q (w 0x7040e181cf0872 0x1dec2c08559096a 0x1a600985ed0bf2 0x7042b880470311) (w 0x153c2aa85810a96 0x26dc2a281b90dde 0x7ac00985830b0e 0x11e4ff8211091a)) (q (w 0xd44459837f00d2 0x7ac000833b0686 0x197409c8025091a 0x1afc376861f02de) (w 0x12bc10c863f0036 0x1c0400a86930026 0x238c2f6406981c6 0x1c340348725008e))))) (q (q (q (q (w 0xd0c201848d03d6 0xcec459837f06a2 0x197409c80490002 0x1afc376861f02de) (w 0x18fc00d8701004a 0x1a4c00984af0432 0x38c33c801501c6 0x40b7804a8003)) (q (w 0xe6c38086bf0cf2 0x12bc10c863f0036 0x1a4c30f86ed0026 0x1b2000c0e3002a) (w 0x5bc28a849d0686 0x1c0424681eb0d7e 0x86431f801b0736 0x187c3768013095e))) (q (q (w 0x407180150d26 0x602d80e30cf2 0x124216853705e1 0x164c2ab859709ba) (w 0x1c04000872b03ce 0x4c25782190036 0x38c00a86930c7e 0x1374024842d0fa6)) (q (w 0x86400d80010e56 0x1a4c31f8013095e 0x19e2000c0e3002a 0x38c349800102b6) (w 0x46c4274001802a 0x961a2879f006e 0x12343498af70e3d 0x5433c86d30e56)))) (q (q (q (w 0x5c447c403781c6 0x27c00280030d32 0x15642a0876d039e 0x154c2fc81c10386) (w 0x1bb430f86bf0bae 0x1a4c39581eb05d2 0x407180150cf2 0x960d98024800b)) (q (w 0x23e413183dd0872 0x84c0f580130e4a 0x141aa86d30422 0x1afc3b685f90ba2) (w 0x1cac33c861f0dda 0x11e00a80e30d26 0x212c1e781711429 0xef4012404987ea))) (q (q (w 0x12439288f9008e 0x84410981eb0e1a 0x141aa80370da6 0x1db42fc8aed0836) (w 0x19e430f86ed0d7e 0x5407186930e56 0x18c17083ac804b 0x106406d84430732)) (q (w 0x2a24213818b03c6 0x96412d800305ca 0x197409c80a50606 0xdc002833b004a) (w 0x86400d80010622 0x543498013095e 0x1a4a002c0e30c7e 0x1b4c395848d15ee)))))) (q (q (q (q (q (w 0x9600a80e30cf2 0x1da43998567148d 0x12dc156840b0b06 0x1814576849d068a) (w 0x7ac009876d0bf2 0xe2c02f4037891a 0x1c34544840906ae 0xc0c156825905ca)) (q (w 0x2941b38aed093a 0x1c7c01b865d0a2a 0x1afc33c8005004a 0xba41cd86ed0c3e) (w 0x86400d80010622 0x7ac31f8013095e 0x1cac24680150d26 0x6e406e400581c6))) (q (q (w 0x222407e8222804b 0x24a401289b70f3e 0x280c04387330ace 0xf52012c1eb0026) (w 0x94c18180a9152a 0xab419d80250e3e 0x2bb424e83450836 0x1afc3b685f90c0a)) (q (w 0x418886ed0c3e 0x4c25782190036 0x123434981eb0c7e 0x38c33c80050e56) (w 0x4ac38f4025802a 0x1974052886d04a6 0x1bb430f8679004a 0x86431f801b0736)))) (q (q (q (w 0x7ac0008013095e 0x5407186930e56 0x6d400d4005800a 0x4c25782190c7e) (w 0x5407186930002 0x13744094001800a 0x960548254800b 0x1a4c33c815b0001)) (q (w 0x1bfa000c0e3002a 0x19bc2468751077e 0x7438186fd003a 0x11e3a887f0802b) (w 0x26f200ac4af002a 0x108c497404b8846 0x1bec246805b83de 0x7438186fd0cde))) (q (q (w 0x13e202fc001002a 0x1b32034c23d07e6 0x1a6236806900b6 0x1a438981ef11e1) (w 0x19cc0f7852a80d3 0x403486750cd2 0x6cc46985e680d3 0xfcc418865f0402)) (q (w 0x1b5438c8039047a 0x403487210cf6 0x16c37d406988de 0x1c0c035c6fd0cde) (w 0x1a6236800100d2 0xf0c2ed808502ad 0x16c42d488911146 0x1fbc16885010e7e))))) (q (q (q (q (w 0x229c13e85990b2a 0x8f41f98349024a 0x1a0c331868d0072 0x1a04342868f0d2a) (w 0x11bc03486890c1a 0x5600a800100be 0xfcc11d8421129d 0x1bf44d486c880bf)) (q (w 0x1c0c3378013003a 0x5600a8013003a 0xc12034c5210185 0xe144d7406d8656) (w 0x21e23d84b100e7 0xefa04fc38500c1 0xc3c2e640a9891a 0x30c37b852681bb))) (q (q (w 0x45c1f9803901c7 0x1952075c00102ba 0x297a07ec68b0712 0x30c10985230e9a) (w 0xe140d881b9135e 0xe44668657109e 0x1824327847d07e6 0x46e00081e10712)) (q (w 0x2c400181710cb5 0x46c0a981d70166 0x10741dc8ad28237 0xcfc52f89b70be6) (w 0x6c40dc8213069a 0xe1442789af0f1e 0x123406e868d024a 0x183423e83f30072)))) (q (q (q (w 0x46c348815d0d0a 0x13e207ec00101fa 0x5407580fd0466 0x1ae2075c3f30152) (w 0x193207ec6b7163a 0x3743668b1d0712 0x1b4434180150d96 0x19c2054c0a901d6)) (q (w 0x2152075c673163a 0x3ac3318645120a 0x2a6054801503c2 0x2ce0e980b31529) (w 0x1a2075c1e5164e 0x9ea08dc47d13ea 0x2a2095c3a50b66 0x6cc43840a983de))) (q (q (w 0x78438981250277 0x7bc36780010072 0x2a605480150cea 0x38a0abc1e10029) (w 0x4941f9803902ba 0x6cc42740e38002 0x38e07186d482df 0x1c62059c0b303a9)) (q (w 0x2a4390815701c6 0x1d0a054c0a90cf6 0x123400a80dd15f6 0x23245a840e38152) (w 0x2a9c4d741579206 0x1b344e283850aca 0x1b1435886110d96 0x4c0b080e31352)))))))) (q (q (q (q (q (q (q (w 0x2a424681eb0002 0x14ec09e89c681c7 0x7ac42781810fb2 0xfac27084828313) (w 0x1aec30d81b30312 0x78618780390dca 0x14942b885670219 0x84444d81e0821b)) (q (w 0x227c13d41e18002 0xed41bf82cf1112 0x1c7210fc10b075e 0xe44d6423781ba) (w 0x138410f823b83d6 0xe400983f104c6 0xdc32c8367046e 0x1aec30d830f03c2))) (q (q (w 0xde36780010dca 0x25340a4840b15d9 0x1ccc3bd85f30293 0xe1424680130a9e) (w 0x2764169879283c3 0x1f5c0af81551382 0x8441a6833f03c2 0xe144d7878f0426)) (q (w 0xdc3898125010e 0x1aec37286cf0e12 0x4c00a80e30c36 0x2a424681eb0002) (w 0x7ac0098072806f 0x10f41c784b480e7 0x17cc5768a030842 0x17642a787330ef6)))) (q (q (q (w 0x4c46e8055138e 0x844109848d03d6 0x37606e867680ab 0x3741db83ed0095) (w 0x54334816503d6 0x26da071c0370152 0xa9c1d2843905a6 0xe144c6852d0b5e)) (q (w 0x7ac0098125138a 0x19cc1f68263091a 0x27c30c41558ce2 0x1f2a04fc67102aa) (w 0x12344e2838505a6 0xe140ab80550242 0x19c404f8673024a 0x123415e86670026))) (q (q (w 0x159448b40558002 0x7ac30b8707138a 0x1cc339409f891a 0x27e24682bd013e) (w 0x27c35b80730d71 0x61202ac00100aa 0x23dc3708603024a 0x59402a409f891a)) (q (w 0xdc05480e30cd2 0x38e29789fc80ab 0xde01b80550ce9 0x17e427a8559138d) (w 0x2c1202aca3b036e 0xc0a0aac1250072 0x71c04084771182 0x14ec09e85bd039e))))) (q (q (q (q (w 0x71459781b30b6e 0x197c1b383f302c2 0x401c81611392 0x98c08d4185861e) (w 0x2adc0b7411b870a 0x1b541f981610432 0x61438c81250e42 0x1b5400080150072)) (q (w 0x19ec05480370e42 0x1dd43444015806e 0x3140af810c806f 0x45c04689c910de) (w 0x246404189b28153 0x13cc46e810d938e 0x57e0f5856b0ab2 0x195a0c2c8e90029))) (q (q (w 0x19cc28f87a50402 0x7447886cd0d1a 0x7943c08b2e83c3 0x7bc09d41e183c2) (w 0x19bc01c8125043f 0x7860f086c90df6 0x8de34689310cad 0x61400a81e10001)) (q (w 0x8fe009807483c3 0x12bc10c818503c2 0x91618789d483c3 0x5212ac2b90a71) (w 0x1932122c1e1048a 0xe43a686cd10f2 0x233411388710aca 0x9f633982598366)))) (q (q (q (w 0x19c436584f10bf1 0x9f40f88b1d10f2 0x962143c8cd03e2 0x3ae323864501d6) (w 0xe408d4287850e 0x198c3458691024a 0x3841c482370d06 0x1ea449b411b850e)) (q (w 0xa1e2468385129a 0x9f414382590ce1 0x253212cc0e103e2 0x198c345803913e2) (w 0x49407583890d06 0x10dc2468259046e 0x99c08d83f707d2 0x19cc01c80a881d7))) (q (q (w 0x17e208dc6190d9a 0x2c7443c86710f3a 0x7ac07080fd0236 0xf7207ec013013e) (w 0x1b41ab840b077a 0x9e457685d70552 0x15f42d285d10bf2 0x57c01c83f104c6)) (q (w 0x1ae436687070e2a 0x4c04f81eb0c32 0x5540ad87d680db 0x7ac36586b70c2e) (w 0x17e430281488237 0x4c246815f010e 0x17f2043c38503d6 0x2d6c35e85a107e2)))))) (q (q (q (q (q (w 0xe404382350466 0xcfc1a6801302ae 0x123409283850f1e 0x1ed43eb408783d6) (w 0x10e40ad85310293 0x57c2fc8605129a 0x55c04386b10da2 0x1b4092811b070a)) (q (w 0x7ac07e809f091a 0x92c13b406d8026 0x16c42808577005e 0xd416983a50b72) (w 0xbe2c1879f0ade 0x12d42ff874d13fd 0x14b41a6802f0872 0x4941c282630f1e))) (q (q (w 0x19a433986710cee 0xf04036860b0cce 0x4c04f81eb091a 0x29aa017c2110426) (w 0x57c2fc8aed0836 0x4c04f86190d72 0x57c2d18b5a806b 0x55c4a686050c06)) (q (w 0xd4092811b070a 0x10dc009809f091a 0xd613383f707d2 0xcfc2b5874d01c5) (w 0x1e3c30285ff069a 0x19c40928385129a 0xd430586670ce6 0xbc1fb83e9086e)))) (q (q (q (w 0x99c174848d0426 0xbe009809f03d6 0xb5a01ac1eb0219 0x9e413d8aed0552) (w 0x155c399857b0be6 0x1f642898589006a 0x1b609081110072 0x8ec036843b02d9)) (q (w 0x1c1c38a826307e2 0x123430c86b90d9a 0x2782036c013013e 0x1d3425b80350872) (w 0x158c2b2877b027a 0x245c38586b70c2e 0x7ac246806d00e6 0x19c2036c013013e))) (q (q (w 0x1f62043c67300e6 0x88c30c86b9006a 0x15ac2ac89171252 0xfa421b84b70c0a) (w 0xbc043806d07ee 0x3ac00981eb013e 0x540008267091a 0x1b7a017c24503c2)) (q (w 0x10fc1e7806d85ca 0xfdc3d583e9089e 0x540178826810f 0x27e21783ce805f) (w 0x1692071c4710039 0x4944db888b0592 0x3ac10d806881d7 0x263416882d30872))))) (q (q (q (q (w 0x1bc413183f10256 0xe409286210d82 0xe1425784710daa 0xb940cb40698e1e) (w 0x21c17c80eb879e 0x99c034872707ee 0x11c400e87030e32 0xbc0c28015095e)) (q (w 0x56017867b0002 0x16da017c21f0001 0xe410e8a3b13d6 0xe401740698002) (w 0x59c38f80690002 0x54369872b0e3e 0x5ba017c0150cf2 0x271c3ec406982ba))) (q (q (w 0x15ac2ac8227010f 0x28ec0b285f900aa 0x3f6108821303d6 0x88a086c1650095) (w 0x6bc02a856b0222 0x28ec0b28add0bf2 0x2bfc33c405583d6 0x1d4c2fc89fe8237)) (q (w 0xd0c1a883eb136e 0x2b44568771056e 0xe424686bf0102 0x1cac28f865d005e) (w 0x1bb4369861f0002 0x762056c0150e02 0x46c09080ad0402 0x7bc28f865d0366)))) (q (q (q (w 0x1c043958679005e 0x2b600a86d30002 0x27fc090838f00fd 0x25410881b3079a) (w 0x187c0f580d70bf2 0x1c3400086ed0d7e 0x1a4c0f587c906a2 0x1cac33c80ad00ff)) (q (w 0x2b600a87010002 0x401c811710e1 0x35e0d980150da6 0x4ae10087710a39) (w 0x7bc09580d70cb9 0x35e00a802f0e56 0x23e2095c12510e1 0x56c0d981890092))) (q (q (w 0x187c37686bf005e 0x1a4c36986790072 0x84400080150e56 0x57c2fc8aed0836) (w 0x430f86ed0d7e 0x19e405680d70d26 0x1c92056c0150e56 0x46c010843b0092)) (q (w 0x14cc376861f0002 0x27fc1c5841b055a 0x222425b88030bae 0x158c2b2877b0e9a) (w 0x1afc0f781b310d2 0x276c33c848d0dda 0x1b4c01784af0e1a 0x5600a872b015a))))))) (q (q (q (q (q (q (w 0x86212841f0b0d 0x1364383402f867e 0x1a432a81251256 0xfcc01c81b3065a) (w 0x1c24338868b118a 0x136403e40498df2 0xe405480750ca6 0x1a2430a86d90d6a)) (q (w 0x7425782190cde 0x1f408b86468153 0xfcc01c84d900d2 0x2b6331868f0d1a) (w 0x19d42a7837301b9 0x45c04683cd039e 0x11541da40d79136 0x191401c80690216))) (q (q (w 0x120c1f580d70cb2 0xc3c1b2807d0e6e 0x7402480a909b2 0x12609184af0ff2) (w 0x1a2054c1050259 0x19cc1f98039119a 0x2a405680490e26 0x1a2024c0bd0246)) (q (w 0x1a3c056c3f30072 0xfcc32c40d78cc6 0xe40d989c9109e 0x191404685508237) (w 0x49406b889b0236 0x2f409180a90092 0x2a4196864c8093 0x19a434181b302b6)))) (q (q (q (w 0x1fdc09180bd0092 0x45c04683cc8093 0x1d426c807d0ca6 0x12bc10c866f0d12) (w 0xbdc40940a9803a 0x1fe405484d7150e 0x540248123095e 0xd7c46840498002)) (q (w 0x2b0425384a90852 0x35e04688588153 0x46e25780750d11 0x1c4c37d88e70d19) (w 0x5402488ce8247 0x197426e807c825b 0x4b434987f51392 0x1b4c33c80010072))) (q (q (w 0x203ec0150092 0x1a2096c0150ef2 0x494096869303ce 0xe41f9807d0e2e) (w 0x1c7c36980010cf2 0x45c3b2407d8092 0x81432e8155811a 0x4b43498001002a)) (q (w 0x54134812d8092 0x6cc33c41578092 0x16e42b581ed044e 0x409283850742) (w 0x4b45ac833b0db6 0x125c0ab87170126 0x1c3425789db002a 0xda00ac07d0092))))) (q (q (q (q (w 0x218400a4037895e 0x7447886e68093 0x1234035807d895e 0x1ae02481e50002) (w 0x24e25780e30e05 0x5420389b500d6 0x38e3da849280d7 0x4941008a2b0ca5)) (q (w 0x1be437d811b070a 0x12bc10c807d1162 0x1f602481e50002 0x1ac00a83130f6d) (w 0x25a40f1407d80fa 0x94c20280ea8237 0x1ac03e8093002a 0x1fe403a803680d7))) (q (q (w 0x12410184af0432 0x135c241403780d6 0xdc189806b080e 0x17ec0004037802a) (w 0x1fac05d4037806e 0x13cc01483088093 0x17b42fc859b0ad6 0x8440f783bf0f9a)) (q (w 0x123400a826d0426 0xdc4ed870d0002 0xdc33c8167095e 0xdc38f80370e56) (w 0x93c5558a888053 0x762035c40302d2 0x804554806b112a 0x197408b80ec80d7)))) (q (q (q (w 0x1d633c81ef00d6 0xdc00a848d00fe 0x1f601b86790002 0x400a848d00e9) (w 0x25cc0004075806e 0x1f403a86930cf2 0x1dc40e54075806e 0x1d4380407d831e)) (q (w 0x1d601b872b0052 0x2c41b3820101f1 0x11408581170cba 0x7bc0d98ab1044e) (w 0x1d424680010cf2 0x7bc3e685f90ad6 0x12da022c0370e56 0x1c7a03fc4af13b6))) (q (q (w 0x152022c037008a 0x1cac022869301fa 0x1afc30f86ed0e3e 0x224a022c0370002) (w 0x1cac0f788030836 0x540228253006e 0x1174135405580ea 0x1d418682dd0f86)) (q (w 0x19e2049c045002a 0x402a85f902be 0x1cac376861f0d7e 0x67404340eb806e) (w 0x1fc111822102a6 0x1dec2b5855907a6 0x1542f685f90806 0x1234376861f0d7e)))))) (q (q (q (q (q (w 0x114129872b03de 0xdc000801500ea 0x24c349404581d6 0x1f2022c037008a) (w 0x19741a784a10836 0x15943a6840300d6 0x11438b81b313fa 0xa433c872b03de)) (q (w 0xa60008037002a 0x1afc249815b0291 0x7bc09286ed0c3e 0x11438b869300e6) (w 0x19e400080370e56 0xa601480370e1a 0x116047882d0445 0x8143288aa91009))) (q (q (w 0x1ae467802880ab 0x9a4039c9db02ed 0x1c0401484af0406 0x137402a4075806e) (w 0x20bc037870080ab 0x36402a865d0aae 0x1a4c0098219095e 0xdc014870100ea)) (q (w 0x79c40f40558002 0x1d434987d500aa 0x15601b87010002 0x2932035c03700d5) (w 0xd6c0748a8901aa 0x155c00284ff0676 0x54c0358693103e 0x11840f28b4d049e)))) (q (q (q (w 0x10b426e82dd04d2 0x5402a84030052 0x1c04000808f022e 0x1c042578073006e) (w 0xdb40024015806e 0x12bc00a865d00e6 0xdc38080550052 0xdc01481b5000b)) (q (w 0x1561018028802b 0x2bcc19d87730e19 0x6cc11385690b6a 0x140f680550cf2) (w 0x1c5c00081170052 0x5540004005806e 0xdc00a80050d26 0x561028028800b))) (q (q (w 0x5400080bd0091 0x601b80050cba 0x2072002c09b12c1 0x56277857102b2) (w 0x27401bc163039d 0x11e41e34055802a 0x23dc24686f080d7 0x46008881e80df)) (q (w 0x2ea039c4910f19 0x10942504075817a 0x21e48287a480ff 0xe432640938366) (w 0x195c32e88610186 0xd442128794813b 0x14943d8809c8177 0x21c04982270ace))))) (q (q (q (q (w 0xe4139817e813b 0x108c2c1856f0492 0x2b7c1d389210b22 0x21c448809d0692) (w 0x159c29e85250e7a 0x27fc03985690b6a 0x2ec11385650e9a 0x289c25f40878126)) (q (w 0x21e54180868127 0x12f40f1841712d1 0x1974266809d820a 0x17ec1008661119a) (w 0x21c08b8001017a 0x1fe1a8807e810f 0x2ee35b86170f3d 0x1e9a043c1ef010d))) (q (q (w 0x3560ee84bf066e 0x80406cc97503b9 0x2904236898a81d3 0x193c0f8808f06a6) (w 0xb0417486dd01d2 0xc8a043c0870586 0x1214075c487080e 0x3f6011871081db)) (q (w 0x12fc25e839312cd 0xc1436e410589a2 0x17120a4c2c1025b 0x10044ab415594fa) (w 0xfac07e4157885e 0x1b5c39484850e46 0x11c3a884e1137e 0x1b7405d404790c2)))) (q (q (q (w 0x3f607d89808177 0x57e3498a710e2d 0x55a0b3c0870d15 0x11fc2d084ed0a36) (w 0xe4c03a415784c6 0x5b62688075897e 0x78a07dc0fb017d 0x3fc07e417792ea)) (q (w 0x2ccc46488e481fb 0x2b943dc881e81ff 0x48c366418582b6 0x157a091c401080e) (w 0x29c438340fb81f6 0x265a0b3c16d02ce 0xf340c281110242 0x140a088c0950002))) (q (q (w 0xa2c34885ad08fe 0x12fc25e837f088a 0x1a340b386930996 0x64a090c08702da) (w 0x15542cb854b0556 0x8440f85110aae 0x254060815b0222 0x7ac3e483530686)) (q (w 0x3042af819b033e 0x1b840f580010043 0x25407e86190d72 0x29c40b386730026) (w 0x1c42060c16d0242 0x48606081118002 0x1b0c37a86230041 0x4c07e849710ee))))))))) (q (q (q (q (q (q (q (q (w 0x1a5c04a82190cfa 0x48400080c1010e 0x2f43bb870e8043 0x272043c68b0042) (w 0x101c01640c1898a 0x132c4f3867b01da 0x1cac01082e9017a 0xcd4173402d8042)) (q (w 0x129c20982a28243 0x12f425488af1582 0x97401c815682cf 0x1a44341866311a2) (w 0x25e450688610882 0x12fc1bf84c50baa 0x21c016875d098a 0x10c41ba84a482af))) (q (q (w 0x24442de82cc8313 0xc1c252859d0836 0x1a44468847f06c2 0x131450684410312) (w 0x131425f837f12f2 0x21c016875d0cc6 0x1a4423f89808313 0x624323808f141a)) (q (w 0xdfc0ab868d024a 0xb43ae84c5097e 0xb43ae8693010e 0x55e2628166810f) (w 0x6260438095017d 0x440cd855d042d 0x159c39d82f3044e 0x148c292813d0e7a)))) (q (q (q (w 0x3f407f80010312 0x21c38680950026 0x12432e40118d7e 0x440f281e9017a) (w 0x132403a4011810e 0x44092802d0e2e 0x1f4421983ce8023 0xb405e80c080eb)) (q (w 0x105453a40118022 0xcc41780fa805b 0x207c4e4819f0aae 0x1bd4311815b030a) (w 0xce04a80010022 0x1cba043c0110221 0x4400080210ef2 0x4008872c81f7))) (q (q (w 0x44610284a681ff 0x84008872f09ae 0xb20c2c0ff0002 0x8142548ac106c2) (w 0x19840c280210e5e 0x122016c0110002 0x2f40c2802d0946 0x433080210e5e)) (q (w 0xcec4ae402d8022 0x84008872f094a 0x126016808f0002 0x156429a8071044d) (w 0x16642b285af0702 0x1f7442e83d701fa 0x188c34b87f9156a 0x400886c30dea))))) (q (q (q (q (w 0xd2c0478117010e 0x4010884901f6 0x19f2010c02d01fe 0x84024841b0066) (w 0x4401680fb0d2e 0x1972008c7f70002 0x3a2010c5fb0402 0x3ac4f3402d85d2)) (q (w 0xce17480bd0996 0x1d444df8b031219 0x121c18c84cd0caa 0x84019802d099a) (w 0xb620389e68043 0x412019c91d0a9d 0xfec4f340498b56 0xe412a817e80e3))) (q (q (w 0x132c25f408787e2 0x15a42da828b06fe 0x4434681250446 0x48c4f340e982be) (w 0xba40748a710ce6 0x3a6010816d02be 0x19ec39381b3010d 0x1c3c43080710daa)) (q (w 0xc8438c40878e56 0x840748695010e 0x10a42bf40218022 0x3a61028166810f) (w 0x30432e40eb8042 0x131c01080bd01d6 0x4402240218042 0x24a010c021022e)))) (q (q (q (w 0x23c50f40458b3a 0x21844df853e8127 0x11c34b84e105d2 0x1982023c0210002) (w 0x27e44638081148a 0x88c39785650e7a 0xba405e80ed09ae 0x11c38d81250022)) (q (w 0xde2075c0210002 0x19f40758697012a 0x44023871b024a 0x1fdc01080010e5a) (w 0xcf4175806a8023 0x2a4c2534021868e 0x1ae2668982808f 0x560e480830029))) (q (q (w 0x11d424780eb8b06 0x2c09e834d067e 0x3b62b287951042 0x128423a834d01d5) (w 0x1244075c9ff0936 0xe94138803c81f7 0x14042da830b0186 0x17b42fc85f70b36)) (q (w 0xf407d849a807b 0x270427483870a0a 0x2074048808302b2 0xc1a01ec0130392) (w 0x15ac07dc2231346 0x126c2f685f90b36 0x3f6092801308ea 0x1ccc2cd856701f5)))))) (q (q (q (q (q (w 0x6bc07e803d0a9e 0x49400981ef036e 0xf407689fc807b 0x1e3a01ec12503de) (w 0x271c23a8583067e 0x3b609281ef103a 0xc2c061827105a9 0xe8419f85330b16)) (q (w 0x166c41785b5074a 0x2734076854f0aae 0x4c0db81af0322 0x3b6212841f024a) (w 0x278200ac5710029 0x19ba07dc5830922 0xc1207ec0110712 0x16ec131859b0bca))) (q (q (w 0x3743348a6f0ce2 0x19bc26680131386 0x2c4c33a84230022 0x19c206ec0fd0cc6) (w 0x226c06e8673007a 0x19d421180fd0cc6 0x19ac333860b1626 0x2bc206ec6790cf6)) (q (w 0x4433783c50856 0x19da07ec4c5094a 0x270c3348a6f00e2 0x37426280e881ff) (w 0x2a940df40dd8cf2 0x10b417e8b18820b 0x56610181568247 0xf455d80ed0ecd)))) (q (q (q (w 0x23408b81ed069e 0x27e36f809e807b 0x3fa076c0110cdd 0x19d444d84231592) (w 0x20429440ff8f36 0x19cc1a789a50942 0x45c076867900d6 0x108c06e864503da)) (q (w 0x3fc187867282bf 0x57c331808d007a 0x19dc2008675076e 0x182c333866b00e2) (w 0x19c424283eb03da 0x19e407680dd0c8a 0x53417d81d6807b 0x3fc1f28b0c81ff))) (q (q (w 0x78a07fc485090e 0x12fc20b8397020e 0xd941af88f512f2 0x2fa07ec0fd078a) (w 0x20bc3318645011a 0x3f444d81cf0aae 0x19ec07f8663011a 0x191408b81ed007a)) (q (w 0x132c33c80ed01ba 0x132c3cd403d8cf2 0x540b189c6817f 0x3b60b0818081bb) (w 0x3f60a181410035 0xf2207fc5c707c5 0x2a8423985650b7a 0x57e0ae842300b6))))) (q (q (q (q (w 0x250a0b1c8410795 0x10bc309416787e6 0x10040b6c3cf084e 0x6c009867e82ff) (w 0x6163b986a28303 0x438280110c85 0x63e202883c8313 0xbc20c8c03910b1)) (q (w 0x7b411341978ec6 0x108c14b419b823e 0x6be26f897c833b 0x6d62188429024d) (w 0x19220dbc3d90971 0x7260fc81bf9536 0x724250834f037d 0x1abc4f286a4837f))) (q (q (w 0x6fe0e48803037e 0x7241a982f50bad 0x279435789130d5a 0x192404086a7047a) (w 0x108c0df41c98146 0x17ac12f86a8837f 0x1bcc00d41cb8d46 0x6fc0e586ac83b3)) (q (w 0x1a9441b87ef0be6 0x20405186490392 0x293c36341bf8d4e 0x1c435441c98692) (w 0x7643be86ad0392 0x6fc206869b0d4a 0x6a0dfc6a70d36 0x218401686af08f6)))) (q (q (q (w 0x6fe0df8a5d0d52 0x10040df8b490911 0x28c43a541bf837e 0x6fc35081d9095e) (w 0x283c51841bf881a 0x80432441c9944a 0x7940e486a08397 0x29242f641d983aa)) (q (w 0xe1402587cd076e 0x1a9c1f98a31091a 0x1a9434d87710cca 0x75c0a9830f0626) (w 0x76424081d503ca 0x1e8418089a08097 0x76402586a283b3 0x12e20084891466))) (q (q (w 0x28cc35081c90d45 0x6060df81808393 0x71c23b81670cc9 0x17e42f985590b7e) (w 0x1b20dfc7cd02ca 0x5fe200817f101e 0x109c0c584370831 0xb9436f88b70006)) (q (w 0x98c200816d04b6 0x6fc353817f0d52 0x1a6c3518267070a 0x135c55b8a33091a) (w 0x132c5188a25047e 0x28c411f8a9909c2 0x5b633f84e10996 0x1f342fb85b50309))))))) (q (q (q (q (q (q (w 0xd3c08c804b0d4e 0x28cc0e483890c92 0x6043158a31144a 0x12e0b684e10996) (w 0x7940fc82c70c91 0x12e519816d0096 0x12120b6c15b0321 0x2c7c0e7417f8096)) (q (w 0x5fa0c0c03902c2 0x16c43b94185880e 0xfbc52b88da8317 0x1b1a0c8c013076e) (w 0xfc447e41bf8692 0x20d404280208393 0x249c2de873d1372 0x48c3cd402187e6))) (q (q (w 0x22040be40858802 0xe4091c3f1034a 0x1a8c5858a5a82fb 0x100435385e90d52) (w 0x5fe0c2869b02fe 0x5fa0c2c26311ad 0x11dc375404b8096 0xa8a0bfc1a3086a)) (q (w 0x1d1c53741a3849a 0x1d3443c41d9834a 0x77656581f70bfe 0x8c20f0c42314ed) (w 0x122c06680b9100e 0x784450421389c6 0x1fc039858283c3 0x12c355407393fe)))) (q (q (q (w 0x16f43a6882a80ff 0x86e08c80d6842f 0xbe24e802f0935 0x5da10ec4cf097d) (w 0x5de0eb80ab0252 0x7940f881570e4d 0xe42ee8567044e 0xc4c31e86770da2)) (q (w 0xfac0008729062e 0x55e08f8487090a 0x4431e877102ed 0x1644236804482ef) (w 0x1b44385823d128e 0x5dc38e84cb005a 0x79410187270692 0x11635480010e52))) (q (q (w 0x196c26581b302ad 0x19dc00087290712 0x5de0fd86a882af 0x4354415782ae) (w 0x23b431e421f8e52 0x7ec0224223863e 0x5da022c1570dfe 0x1c5418e863d0022)) (q (w 0x1c542708487008a 0x1ac10f4157808a 0x1c540ab86ff152e 0x11639287a5008a) (w 0x62a035c6e30949 0x6ec11541578fde 0x1140f3869082ef 0x11e10280468317))))) (q (q (q (q (w 0x1c720ddc39b072d 0xddc08d4233937e 0x1ca439284cb008e 0x12e4077839b0002) (w 0x1ca42658852808f 0x1a444ee823281df 0x11c2078727008a 0x3bc36887290996)) (q (w 0x437f80110c7a 0x11e33b818b0e4a 0x2acc01a847509ed 0x2a842b2813d0e9a) (w 0x1ba435e861d0c7a 0x114348892b0e4e 0x1ca426580470cee 0x1d2c0c587250002))) (q (q (w 0x439484cb008e 0x2c4c39440358e4a 0x1b42023c7250002 0x1c74429867711c2) (w 0x26c008863d008e 0x1ca426580450d22 0x196c0c587250002 0xe406b4047806a)) (q (w 0x46c3a5863c8237 0x47c022869102c2 0x270c36880350cb6 0x132c02386ff0cee) (w 0x62c39280010e52 0x23451a80c48467 0x1c9c31e834f0072 0x1c7405f8085062e)))) (q (q (q (w 0x270c36886770466 0x196c08f80470dfe 0x439484cb006a 0x114348818b0e4a) (w 0xd441286a8806b 0x2fe216866c808f 0x1c92023c0470e49 0x11c38e40c589c6)) (q (w 0x540488036808f 0x82c253401589ee 0x4de0fe8136806f 0x62e01a822b0d51) (w 0x40640381010459 0x62e0c580350d52 0x165c24582230dfd 0x1c942ab84071386))) (q (q (w 0x5841cd808d039e 0x11434880470cee 0x18f442987248447 0x13ec3ac42238446) (w 0x88c57e823390ce 0x114348867702c2 0x1c9c0238423069e 0x196c0c581e503fe)) (q (w 0x8b2023c0350d52 0x1aa402381fd001a 0x11c0fe8177006a 0x32023c0350d52) (w 0x360fe822d02ee 0xd435480c5008d 0x7fc26d84a8806b 0x3160fa8632808f)))))) (q (q (q (q (q (w 0x1bfa0bbca970dfd 0x62e35480111306 0x1c5427284cd043d 0x62c31e421f806a) (w 0x62e01a8715043e 0x1a4447388250e39 0x1b4431e818b008a 0x62c01a871502ee)) (q (w 0x19dc01a871510c2 0x161439241778e4a 0x1c5400087290992 0x1ca20c5c177006a) (w 0x1c94000821f01aa 0x8640c58045041e 0x134418e879a841f 0x5dc01a87150e4a))) (q (q (w 0x8ce21182328447 0x2bf4119833b0091 0x2b6c392831d01de 0x1c9c33b82230e3a) (w 0x114348818b15d2 0x5dc10781390432 0x11625780350e2a 0x11602280010e51)) (q (w 0xd438a831d0e49 0x201c354404982ee 0xecc0848231008a 0x1aa410f8049028a) (w 0x5dc01a8715008a 0x51422f82308093 0x114354812f043e 0x1240bb80350e2a)))) (q (q (q (w 0x1160848806806b 0x5201ac0350e49 0x109c230401583ea 0x3be3cb80348093) (w 0xd20bbc3fb0069 0xf64226418b87ea 0x87e1ec826a841f 0xd2111c4450069)) (q (w 0xf640ba423587d2 0x8de1fe803482eb 0xd211dc3f90069 0xfdc01a423f87fe) (w 0x92e21f8034848b 0xd2126c44b0069 0x5c401a4255888e 0x9661f3803482e3))) (q (q (w 0xd20b9c1730069 0x280401a425f901a 0x9ae545803484d3 0xd2138c7cf0069) (w 0x278c01a42739096 0x4a61ec812884ef 0xd213ec8870069 0x2a7401a42878bd6)) (q (w 0xa5e1ec87f08517 0xd2153c4950069 0x203c01a42a9895a 0x1c603880348557) (w 0x216a01ac5e90069 0x7dc0e682ad88ea 0x520e6c3530136 0x2344bf42b9891a))))) (q (q (q (q (w 0xb260f98686858f 0x8aa16bca25090d 0x258c06141018202 0xb860fb88788187) (w 0xbae38d84cb1385 0xfcc2aa84fd01d9 0x1c4c0d982c90072 0x23417580850d9a)) (q (w 0x18e401e892b0cae 0x216352871b0e96 0x24ac04281ff01a9 0x21638c88490e36) (w 0x26fc38981810ce5 0x1d2c31c808d03e6 0x435287e30cae 0x451689c30d9a))) (q (q (w 0x1a92042c719010a 0x2b0451140d5808e 0x1a9406a869f03fe 0x1b34363828681ab) (w 0x1c4c19d816510a6 0x3543528a69008e 0x35638c80850df6 0xca076c33b008d)) (q (w 0x3a432b403384c6 0x1b340198005800a 0x56c51484050e0e 0x4c00e871b0ce6) (w 0x5da019c6fb01de 0xc7c38386cd14da 0x1c6c2a78a2912ee 0x4431c8013003a)))) (q (q (q (w 0x4c00e871b000a 0x1c64019871302ca 0x1604286fb01aa 0x2122019c31f12ed) (w 0x1bec00285e3003a 0x160098719010a 0xec026850d0a0d 0x1600287168077)) (q (w 0x342042c1f30f81 0x105419440d589be 0x1a32074c66d0952 0x12ea0c0c0051496) (w 0x6040e842eb8446 0x1a341048a130006 0x1a320c0c719000a 0x1c6426f80051032))) (q (q (w 0x754063829c83a3 0x4c440340c78412 0x31c116429d8456 0x119c3c440c78412) (w 0x75217ac20903a6 0x1a3438c820905fe 0xbde19181d1000a 0x101c38b88510e31)) (q (w 0x136c243871705ee 0x1b1a17bc7170e32 0xc7c37d86cd02ba 0x74419d84870e96) (w 0xbdc0c087130ce6 0xa1c38b871909b6 0x1c6a0c0c7170e32 0x1a34000871702b2)))))))) (q (q (q (q (q (q (q (w 0x6043528719000a 0xe2446680c2800b 0x7ec35241598d4a 0x2894000871a8303) (w 0xbde24281d18996 0x132c24342f982ee 0x1c6c00082d685f7 0x7ec05942d785f6)) (q (w 0x98c57a803902b2 0x1c1c17c83130d9a 0x2512059c67305ae 0x289401a415986a6) (w 0xb5e05986fb0022 0x76c25e814f0351 0x1c6c58a81fb03a6 0x2cc37d80110d4a))) (q (q (w 0x17cc2118498829f 0x6a600288a10b7e 0x6a41a9800d0cad 0xb5c002814f091a) (w 0x1bec00886a50ce6 0x1bec0088a250166 0x1e04389414f8166 0x440c0414f829e)) (q (w 0x2ce0a780b30df6 0x1c4a0a7c169056d 0x1d2c37d89bf0046 0x1b343838af507e2) (w 0x2cc31c81d110a6 0x2ce2df88a08047 0x8e17c80230ce5 0x1b342dd8a6d0e0d)))) (q (q (q (w 0x101c38986731142 0x14009840102ee 0x1417b8716800b 0x7ec11540058e2e) (w 0x1a34011871682d3 0x133c1184005800a 0x5840fb80d68047 0x44e1872c81af)) (q (w 0x6a6000867c8303 0x7a443b87990cc1 0x56c0b741d183ca 0x19f409283f10072) (w 0x190c0c086d703a2 0x4c00d8189000a 0x19f20b7c07f0002 0x2abc07541818366))) (q (q (w 0x3744ff80150922 0x2c2b2813d0e9a 0x188c37a818113fa 0x190c00281250d86) (w 0x1fc00080130036 0x1fc000872d162e 0x2e03f81e702de 0x1cba00ac1e700fd)) (q (w 0x1fc000872d050e 0xb940c440dd8016 0x3ae009801b00fe 0x5be53a8245013d) (w 0x2164330808106e1 0xb64146802b01ae 0x58453a83130346 0x35c05686d681af))))) (q (q (q (q (w 0x1c8c00a81250cfa 0x190c06e80eb02de 0x14009801b0312 0x4396800b02ee) (w 0x2b84155401580fe 0x1cb4005801502ee 0x6c03f80010312 0xb141ee400b8026)) (q (w 0x7cc3ab40158582 0x136c262800a815b 0x193c08f869c81af 0x23fc19d840f008e) (w 0x35c16182bf073e 0x3ae37686f10736 0xb0c16080130259 0x3ae07585ad0b36))) (q (q (w 0x1bb400080470d39 0xf14035404786ca 0x19aa035c36509b2 0x106c03586e50322) (w 0xd9402386f5094a 0xb04075800509b2 0x11e37686f1058a 0x9ea035c4870dd9)) (q (w 0xafc01c83f11106 0x19ac075c2c30582 0x18c20b7c6c50dba 0x7400886f50066) (w 0xce26d8852803b 0xcc31880ed1569 0x1cf4376801d0d3a 0x4c16181490b3a)))) (q (q (q (w 0x1b141f883e2803b 0x5242d08579003a 0xb0c16282c10026 0xedc1f68014803b) (w 0x1b6400e866a8067 0x1a7200ec6f1008e 0x133427286f50002 0xc640b740478dda)) (q (w 0x11c03586ed0026 0x262c36e406b8c62 0xb040098349012a 0x101c37640ed8586) (w 0x26d407686d88293 0x1ac00286ed0292 0x15ca035c01d0c62 0xfc401c827b01fe))) (q (q (w 0x4c335806b0d8a 0x18c416282c1057e 0x524265848a80d7 0x3b603586ed063e) (w 0x3b400d84e30fb5 0x1ac37680130736 0x11c556401b8292 0x1bb40a4801b000a)) (q (w 0xd244e7401b80d6 0x1b64076c6dd000a 0xb0415f8317063a 0x7400984890586) (w 0x3b207fc6ed00d6 0xb0c16082bf063a 0x1f9c36c40ed890e 0x132c2e4874b0b7a)))))) (q (q (q (q (q (w 0x1b941db803302c2 0x1b141f8806b0026 0x3fc20086ed0036 0x125c03740338dda) (w 0xb1416080130b96 0x7400d86c507e2 0x6e33580330dea 0x16b437a877b00dd)) (q (w 0xd2434e8923099e 0x11c00284970022 0x1bd4267869c803b 0x23fc03781250067) (w 0x166c3b585ad0c02 0x372035c047000a 0x28a4428848509b2 0x1450786dc81bb))) (q (q (w 0x434e812f03ea 0x1e4436c80710dea 0x1b7207fc01b02ee 0x1b943a586d913a6) (w 0x8fc12280d70d8a 0x1bc406e891307d6 0xb0415f801301fe 0x5da06ec01b0586)) (q (w 0xc6400240ff8036 0x3fe07f8484825f 0x1b74035c06b0609 0x11c06b82c30582) (w 0x4c06e863101fe 0x131c26e800a808f 0x35e12588108017 0x37602e805703bd)))) (q (q (q (w 0x1207fc30d0009 0x4fc002414989b2 0x5be1878004827f 0x120c0c4d50009) (w 0x1374002419189ca 0x74618e80048347 0x120efc3650009 0x138400241e98622)) (q (w 0x9ee2738004848b 0x1215bc36d0009 0xd9c00241398272 0xb5e2688004858b) (w 0x1217bc3690009 0xd8c00242f986d6 0xb6e16d800485fb 0x1217fc3910009))) (q (q (w 0xb7400243018726 0xc2618d800485bb 0x120a2c1450009 0xd6c002430b86b2) (w 0xc3e1ae8004861b 0x1209ac1350009 0x51c00241338266 0x50e0a18004828f)) (q (w 0x12188c3b50009 0xebc00243198756 0xc761d880048637 0xb8a002c3b30009) (w 0xe6c19342e38736 0xc8e1cd837a8643 0x2a192c39b0649 0xc54012400b89be))))) (q (q (q (q (w 0x3f602c80fc804b 0x432193c1ef1541 0xa6404f410d83ea 0x57e0f7815e813f) (w 0x30a119c15b0465 0x51418840c388fe 0x95423442998612 0x12a212ac063100e)) (q (w 0x8aa194c20303be 0xcae1168135100e 0x1bb2077c0ef123d 0xafc4e9432d850e) (w 0x97219ec2c30582 0x74424343438b36 0x1bb41f58aee868b 0xb0c1608304868f))) (q (q (w 0xedc00a85cf0b46 0xcb436e847f0dca 0x28a437a4015868e 0x10042b0869d0002) (w 0xcb400d8685002a 0x8ec3f440158dda 0x8ee0b784868037 0xc2c151432d8dda)) (q (w 0x1a7401486f4868f 0xd460a282308053 0x1bb40c884cb0051 0x6461968029802a) (w 0x4b2134c26704d1 0xb0449185ad0b36 0x2a64376412d8586 0x11f403886f4865b)))) (q (q (q (w 0x14402780bb0dda 0xa4c148828f00a6 0xd5423f80ba86ab 0xa3c0298051009e) (w 0x273a1aac2930522 0x1e441f588851612 0xb0415f83170156 0x1bb402386850586)) (q (w 0xcb436286dd06aa 0x3ac0bb41918322 0x1b741aa86ed0cd6 0x644318832d0d8a) (w 0xcb40358484865b 0x1bb400a81910c62 0xb0c16083550dba 0x3ac076863080d7))) (q (q (w 0x1ac36c80150de2 0xcf423f803481d7 0x2ec076c06b0db2 0xb0620384848323) (w 0x18c400882bd0065 0x1ac36c846d107a 0x18c2019c4070582 0x101c019801d107a)) (q (w 0x1b6400a86f10582 0xd24096401d80d6 0x121401480150de2 0x247a019c06b0db2) (w 0x229c4d38a17114a 0x16bc39e803308da 0x121401483491246 0x14402782c3057e))))))) (q (q (q (q (q (q (w 0xa4c148828f00a6 0x54378806b0db2 0x2c9a019c01d0d8a 0x1d34431849d0102) (w 0xd2449185af0e7a 0x54378806b0db2 0x11e23680470d0a 0x1b7423f80ed01dd)) (q (w 0x14402780470052 0xa4c148828f00a6 0xcc1f5801d0d8a 0x1440278190808f) (w 0xa4c148828f00a6 0xcc1f5801d0d8a 0x13c07580ba8067 0xa44147805300a2))) (q (q (w 0x11c00e86c50526 0x144027803301de 0xa4c148828f00a6 0x132c37a401d8cd6) (w 0x248c2d6877b00de 0x11c00e80290692 0x1ac36c80150de2 0xa7411640158dda)) (q (w 0xa616d8310803b 0x157a019cacf0e01 0x542c14047802a 0x14600a8512809f) (w 0x13aa029c0150a65 0x543cf406b802a 0x2ee00a89e080df 0x1ce2033c01500cd)))) (q (q (q (w 0x5401040eb802a 0x3b600a88d48043 0xae2039c01500e5 0x5401740ef802a) (w 0x5600a80fa805f 0x8e40a9876305dd 0x126125804881f7 0x1004053814f0005)) (q (w 0x108c44b412d8f0a 0x91426b834b0e5e 0x19f20a7c1ed047a 0x1e442f981770166) (w 0x53c1a787050942 0x14642118a9b0cc2 0x1c8c12284d70e5e 0x4b609680b38dae))) (q (q (w 0x209a064c0c903ad 0x234164414f9692 0x51c09a82548323 0x4fc116425584f6) (w 0x10412f4207840e 0xa461868914851f 0xa4e18682f70545 0x201c03181470045)) (q (w 0x22ea011c21d0602 0x4c405a414788a6 0x75400f8169100e 0x7ec0e9800d045a) (w 0x48a05ac68909c6 0x2d441286fd02c2 0x1b2431a86f90072 0x2d633784e30582))))) (q (q (q (q (w 0x33611880cd090d 0x201a098c0b509c6 0x2d409881698172 0x8ba05ac4e3006a) (w 0x2a92098c1fd027e 0x10a4148421d83fe 0x1fcc25384a91582 0xa7619884a88523)) (q (w 0x6ea11ac2670469 0x4944214107820e 0x194c08b88428573 0x18d415c8291041a) (w 0x16f445087030cde 0x1b2401c85170a76 0x57431a80350582 0x1a8433781b30dfa))) (q (q (w 0x22040d24117816a 0x2d1c243429182f6 0x108c0ec4117822e 0x19bc0ae81170e06) (w 0x1b2437e80350df2 0x1a840008705005a 0xbdc2524117816a 0x45e08b87008573)) (q (w 0x5ea15ec2090039 0xbfc17542bf8a76 0x4060fd81008587 0x45e08b89bf0e01) (w 0x128202ac08b00a9 0xd845ab408b8846 0x10a425242eb881e 0xde214803685df)))) (q (q (q (w 0x44617584290221 0x44608884d70e59 0x1a5a175c16502fd 0xbc455a808103aa) (w 0x1c8c16685c30b2e 0x1c144288405047e 0x12a420d833b1386 0x7fc397867d094e)) (q (w 0x504069423f8e5e 0xcb62718034859b 0xc4418c82e5130d 0xbaa18cc16f03be) (w 0x266c00a42eb8846 0x16f43a681c71412 0x560bf841d027a 0xc6424184550949))) (q (q (w 0x5bc39781df0292 0x5fe13d83508293 0x3da074c4df01d1 0x21a00cc0f50032) (w 0x7fc254866d0666 0x3de0fd81ca810f 0xc720e5c2dd08c1 0xb7418841df84aa)) (q (w 0x12fa19ec0ff0633 0x154039435185fe 0x4cc03140558e9a 0xcbc0dd40738286) (w 0x50e3d686ca8267 0x1f9a1aaca0f0e41 0x34a1abc3b707da 0x1e21acc14503d2)))))) (q (q (q (q (q (w 0x28540128acd01e2 0x53406583170006 0x75c05988570432 0x1e60a7874b0156) (w 0x1e4069803f1529 0x1d2c18b81d70166 0x20f203cc14f0156 0xa5c53f40b3880e)) (q (w 0x1c44064815302ee 0x1b5c0968485090e 0x1c8c03c87050166 0x108c52a4079829e) (w 0x3261f6810c8167 0x277a065c00b0209 0x10dc4ce83dd073a 0x263c12e837f0976))) (q (q (w 0x4360b782fa81e3 0x53645d84530909 0xe4061c2630185 0xa5e16b8270829f) (w 0x6ea132c00b04c9 0x7fc00e435b8212 0xd7e3b8881a86bb 0xcaa1b1c16902fd)) (q (w 0x1244027432b84f6 0x88c261404f891e 0x41e19b810686cb 0xb3605580410599) (w 0xd9e184814501a5 0xb8a190c3210605 0x234042407b80f6 0x12341a4819c85c7)))) (q (q (q (w 0xda627187e4833b 0xdae1a7811f0f29 0x2c5a1b6c4cb0fc9 0x1a5426287af0002) (w 0x19fc000869686e3 0x121c1b9c4e30996 0x1a221bcc1d106ef 0x794034437b8476)) (q (w 0x1a600086971586 0xb941c0c81511a1 0xfcc34a812500d2 0x352034c3710072) (w 0x19fc172838106de 0x1a634a837100d2 0x2994323820b14b1 0x9ac1ab85c30b2e))) (q (q (w 0x842ba85f104c2 0x1a24008867f02ba 0x1834331803900d2 0x11fc07840218d2a) (w 0x8f41f983b704c6 0x1a0c344868b00e2 0xddc1bc831f062e 0x1a44df868e80d3)) (q (w 0x198c34a84c500d3 0x1a24008862881e3 0x1a6265806884c3 0x1a240b78125029d) (w 0x1a2c03486290022 0xc4c429826080d3 0x1a0c0348662829f 0x1a603884cb029e))))) (q (q (q (q (w 0xf742e485bd1141 0x11fc13184bd086e 0xfb41db86630d16 0x26fc347802d0d06) (w 0x1a433f832d0996 0x2a340108022829f 0x1a0c0a780f10c52 0x1a3c034867f005a)) (q (w 0x8617d84cb137e 0x972011c2630d15 0x98c2cd85c712a6 0x101c411406988fe) (w 0x1a5c000867f01e3 0x19fa0a7c6830042 0x8434b8001104a 0x9ae1a4849884c3))) (q (q (w 0x1a3c0a789ab06f1 0x8434b847b04c2 0x16842bc81a485f7 0x9740a782610d1e) (w 0x53c0108697070a 0x8c46b425d8d16 0x198c01c83b707da 0x1a3c11e82fb0c52)) (q (w 0x1a3c0ae814f04c2 0x9741bd866304c2 0x433f832d06e6 0x12011c0210d2e) (w 0xc4c475414f80e6 0x1ab212ec2190daa 0xcb2130c001104a 0x984390815d0246)))) (q (q (q (w 0x1ab4387825d0072 0xea12ec67b0002 0x64c0ca8007055e 0x88400080468077) (w 0x6cc1138115004e 0xba023c1eb13b2 0x1b0a017c06b0922 0xba035c6bf00e2)) (q (w 0x144403585711292 0x107c026850f0a16 0xec1f88007055e 0x152c0bd8193032a) (w 0x1e013815b09fa 0x1ad435f8ae30c59 0xcfc1a6834901d6 0x240e181c10fda))) (q (q (w 0x27fc48581c70102 0x84400385f50aaa 0x8840cd815b033e 0x89c08589fd13b2) (w 0xac01381b303d6 0x18ea003c179008e 0x108c24f40098022 0xe1450d4027891a)) (q (w 0xa62015c48d0232 0x4353402f85ba 0x3dc0ea403b8e46 0x1360de8464808f) (w 0x1ae017832f0009 0x53a043c4df010d 0x104146414f85ba 0xd0c2d6419385be))))))))))) (q (q (q (q (q (q (q (q (w 0xa8c17b80d48337 0xa4c0d1881481ab 0xbfc06882a28383 0x68c25f81a30382) (w 0x3460d181c105de 0x70641f80690b75 0x431581a30cd9 0xa4c21480d10c86)) (q (w 0x9520e1c1a30952 0x70a108c2dd046e 0x190c000862b03fe 0x30432141c381a2) (w 0x702110c62b0002 0x7fc0db41c1876e 0x6ac0a8817484ab 0x18fa0a8c4bd14a6))) (q (q (w 0x1a220baca690442 0x100c23541ab822e 0x1e8c40d422185ba 0x7440c4426183f6) (w 0xda2149c23b090e 0x243534299825e 0xabe51c86408013 0x1e2004c0090df9)) (q (w 0x55c17840798002 0x5d60ba864082af 0x1982044c08905e1 0x2b9c01c821b001a) (w 0x6fc05a42ef82c2 0x58417786430e96 0x65a0dfc0350dae 0x190c05a80950692)))) (q (q (q (w 0x5840df88531532 0x65e33e8ae70e46 0x51a0a6c3a90299 0x53422482130282) (w 0x26fc0cb8147897a 0x132c0a3414d80fe 0x65e0ae8a90828f 0x45a097c12f06d9)) (q (w 0x18bc0dfc0110476 0x132c1a281470096 0x12c0df81c28427 0xbbe2658345028e) (w 0x51c02581bf0c81 0x6fe17784cb068a 0x108c00881c10c6d 0x8ec00483eb022e))) (q (q (w 0x6fc4df803513ce 0x12c26583450426 0x22fc3134035828e 0x8431786370c6a) (w 0x51c0e88009006a 0x1c4265823b137e 0x1b240b0817c837f 0x6fc008803d0df2)) (q (w 0x12c0e8800900e2 0x8ec4df8021028e 0xc1201ac0350996 0x168c0e38571071a) (w 0x108420e80310ab2 0x17442e781b90362 0x69414881d90246 0xc613181610026))))) (q (q (q (q (w 0xd62658035090d 0x48e31780110d91 0x1c0a01ac12f0069 0x33a097c6410022) (w 0x1ec415740cf811a 0x17cc55984a10042 0x108c2df84751052 0x7bc450815d077e)) (q (w 0x189c1f886410c76 0x51c025862f137e 0x9c4060802d006a 0xb941ad40218996) (w 0x5f601a84cb097e 0x51c02580110041 0x5844df80088043 0x132c01081ab0cde))) (q (q (w 0x2c820d2c14702fa 0x2c4c004805f002a 0x49401c83f1034a 0x6ac30a86b50cde) (w 0x1c40f780210c6a 0x3040be8123025e 0xd40a3804b0996 0xdfc0304009805a)) (q (w 0x132c13886f9097e 0x26fc37e802d0d92 0x24265874b0996 0x2417481208013) (w 0x1c8a004c4cb097e 0x740f2820906aa 0x2403c804b032e 0x74104870e802b)))) (q (q (q (w 0x543888709033a 0x5600480790096 0x740f28209012d 0x12c00a86d70286) (w 0x1d2c03c831f022e 0x1c8a00ac009090e 0x243884021917e 0xd63a580b4805b)) (q (w 0x12c000874b0e09 0x1cba01ac009006a 0x138c26b887705d6 0x1b5a02fc3ef0012) (w 0x214c01680350042 0x86004872300be 0x8c03c8a310029 0x33200ac0090042))) (q (q (w 0x8627180b9100e 0x5600a80010096 0x2401081a90095 0xb61968015802a) (w 0x12c03c811d0911 0x2400a8177005a 0x541228344802b 0xb6403817e802b)) (q (w 0x47201ac4230399 0x1214244818f025a 0x1004010804b0002 0x4ea00ac009002a) (w 0x433e80218072 0x2a6436b81ef024a 0x1004577872f0312 0x432189bf048a)))))) (q (q (q (q (q (w 0x145a02fc009002a 0x159c29e867d0072 0x62454c86d70c86 0x17c01d8001002a) (w 0x1c4201dc0090432 0x52414381250186 0x1b5c32180390e5e 0x400a81891532)) (q (w 0x914149405f8012 0xc9c02f40718012 0x400a864300e2 0x433e803b0012) (w 0x7cc10d403b8012 0xe40ae82f50046 0x8fc33e86610dae 0x1cbc41281110e46))) (q (q (w 0x138c00a80090c86 0x46a02fc03b0096 0x972038c11903e6 0x5447380b514d2) (w 0x1e602f803b0096 0x1e401184e30201 0x211203cc03b0096 0x1b5204bc82305ea)) (q (w 0x12c03c801514d2 0x12c27182c10076 0x3c402540798076 0x24f431b40c18076) (w 0xa1c060862f08f6 0x17c00a80790c82 0x54534405f8cf6 0x30601d804b00f3)))) (q (q (q (w 0x56c038405f80be 0x17c412872080e3 0x12a061c03b0096 0x17c061803b010e) (w 0xec14c804a80bf 0x12c03c8720810f 0x12c27189bf0076 0x30433d40798076)) (q (w 0x239c10380228187 0x138c00a86410cbe 0x239c17a8022819b 0xf0400a80cd0386) (w 0x5bc05a80790186 0x33601d804b00be 0xf0447380970045 0x2d403c801502ea))) (q (q (w 0xec025805f02de 0x138c24380c3019a 0x1b5203cc03b0096 0x17c04380790182) (w 0xec4af804a80bf 0x17c0fc80b280f3 0x21c4df86ce810f 0x138c03c816f016a)) (q (w 0x54317803b0096 0x2402f86d7091a 0x12c271800d0c9a 0xac36540798076) (w 0x34326408783f2 0xec02584e3010e 0x17c03c80150c5e 0xaa03cc0090dae))))) (q (q (q (q (w 0x3c403c402b83f2 0x8a03cc03b0096 0x17c271814d0202 0x12a043c03b0096) (w 0x1c4204bc03b1046 0xedc01c815d030a 0x25c1f581770cfa 0x21c11d80b5047a)) (q (w 0x2432188250e46 0xec02584e3002a 0x7e40ac408780f2 0x12c0f2832a812f) (w 0x81c32a40b38076 0x30601c827904c6 0x25c06082070c89 0x108c41f85c30af6))) (q (q (w 0xec02584e30046 0xfac02f8087091a 0x25e03c823d02ee 0x17c04b84230f8d) (w 0x1d1204bc17700f2 0x1962060c0951136 0x30401182071486 0x100404b86750072)) (q (w 0x123401d804b09c6 0x1e402f80b3010e 0xec02584e3090a 0x2ce0068658812f) (w 0x138c04b823b0169 0x24da04bc03b0096 0x138c1c280b30336 0x2094043805f012e)))) (q (q (q (w 0x1c2403c803b0096 0xcb401d804b104a 0x12a059c03b0096 0x1702060c03b065a) (w 0x123403c83490846 0x17c0598087012e 0x54c40d40c38182 0x12642f985bf14de)) (q (w 0x30403c8087091a 0x2cc211803b0096 0x18432a40cd80be 0x3040438655070a) (w 0x3341a780790166 0x2d414f805f012e 0x18601d804b0186 0xedc03080c90045))) (q (q (w 0x1e402f80b30182 0x26fc31d405f810e 0x12c27180c114b6 0x223c31b80790076) (w 0x2602f80150012 0x16742ac874d01dd 0x201c09840158b4a 0x12e13d81008077)) (q (w 0x57421181f9042d 0x186004872c80bf 0x3da037c11300dd 0x9ec01740798432) (w 0x76c150818c810f 0x7ec0b981710172 0x22e0f7808a812f 0x197202cc0590599))))))) (q (q (q (q (q (q (w 0x2d609f80b38012 0x30607f82110631 0x4da061c11f0799 0x2ca064c0b302d2) (w 0x29405940cd858a 0xc445408004814b 0x3c6000807e81df 0x21207bc1390165)) (q (w 0x283c38640858136 0x9ec089c1f50223 0x400486ab0e56 0xd208dc00b00c2) (w 0xa5c030403582ca 0x4860048678823b 0x2ca02cc05904bd 0x435540b18162))) (q (q (w 0x38e07187588247 0x1a4a01dc27b0075 0xab443f40238046 0x11d44b8412d812a) (w 0x152097c0e3044e 0x2431f4055827a 0x68c10e80d4826f 0x34403080090246)) (q (w 0x344078806081ab 0x4ee10280b281a3 0xc3406881a31011 0x23434440d581aa) (w 0x1a4386413d811e 0x18416183ed076e 0x19e2034c0090246 0x1cac0fb809b11c2)))) (q (q (q (w 0x2ca09fc00901aa 0x1b4c034813f001a 0x20d436940698012 0x48a09fc58f0012) (w 0xcdc03080f503fa 0x9d207ac30f05fe 0x48c03082c307da 0x3d418e82cf0b4e)) (q (w 0x2cc09c830f0e1a 0x4fc04080330136 0x8f417480690ae6 0x2af2034c0090da6) (w 0x3d6004827b0246 0x3d4091835100c1 0x25bc03041398012 0x18407a809c827f))) (q (q (w 0x12f204ec0090246 0x184220814381ea 0x1820a3c0090246 0x50e00481230286) (w 0xa418082b50e9d 0x50c2248073029e 0x48c03080f50612 0x51c54482db013a)) (q (w 0x27610f81390012 0xfbc04e80310da5 0x1aac0f5861f0d7e 0x19e438680d50e56) (w 0x18407a82710012 0x49a018c0090246 0xd0413382ab013e 0x49e0b886b2813b))))) (q (q (q (q (w 0x2ca09cc00100c1 0xc5402c414386c2 0x51e26f82bc80b3 0x3be002810901dd) (w 0x32026c2df0099 0x2ca006c0b304f6 0xfcc38f41098076 0x118a0a4c0090da6)) (q (w 0x5360a4800905ca 0x8d41e7824b00d9 0xfac00488b9029a 0xfac4da406d8292) (w 0x7f420a414d80da 0x125c15d83231512 0x137c0ff8104829f 0x56609c814d0d56))) (q (q (w 0x1cac01583890165 0x8c00a830682d3 0x276c386838502d2 0x18431f861f0d7e) (w 0x560a681590e56 0x6a026c04d04bd 0x94001401b88c6 0x253421b804d029e)) (q (w 0x5c43e685ed0ef6 0x12341f5801b0e3e 0x1c3402c802303ea 0x4e4355801505ca) (w 0x564395806100da 0xb8c0114015829a 0x9ec10880ee8037 0x5407f81390d56)))) (q (q (q (w 0x302012c14d00da 0xb74012404d84f6 0x1efa00ac06d002a 0xfbc38f82e508c6) (w 0x56036814d002a 0x8c395800b017d 0x127c3aa82c88017 0x73408440258836)) (q (w 0x109c107815b00ba 0x9ec11084690836 0x64021405d85ba 0x8e40fe80db0512) (w 0xbc417980b30676 0x207c2ab85970126 0x6f409a815b03ea 0x6616e805d100e))) (q (q (w 0x262c2c783db13d1 0x11ec1a483851362 0x87c3868019091a 0x1841f5863f0066) (w 0x54380813900fe 0x11414a40198046 0xc240178005065e 0x44c13d82dd028a)) (q (w 0x1841f5800b0032 0x54380813900fe 0x4e403f835f0046 0x5c450a400b8012) (w 0x118c00cc3d1079e 0x84416e831c805f 0x8c0fa8a0f04f6 0x1cac09383d30ee2)))))) (q (q (q (q (q (w 0xcc419a8019085a 0x1843868701005e 0x2409c86ab002a 0x8a2005c3eb0016) (w 0x4c12f80fd037a 0xbe06280f48033 0x8b40fa810b02d9 0x18fa017c095005e)) (q (w 0x1c04369802f0032 0x8a00cc1af0e56 0x1aac45c80190f02 0x6600a800b0272) (w 0xd4c13980fb079d 0xd4c04d80250136 0x2ca012c061091a 0x794012802f83fa))) (q (q (w 0x640fd80230e02 0x2c45c81390d56 0xa9a00cc3eb002a 0x6439584df00ea) (w 0x1aac45c801507d6 0x2e004800b0272 0x137c10587490951 0x1c0200cc4df006e)) (q (w 0x165c004801510f6 0x6405982c90aae 0x2f401980c50e56 0x4e435580150e02) (w 0x183c06e40258012 0x4c401d854b035a 0xd40e780b30aaa 0x1cac13d81f50846)))) (q (q (q (w 0xcc0b0802501aa 0x5438081390d56 0x2f400580090e3e 0x6600c872a804b) (w 0xde1a583490166 0x1cac00c84df018d 0x225402340198046 0x55c386403b81c2)) (q (w 0xec0598119011e 0x1c04195803702e2 0x9401186ab03f6 0x54005871f07de) (w 0x9600480610272 0x2a6c011811b0039 0x1aac00a870103fa 0x24012863f0272))) (q (q (w 0x2e4507802c806f 0x137c1ae403b8e1a 0x1caa021ca0f0e56 0xee02180d50076) (w 0x7dc00e84df0e55 0x184386803b03ca 0x1c0409c86ab0166 0x24012863f002a)) (q (w 0x25c0114015806e 0x9431f8037002a 0x24355871f07de 0x64a005c1390016) (w 0x1ecc0eb825f142a 0x561f581711496 0x16442d785df0f0d 0xd4c11184af157a))))) (q (q (q (q (w 0x9dc355823904e2 0x18c0d381e2804b 0x2af41b28107072a 0x9c401bc00b095e) (w 0x2e40dd403b8016 0x130c2578271157a 0x940c9803b0087 0x2c11183eb002a)) (q (w 0x47c1a98794804b 0x108c1e7871e8077 0xfac0d684590076 0xee00584d30d56) (w 0x6c420881a10449 0x14412483bb030e 0x16342c4856f09de 0xe1c07682d5091e))) (q (q (w 0x1e1c39882a50132 0x16d417682f10112 0x17d42fb856b0fde 0x12842f785f90be6) (w 0x19401d84650836 0x88c30f86bf07d6 0x134c355811f06a6 0xdc021403b8016)) (q (w 0xa0413f82710076 0x2c11181f904da 0x9418487ad002a 0x2ca00ac00b04fa) (w 0x540a4402581f2 0x1ec230401587de 0x202c04f82a2806f 0xee17282530806)))) (q (q (q (w 0x182021c2d700c1 0x8040594045897a 0x1460048700808f 0x9a202ec4bf00c1) (w 0x2e01d800b1172 0xc2416e814500d5 0x58c0bd406381ea 0x1c7c3698149047a)) (q (w 0x59453d80b280cb 0x1ae23b81e50416 0x182036c0090d7d 0x24395407585fe) (w 0x2f40a8829680f7 0x434030408985ae 0x1841e6803c811f 0x18404481250002))) (q (q (w 0x22403040958002 0x240c2b840898002 0x1d34292806d0176 0x15942b38475083e) (w 0x6cc19380e3025e 0x4030803d03ce 0x2540488089024a 0x24369408980f6)) (q (w 0x2cc04680c2812b 0x9940008061007a 0x34201ec0890022 0xf6044803d0432) (w 0x1e2b2853b000d 0x412044c00908c5 0x62c02440978012 0x26600480ca8093)))))))) (q (q (q (q (q (q (q (w 0x8ca04fc1f505d5 0x7dc06740bb83ea 0x2fe13d81de817b 0x152060c1f106d5) (w 0x2400c405583ea 0x31626380608033 0x182063c4d300c1 0x110403040cb8446)) (q (w 0x3461268060819f 0x18206dc4cb00c1 0xc0403040dd8302 0x3b6260806081c7) (w 0x2ca030c4c300c1 0x28c05940ef86ea 0x3e610580b28147 0x2ca07dc20d0165))) (q (q (w 0x28405940af815e 0x3f618780b28143 0x2ca082c2f90165 0x38405b40b3856e) (w 0xfc05080d2816f 0x334181403f8516 0x34402240a1814a 0x34e11b81ca81a3)) (q (w 0xcec1a580f90955 0x3e407784aa81c3 0x16642ac808481df 0x137c21880ef1072) (w 0xaa438f82a301aa 0x8c028800909be 0x82456040ef812a 0x3be07782a309be)))) (q (q (q (w 0x137c04d80f9094d 0x1ac00e41098852 0x20cc2ca873f078e 0x3843fa863f0212) (w 0x1c0433c88e7047a 0x2415480230e3e 0x92c01b83eb0e6a 0x3bc21480d50536)) (q (w 0x3e400e403789be 0x252070c09b00d7 0xd2c0354037806e 0x1c04473896d0c7e) (w 0x35426f80090e3e 0xca035c89b0836 0x2426f870101c2 0xccc255406b80d6))) (q (q (w 0x6426f806b03fe 0xdc26f82a9092e 0x26200cc121012a 0x25a01bc01903fe) (w 0x1ae26f80230412 0xdc0ff87350151 0x264407384df0032 0x6626f801903fe)) (q (w 0x96400e83250509 0xa8c218825108c2 0x35426f800901ae 0x874151401d846e) (w 0xc26f801d05b2 0x660b880e90032 0x6600c84df0539 0x74c3c4801f0ad9))))) (q (q (q (q (w 0x660ff8018803b 0x1cac09b848d14a9 0x4dc00886aa806f 0x1a438040998012) (w 0x9a034c0090616 0x1439980e30be6 0x1c0406680ff0036 0x8441b18137025a)) (q (w 0x19e423483ef100e 0x7d4209889d07d6 0x106c19d8a8902ca 0x8c16e827b0576) (w 0x1c7c06a872b0096 0x4b409b40278012 0x18c38081f70153 0xcec013830b01fa))) (q (q (w 0x1cac02580230836 0x1c02013c0d50012 0xec0fa80630152 0x12c01180270112) (w 0x24395841b0676 0xb2433c402781aa 0x2a604d887d00c7 0x1c04054804b0045)) (q (w 0xcec044830b01fa 0x3d402e40a98012 0x1a401140d7865e 0x9c054804b0e3e) (w 0x3d400480d70246 0x22741f9867880d3 0x12c01181f502ca 0xcec09180270da6)))) (q (q (q (w 0x1a4044871f0836 0x11406a80090e56 0x3d40348a890826 0x142013c2bb0012) (w 0x3cc01240698022 0x2a605881d4804b 0x4ec25440b181f6 0x9601280a081af)) (q (w 0x38606580c70089 0x38e0de80c70461 0x12077c0cf0089 0x752002c14504f6) (w 0x2438f40a38146 0x28e03c80a281e7 0x3340f480a50049 0x374017822c804b))) (q (q (w 0x3bc15140ff816a 0xa618d802900ea 0x192018c03101e5 0x19e40d9815d0846) (w 0x19607980090d56 0x34c45083ef02a9 0x4140138a89019e 0xc2416e831101fa)) (q (w 0x3d40d9815d01ee 0x45c0238024804f 0x19e407a802700ca 0xc401180090d56) (w 0x12a2012c0f701e6 0x1cac48080b301f6 0x9401880230012 0x9e01e8136804b)))))) (q (q (q (q (q (w 0x142014c0430051 0x11c01280990152 0x1fc01280270046 0x17403a82e6804b) (w 0xc6018802280cb 0x5741a9805f057d 0x54079405f81e6 0x240d9805f002b)) (q (w 0xc4028807f004a 0x2406a872a804b 0x1440088137004a 0xbf41a3402580fe) (w 0x4fc03980cf0052 0x9402181e9008a 0x9e01380228053 0x11421b8b1b07bd))) (q (q (w 0xedc45085bb0b8e 0x10c004811d07de 0xca4395403181e6 0x9401380430476) (w 0x48403f80290062 0x8ea013c0ff004b 0x5a014c02501ba 0xc441ac82b10506)) (q (w 0x2d40f480a50142 0xd40794017819a 0x155c2cb80928063 0x4040188022806b) (w 0x374004872b0e02 0xa60148027004a 0x18fa018c8db01c1 0xa4012804386c6)))) (q (q (q (w 0x1ce0fd81da80bf 0x6c2aa873f0061 0x3cc21186790046 0xa4013872b00be) (w 0x9406e8101004a 0x2d4017822e804f 0x8ac09a80768053 0x9406e8045045a)) (q (w 0x96013802503fe 0xbb40bc824300cd 0x267c0cc8195033e 0x15ac2a685410fde) (w 0x2b7c2fc85f3022a 0x108c0f7808b0182 0x1ec0ae81b30692 0x1fc028802501e6))) (q (q (w 0x17d42f040278242 0x2b942a4854b0e66 0x18408381e30306 0x27c21183ef0196) (w 0x1fc011802501e6 0x78c19c80de8063 0x17e42a681950306 0x6cc023834f0116)) (q (w 0x2e401280f30846 0x54c03f8b2703aa 0xc401380ab03ae 0x9e090807b026e) (w 0x59c2b7800f048d 0x151c2de804f0332 0x1e540368565069a 0x7bc193815f08e6))))) (q (q (q (q (w 0x16c0d9815d0846 0x94092801101e6 0x48403d802700fe 0x155c2cb887a801f) (w 0x39c09d84a6804f 0x35c00780c50286 0x30a018c00f018a 0x3bc47740478136)) (q (w 0x31400481b5094a 0x8c0238051009f 0x1fc0078031004a 0x94099805c8063) (w 0x4dc01880b90482 0x25a018c00f018a 0x8c02880c50406 0x3c03f803d0022))) (q (q (w 0x2a8a007c1210062 0x31c09f814101c6 0x39a028c00f0063 0x16e25384a90286) (w 0x8b4115810300ed 0x17e017804500ba 0x18607c84df00b5 0x22d40224067801e)) (q (w 0x18fc0c8854f0b8e 0x137c1f78013076e 0x3c07980670012 0x116090802300a2) (w 0x1461f7809f0e55 0x14602884e300bd 0x24395834f0175 0x4841f7804500a2)))) (q (q (q (w 0x3c01280f30046 0x1160948072804b 0x3a012c025001e 0xb1a007c02501c2) (w 0x18403d40258a46 0x146007800100fe 0x3a02fc0e90e01 0x340fa80618222)) (q (w 0x403f802300a2 0x1c32033c009001e 0x17b42cd80131266 0x3cc0fa800f0f9a) (w 0x16dc0d680288027 0x1d62014c5c50a82 0x7d401c816510ea 0x11dc014816680db))) (q (q (w 0x5c09b803900da 0x33419e80950292 0x1c0400980b504f6 0x484007800100fe) (w 0x19c011805101e6 0x9c04240138012 0x8c00980f301aa 0x7fc02f401780f6)) (q (w 0x1ec007800100fe 0x10a00bc009002e 0x17141a785590322 0x403f88a103c2) (w 0x3c24680f303e6 0x3c0f98110804f 0x17e42ac80ac8053 0x10e00780f305c2))))))) (q (q (q (q (q (q (w 0xb7c11c87b30519 0xf241f581490082 0x10c23b886704be 0x16fc0c8863f0052) (w 0xd3c2fc85f30ab2 0x7cc0b2800f05c2 0xa601380f30846 0x4c00b812106c6)) (q (w 0x3c000807f0046 0x2540a489068083 0x1eec19d8701009a 0x1ccc27e85f3093e) (w 0x10409b801b0aaa 0x1fc09080270052 0x4c0f981650002 0x123407984230046))) (q (q (w 0x4e004800f002e 0x3c00080a300fd 0x51c00940178026 0x6e007800100fe) (w 0x254386838504dd 0x11bc030870100b2 0x544a881e10796 0x16fc2da867902ba)) (q (w 0x17b42f985f70b36 0x12340fc834f093a 0x5c00d807b0846 0x1fc00980f30012) (w 0x16a00ac00f0002 0x82403584df003a 0x1fc00981c500f6 0x5e00a800f0002)))) (q (q (q (w 0x17b42cd89350e19 0x3cc211800904d6 0x6e0078017091a 0x1e400d80a90e01) (w 0x24000807f0026 0xac3864001801e 0x5c000800f0012 0x3a000c015026e)) (q (w 0x402580090246 0x44c01140018026 0x4e43a81ce801f 0x56000818b0139) (w 0x200bc7710001 0xf54000401b885a 0x9e12d8000803b 0x2014c4330001))) (q (q (w 0x100c000402b84ae 0x10e0b580008083 0x2025c3d30001 0x1efc000404d849e) (w 0x1663e1800080a3 0x202dc07d0001 0x192c000405f8f0a 0x19e053800080c3)) (q (w 0x2024c0490001 0x224000403b8076 0x6005800080d7 0x2e31f803d0d55) (w 0x9e01380af0641 0xfa014c0290571 0x15c016403d8612 0x374080402d84be))))) (q (q (q (q (w 0x15e033828a807f 0x19e00a813b01b1 0xba036c01501b1 0x16642ac806d00c6) (w 0xcc380800b10c6 0x2fa036c023002a 0x12454480fd066a 0x8dc13d82dd009a)) (q (w 0x24c011806d0016 0x56c40f85570b2e 0x18fc00a87010cf2 0x126395802303ea) (w 0x7d43868a0f01c1 0x13600a87010046 0x1aac0d98055000d 0x1afc30f804d000f))) (q (q (w 0x19e40ad80150e02 0x51401e404d8046 0xac00f804a807b 0x8dc00a803d016e) (w 0x1cac026828f06ce 0x48c08e401f8092 0x1cac026801f0057 0x540888700803f)) (q (w 0x8c39580e103ea 0x1c0435f861f000e 0x19e40ad872b002a 0xe43a240078046) (w 0x54380863f0066 0x7d433c815b0da6 0x8c395801f005a 0x1e003802b000e)))) (q (q (q (w 0x19c00340198032 0x1c0400c86ab008e 0x7e0118679002a 0x34402e80751511) (w 0x6409189010052 0xa2a003c007003e 0x66003881b0086 0x1aac00880570c7d)) (q (w 0x1c00a87010032 0xbc0db80078012 0x8c05e80248023 0x5639580110c7e) (w 0x3b200cc007008a 0x1640358451066a 0x7e18a80c700a2 0x115c22d89fb0745))) (q (q (w 0x16d40288059059e 0xd3c2eb83850bee 0xc5400f802303ee 0x1fb40ad8a7a803f) (w 0x1fbc2f981f7069e 0x19e400f870110f6 0x4438682610046 0x1cac003821f0032)) (q (w 0xd403140198012 0xec31f8701027a 0x16a00fc0110046 0x1040fc80370836) (w 0xec00f87010022 0x7e00c801f007e 0xacc002832f06f9 0x4404382dd0082)))))) (q (q (q (q (q (w 0xec10f80190612 0xa64395801f000e 0x1600382550032 0x4626f801b0cd9) (w 0x4a001c0270005 0x3aa009c15b03ea 0x8e40a5888505a2 0x1c13183210006)) (q (w 0xb44169806e8007 0xc19d89cf0f1e 0x2634296843b0872 0x2443868263070a) (w 0x20ec00980810106 0x19e424681f50072 0x1afc395863f0da6 0x1c23d80050c3e))) (q (q (w 0x1b4c03886788007 0x1401180030c7e 0xd3416889a68007 0x43c10a4013884a) (w 0x156c06481dd0a12 0x10ec21c801300a6 0x98c1c2898d0a5a 0x1c3424681f51076)) (q (w 0x8c35f872b0da6 0x11ec00282190006 0xe0088701000e 0x44001800f0e55) (w 0xc01880148007 0x3600680038022 0x22e40ad887500c5 0x1436986790072)))) (q (q (q (w 0x8c006863f011a 0xc1b14005800e 0xe1308009000a 0xc03f400581e2) (w 0x3e00b801c801b 0xc004800b0045 0x4603481368017 0x4e005801700c1)) (q (w 0x5600385410391 0x4c36980210241 0x2c439581ef024a 0x4aa00bc00d0016) (w 0xe400681b303da 0x5c00986d30242 0x3200bc1370012 0x3a008c0170022))) (q (q (w 0x39411c82e500d6 0x400580150afa 0x48401c800d0366 0x1c00986d30e1a) (w 0x60088005011e 0x14000808f0c7d 0x36c03240018022 0x4400080690c7e)) (q (w 0xb2a000c00d000a 0x1c3413186791076 0x24355803b0da6 0x1cac00180070046) (w 0x3c402740058012 0x17c00240038006 0x1a000c0010006 0x44ba40038252))))) (w 0x303c6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2481618 : (runProg 6 (evenMask 217) (s2481618,get4 s2481618 0) p2481618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h28 h44 h56 h58 h60 h64 h84 h89 h91 h92 h93 h95 h105 h107 h120 h123 h125
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u27 := (R u91 Z1341 91)
  have u83 := (R (R (R (R u91 (R Z1389 u89 89) 91) u92 92) u95 95) u123 123)
  have u75 := (R (R (R (R u91 (R Z1390 u89 89) 91) u92 92) u95 95) u123 123)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u73 := (R u105 (R u75 (R u65 Z428 65) 75) 105)
  have u11 := (R u75 Z493 75)
  have u19 := (R u83 Z917 83)
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have good : Claims4 f s2481618 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u93 Z1532 93),(R u120 Z2684 120),Z3883⟩,⟨Z440,Z1849,Z3095,Z4020⟩,⟨(R u75 (R u71 Z736 71) 75),Z2158,Z3339,(R Z4137 u60 60)⟩,⟨(R Z996 u28 28),Z2383,Z3663,(R Z996 u28 28)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1628 u28 28) u64 64),Z2770,Z3935⟩,⟨Z477,(R u101 Z1901 101),(R (R Z3184 u58 58) u64 64),Z4070⟩,⟨Z775,(R Z2270 u107 107),Z3432,Z4156⟩,⟨(R u7 Z1149 7),(R (R Z2458 u44 44) u64 64),Z3721,(R u7 Z1149 7)⟩⟩,⟨⟨Z185,Z1728,(R u120 Z2834 120),Z3958⟩,⟨(R (R (R Z570 u11 11) u28 28) u44 44),(R u37 (R u7 Z1971 7) 37),(R (R Z3262 u95 95) u123 123),Z4099⟩,⟨Z801,Z2333,Z3515,Z801⟩,⟨(R u57 Z1244 57),Z2541,Z3780,(R u57 Z1244 57)⟩⟩,⟨⟨(R u71 Z332 71),Z1765,(R u120 Z2906 120),Z3979⟩,⟨Z652,(R u120 Z2057 120),(R u120 Z3307 120),Z4118⟩,⟨Z879,Z2365,Z3613,Z879⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),(R Z2618 u19 19),Z3835,(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1539,Z2700,Z3897⟩,⟨Z447,Z1867,(R (R (R Z3102 u92 92) u122 122) u123 123),Z4025⟩,⟨(R u75 (R u71 Z749 71) 75),(R (R (R Z2194 u11 11) u41 41) u44 44),Z3353,(R Z4141 u107 107)⟩,⟨(R (R Z1049 u5 5) u29 29),Z2392,Z3689,(R (R Z1049 u5 5) u29 29)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1653 u92 92) u95 95),(R u120 Z2781 120),Z3942⟩,⟨Z481,(R u37 Z1911 37),(R (R Z3207 u122 122) u125 125),Z4074⟩,⟨Z779,Z2276,Z3437,Z4161⟩,⟨(R u71 Z1171 71),Z2481,Z3746,(R u71 Z1171 71)⟩⟩,⟨⟨(R u22 Z261 22),Z1735,(R u120 Z2841 120),Z3965⟩,⟨(R u75 Z576 75),(R u101 (R u71 Z1997 71) 101),Z3293,Z4105⟩,⟨Z808,Z2341,Z3530,Z808⟩,⟨(R (R Z1311 u28 28) u58 58),(R Z2566 u58 58),Z3786,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z1814 u67 67) u97 97),(R u120 Z2910 120),(R Z3987 u84 84)⟩,⟨Z675,Z2117,Z3317,Z4122⟩,⟨Z899,Z2369,Z3618,Z899⟩,⟨Z1512,(R (R Z2641 u113 113) u123 123),Z3866,Z1512⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1562,Z2722,Z3915⟩,⟨Z454,(R u37 Z1879 37),(R u57 Z3111 57),Z4029⟩,⟨Z764,Z2262,Z3380,(R Z4146 u107 107)⟩,⟨(R u22 Z1089 22),Z2411,Z3708,(R u22 Z1089 22)⟩⟩,⟨⟨Z157,(R (R Z1657 u92 92) u95 95),(R u120 Z2793 120),Z3949⟩,⟨Z485,(R u101 Z1932 101),Z3230,Z4079⟩,⟨Z790,(R u105 (R u101 Z2307 101) 105),Z3452,Z790⟩,⟨Z1187,Z2485,Z3760,Z1187⟩⟩,⟨⟨(R u7 Z315 7),Z1751,(R u120 Z2888 120),Z3970⟩,⟨Z583,Z2022,(R u120 Z3298 120),Z4109⟩,⟨(R u83 (R u65 Z849 65) 83),Z2346,Z3564,(R u83 (R u65 Z849 65) 83)⟩,⟨(R (R Z1335 u89 89) u92 92),(R (R Z2589 u113 113) u122 122),Z3792,(R (R Z1335 u89 89) u92 92)⟩⟩,⟨⟨(R u7 Z344 7),Z1825,(R u57 Z2922 57),(R (R Z3991 u84 84) u107 107)⟩,⟨Z694,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3322,Z4128⟩,⟨(R u91 (R u83 Z958 83) 91),Z2373,Z3645,(R u91 (R u83 Z958 83) 91)⟩,⟨Z1516,Z2657,Z3875,Z1516⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1606,(R (R Z2748 u113 113) u125 125),Z3925⟩,⟨Z458,(R u101 Z1891 101),(R (R Z3179 u58 58) u64 64),Z4065⟩,⟨Z771,Z2266,Z3386,Z4151⟩,⟨(R u22 Z1102 22),(R Z2434 u107 107),Z3715,(R u22 Z1102 22)⟩⟩,⟨⟨Z161,Z1712,Z2817,Z3953⟩,⟨(R u91 (R u75 Z525 75) 91),(R u101 Z1938 101),(R Z3234 u64 64),Z4089⟩,⟨Z797,(R u105 (R u101 Z2320 101) 105),Z3508,Z797⟩,⟨Z1199,(R u57 Z2493 57),Z3764,Z1199⟩⟩,⟨⟨(R u71 Z321 71),Z1755,(R u120 Z2900 120),Z3974⟩,⟨(R (R Z625 u5 5) u29 29),(R u120 Z2049 120),Z3302,Z4114⟩,⟨(R u22 Z869 22),Z2356,Z3570,(R u22 Z869 22)⟩,⟨(R (R Z1339 u89 89) u122 122),Z2594,Z3824,(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨(R u71 Z369 71),(R Z1842 u44 44),(R (R u57 (R Z2929 u41 41) 57) u58 58),(R (R Z3996 u60 60) u84 84)⟩,⟨Z704,(R u105 Z2145 105),Z3328,(R Z4132 u107 107)⟩,⟨(R (R Z991 u19 19) u28 28),Z2377,Z3656,(R (R Z991 u19 19) u28 28)⟩,⟨(R u22 Z1520 22),Z2676,Z3879,(R u22 Z1520 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R u93 Z1533 93),(R u120 Z2685 120),Z3885⟩,⟨Z443,Z1857,(R (R Z3099 u122 122) u123 123),Z4022⟩,⟨(R u71 Z740 71),(R Z2169 u122 122),Z3341,Z4138⟩,⟨Z1023,Z2385,Z3665,Z1023⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1629 u28 28) u64 64),(R u22 Z2771 22),Z3937⟩,⟨Z478,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3199,(R Z4071 u107 107)⟩,⟨Z776,(R Z2271 u107 107),Z3433,Z4157⟩,⟨(R u83 (R u71 Z1161 71) 83),(R Z2459 u64 64),Z3722,(R u83 (R u71 Z1161 71) 83)⟩⟩,⟨⟨(R (R Z188 u67 67) u84 84),Z1729,(R u120 Z2836 120),Z3959⟩,⟨(R (R (R Z571 u11 11) u28 28) u44 44),(R u37 (R u7 Z1973 7) 37),(R (R (R Z3263 u95 95) u123 123) u125 125),Z4101⟩,⟨Z802,Z2335,Z3524,Z802⟩,⟨(R u57 Z1245 57),(R Z2562 u58 58),Z3782,(R u57 Z1245 57)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1773,(R u120 Z2907 120),(R Z3981 u84 84)⟩,⟨Z663,Z2059,(R u120 Z3308 120),Z4119⟩,⟨(R u22 Z881 22),Z2366,Z3614,(R u22 Z881 22)⟩,⟨(R (R (R u93 (R Z1499 u89 89) 93) u95 95) u125 125),(R Z2619 u19 19),Z3841,(R (R (R u93 (R Z1499 u89 89) 93) u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1542,(R u37 Z2703 37),(R Z3899 u84 84)⟩,⟨Z450,Z1869,(R (R Z3103 u92 92) u123 123),(R Z4026 u107 107)⟩,⟨Z758,(R (R Z2195 u11 11) u44 44),Z3372,(R Z4142 u107 107)⟩,⟨(R u93 Z1067 93),Z2394,Z3690,(R u93 Z1067 93)⟩⟩,⟨⟨Z141,(R (R Z1654 u92 92) u95 95),Z2784,Z3945⟩,⟨Z482,(R u37 Z1912 37),(R Z3208 u125 125),(R Z4076 u60 60)⟩,⟨Z780,(R u37 Z2278 37),Z3439,(R Z4165 u60 60)⟩,⟨(R u83 (R u71 Z1174 71) 83),Z2482,Z3756,(R u83 (R u71 Z1174 71) 83)⟩⟩,⟨⟨(R u22 Z264 22),Z1737,Z2843,Z3966⟩,⟨(R u75 Z577 75),(R u101 (R u71 Z1999 71) 101),(R u120 Z3295 120),(R Z4106 u107 107)⟩,⟨Z811,Z2342,Z3531,Z811⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z2567 u58 58),Z3787,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z1817 u67 67) u97 97) u107 107),(R u120 Z2911 120),(R Z3988 u84 84)⟩,⟨Z676,Z2135,Z3318,Z4123⟩,⟨Z910,Z2370,Z3619,Z910⟩,⟨Z1513,Z2647,Z3868,Z1513⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1563,(R u101 Z2729 101),Z3918⟩,⟨Z455,(R u37 Z1880 37),(R u57 Z3116 57),(R Z4031 u60 60)⟩,⟨Z765,Z2263,Z3382,Z4147⟩,⟨(R u22 Z1097 22),Z2418,Z3710,(R u22 Z1097 22)⟩⟩,⟨⟨Z158,(R u37 (R u1 Z1666 1) 37),Z2796,Z3950⟩,⟨Z486,(R u101 Z1933 101),Z3231,Z4082⟩,⟨Z791,(R u101 Z2311 101),Z3456,Z791⟩,⟨(R u22 Z1193 22),Z2486,Z3761,(R u22 Z1193 22)⟩⟩,⟨⟨(R u7 Z316 7),Z1752,(R u120 Z2892 120),Z3971⟩,⟨(R Z598 u92 92),Z2029,(R u120 Z3299 120),(R Z4111 u60 60)⟩,⟨Z864,Z2348,Z3566,Z864⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R Z2591 u113 113) u122 122),Z3806,(R (R (R Z1336 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z365 71),Z1830,(R u57 Z2923 57),(R Z3992 u84 84)⟩,⟨Z700,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3324,Z4129⟩,⟨(R u91 (R u83 Z961 83) 91),Z2374,Z3652,(R u91 (R u83 Z961 83) 91)⟩,⟨(R u22 Z1517 22),Z2663,Z3876,(R u22 Z1517 22)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1609,Z2753,Z3927⟩,⟨Z459,(R u101 Z1892 101),(R (R Z3180 u58 58) u64 64),Z4067⟩,⟨Z772,Z2267,Z3388,Z4152⟩,⟨(R u7 Z1137 7),Z2435,Z3716,(R u7 Z1137 7)⟩⟩,⟨⟨Z163,Z1724,Z2824,Z3954⟩,⟨(R (R u75 (R (R Z541 u67 67) u73 73) 75) u107 107),(R u101 Z1939 101),(R (R Z3258 u123 123) u125 125),Z4091⟩,⟨Z798,Z2329,Z3509,Z798⟩,⟨(R u120 Z1217 120),(R u57 Z2497 57),Z3775,(R u120 Z1217 120)⟩⟩,⟨⟨(R u71 Z322 71),Z1758,(R u120 Z2901 120),Z3975⟩,⟨(R u93 Z628 93),(R u120 Z2051 120),Z3303,Z4115⟩,⟨(R u22 Z875 22),Z2358,Z3608,(R u22 Z875 22)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u95 95) u125 125),Z2600,Z3825,(R (R (R u93 (R Z1495 u89 89) 93) u95 95) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R Z1843 u44 44),(R u57 Z3010 57),(R Z3997 u84 84)⟩,⟨(R u7 Z713 7),(R u105 Z2147 105),Z3333,Z4133⟩,⟨(R (R Z992 u19 19) u28 28),Z2379,Z3658,(R (R Z992 u19 19) u28 28)⟩,⟨(R u93 Z1527 93),(R u120 Z2678 120),Z3880,(R u93 Z1527 93)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R u93 Z1536 93),Z2687,Z3886⟩,⟨Z444,Z1865,(R (R (R Z3100 u92 92) u122 122) u123 123),Z4023⟩,⟨(R u75 (R u71 Z742 71) 75),(R (R Z2191 u41 41) u44 44),Z3351,Z4139⟩,⟨(R u22 Z1030 22),Z2388,Z3666,(R u22 Z1030 22)⟩⟩,⟨⟨Z87,(R Z1630 u64 64),(R u22 Z2773 22),Z3939⟩,⟨Z479,(R u37 Z1906 37),(R (R Z3205 u122 122) u125 125),Z4072⟩,⟨Z777,(R Z2272 u107 107),Z3434,(R Z4159 u60 60)⟩,⟨(R u71 Z1165 71),(R (R Z2460 u44 44) u64 64),Z3724,(R u71 Z1165 71)⟩⟩,⟨⟨Z247,Z1732,(R u120 Z2837 120),(R Z3960 u84 84)⟩,⟨(R (R Z572 u28 28) u44 44),(R u37 (R u7 Z1974 7) 37),Z3291,Z4103⟩,⟨Z803,Z2339,Z3525,Z803⟩,⟨Z1288,(R Z2563 u58 58),Z3783,Z1288⟩⟩,⟨⟨Z334,Z1788,(R u120 Z2908 120),(R Z3984 u84 84)⟩,⟨Z664,(R u121 (R u105 Z2096 105) 121),Z3309,Z4120⟩,⟨(R u22 Z882 22),Z2367,Z3615,(R u22 Z882 22)⟩,⟨Z1500,(R u83 Z2627 83),Z3854,Z1500⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1545,(R u37 Z2706 37),Z3903⟩,⟨Z452,Z1870,(R u57 Z3106 57),Z4027⟩,⟨Z761,Z2260,Z3373,(R (R Z4144 u60 60) u107 107)⟩,⟨(R (R Z1072 u69 69) u86 86),Z2395,Z3691,(R (R Z1072 u69 69) u86 86)⟩⟩,⟨⟨Z155,(R (R Z1655 u92 92) u95 95),(R u120 Z2790 120),Z3946⟩,⟨Z483,(R u37 Z1913 37),(R (R Z3209 u122 122) u125 125),Z4077⟩,⟨Z787,(R Z2299 u41 41),Z3443,(R Z4166 u60 60)⟩,⟨Z1182,Z2483,Z3758,Z1182⟩⟩,⟨⟨(R Z269 u5 5),Z1749,Z2858,Z3968⟩,⟨(R u75 Z579 75),(R u101 (R u71 Z2000 71) 101),Z3296,Z4107⟩,⟨(R u83 (R u65 Z840 65) 83),Z2343,Z3534,(R u83 (R u65 Z840 65) 83)⟩,⟨(R Z1313 u58 58),Z2580,Z3789,(R Z1313 u58 58)⟩⟩,⟨⟨(R u7 Z341 7),Z1818,(R u57 Z2919 57),(R Z3989 u84 84)⟩,⟨Z678,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3319,(R Z4126 u60 60)⟩,⟨(R (R Z911 u84 84) u86 86),Z2371,Z3620,(R (R Z911 u84 84) u86 86)⟩,⟨(R u22 Z1514 22),Z2650,Z3873,(R u22 Z1514 22)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1574 u27 27) u29 29),(R u101 Z2736 101),Z3921⟩,⟨Z456,(R u37 (R Z1888 u5 5) 37),(R u57 Z3117 57),Z4032⟩,⟨Z768,Z2264,Z3384,Z4148⟩,⟨(R u22 Z1098 22),Z2424,Z3712,(R u22 Z1098 22)⟩⟩,⟨⟨Z159,(R u37 (R u1 Z1672 1) 37),(R Z2804 u86 86),Z3951⟩,⟨(R Z488 u73 73),(R u101 Z1936 101),(R Z3232 u64 64),Z4085⟩,⟨Z794,(R u105 (R u101 Z2313 101) 105),Z3458,Z794⟩,⟨(R u22 Z1194 22),Z2487,Z3762,(R u22 Z1194 22)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1753,(R u120 Z2897 120),(R Z3972 u107 107)⟩,⟨Z599,(R Z2034 u56 56),Z3300,Z4112⟩,⟨Z866,Z2349,Z3568,Z866⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R Z2592 u113 113) u122 122),Z3820,(R (R (R Z1337 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z366 71),(R Z1839 u44 44),(R u57 Z2925 57),(R Z3993 u84 84)⟩,⟨Z701,(R (R Z2142 u41 41) u58 58),Z3325,Z4130⟩,⟨(R (R u83 (R Z966 u67 67) 83) u84 84),Z2375,Z3653,(R (R u83 (R Z966 u67 67) 83) u84 84)⟩,⟨(R u22 Z1518 22),(R u120 Z2674 120),Z3877,(R u22 Z1518 22)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1614,Z2758,Z3929⟩,⟨Z460,(R u101 Z1895 101),(R (R Z3181 u58 58) u64 64),Z4068⟩,⟨Z773,Z2268,Z3390,Z4153⟩,⟨(R u7 Z1139 7),Z2437,Z3718,(R u7 Z1139 7)⟩⟩,⟨⟨Z164,Z1726,(R Z2829 u56 56),Z3955⟩,⟨Z546,Z1958,(R (R (R Z3259 u95 95) u123 123) u125 125),Z4093⟩,⟨Z799,Z2330,Z3510,Z799⟩,⟨(R u120 Z1228 120),(R u57 Z2499 57),Z3776,(R u120 Z1228 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z1760 u97 97),(R u120 Z2903 120),(R Z3977 u60 60)⟩,⟨(R u93 Z635 93),(R u120 Z2054 120),(R u120 Z3304 120),(R Z4116 u107 107)⟩,⟨(R u22 Z877 22),Z2359,Z3609,(R u22 Z877 22)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u95 95) u125 125),Z2615,Z3830,(R (R (R u93 (R Z1496 u89 89) 93) u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z395 1),(R Z1844 u44 44),(R u57 Z3011 57),(R Z3998 u84 84)⟩,⟨(R u7 Z714 7),Z2154,Z3335,Z4134⟩,⟨(R (R Z994 u19 19) u28 28),Z2380,Z3660,(R (R Z994 u19 19) u28 28)⟩,⟨(R u93 Z1529 93),(R u120 Z2679 120),Z3881,(R u93 Z1529 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1538,(R u120 Z2690 120),Z3895⟩,⟨Z446,Z1866,(R (R (R Z3101 u92 92) u122 122) u123 123),Z4024⟩,⟨(R u71 Z746 71),(R (R (R Z2193 u11 11) u41 41) u44 44),Z3352,(R Z4140 u107 107)⟩,⟨Z1036,Z2389,Z3670,Z1036⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1632 u28 28) u64 64),(R u120 Z2780 120),(R Z3940 u84 84)⟩,⟨Z480,(R u37 Z1907 37),(R (R Z3206 u122 122) u125 125),Z4073⟩,⟨Z778,(R Z2274 u107 107),Z3436,Z4160⟩,⟨(R u83 (R u71 Z1167 71) 83),(R (R Z2461 u44 44) u64 64),Z3733,(R u83 (R u71 Z1167 71) 83)⟩⟩,⟨⟨(R u22 Z259 22),Z1734,(R u120 Z2839 120),Z3962⟩,⟨(R u75 Z573 75),(R u101 (R u71 Z1988 71) 101),(R u120 Z3292 120),Z4104⟩,⟨Z804,Z2340,Z3528,Z804⟩,⟨(R (R Z1310 u28 28) u58 58),(R Z2565 u58 58),Z3784,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z1813 u67 67) u97 97) u107 107),(R u120 Z2909 120),(R Z3985 u84 84)⟩,⟨Z668,(R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107),(R u120 Z3310 120),Z4121⟩,⟨Z884,Z2368,Z3616,Z884⟩,⟨(R u22 Z1511 22),(R u83 Z2639 83),Z3861,(R u22 Z1511 22)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1552 u86 86),(R u37 Z2710 37),Z3909⟩,⟨Z453,(R u37 Z1873 37),(R u57 Z3110 57),Z4028⟩,⟨Z762,Z2261,Z3375,(R Z4145 u107 107)⟩,⟨(R u22 Z1088 22),Z2401,Z3707,(R u22 Z1088 22)⟩⟩,⟨⟨Z156,(R Z1656 u95 95),(R u120 Z2791 120),Z3948⟩,⟨Z484,(R u37 Z1915 37),Z3211,Z4078⟩,⟨Z788,(R u101 Z2304 101),Z3446,Z4167⟩,⟨(R u22 Z1184 22),Z2484,Z3759,(R u22 Z1184 22)⟩⟩,⟨⟨(R u7 Z306 7),Z1750,(R u120 Z2887 120),Z3969⟩,⟨(R u75 Z581 75),Z2011,Z3297,Z4108⟩,⟨(R u65 Z843 65),Z2345,Z3563,(R u65 Z843 65)⟩,⟨(R (R Z1314 u28 28) u58 58),(R (R Z2588 u113 113) u122 122),Z3791,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u7 Z343 7),Z1819,(R u57 Z2920 57),(R Z3990 u84 84)⟩,⟨Z688,(R (R Z2139 u41 41) u44 44),Z3321,(R Z4127 u60 60)⟩,⟨(R (R Z913 u84 84) u86 86),Z2372,Z3635,(R (R Z913 u84 84) u86 86)⟩,⟨(R u22 Z1515 22),Z2651,Z3874,(R u22 Z1515 22)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1579 u27 27) u29 29),(R u101 Z2742 101),(R Z3923 u107 107)⟩,⟨Z457,(R u101 Z1889 101),Z3158,Z4033⟩,⟨Z770,Z2265,Z3385,(R Z4150 u60 60)⟩,⟨(R u22 Z1101 22),(R Z2430 u107 107),Z3713,(R u22 Z1101 22)⟩⟩,⟨⟨Z160,(R u37 (R u1 Z1678 1) 37),Z2806,(R Z3952 u107 107)⟩,⟨(R Z491 u73 73),(R u101 Z1937 101),(R Z3233 u64 64),(R Z4087 u107 107)⟩,⟨Z796,(R u101 Z2317 101),Z3469,Z796⟩,⟨(R u22 Z1196 22),(R u57 Z2490 57),Z3763,(R u22 Z1196 22)⟩⟩,⟨⟨(R u71 Z320 71),Z1754,(R u120 Z2899 120),Z3973⟩,⟨(R (R Z620 u5 5) u29 29),(R Z2035 u56 56),(R u120 Z3301 120),Z4113⟩,⟨Z868,Z2351,Z3569,Z868⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),(R Z2593 u122 122),Z3823,(R (R (R Z1338 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z368 71),(R Z1840 u44 44),(R u57 Z2927 57),(R Z3994 u84 84)⟩,⟨Z702,(R u105 Z2144 105),Z3327,Z4131⟩,⟨Z982,Z2376,Z3654,Z982⟩,⟨Z1519,Z2675,Z3878,Z1519⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z1627 u28 28),(R u22 Z2762 22),(R Z3933 u60 60)⟩,⟨Z462,(R u101 Z1896 101),(R Z3183 u58 58),Z4069⟩,⟨Z774,Z2269,Z3412,(R Z4155 u60 60)⟩,⟨(R u7 Z1143 7),(R (R Z2456 u44 44) u64 64),Z3719,(R u7 Z1143 7)⟩⟩,⟨⟨Z182,Z1727,(R u120 Z2833 120),(R Z3957 u60 60)⟩,⟨(R (R (R Z569 u11 11) u28 28) u44 44),(R u37 (R u7 Z1962 7) 37),(R (R (R Z3260 u95 95) u123 123) u125 125),(R Z4097 u60 60)⟩,⟨Z800,Z2332,Z3512,Z800⟩,⟨(R (R Z1229 u84 84) u86 86),(R u57 Z2503 57),Z3778,(R (R Z1229 u84 84) u86 86)⟩⟩,⟨⟨(R u71 Z331 71),(R Z1761 u97 97),(R u120 Z2904 120),Z3978⟩,⟨(R (R Z647 u69 69) u73 73),(R u120 Z2056 120),(R u120 Z3305 120),(R Z4117 u107 107)⟩,⟨Z878,Z2361,Z3610,Z878⟩,⟨(R (R (R u93 Z1497 93) u95 95) u125 125),(R Z2616 u19 19),Z3833,(R (R (R u93 Z1497 93) u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z404 1),Z1846,(R u57 Z3013 57),Z4019⟩,⟨(R u7 Z725 7),Z2156,Z3337,Z4135⟩,⟨(R (R Z995 u19 19) u28 28),Z2382,Z3661,(R (R Z995 u19 19) u28 28)⟩,⟨(R u93 Z1530 93),Z2681,Z3882,(R u93 Z1530 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2481618 ok2481618)
