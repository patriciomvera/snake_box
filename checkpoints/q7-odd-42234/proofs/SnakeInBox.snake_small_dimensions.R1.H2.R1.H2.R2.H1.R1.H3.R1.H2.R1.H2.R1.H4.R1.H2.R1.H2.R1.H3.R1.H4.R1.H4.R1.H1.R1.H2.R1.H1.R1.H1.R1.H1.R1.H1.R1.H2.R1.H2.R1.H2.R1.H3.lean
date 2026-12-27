import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2458062 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162411) (lf 155653) (lf 155653)) (lf 1368103) (lf 13624729795) (lf 7181459523)) (node (node (lf 1302673) (lf 14630821978) (lf 1302673) (lf 1302673)) (lf 15906218149) (lf 5167996997) (lf 16712016103)) (node (node (lf 118208171532435) (lf 16644186232) (lf 118208171532435) (lf 118208171532435)) (lf 103915996881045) (lf 990910679573217428) (lf 69826438324327)) (node (node (lf 6375596059) (lf 128657491050586) (lf 6375596059) (lf 6375596059)) (lf 11658617006051033448476) (lf 68725718556701) (lf 70377133670492))) (node (node (node (lf 873787397950718084) (lf 3342661) (lf 873787397950718084) (lf 873787397950718084)) (lf 1384489) (lf 14295867589) (lf 57731139018789)) (node (node (lf 1450129) (lf 1187975) (lf 1450129) (lf 1450129)) (lf 16040468655) (lf 7449731147) (lf 61030211084387)) (node (node (lf 7969822190145161576584) (lf 139648178307096) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3825639465) (lf 9076770979996205891734) (lf 17114718415)) (node (node (lf 1297054836638056464) (lf 138555109113976) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 139100905971885) (lf 16980353181) (lf 70377267904574))) (node (node (node (lf 1237127) (lf 3309933) (lf 1237127) (lf 1237127)) (lf 58827831861283) (lf 127007486173379) (lf 1062977070777794724)) (node (node (lf 1220629) (lf 15301927012) (lf 1220629) (lf 1220629)) (lf 11879686313) (lf 6107619411) (lf 1071986469458690218)) (node (node (lf 120407194820755) (lf 125356405981236) (lf 120407194820755) (lf 120407194820755)) (lf 12416524441) (lf 14564368537) (lf 130857723297968)) (node (lf 11476967587) (lf 17114325151) (lf 17114587355) (lf 3260675))) (node (node (node (lf 1417361) (lf 1187845) (lf 1417361) (lf 1417361)) (lf 1053944579064430763) (lf 58829979607107) (lf 131407143297191)) (node (node (lf 117110136316053) (lf 12080783412) (lf 117110136316053) (lf 117110136316053)) (lf 12550824099) (lf 51132995625029) (lf 15906726093)) (node (node (lf 10805813403) (lf 119860995244116) (lf 10805813403) (lf 10805813403)) (lf 105015911276699) (lf 122610379350219) (lf 16712130791)) (node (lf 88255274378863047984037892) (lf 104466222612640) (lf 14967087265) (lf 3293455)))) (node (node (node (node (lf 548883) (lf 3309867) (lf 548883) (lf 548883)) (lf 56628003282983) (lf 1613893) (lf 15369789635)) (node (node (lf 1433735) (lf 15436128358) (lf 1433735) (lf 1433735)) (lf 3288719399) (lf 7315497029) (lf 136904835915945)) (node (node (lf 963857191810515078) (lf 17046839422) (lf 963857191810515078) (lf 963857191810515078)) (lf 846776247694688404) (lf 1761367) (lf 69826438324271)) (node (node (lf 10805829787) (lf 126459138850916) (lf 10805829787) (lf 10805829787)) (lf 12685107357) (lf 14832853197) (lf 16980476124))) (node (node (node (lf 303109) (lf 3342663) (lf 303109) (lf 303109)) (lf 3837174991453258285064) (lf 8412670172895966150788) (lf 468429893160960036)) (node (node (lf 5570207763) (lf 11275395112) (lf 5570207763) (lf 5570207763)) (lf 12819226791) (lf 13893198023) (lf 59930565173291)) (node (node (lf 50031738740763) (lf 117659019165736) (lf 50031738740763) (lf 50031738740763)) (lf 8120639529) (lf 14564384981) (lf 131407411994799)) (node (lf 10805829785) (lf 4228341807) (lf 1826911) (lf 140203773386943))) (node (node (node (lf 9739988966106397196292) (lf 3244399) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 96218878664867) (lf 15637995717) (lf 61029808365639)) (node (node (lf 29139004497941) (lf 15704580202) (lf 29139004497941) (lf 29139004497941)) (lf 434227) (lf 6107586579) (lf 1941613)) (node (node (lf 981871590655615122) (lf 138550545711156) (lf 981871590655615122) (lf 981871590655615122)) (lf 1116994424494424216) (lf 16711884953) (lf 811091)) (node (lf 12013854883) (lf 12819341497) (lf 14967038111) (lf 3178761))) (node (node (node (lf 1679493) (lf 10201636888) (lf 1679493) (lf 1679493)) (lf 7315234859) (lf 120410416455883) (lf 9076843046387410583718)) (node (node (lf 1237015) (lf 14228267092) (lf 1237015) (lf 1237015)) (lf 33538661834789) (lf 50583239802948) (lf 130307900350637)) (node (node (lf 10805813397) (lf 136353669906516) (lf 10805813397) (lf 10805813397)) (lf 855787295844221082) (lf 999920078253867210) (lf 16577781975)) (node (lf 99517413499043) (lf 4765294659) (lf 122060556402848) (lf 3277077)))) (node (node (node (node (lf 1335429) (lf 3178813) (lf 1335429) (lf 1335429)) (lf 96218610196643) (lf 11953868503918561476612) (lf 15504007331)) (node (node (lf 1695919) (lf 16644087928) (lf 1695919) (lf 1695919)) (lf 4228243499) (lf 15906480331) (lf 15638241449)) (node (node (lf 252215324504653832) (lf 116558433779736) (lf 252215324504653832) (lf 252215324504653832)) (lf 3422871575) (lf 51682885648406) (lf 13503584176538449985582)) (node (node (lf 10671579287) (lf 139653278580836) (lf 10671579287) (lf 10671579287)) (lf 139100906021045) (lf 139103053766869) (lf 139104060407996))) (node (node (node (lf 1351813) (lf 3293515) (lf 1351813) (lf 1351813)) (lf 8560118009301034123428) (lf 12027664488512300269574) (lf 130307766132933)) (node (node (lf 3025491222364862709779) (lf 12483354682) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1450033) (lf 16040714439) (lf 495455339820105770)) (node (node (lf 10404369013426501156891) (lf 128654135607336) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 66524279119897) (lf 16711885015) (lf 140203773452463)) (node (lf 1319065) (lf 69823216705567) (lf 69825364451407) (lf 140203706269886))) (node (node (node (lf 237585) (lf 3252619) (lf 237585) (lf 237585)) (lf 129204227498147) (lf 118760544960648) (lf 495453140528414758)) (node (node (lf 83417800140907063963435012) (lf 16912539772) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 483379) (lf 14295916691) (lf 68726792478797)) (node (node (lf 4093878299) (lf 119859250413626) (lf 4093878299) (lf 4093878299)) (lf 279256166205636634) (lf 52233044189211) (lf 2023651)) (node (lf 29139809902627) (lf 12819308705) (lf 140202699612375) (lf 3244301))) (node (node (node (lf 918828892453732484) (lf 12080685108) (lf 918828892453732484) (lf 918828892453732484)) (lf 7315365933) (lf 129207314784459) (lf 66527500755045)) (node (node (lf 47830836387863) (lf 14630920282) (lf 47830836387863) (lf 47830836387863)) (lf 270246767524986916) (lf 50583239688212) (lf 15906676941)) (node (node (lf 14832345237) (lf 125358687682646) (lf 14832345237) (lf 14832345237)) (lf 1548349) (lf 999919527894007962) (lf 136905708339384)) (node (lf 125905692598437) (lf 5033746499) (lf 1859683) (lf 3195163)))) (node (node (node (node (lf 1597575) (lf 3350935) (lf 1597575) (lf 1597575)) (lf 783718705347707014) (lf 15369543875) (lf 59930162520133)) (node (node (lf 270353) (lf 17046741118) (lf 270353) (lf 270353)) (lf 7449600047) (lf 1062970472097464516) (lf 16712016041)) (node (node (lf 119307280507029) (lf 126454038577176) (lf 119307280507029) (lf 119307280507029)) (lf 30789681332246) (lf 122609976533143) (lf 16040943791)) (node (node (lf 14966579351) (lf 139653412798566) (lf 14966579351) (lf 14966579351)) (lf 12685058205) (lf 14832804045) (lf 70927023726655))) (node (node (node (lf 188423) (lf 3162463) (lf 188423) (lf 188423)) (lf 8560118009301034107016) (lf 15503777987) (lf 1062977070778040516)) (node (node (lf 14161191059) (lf 14362402902) (lf 14161191059) (lf 14161191059)) (lf 11879702697) (lf 5839167571) (lf 130307900137643)) (node (node (lf 102814874558611) (lf 102266661453876) (lf 102814874558611) (lf 102814874558611)) (lf 16711622837) (lf 1777877) (lf 16040927409)) (node (lf 2886000675) (lf 12819325103) (lf 12913148743045081579550) (lf 3187075))) (node (node (node (lf 368645) (lf 1105925) (lf 368645) (lf 368645)) (lf 129205167055019) (lf 127557845942408) (lf 128108608643271)) (node (node (lf 99516339626131) (lf 10201735192) (lf 99516339626131) (lf 99516339626131)) (lf 3959840787) (lf 14698569923) (lf 13429720636300764741676)) (node (node (lf 6241394717) (lf 136351925076026) (lf 6241394717) (lf 6241394717)) (lf 105016045559963) (lf 423388948615282714) (lf 1859763)) (node (lf 55528357437477) (lf 12685025441) (lf 140202699579599) (lf 3162383))) (node (node (node (lf 253959) (lf 14228168788) (lf 253959) (lf 253959)) (lf 15906218155) (lf 129207314768067) (lf 15638257893)) (node (node (lf 84023517438318590189256710) (lf 15436226662) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 270246767524872212) (lf 121510599237829) (lf 139104127590605)) (node (node (lf 4228128799) (lf 138552827412566) (lf 4228128799) (lf 4228128799)) (lf 68723570860077) (lf 51133398294557) (lf 2072701)) (node (lf 8412490009117514285188) (lf 3615931174303144902723) (lf 6778806307) (lf 3211553))))) (node (node (node (node (node (lf 548869) (lf 3195179) (lf 548869) (lf 548869)) (lf 2751782947) (lf 15235342531) (lf 7181459491)) (node (node (lf 1433745) (lf 15301640197) (lf 1433745) (lf 1433745)) (lf 15906349229) (lf 6241755211) (lf 1908967)) (node (node (lf 711652314142883974) (lf 16912449553) (lf 711652314142883974) (lf 711652314142883974)) (lf 846777897163571364) (lf 972894631594852500) (lf 61030076833871)) (node (node (lf 4228112407) (lf 136354072559706) (lf 4228112407) (lf 4228112407)) (lf 11658900734477227884572) (lf 12839352759550854397980) (lf 70377133670460))) (node (node (node (lf 1089541) (lf 3162439) (lf 1089541) (lf 1089541)) (lf 22542605918217) (lf 15369609413) (lf 59930162274341)) (node (node (lf 1543675923) (lf 10200743943) (lf 1543675923) (lf 1543675923)) (lf 11745452199) (lf 6375989319) (lf 61030211084363)) (node (node (lf 7969822190145161560200) (lf 98967321215016) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3825639449) (lf 9076798002144061472918) (lf 17114718383)) (node (node (lf 10805829789) (lf 139654620758136) (lf 10805829789) (lf 10805829789)) (lf 139100905971869) (lf 139103053717709) (lf 70377267773502))) (node (node (node (lf 1368199) (lf 3342701) (lf 1368199) (lf 1368199)) (lf 10994520702001000833058) (lf 127008023044291) (lf 1892455)) (node (node (lf 29138736029715) (lf 15435874311) (lf 29138736029715) (lf 29138736029715)) (lf 1450157) (lf 5839151171) (lf 1071986469458493610)) (node (node (lf 120409073901723) (lf 126455917625396) (lf 120409073901723) (lf 120409073901723)) (lf 16711622825) (lf 136903762026649) (lf 15973843120)) (node (lf 12013838499) (lf 140200551866543) (lf 14967070879) (lf 3285391))) (node (node (node (lf 1679505) (lf 1089553) (lf 1679505) (lf 1679505)) (lf 1417261) (lf 12175256455500821782594) (lf 9076870068535266394310)) (node (node (lf 117110136348821) (lf 12482723857) (lf 117110136348821) (lf 117110136348821)) (lf 12550824083) (lf 51132995624981) (lf 15906726061)) (node (node (lf 10537361557) (lf 125358553464916) (lf 10537361557) (lf 10537361557)) (lf 105015911211163) (lf 122610379350171) (lf 16712130775)) (node (lf 95119098552483) (lf 104466222547104) (lf 14967054497) (lf 3326223)))) (node (node (node (node (lf 548899) (lf 3178801) (lf 548899) (lf 548899)) (lf 6912548903) (lf 46734412128323) (lf 15369789603)) (node (node (lf 1695879) (lf 15704342533) (lf 1695879) (lf 1695879)) (lf 4228259887) (lf 7315628109) (lf 15638257833)) (node (node (lf 1253401) (lf 92369177608216) (lf 1253401) (lf 1253401)) (lf 846777897163456660) (lf 52232641470487) (lf 69826438291535)) (node (node (lf 10805829783) (lf 128658162139236) (lf 10805829783) (lf 10805829783)) (lf 16980091067) (lf 16980353243) (lf 16980476092))) (node (node (node (lf 565253) (lf 3162443) (lf 565253) (lf 565253)) (lf 3837174995301750325256) (lf 1630279) (lf 486445941139210276)) (node (node (lf 1812127763) (lf 12080021511) (lf 1812127763) (lf 1812127763)) (lf 16040452263) (lf 14966972619) (lf 61030076801067)) (node (node (lf 50031738707987) (lf 119858042454056) (lf 50031738707987) (lf 50031738707987)) (lf 8120639513) (lf 136903762043093) (lf 140203773485263)) (node (lf 1319071) (lf 4228341791) (lf 52232909938767) (lf 140204243271902))) (node (node (node (lf 9740061023700435124228) (lf 3285391) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 102816082665643) (lf 15638143175) (lf 61029808365607)) (node (node (lf 46731190542357) (lf 16643981319) (lf 46731190542357) (lf 46731190542357)) (lf 3959857203) (lf 14430150867) (lf 68726792478821)) (node (node (lf 981886983952621714) (lf 139650057355316) (lf 981886983952621714) (lf 981886983952621714)) (lf 1531963) (lf 16711884953) (lf 811059)) (node (lf 15235113123) (lf 12819341489) (lf 17114587343) (lf 3211529))) (node (node (node (lf 1417373) (lf 11274616837) (lf 1417373) (lf 1417373)) (lf 4094042157) (lf 129206509478091) (lf 9076870068535266164902)) (node (node (lf 1677910035) (lf 14362001425) (lf 1677910035) (lf 1677910035)) (lf 33538661834773) (lf 50583239802900) (lf 139104127639757)) (node (node (lf 12684894365) (lf 138552693194836) (lf 12684894365) (lf 12684894365)) (lf 855787295844155546) (lf 999920078253867162) (lf 1144050661371723990)) (node (lf 125905692565667) (lf 5033730115) (lf 14899970208) (lf 3227927)))) (node (node (node (node (lf 1597573) (lf 3277117) (lf 1597573) (lf 1597573)) (lf 127004935774371) (lf 11953940561512599404548) (lf 15772442819)) (node (node (lf 927837191354318982) (lf 16912449541) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449468971) (lf 14832738501) (lf 16712016101)) (node (node (lf 252219172996694024) (lf 117657945423896) (lf 252219172996694024) (lf 252219172996694024)) (lf 4228177943) (lf 47834259308566) (lf 16040943847)) (node (node (lf 12819095707) (lf 128658296356966) (lf 12819095707) (lf 12819095707)) (lf 139100906021037) (lf 121510733455517) (lf 139104060407996))) (node (node (node (lf 1613957) (lf 3342667) (lf 1613957) (lf 1613957)) (lf 8560081976655523119240) (lf 12027736546106338197510) (lf 130307766132901)) (node (node (lf 10134659219) (lf 14227767303) (lf 10134659219) (lf 10134659219)) (lf 1369121227842879504) (lf 16040845519) (lf 495455339819909162)) (node (node (lf 87421711769747) (lf 136350717116456) (lf 87421711769747) (lf 87421711769747)) (lf 66524279021593) (lf 14564384921) (lf 9372022478413690945710)) (node (lf 2885984291) (lf 8523341871) (lf 69825364451359) (lf 1148553160883421374))) (node (node (node (lf 368657) (lf 3187075) (lf 368657) (lf 368657)) (lf 129205167038635) (lf 127556637982856) (lf 468430992672604198)) (node (node (lf 83418980732527781374738436) (lf 17046683655) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 417827) (lf 14698602707) (lf 68726792478765)) (node (node (lf 6241361947) (lf 125356808634426) (lf 6241361947) (lf 6241361947)) (lf 270248416591036442) (lf 51133398278219) (lf 2023635)) (node (lf 55528088969251) (lf 12819243169) (lf 122610245099679) (lf 3260685))) (node (node (node (lf 253969) (lf 12482723845) (lf 253969) (lf 253969)) (lf 11879686315) (lf 120410416439491) (lf 57731273498665)) (node (node (lf 5838675991) (lf 15301640209) (lf 5838675991) (lf 5838675991)) (lf 270246767524986900) (lf 119311307530437) (lf 15906676909)) (node (node (lf 14832607389) (lf 126458199326806) (lf 14832607389) (lf 14832607389)) (lf 33539064504365) (lf 1810525) (lf 136905708208312)) (node (lf 125906229469349) (lf 5570617411) (lf 6913040483) (lf 3244315)))) (node (node (node (node (lf 1335443) (lf 3178821) (lf 1335443) (lf 1335443)) (lf 1035920284480454790) (lf 117111747289283) (lf 59930162520101)) (node (node (lf 401425) (lf 139271) (lf 401425) (lf 401425)) (lf 11879702699) (lf 1695823) (lf 1908905)) (node (node (lf 6789122479188201341064) (lf 128653061865496) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34088618868758) (lf 9076798002144061571270) (lf 17114718439)) (node (node (lf 14966841503) (lf 136355146301546) (lf 14966841503) (lf 14966841503)) (lf 16980091061) (lf 16980353237) (lf 70927023595583))) (node (node (node (lf 319495) (lf 3318163) (lf 319495) (lf 319495)) (lf 1400875) (lf 14430101703) (lf 1062977070778040484)) (node (node (lf 10403111059) (lf 14630469639) (lf 10403111059) (lf 10403111059)) (lf 11879702697) (lf 6107603027) (lf 131407411765419)) (node (node (lf 120407060603027) (lf 116560312827956) (lf 120407060603027) (lf 120407060603027)) (lf 101716973658265) (lf 16711885013) (lf 15906709681)) (node (lf 6644129827) (lf 12819325087) (lf 12913288357382577569822) (lf 3195139))) (node (node (node (lf 630829) (lf 1089543) (lf 630829) (lf 630829)) (lf 129205167022243) (lf 1663051) (lf 135805726957799)) (node (node (lf 117110136283283) (lf 11274616849) (lf 117110136283283) (lf 117110136283283)) (lf 12550840499) (lf 14698569875) (lf 13429788191944845393964)) (node (node (lf 4093878293) (lf 138550948364346) (lf 4093878293) (lf 4093878293)) (lf 103916399648939) (lf 423388948615217178) (lf 1728691)) (node (lf 55528894308389) (lf 12416589985) (lf 140202699579551) (lf 3211535))) (node (node (node (lf 385055) (lf 14362001413) (lf 385055) (lf 385055)) (lf 11879686309) (lf 981897982156300482) (lf 136904835916005)) (node (node (lf 87421443301523) (lf 15704342545) (lf 87421443301523) (lf 87421443301523)) (lf 103915996995733) (lf 121510330671253) (lf 139104127590573)) (node (node (lf 6375612447) (lf 139652339056726) (lf 6375612447) (lf 6375612447)) (lf 68723570860061) (lf 68725718605901) (lf 70926889492573)) (node (lf 8412526037914533249156) (lf 13356277955) (lf 7181492323) (lf 3277089))))) (node (node (node (node (node (lf 286727) (lf 3244331) (lf 286727) (lf 286727)) (lf 56627600613411) (lf 14161633475) (lf 15504023779)) (node (node (lf 1695889) (lf 15301910628) (lf 1695889) (lf 1695889)) (lf 8707709976289488486564) (lf 7315497035) (lf 15638257833)) (node (node (lf 963853893275631750) (lf 16912621692) (lf 963853893275631750) (lf 963853893275631750)) (lf 846777897163571348) (lf 990909030104334484) (lf 61030076833839)) (node (node (lf 6375596055) (lf 138553095848026) (lf 6375596055) (lf 6375596055)) (lf 12685107381) (lf 12839492372788972978204) (lf 70377133539388))) (node (node (node (lf 73733) (lf 3211591) (lf 73733) (lf 73733)) (lf 2066251531580122365960) (lf 15369674949) (lf 486445941139456068)) (node (node (lf 1812111379) (lf 10201653272) (lf 1812111379) (lf 1812111379)) (lf 12819226795) (lf 7449731143) (lf 61030211084331)) (node (node (lf 1269787) (lf 102265856147496) (lf 1269787) (lf 1269787)) (lf 8120639541) (lf 9076798001593970114710) (lf 140203773485287)) (node (node (lf 10805829789) (lf 139654889193596) (lf 10805829789) (lf 10805829789)) (lf 9298010295745849426076) (lf 139103053717661) (lf 69826371108926))) (node (node (node (lf 1630343) (lf 3162479) (lf 1630343) (lf 1630343)) (lf 10994736874783114616866) (lf 127008023109831) (lf 57731273482279)) (node (node (lf 46730922074131) (lf 15436144742) (lf 46730922074131) (lf 46730922074131)) (lf 1450153) (lf 5839151123) (lf 1062978719843958954)) (node (node (lf 120409073868947) (lf 128654940913716) (lf 120409073868947) (lf 120409073868947)) (lf 16711622809) (lf 2040025) (lf 15973810352)) (node (lf 15235063971) (lf 140200551866527) (lf 14967038159) (lf 3326211))) (node (node (node (lf 1286277) (lf 1187973) (lf 1286277) (lf 1286277)) (lf 3020251173) (lf 12175328513094859710530) (lf 9076870068535266394278)) (node (node (lf 6641530511650192507012) (lf 12483436602) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 837768498751226002) (lf 46734814781461) (lf 139104127639781)) (node (node (lf 12684861595) (lf 126458065109076) (lf 12684861595) (lf 12684861595)) (lf 7010609527555859234970) (lf 121510733373595) (lf 17114783975)) (node (lf 99517145063587) (lf 104465954111648) (lf 14832836769) (lf 3178773)))) (node (node (node (node (lf 9518817198302440767492) (lf 3260721) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6912532515) (lf 55531042021443) (lf 15772475619)) (node (node (lf 1433759) (lf 15704563818) (lf 1433759) (lf 1433759)) (lf 7449485359) (lf 13758980293) (lf 16712016101)) (node (node (lf 31338296188951) (lf 98966247473176) (lf 31338296188951) (lf 31338296188951)) (lf 4228276263) (lf 47834326425623) (lf 69826438291503)) (node (node (lf 12819112095) (lf 136354743648356) (lf 12819112095) (lf 12819112095)) (lf 103916399665325) (lf 14832853149) (lf 16980345020))) (node (node (node (lf 1122437) (lf 3195211) (lf 1122437) (lf 1122437)) (lf 3837174995301750308872) (lf 56630687883331) (lf 128108474425541)) (node (node (lf 5570224147) (lf 12080701492) (lf 5570224147) (lf 5570224147)) (lf 16040583343) (lf 16040714443) (lf 58830516477995)) (node (node (lf 10404224882845128286226) (lf 125355600674856) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339638497305) (lf 119311441764505) (lf 140203773485231)) (node (lf 10805813401) (lf 8523341883) (lf 69825364451415) (lf 140204243271870))) (node (node (node (lf 11342651529) (lf 3309935) (lf 11342651529) (lf 11342651529)) (lf 129204361732267) (lf 15638143173) (lf 61029808136231)) (node (node (lf 46732801155093) (lf 16644104312) (lf 46732801155093) (lf 46732801155093)) (lf 3557187619) (lf 14698586323) (lf 59930565189709)) (node (node (lf 1286173) (lf 116560715481146) (lf 1286173) (lf 1286173)) (lf 34638710399019) (lf 1794139) (lf 679987)) (node (lf 8338730055520019054755) (lf 12819341473) (lf 17114587295) (lf 3178765))) (node (node (node (lf 1679517) (lf 11275378728) (lf 1679517) (lf 1679517)) (lf 4094009381) (lf 120410282221763) (lf 9076870067985174806694)) (node (node (lf 47830433718291) (lf 14362484822) (lf 47830433718291) (lf 47830433718291)) (lf 29140480991253) (lf 46734747664404) (lf 139104127639725)) (node (node (lf 14832378013) (lf 139652204838996) (lf 14832378013) (lf 14832378013)) (lf 846779546229620890) (lf 999920078253801626) (lf 2039929)) (node (lf 125906229436579) (lf 5570601027) (lf 14899937440) (lf 3277079)))) (node (node (node (node (lf 1204359) (lf 3309885) (lf 1204359) (lf 1204359)) (lf 127005338443943) (lf 13758931139) (lf 15772442787)) (node (node (lf 1187857) (lf 16912523388) (lf 1187857) (lf 1187857)) (lf 4228243495) (lf 15906480325) (lf 15638241449)) (node (node (lf 252219172996677640) (lf 119856968712216) (lf 252219172996677640) (lf 252219172996677640)) (lf 34088618967078) (lf 51682885550102) (lf 17114718443)) (node (node (lf 14966579355) (lf 136354877866086) (lf 14966579355) (lf 14966579355)) (lf 139100906021021) (lf 139103053766861) (lf 2089087))) (node (node (node (lf 1105927) (lf 3277149) (lf 1105927) (lf 1105927)) (lf 8560118005452542083208) (lf 13893165251) (lf 128108474179749)) (node (node (lf 10403094675) (lf 14228185172) (lf 10403094675) (lf 10403094675)) (lf 11879702701) (lf 1071978770998051014) (lf 486447590205374506)) (node (node (lf 102815008792731) (lf 138549740404776) (lf 102815008792731) (lf 102815008792731)) (lf 12416622761) (lf 16711885015) (lf 16040960233)) (node (lf 3422855203) (lf 8523341855) (lf 69825364418639) (lf 70927023841401))) (node (node (node (lf 630801) (lf 3219847) (lf 630801) (lf 630801)) (lf 102816082649251) (lf 1044953874094915720) (lf 495453140528185382)) (node (node (lf 99516071190675) (lf 17046757502) (lf 99516071190675) (lf 99516071190675)) (lf 417811) (lf 14430134467) (lf 68726792429645)) (node (node (lf 2214830101) (lf 126456320278586) (lf 2214830101) (lf 2214830101)) (lf 279255615845777434) (lf 51133398278171) (lf 2023603)) (node (lf 55528894275619) (lf 12685090993) (lf 140202699612367) (lf 3293453))) (node (node (node (lf 385041) (lf 12483338298) (lf 385041) (lf 385041)) (lf 11611234469) (lf 129206509461699) (lf 66527500754985)) (node (node (lf 5838659603) (lf 15302008932) (lf 5838659603) (lf 5838659603)) (lf 252230719546621972) (lf 119311307530389) (lf 16980484301)) (node (node (lf 8117414157133615939732) (lf 128657222615126) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064504349) (lf 51133398294605) (lf 1121531562716496056)) (node (lf 125906229502117) (lf 5570650179) (lf 7181475939) (lf 3277083)))) (node (node (node (node (lf 1597587) (lf 3195205) (lf 1597587) (lf 1597587)) (lf 1035923583082487942) (lf 125907840311491) (lf 55531981545509)) (node (node (lf 1187977) (lf 1187847) (lf 1187977) (lf 1187977)) (lf 11879702695) (lf 5302214727) (lf 16712016041)) (node (node (lf 7969714099905612644488) (lf 136349643374616) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34088216215574) (lf 8191327264458147414166) (lf 16040911055)) (node (node (lf 8191210140627843104918) (lf 138554169589866) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 16980091053) (lf 14832803997) (lf 69826438225983))) (node (node (node (lf 581639) (lf 3342687) (lf 581639) (lf 581639)) (lf 58827831877675) (lf 15503843527) (lf 1044961022799544484)) (node (node (lf 12013723795) (lf 14630838362) (lf 12013723795) (lf 12013723795)) (lf 1450159) (lf 5704933443) (lf 129207851638955)) (node (node (lf 120409073885339) (lf 117659824472116) (lf 120409073885339) (lf 120409073885339)) (lf 136901614280873) (lf 14564368537) (lf 15973843176)) (node (lf 3615787041520735256611) (lf 17114325179) (lf 14967070935) (lf 3219847))) (node (node (node (lf 9887797121271134814212) (lf 1106053) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 837765199746654370) (lf 58829979623499) (lf 131407143526599)) (node (node (lf 99516339658901) (lf 11275477032) (lf 99516339658901) (lf 99516339658901)) (lf 12148170915) (lf 8043744303020015894674) (lf 15906726117)) (node (node (lf 6241361941) (lf 139650460008506) (lf 6241361941) (lf 6241361941)) (lf 103916399583387) (lf 414381199000682522) (lf 135255098540210)) (node (lf 55528894341157) (lf 855787295642878112) (lf 9371950412022486253726) (lf 3244303))) (node (node (node (lf 647199) (lf 14362386518) (lf 647199) (lf 647199)) (lf 15906250925) (lf 1053955576194228418) (lf 15638257893)) (node (node (lf 118207768879251) (lf 15704662122) (lf 118207768879251) (lf 118207768879251)) (lf 99517816152213) (lf 990910679573217476) (lf 9298226494919463764140)) (node (node (lf 2080595991) (lf 125358956118106) (lf 2080595991) (lf 2080595991)) (lf 68723570810925) (lf 68725718605853) (lf 70926889492541)) (node (lf 8412526040113556504708) (lf 13624713411) (lf 6913024067) (lf 3178789))))) (node (node (node (node (node (lf 286739) (lf 3260715) (lf 286739) (lf 286739)) (lf 3154452519) (lf 8338874188302428700867) (lf 15772459235)) (node (node (lf 1302663) (lf 15435874309) (lf 1302663) (lf 1302663)) (lf 1433647) (lf 6241755205) (lf 16712016103)) (node (node (lf 963857191877664902) (lf 17046683665) (lf 963857191877664902) (lf 963857191877664902)) (lf 828761849185206420) (lf 990910679573102740) (lf 69826438324303)) (node (node (lf 6375858207) (lf 139652607492186) (lf 6375858207) (lf 6375858207)) (lf 12685107373) (lf 14832853205) (lf 68726725247036))) (node (node (node (lf 172037) (lf 3227975) (lf 172037) (lf 172037)) (lf 3837174995301750325284) (lf 125908377247941) (lf 486445941139456036)) (node (node (lf 3422724115) (lf 11274616839) (lf 3422724115) (lf 3422724115)) (lf 16040452267) (lf 7449862223) (lf 59930565173323)) (node (node (lf 50031738724379) (lf 116559507521576) (lf 50031738724379) (lf 50031738724379)) (lf 3825541145) (lf 14564384981) (lf 131407411994831)) (node (lf 10805829785) (lf 1564735) (lf 9298154428528259072156) (lf 140204310257855))) (node (node (node (lf 1122313) (lf 3211631) (lf 1122313) (lf 1122313)) (lf 10994736881380318609451) (lf 8486466157489704943750) (lf 61029942616103)) (node (node (lf 46732801122323) (lf 15704342535) (lf 46732801122323) (lf 46732801122323)) (lf 1466419) (lf 6107586627) (lf 1071985919098699946)) (node (node (lf 837756402579759250) (lf 136351522422836) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614182553) (lf 1777817) (lf 15839592624)) (node (lf 11476983971) (lf 1144019321196232862) (lf 17114587351) (lf 3350935))) (node (node (node (lf 1417349) (lf 10200743941) (lf 1417349) (lf 1417349)) (lf 4094009387) (lf 12175328519692063703115) (lf 8781695141208057757862)) (node (node (lf 7822122132367603810436) (lf 14227767313) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1482805) (lf 51132995510293) (lf 130307900350669)) (node (node (lf 14832345243) (lf 128657088397396) (lf 14832345243) (lf 14832345243)) (lf 855787295844221098) (lf 122610245001371) (lf 17114783959)) (node (lf 125905424130211) (lf 103366442483872) (lf 14899970264) (lf 3227925)))) (node (node (node (node (lf 1204357) (lf 3309873) (lf 1204357) (lf 1204357)) (lf 6912598055) (lf 55531042086981) (lf 15504007363)) (node (node (lf 1695903) (lf 16643981317) (lf 1695903) (lf 1695903)) (lf 3154468903) (lf 14832738507) (lf 1908965)) (node (node (lf 252219172996694036) (lf 102264782405656) (lf 252219172996694036) (lf 252219172996694036)) (lf 4228276247) (lf 51682885648454) (lf 13503516619794991923246)) (node (node (lf 14966595743) (lf 138553766936676) (lf 14966595743) (lf 14966595743)) (lf 103916399665309) (lf 121510733455565) (lf 139104060407996))) (node (node (node (lf 1220741) (lf 3244363) (lf 1220741) (lf 1220741)) (lf 6789194545579406164104) (lf 56630687948871) (lf 125909316706469)) (node (node (lf 3422773267) (lf 12482723847) (lf 3422773267) (lf 3422773267)) (lf 8781505959783715651750) (lf 14966972615) (lf 495455339820105802)) (node (node (lf 10404368998033204142098) (lf 126455112319016) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279119913) (lf 1777879) (lf 140203773452495)) (node (lf 1319069) (lf 69823216705583) (lf 52232909938719) (lf 140204243140798))) (node (node (node (lf 6198790635083801870468) (lf 3342703) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 102815948431523) (lf 127557845958852) (lf 495453140528414790)) (node (node (lf 46732801187861) (lf 16912449543) (lf 46732801187861) (lf 46732801187861)) (lf 3557187603) (lf 14295916739) (lf 59930565189677)) (node (node (lf 1946378261) (lf 117660227125306) (lf 1946378261) (lf 1946378261)) (lf 279256166205636650) (lf 52233044189259) (lf 6577340466)) (node (lf 1351717) (lf 12819308721) (lf 122610245099727) (lf 3195149))) (node (node (node (lf 1679533) (lf 12080021509) (lf 1679533) (lf 1679533)) (lf 7315234853) (lf 129206375243971) (lf 1908841)) (node (node (lf 2080579607) (lf 14630469649) (lf 2080579607) (lf 2080579607)) (lf 33538661720085) (lf 414377900465750036) (lf 16980484325)) (node (node (lf 12684861589) (lf 119861129461846) (lf 12684861589) (lf 12684861589)) (lf 855786745484361882) (lf 990912328639266970) (lf 136905708339416)) (node (lf 99517413531813) (lf 6644342851) (lf 14765719712) (lf 3162395)))) (node (node (node (node (lf 1335431) (lf 3277119) (lf 1335431) (lf 1335431)) (lf 127005338427555) (lf 14295802051) (lf 1876069)) (node (node (lf 139273) (lf 17046683653) (lf 139273) (lf 139273)) (lf 7449468967) (lf 15906611405) (lf 2040041)) (node (node (lf 88520954929301) (lf 125354526933016) (lf 88520954929301) (lf 88520954929301)) (lf 34088618967062) (lf 423386199232135190) (lf 16040943823)) (node (node (lf 12819095703) (lf 138553901154406) (lf 12819095703) (lf 12819095703)) (lf 12685058221) (lf 139103053766813) (lf 70927023726687))) (node (node (node (lf 73735) (lf 3342685) (lf 73735) (lf 73735)) (lf 8560118009301034123400) (lf 14430036163) (lf 130307497435301)) (node (node (lf 12013707411) (lf 14362001415) (lf 12013707411) (lf 12013707411)) (lf 11879702701) (lf 1728595) (lf 495454789460115498)) (node (node (lf 120407194837147) (lf 139649252048936) (lf 120407194837147) (lf 120407194837147)) (lf 12416622745) (lf 14564384921) (lf 16040960177)) (node (lf 6644080675) (lf 11732696719070832476190) (lf 69825364418591) (lf 3162371))) (node (node (node (lf 237573) (lf 57349) (lf 237573) (lf 237573)) (lf 129204361715875) (lf 127557845958792) (lf 495452590436827174)) (node (node (lf 117108257235091) (lf 10200743953) (lf 117108257235091) (lf 117108257235091)) (lf 3959840803) (lf 14430134419) (lf 68726792429613)) (node (node (lf 4093911069) (lf 128655343566906) (lf 4093911069) (lf 4093911069)) (lf 105016045559979) (lf 423388948615282762) (lf 1859795)) (node (lf 29140078370853) (lf 12685090977) (lf 140202699612319) (lf 3326221))) (node (node (node (lf 647185) (lf 14227767301) (lf 647185) (lf 647185)) (lf 12684992683) (lf 129207314800843) (lf 66527500738601)) (node (node (lf 5838725143) (lf 15435874321) (lf 5838725143) (lf 5838725143)) (lf 270245118056103956) (lf 117112149942421) (lf 16980484269)) (node (node (lf 1302559) (lf 136353804124246) (lf 1302559) (lf 1302559)) (lf 68723570860085) (lf 68725718605909) (lf 136904768684216)) (node (lf 6641602578041397330052) (lf 6644392003) (lf 6778806339) (lf 3178785)))) (node (node (node (node (lf 1597603) (lf 3227973) (lf 1597603) (lf 1597603)) (lf 1035923583015338118) (lf 125908377182403) (lf 59930430971973)) (node (node (lf 1319057) (lf 1105937) (lf 1319057) (lf 1319057)) (lf 12819243183) (lf 6375989323) (lf 1925227)) (node (node (lf 7969822190145161576596) (lf 138548666662936) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1515577) (lf 9076798002144061571222) (lf 16040911023)) (node (node (lf 1318945) (lf 139653681234026) (lf 1318945) (lf 1318945)) (lf 16980091037) (lf 16980353229) (lf 70377267904606))) (node (node (node (lf 1122439) (lf 3244397) (lf 1122439) (lf 1122439)) (lf 58827831894059) (lf 15503909063) (lf 1062975421309026468)) (node (node (lf 7748434236364146507923) (lf 15301640199) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879686313) (lf 5704933395) (lf 1071986469458690250)) (node (node (lf 102815008776339) (lf 119858847760436) (lf 102815008776339) (lf 102815008776339)) (lf 136901614280857) (lf 16711885013) (lf 130857723297968)) (node (lf 11208532131) (lf 17114325167) (lf 14967070927) (lf 3227907))) (node (node (node (lf 1286289) (lf 139269) (lf 1286289) (lf 1286289)) (lf 1053937981860438178) (lf 58829979639883) (lf 135805726941383)) (node (node (lf 117108525703317) (lf 12080021521) (lf 117108525703317) (lf 117108525703317)) (lf 12148170899) (lf 1744981) (lf 16980484331)) (node (node (lf 6241624093) (lf 117661971955796) (lf 6241624093) (lf 6241624093)) (lf 105015911276715) (lf 423388398255423514) (lf 17114800375)) (node (lf 88253503491431971867082756) (lf 104466222612656) (lf 14967087321) (lf 3260687))) (node (node (node (lf 9961593105864873607174) (lf 14630469637) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12684992677) (lf 1679437) (lf 128108608659625)) (node (node (lf 118208171548823) (lf 16643981329) (lf 118208171548823) (lf 118208171548823)) (lf 101716973625493) (lf 8117540287063797563540) (lf 1957999)) (node (node (lf 4228112411) (lf 126458467762266) (lf 4228112411) (lf 4228112411)) (lf 68723570810909) (lf 68725718556749) (lf 68726792364093)) (node (lf 8412526040113757855876) (lf 15235326147) (lf 6913024035) (lf 3227941))))))
set_option maxRecDepth 524288 in
private def p2458062 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1eea3e7c7cf00fd2b76215851295b703cc2894ad981e60c6256bc2c9062d2b5634d82328d6f1adc358848508c52b4e3648ad18d361d1a567c0c905e5294e0668a52959b1b244fc47cd8f9a0172565c5a90bd52b2625c89bf819a13aa3dcc7b9137d2b1e1d3837107c52b16364874680c302840304ac38142027c3c087870f6a0dc41bb890907c60ef44724ac1819a0bca55fc07f0e1e1f8441d884c847b08f412085590aae049c095846108ba26f2415c85310552af61fe848d08512aee266856a949b2aec51486f514992aee3c6878b0b4a29fa05ec0bd020528a61cf8a2895731c7c10b86648df71bec37cc59f0df21e2237dc6fb15692ade0d785a10bd12ad63c4878b0b4228a2559c7ab0f5e0f044f34a3b888a28ea558c49700e2168437e4aaf8ed2007c22186630cd21c7c10c4aad892610a2555c71f0e89018603080630dfa1d1a554c6050c792a9655286f70dea27240388aa7873e1e32552c7890f160e744e4418b8316065c1f149c98b2e2722551c4ad0e892a863908744953f0d040d88120953b151c2f64a9b887a198a522c52d14892a662e285e6952f1c7c4f84a378d061992376c1b1146d05b60b684970dd92a5616283de9527106431e4a618e8e0a8439e4a5b8d3608e2108c211046928ee38e86629473222c3658882946709fc0384a1d90ee280e52c887a9073152c3bb4817902e221a02bc0f300ad205e5108882901b1f7c42588168f1f1bdc1d0878a821b181c3ae40598b161e3a02bc05714c2223c1988a4280af2984447886f065621ec4308027004a008c02c87550ed21d9c4438897147621ac08a8335033e015c449839b0f161e341f38305092e0afc0b8807080af067c530888f065603bc02b885f0f6a296c5198a1d0fb10166530888f00b2225c195887b004e009408681148f870cd4524410d833e280a02cca61111e21bc077832b10f6042c430885900b2015c42f8027004a008c08a819f10721ed444981a107361fec3e1880d150a21ac0278a3b110e2a4c51c820705660432549c66f152314bc21f8456950b0cd451b4839804a009c530888f065621ec07480ef022a067c02b885f14b61e843d184a703421fdc3dc88390b72282443b85271509296e0148025074e0c4c1d68873070a0f8c1f082b1066a296a547c2db070a0c0a51dc20b1475292e19a8a4a8fc720f43e3c07f0f8e1f8a530c0f314c12a361bb835094db1d643604a6789a629b2530c87b14c20c7c3b187710d320c9c4354a6190f614c443d8a6114cd2a2e385879e95131bc40384a8787361e32542c4cb10c221640118a070a3e12bc2e48093150a1ed444982bd0b3617bc27e81af0842112403886f70e8d2a16265851f0b521e8a541c4250c712a06378874694ff1bd43764a7d8be6193a53dc5f30ca529e639787aa94ef10fc3314a758552024a539c5c70f5d29c619c877294df14bc28f4a6d8b7a147a530c76314c129ae3b18a698d321dc2533c029004a1d8c3b9876f068619bc114886a94cb1a5c3b746578e02195a531c42109f91fbe42987ee94c31dbc34088870d3a082c4354a5f8f46129c3d047db80fe04bc3ed87f190aa1fc252ec50f094a1e7a52dc22510d52966015802714a5295e2e589da94ab1a343b74a53897213b2528c41b09f91bee37d8070947b1d9c51e4a4f8e361eb2526c5a30f11292e16283dc94930b141f24a318ec628c2504c02b004e2822523c6810edd29162658520948700a40138a4185920bd251fc3bd136d28f626585270b8e147a51dc675147300a401282289467217c42b87a30f42129c5194a37858a0f9a51ac4cd0b0e15aa519c70d00fd28c6298876e945f0d0c3b84a2d8e361eaa515c6ef0e8d28a61ce8070944f1a641a187630ee1289619a81f3046128862f98a2094470b141184a21805600a43144a1f8ba2149250ec7b90fee068250dc6ef0f152866014802705e9285e21f8a06942b19ec3b74a118dca1e2a506c53f0edd27fe217850f094e193a086c8870402043407480f310f6283450889ff111d284e19c8770942319bc3b4867711061814507c43f0cd1283601480250459209e4288826941717ec3a745ab898216ac217850e941312ec2764a07899614a42904a058e361d12501c52f0b8e17b2405c07f0fb21ee440582b294030e6c1f349ff8ed210fc34385350cd21d5c29048079096201a4fec2cb06ee0bc24fdc2c906420bd24fcc5f30c4d27de25d874e93c3123c4f0481b87d6120423184131056214c40d49f58c7a18ec24a86f300e1279e25889e693e7096c36349f18e3a024a4f7c7130d8d27b627686290182073c18449eb8f6a1e824f4c5f50d961aba4f3c2ad012527963af87aa93c7124413c807093c312443c449df878a0f0c04949dd8dee1e2a4edc7210f552766106820f136326c400649d7818213aa4eac369033615aa4e9c1450ad527460798316939f082c18a49cd86d21d543d649cb8bae175404949bb801a07744dd49c98b2a01c24e3c2e105c600824e2c6c10d8e0a0c2488070938714dc29049c18e2a1b023e7c7db0f7b01743de87ce937f1edc00649bd801a26ee02e87b710a61f32376c6f700e11bae37686eb00e126e623b85d50ad126de16d838506d126d61d687a0936710fc28d49b180fe1eec42a87da935f1f6c03f49ad87fe0ff435f49ab89aa135c01049a9842619a24d3c1e5060d) (ReplayFast.packedGroup 6 0x2f1e45a88e9158a27c61f1874503562aac4f849c792be272c1108839063e0d0c4b4834112220cd449d83b712da23a443c82c50d36271c5afc7b512d60e2c5de878a938f2b141f188b5035606bc3cf85a916be271a5dec38b14fe2eae0d783e293bf17cc4b149cb8dfe1ede162869b0e890ede164834b11ce21dc4598795177a277c0798319062e0a543db876512ca299c5d5842f085a272c0bc83b69397044c087804b01861f2c3ddc7bb00191ede07988b511ce21dc45988e90f5a1ebc2d48b050a2a130c26284c112c2272c398896514ce10bc00689d90f6e05e442981130f92012a5dec6ff0f5a1ec43b387650b52257c4b280f30632193428a4a6d94da0d9a40fc851103d2ebe1b8836694d70304179483994d620e448880f30d3a25a419582c5175d207642a881c975f0f7c1f28371070a067c49d8bbd05920bc45d783188d3b1a745e2c5450eed20e6162883894b70e2c3c54839907225a402683df06e20e1449d82c914b520e634e8838975f073c5d74a5b864a0bc40e78a5a839307240e3836697871d64303860b1783097c1b34bbf81e624425dec047009a2444079832b02252eee13a8366974f1bfc3d949ab8ed21d5c4d489aa94cf08342ff8650938f21e445a852f138e23a41b38369101a1d4c28e842b0876193c04985fb04b2259a406ca670a3e135c0a443b780fe20341db4a6b92be29ac4b48a7312da2e9c162869b07be2b161b8838b12d62b143c14a738ece29ca5dcc7010f3d2ede12d8366938f1d544e34bb58ea614724e3c75b138e10dc2904bb38b521e7a5d8c1f3151d277e4af8767116a23a43d687af0bb21c8c4ef4baf840208ba5d2c1af17492eae5d5864e975b13044b04bab8e92144a5d4c6e10d7d2e9e3da896b058a0e2c1ef4ba595121d1a5d1c4230c712e861b7836702ca2712544c6f31511208e4298822973f189c31585f708212e7616883ad06a12e6e2b4828302ca27840384b99876a16dc3d14b97854e097a5cac5a50b4601c25c9c59f0b4201c25c8c6710ca52e3e183830302de039a5c6c0330c7929d60218a7497171c8c1e187ac97130aec3918744970f00bc019850293bf024c4ef8b858bb61eba5c1c8cd012510162b5856d080a11f25c0c5f30bea264a5bfc8530fb12df61fe847c96f700bc0198504908b214c4224b7985960bc25bbc54516eb1d7c5324b738ebe1dba5b8c09d013e15142f64b6f8e4a1eaa4fdc1db13f52db63658780969314a45a44b6b8bf61c0457a4b698b16017a5b3c52f0bd92d9635e836e96c703342784b618dfe1b025afc103017a02ec1b44b498ed22d22523c761148d043616d810c80bf017c04e8b5d813e17b25adc6dd0d7d2d66215850e96af1d9c28d4b4f8d1e2a0a58ec68d0e8d017e02f8aec940318140f9867f0c79239620484e880c71d9c3d5405f91ca24042a488d900c6017c29d85a711d215cc58e80a1013e0ce450044dd8036007c26e48e591e2017c0318573169e16b4484853911ca169a5aac68f0e8d2d4e2fa8626945b1d9451648e58a8e23923eec7dd00fd239647484c111b20cac050809f137e23841cd83e3074e0ef457c88e496a319e431c4b4f91e21304587c547161d2d363b287aa96970eb43d14b49899626ca5a1c4c116092cfe1bb878496770ddc3c34b3186e21e12561c20b063128ae47e87150e8502765988905167628ac476809d0b5215cc59f89010b0e23c45a184c1158615643a7812505920b444708a3f11c92b0e5618b478e361c5447c85fb11f92b0e05087430d922c1446c8337158623825a2c6830d1e23e42f988f49687028404f83e507ce1ea41b8874316831b243c34b3f96761d7c04e8b3d8a7e299259dca2b013a021404085870bb928ae04e85c712122cc44828b3b0f6a240429d8a2a9677171c5988905121216a42b980a10f3e1e0437f8b398d921d0a59bc5f315cd2cd616d836896671b243c04b318b360272597c2c905e12c1e2158b06965703045954b2d81b60c22595c4090a052ca60ed89f88bbf076c178409d813a171c2ef4b2796461d0a592c69714612c8e37f879e96431b2431249ed819a0bd22efc09d0bbe27b44808a2b8ec629924f6c909013a16f447888e909762c842d48573014227b447082c90aae1d3c22d85f1164623e459288fd0bea23d433c8a2a964b2c8436f87130d7d2c8e2f885f30bf623d447e86e50f161afc1c586ff11ca0eb43d249ed813a16f447888e9164215cc25d85a90142027c041808107362a143c583e307ce237436486ef0dbe0f1c19b88f511fa0b6c46c85f50cee27b42ab89f709d62b8c31383eb05a6076444e4b21813a018c02f85bd0b4d2c7e377863a962f0b243a7409d8bbe23a44768b17097216a42b9809d161f2c1446c409d813e0274587811c963b2b244704b1b83b60be258cc653081210ac2284b1791d216a407488ed162b12e42884b1391b22c4625c8b04961f03045804b0d8ae617aa585c5c10bd52c2625c84e8960f1bfc3274b0581e61442581c40909d92c0625c84ea95ff0b4457ec4b90e9d287e3b38a1e95f71c043274af981e60b4418b4af78dfe2bd6105865095e71c043284af189861ee2577c337060d2bb629788ec95d71b2c3c14ae987360c22573c20b0ca52b9625e84bf13792b8e2fa86cd081e189244ec89d10c2025406280cb13792b86168874e95bf0b1c3a747bb90aa)) (q (ReplayFast.packedGroup 6 0x2ad20bec55902fa155a61dc4bb162d23c64788019002a005c4184c39882600344104c3785961d3a3b9c3450ee520a63af87ae8fe31fc4096417d8a1e1444414817d0e9e04b416687bf0fe520a62f985f908651fae3c4878d073e1baa24ec7eb0fb910ce01e849d086600344144c35881e13a2619c5f30e9d1fc63f889ae98630ca41928922985f0b4418a424d849a1b0a616c4af08ad30ae60584030a4130a612d8ba0984f038c612c3990609308e079851498430cac194890a983f06540a44c1d932219dc49b4c1b951201c4213863e98330a9c15581cc982f085c3364c1584b62f543604c1397aa1afa608c68f0c71303e04884ab0d8e22d412e4c0d8d06198a605c04500821482083c199020d3026257844695e717ec5794bfd97fa301e4cf86cb132130160ca814697fb267c5fe899098072e04600c6cb0c492ffe42e885117fb17d43124b8d80622e3259bc991126e2cdc4cc4bfb806200bc1834bf98c2a0b743ae4bf7899e184c3ae4bf5884211425f9c41708a12fc60cc810897df183c33141c585ba1d740e2830297db0c1418582dd03f12f9e007801105c92f960798914955f140c0b884fc91ab09cc36048d180da051a466c031005e0c2a464c045008619b2462c5f3041623063a786530a1b143418c48b1838222c245ec1db13f922e6183830504fe07e2343c6870ee922d635f82790d8d22c613a81f6915b26b4303842708f61afa454c1d913f122963078aae804321f401048a190f222b244ac8951151227e44888a490cb2264450485d911a227a42cc87110b12156434885490a722244294851910a2142425c86d109520ee43a883a90632204418409390ca024a416c865105920664318818807f00b401f403590b600d2401c0231005013e016804e8093025c024404b812e012a024c0370091012e01b804a8127217404940198032024a00bc0170125005600a8092804322e401048ad916a0082454c8d100412296466802091432354010489f9192008242cc8ad00412156452802090a72314010485191820082425c8a9004120ee4588020906322f4010482d9142008240cc89f004102260448020810f021c0104045808a0082021c043004100fe01f8020806b00d4010480390b20082045c08b00410106020802080bb206402e400d9032003203fc83b00fd200641d88308fa7212c3e947c590961f123e0c84b0f811efe42887be8fff21443ff47eb90a21faa3f3c8510fcd1f8642a882c8fbf215440147d790a6200203fc7e100fd1f4e3ef807e80bb1f5c02e47d18fa201723e2c7d300b900363e2800c8f831f0400647bf8f7e00324f9c61513e52abe00c8aae93b300ec4ec416d813e05b2559c04515652e462f98b9097b7181c5ed46578bf6195a527c765149d2ca63398b289573184455c4a43864a290a07cc03901f10ace04d82b293df18344f741a181320682069c02701a5077e01481de83c300a40f04431807a10c2219c03d0865104e0158412903700ac40d441180561042024c0250091012e012804a81a3009c0684bb186722a3a5bec33517612ab60198aac817b010405e4a178ed2285a223c045088d039601780e481cf00bc073404f807e013a4f3c04513cd040e0208102820f010408341058082041210ec0430439086602182188213010408441ff806207fa10dc0430435087e021821e885300cc21441fd806207f20fcc03103f107ee01881fa83ef00c40fb4ac5891a2df255ec03315790166474887900b20ef44b68ac517ce25ac1c58be497cf1ed434e896897cb1e343c585a114fd2e964e589ea82430134090469d86861a725afc4450cd92b1602c83bd12da0e9c4e587a0952f1b7c3c54a9589661d12517c477096926ae02382368fb30c8c4e84059858a1f644748879135601643b2876112da2d7c4b4405993561f6402c866f11d221e45178969149e2d7c4b649ab80b219bc474887913562e943a383e307122a224d5c96500b219bc4b1867112d20d0c5e247d9858a1f6402c866f15891fee21f852f089d1f6616280590cde2f9c54a833512760d04488831f17ca1fec1f188b511d221e438d8a9712da062c0c787d90ed210fc4d585248fb3088447388771166257c079879f0b6e1f645f5c3b30f412fa6026812297cf0164474887917ce0dc41c58389070e25ac038866f058a1d1c37886e112c62bac4b34be792ca016433788e910f22f9c4b48671058a258c5d283e297cf0d0c54a4a3b8ed228ea53bc76914ed29a61a1876114d12f961628bdf00b12f8e1b5823b0d611fee16287fa97c305841f047fb80b219bc3fd4bdf8cde1d125eec4230c812f6e37386bf091a18e25ecc19506d12f5e260895e82db1e2c0b6878c97ab1b84371807097a7094c1b34bd182ba1e125bfcb7f00fd2f3e23586be979b09e412f4bcb8b521ec25e4c37f0f092f1e14c829706292ef6064837f05e527c60ae82f2938f1d3418c47d580ba20ec3ea48398b5a130428743b7831e0f9202cc22111ce21dc45988e910f220e418f834306820cd44b4891112760b241db896d138e03cc18b83b3076a1f6458284c112c20b144e5879f0f6a25ac1c58bbd00b11fee37f87448fb316d403f87df0fb2212c42987fb0f92012c0888113019206824e3c22110720c7c1a189690682244419a893b076e25b445a88e9138e259434582c5178e1ed44b5838b13e1) (ReplayFast.packedGroup 6 0x6c41f08123023606a429981089b0306c41f34d6b805a00c46b54d7f802600440078d69113e1d6401680310cde2e3444286771b0135de33b81db0c4d06a6017802d0352065c08d4d738eb600cc017859b0a0923366b988991aee004c008800f119a0dc416d8875073635fc44a4d819ad621b26bfc0130022003c6b4889f0f6a1d6c3c28b9d0ae604945bd856b10f215dc4184d7785b621d40098011001e35a444f88cd0b520e6c44a87b5169535ce3aa8d731aee17642ed80931afb1c8c6bdc3bf0f5935de3aa8d769ae71d546b98d778f5e1eac39187210782024a6b9c87d1ae623343aa802f005a003c5f88d771af221a408d83cd0f5a35763918d5c9af3004c008800f1ad2227c16380f306560c5a6bbc5a910fa004c008800f005e00b42eb818f1062046c2608d75960a21526b9c2db10ea004c008800f0eaa0e9c1d688990f5a1ebc38d87230e421c544298093111a176c2eb85fb10fa20c46b8c4c115c135be33186690e3e08626b6c5f70bf21ee2172c2e50f152ace3aa875b0b8e2aca6b5c2c5047135a63aa8d649acf15143b74d658a8a29926b1ca47111135862a5811c9abf082c4254d5d8e42024a6adc65301e231526acc0cf1aaf103c20689bc9aab0b943c64d53895615ba172c011001e0e6c1c582e4956f149c55b46e983ba2d4a373c6e90dce01c26a8c20b0bfa0c6407a87be9a9f03841824d4d80da01ac37e4d4b8d2e11621d1c42d085e26c21d0c3a1074601c2519c78b0f1218ec0b98a329a930b243b089990ec625ec18f83450686248449b80f31585351e36e873c9a8b03342764d4387f6111a6a0c1db106934fe0b3836c9a7b0da413b836e9a772cd41b682a5179934e60f9863a9a6f189c69ac74b05e13146240841087ef1d3c2ac855d07ee1a9c2d8848518a126ee0ea89ba9a670df436b87829a6317e4166874e9a5f00f43de8d2495672acc28d4d2d86ee0bca695c337151d34a60c881029a4f183c308885c9a4b128c0c389ae9a470c5c14a83189a43030c16782f29a3f1a5402684549a3b005c00c80409a3706c40914d198b622a2a63dc32f18f5345e38986649a2b0b0c1f14d1389761562688c2c30e85343e0d98265048934360db81e09a1703340884d09869e1a943d04d07836217a2682c4b9124d2dc65b889ae9a0713342c385008fc71f8c2dc4b7199421d3a50ac76114291fae37d86e516e21e22375c7eb0b421baa680c037007622fc0ed822896bb0a5c0ed88f28df71bec30386e5006200cc31f409d813a2d72655c02f006621e42cd8506813b027c04e85ee956f132c28046eb8fd61bac1ce8b9291032adc00788810b16134c655856b0356051a67fc03d0072144a67ec7c900910a26116822905120aca655c58b0b7a17a2095c55f0aae04ac093857513792846165837519551bee508839f0df533ee0d583e299f314e42c384cd196126ce29789b299ef193c3a4850e99eb0dec3c24cf384de1e0a678c5ff040a1942664c67d199133be2048ced897613a2675c6010f7d32e6145822a837706ec65c4b5989722d62674c48d0add339e1968ac099cb130c2874ce38972143a343c54b0d0d0dce1968acf06e61ef2670c4a908f9336e66d856899bf1b7431c4b1f8cf2181458f4cdd933617d44c64cdb832a15ba66cc163016a039266bc20b185d33561658cd48fb70b2c1798351069e031c0c087da99ab0dd44f84cd383a20bd2567c2cb06ea2b3a668c3790f0609a41a74ccf87620ebc4d74ccd8dae22a2623c2d1188d332e347863a91c3238400a8019002e21622a8c3510aa21e8a664c605150520d62f986730c51160e2c187c51069331e191890a998b005c4254cc3802e227a660c6970eed32fe05184c50a2132f6161874699771c044ca4cb98d520912012c027004a015c0884cb78a7e291a65ac4250c8132ce21285049963109427e4caf96f20dcc656c1d113791aae35582449957033c17b4a5d8b6a2972654c5b5151532965bf8ca5135d329e2fa894494ef1a0c53b4ca58f9a102c3dd4ca38fc226ba650c5f90bee1eea64fc68f0e7d327625e84bf0f75326e303863a9933071c12e4c97897225ea64ac537087e148214bc097013608b2146c28d052e089a649c4eb09e231a420787cc992312fc06384ea881712f420584e8893b0c5c5e3849d01f1323e29a8a46991b1bbc4424c8b8c2a09443604c8985960dd4643c0cf05e531de4368c76990b063c1f14c83803200540214c7d8c0a1b7463e4c818dba18fa63fc60518fb19e431d4c6383b617cc594870d18c531ee0ed8b7898f3076c3154c7791ba2a923edc2930fb52e6e3c68789173615aa375c6eb0f1531d62558ac498e715d461a4c71865e0dce165837298df0bd4636c74909ca18a2635c7630a6a2952634c4bd097e1ee2633c6050cf229da632c4c90f7d318e31489af09121ef2630c6c90f151b6e36d805d1085317e12081bc8a5714ac3b1876e98bb23dc46187ce9657076c3148b2b05e9316e38089b498b3180462bc4c70e9d315610482051361314e31e8639050207da1b9c37303ae0bc2628c46510561f32627cac9124131362fd8ae08a87150c6244c4b8d1a18ea624c3450eed311e1d68316988b19e43314c4387620ebc3e74c4189821d3a61fc5f50e9d30f65828920956b04ac4de47738a861dca426c32116f11696426870e8b471fac2d285a30dd6))) (q (q (ReplayFast.packedGroup 6 0x1eaa43cc065005e00c4183830907921ec20c7cd5d10f22e1c43880130022003c0c7889f07822e1443e8d610f5e16a4032802f002600440078031060e0cdc6ba4d6180ca00bc0098011001e00c43b28ae5060e0c244298335066e0e14425885510ea082c0798d5585a20c625c2c3c1170934b63e2881307012e1e0098011001e35741e08b8700422e163b38b8499272aa44444c8d8bae15a25c3cd5d10f2004c008800f031e227c1e086ff0b9a1ebc3a887530eca214c6468c93114214e45c34c93864a299c0d58509059205dc431885b00260044011800f1926151c42a810501e603340ce8d230a26049405883a299270c94164886310b600bc01680230bd215cc4df8c9110d204740748d230746144a646c033006219bc338863d11092ffe2e687ae831f0f040098011001e1d7c3d785a90bb606640c7887d1aea00bc0168d60971b0334696488d80ca00bc018888c90f335745c6887917f70f043d74b8d896e00cc01780130022003c3b3887d0972130445088310b0e141243cc0130022003c2eb85db10f12dee032802f00622ba2572c065063e0c945fd8870911b0ce418348799062130443e4847870a0d9a3e5c02f005a1c3e0d88547023918660af815b1601139625d89be85df1d541de85c10f5d06a61bb878282470ecc5e387a080cf096436040658246004c008800f0eaa0b1c032889900ce1c6c39187210e2a214c049888d0bf60f040d487ae80cf1d540098011001e1eac3d6819b074e2e341df8337012621542ec8d7910f90196091831f002600440078d69113e0b1c3ad875910c6216c0198023006201945bd887905de22543da80670c7e2214272886d066a0d0442c88551a6603345de82f50f9607542bf8c9289cb22140098011001e35a444f87b5063e0b1c33b88470d3e13943a788cd0c321c3c3c146198b0215fc2fc85f7063e0b1c431885b00461dfc36b861b0c321f3417884ed0f7221c4062833710d123365b0878089cb004c008800f1ad2227c33b87b5058e218c42d802315ca1e043c286d70daa233431184e505ea21c416d887506f60eb46498203185d23363a4886310b6008c278862902b62332572c74910c6216c011857f0b02138431286290dae23360e98ae4908f22140098011001e223436585f50f022ffc034c4e10e9d019e0098011001e35a444f88950f6a0b1c3ac886310b600cc011803100ce221431e86dd0cde1a4433c888d1096214c57985fb0e02193c10482050e9e27ac3cf8c9d1a49019e0098011001e35a444f88950f6a0c7c36487830f02057c2bf82c700ce01a430b86fd0d3e1f2c42586770e1d1f2e18f886310b6004c0088023001e0cd41a0885910aa34cc06687cd05ea0754634874f0c3a13b2387c15f0afe004c008800f1ad2227c3da82c710c6008c1db887105b621d41bc8b4b075a26d43de84a7185e2f1c423820b0e1d0ede63c81db06bf139c17a42ef80ca3552172c6770f9501960098011001e35a444f82c700ca1ed444a859b0b1621e441884bb05de223417286ef187e2212177c6df05c901962b980130022003c09182c710c6216c032802300d20d7c43c83b7110a233444a85a70f021e1413886cb0daa21745b084b9004216f46468d730c4613c40ad82ef0f9a21c4634833503a6212a6b9c00f0026004425c802102460c7c3aa82c70eb631b417a852f10e217b428f8337035602f2646c0130022003c6b4889f0eb219c44448be78e2629da5b0c74f0c3213a2466c35f10f20b942b980130022003c1db8885058e1b7c44685f50e9e12ec2c58830876f1d6401980130022003c018863f0d921bbc3c0889486bf1d6c5c380130022003c16383b7112a164441882e5191a1b7c44685f50e9e13041af43b78eb62e1c2b980130022003c3ac803300621e04364863f110a1b2c42e88cd16c20edc3cf4b618eb62e1c3ac86ff0f3a1afc22d85730026004400785270b0e21f441884c10aad23363ad8b870026004400787a3076f149c2c3887d0b5a20c21afc5290041048e0098011001e35a444f875b0eb200cc0178031119a216409188a1170e14142b983b711322f9c44a87b50f021e1459f86c906e220ec31f88850d9621746b983a706be2d844f54d738bca0f825f3c0110026003c0918d7311410ede4668b8d001e004c0088755058e1eb43d7871b0e461c8438a8853012622342fd81a98bb6175c43e8c411061048e4668755024622640d48b8d0f5a1ebc39187210e6e0edc0494b8d877a2f9a0d4cb8d0eb200cc018863f110a00440078013119a21646b4889f064a0b1c17881db035221b25c6c123113200440078013119a21643aa83710f1622541bb883b077a2e2c3d687af07c21c840c78092824735fc0098011001e35a444f88cd10b20b1c3ac80330062048c3da88950352212c1978b8d0c7e1e2c44283710bbd2e3636486df111a32343e5c1db16a506a634d8d6a8247004c008800f1ad2227c4668859064a048c34d8011001e004c4668859058e1d640198031109606a41b882f103b6221431f86c90dde1e0c44a41a98022003c00988cd10b235fc091884b03520f7c1d382c7062a082c341888883530b1c3ac885b0066008c01882b10e7618fc44281db05ea08b406680c718da1d3c65087cb0091048e008800f0026233442c82c70eb200bc0168b8d110a35ac42581db05e20bd41b880cd10d2) (ReplayFast.packedGroup 6 0x253a05cc30701722e3a1d0c3e919c9003e00783a09a3b003c68e46e7801e1b9a2d1c00f0b4528ce0078a329737003c5cd4c83801e320a60dc00f183530560078c149853003c6144089801e0222609c00f1825021e00780868083003c020408b801e022a021c00f0085302e0078c0a808b003c02248c9801e2322615c00f185505b6007816c972b003c5ca4a89801e2a225c9c00f17252e860078ba097ab003c5ea4b8f801e2e3a558c00f156129fe0078a7e949b003c5264a29801e28a2552c00f1549272600789c893c7003c4f149f5801e27d2038c00f00e1271600789c49617027c5854d6982e6059c1b54d638b5a1e7a6b0c48d08f520b6007882d1499357e0b281469a37166c3c44adf84ea09724eec39b13ba0e6c3c6800f1a360cd44168aa510620e6c5ca88a109761e2c36f8a7f0dde21740b8885103f217d456f83089abb059c0a44d1b905a0e6c68d82c505861e2c0078a7f0dde2fb40b8878c9a37003c1cd816d07cd32b61928b2e995718343b2866c93771da433646eb801e1baa233c40f081a26ea1fcc9ff085a119c1fc4c938d06114a640c513094614425bdc9f911522dea5f8c209051a19420bdc0f10a2205ec08748718a2221c40874bb183b22dee0e989bc95f3075416682f495cb03cc0874a478a8a291a56ac54519812b2e34c87768e5318343948066952f1c943d64a6581e216bc58a4a158b661e8a064c37f01920be244cc4c1113127ee38087a0913316b428848918b5a1e8a446c4b90a2505e60bc817b0f452226167874e910b15cc3c0488185aa12fc3a748758b961eaa438c19f1595216e20684e88fd715cc2f3464d8aee1e12117c4bb0aee13aa019c64d0a1d00c606380b0805f1ffc0f040238946193a009c1d7195900463d18a5f0fc5003e008800f0026008c4488031114200cc017853b0a061d4c5324031804622441178885006600c434985450c7a1d443b7422f8046224411787ea8a970d142a58cc0845f00440078013006208bc01188911762216c42c486d819a21a60ed82f490b7019443683430d3235aa032c0cd13f5008e1178065005e00c40118871070a0c220c7c25f005b1c7c1518664804708bc0c788990026004400788751096008c016888489ff0dc42b9878487df1c1c5bf402d806600c401688890cf22aa2016c02d0066004c008800f0062082c579885d0c0e3202016c033006219bc33a8c9280470c94164834b00260044007867703b600b444a838b0046204417a82f102b60e0c13886e9152e2172011c3250592003c0088013112a19dc27f81db10b6008c63c862705ea0fbc2fc87b90186031c440886890c71e7c250855e89ff003c008801318c22252016c1db0cee0c94164834b10c6008c3da8d3305ea0bc41bf83b70f9a1f443f7881f07ee00b406680c3025a22343a4862907da10421fbc3b5062e06143d143b78daa31e4049c4870f0100b619281db059219dc178837f05ea0d2c3f7802d01260476052812c81271ed41928d3300460b24178837f10c61e0436a87d10fce0bd40498c6d16c1024e4348863006600bc00980110046003c45080d30a7a02a41fb88310b0e133427f402d90d20c940ed82c90cee0bc41bf837105ea1ed4699806510c6216c017802d00260044011800f0efe35dc1db8c790bea17e42fb88a1090e21743dc87bd01460c5c69183a7135e0d9c1b4849b04b206c429e809303220472446c2c910b6008c3a78d310bee1ee407580c3016121f61da80ef062d21d6019802d002200c4162869b04661d1422982ab0cc2087a3e5c59b0f1915461c187c5102508be0c788750aa208bc43e88691132004c008800f113e2254008800f00262dec42c8325075a0b4418b80e90f95220600780130022228429e8caa90fb004c008800f113e225444c83ad05a20cac43e88a11956149c68d487d9132003c0088013112a227c1958b7b10b20eb416880330062033418a887d110a1bbc63f864110a61a446af487d85ea0804016803103b621b41628ad4845f003c00880130aa222540c7822f11311fae434854b11011f6e1d68af8845f0044007801316f6216443a83ad05a208bc3ed887d0e9e00440078013111a21743f588850be6358a446c5f50bf6221450a888891030d145f847db8fb6004c008800f097212ec01088310a6216f444047db8026004400788a10a7632aa2a8c875031e154443887db111a22423edc18f0aa221c444c8ae50f6a0eb4168886310b627ac5a58a5f062e0c545e3818500fe20243da82d1075a3344032802f002600440078031060e0c2419a837110961e0c1a782031a1209122a8c89900260044007822f1aba227c3da8377075a0b44431885b00461e0c59f8cd113d62d2c52f855119aa122c3ed85829abb08bc44c83ad05a2004c008800f1aba21f6298854910fa274442a4d5d91320eb466080130022003c1a288550d2e08bc1688a311a37274443e4bf1805e00b468d422f805e00b418f8323064a21a444885491a35063e117818f077e0f042e5809287930c1c1e48308970f0fac231418f801e063c11787ad0ece21f45f885a90026004400785c11062130458287cb10d121e615e83e2845f063c017802d00260044007803110f2216416487b1074e0efc1e089e50f56018c44f876510fa04245728853043e0c5418b820b01e621b44348341045e0f4c08d4b858ea6)) (q (ReplayFast.packedGroup 6 0x168a37dc05f0df52ace02f8ab29467017c5194b9b80be2e6a60dc05f1835305602f8c149853017c6144c1380be304a00bc05f002d005602f80148033017c00c4b9580be2e52544c05f15112e4e02f8b929743017c5d04bd580be2f52558c05f156129fe02f8a7e949b017c5264a2980be28a2552c05f1549272602f89c893c7017c4f149f580be27d2027c05f009d279e02f89e680e3017c03849c580be271270cc2711a5935761b683670326357270bc4bd097e276270ac6830e3a10f43334e1380be2d1400a8019002e01143334e118be619c43124e0f80be164c2c780709b7717d46dd4cc380be00646614b8380be17542eb8b829a73017c0f98d390c7a12546ce4e0d8ea21d4c5574e0b80be171c5398063078a279c5ab852309ae040a6d0c05f1b41382614182810615381e06e833717d9331602f80191989003e02f800f0dde2e8a702ce030a3e132c26b80e69c0702cc0814bd983362f62700c1db0c5137fe3aa87590cd22fbc15582189bfb14e42804dfb80be16642ce80709bf31b1435f82a704b937de02f8017002a006441d4df58d7e1b0c30a82a504b92b2e02f86ef174628ca557c05f084a32c431c863d155e125c140807086870d0c5654df38952100423d4475803e11d412f4df180be11c4038858d026e15aa507c68b141d37be17182e110b102ee0c880ba9bdb15dc3c04deb8ce2250a6f4c69b08ad379e38089449b831a6c6e041df841608340ef4de5836217b26f1c7d70f9904762ae8557030204726f0c3c1077e23826efc2c307cd04060808086863b0eb4168831c9bbb017c0d78bd50e8502be057812c9bb7084c11a4dd984fe0d9a28bc5b70f46060c28b4dd78f461e7c2ab829909422afa600c5f51801352e312877b09d10d1602f86970a8a33042f383450686013c6a5845707f62ab26eac2d11271374e247847c9ba315c42b48167028d02ee05d81469a3b017c00a8d1c9b9f176439587aa9b9b017c00b8019002a22526e5c44708ad372602682389b83013411b4db785562d1602f8b449b5f1b2c38a8974918b19cc4624ac186622b02601c69f18051ba636786e898571d44615466b80be058c03846678cd6199a0bec4c102f904ae25d812a9b071d2c6c14bb180522ec2233c02908cd0e8e01e83a298ab00ec62a4b8d85962e3262ec88718b922a633988a888670fc42194c0f8966303a57dc5fb15f530ae3ab8c2a999b19cc6664d25807a349264ac76919291a1e3b08686982f184460b4da38c2a368a655c725195531461f58c509a931d7c6a441bb84d206ea64cc2a319312b7e0e08ade9a5302ec6944d278c1a349a641c05f002e005400c885295372a6c5a3c05f002a006400b88c894eb017c53a4b45802e320a589c38b0f192c2e1d68c2e95db033419182f294e30c8c4f64a2b8eca1d7250fc6790cc91dd633d87610ee928160e081f887230e443c8490984b61b02482c4d3143d240638a83bd0f5923f633889f891f30b2418c48f58d0a08da476c7650e3628da474c38b0f2523765bf88d98e1a27ac14a809e913b1024312477385921f62072c77314e20392436c01d01c92186164886c90370e9c3d040a183f20c0a04fc5f30ca102763138371039e0c0a04ac239046e06fc0fe405f80be3704474405f80be151c04e40858f46060c28840838dfe0e9c4f540818b021e1202fcaed120a028404a8daf12021ed4484805f11f201863418a0480bf236404a8aed120a36bc48087b5121223b40418081010a017c337868f168a1a6c47a88dd145627e431288a903a61034207889d045e2c0447885731615017e46c809515da24146d789010f6a242447684b90142027c3a287470dfe1c545a386c911fa018430b88610bd615cc02f854d160a13a4357849f103521865768905012a36bc48087b5121202843a287470d92027c6db87a907c60dc43c3409595da241458985a9013e17ac2b988ed0972236427480f30a260fa427580cb012a21843c28781091209c402e889d10420b4c6e3c8cd08252c4e58988ec8b771f1c41e85ba9b8b03c42db851093a7136c4e94db983da0c225b4c70d13d523b6476852f01392c3e23c856895db0274576809d1b7212e404f8b690bd616a4587809c9b870c1c0598b8e8807100c2234dc18a7202726dfc14506d936f62608b1697a30dfc5e882f89b771b2c3134db98a7223a26dbc083010202142bb85c111e136d61ff84289b6705142b74a2b81421b243658a2a9b6315dc4df4daf8a8a02726d6c1c90431334e1668cd28cd71d443354dab81c214026d4c4571a8611626d3c2c50e7d2a5e3b28a968a1b1d342864da592ba2dac4ab4da384b61b126cec307060605bc6ce4da1871a0e3c0384d9f85ba182c18383030c7618f40b784951b3b0a0c0384d9b8f6636663a886c09ab71d541b4836f02e609dc038451599ee143c28a870b0e92130c2628d5a9b2f013c2294c65892e05cc03844c7898e31926cac2db1a9d364e0b081489b1f363c2d08b9314fe36461c9878a8fe3157c2ab817f02a61fc26c7c78d0f120e5453f4d8d8a72179a6c5c5db17f535ee3988d7a9b130b143a34d87805600a43154d8590ce235c3ea4d8391020b4c3df4d7f80ba210c36c4d798c3634d26bac0db01c605226a9c4cd1aa62aea42ac8d9002e006400a88549ae70b246194d6b99ca0c5418b820b01e62462672c97319ae) (q (ReplayFast.packedGroup 6 0x3a2c6a94e998c2a3a4a74bc25503993a563ab879106b215ba748c68f1d213a4e15682a50d813a467398abd1d1a005c747c29f055a1d0a746c19b032615b2745c163028d3a262268500951b0b2c5464e878bf61942742c9670bf62592741c4d316ad3a064a784b9129939fe2ea856c9cfb16a41d387a29cf70f3c3a14d4f866e353a73ccd1100e139de5fe89a4997732ec4cd4e7593161c044c44e738b7e39c622685e69cdf02447314e699cd22692736c5bf0ad139ae4cd8c03131939a64d189371322301c6bb894a9ccf0c2469580e69ccb263c4cb89351a822522731c21d03992e065c0898b0bf62622730c5f50c51397e16483149cbb0b244e74a798eca29e2290c7690a41396e2c38d8c9cb3276418a4e578f6a1e8a72ac2530ea201b4729c07108e2304a0c8c19703220dba728c9970aee25fa727c06d00de0e92726c671013d2c3e26c8b0e87530ea41d589ae9c9707cc19a830a9c93082438286509c5b06c419b8e2d07ce0af454e85c90b8a38ba716c3370a6606c41cb85ef0bda017c2e485c51c5e0af41f28e2d0e8538be00b8e2e9c8f124c2f748f5858a23d26a9c4cd1aa62b142b74a6b94d61412722c071175e2ed2721c1e51bb5390629c8e369c7f0b643a74e3d8eb20c1a71dc6050cc619b433f82189c7307bc1854ab5824e2ad243ac60510e938de302867d155d38c622180449c5b38b47184e359b6e19a2719ca290f2538c60cd84b3055a38be00a801910c938b6259819b055a005a715c71d0e3e3472714c7ff0fa1384e38d87b08043006400a8017004119667098b470cb21d5c2924e25809e115a711c071084e13f26f8c6110c1e01025c7cb8f01ce01ac0fc4daf8a7a37ec2804d958876148a6aec5c31be1326636186bf039609721f7c70907dd2ed606e83048a472ed42914bff8aee15725d7c399072e01c25bacb750ad52e9e2668abb16eb15a409e847100e122d645a8c9884ef14fc5ba426184ee098251bc1e70c79269e2ce8bd48f970794181464b83da18fa0f5c9a709961f2c4bd81eb129e0eb426581eb129e192c1008c2e8c97132c3e5897b1c4607ac4a788eb116e1d4c25b8757146e1bfc16883ad07ee0c545e3874f0c9625cc55f86650bea19e44b84a37936a25ea4d3c31f0996134426780210eb60c941958329127a244c49480e1134d1f2e26584d1099e0084279c75309e61c8c39080170e570f045ff425784ae005a279c753170a1eb40cd85cb077e005a0f5c1eb0996388c4bd84d1099e00843a98b8b077a1eb43d787210b9a005a0f5c4cb099a25bc47588b710f61d5c3e5897103d625ec395837109e60e9c1ab87a114be1e8c52686ff0b6625e43c187850d92122c2be86c112ea1b4c38487ce89e7132c3e5897103d625ec395837109a2133c01088eb10f61d6c3ab84f3029a0e540b2897906de1e0c3c2825b03821b2424589750c7631fc369866f0d2225cc3de89290e022bcc57d89fb0f3e082469244f389961f2c4b881eb0e560dc42668d9509a2133c010875b146e0dbc5268149183e25e40c487850ae613cc0e781ed165e24f2279ca890eae18fc27985e8946f1d5c5d3472b899625ec26884cf004213343ad87530eae28dc3958367174f07041278c1a8e570e9c3d086ff0e560db40c98148946f132c4bd84d1099e00843ad87530eae01ac51b83a70f421e8c37f85a91bf61cac1b681610bd52e561dc80168e57096c0e3897513f61caa51bc4cb09a2133c010875b0ea61d5c1b383690392095412d8167026a05844ba80170bd612cc2d484af0f3e19b4380897283d7132c3e5897109a2133c01084cd0eb61d4c51b81eb172a01c41de836706d2095409a80170e42172c3d9472b943e25ca0f5c3bd06e2132c3e58971146e13442678021099a1d6c3a9875703d60e540b9816502d625e41b7878303821b2431f84f30bdd07ae0108a8900e21cac0f5827712ea18ec63f81cd06de19bc4b98201183e17ec5d38650946f132c26884cf004213343ad875700da01bc60d81cf038207b451b893d06e232b25cac06b049e28de1b3836d078a0522395c25b0d82368c395847a91bb0e241c3807090eb19f454d47cb89961f2c4bd84cd12de28dc268875b0eae29344bc887506e235741b6836703260e9c6c987a30b5214e42f4487591d622dc43d8aeb0f061e144ba86c90dae1b542be86c10f9a1bfc38987a10f3e25cc0c385b10ce223723e5c4cb10ea25e458987cb07262e5243aca37099613442678021099a1d6c43a87210e4636bc00b8783078a2eba43ac75b0ea61d5c43a89750d821b844f9847b09562e1243acaeb06e20db41b38193078621d400b4a378996134426780210ea608ec12a825b12ea17d451b897b1c4a25e436586b10dfe1eb43d583c50b96005a712c4cb09a2133c010824f172a2c4a51bce250eae1bfc26584d1099e00840e3875304b625d43808a3712e5389e6ba83089c4b132c26884cf0042096c4ba85f504761ac43658d8f12f136562658325127a0c7c1958913070a3652711c4cb0f6a29344bc4abf8f42297c55f4e218e2e1c6400a4e1f9c3e184c30a884a9c3f1afc36282a70e2e331270ec7570ea226ca70dce1b125a19d44c44e1b8ce219dc4974c65931e19dc49a405f80be31926adc05f1ab5367602f8d9c9b2f017c6cb4d8f80be363a6cfc05f1b3d1bae02f86ea8dcf017c37345a380be) (ReplayFast.packedGroup 6 0x5c74b8c19053a1d0a754c68f085201bc036825d01ca3aa46d9869b1cce0b6c0fc81c1108d3bbe0a185c30ad93a5e74b80169ccf0b6c1c28e669ca71c547294ea985b6123455e8da10c6a0d9c59a8357028a19ac129824f1d513bb657a89229d8f13347638d53158a023c739425d8d2e0972775c9571cda24c2774c4d30b7a15a2773c99b12663b965b589949dc716fc2f34dab8a7a36aa183c30707aa0c22770c0c10611325e64b896c9b5f037c6d74edf856a0a12736c2d106523b52646c4771cd90a461a98351052209120a0c5d7011e03943d78753191a15ac2468ac50e2a05025f0c7150f6105960b28be084bb1a3c12e48c9968e305c4644edd81ea0e8a76dc0b300813b6635f82a70d893ad64da89529d3b2d2c4aa47b392f225ac4a48a53123d14563d985150ad138860f783028a2b12b4562425d954a145412e8757099a2ab42148abd00de1afc3628df90e2e095c2e18e7084bb3ad412e844d174f06ac2f748d186ee0d4a12ecba70a2a097437f87191c421c5c00b8e2f1b9a227c46887b5176637d212ec515089a097421085ef1a223a7276bc2730e853b561d689ce9da7185412b86c084bb10a455e806f0d7e1b0c30a8ebf04b93b3630a82510d89050609b81411d9a01c2768c20b1c993b1e2b48ec70add2e9e28a87151da22e9c5564ed18a2a1c5407289b90f621eb468887430bae1d4415e86c1002e0972766cc8b010d37561648dd48a2b2a9428a4ec7832a39ca28acebb081219bc76685a91d6a16f422686830d3614544c6899b1806268228ace771d8e17bc0cf81b117021ed44ad898f1126233c4818997133a24d44bc891f0e020ccc28a8629013e1e94216842f04460ec462a8cbf02293b265a589589d8f39dc7648ec70f453b3e1d6895a9d8f0eb47634ecd9d6a39c2765c95b134225e448f82d1075a30844e84c018f6a2634600899a9d93256c4cb8c5b13393b1e4a98c0112ad3b160ed89489d77113475d4ec395763b063918ebf857a1d0a55dc5d50bae2aea75ec015028d3aee2e085e71d6b161c5564e6183b63982072c69701c90fee16d8eb487271da428d4363864a25021b0c2530d890396341836301ca0ff41fd8ebb089a0ffc26c839306c215c275bc96d161225ea1b0c3610eba379475b876a87270e4c0724ebb87860f1400c85d50e4212d275cc7690eba0b8c1708c0a9d67264c72e893081cb03942c38eb29d6f34a42914eb585c207ea741c5d11d06279c0314e838ba23a0a1abc2db06ad3ace0728eb18d1e2ab2751c1971a393a6e19489ce9d2b16340384e8b92d612e44bc4e8992d62c244bc4e4b82e205cc1844b95811e2e52674c94f01e6243a655cbaf1c950d8e3478362981f0f442f6436381ca161c1b14ba79a22383a5cac091078d2aee6e687a98032005c00a885d180221423c8c4b31a210e56584896286c7039455683630727066c74785bf00310d8e0728aad09b22af400e857102ce064c0a343598e720a12072c68f01c90d5e6d0830881cb303c1ab84cd01ca1e441c9839506b233a403840e581ca0d5c74d8c0f15762e9c7518b95074e105c75940e586ae3a6c6078abb174e3a8c26680e5172a10243d485d5135a0d8c2248a7508e232ac2268c8310a217cc7448850974f0ee46074abb86ae3a6c2668c0f01ca2e542048b0f13a62e9c55d808910a2022c037825306b21e442268e8b1d2a1b042f88e889d2b2194044808b1b9a0e9c37f869713d6330a745c3bd181d0d5e60780e5172a0e9c55e8e8d1b663a2c75883630f5212cc00c8eb31d2a1b141ab87909d6716a434b8e991d5d0d8e35f86c30eae0d8c2b74eb1855a26b40444e8b8ad215b43ab83630d89303e3478e8f172a03946078e9b078e2e540728c0f1d363a3c26689b9003200544288a75008a32ac64185f3081237d43d4844d08423a262808019002a19bc314869b1096076c47080e31cf137d6266856b1ce63a22607cabd1d1a3ac44688e8b0ad2303c2598db500de37d2468cabd11a200642b784290eae01bc6fc4eb1855a09346fa4eaf8f462192756c9d31d5215a2751c015095636ce26d8db2965b2ebc16f8b2c9a1327ec4aa82cb06ee34240d44ea1933a265c5b589349b4b25546d289249d3316fc7178019002a3a846e640e58d1e0392672cce51251219e5d78308804b00944334e7f9d02253c582890e81cb2e541d384090cde39fc2668e9b1d32354c0a28359027a1e44754856907720ef475185bf0a7600646e6850101ca2174428876118053a8e2d485bf1d4638ba755c7010f493aa656283fd0115379e6f389429d4f25244bc8773123d3a96192894a9d47373472b8cc29cd71ed47354e9f933a1c044cb4e999cfe354c0c98e73099a3a2273fc7891cfd3a460fd82849cff2e5473f8e990d2e0ef455e8e8d074e10243378e9f0b5216fc71780151b9a330c3da8e909d431ed444f4e9f957a102433789d30ad2136444a885d10a21a0c6014e99877239fa748c7a31ced39fe5ca8e8f0f122af474684490cde0f1c55e8e910812234473f4e918baa15a4745c4d909b6022a73fce7f0ade15b400c801514ea37343ab87530f522174428866d1805234600c801511a210a2739c0b51d1507a60f48284972b3a647488e731d362e5274cce731d223a6c74c80169d37066c0c98aba9d333a6474d4e9d835e01c274dc08d1d22133400d844d0a02))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac43ad8c049cef2bd44964c1996da30644f44e6f81d2044a735c9550e02255a202c08f0b861012732c6ef0b161e2228ec4d30b7a14bc28e4e618bfa193a72ec5250896147a722c1670ae1387e2b98b329c030ddc165834e9aa317fc6a84cb9841232e26eccee513353426194892498b7369462d894512862dac4914c5b98b634244c94c5b98b63baa684c3ad1a1136ce1b686b91b651aee46e8dbf0b5236cc35c8479139a0db466183a705c21aea6d9cdb30ade1d6c26c836d06d2096c1d38eae9b7f2dd42b6875b0d720db26dac38704f20d9a6cdc723055f0af41574d5f8baa276a68ac7210e85330e1718dbe98eb10dc2034c198ae6116c2b44c0584760d9a600cb650bd518b6458862d03ed2eee19b8e44976f005466140678e32019a5b2c5891d292c9e2998de495b311dc38b86be95770ee443c489f8b0e13f20dec1d1059a08140de485988e60062429cb3506da0a9412f47a98f6a3a823c8cd290a491aee42c8853113e212c1948e5c8c5b09fc1b5459189b200640a1857082831a0c072c14109260394226ca290f15039634b80e4856f1c8c3d840e58282124c072868f0852136415b858d157a15c400e844d0b22051c0c485ec8b2316440a0849301ca1a3c6da8abd0b1a01c41b08573081219bc34d82c30e861bfc744862d12ee24a44b98ed112e118b61ca8c03072116460a0849301ca1a3c55e8429056e1134224852309b215c46f28d288acf16342f28d1500e1158e494897312ea14561058e8687ff082c49343919612259a125c35705b609d4125425d81e6246a127c7210f61072e02280410a45039620b842502821644707859309260394204866f04ba0e4434d88dd07fe072c1b48367028a093c73041cb87f60b8417181cb0116399404387a887ff23741298ac503f60d7616188dd05090ade34b8aa50b7a17040a084930b1a01c42f0862d0ace170c35d83ff0ae60394204866f056e1d0c37f87910d36158c55d835d07ca2ebc1b8831f0a2a3ada55dc5c10b521e7c73b45638282124c31685670b1a01c415b8743054e158c07289cd91ba0daa3c8c4190c590ffe31683ff0282158476c85668d77105c316c1410926161c34784288acf16fc2e1801886b706c4490429b86ce0a6c1ef41cb91ba0d6c038414182820ff426c81cb0ad1145628a8c01134114563da895b1292263c7628b788397072c0a083fd09b20074072856f19b630146af816106b90f6656c891086bb16fc1f182bd003109ce49d81db124d092e6d08366839705041fe84d90ade336c09e80e506ba0b6c20a80711b420d9c1258273039600621aec14107fa13642b78cdb083204f420a869b00e2237400f81fb0f2200641adc24b1dbd072e2598742839318b43ae41418d2e072c0a08ea904ba03941ad81c901ca0974754814103960d6c28a83d91b6615bc66d808906ba1b0c3c487151d310f6624688dc86b72b143c9835b13a62dd444f889504a61ed41ec886486b72b141ad8db319b602242e08e9886b72b142b3836906d60b8c12c86bb010e273474c41cb8d362aec072825d0282072c28a868f1d520e441ad45159b46159c1ac435b86e20d6c28a8db3113e21644258ef310a114563ac856716c90d6e28a848d06b61c5459386c086b714542b385a906b60dbc593c253071201c255dc14104ba0394562869b15752b161708bb695771a3c0e5814104ba0e4407284090cde2aec2f8875906ce0da45ec86bd028a387c42c8e0110a12aee22681cb028209740728abb0e2a1afc2b389cc957716a455d848d0ace0dac1298071035e17ba55dcdb30d7e2c8c432435b85c60d6c4328b230d8114562b7835d0d890d661708bba83971a6c0e5814104ba3aa45ba825301ca0e1c1b38a6d07f60d621ecc7151b35072e12e81411d522dd4129862d0d8218d41ac814104ba3aa40e4c38716e905063c481c90d06050434783910d3610243378e651cd639da0e4c1c911d209720e4c69b02821a3c1c8825d1d52145463a8cdb0d062aec17080e5089a0f641b381c91162072c2df8e9687b32e0473485a90bde0f64593451584ba2aec1708ea901ca3bdc127838706cd050634d8abb0d1e1a0c33781410f121024761414184ba0b8475480e50a2a3bdc3a8824f1bb2050255dc6831d52097475685a918ea36cc66d808910a6217455d88650e021e7c4748e9895770974754868f1d5a31d46d98089081219bc3c48aba8283097475482e102822b142ea8c18958b0b842b48ef7158a093c7374ef78ad215ac246813d00e13bd64cd898b128a24c4779c1db195919b625784b30cd9085e10b80169d77093c0e64ea98d2e09744748ea89cc32164428884b1cc22172754c4cd0d1e113455e84db0eae097475d8ea91b461afc44f889510ca1bfc777c5e70f6a2eca754c25d0d1e1a0c266842900de0e4434d81ff089a2af45c08ea91dde3bca762cec512693bce3ad87571dc63062754c69b09b61024337885910a238044254bbb84b60dba1c8c25d01ca0b6c7548391092613ec7078da117760d5a1c8c44d07213bc616d83851a9d3ac62138356872309741c88ea9099a0394337850101c6036c758867905b610242108da100e20d9c59a824f04a6092c0a1889501161ea2758cea9099a140406d80e304ba0e4407284090cde109421082db1b4201c41b3824f04a6214444a8c0310b93aa67588ea89833) (ReplayFast.packedGroup 6 0x12e41f1839103232b844ac4033954a00cc33781910d361ea2126c3e30bc606c402780e508a10646019824d0b7e1ed42e18dcd057a16f40c883950e32377415e8e950f6a1a6c2f785471d950936552869b00661ed434789970cde24d474b839504993a5e4cb8b6b1339093649a898f0be63aba0c8caa50322158401987b50cde16342df85c316ca373434d87a917aa1c641264e9591ba0ee41f141918b160642637cc6f0e9d064634d8191006619bc3d485890d361ed464e87170e3237340d58a9d0bda14bc7654e898036039a0c8c58b0d3600cc3da81910cde1ea20c8c68f0322383e36f8a5a83231a6c1ca858d16ca3b445ea82530e2e1c641ae8dcd07f6050c1dd81ab032206726dfc8dd05190bb617684ec85830b046df4dd9858a0cd45d783de9b7f0cd41cb83de80671a6c0194295813e0a543d041e98dc607a21c6c38d03de0b6c1814db38dae33d61bc8782998b34cc3e64c638c2a2b6400b87191da530a61a08d80945f05ac2f54a2188e2368a27fc61308f22b64033859083d30e34160825303de0a12019c033113e00cc27f81e90e6a1b8476485a9193913fe019889f03d21b8c5ea86e1144204f45b284ff05b636846d94a218b5204f45b28c0102d636fa0f4c03303d2227e499866f1bb11cee30a82e118510c362de852f1d120c342f6871903562eda35dc70b085e193a0f4c0330d1e26344ca85f303d224ca1c8c3b907762eda186c717087628ba0f4c1e90b8616fc5db87191d7d07a61ca8eae82d309440f44033872200cc18686e317aa383c0b444ff827a1aea0b4c5390bde05a4681430d8066050444f405b861a1d3a019c39100b600cc552899709fe1b2439d87350f461e0c6ee8ac689ff13fc2e185bf0f3e320c37f8ebe80672a940194649802a3312019c05b0d1e0e440198963072a1e7c3d186ff193a16f44b884b91d2a1924287403380b60e4401989270be60e543cf86ff193a1e8c2de8e951251206e2c08cf48067016c1c8839500660c7c199881b0b8616fc3cf87a30dfe0e9c768858d035e17bc1f28547057a215240dc39518c500ce1c883950be6016c3378a21104a3ab474b85bd0b8616fc019879f15161e8c40d86ff12d6024c6668ed1029a1ef41da89ae9da32f5473c4ec38e323ace15e83b91bba0f8a40dc5f3104a1e7c54587a30dfe0e9c74a8021057a37741f1897910362ebc49e4033812e026c47388eb045612e4019879e9d2f0e441ca805b18c73a5c3cf48899b420b6c146c36906ce04f4444405b954a0e4402d8c63132d0a2e14689eb05160a541134c638b5213fe1ca8c9d0dfe1ce438b871913d6320c1d381ab07c6126627f85ea872b1b840a0849880b7016c1c88eb3126a249c46d85f30b5219bc2a680e50932327463186ff04c60e544f54eb380b617cc2d4839101ca1264757c66f15ee3272756c2090e1a027a754c48b0c493a5e37f8c9d98c631de3718d1098c701c40d78c009113094c03844998dc211c42c4849881271b540498e10904b00f401d8652903717cc4098ccd1442076c04086290f7a1f343e8840d104a206c63488890f7d0e562f9881311b228843ce8187013e193c01d84a307291c1e46f832f16b90e5663b87e280b71a3c1c88989125a2a944c7866f193a318c2ff85fd0e9215341ca870700b5318e3868bea8e0f129c63143958b52061c2db87a112e21bfc383405b92c622fc47988830b521f8c3ee8395103e1efc02d841309da031474c8916993b1534337888311e622fc4b18c9d0f421c3452f85a91d2e0e541318b65180239c40d78bd500e211c424c4e978f421bfc2d4870712e10e564b188bf11e6220c63b857f072a34962448780993b1e740c38cf10ca2193c10484a31a4a1f8c40e8c9d074610b43a780a716023a5c276408186fe0202631c4a304161952383c52f1d12179c3718b6487231a3c3378b810e0e262c1c88c631643039444fc4cd0a72227a072c66f08122c840724c6393262e045528c62940b09d45024c6392ce267447d88c70f461e7c3868c6312ea3a5658a830f15f9318e2de8c6287231c1c4c9868f13162e04552899d126219bc1c885a91cb50e464b3881311b233342d4888b118e23ec2a6839114be31dc631897498ef16dc4d78c430f79318e74a852f0d9222142f3439192ce333446388fb0f3a0e446318c438b0218643c2481b8016081421886529027103c36a86248723259c44588c711f61e743278c631a5e103c2bf83908e0f206c347866f18ee24bc4c48ea91d5a221c46188f705ce36ec6018b6d15d60764243815f0f8a204c3cf87a30e0e310c1c04ea9931219bc2a68ea91d5b2a944cb4ea98b52221c46188f71b76300c5b68aeb04da15cc243815f00ba1f344198b8713d20fbc2db8c5b12e52e1e24f8b8698ef19bc3808ea91d5a1e7c63b88db10d624d46dd8c0316da2bac57d88d913f609b4243815f1a5d3ab63808ed09d531a3c496866f16d53a660d88a9c9d2f15fc2094c5b8a5e179a40dcaa50d1e206c4cb898f126a3a7c768481b8d1e19bc40d8c5a882320842084e958a9a142474486ff18c53a2629785bd1a222d942f34c638f3e193c4f584a3030e1f8a62dc931128a0cbc4c58b811aee1b5c4c9888b118e23ec77a8eb306fe2bd41da870b18c5206e62d881b125e250c4c48c0583b636ea40dcb810e021e7c40d85a91cee2bac3658c1906e2)) (q (ReplayFast.packedGroup 6 0x1f661d48c491ace1fac6ea8b83128624641d687d897070ea46248d670fd62e0c25c8dd51ce2282c4a24e7189720ea462483ad0fb2357e505891a970724ec2e8877312211fae4b6894b124215143f58ac890531d7c4148d5f170539a64df89389cc73a0450589569cbb282c4cf4e5b8a92396a11ac239046a0aec10f4e5b868e1dda71fc6f30c71382676c8adf0d89359e3af8d669893152462440e7816a058c0734d9b8ce636ea4ebc2c70e9a275c1824d098ce62daa682c4970e8d02de1408e09016e0c0a4e4c78f13922a1a05bc0b701cd313e154821e980725b4627897a96270ab41e34b0f9d6a264257fc4cd0b0e14ec27e4a359db622e2517c01516250ea634b83a890f7341449447a9803a040a2e8c3ad129916166f3894a8ac739d44c8446984f609fc1f143a980660ea438a8b850f561d443d487b10b0a28bc749844996ca26e21d4caa5146a00cc224869b0ba219bc3478b81075225544b28aff12e50ea62348b810752255c587897487532e04684894f125221ec47588b712be25c4168874f1102300c6dd83ed0ac621640e987bb0e060ea2684cb811b3621cc4718925129a3a04684820b1d32243c079874f11022c5428982d31c920c6c0c383a29b372e04587c2d1118234143a7446992b625e44cb899d126a17ec46044498cde26544cd89a10bf61a6c4998e3f0d1e26343658b29128e2bdc0198ad9099a2c3c4328bb708d2112422584a91b36140a722c321128d38fe01985d112ee26544ac896909723132716c327063137d60fa863e9b3739cc2b84d91895a11f2672c58b170a2e6a56bc4871d5115b64a085f3128504de09b856c946b161c51a8e710bd6062456b4cc3866a07941854b83877e0f046e64b2d92d62bfc4bc4ad7899a161c56b4ad98e460efc3d849e38c0e2b624dcc56b0bd606240b08ebc87ff25341ff8c2e90b3339419489288f5311dc6618e45137111a65db80331abe1d4466187550e422e0c25a87a910b211a43a186fd13c60a047318b2d0115330e5ea8ad891830ca410582d1118132762e08e5a9627005c00c8850918b2c4c4e486f71b2117462e888c4990b1b3c45443118ca60c443a748c589a61d9c4628e5d1abe1ebc3918ea298c706bc2f54b7b86820f92587c593099a15ac09b8df5161d2c861bb8c7a961f133456bc56b1ce614121fdc3fb0bd528be38a85c10f561d0c3a888d494431d5418249d3877e366a462c5d100c521961e085d70f6120de3a688c48bc703f4020458597aa1b8c2c68c0107f705842b543f999b2354a1aec2a3038e087a16cc05d106e1612126c32515ad078e12d81cc81cb16242f34033954a1a6c01989a501ca1a3c4d1893703c625744c889990be619bc2de85bf0b8638bc1268b2112f626644698897120e15344b68c970be61d3c66688131c220b641fc840d0f0e0dec5bd41e380661a3c4d280e50b7e170c71782bd049a24dc4c8899903c62ca44a5424d857a1b2460387190e85078e2df85c31c5e0ee44c889990be619bc1c2835d049903965528e5b01ca00cc0f1895d134a1a3c2a6869b07f513fe195892087f725b44c889990be6234c44b89070cde24dc2f581b10bce2484297897b192e1d3c4098ccd05ae0fe475b8b01081a032c1ad87cc87f317cc3a782d705b2204c2c087cd105632743dc8c0307f10d6e6348e3f0f71039634d803303c625743478991133217cc337835b0362179402780e508a20d762158b3686b717b42978c9715c1078e72d8033134a1a3c0f183fb180e178c01989a50d1e078c1fd8c0706ba0d2c34d803312da1a3c4c889990be6268c33789370bd6067c0d885e7124214bc199897b192e352c66684ff09ce2b920f1c033134a1a3c2c48b6503c6301c1ad85e392961a6c4c88999165224da1adc033134a1a3c2c48b6503c6301c2c3896d0586098c46e857306961a6c34780331322268c49b84ff063e0ccc1ad83e689ff24dc17389990be6225c483866f01ca204c31387871a5a055c0ad861912f638b42978921009e04542288223085629ea1aec0330d1e26444cc85f3145e178c1ae83fb93a6318c58788dd10ca1b84510435d8d3639a20f1c3870dc6094c27f8cc306ba321443281e307f60db22f1c5e3070e2d922f1c0330bc528be72d838505ce0d2c01989a50d1e26444cc85f3112e241c337896d145e318c603899f1026189c5b68aeb04da16046964a2f80660e142f1c68f0ae626942f18a2e993b1034270874f05b20b5c3dc4c8b85c23aea642c565028a3b344324c6393a62c3c432825b05c22b141b68193027a2f546314a2f980e1e022f1c58d16ca2f542f1825309fe1c5c38c8cc31c5e21940a1889f85c20db22f1c25309fe322c6618864872328bc53f430d83363212152c2a506d100ce3478033131a0e4418689950d36227c34d89330b8616fc5db82bd072a1c645d78743128e1b24594430d872200cc347898d132a17cc337869b1dce396c4b4839511ba2ebc64e8959128e1cd4165830d15fa25da1c8c0330722178c2e185bf176e161c337869b0a7217bc7738cd7857a1c646ee45e39cb60e4601983910bc51ea639c82bd05862edc03884690969178e34d889e872300cc4ca8395072216fc2e18bb7057a1c646ee869b07ce0f8c74a8933063e0e9c66b8958872300cc4b4868f131a26542f98395193a1cd439c87170e320c345db89770356) (ReplayFast.packedGroup 6 0xbbc39882b7193a24143a989e707b2064c0d583c10891159e0d583c10b822312224c4b90b82282c6ea89b90bda16245d7856683270bbc3988955056e0b441ec84b9193a17040c983a9120a1d4c3a88b830fb23aec22447d98ef2250c7868aed1d3224621ecc2b705de32740c98731120a1d4c4f388650dfe06ac1e0894d1d0a25941ec831f06520f94162892687b30b4445988e710ee05dc4608a0b124e130c26282c516f60f9448887d907b20cd4691820d13b224ec1d187bf177a308c4e4849f0d5d279e2e08019002e051a482c90509721cac6fb8c4d190527863958020920b1cac73142ef856e17041e282ef09a61d9c539890500c50bbe1e282b70b820bbc202885c85df0adc2e084050e620f1464e8c830042398c00a801709720ef41778eb5027a278475f88e093c30e14733827506cd272636886d30fa1217600c8015002e21720c9c2b70b82064c269876714e6018c78989059d9a279c2568e83120a15c42998d288baf1c8460087b08327064c2eb895b193a1cc44ce89970bf62cb2462c2c507c626e402f87468baf064c15b85c1078a3734202c721077a1ec21e2c5c1078a050c2eb8d5b0ea616242b54193856e1704672858b17361ebc0c989e7080a241477484ad1a3910160c98b9b056e32744628a571cca27247908e62832717045cd87af0b16064c74689e108091cc62e08a2c856f170439882b707521c8c3d8829f0e891cc63b287310f550ade2e082b697371d4c2e0858b1735374e2fd8c3696f7069c5bd4dd1877a293a4f2c9e51d25051e00a8dd31ba200540a3847c9e5b1bcc3a04c458c0a3112789c4d3032e064c78989049d9b00547664b6f8eca2dba0e3c1c704313cae6e08d67037e087a794c5f51e4d3c8e3e887cd0f7e3c8c07a8d2284eb09d412f4f2785922bf2792c03d0072223445b4f2396fe1ee407a8c809e43008400a8019002e37dc51788e109723c7442e4f1f93ea07c4038467b8cf618147754f19968a3c6274bc4b90e9e17fc6718e97162921263df8848874b0f7c1f288dd175e0a0c0b583a49e3b17d461b4f078d163c1a78dc2c30e7d3c4e78985709e331c6c78bc6830ccd2d7646f8b5d11b529f64c78a7d132d28de34a8a369e2b0c94195890c9c7f19f43028e3e9e2712a42008dd282430d04090414780da11b404381469e1b3c344aa4f11933a17d44c744078872101a515c5f114562e02396c3bf0e5a1ec2683c8290e9d0f0e29e8d06856f0f0c15b484f909e1c42787c33b1a713c364a18377132d3c2e4c789491aee24d2784c99b131a1b2c4d04f07842a199a4f2c71b13c938b600a8019007d29e616880f3041638b22eac5d514f128363498a0c9dcf3b9c2008eea971f2e3c45c433f867e1a1a782c08d010e0b8c75a4ab99572005a781c4af0966198a75aceb506dd3c06150829d0cc93bfe4a089710ee6245a77ec97b12961dcc49043d987b2257a77dca471d253be612986e30d813bde33087409deb3bac53a89e70cc9010e02180450cd13b3600c80171d993bce16489409c6b38d44644def887237ba775c6691b6e198a773c4ad0952198a6dfcee71b7d396e34c8e5a9dcf01bc2c48b749d272c9429ac5350a8a33042a5869706723a4c2df8345181e3b9a739c545068631247394ee78a8a1a4c3b787550ea20d0c07288dd1ab60d9c09e88b100e236d46254ee58bf61ac2600c5bf0e8a0b0c1e98c009dbf2eac5444e95850207f26adc7531ab615aa15ac2b51d291b9e30382530dce1b12576c2c915d93b765b28b749db3076c6374ed39116231c47d87ce9da3220c45f88f30f9d3b3602280410a490a96152836c9d971b2c4a242bb857608da764c0cd0229374e2b88dd30ad53b1e2a589169d7f0b245054ebd85aa1efa5d1c6f11745078e30382db03da078a75dc06b03ea27d275bc63f028218ea75acd3d04bd39862168e608baf175c757c3c50f5d3a5e07b8edc8a6b3a5c29a4cdf8c0e337a598c5a90ba21e8a4ebc74f1662275a756c2bd0dba1c6439f4c9f8dba327a754c5450d2635266a4876e9d2f16fc2a586971d2715141a18e73809e36a26a4cd490eed298634b8a609ce31d7c6be4e63802a006400b88a09c0f033c27540938f6a024a32cc7690cb12b2e3478aca801f1a3c0074dcf8732381a5ffc4bb17fd00c61678030950f1d9c6e7478f8f1e2e4c54346f994361be45144e59862e03dc07a8e58918319d44604b9f9b0e2e7a1c8c05f0721202e04d880a85370ee414d485385b6214a2b3c5890acd196668e86589c171d9c7054e0780d6381a46cc67111b134ee16d8d3a849701bc1254e4989f63b1a6ffc5fb1c9137be00f8dfe806312fc01841bd8bfe06f26e4c6f71a21234616588d093671da44d94a1f8c0a287a507c769141d334e1978cd2982b185460a4ce58b8233925c3c481170d11d604884749af71d946bd4d9f85b637ba6c9c1891b2535861fe8d6080bf0a0c02f4d678682372264dc6e519352f16382820f1d0d2efe052829097072e043a74535954a14d23eccbbf12bd14d63ec876307521dbc29a87d895e31fac0f982348fb30ea43ec89e386722f12414c4c515e11fae0f68d9e8fb30d141d48c490fb2256c4bc8949123e0c8c0798829188e26923ecc3a9189237543f587d912be253c49e891306ee2bb23f5cc490c0e1b744f186390a8a350c6c48e248fb337543ec8e6312a9))) (q (q (ReplayFast.packedGroup 6 0x5c168883b059223841638193046e0e1471345c18aee08bc40984e9081a188c2e08786915b006400b8015029621445ad8bb70466192445688e1065e0b240ed8b2905e21b241b8878a915b006400b801513b91c3e10583290cea19443a58319062a060c2fe865519e203cc07a83a30f7233f465c414b846619245ad8bb70cea0054194870f03262f2c47088ad0e9608dc57a814b029235d437f83bd0f5a16743a98cb2915b2f2c470819311e234745ad8bb704661924194870f147a00842608a4b1416217436e871511592f2e0c988f116b62edc11986491a3a0ca43878a3d004213041648a0b0e9e21742f88bc18dba2d3a387cb5b176e005c00c801511421be46e6819311e215dc25d82330c9219d427484090e1e2384525874b046e2bd4092814b0dfe344c1de8bca949708cc324820b0326006400a8a0b0e9e0c5442e85f1074e1b7438a863f0d82292c56f470f802e006400a88a1032623c411780c10aee12ec01f8d1d137e1c3c42a438f8032005c00a88e11b3e3ad40a4806b071e2f025ffcb5b13d62eda11bc019002e005416482d111c228fc41d42338d360b145a2801700320054022803f046e08cc19a84530e8e18dc74a4b5b802e006400a8045007e2cb62a2869708ad23d66248cd910970ce43bb47e1802e006400a80451a3a00840f58b2d185614840e584fd1816320c2d484270eaa1d9c7178b4b177220ec42e88dd0f3e1e8c37f83a71df219ac1b447018cfa199a2dac019002a005c3ca876d0ed61bfc0228b450cce19e45174207802a006400b87b5112a1c046c7878f0dd62a9437c88a11076238442e88f110a212ec78e41b98a5e148a018c0210032005c00a80310b6a1e7c3d287b5075a22546c7883a806300841d4885d05921adc1928015002e006440c8803006a00c418c831501ea0ecc4d787bb0c061d3c25c850b11421c043cf403180420ea442e82c90d6e1e543b6876b064a1d5400a801700322064401803503721d243018207135e1eec07a824d188e0e9c41d8eb5024a02c401880c10186228442a87010f3e16b4418853d1a051c0600c8017002a1ed45268894840f005c7168019168a005410383b310961dcc42a834111e906e635b874f098206e44d783b31a46142c3d246b7898618043a741b98fc21d3c35b84c503721eea146c76919060e141b387510032005437f870110ba292c72a828c949726dc1c281491b2601b40b18a4b08f60d5c5ad8a04975b14bc21f852282e705cc2d34b9b892617aa020c0ff01fa2ae402045198ed214640cc8eea971f013c22c4b85992a29dc07f8e2a96f71d3419882f296a31d543a883351a71286e1cd8a1a965b07ac28048438cee36ea1c6c335071907f64778193120d034625d864d0f0213a4138815b09121f343e2805d0fd220844218b2d01a20bac0fe827f0e9d2cb600480a71b8d07f62748489192207f43dc4adb801202945ff8d13093e1192555c53b1a0502ce45c80b3171d295e28282fd0eb9278664b8193022f278408b895e945b30bc674831a9427301c4d249e792fa2614365898093cb2f944b749e1822e2eb24decf01155526e63408761142519ee3b08c450e3a19ea1b2c38f06c924162e385e691ab16f460f47d98f021e1424281511c3111567108070882b1a0462442bf8dde2d3a15dc5c51b2909fe6b686010db107f669882cd0db2065e301874e82df10e420c8452823701341a082bb058a23d46b38b45034e046c13f83e68237013407d82c5068223d46b3821303fa069c0388b7b07ce065c0b7811a83fb01b403781fd08462a2477b845285730b146e040fb8a8e03ea11ac3411e5503ee07d804d153d08462ec8b5681f71a6c07d4119832600ca08bc4bb097225ba07dc0fb0232013408b808f01fe084400f8dca842304641a08117034e2fa407d804d032e08d41808a4a822f1f6407d81190682013406a80dd022e084476d82b908aa10dc084421183ca084400b81090876115a15ccedb082a2ebc03882bf057103ee08c8341009a1a2c15d80fb1a3a10f446a40fb8d160d040268e43023203ec043843908ad0aee10a82ba823304643ec43dd887a114a15cc2b9043e08da15cc091011a0ae411b8a7507b923560268456918b2ebc71c80708fb306c43ec4865803a04223ecc3410a8e2fa21e3c197078d1cc619882cf01860bd2349cdbb03aa1ba42fa8b6d15d62b5c174837f0e9e1f4426385828baf18145a845d5896617b22e0c0a702b626f22b3c6930a7e3832202c4bb130d0fee2158ada87b3090c35a43a9876a03dc1264193993a17044f281930b822dbc38a87ab170a1d441ec83a9078a2d941fd8e5287b31c542e082ee878b1b8c46a873e85df3be476e42b784fa0a0c1f1425d83ea18ea0c9c5c10326175439087b104ba0ea4600425d8b8210140c9c193056e17045db825d1e2629ca12ec193056e2edc1e2895905a232744cd896912ee12e43988a0b1329064e17785c1032617541d485d683270adc2e0819309a61d9c5398f131d99064e17782b7032625d442e83c10356097418f832907ca0b14498425d90ba255c395876513260b442e083d91262082c18c8e9904b90f6642e872b0ea606ac1e08c9d12ce170416287c316f6251448d8ac90ae626e20c9c2ef056e170439883a9032600844b989e10bf621943a986ff07b224a4224c67515e90f662b380208327) (ReplayFast.packedGroup 6 0x1d4c3aa87690042358c6df8830806b00cc641860d046619245ad8bb7028e0cbc01f8dcd002e006400a80451032200c01a8b450dfe199c46489bb0cde00841d482c9178e072c14683b71a66076c5e882f50f7a1f343e88cbf135e1f9c6b684a518de308c069428d8dfe00cc641860d002e006400a804511922d6c5db8b45137616d20e5cb5b176e08cc324832f05922f1c01083a90032005c00a8819100600d43ce84a7049a26bc07a850b0e9e32842da4147814600cc6418017003200540a387a10f461bfc2d486590042224441881cb10ba0a346938b46851b1d443a982ee839700fc6e681470f4600cc64187a10dfe16a432c80210b6e005c00c8015008a2d14333866f01460d2c1198649103200d41f788110cf221445758b6d1b76057c0ec8380828f028c47083850032367c01f8dcd0066320c00b8015074e051c37f879f0b520a343a887530ed2196c1b380211ac620c41c7885d04be3aec0e5438f84a63b72146c03f1b9a051c37f879f0b520e9c051803319061c4c37f8015002e00640198c830466011414686831add0a3642e80331906006400b80150eae18141c781cb983221420a3c01511c2005c00c83a701460e146cf834b007e37340198c83008a20644018b450cce19bc0a38b471c7617c4693860d10a20d9c12f8aeb16da098c0af8ad71a59051e0198c83002e006447083a701460e146cf8769136e0d9c010814704be2f3476b41478066320c00b8019002a01145a286671b3e2384129814711e2052444c806d01e62eec42a4147872a2222051c019002e005441d83ad0032005400b883b16b62edc0198c83046619240228819006a1e843d186ff0b52196401085ad0b6e20c405188c90ea6051c34f832905a22f1c55f40a38066320c00c80170eae18340a3403f8032005c00a803f014626d441d40a38146383c42e414b85ea0bc40ad82710aa1028e01f80150032005c3d083ad10760e2c05186f9145d028e119864916b62edc00a8019002e277447085f518c235da01fc0150032005c0198c83008a2d1437f8f168067028c00b8019002a00cc44a803f1c1e20ea051cb5b176e08cc3248675029638bc5b5885c807f2d6c5db82330c9219d400a8019002e00cc44a89dd11c20cbc165803f10ba17ec61b882d154a228425d88f0807f168c37d88a110a217cc76c4033829638bc119864916b62edc00c8017002a00cc736883a8067072c00b8019002a00cc4508b5b176e08cc3248675029638bc3da8819100600d40518bff0f46297c386832904163a6c18d803f0e960b541698d83062206141f483a30f8e13a441e85770b71028e0a58e2f16b62edc3da851d0f3e1c3400b8019002a00cc45088191006028c58a830f1d2d028e5ad8bb7029638bc3da82330c9219d428e8a8b0f3e006400b801504160ca45dc885d0dfe0d2c0e588270066228401080a30ca60a3425e8430851b2d6c5db82330c9219d40a58e2f0f6a005c00c80151142220410586530f3e1c3454580451032200c01a8d1d0e9e360c1f887f10519028e4508803006a17c43a4874b0bfe17f477c83190f7e028c11784eb106215cc26985bd16e914760e580170032005401988a116b62edc11986490cea052c71787b51032200c01a879d030e33c428e832904162bd438786510e9617f43e383190f7e20f4051822f0b7114760a583b31c5d072e5ad8bb7029638bc3da8017003200540228819006a34740e58bff0f46297c38687dd0b6e16cc010828d8a3a20c20e5c14b1c5e08cc3248b5b176e19d400c8017002a206401a820b07660ed432887dc80672d6c5db82330c9219d40a58e2f0f6a006400b80151032200c01a832904161944019874b05920b4416a82d315ea238441d870d1de221540e587bf0fba0ed4077831a8397006400a801700660b4441d82c911c22d6c5db82330c92082c33a814b1c5e1ed43a5865315ea0b1c0228d1d085a00845038529051a39f40e5403396b62edc11986490cea052c71787b50416194419480330032005c00a8819100600d43a78e9b07ee0c642f985ff0bfa0ecc1d68a2f1076188c3ee87bf01d614b442a8ef111c11946545870b09461952296c021046619245ad8bb7029638bc00c8015002e3a6c1d6883b074e082c1948319008a347407580a310aa0bcc522852d06e21d543f081cb06d2059c46a462387ee354465487dc8b831d2c16682cf0f7e31543ee870d0ca100ce5ad8bb70466192433a87490b8200cc1f98ae68b831d34119864916b62edc0568329158500ce01987550ea22d6c5db814b1c5e1ed411986490b8221743a686430032005c00a8819100600d4311879f15161e8c37f870d074e1dac19483f716961f7441d87bf17420a3411d81bd11c1188e5ad8bb7046619240a58e2f007f1d343a4867515ea1e7474d40338c86052c5ad8015002e00643118021098220c40198045007e14e422b4623802e006400a80451a3a281a2e0c14b1c5e08cc3248b5b176e08de33a8b6a8297347400c8017002a064c478814b098212ec0108a3d1141052e00c8017002a2d6c5db814b10a217cc4568dcd0e9e1e541198649100600d411b8d9b106a17cc33a832904162bd416a82d317e229ec25283e910921c4211bc019002e00545ad8bb7029621442f9819311e222b46e6874f0466192466686751032200c01a81cf03a617044508019002a)) (q (ReplayFast.packedGroup 6 0x1cf2416c3c11c25065e2e285c90c46005415e873e81ff0b4c0cb40d18aee034207ec7691352148428d80ff01fa20b24d4c7690eae26a426a4041888611143b480409ab3188c3a04d519a3a262c36b8ed29a3b1b4c3658ed099fb347467e8a449a930f2c3a14d398d961b5c47d87cf132502162db80849a4f25d436589709a4b259c36589629a3b24d467eccfd0652345e2a58f089a0b3b2c4a04cfd99fa24d4193891e99fb29141938ce992361b2c48b4ce5975e0f841ef81af19b70b0c0384cbf93ba1ec265cc2d1187d32ce341873c994f239431c4ae783562b9a650cde5193b3b044ee402395161c2c011417982f2068264bc67f0231325619282c907ed18760d8814686bf18741af4b73960213a46488d58967b2fe40434a0d948e152c5928a0d1d2625445b98e7e941b2cf42b38a0c98c318240434b3d98c22ffc492853f12aa254c59e8cc10ea60ce4534893898c33a4c4a8854b129a243c64184bb18c239a2641c33915a931862bb803f12b52b6e0ea8aaf1a6101f625d85590aae2b6c096807d08c92dce34b8b250a8a253c5b985ad12b908ce162869b0f6e1d1c36f86ef0dee29fc5588c63035e12cc18683e3055a08ca62fc5c901fe2eb262bc58118ab032c2754c4b8afe349458447cf812623643e740d181a208ba605c2cf018e0bd2557c7490e9a31ba13fc529155d000e001827e946b1d2c6a84551944628d2268c13f1e09133e16e8c0a86cb1c4c2a8414985b60d9206dc4cf0291021e06d8086827304e404341338266021a09fc13f010d035e06b808681ab03540434145828a021a0a4c4d1010d02d605a8086803b00740a44105803a041200dc01b0291040e00d81028213006c0844c45925615dc4934c2b81be16742128506983f16bc07bc0f7162905ae0b58161113d30662bb8ac8981707b40e64c079ca2259246acb6511a904ee09d808698031fac06c830485c712e452e42e185c20b8a15dc52f05752cae3a4878109c21892534c2c90be60c843398b2a87f30ef41f040fd81fa37c21a3c19b1de90cf634c8a690a761ddc5348347067a0fe45554bff8a7e0d0a1fccaff0b0e0fe2534ca691d250b7e16e82de9797110c5f74bb786da0a9412f4ba385520872031c5c700c52e862ec872100c5283e1098a0e85bf0b7c7188d6e970f158c73b45e58bca0e725bac20518bd2dbe4bf84bb12c92d7e4be84bb12c52d1e49584bb124d17462e8896c968b023c0468732963b24941658922807f113453f803f154d02fe05f808695e3329c4a04ae787820f8a202c40512d900fe22686f7007e1b7c558477186d20a94248459f875a3aaa226c7890b3e11321eac3d51a0900fe34686ef15ce00fc3a8877107aa1e2a01fc6ef0d1a00fa018c0310f112b9e3778b1c853b0aac14e873e9003127c1218809100201fc2d98b8695871a3c5d14aa5892e0a045ea8a890df929c60d88a4b13ba2a72525c2bd077e0f9250dc39b0f16286c6e78a7e948b24c4365892c946f107c31f48b5892e017c45a439d97260e746ef4a2f83620cdc1cd8a8507ce373c1618a7f172628ba519c1b10a8e17ba517c39b0f25288e16e82df010d036606c808693bb172c4ee4a078c0e1b7462549dd8b9a0052171c2e3010d24062578199002923c629d8d4891c31c5c38c801491ab357466d48c98a7214bc4f0472785b60db226bc72716bd135626b84d5010d176e2ed8014916b0da46da816700e122b61648a7091431814554863b092a367244fc25b113d225638683af0f4122262fe8c5680670f041df803290ab134426780870eae109451b48518872212620b844e8a330e4c2e285210a320e4a41ecdfb1c4520ee07188318b3a1402416cf031dd5022633f808881731d6c05c48199c62111400a8385077604fc59a47e19b0e220a26dc755060513661dd836689230eec00a440789b6136404340898c0a34e2021c0430116125424b8407066a022422ac21303ca1a14511440781b613442824089880e021e0438088880f010c04584950922183c2678406831b1fdc0d0408b866a309c5d7845480871d643aa82dd05be1a1402184170d0a1d5416f82dd0eb2010c3ad87e1149a1a14162875505be0b743ac80430eb60cd45d78407031a3b9a044c08b011200520c6c3e7031a0e92401c5ad16951f8624884068df71c4c37087408cdb1b8439e465b8e261eda32cc8dd07760f8a324c1b10a8e0482311c71f0e3a00522dcc92304162e422dac60d0e3a1d945b78901095619b445a89ee8b47183468b45518c1a304a296c2d1129d147629c8cb08a171c6c53b43e98b8e1ec21d4c547009a37a21cac1bf04310e3e19d804d0d2a07cc78787eb15e22aa43aa82df0832010a177c6a70aad081e01c803b11f1072e3cf82990f45051e1a08a48808b1a54541403f8f1218e4018c4931465006624a84fc802f13f428084950cd500560108e2f002e006400a804500663c64641402196b62edc1038b5b176e00fc6e682330c92051c010885d03960a3451780310066320c30280170032005402286791c690a3633b8c04806300cc6418b5b176e1da401841cb804221740a3803f1b9a00cc64182330c92005c00c8015008a2d1437f86670cde19e4602885081471b4c1be8782806b15fc3688780804300cc641860d00421c4c5a34021807e373401a879f0b522ffc1d380a30066320c00c8017002a) (q (ReplayFast.packedGroup 6 0x1fe61bb82cb0ff2138c567c32505e51fe63fc88db05960ddc2bb81fd0f6a06a4364876d11de1d3c56780c705ee073c30d88f3192e2c0c3204acf85961d3c0fe87b5035201d40398051159e1fcc402812f03762342567c2cb0e9e014c1bb87ff100e0c945bc48078c3634323fcc57703fa1ed40d4807500e601441bb82cb065e0eb41798e01151a031c271812f0e9e1fd440381ba86e72cfc27487b5097607f20d0c4250a72140c28387570ae62d0431f4079865a0ddc6908acf06e632bc3fc807900720cb40d081129b07122424387869adf15f43c24d51857a06c46c083e500be3a3a69cc06f00d6169a608c419182134d65ff884a9a4f2fdc0434d258cea24da68bc67916ca0b0c37987469a0b212c49b832f134533061978c910cee076c6998781155e33045b04cfd8cfa0462674c5f905af0b5c3a74cc18e9a0b346ab84e899371f143e887f50f7e0fac08e415782ae056c08a40d781ae140a40ec01f0c2a207257dc6d115f531864c0857712cd30b6211845893632b7c0488d608dcb181c64d86e51c1218e46b084230832024456f881c91e337bc511484b8d2e15144258c491296248449b869711e23aa44b680651321207636086c5095a11ea3b7c545148e1dbc3b18da881e303c407689b08cc720742094445810e0c1210bc75709aa198c3328445042d2f261bb8aec977f1c4c36049d593aa0a942b5856f095600524eac14313a92ede1be8cf31a692d6e0698007177d29863058c6089af080426b463d8c7a1904305860915121bcc1c48139176d29162be87d0947337ec2f34a138e4627724f3c2ad1d45278e0d5801493af250c4b28b8d12312126190832712191dde48a80cd12c116be29d87768a2313042d780f10a2114fe21b8848894312c4399414182822bfa1a2c4a11a0a1de40728f09068a278c2a5853f164a33a41a18d27148a33f42efc0f3041623e2250c3450ef203947848339867214fc66043458ef203947848345067234942ad8e9313ce12ec2bb85df1702275a1a2c77901ca3c241a28a131a0a34942ad8e9313ce15dc5ad8d271592152c67443458f2a1de40728f0909421a743bc80e51e12156c364804f0d2e29842a283450e7a30b439945db8ef2039478485a9068a1de40728f0913c6156c5c08d6f0a760d0c5228d8b05921d3c25b8a6889431de40728d1689332ee44c543f58bb2176a072c6c901ca3274364855b0bbe1de456884a1009e03942d4876d14261e7c37f87430e7a344415e811913ce0fd46928dfb0a7217bc5d381af002a01c42578bf481cb1de45e4819313ce128467485df13c6156c5c08a391b3e1b246c18ad1148a33f424c82b105862b4c692864d0aee12ec07289bf0e9e082c168822b012e386224ccad91a2a00540d5849915cd2b461628ad09793278c2ad8b810d921dec5228e1b17922bdc6884bc98ef6156c70d85df0ef22e0450989e3004629142508ce90eda1b245698d2501ca2f246a8879f07ea34e26a8c76d0d92061c2d987a11a73279c37f81190e792bee3698bb913f634bc57d4bc98ab62e044f188251472367c6a88d391bfe262a072cad31a4a1de40a680710196315c25c822f1a4e279c29780e495a737ec6c64a9d8afa2f224f1c55b1b251dee1628ad289433a643648c9d0d9206c42d484a11a4a14f42ef877914261e7c37f85ef0e7f34446fd44a19d3216a436487790e7e279c2a38ca114260fd625d85770bbe367c3cf87a30396344c2ab817f09420fd46a8473f8b521db42ef855b0d921de40c981190b8616fc5098015057a2c8c39f45df8ef2177c78487b514262a7415e89dd0586278c682819313ce1dec74c8ce91b7e179c6fd84e51a4936fe46485391b7d2a763bc85df1e12278c68287b514261dec3648d151d82277400a81ab0bda232454e853919d236fe4df8d2493c71de42ef8f090f6a284c36489e3148a0b146df83bf07822d7a6dfc2c50f8606ac7608b5f9a2a00524f1c7790bbe3c242ad82211c361ed45098b810d92278c5af82d11b7e0ef44c48af50dfe35d67608cbe96bf156c4c482210ef233f40c989e717022d7c6208d2696bf082c3a781931aea2d7a4f1c7790bbe3c242ad822119fa1ed4509819313ce2e0436589930416278c3a784bb098234946938d75947a03a418c49e38ef2177c78482210f6a284c3bd82c705a236fc1c283bd06ce29cc5028d2713c634947708b0093c71de42ef8f090f6a284c1688dbf077a29cc6938221058e0e141b38a05147e156c365899311f6231c0c98a39061235d40468cbf0dfe1c3a2efc77d0ef2278c29d8d6f0686291467e85df1b17320c68245df8592177a4f1c54b19d21a5c4f14b5b8ebe39c45d08d8b16b5278e6e389e31a09371e692877d15d9156e3bc855b148e3c22651c9dd0f5529de70e8a768ab71de4416871b1426156c34181ab0f6a1bfc0bb8d9f0d921de43cf89eb0b520ecc2f587470ae60b0c3c28dfb16ca34944f3822f0b62056c6a8482d8d061b2439e46a38b9a20b22adc6c90d0635721fac0510afa1e140a8855b0ab20fd425086a308ca231c6514dbf92ae1b2c4a94d9f8daa1b444c54d9d8b8a172400a4d9b8f6a358a6cac5d30b9e00526c9c9890d96264a6b7ca47170235bc7498b5f19063bcc3a74d6f9ade14ec1a1804f0d922c9434b8b2d1ce612c439e4d838cde362470d4d6f8eda1de468b4d5d8c46) (ReplayFast.packedGroup 6 0x6a45bc837309c602a4061826919a20d4c0bf8555025e1fcc3f380d2818702a4271815d0916009c3e287e901a501ee165837705ee1e140ae802716f201ec27180a90186034e19180d281870ddc3c281a9091606941b982cb0fca1fa43f787c51a6609a4668899106a60ec42aa812e80f70b2c1bb82f70f0a05740d4848b004e2de413983730e9e01ec19880c3119626346b68cc480f70b2c0d483450d3e0ddc17b8b7904e60b9c03d836313191c9632680d280f70ddc3c2815d0352122c0138373059634cc69887c50faa1fd43f4880916b60a442bb807a8377181c75b407b81020ddc3c281a90596138c063874f025e05fc7008a8d00f606ea344c3770f0a15f40d4848b06e60b2c34485b50e9d13e62e3872d09f118c63b287250f5513e63b38a870e5600521d2cceb0e9d01e60d484df0da60ddc57587850ae6122c1b982cb143227f41798cd50b0603044e48c590a021ffc29e83a5000a00dc451807903c10e96245837306ee0b2c14786890e9d0a3e30186d3051d09de2938904834b13e40d2837704ee1b243c3857303261de416582e7069621242e389dd0e460efc15e8745074a0c7c31843a587be393c1d246318cde1d2425b86c905e6030428284090c6218944b88c4112f9212627c837704ee1b243c385731b191b6656c86d889f306941bb82770d921e1c2b9879513c2171c56c84f90db31c844f185ea89f31e540d2806313c1069616582770e9e0ddc3648787034a064c3bc84f90db2301c3b287aa8db317ec2f98c610dba258c2bb897c89f30b2c13b874f06ee1b243c3857309f236344ee86d9100f14e42f746d999ae06bc5448b8089e713cc06d44f989f235ec4ee44f9859609dc1bb86c90f0e2d340d2c5730e2a1c6c390872313ba00542f581a515122e0a13bc19304e60b2c27c82770e36201c4ca86d91416064c4c18721097625a451e89e714e5201e13b87210e4600541e0880704ee1c8439180150e3613e434f83770ef20b2c1738b83035605cc0e78b79063e0f941628c3082e71c8c4ee88310e42005431d81730c7d201e13b87210e4600540d589dd0f2a23242f646d98db2260a13bc4f90f2a0b2c03187ab0eca09dc4b98a0b1092278213bc7ab0eca09cc0c982cb100e265413b8982900f1eac3b287550ea6018c0c98795100e13044f0897f109332743d880331a2a0b0c1e98dfb0bd5201e165869f0e9e17c4515832513fa073c66547ab8f5a1eac1df89dc89f3064c139837306ee0b2c27c880713360d144c088c71116262c4248b210f0e27f4498857b0afa07743e8868917061a14426c6a31ab9201e38a8d75074e0efc70089dd047636643d544f984e60ddc17384f9039e2de440388489097181c4e04849864a266a27cc4f907820efc00a8721107f1a3c39e44f98ef2327456c8be10f621c8442e883f02e620c431d417383562e6c0c9873915ce17ac2f684f902e520fe31f88318ea21eba403c6070e2a1b0445887f98d22369a36cc97704ee2652346c4ab1ac218fa147cc590d520a3a344c555098e06cc468461b8d36369a147cab506a509de2608a0a84e70a3c13b82728b6b09bc7148806851f0a3c13945438686212a147cd3504e632dc29d837306ee0b2c1a1854b0a6227f417981cf0182340c2a188bd0c3625f42da88bf173a0eb41478e008c3714ec3468a550ea21d4c41889f48b6b222462c8989140e264a147c53b0686152c29882f3014a053c0e88a1900261efc2bd88050f0e1b44687828f0629150e1bb82cb0a620bcc4fe8a1906e6242c453892f12562e741d680c31112380413281b3156a1ee42bd87fd0f0e1b540f0453185ce2124663407b80f604ba139cefb148e09cc298896112fa150c5e489148a871a34624453184e60b2c298896312ca1a346248a311222045c1918a0b13fa259c0e78a068a6312ec61b85f106ee12ec2bb853115da3b1a298c3770f0e1b243468ca684e70ddc3bc8273110e2594461897f180e2dbc3c386cb0daa1b5c1b98377059630dc69885f70c362ad41488a111bc509ce1bb82cb0be61d3c08b827312c214c45138b468a63076c3398c6d05ed09ce08b837705ce12ec298834304e62134493452b8c1a2efa1b9c37311ce16d447f868913fa2ffc46d81db11e61a34295854311d6235c3ed8277120d1a262a5832311ad16d61bb82cb0b6a030456745b580aa014403a807700a601cc3448ed11642236c1b988e706ee0b2c36c86c903521e1c3da8573120e07f455b88eb09821d3c2f885f30bea23dc47d85b50d0a1d943518ef5152d1b6602a805100ea01dc02980730d123b445908ad111b51a261b988e706ee0b2c19289fd05e6073c2a4c0c103410dce1bb82cb0d121e1c59f854911fe1ed40fe84bb16c223cc1b988f309761d3c44d807700ea01cc02a885f00a2014c33c8c5d1112282c2ff8c910db21efc41f43738a9223fc1658689167e1ed40fe84bb0e9e17c41bb87870d9218e420483728a93152447784bb0d120ddc3c3807700ea01cc02a805100a60b2c3fc8c5d14161d3c2f988f30db21a344208a311892361456488ea8ff31a046248bc911ad152626f85488d13137c2bb88ef0ff223fc2a4ce930ec21a2406688d70a922c0c52a88f29607396c46d8775864222f2344c4df1d2601dc03a807300aa0144029837705960bcc17b831f1792235c2a487751da2076c46d86891891)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c6c35189bd15350cfe12888df055223fc196c32f00a601dc02a807500a201cc58f8ed103b619dc14b42a984a2237c154832d082a235a15cc00311c50aa634080970132312465b88d71d92239a128c251137223fa12bc33f11fd094612880c10552240c12b87b5120e0ae446b8307866e29c215cc09701320ccc08a425780a60154039807500ee014415c8ed1005a0aa448182511da62bac1b883030182095a15cc2510182025c04c86050cf2228418f89f5022a037446b4257812e026418f825685530944060809701320aa41cd830304af0cdc12b42a9863e0e6c181425185520944016830906e21e0c3648c7f0689094612882a995d2240a128c05300ee015403a805100e600b476987b5120e07f435186231ba2238c1e4830707d21d14475867905a2130461f8ed082770d143c0402d8136025c341802d027626e447f82a90ea61d543b28769120e23ac1948297039e1c4c11582010cce10ac306883911de10f421c835304a20ae21a9c867060e1bea15cc0970132030406a8257822a235a128c1cd04a2095a154c683005a04ec4dc88ff0c1a026c04b87130cca0804194822a82770aa409d88fe85531a0c016860d0442025c04c867711e61b744788ac303a209745dd88eb11ae0ccc0ffc0f3022504ee4dc802d83fe00b463e88f2805b04ec46f82210c2e00b43b088ff0cee0cbc5ae402d8d06183411085a3005a071a09dc8df0d0601dc03a807300aa014402982f71da2076c15c813b06e20aa410085a30ec232b447f42b980a60154039807500ee014434182f71da21d5415c85a28277014c02a807300ea01dc02882f71da2237c09d82b984020aa60ed809b012e0c84112413b8d061c4c0ff82a91206237c30685a30cce07343a987610eca1b044f788ff120e1b243708bd51be610043da87810276000c2b989d511c507fe306822111620ae40ff8281177d0bde36e852a85730884458868319be18dc29542a98d061c4c36f873c851f105c281427381c2239a137c9a51d3e29f212bc8d504ad09a60d585ea84bb181c12e42659446022a11eccf1040a29ec252843083a318345f341bb835606864708742825f0cdc6c0406788ee04bc033801482bb094c1b64147866a2a3a097c6130c2a05143ac86bd08e223741b6407b80e237ec53140798a8a150a002ca890de636ba001c377059609cc0d2807b039e00144d18079126e341459082f3132203040018c89028d000e1bb82cb034a001403c8d0505e6030413989a3126e2c844c8807b03a231c44698029039e0dcc001812f0fa2131c3a7815d0f0e15dc0a3415d851e35fa097c54d1a0a0bcc0608d830af606844b6840509d1000e1bb82cb034a001403c8d0505e6030413989a3126e2c844c8807b039e261c001812f0f0e15fc0a3c1a112d904be36881bb133d000e0d2800504e6268c03c8937164226444c38cfd06ee0b2c68282f3018201ec0e88c7111a600a40e783730f9a04bc3c386c9000625b468185270c7625ec2f88d06800700a43ea88410f9a074463480c70e9e000c009412f80f600a40d28273000a268c03c893718e20dcc3e287f50faa20243e68b211322261c67e83770596341417981d111a6160c63480c70e9e004c0ae85fd133e0a444cc86dd025e05dc6ae4079834a001413989a305ce3a940d2800504e6268c03d81cf06ee0b2c17980c1058a2b4434d87b70d92359c3c389210ae603344b681a10a7226442838ba70812188c708899880432b4402f8806800b01e4002802104e606c44998147034a0d2c11e82a9078e192211ec273126607861a082b8804309cc002807900f600a40e7837306ee0b2c0ed81d703c20c7c17980c1173a0eb40a78e01131a06c44658e990a8e1a3c1a985ef034216a42b987870d921d1c15e82c300422d942e48983022e155c11e84851afd0786139807b00f200140ed898d03620ddc165832105e6030417b8e990a8e1a3c1a985ef1aa20664010407984e6001448e81e100f106ee36e81ba83c309cc1bb807b039e076c4c682cb19ce25a4196854905e501e61398005123a0c8c0028273123a0ddc16582f3019a34845de88cb00f600a41b98b9d075a38040d9826500f21e1c13487d10b061ffc3df855503c217dc3a7426986ee0b2c1398005123a0bcc066896900f21e1c2b980c10af6260c2668dfc80f31dec499400586ee1ed43c28269064a3354165837300f600a41bb87850352122c2da874f096e09bc3ea880905e6138c2c183a50aaa00144598079052109a603d87b5035209bc1bb8785091600a41b982cb16420eb41978a8d05e633546bf836309c609a21d2c07b035209bc1bb8785091600a41b9868914890d4e74c8a33096615cc5a0873c82bb009c2bf84e3074a1f4203dc1a504e60ddc5bc807b02ba0c7c1a58321064624cc48e82c503620f945ca835303363a621a9c91d03620b141f28a751b810bde2a3811e81a706c40698d8084d315542c1415d85ce1ed475240d38e8e2a54061c05f0bd501ee165837705ee009c5bc837303521e14245815d00f6185c06180d30f8a35fc3fa87e904d20cc43a786a9069e0d4c0bf80a50e4a04ba134c37306ee1e140d4848b05960bdc013807b0c2e05740698d7f01860694139826913450d8e0d482cb04d31d3c1d686a91c01034e1bb8b79064a09cc1658cd1034a0eb44d140c385960ddc17b878502ba) (ReplayFast.packedGroup 6 0xb1454081fd0df2240c117864d01820dc46558c2911be033446b430b952a179a112c5990bdd045600788db022a23dc112830b120e0b7c0fd809701320c8437f81e111ae1e7c0ff81130b5223ac0748bac8643003c3db88da86171a2c38d8b891945045608a82df852e241c00788db01871a6c5c489dd0f6e2b441628721002a06ac0618ae684e721546584115801e236c0f088d704e6238c0fd809701320b7c46f8e6f001e236c0f08225001e236c3db86ff11ae07ec04b809903fe045447580cd0a5e382c473890703d61e7c2d48a6e85bf003c46d82c50d3609cc471807700ea01cc02a805100a62df419a8ed1046219c4154c1cf0ef627e2139c00f11b609cc481869b001e236c162807700ea01cc02a805100a6000c46f8335144a08c476881cf0ce227e436480e51b4e1bfc38a89b5120d09ce139839f001e236c34d82c514fe1d1a139c00f11b60aa4483869b058a05b4550803307c5095e34a81f306061d645498a22844b01dc03a807300aa0144029822504e6317412b890703fa0ae6471876711d613040c982d1001e236c505874f11f617cc479869516a21b9446f81a51205095e11288e304e6095c154c00f11b6272c4da4257852e241c3b3825711d50a5e00788db0f6a240c119cad104661bd451442578eda14243b588e300e601d4029807700a2015462e879503fa130400788db00ee01d4039805500a2014c3db8715189a3b4a112c031074e0ef448382a904ad00c6018829711d61d9c48382a9044a240a154c00f174a236a14bc00f11b607fc46b804d01f6151c54f88df01d20932139c76911d6385400788db0d1607fc08d88d684af363c4814045827201c2018c07700ea01cc02a805100a6095c48381fd0ece1d944758c5d03fe235c13988eb0ea2003c46d829711e61a4431c84090062240c02288e70aee2c2214bc8eb098201cc03a805300ee014402a8c5d0be60a5c187874e852f003c46d804d0982144c21585471bd109ce260800f11b609cc16480fb11bd09ce61988f300ee01d4039805500a2014c36e8a0b1da507fe0fd8097013207fa12bc00f11b6089448187b504ae0dc43bd878284af1d541b4825703f6003c46d809701320b1430e83df11ae0cd4089811511be336407980cd11d62adc47342578eaa089448187b5001e236c2b988b50f020b141f181bb068a09463488746844b1d541c58a5b116a1e320fdc1fb064a237a0fdc1fb0656235a0fdc00f01f6236a0e1c2c50f421e7c1d387c319ca0f7c0d5837111c21e0c2ed80dd8d222a0204dc39d0bdd00b62d48e98801f00b447f807300ea014c03b805100aa003c62e86750136025c194820b045500b664188df00e601d4029807700a201540078c5d0a962c9446b83210bbe23aa007c0dd11be003c029807700aa01d40288073005a3b4c1108a4711fe0894768828d12060cb40e181fa844b037452388ff001e1d641108679044a070c62981f70c6e0cfa112c0dd11be003c1968aa91206106417082b881bb0aa412b82a9001e1d5411080dd05be089206ec2a9066e088406e82259436240a06ec251055200b40078225058e014c03b805500ea01440398ed3052e073c06e8c7f1da2347409d85f50c4a2bac3a7837109c209cc18540dd80ee01d4039805500a2014c364878306e20c2c07080dd11ce2a2476885f516561d3a1a3c41709f90aa615488d685bf1ed448382bf8e361eaa154c00f044a088434187550eb2025c04c82df03fe23aa128c00f044219bc47842258652089447f400f80a60154039807500ee01440078ed1148e23fc33b87070552240c029805500e601d403b8051001e3b4452388ff0cee09440e78297066628bc46b42a980a60154039807500ee01440078ed1148e23fc33b8251039e00b46dd8ed2844b0c7c343832711ad04de3da890301b3166c3778e32801f094430281cf0442026c04b800f1586036447f82a90eca1da448388eb026e0ca411282010e021bfc311879f0f4226d46b185a9074e238c47781431ab50aa61108251001e19f43028c0d0cd21c7c1ca427b88d207da06cc67d0c0a1d8433d8669011a0e52007c43f11d610e421e842b0cfa0944302802d158611f400787530eca197c48380d919c6390447341378f6a2b2c48140d98b5216b4477856916ca09ec796400f801e291c47f400f801e33245448605084a10fc4758439085619f41288221026e241c0fe88ed098206fc62980d901b614140b3851301d202fa09bc5390c0a0afc4818e37099a036c47781bf143e1bfc6cd400f805a10e421e860504a22b0c23e867d0442239c15489030dde18e4204800f026e01c419fc27b0e8d04de21f88eb087a10ac03581f7157206fc476890719c62c242d485ad0ae604dc477400f8dde003c3c542a9887e23ac25c860504a22b0c21c842b039e026c04b82a911be07d40f6807101b20d1c1128513040203a419f4347863e309219fc43f11d610e43028a1f11da1bfc311890702661ed46b180bf080e23ba154c43f11d612e4215860504a2073c04d8097065e08942898201143e23b437f8907062627aa128c05300ee015403a805100e600b4769825111be0aa447f833f12060a3447982a911fe094446f833f1206181433c89f518fe2aa4364842511ce0dcc47183530f061e041b885730aee23bc09e8c6306d227542df8753068d0d4e3da89070eca)) (q (ReplayFast.packedGroup 6 0xcdc06c803b026e06c42a385ed1466125c2cc806f01ca03ec3b6838507c20eec00a84b319661cf43b5868f02a9058e0e28b0112d625b44b2816312cd07164bd897912e625d40b1c7b5177105561c283371a5607e426e81c4826f151c5d7807501ca06c419b85ef00ee34e416d8bba822b311c44c895081cb3a6419b85bf0b86005406cc547036235442f7409b8c32386203ac0751a9d00ee2a3803a80ef151c0d885ef1bca35441f0803d13ba2e540cd85dc80eb288c3ad80e1051d00f66f28d511b3900ee0d88337013500e62b98a32806f0454465813700ee01d44618039007a14e401b81eb1c6e12dc2894037842a229c03b8115119600ec01b88bf03fa19dc45582290456073c15880d901ca093c0aa875b1146038457740e582c6233c08a88cb00ea230c3da806111a503660b188cf022a232c03a88c301ca1a0c06c424f842a229c0fe88ab02c6233c03b8155114622146d54155842a229c45f8037007604544658677045207640e7807703fa22ac29c80751186042c0278155116e10fc50b8b4917ea17245d78e03017a0c220aac00f02c6233c03b84df006e00e442b8cff022604443a484c102aa1e0456b8582842b01dc29c807511860b14010c7b70c4606ac0108213861a17b2103cad9002907fe5118c0083d70454465807703d622dc03a88c30c0a19f413f41fd917e045446586771a01058e526807780ee229c459807511863c940b987b70b92188a03bc0770cde04544658677117e07fc11088b303fa228c03a88c30c0a2b0c01b80391e4a04440b18769087e319c06088ab0cd21c7c478839510cd07f603a88c3044201dc3378115119619dc45f81fb03fa22aa0fdc60511e207ea0ffc1150652232a0fdcac31d762eea03bc11511960ca403b4163806e00e46854077806e00ec114816311a600e418e88f9063222ac16381cf115e0e1401b8039061234ac03b416382c622dc03a81fb118507f608a88cb065e081a0fdc5c71c3a142a0b9c43f0d1626a44d940fd8d1610fc29b80fc82c7058c459413786560c9419481371145058e2848f24822b01d44618cb7022a3c94459411580ea323c4614075822a01d445b816302e622fc3398a27114d05ce03a88b718d604520b1c075116e045441285f318d622fa08ac8cb00ea22dc08a88d30ece058c0b981bf9afa0fd20b9c075116e045446987670f5d05b62ec824e82c701d445b811511a61d9c01985d913b504560b188a3065604520b1c115064a0ca409bc8ab01f6229a08ac137022a229a09bc03d00762e4445f803911f2026445541198d1e351a08ac675007600dc01e822b0cae29ec32a82b1118e22fc37f8c9e81330cd412b869103e62ebc3788bdc80ef030404c407580ea00e401e8077111a22ca06bc6dd15a101de03b88cb007600f467c8b91117d01de03b864318923a4c2d7831f1556030401b80390133044445140979d26161c29d8ee31ce501de03b8697119501de321876d023201d645d84c119fd01ce305860901ad019e1698ebc80ab003c58a80f505c61e8c0e5830f16e1014e12d8253027e04d4237807080a315fc61a403181e60c6418d874d030e2c12007c03111fe003c34e88da8063014c02a807300ea01dc02880971da200c433888f7001e236c0338903058a030c3db8ad1120e1bfc31186c90f6a06ac1904067801e08cc46d4031801e236c04c8297022a003c46d820103f6014c02a807300ea01dc02880671da600c457988f704260854162813702c60e9c18a831b0f460b2407485a911be0e140b688eb01e604bc46b416d89aa1da440c852482c7003c46d8067058a04dc0b18903071605b41f14163822a003c46d820100a60154039807500ee014404b8ed100ce3b4c0188af311ee084c10a813716da058c37f871d0c461e7c4f484d10b52116c2a7859111dd058e00788db0d0a0b143a2403180ce04dc483805300aa01cc03a807700a2025c7688115040237441de8c5d1c9a1bfc01887ac826f014c02a807300ea01dc02880971da23b4c2fa8115040207ec47182d116160c643a7890703fa03a425d84c111ce28f4475406783f6014c02a807300ea01dc02880971da20454100813718ba393437f806711c62c2c617890703fa0e9c15c87ac80cf014c02a807300ea01dc02880971da207ec08a8201026e317472686ff06ba003c46d8067074e313c18a8c1505920e2446f872702c6330a033ce0f1206014c02a807300ea01dc02880971da207ec08a8201026e317472686ff0e76087c046809106ba05cc1b888dd07120e144e287850dc2237c3ab85730d86019c1648d6111de29ac32688e682e7014c02a807300ea01dc02880971da20454100813718ba393437f85f306ba0dac1b38a6d0eb21d6c16382e10d921b845ea86e30d8e1d3c1fe866b1ad22cac28288e6826f003c32d88da81b31c4c3a24097812e239c00788db0d2204541628a8101b204dc48381ff1a2a369c14e8db70e360f0410f81bf02e507fe09b8907012e239c27986f3000a37ec46b827703fe23aa09bc09711ce003c46d8691058a2a0406c8903022a08040fd813705be1b2454481af0f060dc454283e311be0e9c72f43218f062b1c4f542df801e362446d409785be025a04cc0c3120d025e00788db0d22045410081fb012e02641628a8106422c2c4718b7d11ba237c6148ec911ad0c8600788db0d22) (ReplayFast.packedGroup 6 0xf3615e8737197d09de0c983bd077e0f0427c8955002a06bc1e982d11a2a2a245ea8b81079a09dc5b7874e84ef064c4bf82770cb90f3627c81af077e0f0400a83d31a2a29fc4cb87210d020f441e683bd12aa2a941818003128513e61de895505a20efc1e080150e42064c4bf89dd0bd617b431984f91bf616742938d1115122f544b98b81188118ce1df83c1002a0f2c02f8d1489f30efc1e080150e4227742f58619132e0ef44aa8b77132a13e44978a85058a30a44a1832513ad13e60c983bf078200544ee85eb0e42186469c89970bda1a041de895516ee2654194866b0cc2125c4a185a70cf6392c0b884f9060a1bf41e786330e891a063aa87aa8cf70ca44aa82d1074e265c2d3866102e2250c18283371ad519ae5bb8995065225941df83c1002a27742f685eb0e420ef44aa819312fe1d0c73d83cb0bca265c3308943045e030451087aa8cc30b9c2a389d68cbf0b0c32c465d988225ca32ac2c91a45192e29c8ec113ba2b4c2f682c303562d7a0f8c68f084a14e4139845903e2013a139c68f084a14e46fd8273171d192622e85750aad18de2f786199b922e4a2efc2c51851176e58582030155176634882c51dbe369a2e0c945019a246a10ec21b043a2e8c155873a8ab7156c209414f814a053c096425784ae28042118bae827f04fc1b442a3874a18a20e3c2a3038d0b7616e8db8819f031c067850a84bb1b8c12e45bb978a0cb2208c74b059a0b3c314800d082101ce2128b4f0eae01ca2dac32f10d1087e10f835d0e321b022d7c43d08ad168e53b897e8b3701bc1618253103a3a4200bc0171ac908ae115884e8b230b6c42343118e9a0c422c1c327139d159e2578e048ab701744104555905605f22a8c0870a01152e0718a611bea01c22a4c7570c96036a2a2c68f19690356304860b01a9075e0eb837d1959150e0f281468a773684152453782be0c1a29acb87131114c64d189911c9a2662290c6d30da205f219ecc311c8a24ca19cc74b0652127419e8bc704c10c46188851284430ae43fa403f93be259200bc03f0a96005c11087630ec2013c2a2869715aa2cb42908e73095e0f6c2f640178672005c34e8926802f320c19c80170ec61a744918929126a3114564854b121512162ac855716961212285c28f02f90d0e127817c8673159c19c854b0a1637ec29d83430586013c290c697165a1d14258876e8a1714ec3b187610ea613f4204850b12e625c449e83431a8224a2285c54b0ea614ec2808cd90ec21d7c03c80c10a1613041a18521128621bc48689230a5703cc193820b06320c6c16982d5076a0ecc19685128a4313043b085310a56246407985208a5714c4164852101e630cc48b452185921d7c03c875505e60c5c6238371074e0da4506450b8a76005c3b0875312fa25fc49f834314d224aa271c5a91b19019e0798327063500de01b806680ab00dc02a400f801e35fa270c037001e330226ec037001e326a068c037001e0342078c037001e03c226cc00f15f5004601b800f00211356007803716e5134600780370f9d131e01b800f1001004e00780370025127601b800f0e1d123e00780370b81122e01b800f1aad121600787d888fb003c01b86928297003c0a54469806e003c7914467806e003c2dd445b801e3962218c0371051105601b8c38880b003c36d435b806e0d6a16cc00f05b1100e0078d2c87fb00dc40543f9801e00dc3f143ef801e00dc55f43c7806e003c55a43a5806e35b21d1c037001e0fba1cfc00f1c310e760078e16873700dc0078dd686e700dc00787f086c700dc2634353806e003c5d8433f806e003c233433d806e28d2095c037001e04aa196c00f07450c760078d2e861f00dc634430d806e003c6674307801e160a17dc037001e329216fc037001e1272006c03700190ae601b87c0853b00dc3dd4297806e1efa147c0370f7109fe01b800f135d098601b800f0fb9093e007803716fd08ae01b800f0f8d08a601b800f0fa501fe01b800f00fd085600787d480bb003c02e4207801e1f420f5c00f0f7905f600787cc828300dc0be4097801e276200bc7630ec214d43aa87530ea207ac5558aff0a76025c6a98e490282005c141828104f20d9c57f833d1746322c20b814482831d8c3b0853515fe07ac04b8d530a762aac0a088f4812f1d8c3b082070d32025a103c54b0ec61d8429a8aff03d61d4c6468d43009e2cb20fec4b30bb907ae2c38534839b0e1426c41c58ab61e020d3c5471b2d066626085ad1609058e168895882ab3a744cc41378d36113a01dc337007600f60d88537007a17ba08fca23060504265d0820681cb2ed403840e18a6e2e1421f88a50a4218442f140ab801e00dc16889b516960eb4623812307ee129c24e807f015a02ac404874f173a0d5413386aa81b3064c19b838505b628fc1de80d902ca069c00e801b01aa0c1201dc307007503661c283f880eb15040708075175e10842cc85068137003c52c809a80ef25e4580896a80770cdc072803b026e055403b80d91466123c24b85470362391c2f6806f02121cf422785d51202177408f81630e26100c604801f1bf1058e17d830104c22d1421c865d0cc2073406a410982aa0cdc06c803b026e28cc2cc81b10a8e17b42d4848f092e15cc03780fb0d061a3c0e281630182047c0cc8865021215420e2cc9911c21ce40cd83e482ab))) (q (q (ReplayFast.packedGroup 6 0x2f1c0d88be5002104be0988987005e0e9c3a187450c321b7c37786f514fe26044be8a2918c616a4097892b0d0a3aac4bf418d87721242098c02f077a0f041df89dd12a200540988d150c320e443c6413180c224fc0d28984825f005c4c18061127e076c33b8e57130a18643c986c90dbe2d4c4c0402f805e0a7c4ee819b1b3a17744c385a9074e005c4c18b951b1e395c4c2402f858a24ac16183d3079e005c4c18061127e21fc2f685eb0bca15cc6fd898512c204bc4c387b50f02020436484e10e7a25f433c802e825f0ef4058c00312a1018600b898303ae01843da8987031a005c4c181d700c21ed44c380b10dfe1c8c38a8721130200cc00a85fb03561f0c224892a8163005c4c181d700c21ed44c380fb0162070c00b898303ae01843da8131130d02c600b898303ae01843da898701f61ec465f83e90b5204bc05881318416030c495412f866e06c452540b1844625ba030c1d701f6005c4c180b1130e04c4495806112fe19d410581c3038a16a42e389dd12de1c8c15e8247025e088e48a89e5138e2c120e2c7b117c21bfc743898083870e9c1de8c2f12a1018609880b1130e075c318871b0eca088c03082bd13ba32fc1e783cb07a60c0c2f583950ae6287c0e24061816201844c3418d845225fa098c0b10186261a08ac961002e260c43f896f022e3714621834281df25f4338897e8163005c4c180b10dfe1e7c3d089b50b520e9c4a88385029224ac0778675026225fc39b8cfb0c4503be0eb80b10dfe1e841d389b512a20e140a4892b0f3e16a408a80ef0f0206ac5864149858a0cd41ef41318cde0e1416d81d70ef2005c4c1892b0cea19dc4bf897d0076188c3028a83009e06ac561863b02de17ac2d381ed02720da208ac0b103ae04c408a892a82630cd40c6411583ae02c437f879f0b5226d417380ef035617ac2f685730a5e14e43c2896f12c2312c04d40ef91c2188c09840b181de05240eb80fb022a091c09781c305b60d2c48a87450e861b243c08783016225f45be86790dba24ac098c97f16d62602058c15f05ce21fc12b81cf04da100c1c08ad710221d243a585f90bee1fbc147813101d63b84058425793f21a0c4bf424786e22ce43c141858daa07aa0a4c2c512560af41618115029236742978a770bda25fc0d781ab16d601c400a898108d610ec25a4149802e260c07d81150076070c1a58915058a24ac43f896f02921cf4341868f12fe25f441b852a8293005c4c1803b122a25bc162892b0586075c173887f0d921e043c1857302be05240388bd5151211fc4c0897d080607646dd4149835e318c40385a9022e2c1208ac1d701f6005c4c1866f17be0b1415e892b0cea19dc4bf897d007623c430280df18ce013c39e8ac312c225bc4f2811702de2a2436e8baf022a19fc6008139179a0f3c0a440ef802e260c0eb83b50f4606144f586ff173225bc0bb80fb188e0c6c4a88201048e03bc00a83b904b20aba123c01713061e8c2d489eb0dfe26044fd85a281df005c4c181d7076a1e8c2d48b9912de2c9c48a818501f6311c4a88385063627ac37f80ef12fe082c49582c51bba2a12121c1af17a903be3068b9901de25bc18d876909ad08a63b282be84471d943408d7b0e561cbc00a41f3866a095a0ebc78f1309070e4a88017130613e41688122837b036c5288550836f079418080db0a01063637f81c281f7005c4c180fb065224aa07dc0171306063407d832b122906ce2f9802309a1063649f8017064a260a06ac1f301aa0e3a087c3f5130d03e60d9824281af056c201402f92fe005c4c189870f6a0b24017837d19e60bc2017c0171306261c3da82c90246325404084df10fe035c106802f04fe06dc64882fa805f035c07c887f002e260c4c381bd12561ed41648123192a02040118a5f0e92088c1d3802f0c3a245207cc20d040221fc00b8983130e06f449587b5192a0b2404084df0c8e19144f5874f03c20c4c1878777122a063408740d790fe005c4c18987037a24ac3da82c90246325404088f901f22a2c38584a31c9a195c4be80d7130103e63da84df049e09fc114817d036e1fb46258781192212245b180f8837b1ed41648123192a020400184df0cea075c1058b6b0ca209fc3ef81b7048e32440de82fa86871ed452e8c4b0685088e3da83130f46297c127817d18960fe2088c7b50592048c3a78bb701020c6418b802f1226312c289831d162900be16480cd115a13ac0888223005d13d606f84f50cd2278432a46699a2e19f4302876918ce10fc2698669055636542928d290ad519562a6892112f603cc03c89a31e2a252c77e8655124203cc61e8c81030e119a27ac6f901be25b44a58921019a261c11789a4884b188c43a40df9c82037c2128e3f1bf614e428340df90aa19f43028a8309ea109454480df171d19fe30281ed155218ec20486c909da1e0c060837105b9079e0f3867f1bb5154606d85508d0f181c5e0467b8eca287a039c54100e519ae5448d1087eb1d9c5d08b8b002a0fd4757466192d2156e25d8a0a80030024000855a8cbb122400741b7836e15ec2bb887703d506de43f89610afe07aa017c5810afe13b417a82f306be06dc1be802f040d18ce19880cd13da1cc417c82cd051e0df40be444b97aa238439e8d11089601c423584b489f324544a8832b0fb60eb416883d190fa004206ac0d51c79) (ReplayFast.packedGroup 6 0x16e418340b7850602da294cf0b068d13e642c832889c3118c59b407b8a7201ea0d3c6911e3d03c625d8648819f009c0674057834e113a014c05701e1004e014801282371a2c08d448b8056122a20ac02b0829135e34185ae839b0b6c0e644cf8a5214fa25ac71d1965085e3a9821689471504615449f866a23120b7c67d02dd0cee29c8bf4856b01bc15a40d58676035224bc71b0cf51246521838a88ff182c26744758c22283a235c769179511a653f8aa488cb31941a34463983a01e2230cc31071d112e20c8d1e889315a400843f58ae200421f7c5e31385005e00b8cba8797005c330433d802e0cf21e4c0170a61058e00b8162872b005c66e4391802e3c221c7c01712650e2e00b888e8703005c4cd4349802e0d221a3c01713410ca600b89768627005c4b44307802e251a181c01712390c0600b876a85fb005c4ca42f9802e263216fc4fd0303102470840af8aae15740c080ae843711942ae4193898235ca0c8c5f70bf211a2031c0170321011638a82290f56086c13b83c10f4e00cc1808045134e192a022c21b07821c543d587a7045209dc01983010ae63a6406183bd074e0114375868100c6064c3ca89e105f60b7c17e8d3905f10c062f38c6308950bf66a4839917a90bee00b81631866263217cc3a71c3630841ff84eb01820b7c17483c917da073c5668e7a85d3254c48b892d05a2160a16fcdd518663bfa10dc7150f561d4465f8cd7057a292c1f1821b0d7e304c02f8399002e030c519834884371c5465f8be10b9608a40c98ec10dc21ae423d89d3003e030c10d404585d20b7c38a86dd0156181c35f804503260ef43fc8a3f17c218b434642e98c0e1c5436e86bf05be064c347863b1362337a16fc6dd10950afe5c086b11262262c6bb8944855f03040ba413f85c204fa14fc6c1008a1afa0b6c3e902da1c8c00a427589d213ac065848a84af064c008424d85fa349a0e0c1c104e9091e24b801884472f3c03841fd941a256203cc0791345075e230845d0a1502ae30a890880c30cb41678060800f297c16880ab000e0b7a0e2ca610c5e3ac20e1c66304fd06fe3048a36834b0ecc5b4419b870a0b6c1848305066a07e20c1c26d0f0504c63698cf4825f0e8c4da41098ece06fc3b38bfb0211045e09183ee81f7060c0c38b1481df2b7c63f40dd81b60d1c2a840698d1e1d12030c4c50e9d004600880171306018449f887f01ba1b24087898501f615cc08b86d90bd6318c4c381ab01de2f5454487b50c4626044be8b810f06189c4bf80930dd2384429b82e900d1045e00885a9022e284c4c341178022037408789850dfe005c08b8982821f1cdc37a8a7f145216840d783e30bd60ab40cd84b3002903ee00880dd0e6e005c4c180fb0f6a261c391872113ba005436c805f15cd03ee59980dc81df03740088017130606bc0d58a890c4603ba06ec0fb0ae603744c28ad1002e260c030893f00062544097810f0c9637ec4c382c3070e1ed43c087470d1e166c1a2412f81ba261400b898300221bfc74c8547194216a44c381178f6a1e7a087c961002e260c495832f122a013c3bb89bf09e21d3408b840913da14bc22c81db0d1e25f207dc0fb12fe04bc51980dd130a2b44495801100c224fc0018951021e04c432588071b1a06ac0fe4131922a018449f87770261043e06e8985002e260c00886ff0a5e3bbc0874131802e260c4b08061127e0cbc00886ff10fe25bc08b8e61160221c42bf858101da004c31940fb81ba261400b898300221bfc07d412f81ba2614568892b00221bfc00b89830cea25fc07dc71b0c46261c0d587b5176617aa06ec061127e2b4449580dd0f2628cc1b8838b122a29344a889610596339a06ecad112562e4c16187470cde1a3c341897d12fe17cc57b801081930b1406e40b1988e21f4075809680a70b24091401180c224fc0088053130a02c406485d901f6260436e8607000625445628a6d0d7e22c4022836905c226b431f40fb81f604bc4bf8011016203242ec892b002e260c11b8d75130d04be06481158cf21cf207dc0171306014c4c280110162032454481af07c60f344c387b5057a1b24030893f0f0215cc2f580a30b5236740e58bb912fe037c5198115122903264be812f0162014c4c280fb0022005c4c18061127e21fc3db892b03b6000c6028951130204c44c387b505160edc6998eb301920f8c1588227034a1b2469b862718f21e043a5835f0a6d069639e8683041625fa064c0171306014c4c287b501f6018449f887f036206ac48a80150192126c0f58c9504fd04c67618cbe825f005c4c18677034902c61b88053130a018449f812f0d9204c44be8a89071202c2098c131034b1edc495413181f6005c4c18061127e19dc0ed8d36825f0dc4029898501f6004400b898300c224fc43f873d0e8619bc16282bd125632fc4c387b50f0a000c4a888dd0f0611fc347897d03b634cc6bc82f917a218a4273830680a7014c37c897c80a7014c00880171306018449f86190f261b2436f8a7f130206bc2fa83e3058a35dc4954053802e260c030893f06e20e2c51489510dea1d0c1628c7b1255011612c825300a600542358475008900be35886b30c02120c24f855508c5004600b898300c224fc1928017130604c44c3812f130a1ed401783a700c224fc3a186c90f0215cc4f587a30b5217ac16483f7049a)) (q (ReplayFast.packedGroup 6 0x2fa409081e71db610e422540d3867a034c1918f15064a0b1c0d6894b0236379a0d6c323064a0d6c1918325058e252c18f8f15074e0eb449c8a89035a0e241f0435b858e252c37789eb12910c8e069833d063e0c1c19186ef15120d1c181835b031a0dbe00181fc86b706b452440d3867a0c7c162869106b60c1c19180d306050d6e19e82c5063e034c78a43518c0a28ea1a7c23f080e0aae23b82358ad211220f0c1e10d360b1415582350e3a046a197c69b058a02446ac823485af14fc266851c85430b9c19784608493021c41d847f049220f2134c00109dd090616b835a80d701bc035856e847f15042aa807082a3115c2588da8825b06ac3114115857a0aac3a140bb857a0a9c3a140b5803a02d2057c6c9015e04b405d868f022a04d62a0855519b61d1a08ac68f034e20fc3a382a1002a15a40cb84ad07b611243f58406817702ec057812d0d920c1c1648151022a15042aa88dd00e20b0c3a386790d220bf41c7820b0b4e0c5208ac3070b420c4c08a8134834f15c413441978ad217aa08ac0af04ae01e408a83b507660e9c18380bb025a1be41a3838107161b241b8837f0a42093c24d819703622aec00a81430ae20da43ad856a832f065c00a812f03560d241f04197857a0f7c1288348822b04b405786f9068e0c1c12b8079022a168418981350efa1e820a8c33d0d22362209acaed14660c0a094c601025104b605780bb0d920e442a888e8815f02ec0578d8f068d049655d8014815f0e042d080bb06960c4c25d83450da615dc09280790ef60e3c0d3838b0a421fbc25186c9015e35740bb81350606054419485ad0ab2155c09686a7110105460cb8b26826b1d1c1618d5d0216013c0b782e102a20eec46e8071026a0da2057c381069612ec2bb838b015e0bf20d3c1250ef60d14364814d034e08fc03882410d1e1d1c39e82bd168a005425984b11736015a120c1ab0362013c3478423107e1d1c22982bd0962005211fc2c316a9069e0a6834501761b2433c8d5d0356069c32f8070834f0d1436480bb02a319e46ae83bb0356023463f85d7038210745cd82e1032a0dba08ac3450d921bfc08a8016825f1a4416281ab15021962093c6ff107d049605d85a1068a0e04364812505920c1c1de89b7070a03642c880e705ba092c5cb883e824b37442c540bb8b420e043648163047e0e4405d82570b46162a05dc381047e0d1c36886d302c607f41c58079075a02ec093877d06f626d45a58a5f0a421c242d9824e817701e411f83470722058c0fe8381017604943a786a90d9219e46ae817707160eb41aa834f02a21df409785208317134c4d9412581760e040b18a0b05f902ee2d0831309720ca42ae84b703fa01e41d6823f068e0e440b1838107161b241a8818b0ea21da417e8525089215ac092840101760534290830f04820d5205dc1fd0176069a200c48d164e18e41818691071e0c9c76a41a7875a10040d38523071e14cc2c183028a4b0eb42a0855500e2069c161838f139e160c18f8d810605062e25c83290aba12dc2c483f50ad615042aa807108020b0c292851b031614cc3d48d911a21162625c83290aba12dc2c4806d035e15542f484490a6610043c84589817629ba1a8c31309720ca425b81fd075a0dc42c4812506a116262ae81fd068e15ac2a08baf0b111136191830288031004670423f8d921132094c603019d049e1a8834f0252049c352823f02fa1e942d8824e8b4f0e9c1f183df03620d222d1c6791099168636480731a360e422cdc74f0d421e7a2cbcb8d060516561c0858b87960bf22c4c003060d14562c585148b0f0b2418344a38cde19e425145459d120b7228ac58900e1128e5b582fc81c31a0c07044978b0e137400a43d38f161e242c48a288783184475c427386c6081a0f8c0c5091501ce0f884a3151201ca0f8c1f104e61bcc2a240af81fe282c16a81d7015d03d607a829c862f180c3008b01161203c468980a508290b1e16380c312450b1e183831707820b1c33a8a4f12850f0678a861d06790c5e18383171e2a0b1c33783bf13ba37841e08307008a1c843a2873d07a60b1416185eb12462ac433a89430eca109218bc3bf13ba3a62163c30710de095c0618923062e0b1c6ea8dd1077a04244a1893d093a1bfc65f87b11d8216a445a8b431466243218bc257008a25144918317074e125c49e84c1141608a44a14497808a25142e383e91c261bfc28a8942862f095c0228315062e273c10080e91286125c578874f0976130449d8a3d12790bce16582f283231d240c8400b8ce6002a057c74d015d0c463a5831086bf1d2c1af40d58cfa035205bc06b016d0a7e055829e8b2701ac373454d8a9a17722b7c54d0b4d006e2a6801a803b153400e447b8a9a11ea008c56f002115ae2b58010828b051400845618ac20042239c4730021163e2c780108b1b164c008458b8b2e00422b2c565002104f609e80108287050c008446d88da00422c4c5950021161e2e980108ae3170c00845698b7e00422aec5bd002115562c680108aa3162c00845418b12004229fc587002111de23b801089bb173c008447988f20042238c4710021101e203801089a7134c00844cd899a00420c8c74b032108f601384dc80fb15dc03e400b801608f2190c7b50641014e192805283f7337c31e40e181fa038206ac0d503f514c63da8c4a8a57) (q (ReplayFast.packedGroup 6 0x2bc0fe857716750156000802f0e360114163805512c625ac29e83451aee1edc493405584ae1c6c6e88045058e1edc25d8055068a062c48b891b05ca242a0c5c57709c901560008f11186e256a017c001005e0c4c1a3818b00a9064616488810e9e00d457c84bd0a15062e3b48683087e14bc28d87fb097615dc472402f800201540c8802f12da25ac3da81d101f300044b5834512c614f46bb8432805f01540e880010322062c441898f1316264448b83450f6a06a43c1828d06fa0dfc09d8035115a3254029821502fa0e8c404879f01f200ba0c5c19100aa062c4cf85f50435062e0c580011e22086e164874f096e12ec2ae89b2832301544a5893b03a200044a4818b8f6a0d146f681658aba062a032c21b02f90156069805505f20c1c189830300ca1c4c43087b7071d04461c4856680cb0e542c940558002190c1af860d0e260154032896312da24444b5895f01e60b24001894d0ee6226402c8ef906460e9c1a48927047e1b845ea81650b6a23740d782ae80cb000402a80d300ca220c4c781111321019602a864306be0644490865b00ca24da0c8c0550c860d7c38980d304861ed424880811a66064406683e08323244c29880f703223c9a1f0c22f078b1c4c30686830e8a19b41e282bd00e208fc0d78c63032e128a121c001123e033416480010b6a1edc49a40558002190c1af80d3129221bc4a0894b1276243449e840b0f6a03cc07b8b1500aa16a43ed89390c1a1c4c77c823f0646090c2f5435f80020f841af896312ce14f44b6896b0d9635dc3da8433924e06a402c894c86bf10cc1af8991133e27842fa8b1686bf0d1406987b50f0612441be837f027615fc0be835f0223245c4b884b901e604421afc21b12363ca4489421b819a2be418784ed06be086a219c0011e223a2c58b43e1800225244378af1128a252c49d890d127a102c1a287b501e614c462b878315fa144c16882d505a6100c13384330d690f4e0a181a71a7a08fa146c7b51bd908ce00089a5132224dc146899e84371d3c62b82cd059e122a000c6f90f1e293437585b900020f4a009c5f515b6168461b40018466000410d8013126e249c6c7822909762c745c1421b8002258c4c884bb1b1e08a46ea8b828027000400982c90436259c4cf84bb04522e0a10dc2c90b5e25b4084822913c2086a009c2c7129500061198001125a24c449189270bea30ea000c0d3002625044c589630002363c4a9410f831a00540d583e0800308dc4c480010a8e043a000c001122d004e6c780d31baa004c4b3894512ae076c25d867715b630dc24d8c71095a0bd2009cdd50a46004c2d782370aea2592087c1b114661a0c31b8b93021e32f22bacc3f096e038418845238aea363c291457592ce2514032891a8a473754119804f0bea004c2d78237188225944af86831521004e49d85231271000616580cd097626fc2bc857518b213b463882f50002004a2dec1d3044d16ee25d8ae08b730e541e9831318760c1a29acb810a6916be33b858a8b4f2c4418145a3860e164e19482c915fa0c4a28ac1cf040210721e9c3d30dee29fc28a8aa68acf06341f144a78a72116222fc00108290cbe303832f08ee164a1e3c911066224ea083c2e11b6902fe08380be861b24c457a899282430d04090412b859616b461b86b70ace31c40788603025607ac1e3845f0d5a0c341aa440b927612e449e431189762f5a02ac93b127a16b402a423d898230fa08ec4bb09d613a4648811d081608f208ec4bb192213ac14b81d70fe60472110c5a31922088210dc03f0e9d053e2fd8310806f12ec274840d09d6282424d874f05a200dc3f9882f029e086a0f8c0cb03e108ae253822a806f1d3442d80368b4712ec2d145a582fa208c005830e86231d3c188888101fe16ea1cec5f50d9e0e722d1c4eb029e344a1cec1d90c4d016e1ce805a8923124443745a195c61ba4644830f02f90bb6167848b05da18a22c5c1db097617d461f82cd059e1ba43148567091516264b885631ac5159e25d85791c0d159649e85851ac515666ce8c5a8aa337ac4a0453d92ce17d44b14525828615c42b54523897632e228dc4d30aba146a28ec43f1e0e36740b944ad8bee033a254c5a916b1128e2b88014893712ec63940f78b6e03da246c25b027d11fe2bc8c5488f73a240738d3a888712a423d400980120fc41b9407f80fe16921e0c15b05e10e4e3b483930a3e110c1e085e288e711c4008835b86b6050c470446b8ce2264211ac473046906f60de807088c32fdc59e8308889b06c429e8224811f023c2b343ef887e14bc3b4871f0d0611ac7838c17042e115c1f7804e88970ca42d687a482d7007c1708c1513e6096c0b58389095634fc2f54445803e30544f9806d08f50286303861501410f9e2a0823f175e0b0c37181bb07cd107634d82308803288c3e5808687671d6430a861308890e463ad87cb01b50d8623886c4853f0a7c4db435b827a0d3c60a8144869f11e430986be867b1d64309814506d90cbe1298361031a15944e6432588ee164c6d1834e86471ca430680ab0d7e11dc23c8471031a005411cc8dd027d04860d885470241078608d808f065d06b635f8ef908e201c2069c33d01a606b40f0861a81a706b419e831f01a60b1404a41e78aee065a04ac04d0d3602541408238835b3c54226830681a71b740694121809a) (ReplayFast.packedGroup 6 0x11e006804703ba0004067898e808f000407c800d09be011c4d28897126e118c0ed8a9d1a660edc103881f03222e7a023c00d03ba033c023415b9d863672052c7810afa361c2bd8d3302fa07ac0ed8d7705161d241d28c95148209fc05285b110c5011e00081dd01f2119449a8ec50a5218ac3a4874b1e2217d42fc85f7081216d469b81e1008e056a0f0c001090e12042ab85ad03a225e2023c00108ca24d4006826b008e08b20adc00102b6224c10a817d101220541478383014a0eb41aa87a1052609120eec1910019068e36b8a9d0daa085440782b3040e07ac36581db044e32b464a82030efe09fc1b185b107350646364818b8d0602f465e8dfa8307101410a85f5101e18a41448409008f011c34184a6827b0e9c5d540f9800203e44a4800d027a055e0ab87808203285c080862282af15cc0a8c807025a1eda0a0c1af022104f600080f90d0a252408dc6c9068a1c4c6d340f98002252400680f9019f033c3c040f9800225241a287131059033e2b980bd8d0614e45198ba7009e188c26b8745057a005204ac09503c10176389832280a30d9c4e68755017a2032017c09515a10036069805d005e003417e82f906260144339838f0be60c1c56880950606033c3a784bb0aba316c2b980cd13da188427840cf8626031e57e8328812b0b141a0809480fb2b443648ded0f0215742b98c5a80bb00bc2c3405180020bf418382f9068e01442c3807d00ba0df40ee82f080fb0004026834680bb30cc25d855d1d32316c1818573019a2b6c25f848b09e1014617e85f3018d01361bf8c86807f1c3414a402f805e258c0068965007e24ec028804d12da00044b58045068a258c6bb80c3124d015669888d90f6a34cc04980030b5a2a74448817d09a20dcc14783f10a2d0136000896b0f6a19c443b8d3300462c5c3a6804d02a1014649d811b078d01361bf89f10f0900be0178045001a2e0412b84bb162e0b1a025c13d17aa0d6a017c00d005e012c4c8804d12e200044c787b51106014408580d101f10146000898f0102220c48b80cd045e01442b9823f0f0204ec27882630d3e1972028c55d18b50136000898f0f6a262444184b901023c9c2fe85ff009a245c08d8531176e01740678821082613b2026c7b5010212e41988d450a622edc22f404b801a012c02880550ce219dc0264055801a00bc02580510282015403e899880ab046c00687b5102e34cc0408055009a17cc0118151992a1342026c547125e1a6c02683a908b210dc5568a32828300044cb807d8be63a6461d855c80a300bc025811b0a8e0034028807d0cde050470d407d80fa26644f08d7280fb1ed456d881700aa05442f9807c82a3151c497869b028301340a887b682370c7c15086ed1466017c5684051800200344cb85f31d162c5c017404b805e0034069804b00a2386c33889191332221c06687b505922b041be837f01fa2e040c8899280a3012c0288897133224842f982c90e9e12fc25e8aaf15b60a5c0ee8813177a081a025c0011126247c4cb80cd0ce217cc164874f18de2b6c44084bd16f60c3c0ed81dd052e1f240258157040e0cfc56b84f080a31ed440b805080cb14bc62d85ef19ae3672028cd3301022b6c03e87490e9617cc02888cd00ca246203ecd330102204c0be830f05da1d3a017c0011282252c0068943005e25243da807d01f215dc25d800110de2524016848481f3157474c407d800200344a48943128200bc03e80f901fb2b4416287b70d922f5437f88e103460c8207cc00d0aa214bc4a1856d1282013c2958eed08561bfc22884091c221b243a189ad057a2ab42ac407d800225044a189490aa21ed446c80930ada21bc1a28de7027623f43c187a10f3e193c2c0826d063900be00089490f6a21bc49e840b1952310c04284d10dae060c47e400d805e038400640138ae6079a006c0f900260c1c17c802f00020ca418983470716000416486830e261a7c5198e99078a19b42b985a9192215bc0a68afd0bf217dc00682b910661fd425c800300a201f458040f980260e542d140c79e4e0ca2009c02f00261c6c02286830a8e35ec3a2873d13ba09f455885e680270004009896b12da1ed449d802f01f20004389896b0f6a1a0c5198e1f0e7901563da867703b62b6c6998081076e302c0be848b0545004e01780e10025012604283428027012402a8013005e042c07e80c713221ed408d40fd805e151c34187130c1a01341d48459087203f2063c6830e26042c08d87b50e7a28cc74c83c5112e25ec49b86c917aa15cc2d48b011aee053406385f70006050208dc217078901260008e8b002601540698713005e042c34187b7009103f655e8ba90851012600082c9131e224c23289351d8a1d3c60583a50f92012411682b10e890156009802f000225244a587b510de042c06883c4802700bc0c580d30236004c07e8054842f124406840138002267407e801283531574269851e802700044c788930a66119449a80130b16256c2ae84d30725046e0d4818b005e046c02ac055046506a6000818b005e25e44ce8f111d16034c0d4811b875210f408d41a98002263c4498465126a3b142c58d77187e1b3436782cd09aa18a416c84e702be2c6a0c5c18b1295038662f868301c2188c10b418b805e00044a480558f6a00e409d402f800200bc12b82c7008a374402a83470626))))) (q (q (q (ReplayFast.packedGroup 6 0x4788428380023a7a139c0011d4109be0008ece84db0004753426b80021eca129c00108c909160008d4c84870004449423380022672116c001068d089e00089488437000448f4215800225aa109c001132d083e00089a4841300044bc41eb80021bf20f3c001131d062e0008934830b00044ad40558996062c025818d09ba015207ec001060e0dbc1a3403f8dae0612010c03f01fa01140108b811de6079c12b8c4112e1079e08480fd800200fc4c789910f6a00840f381eb01fa1622102cad1134e02f207ec001007e263c0f381eb12e213044c885ad0f6a00844c488830f3e1c2c07e892d1de62e6419c874e83d700040f3803f131e264401081eb0ac62e044c583450f6a1e7c3c0854f0d5d07ae000803f131e250400680030236254a0f3c03f0042250400680010a7e263c4c887b50006254c0ee856309c61e7a0eec4cd03b9062e080804b11ba27341b4825305c201c423c858d002105fe5e3820f079104062c786e108e502960258369054a063424b805588ee0fd2023c50d172100fe01f8021058e011c0618045068a01542f98257165204246de8928808f00fc061804680ab01145c08257021236f44b9403f814a003402a8101007e252c0c58055014a00340c9817f12f500fe02a80a501fa00fa0edc6d70f0609b431341d58f6a07541bd8d6e83ab1ed46d986710be6008c26881bb875a28520c5c03f0042266402a80fd01490156006818b01520034010803f00aa1ed44cc899f12960d140528671112e000c4fc86e912ba075409b89210f6e1bfc4f482c908ba282c5de82728317008401f80550f6a252c5c080a512f636f4006853f13320d14708840900c104de2ef844d11b90186000800d0a721edc568802f026e141c2588d4d10da111a02ac03f068a003402a84cb0a4e01843c0857305bd018602a800d015200844c98943110e003402a8527014a0b1401f84df170211f409d866f0ae61d1418586ff0e6627a4143855300c1015601f834500422e0400684df031619c43c0881713f22b5c3c1826d0a6e01544a5847d133d015633880230aca015423e897483170294162803f0042003426f8887128626644c98973037616b40e5818a83770d1423e8d3302761e0c33785370e8a120c37f89e883172e042608061868a000c698874f1a6604ec54e82cf0af6062a01fc001014a00344d2803f037605fc0008021132e17cc338889312f2018453e86bb0f2e1e64287874d0986116a0ddc0010042265c33880a500c209ba0c0cad1026e1b240c040a98a7e15746c64061800210ac01089970be619c4006853915a204dc364889c807f00040108949014a003400089970ce217cc4d2803f00c202a40bfc06502a3269c56840a98002265c33885f3134a00fc03080a9020314fc05ec5390f6e2e9c47040a9800225e44e58d6280c300044cb89a50046224c74f826f0f3e1e840c3826100c20fe41648a67020101865338060814b008402381bb014a1ed449b81db13322ca43be8b2e814b06ec05e8047004200340528999126e386c001895d102e1a7c26f81e10152046c4bd40a983b617cc5f883b71a66130454e874f02fa02a442285ab0e21029602381bb017a00840068e1b102e02940bf85f30046079c470815083cf149c69981770356172426885e9153a14fa0d9c8e10e7905fe052800302362552052ce1b102e000c05285f3004605fc492892900aa07820bfce1b102e02942f9802303d6076c41a8409012634cc26f81e7153a06cc0be82070b66208c40f87a3001631440bf83630abd07ae0ed88350812386c40b805503cf14fc26681a38a7213f202ac5f309821d3c1678054814b000c497895503b60a2c0f081a3014906ee05e8047004200342b68943037624e40f3893d023600320f3c94b0f6a236449c886f03c213043a7852b17320b54169832c83c3133429f81dd8a4a3634403856919ae00520ddc94b0042250c736892283073c6c03840bd808e008400684df017a060c3da8232831705f40eb87d707b1060e1a28b811c3635dc435847d126102f61a280211296250c4a289231bce1ed4726879f057e08241028e1111521e0c4f487a1069a131a023c0010042252476280bd008d046e0328dfb0b321b8c161814b0376196447040bd8002265c05e893511262ca441a8489023502f6000869f017a24d20a8c065134e052e39f8064817b00044498b29106a31c45bc848906ea1012023c0011d8a00844a48001008e267449a89971126052c59440a99cc21042023c001133a265c49a8893059617cc61b8b29106a32145bc82f507da1b341ba80a9040e2dd414b40218002011c010898f0f6a08a44c8402180421c4c3db80bc804308a401040bd801a025629c80bc8043011c00680950f6a252c11982c50a72008204ac001001a2694788899d0306033c0a8809512f214fc0cc891e830700044a4800d126a3b1423281831aed02f634180bd031637ec141827d0e8a188c0d582128307000449a86cd0d9e0004449818305920f0452040478452011a080c3630e9d011e023810102af003429f815082971b3408dc2c902950406023800d0a7e02f2023c0470202000408d89a482030404023811b801a046c0ab4191898216b46b18a5d010a072c03f411b8d0a046a080c047001a00043db80cf0dfe358c4bc40f9827e0052067c6850a72214423a81010a39) (ReplayFast.packedGroup 6 0xb2c1048215042608cc2fd8afc819b0014006807300fa03342b9861701da252c4a18939127a24ec3da85ad0a6222445848ce3075e0ec4654842d038503b6076800312b903b600680cd0ae603b203ec00d00e6001403e8999129625744b684bb0d1e064c6e9899e80fb0034002807d044e0614039821509760b2c109868f032603ba03ec0cd0ae604144a1800d00e624ec49c886f0f6a1a3c2b98193128a044433a807d124504463da87810f0a0dec44a84d8820b0034076c68f03261ed40d98b3315a10336066800d00e61a3c0028193146603b44a58227127a16146cd40ed81da083c07cc95d12422e344b640ed862203b41658003042603be505823281db06144a78e6b1b35033600680398a5e17bc2f381af1b3a2a2415e8b54800b003401c808101fa003401c8005010305941278081035615c41dd814307a6067408282e0810319e431180cd035e0202066c6790c4601dc040ca890e7901de2aa8389032e0492020c0c911ba177a002c223007201dc020893d127200340288945000a1f6c4864005927a089c3da886f001a001449d840b0262310c0428343075a1c244f54041801a19e430285090082243411387b5127237541d6812307a101de03b80388083134c3b48533008101de006816500ee0824040821b04de1dca040ce99146615c42aa823f0c4619aa03bc1370f6a0594006805100060184501808112ae3a040a8894e800b14fc2668679078600142b88d5c8083146402081a880a319e417b86dd1d5a03ba01cc1a500a20bf403c8307007200340108017062606b41948021070202bc30b824f060612e42fd8a0b14a62b2435782cd059e121c1f5841480a300e40d2800d00a2252c4cc86170042267c08885fb126e19d40d6897b13c2282c16682cf1bfe27fc4f0897b041e25b4127892118060334529857f02f6105423383a080a300e40068051128600844a28111046e248a028c039034a00340108051110e084c4c989650f6a06b44b984b90a620b8c04080a3010a01ac0be4051834a00e40068021022208c40f58617049e014410d82090512062c1418233019a19d42fd80770e9e09ac66982cf1cc2121c20a4051801a00e40108111049e013c0d281eb0d1e08c430b80f900a219d4669823712ea246c25c85311602294c2b9840910e2114c076842b082a338c73085a9024e318c54440518f6a08c4501892910f60142127ce99036228cc2b48571047e0ad400a4231924e08dc4b340218c0e1b740258325031a00841ac88e1080e14942a0832f047d044634881110aaa2a2409a40398072088e4a5895d0006083a01cc1a5001a088c183831303fa08b41bb8205015e0bcc066878700720c0a111c1eb034a0034111822704260a240c282051ba608ca102c68f0dba064c5aa81ab0ae20b0c1024223801a1a3c3da822310de24ec4a18939127a102c6218085112a0d0c1318131047e25140d381928447000c3da8e8112aa21cc4a780511299081611f85ea83d706b400641b380062554492823712ad06b62ae8c5b035a155454441ad8aba316c5aa82c3047d0696039800c82230b141288a89035e065c08841938dba06ca029c053192a0e8c12785b10f3d055e29082a102f905460518053009103d607f80f4826f037c006411585ee22c463e41078aee12ec4df80d081f303342e080cf846e242a030c21500062532028c085010206947938bb7068500be2bb8ac901a1008602583590d821afc0d6834f04b211dc1c480f88033012c1fa847908ee0b843b8400d8042003400c822905f90066010800d008a02bc18382f91652030c1c7400d8032008403c8021001a025415781fd026e033c0ab830303320ca200cc0190cde008418382f9001a0bf42f98673071e1edc568802f05920a340fe820500c22d14122810700a2310419440519bf609e402f85990a72133c02882e1031a0aec694836c820f0b1429c82a70bce0c2c2a640bd9df2088a00cc021060e00340838019017a0ca404a82c90cb60e5462040bd851e003200cc021060e0be411680bd07020064602838e8033008417c82fd020e0c1c0c98021017a041c183800d0a4e0abc0fe8137059200646fd85990b3a0b143db8ad10d362d142348051074e063418a85c50402303c118405184f20e1c15b85e100a1006600685271532063400685270042132c1c082f9045a179c2e485ef022a06bc0a882a3003207aa151c2791b6a0acc1b541518546003208ac527026e179c6ce85ef0176045415881508567007417042b1858a0f5c20e81cf1b750a9e09b852709960b143db8ad10d36316c1858d9d031a0a9c0a882a3848e23720a8c36b19b22ada05ec02105f20bf40838307001a02f40a8819383260ca214ac539100e2e9c5198d8d035e013c2a684af17aa2fcc14a415182a2046c0fe4151871e0be43ba822c817b00340a880bc85271c5c3a14107801a041c0ab8094820f008414980af060e0be417e810716520e3a083c29300420abc0fe80618546003429f88071b1a2b4403081af0ad2105c2108071031a041a157c021051b0a3418342a38152003205ec0bd00190a862bd8780852b14e46c68807174e28cc60481af11c2013c19d8e78852700841168307001a14fc0ee836e851f0254067c0cf00190a36001822c80d70e8c5f5824e80030004035428b800215ba03bc00100ed0a260008e8a850f)) (q (ReplayFast.packedGroup 6 0x61410781e7042a17cc168874f097603aa029c509016226244c889531106014c075c3ad05a203b45a540b180fe03ac4cc896d112e25742f980b105a21d3c25d80ee81d701fc28480f1110e25544b280f51b6603ac06840f592aa0eb4168815501db048c52f80ec81e3024c0788671102e024c0ea80ef010903c602485f30ce2076c40b807f129a035c07787810f06160420140d78092193406b822e81df000c2ae83450a5e033403285ed015a0f6c1f340ed87ee0fe2075c4bb0aee08bc67480d3818a09d2058c5f30ce2204c3c08577010902b636481a10689021633885f303b61e043c18e1106f614dc206817d1656090203fc08500fe084c0c2820f014739b40c5407f810a386c284807f0f6a02a44ae82d1133226442f98937112e22243a784c909c22bd44e78299094a0eac13f8261053a002e413800a80ff021470d881700fe26644ae8991126e138416885f3041633344e7817f06322bd43a783ab094a0fcc05683fd04c216f414b407f810a386c40b85090152028c0dd8053125e05542ed82d1136a2c2c62385b1024601fc10180eb04fe316414e40a3819a000c265852710762554492823712ae2f54470814a810b000c29384cb107601f419a82c500c22e5420e80cd14e901f600181ef03ca37ec0de406180060b1419a8527099637640a487c30b32091c0db81ab15321d0c6db841c80bf11ac4cc40538376075468c8b0f05a20eb45858007111202c2028c153173901360018335076601343aa84db011611c4704404d80060cd41d982c50eba2fe4511821f08f2382420e404985ce000a020c38717a500be6218048801b14941558014800b16dc1d887a28007034c0028003058e00bc104800d0452084a006c25709820b24006402f800608a40028003058e011412b81a5062200bc02089651b622462020c3111d7e259c6d8891a805f00b413b81b10a8e28cc650805f079a0f8a016c1b10a8e28cc74c8ca100be172c4ee803310f1003602280ee8013357c48c40058212000e017800d001213d4004894b000a01f40d2831112da000c1a5800d005e010408a899f005a083c164804d112e15dc164874f05de0182004c0030696069403e802f0c8600140288009045a0c1c181831318320ca2004c00901f61ed43cd8209042a2c4410d4009862204dc24885ad14ba064404288910396226441c800901ea09fa028c003000a01f40d28311005e003430b8041022a01441838313015e014c1c040618aee03fc08e837d0f0d014e11683290b5a0e2c2bb82c901fe1d3c3c380f10aae0dfc1be812904d2075a028c00d0c2e01441138209042a08cc2d682c9146615cc18b8afc80a3042c3da8491042e24ec4b380a3153a014c0ab4003834a01f40178643000a000c07680f91baa0c4402881370b5a0644030859b1bda0412028c7b5020d000e006802f00a2001403e81a50242088c08580fd0622000c1218227030a082410a818b025608ca001c7b5042e000c49d4121801a048401741378622082449e89131b62257a030c061127503e610780f9129504be54481828223358c4da894e81f703ec3da82c9044d041e107826f01f50416107826f04d903ee3da820913a2086a076c307020a07f2064c52f087e05cc712407d801a00bc066807c80071ed40018873020e253203ec67906a21da430289bd002900be017807d000a003406481a5045a0c4c2bb8329060e03b4564830281db1a3c17e8079060e28cc74c81b1008203b41dd819501f60e040578017168a17ec39e805f17c503ee1dd868f0dba0d6413d86410846106411c40ed9d32151c347832909820bf40c9854d070202bc257844f081208b41898577079613bc1758786805f01f4002800d005e252c064897b01da04bc260820f0d1e01cc4b68577161226fc204892100ae12a474c40ed841e01cc4b685771806083c039896d0aee1a3c4bd8e9900821534257805708122c22064c07d01920012017c07d000a00340178227128604dc07640c980720032017c07d06960014006868f00e600bc1218213042a00e410485ad01921b740c98ad1107e05dc0c586ff0cea33dc6788e610856088402b8573081228cc13540c9801a00e410485ad00e6085425d821304860a0c11980c9031619d45058839085e10b424780fb0f4903260648ad100820b1446e8a89035e0f8c1d3826c8073033401c402f801a01cc03e80050f6a0444066802f026f03341dd800d025e06ac3da868f026219346f683710d920f8c41f82c3168a2b1409f81f708321902098c07312be08c42d686dd164620fa088c7b500e600e4076802f910e2594017897281db00e434781930f6a01cc07681111bda1b240938d6312ea08dc494411181922b4416287b711ba2a2437f813d0f4100e63478039022204c4027803d024a0f5446e4131807214bc039868f08ae30b421d828b002a0af40a041259d3206c455d8d9c822300e4297807301920b143db828b035e17540a040ed80b208c203ec0fd044601f400280ed044e24e4088893d019b06ac06641118f6a200a076c07d000a00340888073000606ac06682090426090c07686dd15a220fc0c586ff093904460d5818510e61ed40d2894d019a00bc4a740cd8b922d9a03ec07d019a07f2082c3130b2e08b2066c00d000a0c1c165868f00e6064c2ca407d801a1a3c039807d019a089c0c980ed830a) (ReplayFast.packedGroup 6 0x31fc37f840903da0bfc09981750ae608fc188811109d225b2021c003000a00ec0048043004a004c1a2813b0f0615cc0af8371008e013c029837900ae05dc0d385770af6259c0be896d0746044202bc6830c4635743a28245057a0b0c0388015092a0f72029c04912ba25344a78957124a254c298884303b2100a023c0030f6e04b4542404380121c4c1e28cb30d922f543c081af0ae615dc2f58b3112d9004e34180cd01920fbc6ce4009800602540218ad0800b00241098005030a0b440618047008a08cc12b80730025011e0c5867505a2015c10d8045046617ec12182570f2a011c10480530025015e00180450466095c03a80138ab60852004c003002600140228257013201bc337809300a201cc08483110012015c13b896505a215dc001825700e60424188874f09d217c42048ac31d7618e45d78071079a2eaa02bc3110cde19d449389290aee015a037c013000a01bc001808f1232026412b868f00e6259408483110aee25cc02bc0f31612102456e8056811f000c19b81b104ee292c1f28ce513ba32fc1e68b9b10621ce431c406f8006001402880130132011412b807302120c440378009189a023a004c2d10011023e4988a7912e901be50e8311011e253a028c03b0005004e02880131c3501460288005008a2e0412b806f12aa16ec4b2406f800a01140288b8104ae205c03783110e9e14b4168808f92ae253460f814e80df04240024051800a01140288993131225545c0825700de0b44029823d12e5014e293805280df00144aa825705a21d3c260897304ee0182019c00309e620ec03d83970c960a04228806f077e00cc4ee8435181e047a037c00309e620ec03d83970c9609f41f184fd08b2178439a87b080a7000c279883b00ea1d9c2e38a3d156628e41cb82c315ce05b47028103181e22e2028c0030026386c002804517020d1412b807500a2014c1748e11081201bc6b884f880df000c03a84f30ece171c293806f16ae20ec281808f0065014e70d80451702014a037c5c70a4e0fa45838b5680a7000c1d38075009e13cc12b85390c960f341238baf15ce05b4168874f098224a44b8820b16323842028c00300ea13cc492890f15ea082c37f8653085601441d38033145a149c108405184ae0fa43d8894f0b522d0a009c0c30009001e03a8002800b000c003820f030a084c00280990145001e0018013000e257444b8999000a026449b805112da12ec168805312f6127450586ff0232267a029c2d112da12ec04b8e5c80a301cc0024013800e25744cc800505a20b5c0d689e1141608144cf40078006001c02887b5000a185c04c801300de0c4450e81bb013615dc40d8ded0c9a13a4244805280df000c002830102221bfc037806d0732038c2ce82dd01b6141420f8a2310ce18bc3ae406f800601bc213841f025e288c31a886709ee0722037c003151215240378a610e7e1412037c0031512152431f81f51bf6295a009c0030f6a0144002809900e6026c03786ff024e01a43648a89057a1e040d7855518c6004c251406f8f6a26d2029c37902fa003c1d683a313d5001e001805300de01443da80050132001c027809b103615dc3268ded09760de405886c90d1e14bc5aa883f08ae0af425040b18c2e1a7c012865d09d1026e4b285d107fd025e34780cd0325001e3da81bb0a12042c1d68007136901be00280030996149c41d883d00de0e5c0fa8a89058606fc1428a2306ba219c124854b1b3a13ec54c89e30bd1014602487b5000a024c028894f00e6253429880971bda026c32640978006255404c8925046e08144ab40938006255433a80991249014643987b500a2253402980858aee19346f684bb04e2035c24484e880a706b40024051800600142658527107620f4001806f072e07d404c8a89058636940df81691446021c43340058006014c002804d830a083c10487db0076086a002c00300a600143da8999112e25ec4ae89910be619c4023803b1241011e16880f30e9e131426189d11aaa348c1d5820d012e0cb43278c230e0608aa017c3790f0d00160018053000a26444a989710fb600ec48b40058092014c0028999112e25ec4ae85f30ce20b4457e88c112da1d3c49b81db096e131426084c3008e083421882970ffa20140ef89f91b761b241a286d5009a05f41b8878502a60a42002c053000a02c4002808500a617cc338881703b623640ea802e800b0214029800512aa25cc4b280f705a20eb457e85f5022d001604280530be619c440b81db11b2008c01780eb000a13441bd80510f0900be4a78e81005e2532042c053010a024c058c955100625ca049c00300a60214338881703aa253c03a85ad1686243a042c00300a6133429f8dab010a25544b987db1231021600184cd0a7e014c18086710126205c0588085068a2fe403f40b1800636ac029894f121e14e44038501033e0304572407f800614e406e405380fe014c109818503ce08542f982d113ee084c1078e6d0316000c19a855d0076316c56880b7047d014e029807f0f6a26644b6895d132217cc16889f700a61ed44ae82d113222664338807f12da03b44e78937132217cc4ae82d10e9e03340588b130f6d03b64c889990be625b4168874f0ce20e9c058c003132217cc409855d112e14240778c5b0ae608fc3c3826305820dec2d2893680a7014c03f85090426))) (q (q (ReplayFast.packedGroup 6 0x5cc055818d02a2038c05e400b805201f4005800500a2010607580e102520ef40738147140a03ba014c07d001601145c08345000a03ac07083bd028e281407780e3000a0ef40a3823b0252011412b80290dfe1ec465f85cd04aa02d2014c6b10619002e0508029001601f4028809b008215dc25d87b5126e264444b8921133e2e0c42181b503b209d4053822e814300a4005805100fa013c02087b517fa1384204842b0a721142020c00b17020d14002834b0f06205c09d857b0afa035a014c07d00160d140208b8100a2013c04d81110f6a24dc4c889991242020c4cf884303b2074c3128dff0812103405089e112f627fc0148b1508ce07c40bd40a18a5e114421584e0813725b41188964808313340058b81068a01f429a8625081214fc0d1403f899a03ac0708301030605d450280a080170104005809b007e1ed4056403f80a201f44b689371322225c4cc8921010625ec2bb8b09160217cc207840d019603141a9862717e229942d5803f04fd02b6028802b122225b40cc895e8137001404cc09b080e038404580930031002e284804100fa0144002803b01321ed44b689371322225c4cc8921097617cc6a5874f199a204c11780cb014e122c005820681330014070807d0082056c044808b00a203ac3c080cd0a5e238400a80ad0bda05ac15d83db016502262b980648083001403e80410f6a24dc44b899903c2046c4bd849d0dfe0a5463b8dfa808301f400280eb01120c045fb80bf11c202643c086c90156021c07d81511cf6010204cc301013215cc14a40bf81c204cc1dd848c813300140758bf701c20144266804b013600640a980be8113046c002407d80fa0224002805101d6038405b812901ce03b2044c07d00a2001407080b700b2022404c81110f6a03d44f08897133224844bd899f058a067c27f80f3029e00c434d8113040226aa015c57700561e02044c0b701320d1408c87b5132226641628089085614bc0c04119800a01f402c809902232e041a2800506961e042c0857f102e1e0c06bc04903b6099c4c48991131639d47724099816e0014070808b011b03d4162810f035e2f54149408b877209640a3402b897615dc002834b0f0a13a4138802b0912035a03ec00501d6038405b814b026e040c08c816902ae01f412b8129077a00740a3808d038101f60ab8b81000a04dc0e7811100fa1ed4313899080fb01f402880b7000a03840bb80eb0222052c045811902d2055c0c28b810132245c4c8819912e106165c0800501d6163c23684490b5202644c484991321055e00280eb01c202dc0a5811902d201f45fb8045060101f600280eb016e04dc081807c82230d1402281108233048c0a8407d8a4e01f2088c111068a001408c814b026e05441808156822304441a2416d8b660ed43d141118996001408c80eb01c202dc0a5808b02a205b40b4841b08de31d2080c4cd000a03ac080808a8193163c2c68111019201c20c1c0eb099a1d72050c6150679000e050800282ff11ec00141778722000a0bac461000505ce14f800282db0ecc00141698802000a0abc24d000505560e28002829305240014153967a000a0a8c19b0005052e2a18002828f1644001413f85ba000a072c0e5000504f60ff800281ab03540014137828e000a099c1cd0005036606c8002825f0974001412d94c2000a095c8f1000504a651f8002810f021c00141279032000a045c08b0005048e1c680028243127c00140b38166000a08fc1e3000501260248402823b2884001411983d2000a08bc85300050456125800282230d5c001410d9776000a085c049073d041e6e18002820b34ec0014103984e000a07ecbf9000503ee45c800281f32df400140f5950a000a071c0e3000503c64db800281df0c2400140ed860a000a075c2db000503861c2800281bb0e5c00140db85fe000a064c1f5000502e60f68002816f0cd400140b1866e000a052c3010006026c203810c8147000c6d08b34813b249c33a8964801b08fc00182db00190046493867712c50036025809b080e004400684710a75026e001804b04b6227c30a8da10dc20d8201dc00309a60e1416d80a4800b001401d8051184100ee061803a8133000c04e8782812f1154001403b800a00ec02880958656086a030c8e117aa1d0a01dc00300c200ec00240938ad2128a030c2c5000a0c7c02884ff0ef61a6c030408f80062ebc6ec8a85172a0ab44f140898be627e428a865280c31ed43c1837100c1020e49b8333124101863a2808307bd007e00182c50996149c41d807d00c210745ca8c4f14ea007c0d5822504c900ee01d8c20809b1c5c3a0402f80060cd40444005805e08a4002402f800600bc02680050027038400940758a8a000a037c003080e079405c40438006181475d402f800a08a40018005001200ec00980430f6a25744bd89e1124225b4017899103e6013c029857701e613a42048add1925014e00186830c0a3aec56180710aaa01ba017c2d1005e30fc4cf402f801225b438983c5196615dc58086c91612032c0628ce9005e122a021c003000a00ec00980090d06010c30281f31d762b0c027807102de014c36487810ae6318c2d4806f0aee25b42e887a280df000c34186051d762b0c03881af034e065c311801500d30af4034405380061a0c3028ebb158601c45d781ff035e002441f8d5d0bae) (ReplayFast.packedGroup 6 0x36002800f01c20034005804704a5003600780051ba2002c337800d001e010c3028ac300e2053400288dd0022014400d804f0032004c0d7816f157604f400e87b512da15dc0138021027d009e005866f001a003c0218605158601c400288dd003603ac09c821906d238540c6401d80220c44002834b143a00742bb84e90076193200ec02f12d900660068035001d004600680df001d003600780051ba2006c005801900220144007800d08c61ed4027800501d604ec2bb80aa80330024007400d8036002c00c801100a2118c3da8c210019006600d800f00a2013c00280490031006e0028097001f003c0058045000a006c337805101d6038409483bd028e01cc07380ef027e04540e08b97057a1d12007c01b0016001400782130cea03e40c5400f8036002c00280f9001e1ed46928998801f003c005801b000a03e4018809d0aee12ec00e834b09d600a401380cb19da1e1401dc04b0f0100c600280e1001619bc02880eb004b029c0188a8900ea009409a8407028a0162018c1af00ed00963048c108043002c337800501d6030406d84f1081207ea00ec00b0036001407c80e10cde181c045812f043a1b74561811f182201c409e80bf0272005407883cf0099003e039801a801b0144012800b000a1a7c04c857701a233b43268ded001a122430f8271001d006e0058e1b0186002c70d82c5000a038400d866f0e8a052437f83a713d6017c005401b8016079c33882128017001401083bd028e04a4070800b00a203ac022801b01ce03bc0e08091057a05045448ec0803700840228005077a051c0948257001600c40b081891512006c00e80bb04be021c08a403181c203ac1f18abb05862f0c0e080ef01c6306a010c021001600c4028821b041e01ec01a403180a2008410d820f0016001407c82730076066401c82088043002c028800500421ed449080f9009e01cc4b68031133200d42bb84bb09d210240098c9307f625ea01ac081000900c601087b500a2002c00280f9010601cc4b68937124200d42bb84bb09d21024105868f0072337c018899e806b00843da80510016001407c808300e624dc4908099133e082c0d6803192da225c4bd89e100610086010800b00a2001407c8c20804300d4002800b004201f44b68039005d00860108053001500d601080df001500be028895f03322442011c0eb005e181417b86790dba1c4c0e38cdf00ba1afc3338bdb135a110a010c00b00a2001407c802109be021401480250112008c4cc8937133e25ec4f0820b006300c40a740238016001407c8021010a01440148025011201f407080eb0046264c4b9803518860b8c07b8b1100d616a43fb817d02f2098c572823f018217ac07681af07b62a245aa402380ce2ee42fd8af313f6008c0c3805a80cf24c44ba820b162212743ce806681130084005807d035902160108005001601f401dc03b014901f60288025000a0d2c042404b8912042a010c00b000a03e40108073013500de26683010306055409680c90a090086005800501f200dc4b2896d009604c4010404b8016001401c803a806f1a1c005402980a2248448c80cf1235003625d847e8017002c006803704110036028800b043600a410a8005001a011411982570976090c532814f1ba2084a01bc109001b002c0068037041e012c0058051043601ee0cc80130411012e005828704660144014821503ce028404a818b11022b8c1ce816500a2086c10a824304120a2407f827505b205640658ae4801b00dc306800501160384005820f00a2086c389800d007e01f410c81990412049c4dd40378016084c01b820f0506079c04f8273040202dc16282a9083900de002800b03ce17cc070820f00a2086c0068095033208240ad8037007e062c1058af514f61e64215831b01d206e201fc08b01c202dc0464037801600a4002821501c200340f385f30d3e34640b68089006d0036075804b02ba0032014c009007e002c10980290466014410d8243000a038403d83bd02120524104818b098203cc5c1849d0a260b4c16a87050a220cb203dc00b0052083c139800501c203ac05b8123020601560bb807a807f002c0148257041e0a0c0028213048602a4104802b093a062a015c0e1099a14fc02c814b0292051411a818c8053002c002805100320114107821b0332046c1044019808a001402a8101099a0774070803f003216342b08364801700a40058dd1000900a6005805100561ed44c88897124200a44cf80ad001225b42bb84bb014224dc42181d903a6034c11740ad8052002c028800501d6028402780ab80ae029e1dd83d28143001404bc0e101d61a1405b82c50536043c38e87448053001401580e10f6a002c075860d0e26196c77c800d00fa07e4014896d045e030407740299df200a40a880e317a901f60b5844480b303ac15280930ad5012630687131df237ec29c807f09ae1112015c00506960284053834502761e0c3f0815f00920164015857b12c6259c03e892680b3014405080a70092013c005813b0ae6069c02b404980a2002c1a287830276057c3f0800501c20d2c34280b700b2025c015857f0092098c08b80e70286051408e86230c1e2fbc0c78665088229d40a340a78016028432180050d3e18343898ef9014e0034015896d0322257a053c1d100150286004800a80fb0e7402440299df2)) (q (ReplayFast.packedGroup 5 0x29c031400d80060f1402387b715a203743118ab1034d002e0588e991466354404940098026000a003c009000700140018045000e01cc005816301b2038409483bd028e039c09f8115172e01a412f400b800a0bf4003800304ae01cc02283cb0701001e00282fd0006002c1948007005a030c181838f01e6082c1938041000a35540fe4007800a000c17c82fd008a0e042fd80af000e00341c7804f0ce614e444e8032801b030c001400b8212000e002800d00f2005c19485ad00060044189800f01d6002c37886f3021a169a005c00500f200340058003002e0ca42d68011062620fc5aa8b45057a00542598e990b4d005e00680030072003e002800d00220c4c25d82fd002e002e001800d0022001400583130aee1a3c6778cde801b0034007800301c203ac347824f00490036001800f001a00da007c005001a0ca4008831309720bf400780178702058c505401180e6000a007c205000500360d68003800a0be403c82fd001e004400b838f0ce6006400d800d000a0ca42d683130b4e022c07080eb016228cc74c810f000212cc2558003182601b4072401b800a003c00c8011002e01e400282fd05f20e3c33980e1024a013c006852f019a0384045815b00ca00542f68001087606bc038849308a1006600282fd05f2003c0088017071e19cc03c801906020034075829517ee37ec2ce80bf0586018200cc00505fa0be41c786730236003200bc00501c203ac03c803f01ea177c0a48017035e0e9c0c680190896171405b8ad10576316c2348106803302dc070812300a90046002800f00220c4c17e800509760bea008c005001e004419484c105f60bf2008c005000e0c0c0fe82fd00f2058c1d680110b060e3a008c0b7003d003e00282fd05f201e4007801901320e04008809901c203ac05b82c501ea177c0a4829b035e01bc0c680930d362b44551817f089215040904019800a003c18982fd05f217cc03c81fd02c600641c780c7000a0bf410583ad062a0c7c193803d06050066002800f06260bf417c85f300320ca425c8062803315743db8c5b0a82023a007c00505f201e417e800f013200ac1c080119a120e3a007c0050a7e01e417e81fd001e0e04271859e801f02a4180853f099a03f403f400d96d60e02005c22d000b0064005866f001e00340218605000a2b0c0388023035e038400885eb02e2059c09f810480230034005866f001e010c302800501f22b0c03880e100a2013c0088dd102de04f40d78abb002603ac5ec854d1c2a2a541e78dac80330034005866f001e010c302800501f22b0c03880e100a2013c0b7813d18fe2d5405c83cf0272028a008c00f006a) (q (ReplayFast.packedGroup 2 0x8a403c4001800a002c00483290b5a001c18985a7000a00341ca8003001600241948007062602c451980011aa22bf45588163096a0384087400d800a002c00483290b5a001c18985a700061c4c65986e30d061edc095866d0219002e002800b000e0c4c00483290972000c34183c5072a0034027812b00ae) (ReplayFast.packedGroup 1 0x3000219e430280050eca1a8c4de8424800b001403c80090652002c2d680070626000400180d50b4d002e00080530005000600280030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458062 : (runProg 6 (evenMask 217) (s2458062,get4 s2458062 0) p2458062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h32 h44 h58 h59 h61 h91 h96 h100 h112 h120 h122 h125 h128 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u104 := (R u120 (R u112 (R u100 Z2054 100) 112) 120)
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2458062 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,(R u1 Z5 1),(R u1 Z5 1)⟩,Z898,(R u65 Z1679 65),(R u57 Z2505 57)⟩,⟨⟨(R u71 Z301 71),Z3922,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1102 70),(R u6 Z1912 6),(R u120 Z2678 120)⟩,⟨⟨Z513,Z4010,Z513,Z513⟩,Z1312,(R Z2166 u122 122),Z2817⟩,⟨⟨(R u7 Z701 7),Z4135,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1502 u32 32),Z2348,(R (R (R Z3179 u58 58) u61 61) u190 190)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3641,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z951,(R u100 Z1730 100),Z2557⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3942,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1146 71),(R u7 Z1974 7),Z2701⟩,⟨⟨Z578,Z4031,Z578,Z578⟩,(R u27 Z1377 27),Z2220,(R u120 Z2840 120)⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z4165,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,Z1525,(R u112 Z2371 112),(R (R (R Z3233 u59 59) u61 61) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3816,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1022,Z1784,(R Z2593 u122 122)⟩,⟨⟨Z421,Z3966,Z421,Z421⟩,(R u120 Z1202 120),(R u57 Z2076 57),(R Z2748 u125 125)⟩,⟨⟨Z619,Z4056,Z619,Z619⟩,(R u96 Z1418 96),(R u100 Z2264 100),(R u120 (R Z2908 u104 104) 120)⟩,⟨(R u65 Z824 65),(R u96 Z1570 96),(R u112 Z2411 112),Z3323⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3900,(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1054 u69 69),Z1869,Z2639⟩,⟨⟨Z463,Z3984,Z463,Z463⟩,(R u121 Z1260 121),Z2122,(R u120 Z2782 120)⟩,⟨⟨(R u70 Z661 70),Z4114,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1466,Z2304,(R u121 Z3027 121)⟩,⟨Z868,(R (R u96 Z1636 96) u128 128),(R u112 Z2465 112),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3524,(R u1 Z16 1),(R u1 Z16 1)⟩,Z905,Z1693,(R u121 Z2522 121)⟩,⟨⟨(R u71 Z309 71),Z3928,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1116 7),(R u6 Z1924 6),Z2682⟩,⟨⟨(R Z526 u91 91),Z4014,(R Z526 u91 91),(R Z526 u91 91)⟩,(R Z1320 u122 122),Z2170,Z2821⟩,⟨⟨(R u71 Z714 71),Z4147,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1510 96),(R u112 Z2357 112),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3651,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z975 u148 148),Z1744,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u1 Z377 1),Z3946,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u71 Z1153 71),(R u71 Z1997 71),Z2707⟩,⟨⟨Z596,Z4038,Z596,Z596⟩,(R u27 Z1384 27),(R u100 Z2251 100),Z2845⟩,⟨(R u112 Z772 112),(R u27 Z1545 27),Z2382,Z3257⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3821,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1031,(R u100 Z1828 100),Z2606⟩,⟨⟨Z433,Z3970,Z433,Z433⟩,(R u57 (R u27 Z1220 27) 57),(R u57 Z2083 57),Z2753⟩,⟨⟨(R Z628 u69 69),Z4061,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1425 u91 91),(R u112 Z2268 112),(R u57 Z2926 57)⟩,⟨(R u65 Z832 65),(R u96 Z1614 96),(R u112 Z2415 112),Z3351⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3904,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u6 Z1067 6),Z1880,Z2644⟩,⟨⟨Z474,Z3994,Z474,Z474⟩,Z1274,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2786⟩,⟨⟨(R u70 Z670 70),Z4120,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1477 u125 125),(R Z2323 u125 125),(R u121 Z3039 121)⟩,⟨Z876,(R u1 Z1644 1),(R (R u112 Z2484 112) u128 128),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3598,(R u65 Z22 65),(R u65 Z22 65)⟩,Z925,(R Z1715 u36 36),(R u121 Z2529 121)⟩,⟨⟨(R u71 Z313 71),Z3934,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1124 7),(R u70 Z1941 70),(R u120 Z2686 120)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4021,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u27 Z1336 27),(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z2830 u56 56)⟩,⟨⟨(R u71 Z723 71),Z4152,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1514,Z2361,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3668,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z999,(R Z1768 u36 36),Z2579⟩,⟨⟨(R Z391 u137 137),Z3952,(R Z391 u137 137),(R Z391 u137 137)⟩,Z1163,(R u71 Z2003 71),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R Z604 u5 5),Z4043,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1391,(R u112 Z2255 112),Z2850⟩,⟨(R u112 (R u96 Z784 96) 112),Z1550,Z2396,(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3854,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1037,(R (R u100 Z1847 100) u104 104),(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z442,Z3976,Z442,Z442⟩,(R u57 (R u27 Z1229 27) 57),(R u121 Z2100 121),Z2761⟩,⟨⟨(R u6 Z641 6),Z4081,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1451 u61 61) u157 157),Z2280,(R u121 Z2936 121)⟩,⟨Z847,(R u96 Z1619 96),Z2420,Z3375⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3908,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u6 Z1077 6),Z1886,Z2649⟩,⟨⟨Z481,Z3998,Z481,Z481⟩,(R (R Z1291 u58 58) u154 154),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u120 Z2791 120)⟩,⟨⟨(R u70 Z677 70),Z4125,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1481,(R Z2328 u125 125),(R (R Z3100 u122 122) u128 128)⟩,⟨Z884,(R u1 Z1653 1),Z2488,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3613,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z945 u91 91),(R u100 Z1722 100),Z2547⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3938,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1130 7),(R Z1952 u104 104),(R u120 Z2691 120)⟩,⟨⟨Z557,Z4026,Z557,Z557⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),Z2214,(R u120 Z2836 120)⟩,⟨⟨(R u71 Z730 71),Z4157,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u96 Z1519 96),(R u112 Z2366 112),Z3220⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3750,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1003,(R u100 Z1775 100),(R Z2588 u122 122)⟩,⟨⟨(R u65 Z403 65),Z3960,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u96 Z1194 96),(R u57 Z2067 57),Z2736⟩,⟨⟨Z612,Z4049,Z612,Z612⟩,(R u96 Z1414 96),(R u112 (R u100 Z2260 100) 112),(R u120 Z2892 120)⟩,⟨(R u1 Z804 1),(R u96 Z1562 96),(R Z2404 u48 48),Z3318⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3896,(R u6 Z259 6),(R u6 Z259 6)⟩,Z1045,(R (R u100 Z1851 100) u104 104),Z2623⟩,⟨⟨Z453,Z3980,Z453,Z453⟩,(R u57 Z1235 57),(R u121 Z2107 121),(R Z2776 u56 56)⟩,⟨⟨(R u6 Z648 6),Z4087,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1457,(R (R Z2299 u61 61) u173 173),(R u121 Z2943 121)⟩,⟨Z858,(R u96 Z1627 96),Z2425,Z3382⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3918,(R u7 Z292 7),(R u7 Z292 7)⟩,(R u70 Z1093 70),Z1895,(R u120 Z2674 120)⟩,⟨⟨Z496,Z4004,Z496,Z496⟩,(R (R Z1295 u58 58) u154 154),Z2154,Z2796⟩,⟨⟨(R u7 Z694 7),Z4130,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1490,Z2336,Z3158⟩,⟨Z894,(R Z1661 u161 161),(R u57 Z2497 57),Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3519,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u27 Z900 27),(R u65 Z1682 65),(R u57 Z2506 57)⟩,⟨⟨(R u71 Z302 71),Z3925,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1103 70),(R u6 Z1914 6),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨(R Z521 u91 91),Z4011,(R Z521 u91 91),(R Z521 u91 91)⟩,(R Z1317 u122 122),(R Z2167 u122 122),Z2818⟩,⟨⟨(R u7 Z703 7),Z4137,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1505 u32 32),(R Z2351 u48 48),(R (R (R Z3180 u58 58) u61 61) u190 190)⟩⟩,⟨⟨⟨Z35,Z3642,Z35,Z35⟩,Z954,(R u100 Z1731 100),Z2560⟩,⟨⟨(R u1 Z370 1),Z3943,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1148 71),(R u7 Z1976 7),Z2703⟩,⟨⟨Z579,Z4032,Z579,Z579⟩,(R u27 Z1378 27),Z2221,(R u120 Z2841 120)⟩,⟨⟨(R u96 Z768 96),Z4166,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1526,Z2372,(R (R (R Z3234 u59 59) u61 61) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3817,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1025 u5 5),Z1786,Z2594⟩,⟨⟨Z424,Z3967,Z424,Z424⟩,(R u120 (R u96 Z1204 96) 120),(R u57 Z2078 57),(R Z2750 u125 125)⟩,⟨⟨Z622,Z4057,Z622,Z622⟩,(R u96 Z1419 96),Z2265,(R (R u120 (R Z2909 u104 104) 120) u128 128)⟩,⟨(R u65 Z826 65),Z1575,(R u112 Z2412 112),Z3324⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3901,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1057,(R Z1874 u5 5),Z2641⟩,⟨⟨Z466,Z3987,Z466,Z466⟩,(R u121 Z1261 121),Z2124,(R u120 Z2783 120)⟩,⟨⟨(R u70 Z664 70),Z4116,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1468,Z2306,(R u121 Z3028 121)⟩,⟨Z872,(R (R u96 Z1637 96) u128 128),(R u112 Z2468 112),Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3545,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u27 Z907 27),Z1698,(R u121 Z2523 121)⟩,⟨⟨(R u71 Z310 71),Z3929,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1118 7),(R u6 Z1925 6),(R u100 Z2683 100)⟩,⟨⟨Z527,Z4015,Z527,Z527⟩,(R Z1321 u122 122),Z2183,Z2823⟩,⟨⟨(R u71 Z717 71),Z4148,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1511 96),(R u112 Z2358 112),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3661,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z976 u148 148),Z1746,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u1 Z379 1),Z3947,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1155 71),(R u71 Z1999 71),Z2713⟩,⟨⟨Z599,Z4039,Z599,Z599⟩,(R u27 Z1385 27),Z2252,Z2846⟩,⟨(R u112 (R u96 Z775 96) 112),(R u27 Z1546 27),Z2393,(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3823,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1032,(R u100 Z1833 100),Z2607⟩,⟨⟨Z434,Z3973,Z434,Z434⟩,(R u57 Z1223 57),(R u121 Z2093 121),Z2758⟩,⟨⟨(R Z632 u69 69),Z4062,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1428,(R u100 Z2269 100),(R u57 Z2927 57)⟩,⟨(R u65 Z837 65),(R u96 Z1615 96),(R u112 Z2416 112),Z3352⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3905,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1071 6),Z1881,Z2645⟩,⟨⟨(R u27 Z477 27),Z3995,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1275,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2787⟩,⟨⟨(R u70 Z673 70),Z4121,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1478 u125 125),(R Z2325 u125 125),(R Z3050 u91 91)⟩,⟨Z878,(R u1 Z1647 1),(R (R u112 (R Z2485 u104 104) 112) u128 128),Z3425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3602,(R u65 Z23 65),(R u65 Z23 65)⟩,Z928,(R Z1716 u36 36),(R u121 Z2531 121)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3935,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1126 7),(R u70 Z1949 70),(R u100 Z2687 100)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4022,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u27 Z1339 27),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u120 Z2833 120)⟩,⟨⟨(R u71 Z726 71),Z4153,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1516,Z2362,(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3670,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1000,(R Z1769 u36 36),Z2580⟩,⟨⟨(R u65 Z396 65),Z3957,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1187 u32 32) u56 56),(R u71 Z2004 71),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z607,Z4045,Z607,Z607⟩,Z1395,(R u112 Z2256 112),Z2858⟩,⟨(R u1 Z798 1),(R u27 Z1552 27),Z2398,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3866,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1039,(R (R u100 Z1848 100) u104 104),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z443,Z3977,Z443,Z443⟩,(R u57 (R u27 Z1231 27) 57),(R u121 Z2102 121),Z2762⟩,⟨⟨(R u6 Z642 6),Z4083,(R u6 Z642 6),(R u6 Z642 6)⟩,(R (R Z1453 u61 61) u157 157),Z2281,(R u121 Z2937 121)⟩,⟨Z849,(R u96 Z1621 96),Z2421,Z3376⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3911,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1086 70),Z1889,Z2651⟩,⟨⟨(R u27 Z484 27),Z4001,(R u27 Z484 27),(R u27 Z484 27)⟩,(R (R Z1292 u58 58) u154 154),Z2145,(R u120 Z2792 120)⟩,⟨⟨(R u70 Z679 70),Z4126,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1486,Z2329,(R (R Z3101 u122 122) u128 128)⟩,⟨Z886,(R u1 Z1655 1),(R u57 Z2490 57),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3632,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z948 u91 91),Z1724,Z2548⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3939,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1139 71),Z1958,(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨Z574,Z4027,Z574,Z574⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),Z2217,(R u120 Z2837 120)⟩,⟨⟨(R u71 Z732 71),Z4159,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1520 96),(R u112 Z2367 112),Z3221⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3756,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1004,(R u100 Z1777 100),(R Z2589 u122 122)⟩,⟨⟨(R u65 Z405 65),Z3961,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u120 Z1196 120),(R u57 Z2070 57),Z2742⟩,⟨⟨Z613,Z4052,Z613,Z613⟩,Z1415,(R u112 Z2261 112),(R u120 Z2898 120)⟩,⟨(R u1 Z811 1),(R u96 Z1563 96),(R Z2406 u48 48),Z3319⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3897,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1048,Z1852,Z2625⟩,⟨⟨Z457,Z3981,Z457,Z457⟩,(R u121 Z1249 121),(R u121 Z2109 121),(R Z2777 u56 56)⟩,⟨⟨(R u6 Z650 6),Z4088,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1459,(R (R Z2300 u61 61) u173 173),(R u121 Z2944 121)⟩,⟨Z860,(R u96 Z1630 96),Z2427,Z3384⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3919,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1095 70),(R Z1900 u69 69),Z2675⟩,⟨⟨Z501,Z4005,Z501,Z501⟩,Z1301,Z2161,Z2797⟩,⟨⟨(R u7 Z695 7),Z4131,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1491,Z2337,Z3172⟩,⟨Z895,(R u65 Z1670 65),(R u57 Z2499 57),Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3521,(R u1 Z10 1),(R u1 Z10 1)⟩,Z902,(R u65 Z1684 65),(R u121 Z2516 121)⟩,⟨⟨(R u71 Z303 71),Z3926,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1105,(R u6 Z1915 6),(R u120 Z2680 120)⟩,⟨⟨(R Z524 u91 91),Z4012,(R Z524 u91 91),(R Z524 u91 91)⟩,(R Z1318 u122 122),(R Z2168 u122 122),Z2819⟩,⟨⟨(R u7 Z704 7),Z4138,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1508 96),(R Z2353 u48 48),(R (R (R Z3181 u58 58) u61 61) u190 190)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3644,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z972 u148 148),(R u100 Z1733 100),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u1 Z373 1),Z3944,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1150 71),(R u7 Z1977 7),Z2704⟩,⟨⟨Z580,Z4034,Z580,Z580⟩,(R u27 Z1379 27),Z2222,Z2843⟩,⟨⟨(R u112 Z769 112),Z4167,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1532,Z2374,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3818,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1027 u5 5),Z1789,Z2598⟩,⟨⟨Z425,Z3968,Z425,Z425⟩,(R u120 (R u96 Z1207 96) 120),(R u57 Z2080 57),(R Z2751 u125 125)⟩,⟨⟨Z625,Z4058,Z625,Z625⟩,(R u96 Z1420 96),(R u112 (R u100 Z2266 100) 112),(R (R u120 (R Z2910 u104 104) 120) u128 128)⟩,⟨(R u65 Z828 65),Z1576,(R u112 Z2413 112),Z3327⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3902,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1063 6),(R Z1875 u5 5),Z2642⟩,⟨⟨Z468,Z3988,Z468,Z468⟩,(R Z1263 u91 91),Z2126,Z2784⟩,⟨⟨(R u70 Z667 70),Z4117,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1475,Z2311,(R u121 Z3036 121)⟩,⟨Z873,(R (R u96 Z1638 96) u128 128),(R u112 Z2474 112),Z3412⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3548,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u27 Z913 27),Z1701,(R u121 Z2525 121)⟩,⟨⟨(R u71 Z311 71),Z3930,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1120 7),(R u70 Z1938 70),(R u120 Z2684 120)⟩,⟨⟨Z533,Z4016,Z533,Z533⟩,(R u27 Z1333 27),Z2185,Z2824⟩,⟨⟨(R u71 Z720 71),Z4150,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1512,(R u112 Z2359 112),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3663,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z977 u148 148),Z1760,Z2570⟩,⟨⟨(R u1 Z383 1),Z3948,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u71 Z1156 71),(R u71 Z2000 71),Z2719⟩,⟨⟨(R Z601 u5 5),Z4041,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1389,Z2253,Z2847⟩,⟨(R u96 Z777 96),(R u27 Z1547 27),Z2394,(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3824,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1034,(R u100 Z1839 100),Z2613⟩,⟨⟨Z437,Z3974,Z437,Z437⟩,(R u57 Z1225 57),(R u121 Z2096 121),Z2759⟩,⟨⟨Z633,Z4079,Z633,Z633⟩,Z1430,Z2276,(R u57 Z2928 57)⟩,⟨Z840,(R u96 Z1616 96),(R u112 Z2418 112),Z3372⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3906,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1074 6),Z1883,Z2646⟩,⟨⟨Z478,Z3996,Z478,Z478⟩,Z1277,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2788⟩,⟨⟨(R u70 Z674 70),Z4122,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1479 u125 125),(R Z2326 u125 125),Z3052⟩,⟨Z880,(R u1 Z1649 1),(R (R u112 (R Z2486 u104 104) 112) u128 128),Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3603,(R u65 Z25 65),(R u65 Z25 65)⟩,Z931,(R u100 Z1720 100),(R u121 Z2532 121)⟩,⟨⟨Z315,Z3936,Z315,Z315⟩,(R u7 Z1127 7),(R u70 Z1950 70),(R u100 Z2689 100)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4023,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u120 Z2834 120)⟩,⟨⟨(R u71 Z727 71),Z4155,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1517,Z2363,Z3211⟩⟩,⟨⟨⟨Z88,Z3746,Z88,Z88⟩,Z1001,(R u100 Z1773 100),Z2583⟩,⟨⟨(R u65 Z399 65),Z3958,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u96 Z1191 96),(R Z2005 u104 104),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z609,Z4046,Z609,Z609⟩,(R u96 Z1412 96),(R u100 Z2257 100),(R u120 Z2886 120)⟩,⟨(R u1 Z800 1),(R u27 Z1553 27),Z2399,Z3265⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3868,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1041,(R u100 Z1849 100),(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z450,Z3978,Z450,Z450⟩,(R u57 (R u27 Z1232 27) 57),(R u121 Z2104 121),Z2770⟩,⟨⟨(R u6 Z644 6),Z4084,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1454 u61 61) u157 157),Z2283,(R u121 Z2938 121)⟩,⟨Z854,(R u96 Z1624 96),Z2422,Z3378⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3912,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1089 70),Z1890,Z2656⟩,⟨⟨(R u27 Z490 27),Z4002,(R u27 Z490 27),(R u27 Z490 27)⟩,(R (R Z1293 u58 58) u154 154),Z2147,(R u120 Z2793 120)⟩,⟨⟨Z682,Z4127,Z682,Z682⟩,Z1487,Z2334,(R Z3102 u122 122)⟩,⟨Z889,(R u1 Z1658 1),(R u57 Z2493 57),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3633,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z949 u91 91),Z1725,Z2551⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3940,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1142 71),(R u7 Z1971 7),(R u100 Z2693 100)⟩,⟨⟨Z575,Z4029,Z575,Z575⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),Z2218,(R u120 Z2838 120)⟩,⟨⟨Z735,Z4160,Z735,Z735⟩,(R u96 Z1522 96),(R u112 Z2368 112),Z3231⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3757,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1013,(R u100 Z1778 100),(R Z2591 u122 122)⟩,⟨⟨(R u65 Z408 65),Z3962,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u120 (R u96 Z1198 96) 120),(R u57 Z2072 57),Z2745⟩,⟨⟨Z616,Z4053,Z616,Z616⟩,Z1416,(R u112 Z2262 112),(R (R u120 (R Z2906 u104 104) 120) u128 128)⟩,⟨(R Z814 u145 145),(R u96 Z1564 96),(R u112 Z2409 112),Z3320⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3898,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z1051 u69 69),Z1860,Z2632⟩,⟨⟨Z459,Z3982,Z459,Z459⟩,(R u121 Z1251 121),Z2112,(R u120 Z2780 120)⟩,⟨⟨(R u6 Z651 6),Z4089,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1462,(R (R Z2301 u61 61) u173 173),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨Z863,(R u96 Z1634 96),Z2434,Z3385⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3920,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1099 70),(R Z1901 u69 69),(R u100 Z2676 100)⟩,⟨⟨Z504,Z4006,Z504,Z504⟩,Z1303,(R Z2164 u122 122),Z2804⟩,⟨⟨(R u7 Z697 7),Z4133,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1499,Z2339,Z3173⟩,⟨Z896,(R u65 Z1673 65),(R u57 Z2502 57),Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3522,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u27 Z903 27),Z1687,(R u121 Z2519 121)⟩,⟨⟨(R u71 Z308 71),Z3927,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1110,(R u6 Z1923 6),(R u100 Z2681 100)⟩,⟨⟨(R Z525 u91 91),Z4013,(R Z525 u91 91),(R Z525 u91 91)⟩,(R Z1319 u122 122),(R Z2169 u122 122),Z2820⟩,⟨⟨(R u7 Z706 7),Z4139,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1509 96),(R u112 Z2356 112),(R (R (R Z3183 u58 58) u61 61) u190 190)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3645,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z973 u148 148),Z1736,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u1 Z376 1),Z3945,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u71 Z1152 71),(R u7 Z1978 7),Z2706⟩,⟨⟨Z590,Z4037,Z590,Z590⟩,(R u27 Z1383 27),(R u112 Z2250 112),Z2844⟩,⟨(R u96 Z771 96),Z1534,Z2380,Z3256⟩⟩,⟨⟨⟨Z141,Z3820,Z141,Z141⟩,(R Z1028 u5 5),Z1798,Z2601⟩,⟨⟨Z431,Z3969,Z431,Z431⟩,Z1216,(R u57 Z2081 57),(R Z2752 u125 125)⟩,⟨⟨(R Z627 u69 69),Z4060,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1421,(R u112 (R u100 Z2267 100) 112),(R (R u120 (R Z2911 u104 104) 120) u128 128)⟩,⟨(R u65 Z830 65),(R Z1586 u91 91),(R u112 Z2414 112),Z3328⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3903,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u6 Z1065 6),(R Z1876 u5 5),Z2643⟩,⟨⟨Z469,Z3993,Z469,Z469⟩,Z1269,Z2135,Z2785⟩,⟨⟨(R u70 Z668 70),Z4118,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1476 u125 125),Z2317,(R u121 Z3037 121)⟩,⟨Z875,(R (R u96 Z1639 96) u128 128),(R (R u112 (R Z2482 u104 104) 112) u128 128),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3550,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u27 Z916 27),Z1710,(R u121 Z2528 121)⟩,⟨⟨(R u71 Z312 71),Z3933,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1122 7),(R u70 Z1940 70),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4018,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u27 Z1334 27),(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z2829 u56 56)⟩,⟨⟨(R u71 Z721 71),Z4151,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1513,Z2360,(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3665,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z998,Z1763,Z2577⟩,⟨⟨(R u1 Z385 1),Z3951,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1158,(R u71 Z2002 71),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R Z602 u5 5),Z4042,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1390,(R u112 (R u100 Z2254 100) 112),Z2849⟩,⟨(R u112 (R u96 Z781 96) 112),Z1549,Z2395,(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨⟨Z188,Z3825,Z188,Z188⟩,Z1035,(R (R u100 Z1846 100) u104 104),(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z440,Z3975,Z440,Z440⟩,(R u57 Z1226 57),(R u121 Z2098 121),Z2760⟩,⟨⟨(R u6 Z638 6),Z4080,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1450 u61 61) u157 157),Z2278,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z845,(R u96 Z1618 96),Z2419,Z3373⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3907,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1076 6),Z1884,Z2647⟩,⟨⟨(R u27 Z480 27),Z3997,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1286,(R (R Z2142 u58 58) u170 170),(R u120 Z2790 120)⟩,⟨⟨(R u70 Z676 70),Z4123,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1480 u125 125),(R Z2327 u125 125),(R (R Z3099 u122 122) u128 128)⟩,⟨Z882,(R u1 Z1650 1),(R (R u112 (R Z2487 u104 104) 112) u128 128),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3610,(R u65 Z26 65),(R u65 Z26 65)⟩,Z937,(R u100 Z1721 100),Z2541⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3937,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1129 7),(R u70 Z1951 70),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z554,Z4025,Z554,Z554⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R (R Z2196 u59 59) u171 171),(R u120 Z2835 120)⟩,⟨⟨(R u71 Z729 71),Z4156,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1518 96),Z2365,Z3219⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3749,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1002,(R u100 Z1774 100),Z2586⟩,⟨⟨(R u65 Z402 65),Z3959,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u120 Z1193 120),Z2064,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z610,Z4047,Z610,Z610⟩,(R u96 Z1413 96),(R u100 Z2258 100),(R u120 Z2889 120)⟩,⟨(R u1 Z802 1),(R Z1558 u32 32),Z2401,Z3317⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3895,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1043,(R (R u100 Z1850 100) u104 104),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z451,Z3979,Z451,Z451⟩,(R u57 Z1234 57),(R u121 Z2106 121),Z2771⟩,⟨⟨(R u6 Z647 6),Z4085,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1456,(R (R Z2297 u61 61) u173 173),(R u121 Z2942 121)⟩,⟨Z856,(R u96 Z1625 96),Z2424,Z3380⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3917,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1091 70),Z1892,Z2662⟩,⟨⟨(R u27 Z493 27),Z4003,(R u27 Z493 27),(R u27 Z493 27)⟩,(R (R Z1294 u58 58) u154 154),Z2152,(R u120 Z2794 120)⟩,⟨⟨Z686,Z4129,Z686,Z686⟩,Z1488,Z2335,(R (R Z3104 u122 122) u128 128)⟩,⟨Z892,(R u1 Z1659 1),(R u57 Z2496 57),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3635,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z950 u91 91),Z1727,Z2553⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3941,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1144 71),(R u7 Z1973 7),Z2700⟩,⟨⟨Z576,Z4030,Z576,Z576⟩,Z1375,Z2219,(R u120 Z2839 120)⟩,⟨⟨Z739,Z4161,Z739,Z739⟩,(R u96 Z1523 96),(R u112 Z2369 112),(R (R (R Z3232 u59 59) u61 61) u191 191)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3813,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1019,(R u100 Z1780 100),(R Z2592 u122 122)⟩,⟨⟨Z417,Z3965,Z417,Z417⟩,(R u96 Z1200 96),(R u57 Z2074 57),(R Z2747 u125 125)⟩,⟨⟨Z618,Z4054,Z618,Z618⟩,Z1417,(R u100 Z2263 100),(R (R u120 Z2907 120) u128 128)⟩,⟨(R u65 Z821 65),(R u96 Z1569 96),(R u112 Z2410 112),Z3321⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3899,(R u70 Z271 70),(R u70 Z271 70)⟩,(R Z1053 u69 69),Z1866,Z2637⟩,⟨⟨Z460,Z3983,Z460,Z460⟩,(R u121 Z1252 121),Z2117,(R u120 Z2781 120)⟩,⟨⟨(R u6 Z653 6),Z4113,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1465,(R (R Z2302 u61 61) u173 173),(R u121 Z3026 121)⟩,⟨Z866,(R (R u96 Z1635 96) u128 128),(R u112 Z2462 112),Z3386⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3921,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1100 70),Z1905,Z2677⟩,⟨⟨Z507,Z4009,Z507,Z507⟩,Z1309,Z2165,Z2806⟩,⟨⟨(R u7 Z700 7),Z4134,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1500,Z2346,Z3178⟩,⟨Z897,(R u65 Z1676 65),(R u57 Z2503 57),Z3491⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458062 ok2458062)
