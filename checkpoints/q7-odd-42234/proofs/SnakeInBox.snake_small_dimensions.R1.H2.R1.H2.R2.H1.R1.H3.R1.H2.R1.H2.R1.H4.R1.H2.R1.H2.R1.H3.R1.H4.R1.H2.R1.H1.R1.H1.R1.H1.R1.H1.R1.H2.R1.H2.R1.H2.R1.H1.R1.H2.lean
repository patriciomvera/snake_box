import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2314783 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1711436585126035516) (lf 155653) (lf 155653)) (node (lf 29140078370853) (lf 11275378728) (lf 29140078370853) (lf 29140078370853)) (lf 4228358201) (lf 51133398294557)) (node (node (lf 1302673) (lf 3260687) (lf 1302673) (lf 1302673)) (node (lf 10994520702001000833058) (lf 15435874321) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 127007486173379) (lf 827491)) (node (node (lf 10671546515) (lf 3359035) (lf 10671546515) (lf 10671546515)) (node (lf 97318524526761) (lf 126459138850916) (lf 97318524526761) (lf 97318524526761)) (lf 7449731143) (lf 7047274597)) (node (node (lf 10537361557) (lf 3457381) (lf 10537361557) (lf 10537361557)) (lf 34638576115755) (lf 52232641372183) (lf 8523735143))) (node (node (node (lf 1597603) (lf 210015244632126) (lf 1597603) (lf 1597603)) (node (lf 56628003282983) (lf 16644087928) (lf 56628003282983) (lf 56628003282983)) (lf 5033730115) (lf 139103053717709)) (node (node (lf 1319057) (lf 3473689) (lf 1319057) (lf 1319057)) (node (lf 4094009381) (lf 136349643374616) (lf 4094009381) (lf 4094009381)) (lf 1044949476048404616) (lf 59930162520101)) (node (node (lf 119307817394327) (lf 3178821) (lf 119307817394327) (lf 119307817394327)) (lf 31339638579237) (lf 663629) (lf 16712016101)) (node (node (lf 4228112407) (lf 3375473) (lf 4228112407) (lf 4228112407)) (lf 105015911211163) (lf 999917878962077846) (lf 7315726417))) (node (node (node (lf 1122439) (lf 17249059068) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 14227767303) (lf 26940786663461) (lf 26940786663461)) (lf 14161633475) (lf 52232909938767)) (node (node (lf 14161207443) (lf 3178789) (lf 14161207443) (lf 14161207443)) (node (lf 3288719403) (lf 14630469684) (lf 3288719403) (lf 3288719403)) (lf 1679437) (lf 128108474179749)) (node (node (lf 32437673615379) (lf 3162451) (lf 32437673615379) (lf 32437673615379)) (lf 12819308695) (lf 14295916739) (lf 893029)) (node (node (lf 2214846489) (lf 3424633) (lf 2214846489) (lf 2214846489)) (lf 68723570860061) (lf 51133398278219) (lf 2056371))) (node (node (node (lf 9887797121271134814212) (lf 3514795) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 128105521160357) (lf 10200743953) (lf 128105521160357) (lf 128105521160357)) (lf 15369674949) (lf 1144036915530088606)) (node (node (lf 117108525670547) (lf 3162411) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 125358553464916) (lf 12819226795) (lf 12819226795)) (lf 14027432133) (lf 13208337187768711561254)) (node (node (lf 981871590655615122) (lf 3440987) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279119897) (lf 12544200348022960848916) (lf 139104127590605)) (node (node (lf 6644129827) (lf 3408255) (lf 6644129827) (lf 6644129827)) (lf 4228341807) (lf 122610245066907) (lf 140754200363192)))) (node (node (node (node (lf 286739) (lf 141304224653533) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 12483338298) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4228325409) (lf 8389369941)) (node (node (lf 1433735) (lf 3178773) (lf 1433735) (lf 1433735)) (node (lf 95669055742114) (lf 16912449553) (lf 95669055742114) (lf 95669055742114)) (lf 14564253893) (lf 6913024067)) (node (node (lf 1253401) (lf 3277117) (lf 1253401) (lf 1253401)) (node (lf 1466419) (lf 136354877866086) (lf 1466419) (lf 1466419)) (lf 14966989007) (lf 7047274537)) (node (node (lf 14832378013) (lf 3408231) (lf 14832378013) (lf 14832378013)) (lf 94902964506261946789871642) (lf 1540278906820018198) (lf 8523735087))) (node (node (node (lf 172037) (lf 1720444884026638398) (lf 172037) (lf 172037)) (node (lf 10847144907794593103878) (lf 17046741118) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 5570617411) (lf 9298154428528259072156)) (node (node (lf 1543675923) (lf 3195163) (lf 1543675923) (lf 1543675923)) (node (lf 11879686315) (lf 102265856147496) (lf 11879686315) (lf 11879686315)) (lf 1663051) (lf 13134568226422340206628)) (node (node (lf 119309428007061) (lf 3342661) (lf 119309428007061) (lf 119309428007061)) (lf 29140480991253) (lf 5839167571) (lf 1117020816129425576)) (node (node (lf 10805829783) (lf 3482023) (lf 10805829783) (lf 10805829783)) (lf 9224227824150619963546) (lf 119311441764505) (lf 1657385143260479568))) (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (node (lf 57727649128485) (lf 14630469639) (lf 57727649128485) (lf 57727649128485)) (lf 46734412128323) (lf 69825364451359)) (node (node (lf 1220629) (lf 3326245) (lf 1220629) (lf 1220629)) (node (lf 3154468903) (lf 16912449588) (lf 3154468903) (lf 3154468903)) (lf 7315497035) (lf 1044961022799544484)) (node (node (lf 10404224882845128286226) (lf 3424597) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12819161239) (lf 14430134419) (lf 8389501029)) (node (node (lf 270365) (lf 3539321) (lf 270365) (lf 270365)) (lf 8389107757) (lf 50033349713947) (lf 137454121795762))) (node (node (node (lf 1286277) (lf 3211529) (lf 1286277) (lf 1286277)) (node (lf 8560118009301034123428) (lf 426001) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 47834057990211) (lf 6376104017)) (node (node (lf 954848893111279748) (lf 3391789) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 16040583343) (lf 139652204838996) (lf 16040583343) (lf 16040583343)) (lf 15906480325) (lf 128108608643239)) (node (node (lf 2214830107) (lf 3342685) (lf 2214830107) (lf 2214830107)) (lf 66524279021593) (lf 121510330785989) (lf 130307430383788)) (node (node (lf 12013838499) (lf 3539327) (lf 12013838499) (lf 12013838499)) (lf 8523341855) (lf 8191345281055680184474) (lf 1153058409375531192)))) (node (node (node (node (lf 1204357) (lf 1153060609606910172) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 14362386518) (lf 125905692565667) (lf 125905692565667)) (lf 4094042145) (lf 68725718556749)) (node (node (lf 1695919) (lf 3162391) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 92369177608216) (lf 1417261) (lf 1417261)) (lf 15638143175) (lf 15504023779)) (node (node (lf 31338296188949) (lf 3375425) (lf 31338296188949) (lf 31338296188949)) (node (lf 3959840803) (lf 139654620758136) (lf 3959840803) (lf 3959840803)) (lf 16040714443) (lf 66527500738601)) (node (node (lf 1302559) (lf 3539303) (lf 1302559) (lf 1302559)) (lf 11584825526706189451290) (lf 122610110881991) (lf 140203773452463))) (node (node (node (lf 1220741) (lf 141304358756543) (lf 1220741) (lf 1220741)) (node (lf 127005338443943) (lf 10200743943) (lf 127005338443943) (lf 127005338443943)) (lf 97322144410151951708749891) (lf 6376087631)) (node (node (lf 1812127763) (lf 3490077) (lf 1812127763) (lf 1812127763)) (node (lf 11879686309) (lf 125355600674856) (lf 11879686309) (lf 11879686309)) (lf 6107521091) (lf 130307766132963)) (node (node (lf 7969822186296669536392) (lf 3293511) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11363464596172608782356) (lf 6107619411) (lf 7449894955)) (node (node (lf 12819095707) (lf 3391859) (lf 12819095707) (lf 12819095707)) (lf 4094124085) (lf 16711885013) (lf 1657385142991847472))) (node (node (node (lf 6198790635083801870468) (lf 3252619) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89464347790445215167578120) (lf 15435874311) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 11953868503918561476612) (lf 140202699612375)) (node (node (lf 46732801122323) (lf 3309863) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449468967) (lf 119859250413626) (lf 7449468967) (lf 7449468967)) (lf 6241755205) (lf 57731273482311)) (node (node (lf 120407194837147) (lf 3359063) (lf 120407194837147) (lf 120407194837147)) (lf 104465954029718) (lf 1744981) (lf 8389500973)) (node (node (lf 1335331) (lf 3391869) (lf 1335331) (lf 1335331)) (lf 95509714816837451367415836) (lf 12765570287405265141786) (lf 25233924152))) (node (node (node (lf 1679517) (lf 3195149) (lf 1679517) (lf 1679517)) (node (lf 8560118009301034107016) (lf 14227767313) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 12027736546106338197510) (lf 193520355475536)) (node (node (lf 47830836371475) (lf 3440943) (lf 47830836371475) (lf 47830836371475)) (node (lf 3288719405) (lf 136353804124246) (lf 3288719405) (lf 3288719405)) (lf 5436465227) (lf 127008828350631)) (node (node (lf 2214830101) (lf 3440993) (lf 2214830101) (lf 2214830101)) (lf 136901614182553) (lf 121510330671253) (lf 1040495)) (node (node (lf 15235080355) (lf 1106053) (lf 15235080355) (lf 15235080355)) (lf 12819325103) (lf 9224371956382669815962) (lf 17114816731)))) (node (node (node (node (lf 1335431) (lf 1153060608667254972) (lf 1335431) (lf 1335431)) (node (lf 1026915284114751620) (lf 15301910628) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1441185969377509408) (lf 139103053766869)) (node (node (lf 270353) (lf 3326231) (lf 270353) (lf 270353)) (node (lf 7315234859) (lf 117657945423896) (lf 7315234859) (lf 7315234859)) (lf 15638143173) (lf 15504007331)) (node (node (lf 10330428900450345582600) (lf 3506497) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1466515) (lf 8781650092566125297862) (lf 128108608659625)) (node (node (lf 6375612447) (lf 3457387) (lf 6375612447) (lf 6375612447)) (lf 105016045559963) (lf 122609976533143) (lf 139654017433774))) (node (node (node (lf 73735) (lf 1153061709118423230) (lf 73735) (lf 73735)) (node (lf 15503515811) (lf 425991) (lf 15503515811) (lf 15503515811)) (lf 15235326147) (lf 8523604055)) (node (node (lf 10134659219) (lf 3490079) (lf 10134659219) (lf 10134659219)) (node (lf 15906218149) (lf 139649252048936) (lf 15906218149) (lf 15906218149)) (lf 120410416439491) (lf 130307497681061)) (node (node (lf 32437673631771) (lf 3244363) (lf 32437673631771) (lf 32437673631771)) (lf 12819308723) (lf 6107586579) (lf 1630363545496010794)) (node (node (lf 14966841503) (lf 3539315) (lf 14966841503) (lf 14966841503)) (lf 33539064504365) (lf 1117012018962530456) (lf 679987))) (node (node (node (lf 237573) (lf 3350935) (lf 237573) (lf 237573)) (node (lf 101716168335525) (lf 16912449543) (lf 101716168335525) (lf 101716168335525)) (lf 125907840311491) (lf 140202699579599)) (node (node (lf 46732801187861) (lf 3424553) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702695) (lf 138550948364346) (lf 11879702695) (lf 11879702695)) (lf 14027432139) (lf 61029808136231)) (node (node (lf 120407194820755) (lf 3490135) (lf 120407194820755) (lf 120407194820755)) (lf 3825639449) (lf 51132995510293) (lf 8389501005)) (node (node (lf 6644080675) (lf 3506557) (lf 6644080675) (lf 6644080675)) (lf 138551150198956) (lf 122610379350171) (lf 141303956185273))) (node (node (node (lf 385041) (lf 3326221) (lf 385041) (lf 385041)) (node (lf 3959791659) (lf 14630469649) (lf 3959791659) (lf 3959791659)) (lf 14430101703) (lf 193520355377184)) (node (node (lf 118207768879251) (lf 3424565) (lf 118207768879251) (lf 118207768879251)) (node (lf 3288703017) (lf 126458467762266) (lf 3288703017) (lf 3288703017)) (lf 5302214727) (lf 1044962122311188646)) (node (node (lf 6241361941) (lf 3539297) (lf 6241361941) (lf 6241361941)) (lf 34638710399019) (lf 990909030104334484) (lf 7449927759)) (node (node (lf 29139809902627) (lf 1187973) (lf 29139809902627) (lf 29139809902627)) (lf 140200551866527) (lf 8389369947) (lf 2072701))))) (node (node (node (node (node (lf 286725) (lf 1711436585126035516) (lf 286725) (lf 286725)) (node (lf 55528357437477) (lf 425989) (lf 55528357437477) (lf 55528357437477)) (lf 4228358193) (lf 68725718605901)) (node (node (lf 1433745) (lf 3293455) (lf 1433745) (lf 1433745)) (node (lf 102816082665643) (lf 15436226662) (lf 102816082665643) (lf 102816082665643)) (lf 127008023044291) (lf 6778806339)) (node (node (lf 14429642899) (lf 3391803) (lf 14429642899) (lf 14429642899)) (node (lf 97318457409680) (lf 136354743648356) (lf 97318457409680) (lf 97318457409680)) (lf 7449862223) (lf 66527500755045)) (node (node (lf 12684861595) (lf 3506533) (lf 12684861595) (lf 12684861595)) (lf 34638576115739) (lf 1540282755446358086) (lf 7449927759))) (node (node (node (lf 873787397950718084) (lf 210015244501054) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003266595) (lf 16912449541) (lf 56628003266595) (lf 56628003266595)) (lf 5570601027) (lf 139103053717661)) (node (node (lf 1450129) (lf 3490073) (lf 1450129) (lf 1450129)) (node (lf 7315234853) (lf 138548666662936) (lf 7315234853) (lf 7315234853)) (lf 1044953874094915720) (lf 55531981545509)) (node (node (lf 101715094462601) (lf 3195205) (lf 101715094462601) (lf 101715094462601)) (lf 31339638579221) (lf 14027448525) (lf 136904835899561)) (node (node (lf 6375596055) (lf 3408241) (lf 6375596055) (lf 6375596055)) (lf 102816351084699) (lf 999917328870719638) (lf 7315726385))) (node (node (node (lf 1237127) (lf 17249059064) (lf 1237127) (lf 1237127)) (node (lf 31338833174565) (lf 14228185172) (lf 31338833174565) (lf 31338833174565)) (lf 15235375299) (lf 69825364451415)) (node (node (lf 12013756563) (lf 3195173) (lf 12013756563) (lf 12013756563)) (node (lf 3288719399) (lf 15301640244) (lf 3288719399) (lf 3288719399)) (lf 5436448843) (lf 130307497435301)) (node (node (lf 50029859659795) (lf 3227987) (lf 50029859659795) (lf 50029859659795)) (lf 12416508055) (lf 14295916691) (lf 1024109)) (node (node (lf 270367) (lf 3449251) (lf 270367) (lf 270367)) (lf 4094074925) (lf 51133398278171) (lf 1859795))) (node (node (node (lf 1286289) (lf 3547567) (lf 1286289) (lf 1286289)) (node (lf 128105521225897) (lf 10201735192) (lf 128105521225897) (lf 128105521225897)) (lf 125908377247941) (lf 1144036915530023070)) (node (node (lf 117108525703317) (lf 3195179) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040452267) (lf 126458065109076) (lf 16040452267) (lf 16040452267)) (lf 14832771277) (lf 13208364209916567142438)) (node (node (lf 981886983818403986) (lf 3490139) (lf 981886983818403986) (lf 981886983818403986)) (lf 3825541145) (lf 1531274456545656852) (lf 139104127590573)) (node (node (lf 87650737709102135901454371) (lf 3441023) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228341791) (lf 122610245001371) (lf 140754200232120)))) (node (node (node (node (lf 548883) (lf 141304224653501) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 14227767301) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4228259873) (lf 6241820701)) (node (node (lf 1695879) (lf 3227925) (lf 1695879) (lf 1695879)) (node (lf 102266259734699) (lf 16912621692) (lf 102266259734699) (lf 102266259734699)) (lf 15637995717) (lf 6913024035)) (node (node (lf 18143619768341) (lf 3162431) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959857203) (lf 138553901154406) (lf 3959857203) (lf 3959857203)) (lf 16040730831) (lf 66527500754985)) (node (node (lf 12684861589) (lf 3424615) (lf 12684861589) (lf 12684861589)) (lf 11584834534455804051498) (lf 1540282755446259734) (lf 69826438291535))) (node (node (node (lf 303109) (lf 141304358985951) (lf 303109) (lf 303109)) (node (lf 11342766243) (lf 1187847) (lf 11342766243) (lf 11342766243)) (lf 6644359235) (lf 1135028616360984732)) (node (node (lf 1812111379) (lf 3244315) (lf 1812111379) (lf 1812111379)) (node (lf 11611234469) (lf 116559507521576) (lf 11611234469) (lf 11611234469)) (lf 43435877294147) (lf 13134550210374361710628)) (node (node (lf 6789122479188201341064) (lf 3162439) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339638464533) (lf 6107603027) (lf 7449976907)) (node (node (lf 12819112095) (lf 3506545) (lf 12819112095) (lf 12819112095)) (lf 9224218816401005428890) (lf 16711885015) (lf 1657385143260479536))) (node (node (node (lf 9739988966106397196292) (lf 3195139) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 57727112224777) (lf 14630838362) (lf 57727112224777) (lf 57727112224777)) (lf 55530505150531) (lf 69825364418639)) (node (node (lf 29138736029715) (lf 3162407) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243499) (lf 17046683700) (lf 4228243499) (lf 4228243499)) (lf 5436448837) (lf 1062975421309026468)) (node (node (lf 10404368998033204142098) (lf 3473749) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465954128038) (lf 14698569923) (lf 7315693645)) (node (node (lf 270361) (lf 3187075) (lf 270361) (lf 270361)) (lf 8389107741) (lf 12765570287955625001034) (lf 2039929))) (node (node (node (lf 1417349) (lf 3227913) (lf 1417349) (lf 1417349)) (node (lf 8560081976655523119240) (lf 1187892) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 56630687883331) (lf 6376103969)) (node (node (lf 1237015) (lf 3440941) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 119861129461846) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15906611405) (lf 131407277777095)) (node (node (lf 1946378261) (lf 3318163) (lf 1946378261) (lf 1946378261)) (lf 12416524441) (lf 121510330785941) (lf 138554371571884)) (node (node (lf 15235063971) (lf 57349) (lf 15235063971) (lf 15235063971)) (lf 69823216705583) (lf 9224371956933029675162) (lf 17114833147)))) (node (node (node (node (lf 1335429) (lf 1153060609606910140) (lf 1335429) (lf 1335429)) (node (lf 125905692598437) (lf 14630469637) (lf 125905692598437) (lf 125905692598437)) (lf 1441185969646010416) (lf 68725718556701)) (node (node (lf 927837191354318982) (lf 3211543) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3288703019) (lf 10200973336) (lf 3288703019) (lf 3288703019)) (lf 14564253833) (lf 15369789635)) (node (node (lf 10330428900450345598996) (lf 3408193) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3959840787) (lf 139654889193596) (lf 3959840787) (lf 3959840787)) (lf 14966972615) (lf 8121032745)) (node (node (lf 2214846491) (lf 3359083) (lf 2214846491) (lf 2214846491)) (lf 11584834533905444192282) (lf 122610110881943) (lf 139654017630414))) (node (node (node (lf 1351813) (lf 140203773386943) (lf 1351813) (lf 1351813)) (node (lf 15503532199) (lf 10201653272) (lf 15503532199) (lf 15503532199)) (lf 13356277955) (lf 8523604059)) (node (node (lf 3422740499) (lf 3522845) (lf 3422740499) (lf 3422740499)) (node (lf 12685025453) (lf 126455112319016) (lf 12685025453) (lf 12685025453)) (lf 12175256455500821782594) (lf 128108474425541)) (node (node (lf 7969822190145161576584) (lf 3342663) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11363446580124630417428) (lf 5839151171) (lf 1630363545496207434)) (node (node (lf 14966579355) (lf 3424627) (lf 14966579355) (lf 14966579355)) (lf 4094124077) (lf 14564368537) (lf 1657384043480219696))) (node (node (node (lf 237585) (lf 3260675) (lf 237585) (lf 237585)) (node (lf 89464347826474012186542088) (lf 15436144742) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 11953940561512599404548) (lf 122610245099679)) (node (node (lf 29139004497941) (lf 3326247) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449600047) (lf 125356808634426) (lf 7449600047) (lf 7449600047)) (lf 7315497029) (lf 61029942616135)) (node (node (lf 120407060603027) (lf 3408215) (lf 120407060603027) (lf 120407060603027)) (lf 104465551376534) (lf 51132995625029) (lf 8389501029)) (node (node (lf 2617548835) (lf 3416479) (lf 2617548835) (lf 2617548835)) (lf 139100906021037) (lf 122610379350227) (lf 206716307046456))) (node (node (node (lf 1679533) (lf 3244301) (lf 1679533) (lf 1679533)) (node (lf 1400875) (lf 14228267092) (lf 1400875) (lf 1400875)) (lf 13893165251) (lf 1585318752055590944)) (node (node (lf 10256524826167014998022) (lf 3457327) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3288719401) (lf 138552827412566) (lf 3288719401) (lf 3288719401)) (lf 5436465223) (lf 131407143297191)) (node (node (lf 4093911069) (lf 3473761) (lf 4093911069) (lf 4093911069)) (lf 136351858360472) (lf 990910679573217476) (lf 909391)) (node (node (lf 15235113123) (lf 139269) (lf 15235113123) (lf 15235113123)) (lf 12819325087) (lf 1810525) (lf 17114816699)))) (node (node (node (node (lf 1597575) (lf 2089087) (lf 1597575) (lf 1597575)) (node (lf 1026915284316102788) (lf 15435874309) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1441184869865881632) (lf 121510733455517)) (node (node (lf 401425) (lf 3375385) (lf 401425) (lf 401425)) (node (lf 3288703013) (lf 119856968712216) (lf 3288703013) (lf 3288703013)) (lf 15637979273) (lf 1035953273856082082)) (node (node (lf 84122774184073) (lf 3522881) (lf 84122774184073) (lf 84122774184073)) (lf 12550824099) (lf 1712209) (lf 16712016103)) (node (node (lf 2080595991) (lf 3506539) (lf 2080595991) (lf 2080595991)) (lf 103916399648923) (lf 999917878962176198) (lf 7449976913))) (node (node (node (lf 188423) (lf 1153061708313116862) (lf 188423) (lf 188423)) (node (lf 15503581351) (lf 1105972) (lf 15503581351) (lf 15503581351)) (lf 13624729795) (lf 6376054815)) (node (node (lf 10403094675) (lf 3522847) (lf 10403094675) (lf 10403094675)) (node (lf 15906349229) (lf 12482723892) (lf 15906349229) (lf 15906349229)) (lf 113263389532354) (lf 125909316706469)) (node (node (lf 50029859676187) (lf 3342667) (lf 50029859676187) (lf 50029859676187)) (lf 12416606375) (lf 102157552558725185994768402) (lf 1630362445313294378)) (node (node (lf 8191210140627843104918) (lf 3252619) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504349) (lf 1794139) (lf 203416228479026))) (node (node (node (lf 368645) (lf 3416479) (lf 368645) (lf 368645)) (node (lf 92919941079177) (lf 16912539772) (lf 92919941079177) (lf 92919941079177)) (lf 125908377182403) (lf 140202699579551)) (node (node (lf 83417800140907063963435012) (lf 3457321) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819243183) (lf 139650460008506) (lf 12819243183) (lf 12819243183)) (lf 13758980293) (lf 13208364209916567371846)) (node (node (lf 120409073901723) (lf 3539287) (lf 120409073901723) (lf 120409073901723)) (lf 8120639541) (lf 1531274456545771588) (lf 8389500973)) (node (node (lf 2886000675) (lf 3539325) (lf 2886000675) (lf 2886000675)) (lf 138551150198940) (lf 121510733439131) (lf 141303956054201))) (node (node (node (lf 647185) (lf 3162383) (lf 647185) (lf 647185)) (node (lf 3154468899) (lf 14630920282) (lf 3154468899) (lf 3154468899)) (lf 15503843527) (lf 193520221159456)) (node (node (lf 10671562903) (lf 3473717) (lf 10671562903) (lf 10671562903)) (node (lf 3288703017) (lf 136354072559706) (lf 3288703017) (lf 3288703017)) (lf 6375989323) (lf 1071984270166769830)) (node (node (lf 6241624093) (lf 3375461) (lf 6241624093) (lf 6241624093)) (lf 34638710399003) (lf 990910679573102740) (lf 7449927727)) (node (node (lf 55528088969251) (lf 10200743941) (lf 55528088969251) (lf 55528088969251)) (lf 17114325167) (lf 6241869853) (lf 208915598770268))))) (node (node (node (node (node (lf 548869) (lf 1711436585126035516) (lf 548869) (lf 548869)) (node (lf 55528894308389) (lf 1089588) (lf 55528894308389) (lf 55528894308389)) (lf 4228358177) (lf 68725718605853)) (node (node (lf 1695889) (lf 3326223) (lf 1695889) (lf 1695889)) (node (lf 102815948431523) (lf 16643981329) (lf 102815948431523) (lf 102815948431523)) (lf 127008023109831) (lf 6778806307)) (node (node (lf 14429708439) (lf 3440955) (lf 14429708439) (lf 14429708439)) (node (lf 97318457376912) (lf 138553766936676) (lf 97318457376912) (lf 97318457376912)) (lf 14027448523) (lf 57731273498665)) (node (node (lf 14832345243) (lf 3539301) (lf 14832345243) (lf 14832345243)) (lf 34638576050203) (lf 12617996332616565440534) (lf 7449927727))) (node (node (node (lf 1089541) (lf 1720444884026638398) (lf 1089541) (lf 1089541)) (node (lf 10846892702916925472774) (lf 16912523388) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 6644342851) (lf 995415378645057692)) (node (node (lf 1712273) (lf 3522841) (lf 1712273) (lf 1712273)) (node (lf 7315365933) (lf 139648178307096) (lf 7315365933) (lf 7315365933)) (lf 1044953874766020744) (lf 59930162274341)) (node (node (lf 119309428007063) (lf 3227973) (lf 119309428007063) (lf 119309428007063)) (lf 33538661834789) (lf 114912791199888) (lf 15638241449)) (node (node (lf 6375858207) (lf 3441009) (lf 6375858207) (lf 6375858207)) (lf 9224227824150620029098) (lf 14564384981) (lf 7315529777))) (node (node (node (lf 1368199) (lf 17249042680) (lf 1368199) (lf 1368199)) (node (lf 22542605918217) (lf 14362001415) (lf 22542605918217) (lf 22542605918217)) (lf 8338874188302428700867) (lf 52232909938719)) (node (node (lf 14161240211) (lf 3227941) (lf 14161240211) (lf 14161240211)) (node (lf 4228259887) (lf 15435874356) (lf 4228259887) (lf 4228259887)) (lf 5167996997) (lf 1062977070778040516)) (node (node (lf 50031738740763) (lf 3375445) (lf 50031738740763) (lf 50031738740763)) (lf 12819259543) (lf 14698602707) (lf 893005)) (node (node (lf 2214830105) (lf 3473785) (lf 2214830105) (lf 2214830105)) (lf 4094074909) (lf 52232909905947) (lf 1859763))) (node (node (node (lf 1417361) (lf 3383707) (lf 1417361) (lf 1417361)) (node (lf 128104984289417) (lf 11274616849) (lf 128104984289417) (lf 128104984289417)) (lf 8412670172895966150788) (lf 1144036915261587614)) (node (node (lf 702645114753925252) (lf 3244331) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 12819226791) (lf 136353669906516) (lf 12819226791) (lf 12819226791)) (lf 15906513101) (lf 13208364209366475784230)) (node (node (lf 981886983952621714) (lf 3178845) (lf 981886983952621714) (lf 981886983952621714)) (lf 8120639529) (lf 119311307530437) (lf 138554371768524)) (node (node (lf 11208532131) (lf 3473791) (lf 11208532131) (lf 11208532131)) (lf 8523341883) (lf 120410684874907) (lf 136904768684216)))) (node (node (node (node (lf 548899) (lf 141304224522429) (lf 548899) (lf 548899)) (node (lf 95119098552483) (lf 14228168788) (lf 95119098552483) (lf 95119098552483)) (lf 4094107697) (lf 8389369933)) (node (node (lf 1433759) (lf 3277077) (lf 1433759) (lf 1433759)) (node (lf 102266125508770) (lf 17046683665) (lf 102266125508770) (lf 102266125508770)) (lf 13356277897) (lf 811075)) (node (node (lf 13745439023113) (lf 3309887) (lf 13745439023113) (lf 13745439023113)) (node (lf 3557187619) (lf 139653412798566) (lf 3557187619) (lf 3557187619)) (lf 13893198023) (lf 8121032805)) (node (node (lf 14832345237) (lf 3457383) (lf 14832345237) (lf 14832345237)) (lf 11584834534455804051482) (lf 12617996332616565440534) (lf 69826438291503))) (node (node (node (lf 565253) (lf 141304358887647) (lf 565253) (lf 565253)) (node (lf 127004935774371) (lf 1105937) (lf 127004935774371) (lf 127004935774371)) (lf 5570650179) (lf 1826911)) (node (node (lf 3422724115) (lf 3277083) (lf 3422724115) (lf 3422724115)) (node (lf 12684992683) (lf 117659019165736) (lf 12684992683) (lf 12684992683)) (lf 6107537483) (lf 13134568224772871192612)) (node (node (lf 7969714099905612644488) (lf 3211591) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538661720085) (lf 5704933443) (lf 7315677259)) (node (node (lf 14966595743) (lf 3539313) (lf 14966595743) (lf 14966595743)) (lf 9224227823600260169882) (lf 14564384921) (lf 13577299093589848621104))) (node (node (node (lf 9740061023700435124228) (lf 3219847) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 89462576903014139050622984) (lf 15301640199) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 55531042021443) (lf 69825364418591)) (node (node (lf 46730922074131) (lf 3211559) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449468971) (lf 116560715481146) (lf 7449468971) (lf 7449468971)) (lf 6241787981) (lf 1062977070777794724)) (node (node (lf 10404369013426501156891) (lf 3490133) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 104465954128022) (lf 14698569875) (lf 7315693613)) (node (node (lf 88521290514576) (lf 3219847) (lf 88521290514576) (lf 88521290514576)) (lf 68723570810925) (lf 12765570287955625000986) (lf 25233924200))) (node (node (node (lf 1679493) (lf 3326217) (lf 1679493) (lf 1679493)) (node (lf 8560118005452542083208) (lf 12482723857) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630687948871) (lf 6376005665)) (node (node (lf 47830433718291) (lf 3457325) (lf 47830433718291) (lf 47830433718291)) (node (lf 1450033) (lf 125358687682646) (lf 1450033) (lf 1450033)) (lf 8707854109071898132676) (lf 131407277777063)) (node (node (lf 4093878299) (lf 3375457) (lf 4093878299) (lf 4093878299)) (lf 16711622825) (lf 121510599237829) (lf 1957999)) (node (node (lf 11476983971) (lf 1105925) (lf 11476983971) (lf 11476983971)) (lf 69823216705567) (lf 9224371956933029609626) (lf 16980599003)))) (node (node (node (node (lf 1597573) (lf 1153060609606779068) (lf 1597573) (lf 1597573)) (node (lf 774711505958748292) (lf 14630821978) (lf 774711505958748292) (lf 774711505958748292)) (lf 1441185969646010400) (lf 105181121517887267174711324)) (node (node (lf 1187857) (lf 3227927) (lf 1187857) (lf 1187857)) (node (lf 3020251173) (lf 102264782405656) (lf 3020251173) (lf 3020251173)) (lf 15637995657) (lf 15369789603)) (node (node (lf 10330428896601853558792) (lf 3440961) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1532083) (lf 16040714439) (lf 136904835916005)) (node (node (lf 2214846487) (lf 3391851) (lf 2214846487) (lf 2214846487)) (lf 105016045559987) (lf 119311441649815) (lf 139654017630382))) (node (node (node (lf 1613957) (lf 1153061709118554334) (lf 1613957) (lf 1613957)) (node (lf 11745419427) (lf 11274616839) (lf 11745419427) (lf 11745419427)) (lf 13624713411) (lf 6376087583)) (node (node (lf 3422773267) (lf 3408159) (lf 3422773267) (lf 3422773267)) (node (lf 15906250925) (lf 136350717116456) (lf 15906250925) (lf 15906250925)) (lf 120410416455883) (lf 128108474425509)) (node (node (lf 7969822190145161560200) (lf 3162443) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11363464594523139899412) (lf 5839151123) (lf 1630363545496207402)) (node (node (lf 12819095703) (lf 3473779) (lf 12819095703) (lf 12819095703)) (lf 4094124061) (lf 136903762026649) (lf 811091))) (node (node (node (lf 368657) (lf 3293443) (lf 368657) (lf 368657)) (node (lf 89464347826477860678582280) (lf 16643981319) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 14295802051) (lf 140202699612367)) (node (node (lf 46731190542357) (lf 3375401) (lf 46731190542357) (lf 46731190542357)) (node (lf 91277957943850287122169894) (lf 126456320278586) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 7315628109) (lf 61029808365639)) (node (node (lf 120409073885339) (lf 3424599) (lf 120409073885339) (lf 120409073885339)) (lf 1515577) (lf 51132995624981) (lf 7315693645)) (node (node (lf 2885984291) (lf 3441021) (lf 2885984291) (lf 2885984291)) (lf 139100906021021) (lf 122610379350219) (lf 206716307046456))) (node (node (node (lf 918828892453732484) (lf 3260685) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3154485291) (lf 14362001425) (lf 3154485291) (lf 3154485291)) (lf 14430036163) (lf 193520355475488)) (node (node (lf 10256777031044682629126) (lf 3375413) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3288719401) (lf 139652339056726) (lf 3288719401) (lf 3288719401)) (lf 6376005711) (lf 1071984270166999238)) (node (node (lf 6241394717) (lf 3490145) (lf 6241394717) (lf 6241394717)) (lf 1531963) (lf 990910679573217428) (lf 909359)) (node (node (lf 8338730055520019054755) (lf 1187845) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 17114325179) (lf 6241869909) (lf 16846119099)))) (node (node (node (node (lf 1335443) (lf 69826438225983) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 15436128358) (lf 1368103) (lf 1368103)) (lf 1597507) (lf 139103053766861)) (node (node (lf 663569) (lf 3408153) (lf 663569) (lf 663569)) (node (lf 4094042157) (lf 125354526933016) (lf 4094042157) (lf 4094042157)) (lf 1044953874766020804) (lf 1876069)) (node (node (lf 101715094462613) (lf 3547567) (lf 101715094462613) (lf 101715094462613)) (lf 12550824083) (lf 5436465229) (lf 136904835915945)) (node (node (lf 4228112411) (lf 3539307) (lf 4228112411) (lf 4228112411)) (lf 103916399583387) (lf 999917878962176150) (lf 7449976881))) (node (node (node (lf 319495) (lf 1148555359906676926) (lf 319495) (lf 319495)) (node (lf 8486285992611741450374) (lf 12482723847) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14161600707) (lf 8523604047)) (node (node (lf 12013707411) (lf 3391779) (lf 12013707411) (lf 12013707411)) (node (lf 8707709976289488486564) (lf 14227767348) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 119860593524939) (lf 130307766132933)) (node (node (lf 32437539397651) (lf 3391821) (lf 32437539397651) (lf 32437539397651)) (lf 12416606359) (lf 14430150867) (lf 1630363544824922154)) (node (node (lf 1318945) (lf 3375481) (lf 1318945) (lf 1318945)) (lf 68723570860085) (lf 52233044189259) (lf 2056419))) (node (node (node (lf 368669) (lf 3449251) (lf 368669) (lf 368669)) (node (lf 128105521160359) (lf 17046683655) (lf 128105521160359) (lf 128105521160359)) (lf 14295867589) (lf 1144036915530088654)) (node (node (lf 83418980732527781374738436) (lf 3506473) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040468655) (lf 117661971955796) (lf 16040468655) (lf 16040468655)) (lf 14832738507) (lf 13208364209916567371814)) (node (node (lf 120409073868947) (lf 3359067) (lf 120409073868947) (lf 120409073868947)) (lf 31339638497305) (lf 1531274456545771540) (lf 68726792429645)) (node (node (lf 3422871587) (lf 3359103) (lf 3422871587) (lf 3422871587)) (lf 138551150084252) (lf 121510733373595) (lf 136904835801273))) (node (node (node (lf 647215) (lf 3211535) (lf 647215) (lf 647215)) (node (lf 3959808043) (lf 15301640209) (lf 3959808043) (lf 3959808043)) (lf 15503909063) (lf 1859683)) (node (node (lf 118208171548823) (lf 3506485) (lf 118208171548823) (lf 118208171548823)) (node (lf 401453) (lf 138553095848026) (lf 401453) (lf 401453)) (lf 7449731147) (lf 1071983720075411622)) (node (node (lf 85837127663781805736280084) (lf 3391845) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 33539064487979) (lf 1761367) (lf 8523735119)) (node (node (lf 29140078338083) (lf 10201636888) (lf 29140078338083) (lf 29140078338083)) (lf 17114325151) (lf 51133398294605) (lf 208915598770236))))) (node (node (node (node (node (lf 548871) (lf 141304224768221) (lf 548871) (lf 548871)) (node (lf 55528894341157) (lf 12482723845) (lf 55528894341157) (lf 55528894341157)) (lf 4228325425) (lf 6241820749)) (node (node (lf 1302663) (lf 3522835) (lf 1302663) (lf 1302663)) (node (lf 102816082649251) (lf 16644186232) (lf 102816082649251) (lf 102816082649251)) (lf 8486466157489704943750) (lf 843875)) (node (node (lf 7895918115861830975622) (lf 3522875) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 97318323159184) (lf 139653278580836) (lf 97318323159184) (lf 97318323159184)) (lf 14027448519) (lf 8121032807)) (node (node (lf 10805813397) (lf 3359079) (lf 10805813397) (lf 10805813397)) (lf 32439015923739) (lf 1540282755446358038) (lf 8523735119))) (node (node (node (lf 73733) (lf 1720444884026638398) (lf 73733) (lf 73733)) (node (lf 10847144907794660253702) (lf 17046683653) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 5033746499) (lf 1135028616763637916)) (node (node (lf 1204243) (lf 3162395) (lf 1204243) (lf 1204243)) (node (lf 90673421238059478307651620) (lf 11274715176) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 1044953874766004360) (lf 13134568226422340206660)) (node (node (lf 101715094446217) (lf 3260741) (lf 101715094446217) (lf 101715094446217)) (lf 33538661834773) (lf 1728595) (lf 16712016041)) (node (node (lf 86441664369572614550798358) (lf 3457393) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 9224227824150620029082) (lf 136903762043093) (lf 7047094321))) (node (node (node (lf 1630343) (lf 3162371) (lf 1630343) (lf 1630343)) (node (lf 31339370061863) (lf 14362402902) (lf 31339370061863) (lf 31339370061863)) (lf 1613893) (lf 69825364451407)) (node (node (lf 7748434236364146507923) (lf 3309861) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449485359) (lf 16643981364) (lf 7449485359) (lf 7449485359)) (lf 6241755211) (lf 1062977070778040484)) (node (node (lf 50031738707987) (lf 3391829) (lf 50031738707987) (lf 50031738707987)) (lf 12013854871) (lf 14430134467) (lf 892973)) (node (node (lf 2214830105) (lf 3506553) (lf 2214830105) (lf 2214830105)) (lf 8389107765) (lf 52232909840411) (lf 1728691))) (node (node (node (lf 1679505) (lf 3178761) (lf 1679505) (lf 1679505)) (node (lf 6789194545579406164104) (lf 11275477032) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1630279) (lf 9371950412022486253726)) (node (node (lf 954848892909928580) (lf 3309867) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16040452263) (lf 138552693194836) (lf 16040452263) (lf 16040452263)) (lf 14832738501) (lf 128108608643271)) (node (node (lf 1286173) (lf 3277149) (lf 1286173) (lf 1286173)) (lf 8120639513) (lf 119311307530389) (lf 138554371768492)) (node (node (lf 11476967587) (lf 3506559) (lf 11476967587) (lf 11476967587)) (lf 8523341871) (lf 9224371956933029675210) (lf 1153058409375531192)))) (node (node (node (node (lf 9518817198302440767492) (lf 139104127525053) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 125905424130211) (lf 14362001413) (lf 125905424130211) (lf 125905424130211)) (lf 4094107681) (lf 8389369885)) (node (node (lf 1695903) (lf 3326229) (lf 1695903) (lf 1695903)) (node (lf 102266259726498) (lf 17046839422) (lf 102266259726498) (lf 102266259726498)) (lf 14027382921) (lf 811043)) (node (node (lf 31337759301653) (lf 3350935) (lf 31337759301653) (lf 31337759301653)) (node (lf 3557187603) (lf 138555109113976) (lf 3557187603) (lf 3557187603)) (lf 14966972619) (lf 7047258153)) (node (node (lf 14832607389) (lf 3506535) (lf 14832607389) (lf 14832607389)) (lf 11584834534455803985946) (lf 119311441748119) (lf 140203773452495))) (node (node (node (lf 1122437) (lf 141304358887615) (lf 1122437) (lf 1122437)) (node (lf 11745435815) (lf 1187975) (lf 11745435815) (lf 11745435815)) (lf 6644392003) (lf 6376087639)) (node (node (lf 5570207763) (lf 3440925) (lf 5570207763) (lf 5570207763)) (node (lf 15906218155) (lf 119858042454056) (lf 15906218155) (lf 15906218155)) (lf 6107553867) (lf 13134568226422339960868)) (node (node (lf 7969822190145161576596) (lf 3227975) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11363464596172608782372) (lf 5704933395) (lf 7449894987)) (node (node (lf 10671579287) (lf 3359091) (lf 10671579287) (lf 10671579287)) (lf 1548349) (lf 136903762043033) (lf 1657385143260282928))) (node (node (node (lf 11342651529) (lf 3227907) (lf 11342651529) (lf 11342651529)) (node (lf 89464347826477860678582308) (lf 15301927012) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 55531042086981) (lf 122610245099727)) (node (node (lf 46731190509587) (lf 3227943) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228243495) (lf 117660227125306) (lf 4228243495) (lf 4228243495)) (lf 7315529805) (lf 1892455)) (node (node (lf 10404369013426501148690) (lf 3539285) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 101167016493206) (lf 8043744303020015894674) (lf 8389501005)) (node (node (lf 88521290481808) (lf 3375485) (lf 88521290481808) (lf 88521290481808)) (lf 68723570810909) (lf 12765561280206010400794) (lf 206716307046456))) (node (node (node (lf 1417373) (lf 3178765) (lf 1417373) (lf 1417373)) (node (lf 8560118009301034123400) (lf 12483436602) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 12027664488512300269574) (lf 6241787937)) (node (node (lf 47830836387863) (lf 3522861) (lf 47830836387863) (lf 47830836387863)) (node (lf 26941189365801) (lf 126458199326806) (lf 26941189365801) (lf 26941189365801)) (lf 1695823) (lf 131407143526567)) (node (node (lf 6241361947) (lf 3408225) (lf 6241361947) (lf 6241361947)) (lf 16711622809) (lf 121510599237781) (lf 909415)) (node (node (lf 12013854883) (lf 1089543) (lf 12013854883) (lf 12013854883)) (lf 11732696719070832476190) (lf 9224362949183415074970) (lf 16980598971)))) (node (node (node (node (lf 1204359) (lf 1139548160517701820) (lf 1204359) (lf 1204359)) (node (lf 1026913085091496068) (lf 15301640197) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 1441185969645944864) (lf 121510733455565)) (node (node (lf 139273) (lf 3277079) (lf 139273) (lf 139273)) (node (lf 4094009387) (lf 116558433779736) (lf 4094009387) (lf 4094009387)) (lf 15638077637) (lf 15504007363)) (node (node (lf 10330428900450345598984) (lf 3473729) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1466531) (lf 16040845519) (lf 15638257893)) (node (node (lf 4228128799) (lf 3441003) (lf 4228128799) (lf 4228128799)) (lf 105016045559979) (lf 122609976631447) (lf 131407076245678))) (node (node (node (lf 1105927) (lf 1153061709118554302) (lf 1105927) (lf 1105927)) (node (lf 127005338427555) (lf 11275395112) (lf 127005338427555) (lf 127005338427555)) (lf 14161584323) (lf 6376054863)) (node (node (lf 82814444134824463330082835) (lf 3440927) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12684992677) (lf 138549740404776) (lf 12684992677) (lf 12684992677)) (lf 120410282221763) (lf 130307497681093)) (node (node (lf 1269787) (lf 3195211) (lf 1269787) (lf 1269787)) (lf 11363464596172608667668) (lf 6107586627) (lf 13355938164704931299370)) (node (node (lf 14966579351) (lf 3506547) (lf 14966579351) (lf 14966579351)) (lf 8389107771) (lf 16711884953) (lf 811059))) (node (node (node (lf 630801) (lf 3326211) (lf 630801) (lf 630801)) (node (lf 89464347826477860678565896) (lf 16644104312) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 15369543875) (lf 140202699612319)) (node (node (lf 46732801155093) (lf 3408169) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702699) (lf 136351925076026) (lf 11879702699) (lf 11879702699)) (lf 100344827939109294114947140) (lf 56631493189671)) (node (node (lf 102815008776339) (lf 3473751) (lf 102815008776339) (lf 102815008776339)) (lf 3825639465) (lf 46734814781461) (lf 7315693613)) (node (node (lf 3422855203) (lf 3473789) (lf 3422855203) (lf 3422855203)) (lf 103916332482716) (lf 138003676373211) (lf 141303956185305))) (node (node (node (lf 253969) (lf 3293453) (lf 253969) (lf 253969)) (node (lf 3020251171) (lf 14362484822) (lf 3020251171) (lf 3020251171)) (lf 15503777987) (lf 1585318752055590944)) (node (node (lf 10268893331) (lf 3391797) (lf 10268893331) (lf 10268893331)) (node (lf 401455) (lf 125358956118106) (lf 401455) (lf 401455)) (lf 7449747535) (lf 1071984270166999206)) (node (node (lf 4093878293) (lf 3514795) (lf 4093878293) (lf 4093878293)) (lf 34638710399027) (lf 972894631594852500) (lf 8523735143)) (node (node (lf 1351717) (lf 1089553) (lf 1351717) (lf 1351717)) (lf 140200551866543) (lf 6241869901) (lf 1144052860663316666)))) (node (node (node (node (lf 1597587) (lf 210015244632158) (lf 1597587) (lf 1597587)) (node (lf 56627600613411) (lf 16643981317) (lf 56627600613411) (lf 56627600613411)) (lf 4765294659) (lf 139103053766813)) (node (node (lf 1187977) (lf 3424537) (lf 1187977) (lf 1187977)) (node (lf 7315267629) (lf 126454038577176) (lf 7315267629) (lf 7315267629)) (lf 972891882010476680) (lf 57731139264549)) (node (node (lf 119307280507029) (lf 3490115) (lf 119307280507029) (lf 119307280507029)) (lf 33538930286643) (lf 663631) (lf 15638257833)) (node (node (lf 6375596059) (lf 3285391) (lf 6375596059) (lf 6375596059)) (lf 105015911276699) (lf 972895731106496662) (lf 7449747505))) (node (node (node (lf 581639) (lf 141304359002361) (lf 581639) (lf 581639)) (node (lf 1384489) (lf 12483354682) (lf 1384489) (lf 1384489)) (lf 15235342531) (lf 8523603999)) (node (node (lf 10403111059) (lf 3457315) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 14362001460) (lf 1433647) (lf 1433647)) (lf 119860593516738) (lf 130307766132901)) (node (node (lf 50031738724379) (lf 3440973) (lf 50031738724379) (lf 50031738724379)) (lf 12819308711) (lf 14698586323) (lf 1941613)) (node (node (lf 2214846489) (lf 3408249) (lf 2214846489) (lf 2214846489)) (lf 68723570860077) (lf 52233044189211) (lf 2056403))) (node (node (node (lf 630829) (lf 3482023) (lf 630829) (lf 630829)) (node (lf 101716705222821) (lf 17046757502) (lf 101716705222821) (lf 101716705222821)) (lf 15369609413) (lf 1004422578034032798)) (node (node (lf 117108257235091) (lf 3522857) (lf 117108257235091) (lf 117108257235091)) (node (lf 11745452199) (lf 119860995244116) (lf 11745452199) (lf 11745452199)) (lf 15906480331) (lf 108202919607636519910162470)) (node (node (lf 837756402579759250) (lf 3391835) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279119913) (lf 1531270608053633044) (lf 68726792429613)) (node (node (lf 3422904355) (lf 3383707) (lf 3422904355) (lf 3422904355)) (lf 1564735) (lf 122610245066955) (lf 140754200363224))) (node (node (node (lf 9961593105864873607174) (lf 3244303) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3959775267) (lf 15302008932) (lf 3959775267) (lf 3959775267)) (lf 118211393151171) (lf 6913040483)) (node (node (lf 14429659287) (lf 3522869) (lf 14429659287) (lf 14429659287)) (node (lf 401449) (lf 139652607492186) (lf 401449) (lf 401449)) (lf 6375989319) (lf 1908841)) (node (node (lf 10805813403) (lf 3424613) (lf 10805813403) (lf 10805813403)) (lf 33539064487963) (lf 52232641470535) (lf 8523735087)) (node (node (lf 55528894275619) (lf 11274616837) (lf 55528894275619) (lf 55528894275619)) (lf 1144019321196232862) (lf 68725718605909) (lf 208915598639164))))))
set_option maxRecDepth 524288 in
private def p2314783 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xccc428c7b90abd000664f8a0f0b56283c075802d0052009c0008a27107e288c0e58119113a227c42d885d128e25c44288ba1186a282a428c62d0ca219d42fc8a12800330940d083df141e03ac4f689f3004a00044f583e507ce281c07a8315069a22541a98a0306da214410e89ff10fe32fc03f8865196627746618a1b04722cd40e5859f191e1bc41e387c90fde288a612ca0f0b5600a40138c25144e20fc51181cb0232227c42e891518cd309650780eb1996282c0168029004e072c08c889b113a219442d89dd128e158c2fa8a130a8a30942ce4ccb941e03ac5d0862d0052009c41189dd10ca226c664c1cb0231331e64e8cb0998b05741d648df90c6237a661c78b103d23664e188d899832f9c4bd4cb38c5a191c659859c997f00ac014802711aa23d41268403066d32f60dc82e507fd32ee1b68cb98e4e1f9265bc337196b310c3ff4cb38a8a284a658c02d00562f6a1bdc4610d8901660e5805906f6280a621cb3711f10dee1ef813706b2323c1d7837b078e281c5118315188532be39389fe990b2cdc4a440598336072c02c8c84995b1ddc655c67f0db532a633f86e080b3321c02c4ca38d0e1b72454c67f0eee1c0436e40599406323c02c8ca3144d016601380290232226c43289dd00b227cc00089eb104620843258643029622a44268ca790fa1e2403f4ca584661bda651c137075e319450383b11405319618a83f518c9328631c8822993f00b401580270fc61f7c1b686ff0e361c844ff8a1b142e0bfc33f82570d56327663d88d698cf319c20a4c9b8cb232663c78834992f1a4464ac47d0de9324e40f8c9197ce25b2647c02b0052009c08c8337191b31f444e4c8580b2066c00089eb01ea224c42688a90292072c6424c8b85ca024a644c85d12e132166428c8786b2280a5b2cb6513b9321601480270232227442d88f71796280a641c85b12261052640cc7d122531fe31e867909ef13dc40f4c4b8056009c37f8727189531f64e988f698db31b440f4c7b93a625f263cc9c718ef25dc4514bef97de2cba63ac7810dc931ce22e857298e3277c4884c6f90ba2702636cbe9165d229e4e588a698d727044e1891498d311f42cf4c67878e280a632c7f3074d318e3c3882098c301fc0a5887d18bf27344544c5d8ea61c045d14c5198a223d262bc63918ad316e31c8c598f02207a62bc7d117d2208a62ac5830a02207a629c77d103d314643289dd1045313e1b6824d13fd31361b683150699312e12989fe989300b40148c40988f1a1c622c9c516e21b72621c7ef074d3106294855e987f0edc3ff4c3d90be236a61dc7bb11ea277c4d74c398e421f7a61bc76300e930d63048562981f1c9c6074c338c5a207a618c50d097530be3ea87ff185b26fc615c9d313a130a65f388f4984f169c3f24bb1805a00a45d84c258c5a208a611c53d0b3d30862d587de983f1c9c5fa4c1d8fda17aa60dc7270fbd3066319882297b32f6446d4c1798160cba60ac86513ba2082609c4771691304639387e091ff218c47f4c0f8b561f9a606cc09128d302e47b8c0990b6301e4df87d0980b26fc4e988f70665300e430894c9803157c5ffc9811352252a5fec33317f725345fcc97711f92fde4e9894697eb16ac3f24bf38d562fc65b488fa97df26f443289dd17712fb63bb87d517d720845f4c9bd17cf277c4ee4be58db62f8e5d289bc97c327044e189a497bf19442d14bdd8bf21ffa5edc67f0d552f664d489c497af27744328bd5937a1f425e9c9ed004a2f4618c83170045000e4f9800313d601fc114887f119f26ec4674bcf871624064328900979b27d44f683f307e2024a5e5c30b179300ac0148332978f11f45d74bc58e2a1f7a5e1c5b10fbd2f0623685830a061b6a5dfc955177b270c4f14bbb88fa1be2497c9bb125d2ee63c08820976f11843654bb58a62190423685829767119c36d4bb18a56157a5d7c53d0b4a167a5d6c6910e2e1be25d5c7d316e72dcc47b4ba988fa1c6c2d586f90f86167a5d3c30b077a0cba5d2c9df130d2e8e33f86a8970713745c14ba18a7a169c2ce4b9f85820a025cec421098a12cc2298b9b926a272c4904b8d8a2a2e325ccc7910a2a024a5cbc6810e821cd25cac22d0e3a1be25c9c6810e921cca5c8c9cf171f277c4c94b8d85d2024a5c5c69900452e2610e81f496ff1a4c5bf4b87850e0eb25c2c98713be23525c1c4df10212e063e3839b0bd52dfe34a802296fb0a0c1d44b7b8ab6119c223844496f31a543e44b77934a1eaa5bac97d16e7274c4df4b719352263259fcb3f001d2dbe1fc865b10792db60c783a696d705742f54b6990be26025b3c5870aba25445b2c86512892d46007820716a12d8e2a6854b00452d8630e807496bf20fc41c4b5d83ee07d25adc87d16b30184426887096af1dbc36e4b55908e003a5a9c00f16a301844238b4f939621ba5a6c70d0d512d2e41f883696931f145954b478ea62d161e387fc968711f42cd4b4188e612e42224b3f80fe212c4e6887c967b21f403f4b3b8192031a59cc7fb166f21744ea4b358a8e15240114b33845a1be2598c0ff0b3d2cbe38387ce965b11f4595c2330df12ca638687ce964f1bfc592c4610d912c8e38387cc96431c1c5624b1f8e0e2b8a58ec4610ae52c6e58c8b030e022c2258cc70d0e0e2c0258bc15f002201d258ac031017606040af808100e9) (ReplayFast.packedGroup 6 0x3244268a6b06c2370660583369b7f1a6c3e44dbd93d21054431c863123536ee084806313f216c40744db98f021b6a6dbc3af01920d5419b8a6a9b6b20fc5478dad8ee2369e31c881e9af714a43048da70ab92136426885b131236745438dad1af5369e64288029af71a040fb8da71af536ce2db8a629b5b36745438dad14d536c63f988369b5f2cdc6b94dad840a36ae1b68a669aef1dc440f86391aed36a612087aa9b4f028c04f826704e2087437f871d16ae2a0a59bcb3712fd3696051809f1ab13676426885b137e36726d1c7030f99368637f87cc9b3f1e0436e4d9d83ee028c04f8d9b14ce1f3437f827106aa1f426cdc7110f9936662f985789b2f072c6c94d95847207d26c9c2ff0835364612084129b1f14cc5aa4d8d896217426c5c769102d362631685e69b0f072c0894d858e92360e30487fa9b031cfc40b4d7f8a5a14bc5a94d7d8d021d2c22786a6909b21346bdca671af308145354d778b5629da6bac9df113535ce3a487fc9ae320fc4084d6f88ce12826b6c7ed0bcd35ae34087411a8b1c34353484d909a2a0c0fb80a3013e35126b4c1c501a6044a6b3c3df06a5359600788cd109727344254d63814a027c38f847d094135860e5841a9abf07245adcb5b00fd2d3e0308b4f11953576150829b0835213634087410ede21326adc5b114e52136380897d03ee1a9c6ad8a870f9a26f44e0886510ba261c4d286dd0f56074c14d884d14d5356e051809f0e4e35661b68270909b08fc4a388f7145627d4051809f012a1f344de89c110ca21744c389a50dba1b6c3d487ab043a107c265826706aa3564426884b10e2248c007806108a20c3c067852f066205ec2ae4d59858628ac46682249aaf1cf439a84c90965355606983309883035c6204d53839619e26a8c21d0db9353e1ad8d4d86160ec41974d4b8e822e8a6a0c3b11a81352638f826a9a8f17d42ad4d458e3e08cc1354d438e3e1bd26a0c6810fa626f44df886510b626bc47b897d0f760cc4197852f0a5a155c06c81ff040e003c35388470e96212469fc86f00c134ae31686331a5534f61e3835b0ffe34ee61687d09a731d0c69bcb39138134d62d585b714ee298c699c5291a63035c2ae4d2f8e3e0da45334d2d86c21f42695c5e714f5300660086a69a3f160c2af84671a3d2d564248b549a531d243fd4cf799ee251a693c9c718061572692c3c70ffd348e06b83309a431bfc68fc447094134765ff855a9a3709e413f85cd0b9604fc0a384b1095a2d4a412c3e5104924d64e5893487b710d426d846487b30f6c03783d89a3314fc2f54d17846609ba68ac4e509c21b12689c47d1635344627384649a1f2bb43808aee9a1b287450c8d0b8d221b22684c7eb0fda2c443198afa9a0f15142f885e70b4602fc30f815e96c3187c5b04d0588f61bd2681c7c30aed308e2d48c229a0326fc67fc35b0fa133f65ba87cc99f70f7c1a64cf990b625bc33a4cf790b62f364df87cc93d72f4c5e689ea99eb08ac1a74cf38f8e0d32670c9e3181331bc3e64bcd86b6280a4f5cbd314062f345058c0913d52f366708bd3140603ac0158029179a283c3e889bd137e219442d89dd11ee0ccc5e58309140e0d341ef83f51942289a5e6cbd3140600044fd80eb0b5214f42cf859d0a26302c075802b00520ccc5e58bcc99c32f4c00089fb06d633844ff4cf18e7e1b12674cce9189133be11c834e99db18bc33a4ceb97ee26fa674c94d0f9e21844e34ce7856e01d2672c1310aee12342cf4ce3809e04c2670c02b004e1c4c17f87cf17b2095a66fc861130520a64bd877710ca27744144cdd8b6e0d543f14cdb843a0d3a669c86512a2160a657c3550fc12f4e5e98a1f1406334c1ab8cae99a70d546694cd997ce273a66bc6ff0e421c6c6334cd3800232fc4fd4bd3943e2f4c00089fb196f0dbc6634c878e7e1eba625c7210fc92f4e50f8c4b000227ec2db8cd3140600ac0148bd3141631244a6886111fa1f941998309190d2f4e6698a03005600a43f28bd3107e289c6438309062a0ccc50388f507ca21944ee8ca0990f03ac643834e97a700ac0148a2310820f1c19b8cb711f217cc2fc885d1426275429f87f1168e15cc50b845b0d662f4c3e449eb805a00ac01488f7128e27aa625ca1f141e334c00089fb0b5e280c07587e50dfe00ac01487210e36312c50b8a1b043a32c44c0834f10be0c2447d8332979b0c245038bcd069933565f88336996f00ac0148cb699a700041b789fa99a33284667cbbf0b0533364e189549997277c4a84cc78b6e1f8a65fc5b70fc932ce5d2897a990f0874625c6ff0e421c6c6438c4a98cf319c50d4c879436331c50b4c679962285a61ac7430ff900060008a1f06ce00a401387d1138e21844518cc889ef13d427b4c2588fa168a442c02d005230d242cc07f10b2221202cc7811435000664380008007330440f400181d6000402c80ef0006072c0168029004e046444d889d10ca216c4ae89471406323c61283af0762288c50387ef102a17cc2b18a0b0c32284c627c5310c5e1732612c3c7191d000e0e58002966b21944ee88db8ee2207a001c02700520464450885f11b6227c42e8971113621944ee802b1406323c1e383b11446281c41f8315144e18e44118679103e0f7c1f384030a3e1ddc1a68003189d0006643800093e7251c4e9896e8003283c2d5800093d7)) (q (ReplayFast.packedGroup 6 0x2dea58cc0030be618b403180670ca2189c42f8a870b4a1fac29e80a5013e0d5458c86ff0f9e26f443289871ca639645d7849f02060cf423087c90cce1ca272cc6ff08ce11f45418e578ede395634386da9ca70dac70d8a62963317cc001806300ce1944313885f150e18b4052809f0b4a129c252844708c2119c23e8a7f15062c64594867f137a26fc4e0886510b621744c3897d12e21b6c353879b0ce139463b786da90bf20fc2d387df1c4620fc2d387df1c523884541883f0fbe1f8c1aa87eb10be29ac1028e51106e0fd46a68a6e9ca3021404187969c9f0c541d24e4d875e260639f881290bf1bfc53588fb10be26043a086289c77032471d4e4b87be1eac3b688369c9323644b84e478142027c1aa836714c603fc2d48132984703fc6114e458ae2127a721c4050ce9390623384a49c7f072c5314e3d83e60a2271dc4470aed38e66ad87c88c5308145d1400380ce018c31480030ca2189271bc2050d5538d65378c97862a0e9a001c629151e18b4042808300062a1c71a879911b6277443289bd16461f3454186ff192d38d654786290c5a000c5438a7f0e1a38ce71687cc80072a3c31685ab1c522a0c3bb8687103e27744f1886510ba26844c58e330dfe1c8439386dd14fe299c3a08da9000538ce052809f094a1f94233836d0db61c245334e318e7e1a9a717c47d150538b659a89bc9c572a0c714c0a5013e389e23e871b0b561292712c0d70665388e3938a669c1f035c7074e218e4229fa70fc9e31c3b270c4c54e118e361f7a702cc0d0ab9349e06b8d270fa52dee5318b6781fe04ca430c06700c618aa314c0850102199403380630c560204042865f0baa29cc53b8b671c0a18a44308317150e1f1431685f3145e27e45358319004633fc29489bd137e219442d8951128e2dec2c14dff87620e32430c5f310c220fc3f08a770e42352e6a58a7e90c316dc4304dfd80ca27e40f4821490c329cc5318a6b06aa0c2469a80d7129a218447e884986620c546ff46299c0a18a404080850cbe17645b3862d0be621224d7c865135e1eea6adc01d003e1a6a5c5c95313a626c2424c7c910922e2c5434d4b8dfe356a67cccf9128d2e2e5398a770b6e298c0e5867512de216c4a38dfb1bd521265398a77109233fc53548498a52029404f8a2f13f226f44df89c110ca216c42e8951128e25f44b885870b0637ac2ad86710cea03ac05484670192111c20f84cb0392031c25086ff0cce2a0c42480230d2629fc6ce8d4a909328ac4fa809503a21a540078a7f108e36744248ba310df21bc3a680608ccf28bc4fc8697171518a6042808100ce018c2eb86290fd6199a5b3ca7314ee38445438b670c5a17cc050809f1c36298c099812d06aa03246fe4e1b86ce072c3e88675191332244e04e11810a020403380631c22199441f862a9c2338443f14e1987be208a70bc71b15052f6e37f8467014a027c390849f14fe111c1028bda9c2b0bfc12a4e1194ee18b42f98e1114d5384e4b686749c2329cc7068e0f86de298a706c0d71bd6251c42d8e0b92de38260e5867496cf29dc539862d0be60214040806700c603ac332862b16ce2a1c41f87e314d6382c1aa8a6301ae37ac4a381cb10b622740894b6794ee03ac29480a50142027c5b38587019225444328a6b128a26f406b855b14c6111c7044e0b8142027c03189f901ee0dbc07381349c1304d41aa87d31c0f1bfc2534b678a522d9a702c06700c6174c3124e03999626f2700c467093d37fe1d88a6e9bfb30346f54dfb81ae29aa6fcc08100c637de06281609be704b41a081349bd30dbc3f14de785fe1eaa6adc84d1ab62a3c31c80029ab721343408d5b15161d246f34ddb9b0629ca6adc84d0d02356c6ed4dc38a52156a6adc7eb0fae019434e80670ed220446ad85f31302217c4a58d3514d535de0f587c89a3f2134340869d00ce01942d88a731be6347c3eb87690e821aa44bd898110ca217c4ee894b1aee37ac2f986091b862a2a68fcdf31a3e37dc41f8a8b0e9237a26fbcd1f1be616c4539884d0d021a7403380650e821aa44c0885f129637ac2f9860915161fac6fac769102137ce37f870f0e02299c5418df18146027c1b68d169a3f16c45398a8f0c72347c46d4def8a9a057a68fc529014a027c4ee89e310ca21744a289551a3d000e34087410ee2000c3544d779aee2a3a6f6c36d069d264e4c98a630b6e2a1c426899314c604a4051809f1bca1bfc388870314ce345c5414de58d021f344df885b12fa376e3a086a893270324426874113262a2c6ed8a871bca16ac53b87fb13aa21744a48d5b1bd714a42ae4de98d0221345458de78d5225fc42e89d50ff637963048d5a9bc70184259893510dd3786051809f06aa345a6edc6810e1a36ee67e86a893271d046dd884d0d021a744c98ddb150e0d9c6efc70d1bbb1f545ba86a89bb3019c0328dd89bb71fac0338065107e37663b488129baf08e437e4dd584721be26e9c5b1150d374637f84a093272a3c3a080c9109a37443f787ed14de29ec3408a2b13ea02543198771132629cc40f89dd10ca25ec2d88b4d150d264e29585f50aba2514432895d1326346c5cb4dd19b76042434e806700ca018c4fc8769102e15bc0744dcf86ce1f426e6c4bb0be1372e3f787ed14de29ec6e4c3e51831371e1f28dc5839610526e1c7eb102136ee6dd8a87075e) (ReplayFast.packedGroup 6 0x2c8c4df89c51382274c4d489c312fa263448a89710b2a0de423a8bd10f910de62f98003100e15144518a7310c235045418b23137e274c4be89c5135226344e089c3122a25c42ca899511ee1c1c3f68083010202142d180ff14c61e5c343876f0f920c2418a834514de341c41e8a6b09522a3c1b080d70e7a2fb41bc83308b2b2a0c38389f9145e16542d181031b3a2dfa2cac7c50cfa2a0c23385950dc21b6c10e85ad069e0d4c531835507be072c33d879f0831350645185ad1a812f464fc8a2f17a13b860408063062a3b7e18c815e9a83201c43087ed14e615140018a2b012a27d4531847d0b46040c33387c906120c541a38a6f0df229ac37f871706c2350453f48a39c5e228c54585f31d3334e43e64e558cfa199c6dc8a829c8b02fc1d348a38006201c2a2861914e638bc3e689c712ee228c2ce80ff1c8a298a728c01f017e3732722c0eb03960d9c6fd81129b43072c33d480780c6019c3128e5514fe368453d80a50142027c2f98807150e1c347288a770a6218bc3e68e99137a298c4ef89510b06161c23380eb1c8939460018da11ca23b1c5414e518006368472a8a7f100e2a1c29e859b08ce391c386867f165e27144d4898d1ca13b7636d84671d45390640f89e31386255472085829db7160c36d8ed996e2255a768c0a5013e28bc04284a5094e11542434be997d2207a758ceb110453ab631987811cff338440f4e358f9e246e4e089c313c63162403ce7f1b42000c403891b151e020c0428eb70fbe1c6c3cb4e179d66245a48dc8071cfe395453f8da114f6000c2f9863312361efc3f787df14de1bfc70b87710e821a04515809513ea236c4f189e11386274c4c5895f132a32b439a84671a36166c2988a76923739fc4038e551b4217cc48d4dd98f022a0a5dec7bb103e2ef44d9491b94f618cc6ec83af0fc60d541b7836d14c6299c0e582ff0836246c48e89790ce938ae53387270949201e73f8e5514fe368453d8003101a201c41f8a8f0c6638d453b853d1d5a166c2338e2b1c7f1c046568e1f104538d67688e7f14f620fc5478633100e20346d085f30a623b644f189e113ba270c4e989df12aa257c48885cd026e38d475c80a50142027c24f84a50ae21c9c53382ff08321f6409a8e3e9db329ec76bc63311b53b4673f8a7b107e2a3c3198e551b423b441aa80a50142027c24f84a50ae21c9c09a8a6706c6298a768ca7f08ce3b445418ed58e021ddc6568ed39c3e207a768c3551d9f1c6c3f24ecd86b629aa765c0eb025a298a72ac06300ce39543134ec9985a1f3a763c53d16853b164ef89dd1d871dc44104ec18e423aba75fc6910de93af635a87c89c6b0f7c1f28e349d632fa43e74e2f814a027c37f87071c5e129272ace551012201c7588a871b4229ec00180a5013e018c4fc8a2f00ce18942308eaf093e1bfc392846714ce0d9475e8a770a6218bc2c18e030fa93af6230853d08ea16742bb80b900461a545bc81e90d953ab61ef808100c60f945378315074e05846fc80bf0b3939567568da114f6000c03180670c4a3abc37f8e551d771c5c5414e559d6e2a3c3bb8e549d73119c2c14e55814a027c319881f13c6270c4c58461093e119c72a4eb18e423ac275bc7eb10693ad63d88eb39352269a758cda100c6019c3128eaf88c2029404f84a69d5b3684052809f0106018c04280670f2e18942308717094d3aae09a8a629d53020c04286910f2d3a9e3e68ceb0ab53a9638b86c49d4714f42cd4bf9929a2fe41984ea187ca208274fc7411d39153e00e80210a9d393672684129b3b1d046ce8e9d8d021aa243fc87f00fd3a6e69b87cc9ba70bfc5334da194f6018c03386250b66374c531856d0be6169453b85310c5e36844e189711c113a664e089c312e23a5e3178e089b43029404f89551382160c2338da109413a563928a669923324433a4c89839619d464487d49bc30da46f08a669d2719ec4bac97712e93a461fa885e90b7216c4e88e5e96ff2dfc53f4e8f862a1f22744cb910e69217e74487f30006020c040806500c620f418a83a5074e217c0b0801d0511217e2ed815d10be1f22746c28907513a2e23b84449d132034032806307b939d63a986a69633007c0ae8dcc90bf021404186670f2d000e58c885f010201940318a6b07ba000c5378c65062a0fd42ec8161003a1fcc041806510bb0a241d2400390be2a2c1e38e75150e000c31685f3187e0c2c4e889d510b621744b788f90142027c33a81cb14c616c41b787e5026a1c9c0648a6706ae0cc2743c1f70d513a163a187aa9d0716c43f14e818b6604d2722ce45025939f61de87fe9ceb000c73e89d110b626fc535835b165239d273fc06700c6189a73ac7cf14fe1bfc73a4e7d90be2a2c73dc5f31cbd39e64df8e7790b627446924e75814a027c23084a70b661f441b38a6290bf217c00180850102186432f4e73810a02043324e71965239be3a98d369cdb2e944e74e6b93ba39a64ef89a0966b1fec59a89ce9ccf029404f86ff0e22129c2308a7e9ccb33643ff4e638ff6398666c881e9c0f029404f8e0690bf217c58ccb1915162a3c31685f310cb236c4ee8865139e397e3a187fa9cbb21043f14e5b8cea1ffc72ccc2b12dd394e050809f01fe2dee1b781329633000c04280810c32198a42fc06300ce194431380030c5a17cc42f8a870b4a2c64050809f1c36))) (q (q (ReplayFast.packedGroup 6 0x208a43bc06112d621da7adc6430a62160a7acc7b50d4d3d5e39f86ca9eab17e456f49a7934e26a44b94f539856254a78ecf1d0f513d4631985f910c93d3e33f8ae09097212c0074f4d8bf2397a7a5cc470f9d3d26030845110e624964dd89249247273449147e78e4e16dc3f34f47817606040734f4583ce08627a1c04f02553d0615582889e7f07bc0f683a49e7b1ef43e2869510b93cee02785b702653ce62fc87fa93a3274c4e887fc9e6f1db441e4f358e862b9a799c7bf0b393cc63198c589e5f08745ab4f2d8c6639fa795c7410f55391618e8e449e53194441e4f278a8a1f2263ccc79022d3c96223851b093d3c8e39187e09cd31d4c78f49879cd2261a790c53115bd3c7e3d58f1d8ffa3c6e61589a29e33117c3624f1793c6207a78ac07f10f6219a3b3c73f0f651d963b280730ecd38e60628e389257272c4954f1384660d2a4c5c9c313161b72788c70f1bcd3c3e11c83529e1b01c403787689e1714fc30c88151a323c262f382bb03062e0c03a4f078d2231c623d86f892a331c44a84f0593aa25c430787ff02e619d2781c64d1045375634c8dd49bef0c543e483a507560fcc6fb4f0187e62e3277fc2e305113bf6311862100e93bee2fa86331c353be631b867909e6160a77bc07100e60f5a679c36f01fe33cc0998495197a1f8a679c187039a06b40d58cf30b3932f62cf85a10f8e0d341a7883119793bd60dc83fe9de71c0c3e78be30dc13bc63f887f515b53bbe57f87f315a13bb601a86c8936326c43dd4eeb841e1b1a645c04519153ba61fa8d749dcf00c401a85769dcb0ff441c4ee38a7a169c2ba4ee1840a3a443144ecb94ae024a763c1b50b4511062f585ed088212ea760c4af095a09f45ad487b939621ea748cbf1065d39b621a84ba9c8316c457d4d9d8db632cc3534b8b8f762e2c2c14d97806200d42bc4cdf908a20d25edce6f0f9926363868a8692fb199c5438a7f0e1a199c54387cd137e274c4be898c93bb04b42338946931b199c6ce8a8692ab01fc0798881133e225a4a6c30b065d25262ad8bff0d55251e075858890c30fd41a946678cce2a0c4aa894906f2201c4308619000617cc5358a7f0e0219fc53985290fda028404f808100c627e4033894d151e20fc41c876f13ba37ec36d8989131a274c4d4894712ae15742c480c901ae3b2a4eec46507b6007c21c854b0be21f241cf815e929b1c0433f8529014a027c31c87771db6119c6fd84a5088e1c9c2ad8a67129a337c5ed495592920de4333857d014a027c51780851b2d25262f9800306f2199c43088070c3229cc2948a83010602143cb876f1a822a3c31c881f13c627744e189df129225544b685870cea16dc5318e01821637aa6a0c83f1d6d21863338a830ede2182641c21d0dc12ce617f87b290c317cc1bc866715062a2c4308c830afa38046a58a7f0cfe1d4c6a08dfb088e25fe3538b3912fd383e4ea87fa9a83199c541867f06f22184641857d1c021b6c4c489d313a23502700c6ff1da137ee052809f1c0136ce38086a69a8317cc545886119061fec3a98d409b2f1c8425384a508ae121a6bac31506a5352e2d88ec0966b1fec642855a9003270c4a446678e36199c40087de91471fd474748018cce228c545874306f217cc3f28355166a3a4453783b7100227444e989131be20dbc5338d9714c52cd65458743151e18e459a48a386f2201c052809f0c3229cc3ef8529107e2a3c3b886391c81199e1bc88070cce1a4453f8c830c32228c5394c8380c6019c6414d35938625fa333c0670cce018c641c5b10c552d8e4ac897713ce207a333c379100e186453986670a52020c0428b63107e2a3c3cc86390ee21bd440f8467199d2d8e2f9800306f2201c3f6861914e6199c4518a7f0fc20d54041808514d6320c2db8a6301ae34d44a6897711fa2d8c36484890df21bd43cc833f10712d8e40389f9145e07dc199830906161f245378b630bb6079c1d54c8386aa0de4403861914e614a42f983af101e1b14363844703ee156c4a6897711fa383c19b48a39a3e29ac06b8db28ccf1c546a5437994ee0de454385ab0106320c1bc8a870cce20fc40387ed14ee000c2a28085106a166c3ef86eb0f2d199e4038a770a8a000c1bc8a870b36119c2ce80eb1906186453987ed151e394c0818a631cda1f2433e866711462a0c3f187df0f020d5437f8a6b0db6035c4c381cb1aea044a451ca7700060de454388070a8a16740818c830fda166c73687c90c3229cc7298a63151e03ac40681cb11460f7c6fd8a6b06b23b0c08989e3113f270c44f4e6d9dc23b1c5e848a38102018c04280670f8a228c73683a502bd3b1e21d85f09cdb39b43e44e3d85fe1062641ca8b14ee0de454388070a8a000c03189f900ce17cc31585a71742166c729810319062a3c3f880e50aee10cc5e887c90cce122c71e87e49cdb10fc6e64c839516206c2d38e5314c6072c2a28c831cba38f6541806313f20db453580e514ce34942bb89d5088e270c760897f14fe38de33f87051c6d320e40d8545010602044fc8a2f0906199c5e880230f9208e43fa8a6f07fe30fc1db83e5069627441aa8c829a833b0453f4b7f8ea632b473687fa9383169476348a38106019471e437994ee228c2d2837891ef1c346ce485f8006217c41c45958102018c76f4379900e21843f688a30a8a000c2f98d411506) (ReplayFast.packedGroup 6 0x332c4ba8deb065e1a142c1867101b203441dc803f013a2d4a7eacac10c5e2afa7e9cadf0c5e2b727e8c3b916a53f3e40089609f9b1a044d74c5187ca31444e94fcb98be2cf27e4c5310b0d3f1e1b28fc586b62a9a7e1c9bd1f832f9c7dfc3e51045274e1d889d29f773eec7dec6330c722baa7ddcaf50c5e2bfa7dcc5f915f53ede32c865b00353ed6284851309493ece7ce843f0b3d3ec6290851f16b53ebe6b08a909f5b06cc0b04fab8bf22bfa7d4cb070e222ae27d3c4630d953e9617182e703e93e8e11b86fc9f4335cc5814f9f810e022c32f4f9d808e010c2cf4f9b8a26121a6cfc6871b3d3e467c88f998e922c1a7cbcb0d1f2b1dbc3994f938366057a7c8ceed160d3e3e3408e749f1b2c1c7c5c3b71ae53d164ac8eed8d021a9a770c0331dd9198604686648cbb1984047865c99e7022c043866499cb06dc0834cad88aa127a58cc6970de9297e38787131605296e24d8134949f382454a49bb9376293c3fd4a578aee06342b94a5382060d32527c7fd077a17e45604a4b8bf224fa523ce7d0ff61d4c5614a43877a1d4c50a8a3f98861ff251dc043008a0d4251bc07102bd28ce02380450df928be4bb81ed06950aae0f382aa945b1c4c3e74a2586de2a4a50ac205174d27c63808ab293db0dbc54e49bb93761fea4efc5b11d9d274e1858357040a0cba4e6c5b30fca14f407f8cf319c9272e2d88c4a9387072c1b1841a85570aac10a49bb8bf22b424dcc203174526de4d387b2936b1c1477049b38fea2c624d8c7011959008e5088022935328344d4499f944a267a4bbca2112ed25ae514896a92c728144b1495f93fa257a4aeca1d12b9256650c8958928728044a149419412250249fca15127d024e4fc8092927b27e449e493793ee24da020c02f008100de4f78036921f009448742d780663d12154c2d70551014601780508097025c025404d812e0132025c0390095013601c804c812727c4049401b8036024a00cc0190125005e00b80928047291c01149a99486008a4cfca5b004525de52b802292d7297c01149639476008a4afca3300452576529802292b3293c0114943946e008a4a0ca3f004524fe5258022927b28bc0114937945a008a044c0890045021e0438022808f011c0114045808a008a020c041004500de01b8022921f27b4011408b8116008a021c043004501864878060801f243c00748c9921e232244cc90f1131234e48788d290db243c436488f921e223a03fc96b00fd21564b58854926325ac4984875933e21d242bc99f10ad214e4cf8852924f267c49348bd937622f2427c9bb109d23164dd88c4912b26ec44a488b9376222a435c9bb10d5247e4e6893691c7273447148c3939a230a29dc9cb0a75242e4e5890a91c3272c47048cb9396232a448c9cb112123a64e188e8923b274c4d844d793a6135a45ac9d3116922c64e988b0920f274c4af490393a6240a479c9df12b90a9e48e82a6834f24740d3417d923a05f205bc91d016d23c648e8906914b2474452443192ee10c2457c977115d22064bb888091df25dc4b148ed92ee256216ac9a905a922de4d488b683c726a40f147bb93721eea475c9b70f7523a64d987ba917f26d43dd453b928214ea45ec9430a75135e49e84d6917724fc26b4431923e10c216ac8f305a922e647882d4854f23bc15348b791da0a9a45ac8e9054d22ce47582a683c722fc0f148b1917a078a0d3c8bb034d22be45c81a6910f22d40d34883916e069a0bec8b302f92206458817c90f322bc0be40b7910e02da03fc88300fd21d6440807e80c321e4030487390e6018242bc87500c1003e42b800e90ab2154007485390a6003a427c84f001d2dfe3808b7e9b3b19fc6ce4d078fda341a7c4c7eb0f9138e60618e389ca315347284d2786c2349a58cc54d16313e0e0158f829de719fc779485f8fe6217a6b4c3591ad131d63438c748fcf0dc43f34f01808e3c02783c7171e0d3c3e18b8f0e9e770dc479d46298e0a18a25ccc0471731037601480dc841300ac104420b8056082a07ac03b01e903ce01d80f2844b00f41124227807a089a114c03d045111be01f846e88e300fc2384453805a114a5cec02d173911460168450972b1a645ca404b804e012a026c0270099036e01480da97031f045c04f878e422fd27a2c2ab1e890aa605182a89ca716bc7294df18e3a37c2688c0351a21121e023848696df1fcc5b74525814a1492072c03101c9039e01880e6860b028c182430781460c1a0e7c0a1039d01460208050973f0a4c5cf4b8d808e2e32083c043020d03a601880e88607028c181421b8066086a0e6c0a1039908f6022823c88cb00d423242198066086210bc033042d085601982149e8f00c47a34e6d89b639b2777cef11ddd0f6e01a83da9f0b1c8c3f24f838cfe1a243458847801e082c42389cb11810aa615483029f030c547894f7f83960d6420a4f7d831e18ac7bdc07307b93de624286fc9eef39ac4104f758a2a1e624ccc9a913313dce3a189d09ee331bc3e84f6f97ae369a7b6cd0b0d8e117c3b548f9938623e27afc531199d265639a89bf10fb274c4ca48719ec21e1c03f887d139a21c47af87510e9e01827b5c457088927463e889d1137d3da60d983a690f721ec03f4f67855e0a227b2c51b0cf13d8e0de867a9ec3183c1e787fe9ebf1ff43fd83cf079a18340304f5d8c7e)) (q (ReplayFast.packedGroup 6 0x332c2c1842b0cfa1a1c3478e2d161a119c52e8a270dea1be4173879909de144475f8fe3014e08e44b54ffb926611c2716c6870da71c5c58646d19f761b445788e2d15591b467dd86d30cfa1ed47fd8ab511b6278c6668c6f0b0634b43e6846715221bfc3688ab30dea1be417387990a1611842d9849c9ff73eec3698fbf13c631bc7fd87b50cfa1a1c346868f2041408e071857aa0432c244f18ccd0b061c5c2338b091baa119c58486f90dea0b9c52a8a1f0f3213bc2888ebf12ee029c7f1501f8e8e34fa75fc54108b61112369c30b203e2ad455785311716247423389bf13c21f3440f86ff0da61db475f8ab2a03f0c2c80f891d0a622bec716c35f1c5a1f4280fc9e111b5407634886c49f9b1a441bd42ef9f760dd41778fcd15862c1c80e8b031f7e27a443183e507623dfc54e85b513da1f8a80ecab11fdb3f0c7fd4fcd86ea0bbc7e68fbb1fda2bc457a8aad141e29d45228abf06be1c447fd8205061626fc4de8c7b18fa2f9c1978823103e0eec1dc83ed07d61a043c386a9167a1d2c5ac4fed9f763fb45658aa7140628e45348ac715821c4429886810f9a3cb44df89bd120e24746658be706220c4c2c18587104614040d083eb070621fc2e88427109d3fb67dd830b0d023fb457f8a13149229e45578afb040a0d7c3888ffb137e26f463d8c7d17ce1aa41978823103e1e1c3a5874d07760fb41f58b5a9fdb0c2c29889af137a3fb45888ffb157140263e2834c9fdb0c2c2988fec9ff70d7c3e84fcd9f7640247e68aff155e31445604fcd9f9a0f7c298901d15962a9c5018a3914d2328434089e313c227944f38ccd11d2241c4ba858306220c4c80f884f2042172c33885cd098604fc7fd5021940628e480f884f14d217ec2fb8ffb9ff621ca80fc46b1c262b127fdc20307660be413c8ffaa03b0f7c298830b0d0226bc48e88f513c2208c4e98ab8a03716d46f44fcd8a623f345658aa7140628e4534868107ca32844f189e713d23334474897510c6161c18480eb069a0d5451280ef039619e477c841508320ecc179887b0cea13340bd8d3ea02f051c5a94fcd8a620c2c7e68ab90d023fb648e8feca003212c44980f29fd7222c4394e138b623842527c09d013219e2177c2ef159a281c51e8aa915a62aec5688acf0bea14ac3178a4f15ae0d7c38887d11d4e26fc4de844d17ee332c2ae80d901a2241c2e690010b95293e5668ad10a5617d45278bf70aba035c65b8a94949f2b44567862f159a17d44b78cb7149d0bbe1778fd31fa2384c7ea8feb15d614a480d4feb8a5618bc5788aad141e29d452290169fa32bb43178af69c273f541858fd115d614ac7094fd1861614a43178feb155d29ee53d801b002e006449f42ef85de3f445708b03142e2ac45268ac315da2bdc806c35f061614a42fa87d1137e26f44e38bf7123a332c7fbc9750b063f5e7f986709fa33f445558adf15ba2af457285311fed3f467e88af1155a283c53a8a4515d62afc1af82050a563f5a7e8c5291fa22a9c5638ac10e221f344df89bd138e2fdc66589750b0640342c34fd18a523f4480dca13149229e45578afb202f08141af8fd78fa23f844df4fd1861614a47e88ab50d0226bc4de8cfe9fa317d42948fd71fa13fde1af830b0fa23f9e7f389be85df0bbc5708ac315da2bdc2fa830b0a523fdc5fb8907123a15742ad85cb085e03442629016a0331a1c5805017949a285c347901588a6404e00789289fef14a418585f512a625bc2c185870ce219d40ca8ff7135e25142ae855b01ae034420f84cb08a62484448c89101e53fde2fa8671149a285c7f9894511e617342e581470d0e10ac50b868f1fc93fce21584f30aba156c06884cb1fe50bbe1778aab15be2b7455e8fcd8a62403a177c2ef15d62afc295830b1c2717d47098fcd1289384e2ae80d7196e2a62177c52905de2abc8078ac085df14a42fa9013154e280c51c8a690d020bbc5fb8907123a15742ad85cd0b960c44189844f089a04fc5aa8ff71112160c06d8ccb0396384a177ca691472280c2fa852912a625bc2c185870ce219d42798195202a25144a58c0311e617342e5813f028e109c26188eb06220dfc1c3884b109e2cf443982ef04063fea80ac55d02162a4c2db8a250fc5404e2fa85290f960c2c7e8868111d6300c294855d01ae404665b8a90a01f0c2c7f5c6811fd540364838bb10bea15742e5855b0ce219d40b880a9084e131404e803f1fee3fd4553900b86162472804caf5155a314455f500793c61a04474500591e62e3c68d8734a0073f2c0a450018b06161c7fa819b123a05241868fff909e22aa7fec195016205a40a44ffb8e9a22da7fcc36f0fc13fde63d8ff5123a0c444278fe510e61c143a689b89feb19fc3428fe49fe7114c490892b16aa1a2c2384ff191da279c7df4fed93c23efa7f4c91d13c13f4629585f51fd2254c4b785830b0e19c45e98357013a13cc01f82050a563fb434186851fde25144a788f311fe17342e5894d027e051c2618fd09fdf1a14341867f007e37ac0688fe29fdb14ac1858feb8f7623fc4e94fe98a560c2c7f3c68112393f9601f84f91fc711c400789329fc30c2c5fb8c7d123a0ccc4a686830d0a036406883b916aa34fc7efc6071fbb113c2ad4fdb8d0e24727ecc84f12713f5e185835f0e2208143e88ce91d4e26fc4de89c7089e11345fb8c7d123a) (q (ReplayFast.packedGroup 6 0x14bc5aa4eb193d2218c756c3e51b1b0ec4813453b8a5617d468d4227955e18cc55585f50a5628d44ff8a6506163efc4f189e111d2240c48390570d1e346c2e685cb027e051c0a284ad095e213c439887f07720fac1c541e383c60bbc7a4822715862b043198aa70a762b1c38887cd0e221a045348a39140615444df89bd18f62f9c411881f07da0fac3c3887f124a363400681fb0d521aac3a584509b1b241c75687b906260e0c6c6884e9d5b415c48e8c518a72213a458c3e506ca3ac229dc5a70fc618cc46d83e513d2218c1aa8a25039638f2113cf4903c60bbc29d8ab114ce2abc11386ff1f522ad43818ab30b4a27045e3904b036e1a5c34c86631f86250a113c633044e2ad42d387e31162384455948b186aa169c3408a3513fe0c2c29e8781177a207c29c853713c627844f48e1d1c76218c6cf81ff109623341aa822506de0b0c1d88fae844f28d44ff8a651d5a3cb43e68c510f12233c11389bf0d020c2c48e90570a72213c0ff827f116131463198f2d0f9a1e243c389bd10fe2f9c1f688228a773d240f182ef061614f429d8c510c5a18cc57b8afb0d0208142d38fa90b361f8c37f846706aa38ec4c48db913822be27d4c5a70fbd314629d8c511f513fde5408a5116b53ea658185a71f7e1f8c4f488631fee27b229dc30b0aa215f41af8fa90c662bdc5098a790d02081438887cf137e31ec63e891d0d521aac1978333015e1d2c3a68423077614ec69f4fa98b4a3ea437f87110e16399c58089c1178e412c0db86970d32198c4ac8fc39f6a03e40284fa986be3f0c3e74f4983c60bbc57f8acb15722c1c7a48fa9162140364e1836f15493ea62d387e306aa1f7c37f830b040a14f43408e3b13461c6c58687410ede3c4271dcc7b18fa1aac71d83329e930c2c5838ab9040a2a3451385511f520d7c3e789bf18f631f419783bb07721a0482b86a90d561d2c7a44fd78a7a16a476ec0ff0b39078e7eb862d201a0bbc0f18633155e2b0457d835f1382169457c870b0f021a1c3e789c516e23b720f1cfd70c5a40341778b11144e29745468ab915fe2b2c1af86310c6a2704586870b0f9e26fc0f189c4a0af1a3482ac5371239078e5b8830b0d0e247429c853720861b743c2887f109e09fc0fc81e2a087088410f8b3e9faf4034177853d1fae2c4455c8acb06be0c2c8218b0d0e161f3c4df8c7d08c216942bb80c920a70ec419850518a3619c2827c87b1241410e3488717209540f60fb8d4e97d32fa43e74fd7a01a40f47eb503f93c631bc821503da07a31644f189e911f23874637886320862ad41f283b1207e0d5c20982491299410e7e387d0a07f0ec41f28ab506ae104c4a682411b3d40f681f83e51046278c4f488f918de218c81e86912086353c0fb8b24a0870ec4821503d87622c24559903d06b6353c1248412a09b1db464a504b93822f1c64a8517036e198a824c447208f1b24362904585720852821d0271569410617f8412a07f1bfc46d89e318de1c5c81ecb0915660d7c3e7503b81fe0d3281cc3b9206f0804197422984ae09540e98228a06b24ac490500d8da20bba7fbc3b1199f0bfc4e146d18b4e30e2177c2ef0da2333a716c52913c6279c4008ccd1fee23a2667c69d1f76333c7168b11144e297455c8af515d22bfc8068aca9c5b333c7dd8e2d15e22ab47f68abe9c5b333c7dd8e2d1faf2a9c5638fbf13c631bc719c3650fa138b67dd8ccf1c5a38cc1858adf155e2bec294835f177a1f4457c89bd0d22332c5f38583103e119c3b686f49c670c2c34e8fbf0a62278c4f38801199a31bc47489750b0600fc71987d106be2aac4ff8fd69c6700fc5728a1f1fad334e66989bc9c5b38cc5638e2d158138ce81a86ff1c662bea81ac30b0dfe1a747df853113c6279c4008ccd18de23a44ba85830b0e1f3401f8bd315ca3f5e2fa8fd6999f3eec6678af515d22bfc56585f50a520c2c39090350d0e2e2c48e89af08ce254c4b789450b0e19c433a855d0ab6146c0858447093a16dc552503586162bd457485290bea289c3f0836f154a035c6f58945199623cc4d785830b0e172c346868f01da3f92667cfbb199e2b745568a0f14ea29145758abf0a560c2c2fa8721177a2bbc7df89e313c2279440088e9120e15742ad868d0d1e346c2e580d901a2111c5aa84ad0e5a342c69f81f7077240ce17c88b6999f1a747dd8721199e2af456085290bea3efc4f189e113ce2004666890712ea15742ad85830b0e172c2e686750152107c256813f021640c622980db111e24a2667cfbb199e0c2c56f8529177a2be43f0835506de2a6c06b8fbf13c6200447c855f066640be22381f71a15333e1858fbb0a622ef46674ff1831e1892667cfbb1fe21a7466787e106aa14c418587cb0b06161c01f846717a6315c3b6881f13c627a447c88e910c610ac1f283b1082a25341988f7f038607640549000912f214c44b4ccf8a62286c7df8ccf007e0c2c57185f51f7e278c4f3880111d225d47eb46d185de40a4368502d99423dfc815c86313d140a63908bc2a04f0bfc1ab8412a04b278c4f089e911f2240c431902186620e347bf841502d202ac0c9814b01ba222c4554bbd8d0e1e045de4fe393c2207a62bc6910e2a1bd2368c2ef0da22b2c5638abf1f8e0f9462b4e2d8dfe1dc479646d19f761b445888af515fe14c41858ab906be1f444df891d137a) (ReplayFast.packedGroup 6 0x426e1d883e521362454820509b98de1f4457890998a8a425e07f85ad0b39423e2dd82491f7d423627b86708493278c47c908506162f244f4886313c2240c63783e50762135c209838d07162534198824903aa03443e6814b14aa42344554caf861616ec5328a35156a0f941d88caf0fa2208441189bf0c7e18f463e8903210a0cc41c6838b01a231821dcc3b906ae423a84aca631ca629da847c771211d424e2d58e10a11f423c7505091869608746cf508f8772421e4f48863210d4236255884ea11716dc70850898b56129a17ac7ab0f520bd47d8508787ca41761d89040895714b434688e887730ee431c8aad09560d5482e44ab94ce28041dc862d0c722ab42a28f090c3e18741858375095620741d88d4d1522419e06b8f7f19020cc26a6c5450fda16bc2ce859b01fa03e40af85f10a1a10ec25d44ab94ce28041dc862d0c722ab42a28f0916c20a4431f8a3513fe29942dd83e5095620821dcca3513fe299418583b907ca0ec441189e313c227a4666890310c60e341c58f7f059a2a446578355210e1f8c2d78aad0a5223a42c1858703c214042159066995f27a443189e11206278c47c83b107ca28d44ff8a650b76253426b8d4d09550ee61dc83ed103e278448189e3199a32bc843c35506160ec41ac838d1522066c3f185af155a3c2e2948586995f0ee41f6881f13d2218c26bc3b1038610521dcc81f13c2240c18584d7077209e46574d4d87720c2c14a8caf87ca0e2a26bc81f1a9a1bfc6578a3513fe29942dd84ab93c623e484289e112060c2c1f283b11e160e341c5894d066202ac0ea814b115622b4462884f10ae082c226860709561d5429084d69f9714a44744d4d9a9a0d541ac8cc71521353640f89e311f242147e58d4ca10b0c2c1dd902181b20cc27e5c9e11206278c47c8d3513fe299418585bb07ca0ec4198838d071603440ea814b115622b446288571afa082a785c9e910c6278448189e311f20c2c1f283b1071a0e2c19884130156052c1608fca9c67078c7198f0b20422c4a841c01b002e011283cc33102d60e32822c73509921cf2810d021161d40fe37b90338d921b140f29044a0432adc2dd9020a04b11842bc502186be2a2452c8ae707ca4084650882110462bcc281862d0c7e40fc3e7870b13822c2a785c3750fda3c2c5148a8f15d214fc30c881510223c2415d903307ad3c2e785902515c941c63aa85210f514096555835f148229c4812863f0c7a1f4481fc9bf139231f4481886306160f941d890789e1740fc1ab87ed0c32205440882bb0a7e365c1ba90711f7e18b47858d190bce019c0428b15210339b42bc507f840a1c445d5894ca0f7081435750718b76408281fcab5207e186429f8d9714ce3c243168fbe9c67078c2dd8e3315ce2adc589835720e218e457985a71f52408483d8b050e2a2c2c83ec7771d4141ee3f183e513a60ec463e89131efe41de1b78aa2a0e32adc1ab8fbf204327a443189e11206278c47c830b07ca0ec4810505f80c225a430a4e3386ea38cc547872f15d138ce3f6830b0b7638cc5398a0d155629c452090250c5a18fc31e863915ba15147848b6120ee417c570876307ca0ec483d90711042245448988f912060cc41c6838b015605ac630c2cd18c141ee1d8830b13c627844f488f91206218c83cc331071a104c7bf8415015605a417980dd111621fa83bc35506ba1f8c2d78a96a0bf1fb482f8915134a41c439f87711e2141c640983af07ca4102784c7ed102a204478485eaa0bf23e44e95025861616ec1f283b106ae40944114e3386ea38cc39750338306062c2f785791fc3143c7364e338fda186440a881105760dd403183d68e5f1fb430c881510220aec29f8d971e160e0c0c58075170617bc05d8f92870714fc30c82ef8b6215d20f1c2ef03c63f845658aa720662b1c7198abd158217d42958633137e26f44838be70b9a172c411881f07061cbc48e5033957a2b048199059158540ce3198a691472280c82f8fbf06260c442fa852b13c627844f28801120e156c2e6844d089e0e1c09f837f16aa34fc10187572065417e3198fbf0a56401a82dc7171a153f9e7f387ce9fdb23c44f44fe18616078c1778227144e29745468ab915d22bfc29585f51fda2c441af87d1137e27145fb8c7d120e2474759855d0ab641cc33e80d901a2109482d86310c6a3f845838d4f088e2a3452e8a2703ee07e436486cb16aa213c37f873f1a7e21fc26587750f513f861028fe0a0b710942e584c51a7e1a3c5aa4fed95d217d42958ab91fda41645834fed8616081482f90651549089e18581e305de089c82d835f1fda18cc31f863d15be284c5248a790fa226fc4de8bf718fa2f9c8378b3d10fe41c448e907320ea156c2ae842501a2213c0ec8d4ea0eb182c3038b58a0e70d7c81cc30b207141c656f8a49142614b4297884f03f2353a831c3330f6a155c3554fed9fda089a82dceb11f7e18cc56f8afb20c6416a837c3eb20db1e24410506b914a2642834c1f9040235fa833cb3d0162212a831d0630c66419c102830b06ba035c19988f5135e19fc2d58e1115f1418e319862d0616149c8319067953641962d78de8a0c708141ae80d7066623ec5b885ab1c22166c57c8467136141865fd8562a0bf0d745fec0d717fa34c282ec5ab0fc5416e57b90598b5630e27e1c4471f5f1c546854f498a5a))))) (q (q (q (ReplayFast.packedGroup 6 0xc2c872473198be052a003ccc70b76078c1f28007155614fc39883551f8e3a0c55a50ef8036005c83cc01912851cc64ff8a6506160ef439890791046278c4f088f91856240c4a68e7d07160a540ea860d10e623146b9820aa0f31cc451a8a6506160ef431f863d20f227544e788f912022f9c198838d071620840558c60a0f318e4556863d0c7e18b43988a3513fe29941de8e7d0ffa17cc30690790fa22ad4850c5a71f5215cc2458ea2a0f30c2c4df89bd18fa240c5f3894d0716208415190a0800f0d5c0034bcf8156037245ec01912ed222e8778aa0800f001c398c30b077a41e2003c5bb06160ef486d89d5139e227c47c890117ce2f24198838d071632844108823015618fc0a588ab1116225406e80f50e6223a445e8007179e026404b8116a1b70ef461a50799ec227544e788f9120241e25e7c63d0c7e0c2c1de8bcf13aa273c47c890117ce0cc41c6838b1042032c6304bcf8c7a18fc18583bd1cfa1ff43068bcf16b22cf43c4882113c6278447c890321b60e325e7c30b179d43ce7f580dca1e327644ba8674815302a429a8586a1df18b431c8fd715e143b63c3887a822b00a40138001022943ae23086cca1d311842bb50e781fe04c2872c33101924092871c8fd18ee0452870c94d2072437e0fc8b52a1bb14d40588586a1b70c2c81c833110ae02ac456814a998f078c6638ab921af0d5c86b50d9832e19d286bc6091cfa275463788f910020c2c1de87d1129a0cc450a8b1103ee035c5838aa520ca2bd42948dc321ab23a4857c4470cfa3b1639086c8998f078c1f28cc6979f40e414c8bcf11e9393618589d5139e23e448090d50719331e18583bd0c1239f44e7890117ce0e341c5882110460b3466386091cfa273c5f388230c7a18fc41083bd061624041c582cd071a27644ba89d511f220042dd8885218e39345328a3510ea2cf4456814b01b20cd42ae81d5217d39361ab8801218e208c31f862d10420b3465088f9061625348429039066207e406b8e4d21723b12663c63d0c7e182473e89d518de331c55a90af0fa1331e2dd8cc6a1ab0c2c842833101a2052a663c6091cfa275447c880106160ef44428cc706be29545428b3d18be431c0a580d9066a15740fc90bea18f14bc068855c998f182473e89d5100222144ec8975139e2f9c63788f906160ef43e8894d210a40e41988a55150a07e40688cc6a1872dc445f4c558c963152846c5010b053b165228a75198d39365308a31198d38f62aa8873109e353634689ae998f092460ac63d2119092643d90c31679078e0f1824915962b2455390c7158e0f947628ac3182a0d541b18cc71525305660a882313ca3acc4f488630ee21fb417f8e4d1e2130563168639157e353454981cb1c7a244460a85ab1c22434e3bb8ac49a9b29ac50285451e12187c30e83751a99434606a81189d8b29ac5028375219a0ebc8688ec5104627a4867c86320813b165358a05219a3bdc1d7862d0c722afc8678a93039610547628910a1a30d8c85a8a92a19f1514784861f1a9943363f6881510261d8c5b050cb8d221b1a863c3e5218d43260e58a92a18f3f1c3e88ec51379431643d8b3d20ea431485f8e04a18b035406690c39a7e423c4254e33923e2cf2653c6391e15092618581e31c66092455b8b13194e2a8c1ae83e5216d430683a8d31217f14b4297884aa17b16ac2ce5087888e1b2266ec87b167a21fc4278d3f20ea423a653cab7194e0d7c66e8b0e994f2adc2dd8ca7161e0f948328af3210e328285dc62d217315142d78edc994f2a2452c87d1137e31f41f28ca71a9d0926719824903c542ce06c80d11a7e21cc5aa83b990d6087c02582528493092455c835706160ee48598aa5216f0ec483350b58b6e30e244bc52915e90ee655c83b916222a3452e8a270616225c57a852921662a9406b83b107c20f8c0e5833111ea23f463e8ccb180625d44898deb1df2270c305860710f60be469f50b395720ee465b8b10a15b2fe46f5489786160ec48328aa501ae0cc4234cc7d1226333a1dcca8d14ba289c18585bb06be1f444df89c917ee31f44818863210a40e41d88d4f066207e40688c830772135c0a5838c87730d7c3e889bf18fa0c2c5468a5d144e0ec419880d701a2353c0fc9039210a26f466583e107c60ee484e8af50c6e14a42c3858301e611a444b4c83915622b442788570c0e423a1dcc54506be1f444df8c7d06161fb41d8833101ae2a944e28b7107be03fc63485ad161a167c385846708ea0ee43e483530cfa320a1dcc317063225aa124c3b9049242b47e38ab4a16303fc63450af86c22a44316863921322ab2856c357049142ae2a290a70472168c327908298d316b463450a98f022c22853c239090a420a852c0970136095a851c2c705a2093a850c2cd16b542763e889bf17ee4272653c7d1137a2f9c411863d0c7e20844df8c7d210a240c5fb81f900560c2c8508201005641d465350a1a1364284296855b084a2472850c853109e22b443f814b059a0e4a84fc87b167a34fc83a844f0ac5427643d887f167a34fc83a908f109e426e29780d11c09423e29684490ab532be6378904849316ec1dc8caf211e18fc31e863907ca0924410862d06160f941d89067213a23fc4e487d121362a8284ec30b07ca0ec483385bb210a0cc4068909b1542298451887d1137e240c1c68c610715) (ReplayFast.packedGroup 6 0x4384363852109921bfc4db8670a2f30d5c1d8894d03f20c2c19882ff0a7214dc87088530a42223433880dd12f2218c4e15177a04a1f0c8ab517387620c2c55c8357066203242a882ff151e28a439f88090ec21d8c771807515ea059c812852722e624448bac9c3201a4574552517387620c2c1ab8331199602a44a681f905fe2a3452e8a27135e160c346868708ce43844298b0d0a42223462b80dd0eda270c70b87aea2e304dc2f8516f8a42134c3d44e3d8aaa38f434789aea2db38f433885211a7e3d246a68b549c7b181c71e516b8d1a213a369c6d30d9145a60e481790ce9459e23091658a7a16942b951638cfe2c328b0c53f0c3215d28afc53f0c322c728aec5b71895456e3ac87a89d7314a475c453b8a760f9476183bd22b327846158c34a2af1c843634c43988639f28aac35d1a45454e29e853f1f7537164ed88631b8945462998582a29b0bec3ad87aaa1fb1bfc3f24eb19cfa39643384cbd813a3ec229dd11f000e3ac41f2914d155614ec31686330c722abc556822721722a42113c359044d14ee1d883e5146a27fc532830b104627844818907071632f429d8aae997b0f9441189e910c6448c548830b07622784481838b071a278c51a89ff06ea453c55685b706de03fc87e8c4b197a2acc55884671c7d453e666830b0a52160c86e8f0b11d210ac0cd81e12001453688f8eb1156e0dd48a6862d0c6618e45578aad0a7e1fb430c85a7174217ac2ba81af017e441c071815ea29b3ac488f8ab707ca0c2c1ba882313c227a443191231522453455785b514ce0dbc7678c4b139a2acc5588aad0cfe14c448e514d93d2218c8918a910b6a0c2c1d883e513c2240c1c681370a7e1fb430c914b8bde17ac7f08572a29316bc3f2514781d63c2a8a2c5290b05450e38d8c949d633ac489e5141925a11ba89fc0ff0b5e04ca767c5b71d9d2dee07f85af16f544f61f28ec2968716ac5a1513b91e625b289cc5070a4944de7c985eea26b16c458e4c318b4e2e8475181030b4e14fc7718573220e039421985e900e230c2889d1130bcd44ce30487d1185a39f2898c52b177944be30580d91bd544b633e86dca25714a45de51298a9a0c643e451178bf6445a893c681160544964f4886322470f94890c3b11efd447e4218006a23b144c331511b8d1a247288cc3af1b01445e09f85cca1431a4485051158f022c2a889c1b30bdd444673685eea21f19e42668674a21b08ec37e510b846a0d2a883c181017603926aacd550fa1440e4818912a1f7060405d815f216f10d426d808f0975428638b8c9498c30c2c198838d071603440cf8c609aab271c4ba8a4e8da313545ac43ed86c234b406b89bf18fa414a1bfc30b077635520f1c1e31a7d089e18590b683c71d1417a400783c6001c5658227158217e488190fa844f001c0f18acb06fe089c36889e910c62af480d8a93220e3a0a1f5c3ed07d62cf2368c00703c62b2c1bf8abd044e14fc3688fbf0be618b431c90a1157d1b461bf8abd0da22a4c61f89db10c63efc31c8abf0b4e1f8c883c35507ca3712368c37f20362af2113c00703c62b2c1bf8abd154e2b1c11389e313c231bc6158c3f0be61b44549872d86d21f42368cac70da214fc55388b10e22442a368caa70c5a18e455f87cd0e164432113c007158e078c565837f157a29a451c8a03154e1cb41b487d1137e271c6378c2b12ea089c4118f0507da0fac883860d0da2314c565510790460fac1f687ff0ff619c460a83bf099e2d6a113caa706d21f444df8903185616ec5348a39140618b431f863d0c722afc113860d0c1e441c410910f167a317c5ac83bf0ffa0a641c5838f0626052a883ca691472280c1f586d1a20e2cf2113c639157e18f431f862d154e0da43e889bf185629a451c8a030ffe1fec1df83c10da22084113910f8f1a44364e08ac48da318f431f8a691472280c368510b958644262d98b1c8e5b2a4c1bf8abd0e5a3efa883cb59220b0efc880c7510ff942ee37f87110e162b0c7e68ac48e5b18b431c8fd7157d0dfe1ba860921762b04319852b21f6278c4f08c2b120e26ec3ff85cd0b960dfc39688e8a1f7372456050bb954e43ec1b1910115262b1c30483e52176440e4f08c2b187d42ee650882321762afa880cfc721f543f62a290b0a1f743ec56383e521fa273c4ed8be710c632844118abf0c5a42e45498dc5876e371287fca6b002e006c00c8962a1fb182461f50fb8c1229a451c8a030fa226fc4de89c718562f9c4ba87ff0ff630541df83c121f62084411863f0f12089a6bfcd7f0ab543ee5348a3914060fb4368c3eb044f2cf43a78b58800f078c00382270da1435e08586749c6f1f3c37f870b21f22c32368cab921ae2ba471b8ab921ae2ba47d58e7d13b225d44ea8c6f11f2285458387d116221b4480d8e0915491b463688fba844f001c1134fc19f82273a7aac6091ea943e62308d0a998f14f42bb42ef8eee2b8a003ccc7000e2ae457482ef1c6f0d7c1ae8b1120362a92058c19b0162052a177ccc7000e2ba429f8ab90616078c1de90e516220bbc4ea88f90662285458380c915d216c487442ef95d22ae429f90e516220ef473e82ef11f62da457485b11c6d43de0d28637167938de2f98573088e2c747088b071c6e2c3287ac67f0e0a1aaa177c5f306160cc406482eea1cb34ec73e85f318160ef4574907f160e)) (q (ReplayFast.packedGroup 6 0x47428e9c777139a207c27f803f1042261c0d287010cfe1d4c88587a910b224cc8e986a716d2275c33487faa3a713fc20f863908dd27363bb87010cfe1d4c4f189e113ca34d470e8c2b1d662e8c3538cb1115227343fd87fd22160a840e984d102f621dc4638b45041147465ac91c8930f1ddc3808753059e0b1445489870f55473e1de85ff239b0cc45fd855ca39719643c7883ca39313fc8e3c1a516794716119836d04d9470e06591c1861e0cc28dfc725237b013c2514b578d0e2d5a8ddc7110f9d46e622e9164a36f006400d8042a36b0d7c83f51b38a66212a8d8c031006a15ea8d7cbf121e946b6323881ea35714ac2e651a9817203928d3c9c115e5469606b8d2d16e72dcc19851a38e1a2ac28d0c1d90415467e2948587233b380c3e8519b999a16228ccc13f1101465e3a18f1ea1c700a40138bd31792438c4fd5195914a256a8c9c7530f51050629480d1028146462948cd2a31f23c44ed518d828e04fc06e518b98de1f3a8c4cc0311d5461e17b84129a470d6469151858a522aaa8c0c2bb07ad45fe3878e9ea2eb35ac8b9ccc111b544fe5b488bea23f3acc3d4510b813a026c3d84c378ec230da882d0a5040a29f274fc2051d3d43f601f803b0b11439643d886700954356227875520f542ee34090af8e821a9a7e6c5fd0ab526de4db8acb000e447c857862d0c6618e45608abf0a8a0f947e685ab1042166c23e90d2a15f0f947e68822a01b1b6c3da85829f9b27846158c3f0bf22b043048abd0a7e17cc1db91351ae62b0a71fd1051c7e34fc77dc60d0eb21fea71fc60f07821ffa700c317221536a666688011c023c2a4e6c8a90ea636a45d1413d903e278c4f38801199a25d46f590d71e15001e4db8acb154e001c1f2813d0c5a18cc31c8ac1157e151417f85ab0b36119c23e8ac50eee20844f189e91c3a218c4d88e4d158622be5498a2522b904f6553813d1df505060798586827b0d541f282ff104627a44318e4d1526279475989e11206278c70e8d3513ce29a451c8a030b6e3b3c8ae90fd158a2b0c3bb821f1c7e19fc83888a91e221ec412182210eae147c87a841f02822af409e81c3082e0ed469f8f4916aa0c4c474413d8a3e08847d89043076a04f4189838c828329a451c8a6b14060dd42a889cd08a22afc490887b16aa070c0a080f1115d3bee1f2882313d2218c55382ff0832070c20983b3076a393454989e51d66278c46c8a691472280c3b88fcd0f6214847d88b5910d2012c12a82211df53f3654987091df72b145128ece9c9b0d8c71bc1cb0831001e4db8ac71f8e26dc5638acb0fa226f45f3800715260f944118ca10c5a18cc55f90991581001e4db8ac71592001c55e87d11392218c4de8be7137e240c5fb8acb14d228e45018aa707ca3bec0e58dc71046318c20c83b5076618fc17990c5167a00241888c5f029609fc1c94d038eae1eaa10fc68b043e1b72641c2fb11631d1c3d54007936e2b1c553800715861c444db8acb154e3f1c1f288b10f9e18b431c89bd157e2f9c4e090d31041001e4db8ac71f8e26dc5658aa7000e2b1c641861910122b0485d86331161320e5638bd708c2459455f83e51941285638b8fcc936f14ec55c89b706ae2ae46418b07142a23fc4ed8f8c99072ae471b8b11190623fc4ed8e7d0be63eac3048ae90a7e44d2641cab91c6e2c446818ae90c1239f44ea830b077a2ae48aa8aa5174e07dc641862d2302200418590d50ab5320e5138ab9174e07e43048e7d13aa20048428a8d207229741de830b0662034464189db10c63ac471e81c322ea273c47989d510020bcc20582491c9a13c429585ca9a070ef4185833101922e9c0fb8ab91c6e340c5884fc39cb219ea71ed0f11cf9340e2d8872108c2340c3644e37877a0d7c83f9133160e2ba471e8e7d13aa23e46378ba703ee38da71ec35f22662ba47d5853f21c926de29d8ab9151a297451380071626447c1d8835705fe26dc71e8b07040a274c38788fb18fa3acc61e891304ae093c4e1841b201a104c02482cf154a06f40e4866d227e1ecc57a87550eae2d6487b4e3d95720bfc1d8917315720d5c1d8830b066203244db862d151a29745138fc315d24554552917f122a24448c0880106160cc40689085129a07dc81c8e3d135e42bc2ad5183888e3b128c0c5290a562bd485c8afea2ff2ae417f91749f87454c81286191f76169c87449b795720bfc1ab83b1136e2c1c10289d30e1e23ec47a8c7d16d230f4665891304ae093c4e1841b201a104c024821d154a06f41ef913f06a22bd4075834b0f8e3f0a8b6c86b10e53f0e785858715d21ed429885b50d562bfc22386190ae526de55c82ff076245cc4db8ae915720d5c84283b106160cc44a6917f03f207dc068903905fe460c8c08a8d14ba289c8b689af12e21a1c4008b0d1f86156a8c1cab906ae0ec4185833101a2421481c8a8d14ba289c71e9181922245d28bfcab905fe0ec45468a5d144e155483485210ce245e48ba517d87c20f8c59f5175a2ea2ae28bbc1cb01b926de55c82ff076226dc8b9cc7d122645d24dbc55115720bfc1ab83b1151a2974513830b0662253406481f722e645dc2f9861915fe26dc0e49169083645e64318978936f0d5c81c82ff076245e44db896d122219c433a841322f7147c29081c307c22d6a4dbc94d03ee0c2c47985cb135e1734217867d028e) (ReplayFast.packedGroup 6 0x17cc49f867b0ce2072c3179236a48f0c244fb89ef004a0bf420190211f6149164e38975138a3acc3d8840b0cf5490e3be863d103d39e60088015002639e2920cc0913a948fe7ed895ca47b1e44049523b877a274269bcd370fa13b8600a80130022001c4bb87c50dfe1c347705239a09e114a91bc9fd0b52008a91ac3df002a004c008800712ee1f044f780250c5a069441e8cbd0eda47b2919c31512c62824166c3b1059948c610383c3065d48361f2920ca45f00540098011000e25dc916c35b140948ae00a8013002217cc3048d97135139e64cf800712ee1f1c01a8031062a258c504835b226626a42bc85f31cf21f42914c7d112ed3b867708a18a44f1d2450c521f802a004c008920d002a004c008800712ee00d401887c70af217cc1ad83b107ca1f444df89bd18562f9c3ff8823243e267a6eec8690095318623e8a1c8b7f1c441028ddc859b0f9400a80130022001c4bb835b061227dc4f780250fa226fc4de89c917ee31f44818be710c60cc4197908507160e34410882318c6104c06881d505360b340cf8c610b7e0922911c0eb037a04aa90fc7c7006a00c400a8013002215e430c8633127d26067858a10800f001c50243958d061a145aa4007872a16ac91080110026005490f899f130220fc393800724193086035802f006609b413882d9060526061ca898118412c5e5fc8562930300440098015243e267c1ca87c10b561c84393871b0fc628644a1895d040a26044c286290e7e2c5c409520b85fe093a4c0c355072a482c506830911fe2604199521f861200540098011243e488c39087270e3628644a1895d0ea60f1c4da52258eee3c7a911c3950b560d541ca835913fa439e018802f21cd487e1ca921f06aa2fd290fc7c51dc228641ca920b141a16ac3f2921f1303035c4c0521f872a482c5068309002a004c008836d1286081419988f913aa0c54504921b8c1239f251fca3f0661483618a8940a29f261c4ae4ec5840a1c3c17f91df122a104a58bc06b00d248324c0c36f13f90e5650887c700d200d4018802f002a004c008914f0be6486c4cf8b1713020e542bb8a0d12c638344fe81a9826a04c40d481cc872b260450883951452004400980152436267c8a785f30b6228347628a1d162e17cc00a801300223b3c4af8e0d12c53b1600a80130022283458b85b712be487c3908a190cfe3b124c0ca11072a28a40088013002a486c4cf914f0f8e48544c087db0fb2488601a802f00da44e62519139094d2606506852900da01a431283550be60c243e28015002600441b7895f13021f747708a1912c62ff41b6820512853b16294830911d6300c762521f8f8a3b8450c867f0a5200d401787770e023b6c23384a10a3619c44b888011d8b34cc5024981941a14a458b87c10f8e01a401a802f002a004c03680110fbe1bfc3908a190e3625743bb867f1db6119c24f851b0a4a1414338808f0a1225cc75985f10f52057c1cd8980872b453c0088013002a486c4cf8395107e1f043e3806900da487c41b851724421e447628092a443004400980152436267c8a783950f8e01a403692211d8b195c762522194220054008801312ba453c90d899f072a3e6c41f87c1243e20dc28b8b17061200d4017806d0126197c17386190a4a28343438529123a254c78580eb0942127c3ee8350a43f453c0088013002a486c4cf83950372487c1fd8092a43f1f1c034806d0caa3b124fcc3fd01250e561ca87c700d201b44fc8ec5a42a18921cac7c1107e20e43e2806b006a01b4019839510263b143b44b178f821f1c00a8013002218b431c862f145224fc41f8d4110720ba44fc83f9073e487c04949f99a821f0441f883905d21f1c4fc806b00d201b41fe8093162e487e28885f0a43b023c3cb521ba29e1f1c034806d0ff218ac90ac5b11dcd453e50887c7002a004c0088d97141a14a48a7899f062a28240098011002a258c5068609187e275440088f91a6227f41b792151432274c50085b719714866863820703fe036490bc44f089a2d4a90ac7c5006a00cc7625213935e273a907c4f31fdd453e508920f145218e43e38d97141a0c244f7801500260094008831512c628241d883e51942089c4f189e112060e2c8a7838ca423143c2f7520f8f8201ac034883f102a483618a83d6a4171f1c2d38ee6a41306b40e65207839a04aa74ec2071d3948162c48ed90dc1480e21e8507090d4806235846d167d339e40988110d8e063c67351ff87a60f5477e807509d220428fec72f0c32205440883d307aa13a403a51fb8a5647e62fa8d30a3ef27543fe51f58a52035c5fc855ea3e710cc24351f1874e0ab41d651ef93aa2d1a8f6c7a917c32f843e751eb8592076c14051e985fe1c4c3d851e7878e0d5c10291dea3cb1c3c34087710d4e478e7888c7b134544fe340913f1d3d47861e581c50835477e69a88f90d5247763db832e9cd739ac78851db8fe60fd41d251d9898a11428ebd13f0d4d4756342830d11d12d460ff8b50a3a70f343af87fc96ff1a144e6c30d1239261e3a9867f0e021ddc4e6881f130e1b6c5bf8e1d134a19a43d449878eee27344108987103e1c0433f8753007e13fc8e989a5134634d470e8c2b17461a9c65888a90ff61ff420f84d102f60a848e891d7125a11bc2bf91d4a3af13440e989231096114429791d591d20c9453451d1807e))) (q (q (ReplayFast.packedGroup 6 0x1cfc00a8011002634345108faf12ba1dbc1b68b4b92861c2417f8b4b0f554a96431894e9697004c00880151a1a28844b183571f5e2d2c1ef895d0ede26844d68be710c641744a083f5104228a2927c2e504793ebe01a80331f5d2d2e9278d0d144200d400a8013002200cc4ae876f0d4a1b34364873f0f7a4a945a5836d18412d2e10e80150022004c4ae876f128608f417f870905ce1eac4d28e1d1b3e2d2c51452a58026004400a8963000e0d2c1a9835506de0db4075895f12860bfc38487ab134a227c91085b1141a4a5e0e580d702251a9668686a4a49f005400880131a1a2884927871512ba1bfc94b8943133e1d0c4b192a38ede4a7a950c2e704794a7e17f83c71e3d493e035803500da00cc927529786da1c8c610517b8ffa416e61589129a1b343450e8033006a416a6c8c21d06a5343600a8013002234344a1929722f61f2c0038035005e00cc17f87cf138a3acc5b8929f0e7e1b2c33e876f0f621b6c36e851b08ce087424f89631b220d2c1a9812506e54a7e00a8013002234344a1917b252e1f3c4e28eb3253b0bfc94a529b847a0d4a94cc00706960d4c07f83729b23272443189bd17ce26fc63e83df104228a41fa8a09076236446a7529786be281294ac76f0f5534360098011002a258c1ad8d0ca52723341124d0d806a00cc686873f0e4a1b3291ac2cf24694a460ee81d3065d2d3e5a78224a46b0b0c2094d0d8fa227145b88eb3137e21f463e80150022004c91a895d047e27dc0178025006634343b7868723da1eac39987350dba0bb417b82fd03b608741128267119e130c1b588e510e6257c4b1837f23d548d601a803324691e963d2841aa51f17fc3ff4feb9fd6036a946c52b0bfe157281bc3c3206d4a2e1fb83a4a5130f0c19792878536104a05bc0d1016d4a161e281c924e54a0e33e86f6998f16a466352818c12349293fc3c3066149f6462820aa4f713fc36d52798b5a04b291ec78f247939de73b8912a4ef0f1c209527585120eaa86fc20121bd40861e29020a4e71f446358414a4e31fbc40b526f8cfe2572936c71d0fc949ae42591c8a4d314f42d28ee6a4cf0f1c06b860924c548ae00a8013002248ac525526585c60eb2919c5a724652fe606b8bf91a65498e19888f924c32754692525f8ea6201292ec5b100d200d4018806d0aee46c429f8626a29f1c6c8a7525b8ee22e5a8bdc03500661bfc385917aa4b32484433804b01ae114292bc4d10ff549560558148a2030f3488052538fa2380e7018588a49f1dac366524d806a00c4923c619246f14fc2bc490990ae242291ac7191a1548ce29e8ee6a45f18443fd522b802a004c0088609245614fc4d4521f884212ca73cc52b1cf148763df8834a1b318ec86c52078c12473e3868bda9a1b1bfc01a80330e1a1c1c686517b9a16287289fc6091cbd3d5e2d9812c9dc31c3c89f4e7981ae473a6bfc08d243926065b889c5165d1a963908a20859b26bc4de40078f8a00d40198e791402001c50c87250d91001e00a80130022001c4bb924f137e31f418a8a0912c6353c1d8922f059a272443189c51d663b843e389ef004a081c7ab82f70d4a1ea44c0841507c6491c65e89a906fe4934773498193ee27bc01281c903863ec2352c013002200544b1800712ee493c4df8c7d062a28246a782071eae07fc16689c51d663b8483889810be6271c4ba8bf713ee27bc01286a50f4a48dc33d8a0d039235fa7abc013002200544b1831514120ec491782cd249e272443189c51d663b844fb89ef004a106c3d88413039245ea73cc2cd249e271475989bf18fa0054009801112c60c545048ee10f8a00d401982ff13a61eac7ab8a189b2f143404942cda45e493c4df8c7d002a004c0088963062a282418483b10662365c514921f059a28326cbc015002600440038977249e26fc63e83151412258c6a783b10eda26042f989c910c6271c4ba8e790f821f144f78035004a00cc6cb89fd240e20f441b862d101245a433886750d96070c50c82070eea32f2903c339240d365e7bf8e1b07be18b441e4981a45e494c4fe87c71b2e283492789bd199648cc5149235130249543b6924f137e31f4008801500260c5450489630f8e365c50690851392218c4e28eb31cf23b843e089ef00d601a401283d7102e1cfc3d487ab05ee0bf465e84d787c6135a92ad24f137e31f4008801500260c5450489630f8e365c506908524a627f473c87c100d601a41eb8d81249e272443189c51d6626fc63e8011002a004c18a8a0912c63b84003897713de009492a836b12860bfc82e90730f660f841f18cbca4ab1f040348031005e481c09592091079260607580ff1301481e0348031005e481a91ad2331452493c4df8c7d0022005400983151412258c3e38d97141a421492989fd1cf21f040358069006200bc31683d7102e1cfc91a876d107a0ce4903c3fd068a481a91ac013002200544b1831514120ec492789c910c627147598ee10f521eac33682f705fa48d420a52338f8e365c50680150026004491952538f8e365c506924f137e31f400a80130022001c4bb8963062a2824184836101ae414a928c3612349493e00a80130022001c4bb8ee10f9949362d989fc82e710640b98412899b132c2668dc2a497492420a817502e237aa924c17b02ee37aa91bce790f8e00d401880150026004477385790c32) (ReplayFast.packedGroup 6 0x4a6629586a51432081433f89f7004a31ec5fb8c7d123a43d42ae833709a6113430083c325314b060098011002a1a9450c89771b4626f495fcbe71831318600880690d9e49640b08015002624fc3528a1912861c14090922d12c6318447e8c7d180626fc3ea8a2106de48cc4af91fb1419318600a80130022250c090922d0d4a2864003820518c20dbc919895f141a035c19b83af078e0e9c3f7899ea5631a9450c89f7004a134c94dc44d253327e469f4c618d9e48b43528a19000e0054009801112ee4a646d1823d137a0b7c5f383ad0fe6318292cc00700260234082929a98c328a43528a19002a004c00889770cfe258c4a185bf18c2267c3f7907d1411489e08283529b2f1a9450c8015002600443f58749133d33ee15f823c99b70f3c069833698c31a949134c218a6249624fcc9ef004a0c3c1868b5482430054009801119f625dc6cb8c21128648b43528a190e1a1f544e28eb3137a332c0908a0d000e318451492b1142214a496084670b12336c0758a1d069a11ec4fc52b185fe1a9450c870d006a00bc95f86a51432001c00a80130022119c23c847d13f225741a5821d1de5318600a8013002233ec4bb8d971842250c91686a514321c343ea89c51d662dc49608467256226c46308022a5830bfc3528a190e1a00d401792bf8942146c95ec7410f654ac60908a0d0a520054009801119f625dc91686a514321c343ea89c516e226f4665800708ce26c42c48a1d01d611ec1a6809325614aee233851b09414ac65048013002200544b183b11b2e33ec4bb86a5143248b4017803307be1f448da89c91402218c13882ed0825024e1f983f10125336e91686a51432001c2c48ef301d6336a92cc6430b0d42ce00a8013002203ac07f929712bd365e6cb8a049f5f31f45fb89f713de00942af85630f723d2426a90211a7d3d0e3528a19089a113c10289f713de009406b925921660a7c12b4f2f8d4a286410289f713de0094199903701ae42ca6cbd22d002a004c0088cfb12ee1bfc3ea89bf18f61a9450c8d971d3e250a6cbd22d002a004c0088cfb12ee1bfc3ea89c516e2048450680071b2e25747a1834b0d4a286433f8f2e9e87005400880131b2e25744e48863138a2dc43528a1900d600c4017803307be0b6c133821d069222a451483f514120c2c1d891a5082a27f40de8f429b2f001c035802f00663eba67dcd9719f628a40098011002a258c0908a0d245a001c08480d703964abc1a680eb022622745fb8e83133e20fc9584e838c123a0a958c7eb0fc616ac6728838a55f0f7c1fa8227141133ee67d8d9793fa16dc9584cfb99f6284431c8121141a14a400a80130022258c91680d7039638343058d970cf24abc0899195194d4abe00a80110026146c31c8963245a1a9450c8007006a00bc07580ef069a0d3c1ef821d21ce24546668e1d0b0622a42338a1d24471c6c25050e7839627bc0128f7f08320f0c76ac2f71979365e0908a0d19f6284431c8013002200544b186a51432383430581cb01ae48b400389f713de00944b8896d12f2200444f8be710c6044c07580ef069a0f7c7bf841918c60f0c17b909e99f70054009801112c60484506922d0d4a286400390e712be035c0e58cfb12e225e444f8e1d10c6044c075834d069e0f7c10e841911520bfc50e91c5140133ee00a80110026439c4af81cb024228344b180d70d4a286401a802f244633ec33c851b0b56129c24f871b08ce3b544ae4cfb800e0044009801519f6267c0908a0d0bea24fc2a287ed0f9217cc873895f0396258c06b922d0c5a30742f392af1142245c089912301d625041a685a302b60fc46cb52af96e216ac3528a19002a004c00887e50b36119c37389b112b9488e91686a5143200d401780150026004433a867b0c5a18cc28d893f0a8a16ac253849f0b3a1c6c23380eb12ba044c83589b099f7004c008801512c60484506922d0c1234944ea89d9100233344ba8cfb0046439c4af8e83a4ce1ee46984cfb806200bc31c8d33194e19d491189fc82430054009801102424aec5148e83255e257c9198a11039618e4420924d127e33ec33a85f30b6246c267dc531000e25c44b68ccd17ce161c91580eb19f54aee00a80110026048492e899f107e3a0a92ec7f924b94ae61fa8db0a4d30fa45ad522b8c86208a090c0150022004c4bb812112be258c9168007006a00c40e592b924d228443e889c910c648ac4cf924d127e18bc70d85f30af21efc1a683df24e644841d78941102a0fd4421522ba45a1f444df8c2b2456349295cc011002a004c95a92b7a4d2008a95ac0eb0d4a28640098011002a258c91687d1137e26f46158ccb256904863528a190026004400a8963006200bc95885a9142233fc4df89bd1856332c090812b01d64ad6959893f2557493495552b38a6218bc2c34121800e01a409081cd03560d32958c069006200bc0d452af80d200c401785b50351439e2d790e6a47b004c91e92a0a55b18246e1522d8026004400a8963245a0d5c4a1522da45a28841aa872718414aae5a3899ea553005400980110c5a18bc41c87f1127d471601780330e3a4712953c5290b113ebe1198f1305b6099a686c1970332208a5a5c51109750b6e16d830293f30fec4fc46a5802a00440098d0d14423ebc4ae803500661dbc35286cd0e7e4a9c6108b4aa54f00cc01a86a50d9a)) (q (ReplayFast.packedGroup 6 0xf1c04989d51ae5024e916801500260044637925d245100d638791e6804b035c3528a19245a00540098011004a0f0c2c08c7d122626fc506894305f2270a012c0d70d4a286491689f7004a024c10280351296253c5b488ff06660cdc3db83c514021a9450c870f0d5500d60188a1d01ae024c0908109047e0dcc01a89f90abd00d600a8013002214a401a802293f3035c3528a19245a024c102844f089a27e419988fb16d21a948bf8a18806b1c6c01a802f08fa16ac25149f993ee00943dc89f90aba182c69f4a01889e4a6a049c121245a0054009801114020db44bb8a0d137e271c63b8092941b0054009801102420db44bb922d0fa1024e06b86a5143227dc0128bf718fa2884199902103fe28a45fb8c7b0d4a28642af8faf0f6a3512018c121245a1a9450c801500260044018823f06da0dac4bb895f12c6368c4df89c717ee31f463b8093141a035c2c08a210666004400a8013024200c44b1836d12ee0dac4af8093141a1a9450c922d047e368c4df8bf7138e31dc63e80d70b0228848108c7b0e0619fc0ff8cc91f5e1a9a664c6a5143227dc0128a29889e2d64434804d1991288606b86a5143227dc01287b90abe113c22689f910ce27be69f804d038a04622c0c3c3040e0cda218c5310c5e160a049c0150026004495b8011002a004c049893f024200c41b5895f03961a9450c836d12ee368c4e48863138e25d44de8ccb12c648b40038035005e4ad495985310c5e03bc70d85830cf217ec233851b094209746b390e681271a9450c801500260044090803106da25dc6d189bf18564aac4b140318022005400984310b0226a429f893f0d4a28644a181210062258c102836f12be149c0498a110e0a48b44fb89ef004a072c3178a21176a4acc2c180ed01de11ac8218ee712e223649054a218022005400984310b0226a429f893f01262844317812100620dbc4af81cb12c61efc4a186a51432254c6668c7b12e218a433a873f0be617e48d8899f0fb620422c0c0150022004c090803106de257c4b184310f7e149c0498a110d4a28644a187050cfe48b406b907f113a254c4b789890396044c77385810c5a18e436d8a290eda4abc41e4a0981d60d4a018c4310d4a286400a80130022024c50889771b46271461e89bf18f60484018862f127e14fc5068a0906e500c621885270d4a286400a80130022024c50889771b4626f466589c712ea048401a8031005e160c2c3846701d628844d48d9913fa16cc8d8849f025a17cc28d8f629b3304241b94a21802a004400986a5143225dc6d189bd1996024c50884310a4e160c23389c712ea271461e89bf18f600d401785511412257c2dc81cb1eca127a218c0150022004c3528a191286024c6cc8dc712ee368c51089bf18f628244af85510b721b3c01a802f0862119c39484a29b8f024c5088d990a520054009801112860484916836f12c6257c06b81cb20fe254c4b78dc71dce182431c899f14524abc41f92a89dcf048401a802f0b0619e4233851b093e1f742504dc78126284400a8011002604841b7895f1b32258c06b922d0396250c83f889d022603b407785290d4a2864382867f1312254c5e0820513ee27bc0128e0d1292160422690430dc1366600a8013002226a490a8011002a004c4d480931422250c91686a5143227dc01289771b4626fc63d8c2b18fa366449f924d133e371c0848963040a18a41e3875d0ebe0cdc1978f61061e43ca6e3c3730241366600a8013002225dc01a80310c5e3b9c2d9895f1b32386a510c6a514321c14090922d002a004c00888d7187a27143ea8a2106de258c4af80d720fd31860778c60834f05141f181a698c319147854a098d4a286400a80130022250c382867f024248b41b7897712c6368c2df8205137e43d463e8a088e570be4101824e8863024c50885290d4a286400a80130022250c382867f1b4627145b889bd19962f044df8c7b138e48b44fb89ef004a162477986db01de03b4821844d08621cac35340939b8e28a43bb8092941341fc269844d1e8627e479740939412318491e864f012601a49048121245a00c401790b301fe49e291eca0918c21514090923d01260d0423c85a2a47b3184090922d213242ce0098011002a258c3528a1912861c1433f800712be0dcc9198a0d01ae41fc44e8989216636466c886dca0ff1a9450c820518f631f431490f5066e0ccc15283c52561371e6308a090fea1a9450c8015002600444a187050d9e001c03583f50ca2496441c883d0eda48f41a980ff12be41fc6e383af1dfe476a83fd22d0d4a286400a80130022245448b8c6f1d661f547888a210ea620fc4cf4a0998c200540098011128628245024dc7802a004c0088d97999e250a504ca09245a1a9450c870513a631f44df87d5144200540088013258216ac090836f12be244c47d8b712532365c6e38a289b2f15143528a190cfe365c328859b0b3a119c1a08f370db531866308a0920fe4b061d88a04a0ff00540098011128624fc6308a090d4a286433f922d20fe281295fc52b0bea3a9a83fc6a514320054009801113a60c2c83f88f5135e2884295923313514a661d8830b136931860088015002624fc3528a1912861c1463083df07ea28a44b1820525322e8c95f897aa533004c008801512c6250c090922d25820dbc919895f141a035c94c89e11831) (q (ReplayFast.packedGroup 6 0x271c2af87d101920d546f08eaaa4bb14a431c8582a4b318e448d857d0f9a47ce36780a5013e021437f91f2a49f068443f4d6d81060204042806714e614a42c18dfb088e11941ed855b086e18242fa8a8b1ada29ea926c6ab0f6e0cca8f9c4a523e6129a91fc4471bf548f603f923391a20892916c36d0fc148a63a08732a4431ffc4ea880118de23a42ae83230fa148661a7924f06994856881838a8a0318e440f85830a0211c2836c2c520d940365d28ccb201948461878b52a41b014425052038a7a169c2b951ff89d6063c03a4c518a6e3142801c3d3102505be2e885cb033a05bc80151fd9a761ffc8e3c66b24e534364108c631a1a0b1c59e51c5805a00ac35751b78dee1bd423b8239008d46c65948b751ad5454629f92111a31447e06c90b313e637aa879c0c119c9439e53180190036005c4af50cd8a42181c4fb50b38392182c33a50ab8f8e0d2c1a781b5020d429e25392030945428e0c580e4a1073634567507f907233941a9507b85fa2d6a82fc41f22a13ece0418081010a149c29f85830c5e29ea7d7c9bf18f623da003c00723f93e7e00391fe9f3b001c8db4c37800e30da673c00719cd3c260038f089ecb001c8664f63800e429a7a1c00721053cbe00390aa8113001c0444cf3800e33ca043c007010d010e00380429477001c51d408b800e022a022c00700893bf60038f9c808f001c0234a33800e28ca773c0071f65371e0038efc96c3001c5b04075800e01d26a4ca2b012a27d46a2c0d7039600542c0811921823406434804c96a3063c0c283a8945348646f5456f800e371c4ac8045008e1f1451486f912ba34042d889770e0615bc39f80411b4626fc63d8d49094213947734a299a0216c46e38b510ade1f045148d449b33447c4e24a29800e010c0238a29000e34044bb8dc712b215bc6cc862d0dfe1f344e48863137e31ec5a8873f0ff215443e387c5126e243c2be8f9f19e616ec4168a3312ba19fc5d185b309321a9c4af85790396386c1b38d5d09a2417c0b380e49a03001c6e3895916a215bc3e087c7008e01042ba8573088e13a47978d01102a3b9c25286ff1e8625dc67e8d6a9e87001c043804300821f640e6813301c93cbe003856f0f8e2d442b984e91b8e111c2ba89590e7e1f04023804101c6062c4af8963102a3b9c25286ff1e5e26145b48863138a1f344bb883f0e4e25ac4a182ff241a3932797c6ff0d4e41ec33f89430e3e2572773c007011614926e3cb510f8e371c89a89769b8f001c045856f0ec212ec49e8c3716a21f043e38043008e371c5d784610af206042f78f9e9b8f001c5a8856f0ec2022c25d87c10f8e010c02385a30bce008c49f8531000e281418480470082022c230852509421f3438b923f137d366600380430f8e011c2d1802316a215bc3e0808b1b3214c449f8dc70bcd39ae321881e9b8f137c25d4d99940a0c246cbc6811885352600387c5008a011c22384990d4e1be49374d45902a340615d87c70ed23c3422e8ceb8ae615e4664c5b301c92d46003856f0612010c023893d1dfa18643b1893f12b21a045d780230a622d444bb8a0518870b343e64b51800e15bc404893d0c32010c0238baf1f3e24fc011862f1dfa1d8c4ac873f0112022c2d887df1c221c9c4ae879712861dbc6a0896b1cd6236a2b7c0070086011c2b78a29975e008a2b7c007145225dc5028b510f9a271c4ba808b0c42149430c893f0be6010c02380410c5e19d40de856f1eae072c4af4a299452310c0114a29800e1f1c5144c43800e2d4431180870c42073404585250c3224fc2f987c10086011c020862f0ade16c4252872712860bfc096895f03960d8c33a897910c6106c72683af241a204c41f896a96a31f04408881716a220fc003896b0f8e021c021893d0b6215d42b9818b08ba01d40e6896301ca0f4c79d853b12812d463e088170f8e25dc5a88579088e28143e689bf18f635ac2308958940b001c3e28045008e1bfc3838a0496a32d444b18c7d1a012d461d783090192258c1ad83309453169c7ce4a2186ce072c9394a1d8306057a50cc68711d1284641985a2941b1d4c5d1456f831a18942b8856f093d281637c895c940313d48e349fd86aa0d424fcc64d07d2209a4fbc6390ce11d7e1e3880485f3113c2268b5080db19fc049806d03320be2352c58909fe161a036cba3137201b217cd043167a093c14f8b588333088485186dc824303bc2c381990225024e101806d83f62d4a035c5290abe081400a844d06660cdc3db830f24921aa442782a510e501a6003804500860c241858861128100560ff830d0665004e675855e8023310c5d340078022005400986a51432048400389fd12c60dac4a1836f12ee48b438880318faa26fc63d8e9e800f001c50240258ebe0f243fe400780220054009802500622874916800718de48a40088015002626a42d8871b244100be0d78106800f25c40088015002600944d48093133e493449f8121005e0ebc1d889410fde001c9198a110c5e072c33a85f323621f6c40a40078022004c00a8109004a26a4049899f0fde49340188a1d02421a94003806b00d201b41b982330ed2204c42183f518ca0d4c0d78160805f24540848031143a048417c802f06e500ce32188da805f00c450e8233122a48b401780330396106c1768d4885f300540098011238a365a049c6a51432) (ReplayFast.packedGroup 6 0x335454380a5013e021408885f306f215f45ed898d14e621343498487000627544008c6f1b8634843e64003909a1a54349893d0222000c4038067010a26cc53785f3187d2f6e348897c931b04441bc857d010a2a0c4c68a7f0d26121c66a8a870be6029404f846109421bfc74c498d99aa2a1c08885f31cde368a18fc15d0755044618f8cd5150e0444539898d14fe1c3466a8a8719fa1f0c18f811114e615cc4c68a7f088e19f473a498d8f862c72088c98d01920c7c0888cd5150e1f0c3de8083010202140338bdb0d221a4c34a8a83127a12ec05c85e70b3a29ec8f98cf725192f6e66a8a87063e18240338551258a29fc7038bda931b33545438d3914c6362c4c64dd98e921aa24c6c31f0f8615d45398609131934e608880a1063e1f0c2ba8a730c123354543809f026a04b41aa80eb01ee1f444df8c2b1a7229dc2cd843f127a1a546948a7e9a73335454387d1137e2fdc2949253247e370a18fc1110f861ef40418081010a019c42686930d2a12ec49e85e714f6376453b8d3914c60c7c53980df20490c7e53185310d261a5449e80a719aa2a1c3488a83012a27d42ff831f24421f4470289bf17ee30ac7ed8dc3251e1fec2699249064e1d447f552218142027c1aa80f702550c7e2ff8cd5150e19f40418081010a03249468e0521fe2514910831f135d34e666a8a871b16020404180850f7a1f0c0888067109a1a4c25d85e714f6376453b853119aa2a1c3488a830d2a24f403282890ff21f1403187d11a7226fc5398fdb08c215e405d90ff061629bc1ee83aa9bb3020404180850f7a1f0c0888067109a1a4c25d85e714f616b45318dd91a7216945394dd999aa2a1c6c5c36114d5358e39282709a7317fc4c6ccd5150e246e69c87d0909b246c53f8cd5150e19f442687491b75246e53f8cd51319044666a8a870cfa020404280670222362c6ec8a7f123621343a48dbb0e22299c33285a5258a358a48dccd5150e04445478dd914fe18b4541891b1b45376666a8a87151e18b43488dd9150639ce40f8e2f93c631bc5914dd98d2237626c5ccd5150e04445478eab14ee18b446d8e2f19c104467398cd5150e1f0c052809f022215cc53986091cbe275463784a7093e1b9c5918a82822302140338111256e29fc34986950976362a95bccd50b232a1c3868faf0f9904463168cd5150e029404f8083010202148b286510b5a16445398a7b14c6128430486ff256e29fc3a987fb13aa27644008c6f12ea4a343ea81110ce94ade3048cd5150e1a445418d39164539ce0418081010a111c739865114f617e495b85a514e614ac59a52b78bf2111c66a8a870cfa38bc4bf8a7f0d663abc53992b58a563a9a4bfc75312fd39ce7398a7f19aa2a1c223867d0e1a1d4c67e86a6a55307c41a54e738872021434a8e6d1b1724f40538691150629dc31687c30f7a0204042865f256a3354543867d145602544fa876f0e861c1c3e689bf137a30ac43e900d1c7e1cd4235827f16a933563e180a5013e02143338cd51b1629fc3488693226a16ac3908a7314ee121c29484a1088e1adc9548e73256e2a2c960c60916694ade3de8d70a5534aa46c58a7f0d222a0c39080a5013e1a4c0428cd50b56121c25086b70ede3aa435d844714ee199c3e1913514e614a42db8a6300ce12ec3de80a3010602042f38a7b0bea2cd45458d411022205c54787db075e207c13889e914ce218c6674b358e862cd2954ccd50b5629dc03380851b1629fc34984bb0cce1f0c3de808301023956316862f256d38ae2ff87fa9b17362c5354dab8fb61f5c1384d8b99aa16c453985ab0b6e29dc53180d71a3d335633387c3014a028c04f8083010201940428dab14e615d406492c114fe38ac34c871b13be12941aa90ff04321bc46c5826b14ce1c3c74f820519a938ae9608a7f15061c043e186671b5629cc2b984472552356c7158a8f107e2a2c7c78b6913ae2d1c5354e2b8ede4b0453f87410e02199c052809f2586236c4f189e51c3a3acc72a8f1108ce38aa960c7c30cce36ac89a8a72a563072c6484daba582019c2a88dab258a29fc052809f094e127c39386e708ce299c54192c713121dbc95852c798f618a453552c588721192961c7c3010a019c316863914ee166c695843f09754b066d5874114fd34ae3e187bd1a554ade2f38a7aa56b29bc957c15d0bdd36ae9578a8b0e421f943488a830ede029404f86091cbe27542528e1d08ce36ac958c67d0e121b6a957d2a90e421f943488a830d26199c3de867d014a027c042883f151e0db4533870905fe129c25286b708ce121c40b8db90afa0ebc4c8886313864252954c7df0e4229ac53f92a915161f7c37f8e230ea619f410286a925572da44eb8b44a5531f7c33387bd00ca019c40886b10ed1362e032869112fa1ef41d78067078e362c545529b8a623fa4915526f8146027c119836b04dd497638b8eae9d573aac37f92598f9a26f45f38dac9d574964755863914fe2a0c51580a5013e02544fa84a5094e119c219844724ba1f444df89bd18f62f9c66585830b161ed429a853301d6207c41183df05a606845e883530466299c38886ab03f6212c3be8b3ca4bb028c050809f0106020404283551bc2298c0998135017224f411c90ff04de0d7c5334eaba4b22a0c05280a1013e1c5c75784a5094e29cc23384470a5249744a988ed17ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a7e0018083010202146f8871b14ce1bdc17f870f0eda1d043d589a51a6a3a7c87f4de58e1a3792968c92908a14b3e3c68821059e4ada966c51f0efa47b2927c63919962f9c515809513ea1ee4187830d1942207c62a8587109e0b4c92752cb91ea0cba963c01f01c94a5e70f8826a4df12942198464a4931f6c1a6406d8ee201b27a9c6390a5218242c18f530ff53aae63e83369bc30a7c152841a965b1354267867a93272d646ee406d8d3a000c03686ff165a29dc6f08a870e221c0c7558a67150625f4937823314c616e437c83671326119c24487d10af226f46658fb29bc301b46f08df10e1e299a6f0c06d0e022a0a596c6ff0d3a01945968a8724922a0c3828a6706da36946f08218a4932cb47148a86965b1bfc00187110e06299c5968a829ca7394c041808100c6021418a831914de43fc07283e5044e3b8c5394d6d81d603fc94b8a6280db01b41f28a6f1ada2a1c3e689bf185626f45f3924925954ade33f86dca493020c0408085258e18e473f4d6d80da0f945379249062a0f7c0018a2b012a020c04089f5010a35b453987c9259a278c4f38d35100223e46668975256e18e465380eb069a43fc1aa836f06da298c5338e0d01ae181c03552cd862a000c3e48083010202146d392c794ee151496352b794ee42540e592b6a5930d6474152498106020404287ef0fea2a2c53d92490c6639826b6c3150006020c04080851ada14f496587c9139e1fd45f392c794f647ce319881e9adb0c540018a770c72207c4f08c2b1a921f243f792c89a930c5404087bf0a7e150c2a08df9127a0eb40f6834b06a60dbc0834beb8a7e29ea036d1f3150619fc5f58a87258e29dc31c882713c6279c69a8801113e236447c8ccd1c3a25d436d846708da11ac40d80850102199453b8a830cfe029404f806d14e616c4768849f0e4e111c5338d790d5501b631c86670d3a28ac04a8083010227d404285510a52329c8598d6d0b6e43fc5318e0d06b2362c076860700da3522963cbeb150e15f484a81cb104227844f389e9185625d443192b7258e4b2e00192c31d1e4b269248a8aa58f29bc8918a6aa5871fbc74752b78106020404285450a7a29ec5398633256b17d433a52538a8a3a3a8f9d1f314ce37c45438beb97d61f328f9c82113ca3acc8f98a8b0e923c42924c083010202143fa8a7b247f17e469451f3847e206c91f87ef23e548fe34e882113d2218c4f28eb312fa020c0408085247e0ebc81390fea47f205c39f8f10a443206c11f89b6a3e726dc5374f778ee23ddc78851a58a9a152c49e4de18146027c13881e504dd34be6978de0a11b208c83dc1a10b0d3fae2948ea69d5f0f2c309c6130ffd3aa6050809f00c604d409980b901cd3a66515809513ea3a5617b907a9cdf1d6c725c2fd0f55391e38a87e09c0f1d0c94f4dd387921d6c4e84db781ae0cda6c5c0ef0c9a161a69cc75b0ffa0a743d545038a06423262acccb17ce3152695c54d02ba1fd42f54d2187ce1e344104cfd883e1622678c7fb088e33c22cac0c30b2a0c6c49e4cf7876e1ff266ac4f50a061ea2595c71916552f6e7258412931b1c4c6f3400380064adc53f48518f4a19e2426c361234a035c4284807887e121a35dc29f082509761a9825d06991ae63e68b750d551ade1ef8f7e8223029404f84610941000e03380850d2612ec34887c30f7a029404f80830102201c2f986b90bce29ec5ed8003090e128423085f514e5000e3488a8300062a2c5ed876f0222020404180850f7a1f0c03386930976201c2f986b90bce29ec66a8a870cfa029404f85f514e6391c3e789c50d762dc440b86db0d6e35ba35cc8070be626343488693010a1ae424388070be6019c25d8695127a000c54587c30f7a029404f808100ca018c25086b7102e197c2f7815d07ad1ae631688070be621344f189a519aa2a1c3488a8300062a2c3de867d0146027c0418081010a2f6c088876f11b62a3c3288a7b0bea29cc72387cf138a2dc436e821d0d76205c39f86b90f5609ac6e946bb8cfa04443488a8319aa2a1c3b787cf138a2dc436e821d137e31f440385f3109a269448a83af0d76299c8f482ff0cde106a35dc7c30146027c137826b03ee1aec6db857897b7201c2f9898c900f21344f1880717b60de467b8a8f14ee044466a8a87014a027c0418081010a33f431686511c3629ec53185ad1d5e129c5398447256933f65ed8a770d222a0c3b7811119aa2a1c34a8693127a1f0c33e8cfd0b36167423380f90db6298c5b889c51b9d33f642689e300062a2c348880717b60de467b8a8f1d521ef441e83df14ee2a0c3b78111122a3354543867d014a027c2d687cd14c627141b381cb16e2105436d83af08ce205c35b84a099ef019c0428693097634ac46d4bdb8d221a4c042857d090e201c0888cd5150e029404f87cd137e2fdc250844708c2370c539480799aa2a1c3488a830dfe21343e689c516e226fc5fb89a50d2a1a4c49e80a70d3a000c545867d145627d43b786db131a0de4403846b0c3229cc6e1872522de114c5338921043e2d524c6ce950f7a000c54586b1102e0ebc33e86ff0d222a0c66a8a87109a1f344e28b710ede1b7410e86db122a1a54349893d014e1f14515809513ea087c11082ff06ca106c209819707be48041a9810314ed21366378cd5150e1f34088c691150633543838a868007) (ReplayFast.packedGroup 6 0x18b4317883d0fe229ea707c31b0f9137c640b88130cce210a6afc1c31abd376e3a180669b5714f43e44d3783ca1be24fbc31507ea0d2a1a3c01d01c909c60428083010243fc4df8bf7137a332c4d2897112c224540188a7f00ce2a2c00180650a52370c6f5844701b228fc54787eb13ee1f1c1388a6f1a6e0d1c364820f234a0a2453d8df90c5e4acc8d585cb075a0eac338819b095a13c41ef83af1d32104a69bc03114fe000c533871305fe1eac3b6876f15061c5c81f4a3f93c636b24fbc0850106020487f89bf17ee370c294827114de000c18a806c9327271461e89bf17ee02544fa871305fe2ce412b84cd132509c663e830b076224741858447006229fc001832f03ee1b243438eba80cf019c0418081010a43fc138835513ee0d646d58a6293ef0214041808121fe0d6c543434780621c9453f427184e220044ea834684e3019c539860904e2383a1a3c0671bb509c651f8a6f068e2a1c0428083010243fc138806714e618240018ccd1a6e29dc6998deb1b86298c064844713ee37c43e48a7714e61fe4050809f00ca018c8d2836f025603ac6538a8f07ea0f7479f834a9be329dc0188a7f0006028404f80830102021453d92b301d604ac09683710fba411c2a787c893ef019c539860914ee370c2948031145627d43f987f5151e3ef43fd8f5320be273c4ec924f135e25d47f989f69a6f28fc53780850106020487f827100ce29cc30480031a6e035c698928d0a4e29ec6b1c7f50f9134de2be8347212a2a1a51fc347150e0214041808121fe09c40338a730c12000c050809f077a0c2c40189d5100223e419880c901ae298c51f85270a5214ac53b8a7b0b5e1f2409a87f106e214ec5474a3f974e07dc304803114fe000c8c1855a868f019c53986091a6d09c61a38085010602041388a8721fe3b3491d493d877a28fa138c31904e2019c5398609006229fc00180830102021487f8dfd162a298c06b8d630d92111c830800304e237f40188a7f14ce2c54531806714e60214041808121fe358c364830922aa0ef4537831b08ae24f26b1c0311c412c560188a7f11ef0dbc8ae427180ce018c0738270868f0c545374271810a020c04090ff006229fc391830900ce29cc1e38b4513aa23e4138835506e2499c53142718612028c050809f04e209bc0fb833501ae298c1a3812a80cf00c453f8df10106020404290ff00ce23dc5314a6b8c7a330a033c06706d600c453f8a6b00ce358c107893d01be2c526b1c067006229fc051809f06d6358a58ac0a1013e3a02535c03114fe116c535857d06f24592535c03114fe116c2a08a6b0af215cc00f8063199129ae0188a7f162a019c3928ed10b66298c5358e671f5f27547accc6f1a59399e2f987fa9beb0ef43fe4b15806229fc0418081010a352c92e8a870b66298c87f88f79a5a1cb64df859598562d12036c7f30f91019e0188a7f0006020c040808500ce299c47b86ff1bea2a0c0368a871cce1184088847d0b66119c23b8a7714c612ec39689bf137a30ac66587fb1f6617cc2fc857914f616540408065010a019c3f887f50cca2c542f44df5806229fc3858df19a962a1a6bcc2a1053a093a5f5c9bd17ce316a47bc06d150e00c453f87f9000601940338beb11ee2f4418b845b042a1dac3654beb97d63a6a47bca8700061f2447b8a6f0f9a26fc6158cf691ef020c04080850fea29ec2fc8e9a8b231c5c37b406d8062352c53f403181060204042806d151e16443a088f7107e2a2c87f8d7913aa37d42c88df10062298c72ac371197135e604280830102164487f806d151e35e447b4e2396d2275c6944df5806a299a47bc5910062298c80d88f7151616446f880850106020487f87410062298c5398ea90c120d541b88a67078e1d7c102870f23be27526f8c03114c616dc2c84dab8b6e3aa26bcc83f168e2a2a484c0eb25652126184884887a324241e84d499766127a697c5b30ae92f7e2a28bde9a3f2fdc63d8d1e92fb08ac1a548f780da2a3c3f5869d12fa01940338df4806334bc6bc806d151e00c454188f716d227146d18a870fd6261443181cb0d3a25f440a8df1075e10541ef88ff010602040328063010a43fc1eb8d49040a36ac5334d4980060cbc19b830901ae1f24539853d1a9136ae6088d7991ee2da44e2803100da2a3c34e8d2f107e2c6c3e68a869a5f23dc5b489d7010602040428a8b168e43fa5f5c0830102021430485f917d629ca506c487093d23de0188a830cfe23dc54587530e021a9c2238a0d03ee029404f8d2f108a35e45338dab0e4e129a6d5c0a3013e36aa697cd2f00622a0c47b8a8b0ea6388a47bc06d151e1a744be87eb11ee2a1c41f88110e7e00c45418e238106020404290ff0c52299c608c36d182137c641f83550fc20d8c711443d94ee14a423380830102021453b84870b0610f421d8e549a5f23dc5434d1f9eb2156a018ca6b006229cc06b8d1f150e0d847d74d1f8d3a029404f80671c521c6c53b8d1f24de129a018c083010202146f88a871a5e0d9c1198a670e2200c487f4df180da2a3c38d85b10fbe20fc54580a5013e129c22a84470d3a25f400180830102021473686811be2299c387897f0bf229ec3f8853f0b2b17bc2ca87c8a5ab14f47d98a76a5a71a140e986a89acb35941124e9f87be0fd48908a6e9a5f3a7c5438d2f1d3e2a1c7d7cfaf1651)) (q (ReplayFast.packedGroup 6 0x6c00c8a3280cb2ad41198b0880c7000c645403180323d0a001c095151e00c453f80670e422a1c37f871715061c9453382ff010a020c04090ff1f8e2cbc4e28eb31d76272443189bd17ce000c53189c31d3e0ebc1e383b1151629bc6e5885f102d000e0188a7f00ce1c8454386ff0e2e2a0c3928a6705fe3f1c59789c51d663aec001806500c629cc2308a0d0d96008410a4063806229fc0338721150e018c53b8095151e1bfc38b8a830e4a299c17f80850106020487f8fc7165e27147598ebb137a332c4df8c7d0006019404f84990d9607dc6fe82151a9e079453783f50fe627741a9409f80c629dc2948551006229fc0338721150e025454787251f8e1c5c5418b2f137a332c4e28eb3137e2fdc53380a1013e3aa405180c9025a03ac1a08f0b0b1238846fd876d088e47a4334855a814729dc294803114fe1c8454387251f8e1c5c5418b2f137a332c5f389bf17ee029404f855f1bd6111c2f98609093e2a2c6e5843c80c700c453f80670e422a1c37f871715061c9453382ff1f8e2cbc4e28eb31d7626fc00180a1013e01940318ed101fe16b4539812d0192039c793801d088e08543654095806229fc0338721150e1bfc38b8a830e4a299c17f8fc7165e27147598ebb137a2f9c40d88431bb62a2c6e588111b5a0de2033c0850106020487f806706b60d645438b1514c5019e0338a8b010a020c04090ff006229fc00180a5013e028c54386671a962c545398a6301ae0444547809514ee3e1c2d58e291ca6399c1b684a7150629ec53384470f0218cc7938fe2812b092c04a411181462a1c0338a8b107e1fac0884095806229fc0518a871a9629cc294857d010a020c04090ff162a298c06b80950006029404f894511ea157c7128849066e111c18583af04e21b242508a6f003a00840f3848723b61e648db424b80ce2a2c0518a8717ce372c6da8111806229fc0338a8b01462a1c0428083010243fc6a58a73162a298c06b8667012a1f8440a836d075e299c2348336814702540338a8b010a020c04090ff006229fc00180a314e604442338cff137e26f463e8be71996353c6e592d51d1e29ba051c0850106020487f809500ce2a2c050809f01460bd418487b906161f4453789bf138a26f44e389c918de1fbc63e8c3d199631dc431824b066e032406b8a63065a29dc4c989dd02560dac533871305fe095c127841b0826012c91a81c310ce242c51f83ee93bb000c0418081010a03ac0928ca725662a3c53d89f70f9207948d24993814a028404f89dd09490cb60428083010243fc050809f1ada49e217ac0850106020487f8095182e092e05187cb00ce2a2c0428083010243fc0188a7f0006018c1d783b114de1fbc18a87c904e2092c00e820f03ce07940848df706e6399c855424b810a020c04090ff076229bc18a806715161fbc1d780a30006018c13881e7049637dc7338a7684e30214041808121fe0ec453783150006019c54587ef0f920ebc0328063234a0a246fb424b810a020c04090ff19fe271475983b114de0c540338a8b0fde0f0c1e283af014602540188a7f041e079c53391db13261cfc6f840a3810a020c04090ff0f9602540338a8b006229fc00180a3013e019436386c904961f4439f84571a9e27141388bd114de3acc3f782f520420cbc71283af0786205442191db18ca1f2414481ed1bf209ac7338a67132629da17ac06715160214041808121fe02541258d4f14de1fbc3e889c910c6271c4ba89bd199626fc5fb803114fe000c364845717a2111c3dc855f0ab6035c06c83270bea181c53d8e6714ee1f248d28e9924e63a0c31d81a11e1502560428083010243fc0188a7f000607dc364844708c229cc12580950f720ca419282f5150e0cb43058e0485eb2c546d28a6314ce0bfc79389131385092e0428083010243fc0188a7f00061b242308a7308ae2f442238067151623d447e8c7d17ce300c4df87d1150e2c5453180d70abe149c6e587c8812b00c453f800303ee1b242308a730d8e111c39f80850106020487f9021012a0cb45434095810a020c04090ff204207dc515809513ea2c546d28a6314ce072c06b903705fe3c9c44e89131346044c08c8e4d0342092c17a8b390eea3ec2196c03114fe000c0fb86c908c229cc22b8bd1088e019c54587d1137e26f45fb8be71b960cb42ad884d8a4e1f22196c0850106020487f803114fe000c0fb86c908c229cc3e889bf17ee115c5e8844700ce2a2c2fa8a7b1cce29dc294855f065a000c0188a7f03ee1b2422380850106020487f846114e61f444df8bf7109a17d453d860700ce2a2c4de8be71b9627244318ccb08ae2f4404a89f50f9246940e88e991aba106c43982ff24f93a660e88555010a020c04090ff01a228ac4fa81c30cd6160c0a0846711263754425846b15053a0e77c8e9908352fee452894e80cf019c39f8f5314e6000c0188a7f0d8e07dc5fd8a630c120214041808121fe2c5469e8a8697f70214041808121fe0f1c1ac80d7066e2fec7414f53806229fc001837a84e331bc2f9827106f13c9e63e8bf7010a020c04090ff145602544fa855f0ac61ee4303860b20d20cca506c03114fe029404f808508c23b442d98a0c981b30342ad4ed18afa0de4018916714fd3b3634386e09b971fac6e58a8e9d771cfc94a4e8194121622733c7ed1e4d38860418081010a) (ReplayFast.packedGroup 6 0x4c6439f8c37164a0f543b6876f07560e9457781b107ee4c6e38b8082a6331efc3e186cb08c615a498bc817262b0f541e98074a627205440883d5186d3e9e29e85430a82008c3df87c303ce0a140f68dc71f4e0f5440b873f164e2c943b6876f0b222bba592c53d0f861eac17f8aad0e4a2c92593c7c3164d4c4629e930d137a2f9c57a915311b53eb62568b5a9f4f1f0c03a8c371f4d21e629e887915ea14fc5759311261a26f45f389bf10fa30ac53a8a45141e150c3e387bf1f5a2bcc6b983af07560e940d883df02c22084631882302ce192434087491a521e2430185bd10f61cec14b8d3e9f5b14f457a853f15d6150c2a080230f8e1efc7dd8c19103e0f7c1d283ad07aa05843c081af1e1e2bba43cc7410a7a1c3498887c726262bcc98689c51d6631bc29f8aeb148a283c2a187bf07ea0e941d683af07aa0f4c09b8abf00ea3eb40b08dc7107a06443b687a90f560bf417b8cbd08ba07242fd88790192034c2bd85b315314c4e98689bf185614f429f923f15d54c46139930d137e21f45cb853d0a861504011930d26222bd40f689bf18f61f1c3df876d26262ab41fa89f7107a0d4c1b58ce4a62714f48bf8abea6234c344de8be70ee2206c8a9881ea61f1a046b987491d114c3635d87d0a6171bfc29e85430a82008c3e1870b0e062ab4576820f16494a1e3df87c30f1e20f428986fc8d7714f41ad8abe854b0a9435d42a185424a1a984c16100ea06c41e99307850a0e92982c83710720b8c28b8016a607037c69751ffa3fe2ac43858b00a3ff1c0c3888ab28007000c8ff520d80064832003c003000d3e7e0018f9e9f3b000c7ce4c37800630da673c00319cd3c260018f089ecb000c7b2472f80061cba7b1c0031ec53cbe0018f2e8033000c00c40178006005a00dc00300353ede0018fb69b8f000c6e34f0180063c025b0c00316c12e660018b9880a3000c0284b8d80062e3203ac00300e94c0629482cd0fa14bfe23d86faa5fb000c01880170036006402386faa5f719fc38186a696cf0dac5b352f98006186c30b8074a5ef0d6c59752f586160d6c979c2cd165d4bc6439813910fd37663408dd8a5df0eb4976c18302c14bae1b5903aa5d30d648e152e78d261a544bb48bd8006006c45e4ecb8006195432b8ecaa5c7000c971865b0cb2005a972c84b16b20c3433352e38006196c32c80191f6e25da970c83715060d4a96fc0031b8e1daa96ec1c30c7643c296dc0030e36128424e85b700a14b661ef883ca1df000c41b8835193606e41fd90eea5af000c2a5807516c212dc2f350798006006c83c4a8f80060d3c37c8a8f0ded4b563e8835b16421f3294ccf1b0f514a5e591927d9b9e2a7a93cc51124df15142f88bdf0bce499e0c28e28a4bb1fcc1fb83a505c620f27b4c1b91ed149564138e1f256d493e3bb9297115148ee30b85ee9a070bf468152298006006400b801b128148060018461163a1b143648a5709d60ae403a51e580420a228edc71d0ded2eee38f8bbaa3b3040c1a951c9841e3e928d2c791107938a60d78e28a3070d2437e50d588f2166a668c52919a1430e10482251196230284ac27f1fb13aee1fe8ebaa0d3127c830c4671cad410e17e8412a07f47ac4708d3ea06f013c2dc419f8b9e172c0cf92549fef09cc15e4ff58c5a03ac2c98f0b157d3fce4008dc29fcb056478780869f7b3acc3d54fb39b5219d27d8c5290a562afc3288ac09f47070c65e4f5384e61cd27a1cea119b233da793cbe71d410f063048d2913ae26645cb8b93139e23cc75989d51a6a27643a4868112fe35f435487a90f5611340ea82950a3e0b0465e8b3d11c6247c85f884b173e12cc0a380cf222e0f0433688809dcf029c5aa4ed18ee22b2a762c2b707493afe11d86f69d770fec87f4ea99f8233da74fc62f0ce13a762948e99a4261fea741cad3040a2aa273cc5f10bce06140af4e5380de18aa722c75315a538a605f815e9c43000c41c8a8f106937f600180171f3937ee3cb883c9bf337c45714df78cfe36ca6f8cac525922a7a6edc76f1589123e246848f09d9372e26e84ba9b730a1c1d24db589b217c42f3818509c618aa26cc50509b214926d2c3db0be2179c0c284e70c55361e8618e5699f3072c67c8d309adb08bc1a54ce381ae0d646c341cf839a073c0c38ce29a973cec02781cd030e04c2682c18b07b9322e1b683ad03da08f2644c2e90f2d305e00180190036005c4cf4bd1894612942708464962b16ac2cd4a8f836a2e32545c44709452a1e5768aad078e1d4c1ab89b495070b9c0184a7f90922a62018c003006129de001865b1f6e006400b804500860d4a539cf550ff500d601a8ab294df1ed47f94a678e824792531c74d1d39294e18c8a528f2b000c0c080748f271e4c04887948283035c0a04a2b86ae3b12506c81b136d024e015809285f300ac17c4a01807e480229dc81b0a7527d601e904293bb0c2c73c45bf86be16fa4dcca1b1fed264e1b38c8892171a04914485f86ae4a62424c35924cd199e1ab903688d31c3c86a443d8e0a26e2217c4271fc90de62178ff4865b1a1c6dc42f58f863b9a138c09d1401092e01f91c882231a647d140a588424762051c31523b502863498ebe813f128c28384a6812b000c00c801700362572042c5130e361bd2041cd0500cd00be05f802e81030e9c1a981af1c8a041a033c003002e))) (q (q (ReplayFast.packedGroup 6 0x4ec65638b0916062c3c1e3876f1cd14ebe2b48b1ca75b26a492890e6a757261c4ac53a9836a06bc1d653a7961617fc57c4253840a0d5c12953a58e064adc5f187cea7471fbc18e83ac96d715345b5478584421e1436e535580324d526c3c6871b0d4e863a08b06a22314fc8a89110981715e40648c0b0661420630c853f1eca204461b81830316454484085eea73f370c2ad852b15d54e76386835b1d922d1a9cdc313109d4e6618989aea72f166c2ce848501fa37f29cac83b107a1fac4225393921a0fba7d1cfa308314e4634887190ded405e09f9016a0830d94820538f87b6128298dc65b26354d6e4e08bc70cb619646fe53398dfa4ce45ef531b8cb200c28c1c691263543be3a08aeca1db03dc1b9505d8e862bca7dbc6910e2e48027b4c31704723c3c1a580fb06e51bce8bf874123c50ab60d98315075a3da4156828888ff11fc32d86590de620c44168bab14ee1f140334bab8cb619645d5823b1f6e1f1418b936b0df93ede11d835326b616640884bab8632005c11d91d88de711fc32c865b0de6040c18c801707f64b82379c47f0cb2196c379883721de0fd41fd8ebb26f60d7c9148f7900ce4bf434886ff12b22eac4e946f388fe196432d879110662e645418fb714ee3de487f90790f8a28141af86f90faa26fc63d917f0e2e256223fc6f308fe4172379c01d26a61bcc1fd83fd26911bce9a98319107a1bcc8ec447f88fe20f48d293691e1e4dac2d190ed0f8e1b9e022835288ff0fec1fe882f1ef24d24373808b0d2e460c23f46e79f3a1b9a82ecc9b10724dec7e383df07ea0fec1fe8ebb24523de400b905d1285463e1de8df5231e0e329c6c317010d4e2e1e2841aa71323e44595387875a4e1616f8352a70711542b9538181920cc46468112a1ab169486a537f845e0d4a9bec1ff16a94dee1fd83fd00354de62bb8a5701c94dde1178350823f15e408f857298271c7c609537586d64db29b9c71f25fd4d9e9a9865b26cd11fe00d847f21d94dc62fa8cf8a6df0ff40808352a5ff1e3c97f4a118e3e08cc23e8bbb1baa2d2437d87c326b64da4508536d87fa03ec1a8536b8906011a9b4c10524ed4d9e9a98659002d4d6e913835323b249dc99c935b0085489e1fe9226a6cb0f1c20a5363890a3c041f883f30dcd4d8654186f896571a44595535f88ae411a9aec92f10e54d6e24186fca6b32f1c0819338a6af27042d2850919594d5600b801b12d543463a091e30d5107160e290d0a6a7040c2a485a296bb09cc5ae5351918a21ca9a7c65b020a0ff40468f0f0de643b42d18549010d4d367a983a4a6970bfc78f53498906121400b80469ef308e434c80190f1e3de29a3c01b002e006401146e7a5fa019c37387c30b453ef63a18fbca68b08ec7b185a2a6870ed465e4d818be636029a0c7a708354cfe43d933d90ce0132794c7f11e5131ae3898c6b0d754cee137826d05620c0a99cc6990d2e010a99bcc2b1e714cd611d83fb234a1ef437b5333985a30fa998c23b07f60d2a93bc78f0f2237f2876cfb70a8e168a635cc6b0fa9390e1fa87f31079324e64986769c0707bc0f4826a9a1b1e24876440f8a52380c3e6440984660d3a200c6390c1210243ff84010fa226f44e38be712ea390c65044018c7210042078c9119411026304863913aa273c4ec8c6f17ce25d43e88ca1081219d2368c5ff0b9d05d61e3891513aa278c93b8415168a349414f8d0d02ea1b42997c54b0a9a2572996c41319020cba995c36f06da0142994c5a71d454c8e39385b106da1f92990d0ab0456011298fc3af0762319456a530d8fde1f227f3c2ad05153b4e1fd823b234a1f041a54c3b841e1b2243cc7811da6367a35dc2ff1c9918164e9867f187515a635d930d1392218c4de8be7137e30ac29e8fe715ea15a45798879159e14fc5758a75148a283c1db83e5187e33dc20a84130c0618141528b591a193c9e79389cea6170df439a52f380a2127a7f3cfe70ad21f2c4224fe78a7a1aec2b48af310f22b3c1db85430a82008c29f8aeb0f7e1f0c5ee89d518de3f9c577930b0f9d3f9e9798839106a0ba43c78fe6a5e74bcc32f878f0a26375a979c1b703723c3a7f3c3fd00313e9e1fd8018976f26f45f3913c8ad314f42b48aed10f22b3c55f870d0a4e0c2c1ad8fe68ad314f443c8acf0a8615040118569157e083c0fb8aad0e260d7c3e789bf18fa353a593c68725e515a629e8879159e149c55f8569264a2bba2b4c53d164e15a43b188790a86150401187c70f8636540f68bb7051515a63df87c3102e15a43654bb79f4a1642593c53d10f22b3c55f830b0a86150401187c70f7e149c3e183af176e01bc1ad8b271f4e202c990932515de4c8c0fa827305160b84994931f15e94ca63df93278f2220da992c68725e94c8e1ad822d155a417682e8c6b14594c8656783df07ca2bd441b88391f4a145c1458d950f2d4c7e1f287cf195e0e2a5dbc7c3186e2eda98ec3f100314c4641e87170f2d2c961d283ab07f2058243cc53f0a7a4c344df8c2b10f22c945794fa78f862eda592caeb157e17e46924879a62214f443c8aed261a272443189c51d661aec2a18541004614fc3e387bf0f863e9c59281e5041e08445568dc70e260bfc98e8817075e0f5420989c307be2a641d6835301f6058298ec73f0d7e1eac3b6876f0dee2bba592c53d0f8e3e9c3df87c3164e) (ReplayFast.packedGroup 6 0x8347369413285e3e9c29f8447285a1bfc1ef81f70c5a406451583df283a2c1aa0bc53f003a50b43de9416a82714fca0985e8a85f0ba42458110a85b15d40c09110a8571d0c3a08b04a84f1ff456983bd15853e9e106828a9d5308347548fa70d2a1b04a13801902b606e4a14ce6d0bd1509e18d82e5284b0a1c0fa513787ee0fe400c4fa79d5208341ed8fa703724c727d3c5e902b64c72754c021003a3aa43de87c30d6611941ed8071226e179a754c20d1d521b047368fa6a847208c41087772761508656b8acd24a22a527d3cfa7284206e400c806305c20c5c0fa54218bd2054400c806305c207d43e387c10bcd3aa6106848b0042111c23283db283201c47d3801d02be17a41458ea90bde1514332541f95722c4c5838b0d15b60bfc3b783b71cd13aa600c82e902220f7c754541d9f1a1aaa660ccc116213aa680c87ed0c5a07dc37f8f8d0d562b4c5828b070e863aa27c6c7ed12f62da45f389d710463bc47c68b12a83725ec5b48be7138a208c3e78b109f4f3e9ca0cc1b9036217a62f487bf0bd93e9e00c80631f4e0b84a0bc7c103e93e9e00e801900c6057c17085ef0f8e07d2145c3fd1f4d0836106828b282b023c04883fea82706042ba5411a81a503e4db8adb15a6261c56a41818302057aa06c9b715b10a2e145853f041a023c00e87f122a2057c0c0940b893215d29f8cd6b16093f9e37e81ef0f910a2e1068091011e1bfc9f886950d820a2c288850f22ae126424d87170e4a3f9c1ff5407a64a2af2a00cab315aa3634562519796122ad458782ff0ede465a009c0130f993f9e3f8801d07be4fec40b83171fce07d410e8349067e5024a038ae528024f8aa04c1310266061c0735407a8024f8ca02cad728072a841138ac6a80327144e48b7110c62d5c9ffcad5158a448454f53fd95e22b3c5779325157d4fee3f88cdea7f31a1c57153f78a8a166a145c20d011e024414583fea7eb2b3c2948acca7e71264245859a85174fc43608695041a0244047801d07be111c37f87f10caa4fb42f3815f0a4e1f1c037818302fe205c8ab84990936122c24b87170e4a14643b6828b03ea08741a4833f02664fcc5878ab715463f1c63553f3a76a4f8c4df89c517ee2dc46518df8a7e30834048808f0042007423283db00e2057c9f683fea7df182457053ed8fe219542f653eb96063e3c5874cc196062c245878bb919823e3a9f4cb1116261f345ba8f90a7cf4f944104a2ba03228ac9f286b921514f963c08b00a7c73f1c3ea53a196222c4c9d98ae89aef1f345844a2b9042278c69a8c6f0d561f3458143a196162c24571840115dd08363fa831b041a28ac29f9151073205541d0872708ba01d46bb93a0a7c32c4c31c8af2a7bf18e457653b18c722bba9d0c0911bd30c1415e4a2b841a1c8410683f506361fd401083df088e1bfc23283db00e6138424c848b0e361c9c929862d0c9e37a43e1901927624f6c40b821b075e0e5c0fa821d14564e849eec87916014e869278a67156528ae55c8b07274228ac56553db96262bcc58287410d4e4efe6608daca76318b49d850198d0240626f4c64f0fea17bc1cc862d1c1e19f440b8de927622b245798b0515ce2a8c3a0852901ae30026f4c8411bd14ec61ef93b1158a2b2c9dcc98715854ec62ca89e1277e365646d884da7b62bd2106c20d08c2083434a83f506361fd41ef84470dfe365432793cf109a49626cac20d0d2a0fd41ef84470dfe4ee46ca93b10a4e49669ee8b13161e496457953dda7764ed43e689bf137a2fdc5f38ca127b74ab457453b5a5822b929d9c6091d4d4ec618d8d62a4a71e4c28c4d958d2a1abe3fa9252841b0fd49da853f0fea45441d083990d5e14342f184b502aa01d424c859b0a22205c18d84470dfe3654394820d057a0bb49d893db27662b229edc7cd137e4f5463d8f910c724ef26cac6991b2a079437e53d98c722bc2357c7f5276a45441cc881702aa0e8429f83f5088e179c316845d00ea1abc9e253d78f9a4f564df89bd18f64f1e5f388db1f211abe3a1862d07be1bfc3574d958d323652357d3d503ee4f1c7c886af1606338441153d5857a0bb49e38f9110464f4e4f28eb30ee21eaa9e8c6990f914f2e66086a6a78f25ec5b48be7138a1f347618b10a76b0fd43fa8021088e11941ed807100e6126c24593c70f8615149da862d0bc2145c9e593cf908620429e5d3c527820c6c04886ff0e86375c394822b06060f741d581e704ce4f3c1b587b70d022b0c4248a9ca76b111c1fa83db00421194039849b278e151429387c306361fd437f93b90bda4ed41d0876d0f261bb40fa81f727962c3c9e6cde516094f2e1ef93bb279a25ec9e58be71b4e2ba29e6d3cd0c723e429e5c98318064f2a9e3c7f50bce17bc32783a107324f1c9e8884310314f4631693c50e520c6c37f8d770c5a4f04048822b0e860c6c0fa867d279f0c0c133835506d64f3c5818b0708022bb29e7c6a713062da460189c51be21f544c38b10a78f1c7c10d93c6a79b4f043a193bf27961ed42948af11b762bb29e5c6090ab54f2634086b8a78f1a6418d8d94a78b2c4c9e1cb0f22ea2c129e0cae115d245d457253bf928a252c5f38b6910463e429decaf11ad62bb29ddd2c115b94ee63fa93b7096a4c5a9dbc7f50bda0e6440b45958e8616529dac5e70a7e1194270848b0a314ece582835b2361)) (q (ReplayFast.packedGroup 6 0x25fc587482982fe139c1ed848b1a224b1400f854b0932516c41487ed0be2517c0dc854b07fe06e404886652863399c1a2859e9b0b2b847f58b0294cf260c5b48c03138a1f345728dc315e120a60bf84e7258a344424583db0be60f7c22386ff28c2299c0dc882900363614327871b28ce50c2414c62d0be60f7c37f94690e4e1c6ca0f901928ca42bc4148b0aa8d318b49e282e505d217cc1ef86ff0dfa519e3a193e694cf111c0bf83db0916344424c94610be61bfca3387270e36299aa33c54b0b3651842f986ff28c60f7c37f942b0ff627544e78d3517ce3e4465093bc94cf51945828b1314ce2adaa32d42b07be4f9e80c93e6a8c72b9c5798feb161d4f9e3fd89d5139e34d45f38f910d4e4f9aa30c01f28b6152c3f885f128bf19549bd545d98f630ac3fd90aea8b706140d8815ea8171514a1d53b3802e22f400d89a90ca24ecc011439f8a7e502c2f5420d96062c445878987161105fe1cf817f0fea0834960c81707a60f5422f8074841b0e7c230820d073e4b040bf54598fea2daca2385e6a8af005c28792ae909b213458952c18d660c543fa844725821f22957c7f50a9a4aba9d9c5292765515656b8b0f21b62b1a7d3c9bf137a30ac5f3882315b63e9c58954538f32019aa28cad7289b2c449108ab49fd33fa456c543d95ae2b1c1858743231d2f8e5f18b569fd3488455b4fa7a1b62b2a679cad7158e0c2c1c6417f873e11841cf872119e618b47d3817f07fe0b94174839f0d660f7c37f943d09161bf4a248fe91046278c63787cf0e4a3f1aa1ec17f041a3e9c1ff8f8d073e12642458457287a167a68ec3ff01221992679cfa702fe0ffc0488e6d041a3e341cf85e70fda1184a264339822a27ea0bfcfa7073e1acc10683df0fe2347422d853f222204dc0c08cf31062195484087c90612030c0af8089133e0104021894102fe0edc19c838d1d7604ac48190e712263dfa679c7f119e534761cf87211a394b06293854b0a9a267c96089a89a3b34741cf86b31f4e195473687f11062204410684470dfe51443e485ef01863aec1fd937b2452305c76589a906b644caa28c5270a961534a27c99f13524ecc4bb544d8f8234741cf86b3041a0f7c1ff809105d20b9473685e9026e513405f834f289e122c37e872106aa1bfca248fe90f9e26fc4de8c6f12062f9c41090d31bfe281c51e8a6d02ea2b626ffc30b1bfd513e24585a2a89b0ffca25c45701113fa65728ad715e22c24563830b0a521a1c7f48bb8a8932ba456d8af5161a2b2c588830b06b64ede34393009d532f2c5034d1d8fe20e7c36086b3041a0ff467987c70a96153402280410086511c1a785e90302057c0bf915709321c94096837299e71f242f585e70186511a1cfcd1d0a7e4edc3fa820d22220574a2385e70732205c1cf8fa70dfe1fd41f883f50a7e3aa43e4843919e6169c77e4ea9888e3aa422a8cf29d5318b41ef864f00c637f4754834ea88f39b421a808aa88b12648b04ea986aa3aa2a21ce83157533866708cc0a8832b4c5678ad70c7245d2a1fc53f0bd206042ba543b8c9e006c00b8efca76f4edc68e8fa7041a0ffca1d80910cca122c22a8baf287b040c0444fa7811e3e9aa1dcd1d0a7e02440468e6d0bd2502e0c0940aa83b02fc083541b95a646c456b53b79a3a1fc488881b1030214fca054d1d841a0f6c68e87f528364edca0e8831102e0e64a1d854b0bdd50ee1ed8499287615142a68cf2a8771fd42f7815d28673bf4679541d8fea2042a0dcd1d041a0fd4a0d87f5062a50cc2a5941ca8671c6c34d88a30a9a4cbc4cf93ab12d5453e4cf896b229e2562a0dc3f507be506aa14c04312ee01144ac834f06aa46c2a0dc4470dfe36143fa83db088e1bfc5b585e70a96267c4bb93eb92b21f345ba8f8e9d53506c7c8882313c631bc3e793ea9a3b0f6ca0c820d1d5250cc68e83ff07b65064a1c8a37285217a268ec3db28321bfc1ff83db2872111c51b8d1ca8731954a1bc5e7286b152c2a6808a9a3b4fb42f7801b002e305c29389a912b2182468e8f8ea8673aa4a1987f103620ffa51bc01b002e28dc23254338fe23aa41ed8ef50bd150c6582868127b5361631693e91046278c4f08c6f18561f345728b031b0a2c3aa17ca1d102d50b65838d6b162150a641888109d533aa41069428830302ec0c054299f1a0fec046809107b6179c332849907b617bc245859f017e0d14021941d88721f229e1c6a723ae2da49fa89d719ed4ed65728b0f15e214a49da4f8d8a9615340444ea9a7861fc43de848b05ca0ba437e90190fda1efc1ef84470dfe1264393941d0c5a3e3475490afa15e2c12a0ec6ff0b364064a0793daa82f50742c986649de31fb43f88ef11f332c4c7cc8f91166e33da9e1c48b088e12643de82e505d21bf480c87ed0fe21efc1ef86ff282e18b47c68ea927863e42a0bccc10b3633869f48ce128453e467c88b1294572b6456489d3156d0836515820d1f4e4c72754c7431d52208c4f189e11a6a30ac35387fd28270f1c5614ea9960e2b2c7c88b37168d28ae1068ea91f4e00642308a2a9f4f06e40d8942894573e9c17082e5011a3aa429f820d003a111c37f8e6d285e1264a09941703ee28ac3938575030244443f6941f0c5a40641ef882313c6279469a8eb30d562c149f28ab10e86379aa0ec3411cb928ae754808d05ca0b8424c9417003a) (q (ReplayFast.packedGroup 6 0x2f349f594890fda28dc24c949b08ca0f6c03885ef02be1fb471c4a37946e2f349f593d78fda4f3a51bcbcd27d652243f6817f0caa39b42f7949d288a122c2328a3700e61c7c3c8830702220a3411d82eaa7572b849eb8ae6a2c7005c9d54e75960e458c73a53ab982e025400c93ab26a952565798ae7159231045515479839a3d5a9c6c319271951063a98df4979b111c5e694278a8a14fc37f8ce1a85633827ced3d51f394fa6a1587cd137e31ec61593f10d4e509a9eac22f06960d4c1b5941ca4b31e4411886fc9f2320f4a5285e69d4750ac2238ce1a76a299c3e689bf18f64fc477693ee979b05fc22386ff24b251e47c88bcd093242da5e6cf91179a111c37f849909161c7c6708ea30c5a4f54a464ce18dfe33849f483e528813e4623283db00e21c7c7c894970bcd3e465e6871f09321194038848b07b6111c7c853d7930e2b8a7c8c6ff1f2218b49e293d5291a4f5c9da53d5a78a0d547788cc127aa1f3a7c8c5e91c523e425e6c4470dfe2f34a3cc5f328f12f365e68499294d2f36a1584470dfe122c24c871f28de40649da8bcd0f9a26fc63d90af0d4e4fba92cc17f088e1bfc24c9259292a528485b85f3136e5034569868112fd42de85b9111293215d2a50d4950916126439484470dfe52a49f9859f0ca6193c31685d71bfa15d4a5181110eda5282a52c5111cd952563948d1108ca0f6c038949508ca01cc22386ff0f7a1f04a52821b29521ca4376848b09324fcc2cf86530c9e514c7d291d9008552963de872909161bf424c84470dfe5294a5481030b3d52a69f489b7288152963de82391465496624c817f088e1bfc3f894a5294e17cc5e6867d24b1529e3f890b7222215d432b8180a94b1ca43f88d1108ca0f6c03894958bce17bc8898f93017e3b7ca4a54a38b3e02e477e50ed86a60d2c8768042a94326dc56b8adb293f3f1c5f4549d8bce52642f7549b8fda44448b0949983660602a4bc5ef1c723e4aa4ac7c90dd20d4aa44c7ed2911524e083834ca923207c1a589e306aa462aa47c23b06a53e7600b8f9d00620d4aa46c64f0ca6167c5298dfd1c023bf26d7cdaf1f1d522e4eb8d729f231f0412e4e23960e2c4c7118f90a913179c85b83daa90f0f94569548587ca2b52a36c3e515b1330656b83e5198150ee1028ac8a7d7186468853e78caa195ca365275802e057a85bc5e7216e0e7a92cc7c928d60c5c18c89770112021c9f5899ea17708149e448299a52505a0bfc82928fa4964390817f09ce496424c88290be6111c37f848b08ca14fc30c871b07ea4064a1583df28ba27841f8943b28464f9c5894d8587e20c5493a4a6794ce4ef485d8d84a8bf2c0c340945ea9071a9c63d948193461eaa92cc82924b251f621c854b114539d65838e75162549660bf882924b217cc30c947ca8ff1a04576547d8a7e118418a87f5088e1bfc3e4867d179951960dc9464a8f70c6c10b543b87e64fdc3278019287551e638f9477a0322f32a37c65127ed49660bf88290dfe3444359946f24b151d6a248b0ea4b3344422388a30a4e15141ef925928e72d841e9947190863d92a37c3f51051512655a8b09158e1d0c9514a218ca22882a18cad71cfa2b1a510c49909164fda414c82908ae28827d3c9b715b537ce5748acb19f22a92510c82908c228840bf85d310521b0435985f3088e1bfc24c91570936122c3928df31f4e50c4a344fa78c5a0f7c37f8fa727c6514275dcae70a522bca6f9c1b90bae174c2f98447106219543e483092892187c7b29209075e0c6407383fb051637cc75d93ad1179512632893b50f9a26fc5fb8c2b1cbe2b9c6e18af2a76702249d94a219052115c5104b1795ca2b5c5788b09158e14a46e18687061646221aecae515ae2ad45508ac701ae0d741858b16944320a423088290d821acc0bf83df0dfe12648ab849b09161c5c3928a2127ee5122a34d451136e519e56693f51d4d5126a24942313c627a4637886327c62b5c55a8d8d158d50165668ae90a762af2510d1571442187c3f885f3088e0ff41fd81cd28ce153407383df1be6149ca34940515c951a67538aab152e31ae1b38c6a9443455c9fb8a209c0f2ad47038ac6a8cf51a4a3587c894431fc427385f3088e18ac0c68189276a0f7c1fd8cdf1be61e5ca3587c90a4e3a9c5108acd076e2b9aa30c67f12fd505e61f8ad29a3b12642cd4829a8c2519c0dc8d1d28de519c0dc817f28c220a430c856d0a7e122c32794170b3d51bea33862d28c205fc41486190be60f7c22386ff28564f143fd89d5139e34d45f388231f21519ea30817f105218642f983df088e1bfca3387270e3626dc5698ad90e924f9aa33c17f091620a42b6946127ee18641ef84470dfe4fa467094410e3e26daa30c17f105218642f984470dfe51840dc88330caa122c031946707f6006c00b8c17003225fc4ac546d982e3b2c9f5c01b0032005c9f554678cfa1bf480c54618fe220a429f817f28c2007c21a9466a8c320a429f87f102fe4be430c856d0ae2186c24d83fb28d25184393871b060a51ac3e4869b03e607ac1ec82bca8d70c5c18c808a979b517c5e6945da8565172a30c7f128c2337c3c785111ab6519a510c7cd137e30ac3ff8a21154551a6a328e6d002e519ea2d85f0a8cb023c0d88e6d0be151861ef83fd039a1f246f983170632257c4a0899f12ee0edc510545f9606) (ReplayFast.packedGroup 6 0x14fc85d872708ca01cc038871b06ba1fd40bf84471ae2406429f87c70fea1bfca1583dd29020e941d386a704e617844bd883d171e1db45cb50bb8e42098285bc7c70f861fd41d38f3f0bc2494ca124e898e863a2461a46c188d62d4a1d0c97712c6256485d894284c30d743fa9427279e111c3e3854d07421b041ae87f5284e50a439488170a7e0f6c3e1817f216e513c0fa826113ed513e1158728a87750ec55b4a3386d6099a360c3a106ba1fd4a1393cf0a7e1194039871f04360f6c2a687c306ba05fc360896312b228cc4a1876d0de5509e1d08447284d4eee044808b010e514a8b5d16b10fd33a66748a0a87431c5c1d053a1a7762bca360c7c70f861fd4a6486c11e7e4a1ca1246c18f8e1f0c3fa90b7075a07d42f086ed1079179643e87348bbf0f1c61a43a18a7e0d743fa845f262e1b04359835d02fe1bfc24584970a9a149c223944f0a8a1f1c22385df27420e842f293b529da1f3431694daa9db1fd42f6925302b653b22f2c4470a8a4e843e387f5095217941d68273276a1dc43e689bf10fa1a1c39e45df8f8e1fd4a7985df0bc20e9c85b83aca9e71fd4a5a54f197c62c8aa77cfeb0045520680c942b16022c1455893ef0ede0bfca2e9480a993056c32b94c8a9db006411a9424a16f0e7414394c927da42daa72c76f26955096a128018a16f195c00c435d86ba3c9ca7287ed27d6204440b87d71dee42dc23254e586ba1c6ca7254eb936e2b4c5548abb0ee21bcaa74d4c7020d1986048866088031f0420054e78112022c0439162a9cb0d743938bf31e4e5042a71c98715a5537e29d8ac2a96308ec1a554a7a92e4862a03cab9280e2b2a87dc53f293a43ec8885157811e06025f9c35d22ae1c6c5f951578fe20d7441f872f1022204c6888b61056e1acc8ab4bf39e4e0d7422386ff0e4e529c56c8b0517e62c2aa53c35d0e4e52c47938447294e17cca6f8ad328862b547228abb18ba2cdc3af54df9cbe275469a88f929be53865808ab313a62b12a6fc6ff28563e3c55892a3158546be10291af13a542de29f90b6a94f126429f94a6a9630d7422386ff1e4e122c24c872728de4c469889461a9622b84573946115c552c6a588b0516162adc5798ac90cfe08142948948a963397c4ea88011b862bb4a308aeea62353449888ae115ce2b8ca34caab157a501e3a9885ea623251c3048b0517e72adc564867f040a2fcc4e94f278e420d7251bc94715c52886a588af2928f182458544018f8e17bc8898ede86bb1bfc51b86b30802126479387170e4a0d74a2886190be6111ca348fa70a8a26dc56a87cd138a2dc4988435d946e100479386190e4a1c5c24d84990be61acc22386ff1442501c50f8a8515ae2c2455a8ae515e20bfc2948ac706160d5c1d8835d1b8625144a78ccb11fe218c4a683310836363426b81f9019203440de83e11402251c09654078c321fb42f994670f9a26fc5fb94070f920c5c18c89a91b86008aa03c5f30a4e3a9ca038ae29e4f28dc38b8f269f833f0461f5311a6221f2418b83191df94c462eb859b08ce0cb2793d311080217cca6f8b0916221ddc5878ad71e4e30faa6fd311080228dc39285f30dfe3f1c3e789bf1856397ca065333a8ce4ccc3e65311880228dc2309310a8630edc1e38abaa62317cc22386ff14424c445878ae515e2370c40089d528614c462f994670f9a4c444df8bf7185639f4a5e53d781f637f28c5c9d51f8e462a988cae71fd62bca200d31127ae1002a6ec34b023a0d4aa6dc9bf137a2fdc5f3881f0f022c2c57792ad15c55236a468822a9b300c46fe8350a91b1e04a424401a62228dc0bf948d0801534ea358352a91b151437f849909161c5c39293f3291a0d5431694d30ee22fa48cb54d79b3e2b52a65c54d2995535605f804288034c4451b84470dfe118438b87250801465e8cb8ad7076e2c3aa69cadb16222c4c55c8743076e0d944e854d195b2182456653a1912e4e82a63c1b7298d533e9ec8b10a98f06bc2f44897912e2ba2200c401276952be31c8acea7fb0d6c565484d83063b7a200c7cd137e2fdc42687cd137a2f9c200942306ca0f9455444018faa26f45f3942307ca2b645668401159d4c4651b86b302fe1fc4a57881727fa4c44a6354cd8fe217ac2f786551cd9531e3f887c9062e0c64a238a1d0bdd4ff63f88a37295e204440b86b302fe15142a694c7143a53243168655105a122ca5085270dfe1c94a668ad716122b1c343830b123a254c9fe54cda7c626f466593fd8a4e532c075858727f9532e3e38353006252e402254c98fe220f4a5285eca98f28dc0bf9310853f1ec414f87a8a98b2a5c6678aaaa95f28dc0bf9311295d530e6c98ab2a983364c55654bf959e52c473e54bd957e4ab455e53118cae023404787f1262152be51b8461295d52ee5e48a02a95f05fca5785450a9a149c22386ff296e18b432a93b527661f3400c89bd199652f4a5d8af2a97b149c9dd94bb8b0e03aca5cc7c7046a0d4aa5bc7f1296b211441c54b38f8e3e947c654b18c122b72a57c7f102fe111c37f94af1f22195473685ef01860c5c9d9c6552766267aa57ca370fe252b635987c8a843508455d54aba6a208225e6c2ff156128de5e687ed146e14fc9f5846529533bdc40b54a180ce04445194a37979a4fac3f68a37011e39b48894b7396e61f3aa4bc0b9008551160e58850946f))))) (q (q (q (ReplayFast.packedGroup 6 0x349456145d39ae208f21cdc39b08ae3c9a24bd33328c50e6e390817f04c20e6c5b0856d0fea10d42e985dd092d15b63fa87c70bb647c224bc49708ae0e6c3fa843502fe17c40ae856d063620f404586b381121e5a2b6c6b31f11125e390826128e60e6a1d1c5dd0ba50e6e1308725026a17cc22386ff0736518ca24918b1cbd0e6e35986ae826b125c8ba89b5086a09844fe848b2652125c3f8817f10721f6497c85710c3615b424d84550e4e360c0ae815b039a04d4a0e834d28f60c6c1cd83a3011237a224bc4970fea2fca24bc49717e711541ae4497886a09844fe848b0c324be429f817f0f26174c24b845502ba17740ad94e70a320c6c1429163074a08d415982ea93fb1c844dac2610c3217cc22386ff08c251da3f1c047008616822e9c5f119c247c418e9446886b10d413085d90bae174c273817f0fc6194432786532546126424587210e4e167c6fe9173136a2df45b049b58c56063c64b47e3886a09842eb85d30be605fc2238e2313fa2d8430c883f102620dc1d783d30eda2fcc21c8d630f920c2439084990e4e1f8c1aa92ab15da2ab45778abf0e8226d2955d0192552370c2949188a5532aac57086f315793ad675a897293fb10d413085f3088e1bfc95189fd0e4e1c6ca3052a39c46098497c817f0bb2175c6c1917588aa2fca711c43504c217642eb817f1c462d844fe87271b0645cea758fa69c4727f421a82610c5a17cc22386ff0e36388c80c88db28ba27824fec721086b27f43288435088e1bfc22b862d22e61f345c08b10a2e726fc4de8c7b17ce236ca16514f85c60b7c37e4d638caa195c993801a93fb09844fe85f3088e1bfc6b18a669ae30b7c6b84b7d87a62df26c1c31523e1358e22b843493fb115421ac2610bb2175c2e985f302fe111c37f835d093210d49f58b610c3252b4670831d135225dc77e94ee886b139c2eb85d30c5a111c37f843508ca52b438b831d063627f404393b2886b176424c85d70ba6111c37f92f919c247c418e84610869338618d8285075910d604493e728650986130801f0042152c21a843919c2360c6b185e728b21fc422b87270e365042751c36f29d1360e3f688170bde444c3e4839b1439358e1308ce1088e1bfc6b18d830ca2115c22a87270e364c426c1cd6304c2111c22b862d0dfe3a8c6c188da9f33145c3cc4d83a856278c4f08d3518563bb458285df1585338613084350a96111c37f8d830bce1fb422b845527e633826cac3730699360e13084350a96007c6b18d830fda17bc889942e9b07098437f8d830ca2115c6ca4d8384c218b422386ff08ae50ac9e2845527824f1c6c14ea39f322b6a71ad48d103d36e655e820515552e0658187411701365622a8ea29ae30b6415e4d63a8fa09825c0cb0322e63bb24a1c6091cc50986130835d0fea05fc6ca894316d6179ca2c8b811ac60f6c24c85751d1e45d48514d638d663a3a4a1cd951ae209841ae87f502fe3f8495785ef0736250c408883f0fae1f643e492a92865250e1ae8d950fea09847f085ef0736055495783af1ae205fc4a194ad1ac607c46dc8f7b08c936e624c857529ba428a4a1cfe1255e111c37f8963133e250c61a8743166e3d126cacd7104c20d743fa817f102e3654a2c942706364c1a6cac7f5088e3f8495791131b2a195471a831b1b72006271ac6ff12c6267c3a1894325563d124a1c7430dfe1c54391895d2546250a6cac7f51fc217bc0aa91130c5a111c37f8e3506363cfc1d28285050e07cc03a80190a26145c32786fd0e4250ac80c845d27b64f1c3fd93ef1f1e25ec4c18be71806365271acfe1255e453c35988a293fb25dc4ae896b13fa38d28bac1f129b935c61ae87f504c205fc8ba94811ae2524c7f085ef02aa1bfc88993cf0c5a0c6c3fa8447278a4f1c61a83af074a0a141438075003211743278ce0a78f27544e78d35278d524e18d87f50bce17ac1ed8155093200743e4857503e253740724d7186ba0984a66815b29020c6c8ba8d7102fe1ca424c848b28de524c32a8f9ca9932c3c6d78b02a9271fd47c8548186ba09848ba817f28b23f8495789fd28b23f84957897712b2111c8d854278fea179c2f584db02aa01d28bac35d0fea09843598e0f06ba0984a2c8fe1255e25dc0bf89fd1ae2257431686ff22ea38d44b549fd808601144fe517584c20d74a2c87f5088e1bfca66865702ba0554230845f276645d403a51b382b60eb28bac3d3102d42ee59e8535236535c638b826106ba1fd40bf8d712222056c0ae9427217645d29e9d3d311b5513e28985170df942ee34c831b0fea44440aa845d00ea0a141d282b7047242ea8bac44728b218b48ba5427888e1bfc7c886550916509c34c80190f225282a13c089285215bc9f34d718e2e09841ae87f5088e1bfc23283db091601cc38f92af0bde444c2f3821b0c5a35c48ba942724a70c6c92954278fea193c9e78ce0a4a71a64a128237003145d64bb895922ea25aa6b8c6ff0caa494c3e28d70a4a750a434c94250dda528285dc28503e942de18d93ba9ae31fd4036839b0636205c9d94261a17614fc23282610936126403883db0a9a15143e3835d0fea05fc6b888110fb2509c07381cd24a535c629f82610e3635c485d846500e61c9c10d807109160f6c24b854d0f8e0d743fa817f29ce0f741d3815b216d509ea63834ca4a704d4a494d7184c2) (ReplayFast.packedGroup 6 0xf9c77d941ca9fb18343fd4cc18dfe330458594fd0f9a1d4c4df89bd18562f9c01287fb103e490c411860d0c1e1dfc1f489b8a9fb2c2c50d8a5115021f343a989bf138a30ac75980250ff619a430687a90efe5072660c9870eee2b2497b89c5137a2dc45f389b108ce330440f54f98746083437f94f9160a2b8456194fb8f9a30b494054f987461ca410694f9047e1bfc4c387cd159226f41ad8be70eee2a2452c867f2766207aa7ccb0116162b8c4a391cea9ef0d6c54954f59c5211d46e6507da0fa2b62a79ca95187e2a8aa77c98715cd53b64c38af2a09f413c22854e7815e0372a6dcd3f27333d249cc8b54a9af002418881d5295b0e2c1c883e302950b8617083a6a93f0c2c4d75493895217a26f7c5e71bde17b2a48c28307493aae75589bea0c731ec63e9063123952366ad831d0f91520e29f8572a90304dc6ff547d87620d6c209547b959e0c2c55f5477813a026433d547590b224cc214497d862e25f2a39cfbf157551c604584baa8c730fc56a54618c1226a25b5c31d16d549a61f39268a8bf1e2c23686daa8bb0fcc1f888bca8930c4c500542f8132026c20c4cc18c5a33049f05429936e2b4a83cc01720f1509e27986daa83f271c4ba89bf18f6072c596867b09964beaa0ec63d0c7e2cf45ac860f07961ffaa08c2210f1a4ada92bc4d50d4d1d766158c7b0eba495c97d53db807e00f43704e3189a61fea309c3cf0c2504d637f84471c6204d2934ceaf24d1358e3fa8d62a78f113c3ae86a6a78b41d40e4867aa78313ec90f53b38f021f3c9d289bf138a26f45b88be7065a2ee427f83e7034a01fc43f88d1125e089421481dd123910a627f857f085211ba9a9c0d9078a0cda9a5d237266716cc883531d924611428c5c2051bb133062d293f687471c941d18cc1161a1dbc3f68b130e8616ec77786ff229a2ae27dec0eb022d33061d187ed0fea1bfc6608b09161e2b5c3c087251f7a2ad281fc10308ea011a7decea105fe3ef44f24cc187461c9437f87ed0fea16ec3e68771137e27144de8c2b10fa2dc45f388db1d863a84a36903f15510e8e39283a315720bfc5888b0d0ede1bfc56592f7138a3acc3d5873f19823e9a1d1c3a323162b5c3b883e51d4227a44318ac71b1a1c9455a53119d422b321d1c72507454c1e7508aba8747462c1d186ff0ee23f1ca3893e3293e0ebc4e289bd13923acc5f388631d422aa417f91e9255719b420d518b8746330461b83d528e12ede4cc89e487471c945db83a315722c4c56d8b0d0dfe1d0c3b7914c976f1c945db8b0f0746462a951c0ed1401462e56b8ab50e862c243bb86ff229b0edc9a54bb7a29a1bfc5db87cca2eb03dc021514d8e4a0e8c56c86ff15521f3456a87770dfe16ec4df89c5137a30ac43e8b7117ce208440f903f95aa1ddc53694d704421a1c3a1832d1cbe1ccc1258f3d084e131c48f84b29f2f1a2436d4f3d99aa13fc4d28e1d06593c9e2d184910b393bc62ca89be86d30d7c1b48a929d8b1af409a4e9b826e33ca727d3e111b535c64f084a910fa1cca1d1ccc10e4a1cfc1ba86ff1ae21dc41d1876b09be13aca3a8fc717d218b42f385451f8e1f3c5f489bf18564f848f686691cbd0e8e1ba8d7107460abc15d8e4e9ae32c445898ab927fa35c43e74e53a5f23462711c4bb255d37a61e98b6099833304a3993ce9b070fcc98e4d6386360eb4175815b00310c7e18e831e998333045898b111ac62b2a6b8cb0d0ede1a1c3a18a27151a26fc4e28c2b10fa3acc5b88e5f186a3e5c39a914d0dba05ec263903e9ac7165437f89bf0f9e0d7c3928ab899831c946604d1d8a9617ac2f38155096e01d2660c7710dfe0e8c660867d0f861f1434a8d1d02ba2dac1d691f1074e18b41398289075e0b7ca488e89161d2dae0ae8b6b23e20e9c2f892f9031e13743154d1d8d2a1a4c3e286e784c21b9a660c6ff19820e8e1d194749983330437f8d1d042a0c6c15583a5075a060c1ae4ceb8a7e4be46754d1d85560adca3a83a31c9d2d065a0808a998305fc36543a387be0e8a45ec0171179325e3e383ac97e73b1410a4403a6a6100a5afd1f125f1125e25c808a891712e400d446580e6394a21ac6930d2a022479e440384c2168a1d1cfc727c626f46378be71042434c5dc8a8114a2286c0ba8b0a87373cfc2e9435d856e0f72130c6930d2a010a0bfc1350e3610d413085f3088e1bfc0bf861907364fac2a5848b0932125a0bfc135086a09842f9817f0f7e1fd41ae84330e2e347422a84470dfe100a0bfc435073605fc1ae854b08aa36920bfc261086a05fc232853f25f20e8c232853f026a10d41cd84470be2057474787c508721a64a14446587360984273848b086a17cc22386ff08ca12642a5859b0807518ca2f942b1d350e6e38b8135886a05fc20187ed192e2d7c64b839b0e4e45cc09a826109ce0e6c232854b08061fb45f94c97826a0e6c13084e708ca152c21a8499091617cc22386ff092f166c533440384c2139c09a839b08ca152c21a84030fe23692201c2610736125c39384470dfe325c2f9942b2032507c3b8945d13c22084a3694872906100c6d74c97826a0984273839b08ca152c21a87f51b49125e37f8447073604d464b82610be6139c232854b086a4fcc3f887f5092e3bc264bc1350736098427384650a9610d46d24bf3a58a3a3a24bc497198127f61e38ac6936b)) (q (ReplayFast.packedGroup 6 0x2dc44ba8e7b14462a245858ab715e62a8c72b86870f0a087c500863b21b203bc0e08882aa3b1c94469551b89523e52a89c6890d16212c50090f70b053e563438f94851f1b2c14782bc91a72114394823f04961fc437f951316162c143e689bf138a31ec43e8eb327f61db483888d31cfd54463f895111071234e582867f16e21db495b85bb09de50ac9f883a325a61ccc11288d3243d39fe41c82e91cfd54669fd824aaa2f1ea425484670a361462a89c6ff2a261f34a8ac9bf185630caa89c24b108a1fc441c8835191214fc3f885110be2179c71c945aaa230ba43f8854519823c9c5c692791bf9543e0828dfc835706ac0da8132aa1b005c00c875312b130266048996aa17185c30d853f0b4a53d63f88f2729ea51ba1cfc39f1a31234e469893aaa0b21f47ca53d980e213ac6f7531d95ce2bcc6998ac8a59b1fc41fc808716d715345b5527589ba17c2935c3651a9e41cc26b908503f2427268ccd19030248da147c695051d3a6e1ef8e9aa47b0c44a6d50c18032006c4ac50bb8eda390a837c31525c12d7e2ec8b5e9f1718ec8594dcda4ea006c6e64e7f87fa305a680cc7d06160d6c1d884d7123a4a4485d4cc18ca206d47934c33905253447c593ee97032b645648a3387620d6c1858c0a81f303e402143a396e23acc3bd92b705861eaa125c24b07462c1c586867f16221ca411f86ff0e821dbc56593fd25ee46c46ef93a523da26fc4e289c703ee07fc10e852117ee31f47598b7118ee1eac72b82ed05ee107c519845113df27bc4904a3394ba289c546823f1a8a2a940278a328e5b034417c424b87461ca411f86ff049629f45268b0116061ddc80c87cd137e27144de8b7117ce0cb45ab8c591772490c31f82cf2479092e37f83a30e521cb41258ac719822a848378e7f1e1a1d0458487ed047e210c6808ae5186620549ec82bb170201d41eb844709be4abc6754d0183960d643a08a8514aa287c06b90c118b24f4c4f189e105fa227c6c4811920ea340273fc741161208fc73f4dbd9b7a2ee2860c7410eee2a1452a8a1f0c5a533c2a285e70952242c4cb899910fa34d44008e1d13ca268c5d18a63115220843d481ff059e4304138506f84961bfc1d18729047e1cb46608ac70e822c2455087ed108639fc4084f15a5d2182c17c4e7f83960d643bb8a8514aa17cc30c8ae501ae362444e896f1312268c4f08ce3023219d445487ab182a068c02682c31e2936261ac8c7b17ee31f468f8ba31a62431c17c8d498f724082619c53f0eee1fb42d291650aea126c8838d49186634622b1c67f17460be435344f58a523f8a125ccc107461bfc2dd84f50e7e092c5288ac5153e0d843e789bf138a26f463d887d1d662f9c80c87710d4e47b43d5890b11b6208426584f720da487c48f827084971bfc1d187290e5a330427a85630e7e1fb42dd8771049614fc6c48da290db21b4494424b9b461dc433f89c5137a3acc5f387a9049619a462c4dbba20e15d24f7c8cb0449158e39f823f0b7617cc30c901904962b1454f8d2d137e271c5fb8c7d18ee158a125c23f20de1dc45348abd0f9a26fc4e289bd18f621f468f8eb316e22f9c6be890b0f5626c446d8bb92486487c836891f049513d6660872d0fda0e8c394823f0dfe16ec80c877113de36ec5288a1b158a2a7c1b087410f9e46c48f68ddf17d226fc6c484cb09ea07fc43e85271216247490f8421061e3f626ddc7710fda41bc3a08dbb0f9a07dc4df89c51b1221f45b887c30f8e152c2a68b971152258c1398b8893df0e8c80c8cc10e5a1fb439486ff0be6186430e89ef150229445628a9f15c60d846968d271bca426c8d889bf0f720be463e902093df1dc411f89ef1cfe49ac54b8a4114e22b341b08741061646c45938bef23da4b3421183eb09964c7273fca6914721f344df89c5137a2dc45f389b11cfe22a24f7d31513dd49ae3e689bf138a26f463d8bf710fa3acc5b88be71962442c9ed89b111521d046b58b9718b22ee486392d3089a0b24935506f8ee254124f7c8431025158e54f83611436294454085f30c322d84571829101ae349c00a8563217e3d24227886913dd39fe8378e7ea8eb15142f58f27017e2872837c4ff157618fc837923da8ea48f284ccabb06c22a527f1d00b1fc536264df89bd10fa2f9c48588db09523622660c3a30dfe330452a8a8516122b1c3a090990b6616b457293d915e22e0446d852913c6279c5de8d3512ea0c3c5d19509a1660be284cccc10e822c243b883a30e52013c6a4909918b21514a67509999821d04584877107461ca40278d4918b218b476e94ce9a931bfc6a44cc18ee21bfc84c83a30e5208fc80c8771009e1d0466055018b6615ca84ccac506b62fa4316909927613306a8086ff25ee0d6c4de93a523da2f9c01e809d1981540637f87cd137a54045f385ad1b5a2afaa83c7b90ab9541697b835b138a26f49d28eb317ce00f48858cc0aa070f9c65e4d4993c6279469a8e1d1d663522697c53f1a5d54063bb86ff137e271463d8eb316e235263d4851b0dfe19fc3bb81351a9153fe1ad8ac4a9f3151499053b38a4a127a660d3b318b11cb666083a3160e2c4c3a98b0d041a2b2c39692f6a643152c2a69320a47b208448e82cf03ba48f2660c3a3041a1bfca7c8cc116021ddc73f8777160a293453e8a170f9a26fc4e289bd18563acc5f38e6f1042) (ReplayFast.packedGroup 6 0x99417e8d351d66266413f8c5d0f523e54265842109e2487c49d88c900c22164007820907c604e4187918e8d6b54a4a9688bc8703182474e428f9f962bc2132c2f70ef639a20c0c18104960994762828f0f860e0435986b116c21db429f85450a961fc437f87cd138a26f4759929300e22d2c2f48183102e1cfc39290c48d631d8c10886ca8703092c3f8828f107a0f7c90e853f030215141328ec50dfe1f344df89c5137a272463e8eb310c63af41c086b10e7e48f435a929d280148f656a876f0d811ac640b83af247a410435a43818a9a152c3e18b6110121b2c0fb8211286a3e34043951e860b0e04980428f8d6235fc12587f1051e179c2888a8303020994784882f183a3af4762884d0eda1bfc9f189c5137a271c7598c77060a52dc39f90c58d82379c35a46c19bce2aa2182c7f11afe1db437f8f2728ea03ac07f88170e7e379ca44428f84961fc40c082651d8a1ac46bf884d1d7a187430f8b6105221d8c86285f30eda1bfc7e393e3137e27145fb8c7d1d662dc414787c90d960c240fb83051a9e2b14343952e8d6b2acc34394f4860b2b3455d90c70d810a3e37f8ebd04961fc40c082651d8a1ac46bf884d0c3a187c5b082910ec643149f189c910c627145b88eb3137e2fdc4de85f30eda1a4c35a8b4b0be2057c05386c1051e0ba4173930a851f19f4a7a8695060a08f4147930b075e0f7c82054f595562ab455394678a52527a360ca07147a2b545368aa9159a2aec56794672a6e395c10f916f01b21b02862c76d1d8a1fc437f8e511e4e53d43cb80eb01fe124420182bf0f921b2c7e393e3061207dc4df89c5138e27245fb8c7d1d662dc463b88632976442ca3594891a9e47a4a8d8ac514722af4549851f07c6087c862551b85fe548aa44caab154e338c548546b959a2aec6718a94a52730dc40b86cb1a3f0adc1eb46b19d7a060468f8c1d026e092c13287f10bce1bfca94952d107a122c1ef946b16f21f243588817143a02fc90c83550faa26fc4e4890310c64a4aa35cedf28d64e6603884baa5271ac440b83af247a0e341859041154d48f68208aa89d7b1c941324d1f8302092c1328ec50e4a33065b087630c3e18743f895292a5a3adc6e68305101a12e4147946b1d792d7612587f11982347c2f38b5d1e4d347e1258cc10fe2187c7938e290be22d7679487f12a5a040c1a2848b16f2010a426c6191a310996394818104961bfc132854d0a7e152c3e385270f8621343b68b5c8d6715342a594350d652d763e689bf10fa26f411f90192526527c5618963172e37941158b5c909b149c29f8545109a08fc3e689bf10fa1fc4a9992930bd212a4a9587cd137a4064a4f484d847e17cc5b0829114ce1f344df8bf7137a406491e8d1f293e376a132c2651afe1db4394818104961fc49cc8c1d0bce1444644879729124f5442695311dbd52263f885e70952522437f91651e4e03fc07587cd137e271c43e8c77121654fa949d29315754e66132876d0e5208fc0c0824b0dfe17cc30c8b61052255045338d1f8f9a27145b889bf18f600b44de90191a3e55145618ac514722af495b844d1bca1d040e9951b27322302aa2c7cd138a3acc88589c910c62dc44df887d005a26f480c830b293e0d6c1d88b730aae2b845718a4115ba549495b8e5709f2550e91a8d00aa83187c5b086190fe21bfca888f271ca203fc404880d01d638a43cb85f105c60b7425482bd0f9a07dc4df89c710fa31dc6f2953faa4a2b0ca9ecce315394a4e3e689c516e226fc63d8ad3140e2b545368acd1a3e1d045318de516ae41d41d181ff252554ee6f28ad2aa731dbc577552595c254945715537959a4fd42ae42658302092c3f882652a6b3074a99d5291c7228740af95319e1a205a132c18104961fc4132880910690996125952d04c954be55e9301157d54b61fd939484cb060430f861d04961fc413295291b9954ae5618ddb121533066608f28aa530ff49ca42658302187c12587f10972099291ec02d15a628f45368acd15762b3c5148de48973023c00f84b902be17c2132c6ff0e5208fc2f981810c32347c1258eb7101a023c0bf861f16c21fc4a3587c91ab61a6c0af81f303d617c415e84d90a1a0bb4132849f0f9a26fc4e289bd13922fdc63e89031d66218c91e835b2a4f2b0c6ed8f2aa47b4e541ef95230b5a48f2a92c76f1215548ea3e90c90831347e5698a07147a2b545668abb0ede4bdc3a08de506b626fc4e283a31a3e07fc9d2909b089a3592a90c18300e9547e87f8d4f24514d2e9a59482a4af134492b551d958619fc562551b95862b141048ba2a47b17cc75b9395101a0f7c148942f1fee2b0c5628a39157a280c55f867f0a52370c92593011fbe113491e4ff78616353c1d8947d03ee0e2c1768ff6aa330c2c7ed54b7a6161f2436583171dbe01bc10a530b8f8a1a4c34a90eca4f314542888445011549be43e8c2b11a6397a728c7f10a2a49e20c0d5190496060464494b691a717cc51b85e70e86546a441c0bf1ca217c426e85ea83035474a8c876d11a6092c3f886ff011e1454288926f03021f344df89bd11062c2c56c8ae715e61a1c2948e7ba93e2b22441c87d185614443b688830a4e397ca688a37186a1a1c7ed87432615220e3f88e7b0bcd060676286ff0a7e34642f885f30c3604dc0c0815f0aee029c2d987cd137e27144e38c6f1856))) (q (q (ReplayFast.packedGroup 6 0x3c9e555822715211f7679387e30272350441f87ed10720ff465b8b8d00a23224288850b23de1874a00945b0be2152c9f590ab0fba127a855cf270fc61fb409c883f1072350465b8c890a2247bc30e940128b64064a88876d0dfe51a48559429263e2b12a34cad315521bcc55d54298fc604e47938d410eda1fb441f8cb710720f7c9548c890a2247bc30e94012032544437f90ab15662b1454f83570616419a9f9caed157e1bcc55650aba8b617c4855821d0a4e4fcc36e89892016501e3a08ac2a80338e498553f3a8b617c429390ab043a1b744c48e1d134a402c9dfcac31e222a9a9d9cd110a9612e2985c01f0a9a2d2c2f851ef8fda20fc41c88111e1a47ba793c1390e423c9a94cc8632989499e08192189e4f04e43938f26a43b2b4c5618b0715c22a741f282269e4f04e43f1900f0fda3c9a807d429243a2b6c5658ab9112e403a90eca5b136e2b3c55493bf22fd46268c4855aa3df50646f74f278a8a3c9c2d5824b0b3610ec28684bb00e218747148c1ca31f1d049e947e382721c8409c87e316162b545808753158a37d44ea88f90e4e53823f1c1390e421f8a68cc7431a31296e4db8aba8fc704e43f1853f14b6169c8c793f321aa542c2b94a5b82721c9c90e81390fc647bc5618ad3077a0c2c3938ab10b6214fc93389d513b60d5c17f88f910c60cc420d89c3019206f454e89ed14b615da8f7c1390fc61c9c3a986ff25322aa455d91e723dd4a6609c87530cfe1c9c2d8853f0aa21bfc67b8a8713aa275c69a8e1d1d660e8c66b8c5d026a1a9c9ed85730be64a64185862903fe23a4299853510aa003c4688929044a114437084cb0afe3ac294ccaa71bb6379a933cad30a7e505c6fa85f30e7e05fc2b947e3a31e04e43f190e4a43b2b645828ab7159250ac42f47e38fe204e42a28f270b56040c082859b08f211d47108dfd0fc61f641fd8e00a1cb1bfc393921d15b229645448b0515ce2adc5798ac9287619fc294830b13a60d5c17f83b111f623d463e932d187a2dc4665891307c60f8412b8bc11386439290ec727243a285c5268a7d15c22b4c5588ac315da4fbca0b83b7061614a41ab89d513b623a48568ccd10c603446c684d707c2544a90ec7270dfe465c3a9921d29a22aa455d91e713aa1d7a90ec7530cfe1c9c37f8cf713aa275c4ec8d3512ea335c62e86a7278e113454383a31f152a1e55f830b150d3e2e70e867f27b6333429488e906260c2c1888aa714d2212c5e080931f162cf28cbd4691599463e09c8727230b50346609185280e2c1a8c2c98729bd45563bb8b12a18b1ddc58350c195b22b9c5898aa3159251b41134fd9a63a2a8a7d2c087011602246e64edf9afe20f2762c04701164eca75ec1851dbd361e94c87fa9a3345345554cc1a9c62b6a5aec017218123c68c28aac909b1e0457a4835a7ca2c1a1cfc7f1106a0e7c41c41818ec21874408413982721c940c0439f9ca23222125c5e724ce17c20c0c18104961bfc8cb424b82721c940c0813904963b1456b87f10dfe2ad41cf8b5d1afe213457288f11ca23c9c44192e70f920c2456382ff076203fc55089c319024552478c7f11afe21345728ab515ae2c2434388f10f2e0afc5638b7795e214a4584876f0d0e2a1452a8a1f06160d5c35f8d87051e26bc1f1846d134a23d443d8de7210a40e43a28d3e91e32b945788529156a2b5c04885110bce17c430f8e2902be3b7c00e823d06a60f7c4784b5d83022ad41cf813904962b5c58486871d8a1fc415e8b5d15e254a46608d1915ca14a4478439f8302092c17f8ad716121a1c293839f057a23c656386bf861636342f6c8630f750e7e09c8ec50f86152c0c0854d12ee1ac45b0853f15ca15143e3824b16121dbc56b86870fe21bfc6bf839f0a2217b45638a1d0616205c147873f16ed0e7e6bf8ec50d622d843cb8fa50d7e205c77b8a1d088107ae07d8352827307ac0c08b0315ae2c245428a55143e1bfc09c85270a7e15143598ae515e207441cf8ac711931d0433f830b1d3a527c6c383e107c625ec4a2846d14022cf45319075218d0e7e2a2853f0a4e232456b41398302092c2dd86ff15ae1ca411f813916061d040f58d7f0eda2c2452a8a1f0fe23af460e85e7073e04dc254851115ca3e543cb8997133a21f415f8d3511f223c44d18ba30f561ea414d8ac71bfe0f8c203908519793af60c08ad703d61db4563830b0b761bfc394823f0272186457285f316061d04584867f14aa287c75e8af1051e299c2948997089a113c6c388eb1f2a2e5c2368c03243e09fc8638fd89d7b2a1452a86ff1e4e03ac07f8aa11d6f362444e8ce283d70604581874116122b5c33f824b0dfe0af40f585270a7e15144648ac71d3b0c2c3dd88bf11e226646ff8f95026e524a464cae516061d0433f8a8514aa17cc5338ac7293e25ec4a28ba30e5b157435ac0d90e5907ae125818115ae16ec37f8729047e04e43f881eb2a690d164648208857b0f7c9ca41eb83022b1c12586b5030216ec37f8ad70e5208fc09c861915ca187c1858b030e822c243b7867f04961fc425c81eb057a2bc41478529132e26946c395171f290af67948f27068a399a0f5cb610ede1fc46ad869b1d6e20f4a2d81f303d6202440685f1057a12a41768f950f5639a65c789a082732c0c3a08b090ede19fc5428a55143e2c3c67b83b71cd227544eb94c91d12) (ReplayFast.packedGroup 6 0x3f2c8434f0994b6205c0c183d694b7137c3b447e395ba2a5c31c92b11b591f763ee88f70fba296c09e880916c217cc1cf87ed02721f8c2a28f09042240fe2d5859d207e166a3f1d3b30ee24a943f193b3254a421c18589b704261b1c33e8fcaa7672ba47f98ada8fbb04e43ee91ef86de32fa3eec39f22e60e7c2f9813906da1f942d591ef159a2b3c56d87dd157547be8438ff30ee247bc952cabf15264c1c31c92b0a3df40648b8c30b1f970f947508fcb21553fce57a8a2714ba2a3455293d915953c262a286c70d2616ac2ce859b08f2538a52dc39f027a1fb409c8ff90fc21f7c1b68a5b10223c2440a87c70a9a151415d8ef707ae060c7d38441011e02441ff810706a626dc10e8ad5159e2aa431c870910f1296e2f985ab14b532261f28dbc901f09f4500439f827a20fc3f688391a820ff45c681390fc24cac1b68ff9073e0f7c644850b0942111c8f78f6503024fb41d7880f0be6339c33e90ab1fe62b349fa8abb152a34c49528f7e9fe720fc3f083550fda20e41ef917127662a4c55386bb1fe624529d9c529061647d435f8a90a3df350428887ed23de187c9d951719a8220fc3f68839191214441ef876d25522af454b91211eca06049f68913101e240c6738dff0f8645c2855d0ab157d542e19894f5a93e23d2a77d49f11ea348a5fcc8a702951cbe5fc8ae6827b1cbc2a2813d027216ac3ef859d0b3611e423a88410fe2538e12588831cda12ec13094de9f832ba45658b1315b63f0455254df89be1b126c7c5351b1d3ece31c8fb2a8db139c36254198c722ef27a1d2891f05212606b880111f2310483b83368faf1d0c7a1472f8e5e2b645648ae715e62a2452c8a23027221243f287d727b30ec418585290396035c1ac82271a4642b41f183e111ea23f463e8ccb12ea244c77c841b167a0bf483a47d78b6e2a8a397c7d7027a23dc39748d391be26b23ebc8d3027a1f5c56694d1159e2b6c55d86391c1a23dc54a47d791a604e44db87d724df16dc1b887e48faf421c30486870fad421e56e8ae9157a3b7e54b83e51c7f448c8158ca091a7234c56694d1027a2aec47b94291529234e3f8813d076e38fc47b88d30f86149c3f88139186a27544009087088e1b2436282b90ed6137c27593d928323b7a843d2ad2741234e1db926f186a25bc4ea89d7100226644699087140628e45498abf1bb6072c6f586871d1209f413c867b0cea035431d8cbca10f0c2c3438a7e9c7f0edc5208a7114161fc409e8abd061651b4625836f06da2a5ca629087122a244c29388f911d230ac97486890d162d5471f546d8fe216dc54b90870a4e465e55e83b727f230d48c2d49f139d421e55e835903960c2c1db8a4114164fe49378c350e861dbc744827d04f2244c4b789d7127a135c4cc80d311a632f433d507783ee421a50cca1913a93e2e1b8915c9c07119c28d849c9b27406448e44f595c22af45218aaa827b13d4573813d17f32b24424cad920ee1fa61d8830b06aa072c06b833118fa0db44898d93156d04f627a813d02721f942db8aa315b22b241d8830b15ce1fc409c822701ae072c1ac83df066220f447e8c7d18ee244c6718119083603ac02482ed05fe0d341a88ab70f8a1f1c7018319045e369493c879689eb13d4424813d0fe204e43f485451b4a36d442487e90b5627b699584a690930d5456a8b01158a1cbc521837115651fa63f483550c1221245698aed15860edc1858bf913d921263f4836f0cfe18244248a0315762afc5238701076e27544ec826512fe34d44ba844f089a31741b68f8a909318241e387ff13aa20049648a95061629fa3f4cae106da465a27ac13917ea13d2397cad515c62b147e08a9e89eb04e427a8ad515c62b141858849197e2a7a27ac1390e5e13d43db867f2a3a212465f8a9c89eb04e439786091cbe27644ba89d51c3a33344008d3509ea1ee43f48ad3157631746e2c3290ab91fa63dc8609076e0c2c18883131586280c51c8a69157e1f9438085b7255a09945e08a93089a072c42586750c762cf2397cacd141629c45208ae115ba2af41db867f0e022d1c185826513aa27644ed8cbf1a6a23e4474897510c62a5c62e85330a6a0d647bf837f0396081c0ff884b09ae32f487b867889eb182472f89d511d214a455f8cbf14fd04f609e84f51b8a1cba27ac36d230904f609c88410fd204f42d5872e827b04e442087e9027a2b645738b05162651b48aa8ac90cfe089c27a85af154504f609c88410fd216ac09c813c9f973f2c4f144f596262bcc9f084f4827b330409e8ae9160e2bd456587530cfe53261858380827b32fca5b89870c1243145768a9d27be04f2a5bd4ef15c137161aa8a3721723712397ca370e5d524e7df900b13c151d61858e5f076e3a644ea8d3511f21ab42ab83349bb31c146ec54639402160a3ebc7d716262a945658fc1861621223ebc7d706163f023ebcabf0fae2b22a2dc36d136d50a672f8c8525913f0653f8af327c238345514a7f9cbe2754474852914fd371656a8b0b161a521454f8dc528c5296e4db8fa714b61f8e5678acd0fbb2a5431c8e0c8faf18e47e0472f95aa2c2c58693b11f8104e609c87e30fda1f7429f872f0c321f5c2ba90fb0ae54fb63f6883f03023d9441c8d411e1220442a58c37169632240c193ec8fbb04e439087dca1572b3c56e822715311f7609c87270fb9)) (q (ReplayFast.packedGroup 6 0xd646918c7d1822244ca6054ef8a5220fc1858c1129de14a41858a3113f6439c548911f057e1c2417f876f293e1afc4d088f507c61ec43338cbca9eb20fca7a90ab07be20dc3b6950998224fcaa7ac83f182253d45268a1714fa4f6454e54f58a5253d49e1529d94462a245798a5927b22a8a65cc62d253a2ba41f28fbf210e27a44318d8d0b6e0dbc65c8aaaa53b29fc573862d0fda4a74a5fc83f196d51d600c89a8a53b20fc1d88a970396304455594c50e12245c48c8eb312ea19d42f988110e7e4a729e1c3b10616348c4e98a9094ff18b43fc8a7f159e2b34a68911f078e383454a88f714da28f47228ad30ffe1c044ea8d351002465e863856294ff18b48cb8a7f11ee0c2c3fc8e7d0a5214bc53a8a21297e29145768d0f13b21d4ca3a93c312ea54228cbc62d232d545e2728524a32f29045058add076e465c61a89d513ae27644ed87430ede34d447c899912ea218c7ca8e8904fe09f413c8d8f12420294a8b8db311ee2b82a8bca4114162a5c1ac81cb06fe135c65e867894ff0c2c3fc8e7d0a52288453f55138a6611ac5c55511933222faa86c9e31d4153ae69f887316aa23140688331066a0d5c10554e387c637faa65c0d90c161572a59cfdf10e22d6483a949b81b21572438c757040e2e8a1cfc13d073e2b5a3c4c78910e1520e40d94eaa8f3013ca3c4f778e823dda0b1c01d02c5499e00e9266a16f0c7485b545b8c32516aa05c65328152eae1fd8baa855b06e41564d1d8fea3472a31c7f516d54cd63c893348da314ac36840b7861e02da9b7c31926dd476618c91d89a0300f46804d4586b23512035cc4900d53f8e04c8fe2945300b4514530986d2546a833c35920cd29be01f8a6e9d8b01047624163a612058a9e7c7ef279d499e18c9266a69718649a542658e0209921d1c701074542de3e290b6a7ab02349ea545ba9364f028b1c01b22c52eae3c88baa9fcf1a647f34b258fe62c92156c08d055929de32c8a76a8af1c0c967511f8c16447a111c68b04452d7e00d950c8baf175c5af4b41a86a2d02a08c705282143ee2b890faa873152ca655425863650929abc47926ad1e1634387849d3f17d474f493d861624f2942c35b250902de29780b6800f1fb40034f2f84763cba201c7c308052df63f78b7ca8471fc4a1c5419a8ae34aa981c5432605375e34c8dd6a7db14f486a45918d22164296fc4eb25bd472634a91c8a47714fc91d52d78fda4b5a7cfc7ef1f3d3d8e11d8f628d631a5435853c18c32520a0c0c7ed03014ede26293c0863f1fd418f53b38f8652ca840c7ed2101487e262921ea1e7165c87940038576000a990cb591a7e2cf41118b549cfb0c2c30492131cf94ac68b78452a48319b420c521b85360a8c6ae866d0f6547be1f181c324e514b659189bf18fa0d6c4e4886309ae271c4ba89c516e20c2c38383b116e603444de8a4514ea283c5c4949f1cae2d5c29685552522212c4968b3d0852147c33851338132026c20d43d799fe272443189c516e226fc1ad83b1148229c45058ae327f2395c5ab846d2a850e7e1eb839ea15b036430590aca17b25f411583fb26753f8e0e1866d28c53a7631d8e9b838619d2111c77b04461b725c4c77b246a1b72464c77916790f5e09e8ae5158e2bc42948b090d0e527c4a283d7225e23221ebc5bb027a3fb45638b8906ae2ad41aa830b15ca2c24343828f132e24141d88af10a521fb41eb873f186e3e5430f84a91d3a179c1ef82bd12fa1aca1ebc7ed1d36083c1098b61102e3bdc1eb8183088250d460e48c98a522c24343949f128a25ec5428a55143e2c6c58187dd0012431c2f988c8971304f45728af10a522b1c1858b090d0e22fc5b8949f11ea25ec1478997122a24143b783b10b763fb45428a1f0fda135c1989085129a03440fb87dd1d361cfc61b8f950e6a187c254827304fa09fc74e85e714020af43e187c70dca2e243594e9b827a04e436686c7088e1f0c58b85f30bd63a6c7c847dd96122a1452a8b1b16061d042b1439f827a3f8c09e839f217a1f745648b21076e490461a50bd95ce2af41db8fcb9f9630d21cfcae5073e2b1a3c6c3e70f1a209a7f6ca1f14aa2c245728af1158e2c44a67852906160ec41f28fbf13c627844f38ccd11d2240c4ba8ca70d121a2c67990b3016243747ff4fe395ae2b64a688d3d15753f2e6168cfe901f484c72f47dd86160e7c1ad913316164edc579439f86162c245788b0f0a52286490d413d827a04e48f7433d87ca3a847f68dfe827b1f7409e8fcb073e151460e90bd017e0984733833d1f0d0e7e09c92b1073e2b3456793f5152a2aec31c8dad0396035c1ac89e313ce200444f8ccd12ea310408c85830cf2111c02492ba873f4ac41cf83e521550e7e09e92b1073e421c7e587dd0fda04e4407867d225226dc1b69321183a179c3e48317288e1b149498b410ec2054425d8107091608bc1a883df284627a4431868727fd203e3b88fe307ca508c4f089e910c6278c9ff945b0a5233346c587ed10fa33344008529136e23a48058c4926420c441898a690bce18e42548583101e1cf27f1c529153e2a4c31c86871fc54ac61cf93b29f971f7409e87ed1f96151460e85e71e1201bc71490bc9f970e7c09e90190fba1fb48b993b30ee20db49908c1d0bce38e4784806f1c52057c0d8834d06123f2c952cad5159e4fd4a0c4fcba766) (q (ReplayFast.packedGroup 6 0x47ac36e898918f60bdc14080090ac51ade65b86b69fff1dbc3d44ff3907e3042730c2f70f5537a601f803b007a481235bce9d0e0237a44a2894b174a2da41d193db196221c473081cb0d6e19ea730c70114c21dbc60087a89bd31c046248d3314c228c43b787ab0f520bf417b8c00928f20fc69a8801113e23e46668c491bd22944540917f156635144a34de98a52312441f90fd0c5230445328d45202101f641f807d15c51ade0e58e9d0cea32f431683c50d6e20e26bdc7f5102237a4409407d8ede30449544035806a2afc55e8ac315922b143808609140628e45348e5f1bb64b741e0403580fa00d45798b0b15ce288c52c8a8922aa3984582432b9a4a33646d3407d8f9602c41ba85bb00fa2bcc5858ae7144629645448b050a5219fc380942b06561dbc4cb89a520e232ce3d587a905fa0bdc28f8c010c76447c76d887700c211ac473893b09661cdc14091eb00121b7465985629803147c3b787010cfe14a459e8cbd11c6247c06c911f299630049db89450e6e2e948f58b568657387447c889f100234d45828b0b0e0219fc5448a59144642bc8bf8e57088e2adc6a284670e4e2a8c2db91bc80fb16ec7ff832b15da4fbc29483c70e861d7c59a89d51af6177c4eb89d9133225d474e8ccd160229f450b9019201e23a403e8637061a3fca195cfff065628dc1e38753100a27544008df10b6e0dbc3f286ff0e4e479c559432b8ea60cac4ea8b4486571d4c69a862910024b241958aad153239562db8e548657182466688011a6a14a42ae94cb218e43f419549ef8e0219fc36e89ef1ce93fce2c180a9140139d6380867f0db641c423584509cc314a433f8b1327c21c0488f8edb08d61cb2681c67f0a521c0476d846d12e226944f190cd0f1a27e443d8d031a7d1cb6380867f103e278c69a880123aa23a44388fdf242100d6420872d2756182401a8b0127be43147308d24806b182473a8aef276238346928753153e27543f380349ceb3fcca76472d961a2ba452e8a8d112e2c1c30483c70ea61c0440289d51a6a200473a872d18b9403e3a18b9d1f290cae1e387530e02497c62e856313b60cac43191329fff1f2c0588ae315c21c043a98b4713aa38748f38aab06da27dc10e8b5699170c541a68c8b06a53fce31c86090a5234944ea89cf13b2200466691d517ce25d444290c70f1a19c47f186749fdb1fd4046815b0bd617c426e8f7d08ca0eac8f284ba99e353b45764b17a96e2ba20cdc60917ee30ac67892ac8163066c0588ac694771c2455b419b81622b1434380b1158a02c455d80b103362afc58b89b7162e04f43308ef506da25f4294862d15960f94a3989e313ce33344ba8ff30e4e329c2c18a9301d6119c0e58351069a19e410e87c50632146c9278a3b243a115c250825b0d912dde4f18ccd194d2c5e09e8b17157e14a431686550cae20fc5018a691bb623b465b8aa715261c2417f8edb08da11ac5bb8f65075e270c48a8ccd1c3a3c2c5ab80ef01da27d25bbca3914d22b0c38087410ede14a476d8de708d626944d58d3511d225d46be86a9062642cc0494b1795922afc09e862d14ff18242948c3f13aa27644008ccd11d225d462492ad1bd643f482f8313062242cc33a8b550396222406d48ed8e4e30441b687e5106253642db822f06a20d2c18c8106873f072c878419b957a02c60588b090d0e02c456b819b0d3a0e7c2dd8fed1d961fc43168ae515e22c2456b8529061623ac4768f0b01d62e2c23689af11ea0a3c4cb89712a262a1450f8a5527b22a8488f82bf1cfa2c3c3b78b1714fe20c465f8ab50e122dda65fc36b26ed2c5e52a8a8515e22c5c3388e9d0a4248e253fc3b1061617cc30388110e7e1cd413c827f29d5066e0588ae515ae0e7c2dd8fed0c5a3b2c15f8b0316362b5c1d8830b15e214a45848a55150a287c14788eb135e2e2c4828c0311da25ec2368f0b29662cf41f1819b19e5251e3f38a9e87ff348c55241e19a462a72058c39f0c5a16ec1ff87b50f6e1a1c5288ae314362bbc56a8947076229fc58694851f7e447c4f189e1199a240c6538583071a0e2c21590dd016207847ff4a7f95aa2a0450d8ae314a220fc9ec8a9f0d0242d458049478d0e2bbc571862d1616251c56a8a1b0f6a34944ea8eb114fe2004666920f0b0532e622980ed202529fe3da86091cbe2cd475889d5005a20046668a6f0b050ffe1cf83ff15de2b8c2948ad50c5a29fca498b0c94ff2bbc56a8ae30a522a0450d8a511cfa2c2c41f93d9153e42d45408ad5143629449ec8a9f0a5239f4585883f16020c2c77087e715651cbe6998aa48a1f005c00d947487ff0e7c53f872f07fe143c1b7915d1fe6403a287d4bf15b10ffe566862d159e447c53f8ad90fda29b450393f5147a2a5467c85f30c0e32e456d877707fe2aa438482ff1db611ac952830d061e4f4c427874710e50ffe56d866106da53e494e922907fe143c2f7802f197d4a760dc81b7197f0d3418492a499732b349fa862d152a33e42f987ed107e204440a873f075e3044554870905fe48f470b89c28e5f0e7c65c872f136e3fcc65f5171a52253aa7f9c5b7009e1c9c7da8665036e06b479d4cbf9fe61ddc8b8472f873e29fc94e8cbf0e5e439641f90b48e5f1cbc8ae4cbfa97e0dbc8728cbea53b0e7c53f86570caa1fc465c830b0c5a4a7441f94f51eca0ebca778a990396) (ReplayFast.packedGroup 6 0x1e9c47b8a968f4f0d640e586790f4e106c20c83c3078a1f8e1f4950280fb00d43e580b115c623e40358ae900fa1fe470e8abd0b7625a4555835705fe087c47b863914e2282c54b81cb12220f0c4fc83c50fc527e62908eb5221d2446974841b12222f9c80689f90f1a28024b4c0350f9602c4571806b15d201f455e88f7152e0d6411f87f91c3a23e444f8a410b7625a43a387450fc60f146b480d325d203ac19b8f831aa3354412247e394e2282c3f14969952e072c1ac872111f2227c4b483c501a6377419b811905da07dc0248d5892d31fe431c8a71141616ec54b81cb1bd225a41e187e292d318e454b81cb1bd20d646ee82fd12d137a6290910f134e1ea24b4ca71141616ec3f1c06112d218543f1407d95d22af457383c722b2369a035cabd148229c450583750b7632cc5738f3500d618dc31d807d0e122aac7c58a9706b2072c0a787a71bd2183c3068e949bd33f0c3af414f878e106c489891718563acc3af86690f5d01f631d8637078e23e45208a71141601f454b8f8b15560d5c17f8de71bba268c3358c2b0ebd01f603e83c706b2072c8e18ddd05ee3a5459e860f1ec2034c62f89db029e05f26eec7ab1c2e106a035ccb315ce0f1c035870915563e2c54b83590396177c4ec89db12ea218c9a086789a073a3c1b694f88b2b148430686711cb21d7a035ccb31e6a2b9c035929f155501ae6598ae7078e340c03581c90c1e19d42ca896e9a070bf43ad8f1e996720fc0c0cf6503024c52035c06b17b71d6403e4a3f86e2312a03ec5210c1a1ea478d875e80d708fc44f8a7114162d64434804d062a0fd447b836d152e0d341ac81cb1f7900d63e580b1006a01ac5348a3914062b1455f8abd1586547456587010a52434c31c8edb00fa25c48598d0280fb14a43808a0314d2333470e8ca7115203ac10e8315048a0d3c5538a252822087c6c592a280d700d43e580b100fa01ac5838b01142e293453e8aed27be43145ed8ab1147e0a9617f870906ae447c29488f9199a38742c1821f08d6207c4f289e713d23acc4ba88630f621eac8668cb3054a378433383e7061e3f8a659cd3f16aa0c3c5de4bdb95da28fc576911f0a5229f45268a171602333465385830e4e03ac236831506da1f941a685b707be2a744138359039638346c589e90c0e3a544318418951703c442747a58c1610f60e3867483470874122419992e226943d882f7033218fc31e8b3d278a3a520ccc9e3134a25c4545867880d701ac577803515ea1ddc03e93f315ea06644f1843d0c7a08fc4d28971122a2bbc3bb8a4514ea2f6c0e4860b078a19ec72a8a9906b21e940d14bdb95ea18f431f8aef0e021ddc8388a4514ea283c74a8f2a887b2bbc62c8af483332bbc57a87770e02291453a8a0f1a6a236447c8e1d10e206645568357040a0bfc234821f21ea095c226935316b234fc4348b5500960c3c7124199847e1c9c9378a4514ea283c2b18a9880d701f401a8199087a2acc5868639223e2a045288a1b147e1c3c17f820506ae14a469a880111b223e4666846900d6095c2c180d101ae012c4338869072a4b9420f86aa9517209c20587b0887b2c3451f8727047e18e45408a51143614a46668563194e160c54f80eb08ce013c1b885b717a2007ca0441998e0219fc03e8529006a1f2c0588de903322f6c21e86390eee447c5458971149e340a5edcc4917fe32c2545c7011a6a23646588a8b14ca0d5c8824a8b9c3a22a410e8ccd194e03ac380867f0a5237a4545856315220c541b7834e95170d5c17f8a8a887b0dd42dd8a27151a2ae41ab82ff087a2a2e102867f0a521c046f48d351002236447c846900d652cc12b80d71bb9066603e80350f9602c41ba85bb033210f24a3cc7b17ee52ca0d1c3590e021ea43d5866905ee068a39bc3f328311cb667191951e1510f64f18dad0e0226943b7910b20e2265c33f85291bd2289c3a08cb2848b0c546f641999c3a19fc29487011bd21dbc36d8467033218e438082450136463a122ce1d0cfe1c0436d846b0a522004a658d35196237a439641998e0234d46588727047e19fc54685630e822a946d9804f0b6e2a2a03ec03515ba2b8c5058a7114822b8457487010c721ddc03e8aab1b720d5c17f81c50eae066448a89a513c61ec44fc878d197a07249c541998eee07143ab875505fe0d5c380867f1a6a236470e86ab033226c4a2f821f083e1144490892910f62d5403083e9061e0f1499641c5a3c618a203ec23f0eee18e4380867f0e8236b443c93d313c6279417b8d351c3a3acc35392d313dd00d601a87cb01621fd441f8d7b0e7e406403e8b010ede3fcc55887091bce269470e87370db901f601a87cb016220fc6bd90190e7e1fe41ba807d1bb629a45018ac5157a1c046088aa7277e0bfc4d289ad1a6a227c70e8863196e1aa46be843d256e2a4c1228243138607141e8407d806a1f2c058883f1af61cfc3fa85bb00f91cde10e831507ea32dc83f86b79ab644a203ec83f00fa54e4a8441a38396035c6c48675113a338c08c81a3267d158e400889f11f2351203ec07d203220fc1ba8947122a25c44cb89a50ac63fcc559835705fe1bcc3878b3917b61dd43b98521075e0f0c1e28815137217cc74e4563907e3fcc35b87011ffe147c290809d0a5237a4334860b0ede1bcc3d58edb13fe0bf4235806110ee24ec47384b30e6e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b146598b0b0bbe275440088f71be105063e580b1161a1dc45868141161628dc1954141961a18e488f8a8114a2286c294869d1b5a278c4f289e713d220046668eb312ea218c65390cd01d61d7c21a8e9502820afc1f388cb1b8625a68638e2d20be3cd2465c3150fea17cc4b1835511960d3c1a6932f07e63a3c34994190089258e2f9841308320ebc3378c87102d232e1aa8357069e08ac559443581de10d23afcef9039610d647b8a9e828314a42c18a8114a221fc44a892f0282157c82f8470873700c46fe8ee8821b1dbc0864261a22a2c4a090c3c516b101f67c5836d0e6e08bc18a834d12fa1fd403e802f04c24e8c08ad1f1051104363e580b1006a0484659810d13aa01ac46587cb016200d40908cb3022a04344ea89a5122a01ac1cd928114750e6e3e580b1250232cc55b88f70e422a8c1fa83150fea0bfc6f389c30e7e0ebc63280a302ba00bc15583530d8e0e6c21a4121821a278c090806b021a1d7c4f189d51b4e4a04589495f878e333a3afc115021a01ac01a87cb0ebe02c2428c73f12e224542f9866f102e0ebc428475f92e224543af8709157223dc4ff8a35152218e43d3475f934a24543fa87cb11ee1d7c31c8ab9154a1aec6f382ff13860c541ef873f075e0e9c1d28817005e0aac5b0839b06a51d7e4d2910b12e224543fa911f0ebe0d640e5872d1c1a19e4887803b17a603bc2f9851f1d2a1eac88c841a8ebf278c4af4115822a01ac08689d5006a1f2c058875f1966232e89f8ac88ebf045408689e30243316c5654115822a01ac08689d512e2245401a87cb016204847c58cb312c6232c659823f0d3a1d7c3168d330be60fd41b689f700fa34ac4be86930089232e65985df15451d7e4658aa30c121d7c3d08670824304344f18971122a01ac01a87cb016225a44af81cb06b2035c11f852912d625144a78ccb114a43f477c8ce3024204640758097009a219c43d82f708320f7c626496b9a6617cc11f869d0fea232c31686391a560c541b694f900fa2de4349896a919734cc3038c410a52532c62481cb06b2035c3968a4f007603b44c7811910da232c76c905e931f227444d8c7d1996417c229901512520c3493f806091970134436886710d20034235868911962d6437283c3246a08924b4c8f7006904563e580b1006a01ac08689a513aa278c47b81148e6f0c541a54115847e14a44fc895f01ae0d640e58737128a253c5d28ccb114a23fc7cb90fd022a338c08c80ed009a219c5aa868b061a1b740e98e248e6f257c0e5835901ae08fc34e873712ae256c5b888a51d25257e62d8aa48e6f25a4624823f0d3a257c06b8359039634cc62085f30c0e1cdc4c78c770232025c026886d10d2417c65cd0750cd20a7a39bc31506da01f433e86dd043a09141a5826107e21cda4afc95f1545258e4a788a512c527e66598e17131e31dc4b1d2811f8510966998c4101da37a2086cccd00d614a401a87cb016232e42128acb0c72329c2c180eb08ce1c840868709154e37ac18a836d18220914a7c807d069a2104117822b0d260fcc78d8962821b280c51c8a690d3a340c55388af1c3a087c17f8ccd0a5218e42c1846b08da329c46c880103960d8c0768d8b13f227d480a8255021a157a681c529199a18e4390858308ce329c0758e1d1bd6340a212cd510e1201ac65c8ccd113e200429480350d3a109455c86390b0611ac47b8eb501ae0d640e58d3318820464303886c884b00d447b84249bd70dc402785b71e7646fc25281cf08be023c292442580d635443848cb91c3a333444f8801006a1a743e580b11bd6257c06b8359039634cc6718c410232181c075886d08d610940d186e492bf2a94653831506da01f407594f9069a1a4c34a83f107e6257c78dd41902ba187c07480c69aa301ac65c80351aa21a7478d88f71d693e5e2358f969e57219c69f804b0402095a78dc529199a43f44008c491c3a227c06b8359039634cc6718c410232181c0768f1f1e5621b275ac8010a52333487e8c49154a29845488639054935463e580b1006a01ac65c88f7047e387444f88010d3a354406b835903963a4e6998c410232181c78f886d809a21b42294d519c3a33345528d51194d340e681807c9bd721046084cb9999a01ac01a87cb016232cc65c8deb0e122a9c7c5831507ea0db403e834d1f0a09847fa94629bd720046598ac9255a18246f58a031472387434e8f1f1d6a2a9c10f88af039603345aa8921202a4ac42908e93135532e63e580b1006a32cc44f806b1e3632e43848fe3156d32e634e8fff156e23dc70e821f14b2288c44f880115463f64a4a8ce30c0e3c7c65c4fff913e3f8e7c58fc39546338c075831507ea0db41a64f1b806a3c6c0354f35861a405278dc7cb016220049648f1b0e123cd47dec8f715213cd67c58cb3199a0c541fa836d00fa0d3407582611e1618b4a314f1b900218248638529199a43f495692c9110a1a7478d8bdb11ee387478f8a911e57087c80a4f1f88d6109436d4f1b8f9602c475acf8b1c3a385e1b689f700fa08748964de98c0e40526acce091525354603e80eb1a0719f46a849698c124b241958aa49223195c1fc883880d700d43e580b100d627544f18abd1b5a2ba465985df15cd01ae571876f00d501f63fa8d0280d71f2c058803515c601ac03e8ae91b5a27a443189e712ea18e455e8a411416) (ReplayFast.packedGroup 6 0x1a647f6861d27d614944d9804725b53fb601186990d2e1f0c3fa8d2b0bce516402384d925b5086e3fa8fed223204f43fa80231a561c6c86287c70a964eec11b879905064ecc1d283d3043508de3fa86f7046e07b48d992fca31f14944d98047008212828acc7f51a56179ca2c8047008244b626c84a0a2333e0401150c58fea1f242f38c1d218a42da7c0c36d1f01431621d815b08bf1be454186f4827b008c34886af00461c54348845f28c604f463882391e4504f6011845f108242d4a3187150d2204f48db808d0f31117e01187150d221fd4862808f012231c488a847b2306142c88c90f125b634ac22f8f23262a3cfa88cc691189a08b4a1b51158a22143437a50f18fea3fb67f68b60a18b008c38a869121122d84074856d08ae42dc98650898fea41fc0aa8c3725821b1283fc5e90882136ca6f50138a2237a42f8815d1f8649e2808c3f907ee0e6a6b6c36d1ad91b9e3738aa2998b1fd4662500f8d0e1cd27ffc7091bcd3fd63b78709253d36ce5858b051592071455b4bff8cfe2ffc6d94fed8ada3a3a7f1c6930d2a02227e1c6930d2a022a7c2ceeb1e453cd60358a209e472d0422b808a998b0c746624f1ba896411a68ec27305d50ae61a9802f0759086615c8218992f1fd41418c970bd50a0e695828705063474044413d8fea518c09e810728713ba65698ad515b6261c56c4ed981d21b1426f807499e333c457746e7953e261c54e413d9bd20c5474786930dcd03a636482b90d89008e011854501d219443f8813d0b5651bc2ce847908ea388441f8db51db237f41fb8f2928c62a0c707831b1bd236947744277a85609da774c5ab12d632ec4fb80510fb2422276ccd7f16dd3ad60478fec9d272b1456593b9159138de50b8a4d14fa2d6a712c4eb0ed5383e02380430b4525ae07f836f12d640ea6f5c7c506a537a634a8e0e85c30b841d54dcb8c1250a2644caa319c62b2251dc0d70231138625284a309c214923d2c8c1041503a6074813d0c5a008c6e585ab1bd20afc6f58fa70f4a0d5462591728f4b1e945718a97157a2b340e583b119111e963b88a3b11b627944f389e91d6625d443189b7140e28f45548a950e120bfc6f386bb03961e943d88de11be30fa465e4deb8b56151407f836f229237ac24a859e9bd703fc1b792672811372e0118c398b5632ea607c031267528eea428a9f158a089c56a40e9804616ac074498f86da3c8a4a1c5f11b9617aa074c0e910821e4c01183151872050417a898f181e18b43278a3b1c6e50ac3b88e251286352e56486f3156d303e18a87f50a8a4fdc2ce903f08f204146c18019050e08d41d28deb05d50bd61b68c0e81d31fd4011854501d252342d582f48e6f286c5288a81153e351456242f59a9603a43c980230a8a0c549618cbb1be237a41f882f50b321cdc71bcb0d160e2ae43b78d7b8de62b2a39bc0231bd2193c31680510a8a4b0c39b8bd10fb235eca8b849f09d24b1217ac2f503e20d4a5e8c4a308722f42712cb0115862ac454e8c590e12278c9ee889f043a2824671473787e21f9439b86ff043a4f743b88879158a1bcc5594e178e7e202c9a64df18a8a4b0c18a87f527ee10fc77e81f103e611e46c18d63074a37ae15983069bd3193c3298019281535b618a83f11ad9352e011898f217203fc1b786531a95340e5598cf58e823c42276c81709da4c52074c0e90b56008a074ccf50d2a1a4c3e287f50046151477e815d1a06193c32980171aa205743fa8545131e040c1f880c7074e062c0744d5186da3e12646cc8d19c5340e2a2859b0b3a220c28685f099eb2c5c0114cb38d8a205c22c9314989b187c5b08c3704261b1a58bc545258528ee1f883f322c528de16e826e94430aec1ee49f981fe33d24c7c315217203fc1b7903b0c9e360c90c496b80c60d3a488c3df24a9232e4008d328ebf1fd44884435814a1ab2195d05b138509de5808ab1160a1c24a7241a387ea25f20a0cb1715c501f632b92cc80d701c4037876a806b1b2c0bf86c680471f2c058803500d62b7455f802319662bcc03e85de804701ac55f803500462bcc56e8a211a4a01f64ea880125920432011c06b006a1f2c0588aef0ede2bd455f802300fa0bdc1f38bb913d2218c47b8a9906b238da03ecadd028218f431f8a4514ea21fc44a807d1002227c86380f519c6043203ec63f148a283c48a89a513c62ee41ef807d155a0d5c38482ff0f561ec43a3866d197a0f14a60414198b2279c4ba86750396043647b8a9880472bd45778add148a29d450787cb01621fd42dd85f30c0e182c08681410c7e18f4334866b1d2a008c59e83e7177227944f48eb310c61ebc88c8416804717cc3168d2b0cd619a44008687148a29d450785bb123e41d414883c30e8e34743d78023134626b40e8887d10c642fc7ca841b11d24edc191855e8283283c53a8a4515ba043470e889f0c16181c62c8141034627944f48e9504ee3acc43183e712c60d5c1ac8aad1f162a620d1c3e918b227a443189e712ea291450788f715321e9c67186bb1b3e03ac0d18aac84ef31644f0887d021a3874343860b0c0e2cf443f8e95123e41d4467874727a63e5439a87090966109c13b82250dc9050662c89e712ea147c47b8d53153104363058607134a278c62c8bb90c7e18f433483e7167a3a5483a87470f5d01ae08687cb016200d40358ac50282)) (q (ReplayFast.packedGroup 6 0x175c8a5424b849612ec4a180711c51001e3ec817f000e1d926d9c2310df535960e4841498630c742eb4c0f83962a72543c43b163120160e48cbc8ebf0feca4744dd87f64c9a245c31727a10ae63f88ed3057220f41fe8e791b9a122c26e947085733b4c3f8878f0dda4db46e642178a7e1fc43af883f042e194485c85a71742040c08290d5207e4c8c1458dfd241e3ca4171942b0eda303c6189379014636cc2f98447075e09dc40289d513ae34d47598f8f0e02340a10bc2b9042d203e10283b106164cb21eccac515861c0492742b98b62312c39084612656027c7114217a64616c43af883f0a7e1fc4a15821706de0f642238455057243ec2ba85f3101e2c2c55b8b0515b2217c564480fa03209dc72f897f13aa1c0447c8d1085730fd474783150d3607cc0f882b88ba700bc1a942178ebe20fc3b2942b264616c429f87e502fe15cc92a86550cae20c42ea94d924be0f6410b8b0b0ede36ca1ecc7f10d6e16c429f9378842f50ac2d887e50dfe4c8c29f876502fe15cc2f9882913ae3acc91e89d51c3a23e469a8e01057e4be42bb901901be09dc10b83d929c2022466b85d3150e10741a587c506124f6c222880f08ce14d436d86e11bb64b4c3148d64a4bf0c542eb52558fe204e47218e8f13ee07c4950524faa3a25fc561523987f620f24aec67d0d0e44a44ae522386ae2a42908c7331f2a1db496c93fea41f0c5c5bc51e78caa195c00d4a3f8b6a28fa13bd41304ed456669a8c5c9e3b268c7ff4189802e006c0204187839a061c0c485749d1b1dbc78e4e5383fe363a6ddc70f12fd303e60780730a7e35fca008e79294a4de2607c53f1ca64be46dd4a37981e2a0c51b4e238a7e16c489a84612402185c40385250939039629f8579293a039422193989a23538456a475fa03614fc3f8875f1a2216c481487df0eca05fc9bc4d5ba1460ea2688c53f0c32205400390a30af11d7e3f8875f2251306e2d88c1a8ebf40a46ad448184660db45478f128883445421d845e84371cfc362942a80fb1fd4042821b011e195c1fc815b0ebe20fc03e831b08820e9a03ec15b07f2195c046808f0fea01f42a585eb08821194746421b810a1fd4011831507ea3444240801f02ba086c66283a70caa4c1441f8e229a230fd434c8f0f047249dc4fb86f70fb236c2240ceb5010a008c2408655096a0e6a11bc6990636006489b8791046d12d63c8808908ee2c6210dc0230fea02145b5801d0a9a057469580170be21e3c25a8d4104352dae1fb91a4890302143fa8023027a1f0c34b8691008e010404591591a2212842718524827b011409e8fed234a006a09ec78f09021bd2042c7f5004604f404286970d322dac0ad81b923c946f611d86fa9c470c7c7be8e2297a31a443e1847d0b562f442cf87e5024601425b5c0230e36008c09e8b6b0a2646f25b5c023010a1a4434c8697027a479c04885090a2e022ca0c8d1116d5479e8f380631d461bea8f3d1e725fa1bec044920585be33128f3cf9905c6331404451e5811a021c18e8114a37b11f43324e659cca207a85bc5130a2e1bd2042c13d0fea008c04290b706364f442f091bd011a06e43cc871b046d46f600c8287075a46ce38d8feca16f008c38d8085027a008c88c90b7011a19848c78fed198a4daa85bc0230fea021409e945302b606e423b90b7022b04541d642d985ba0b6437b518f85be0b8c37b4085804604f428b8084a29f022404387990e364bf26a5cd4b16093dee11c8c709d6b1c6c011472f95d21cbc57a49b38ee22c1a315c7f502ba26cc69544419efa110418fc0711ef5086e232862b0512063c18f413d827a1fd410d87c300461a6434b808b02ba17c4286851109b21a446958d110e362dae37d823325b5086e10d8023027a08e45b54b158bd20c6c3fa861d16c24c54451c2850755086e09e87f5286a3a3a09ec7f5114604f43e18b15043605744d9d275136504f609e8d8300461c6c451813d00463fb488c8eb521e3152c2a680449d6b056c3fa80231d6a17c421d90b69fdb117c0318b8d0ded228e011871b0046228c34886990d2e086c30e8d11231d3a8e17487989147008c09e8d831145383e3b887410d02325e3998bb71041228e64b88a30a964eea64bc54d063a4c32022c045008e1be25b5c71b18e12d0623d92da962b008c3e186970d321a4464b44dd8a2214346eb421b80461f0c34b86991fda1c748ac413d8fea008c09e821b0a8a2dac58a94631b4a2d0426e8b5186364f4226ec46527764dac22284dd0c562d448a78288962f006c00c8e0e962b008c10d8b6b0a8a2c5c2428b14962f18742a28b1713662d025b5c7f50a8a34ac7478b418d2e1a64707421b8fea008c10d8b410f8a1a5c34c808b02ba2dac69591f116c12d0610d8091011e04f43fa80230e3611ec041850b1d4643c4a318b4100422e5468892da968350d46d28b40a1e343c4751c21b004611ec3fa8d2b232a42dc751808aa32b0244047854b0916179a751c2391bae3c3c1a585111d450d763798b06843704f43fa80230436518c1ae87c30d2e1a6464bcda51b6a011c020922286bb086ca3187f500460d7438d911908ee42dc9dd87c9046e176c932879886bb086ca3187f500461c6c88c8477216e4eec3e482370f324ecc64b828302aa0d741d251198df21bd41738798a18b4d84a50421b827a008c88c821b0d2e) (ReplayFast.packedGroup 6 0x7dc246826a976728747f0845d08aa111c0f789ed16062b1c3a086810ca22bc452a8a1f0fe216ec8888bb315ae0c2c6188b1b16121a9c8eb876f1b3a25ec63d85350a6611b45c789a31f2a403c8389095096530c60f789ed143a111c22a845d1fc21fc48888bb3026e3b2c67090d507be30c2670c1ef1d961e44a2d8489093246f25d9cb030cae19543f892af02aa25dc03a9137075e4c5415b8b0f24a62c6c6d74a1d83de27b45818ac70d023b2c32885510fe228742f98619161e34a44ea89d7139e34d470e8eb317662b5c9978f1e98631e4494e4bb38baa07bc765853f07ee33ac2eb8c310eda1e443e2844516362ecc5844a1d83de27b45818ac70e821a0476586510aa2287456b8ce1161e51544ea89d7139e34d470e8eb322fe2ad478f879126593c7e1de8b030e821a045788a55143e2c6c5848daf0d521dbc8b78f1f08a2394c490532d83de3b2c99d871f04621bdc3e2923701724a961fd835299c307bc56b830b0c5a14fc3f8945b248e16cc064949d154212a41d8835903960cc447d88fd18fa26644ba89130e6619e43cf841a943b07bc4f68b030e823b2c3f883f7143a2c3c67092a505c6356a952c1ef1d960fdc94fc8451b6133863408cc5255e0c740ae827309520e9c39d83af1332522a50ec1ef1d960fdc29f87f12782491c9a585b30bde2df452d88172146331418e80b9270927b632b865503de15443f885bb143a1db4416929f19c22d743868d9913da4f9c28f927f814a2e6c90f4ce183de28743c887f1105a20cc3b6865124fe4a92618c5d925f21fc46708c30a4ff4a7c31685510b76497c93f52a5943a0b8c3c887f1105a4a7c419876d0ca218b40f785510b764a94662927ea54b07bc50e879116361fc4416929f10661db432b86550ca218b42a885bb265a111c22a9111011249fc18d9137075e4a944df8f9d27c54a9663d8c2b27e2177c952532d943a1e443f8882d253e1db4328862d03de15442dd932d24ff2c6c80c92dd0f9a4fa44df89c509a230ac5b8927f0db6107c2288921126a4d849bbc4f9243d4d8643e942b0e654cb650e82e30fe220cc6adc53f0ae648dc2d991071ab54a7e30c8811102a4a7c15d8768943b195c32a8a1d0be618649969360a6db386c551536196ba473c60b532d943a18640f787f126594b7658d942b0f9a26fc61587fb15b22b2418592dc9c034adc7454ceb83de1fc41fb8e01106d287632b86550ca218b429f85510fe233ac50e91e7002e00649a3922916ba243c01b87410e1a1a043e689bf137a271c63d887d199625d4353844720be4d042288921125648dca4e84a90e761ccc7ca827f0ee6363c23885829ca71a04729949ea69b10ec7cd534189a2132c338533b8e3e08c425a86990ded39ee73d8ad8a6071a0458252dda0321f344df891d15e64b7429a8521267549fe93f8b0a943b33ac3f88a1d26064d0488880c326994d4e33e87c8a69b194401781ef07f60d349ea8372a68307bc00f801d0caa14fc3f89237293a02f425d84df1f264cbc6df533f8e1a2b0a99dc7cd27d226fc4e3802d185624744ba8423149e114449089252676397c61a860f10e60efc1e68abaa6774f3452c8b0526fa2b22997c84509b93e4e3f894a8943b33ac32b81ef0a7e1fc4997844708aa43ec88880890aea3e4c50e84891e1a3f9c40b901916364fa2997c1ef0fe248dc664818b1e1a205c996c3fb25394836394920ca60b01c422e8cc899d7195c32a8ceb07354bee3b78b00a5bb2c2c582876f1b314b6642292e0a59b01b495bc6970d320222952cc35159133ae0f78ceb07ee1fc494ec845106d332629f8573199248da675d2a507ee1fc440b931507a60f5422e8ceb253a491c00e831d198a525c9c252a58eca3c341fb86570caa1fc494e929f09764c54957913701114a7e29f845d09be4d2c2f7529d803e1154675934b16f949fe5628ad528822c02881c53f0bd6441c91b4ca986a6087465450b9958e33cc8818f7e995f42e46578cfe84231a5410886c6a4f330dc03a8817056e1b1a93acda316eb2dd497d5137863600641439137074949be1fd8cbea3033c348c04f9f9f3e2052734ce690f51499e5828ac90b7e2ada932c691222a39b4362806b1db149563868b04a49f1a5c34c8086a47b3f1c5b946bd8d7a05fa8a5c79119bd28ae4858b04905331f4615882914562c126ccc7411b321f3286ad43d161d42e66ff8ad89f1f195432b806698630fdc61880889c530c6c2b74e018c3221124f6cb5d117a305c6048b9289172c0c3a48b0e842f081456341ef842e277c38d87f103de122c3c792ff067e20f2245c1ef042e14fc38d89df0fe227b422a89430916056499a8016891716c429f871b0916388a0f7c2170a7e16c438d87df107e38044ef87f10caa195c41692fd13da115471480890d324f440f786f69c5316c429f871b13be3edc4f690fb0aea17cc223862d06aa44a4991836f0cfa50ac7148ab7160a2b645648bf193a62fc48bf4e299cbe27544ed8d3510c638a41db8f8f05fe106c6dd8c0e9f1f2a445538ed3839638f2714cad328861ab24f6c5b10a7e15cc30b852513d938062d882170e3614fc3f88b511c0238a43c78e429c5314fc3158e239c461154020804709c1388e29f85730c2e3b142928477093938063f8853f042e2d442d8871b0fbe195432b8831105a4bf425a831d02ba))) (q (q (ReplayFast.packedGroup 6 0x32b42f8461b8512028a30bc231009e09aa24cc3fb093108d61fd8235062e0d4a24cc0bb1b2910b613482d705d50af6534910514c90ae654e8ab1179a270a0f7cd611529057e5ba87cc82b31fc489440bd8e4a30ea05dc3fb26fd02e605e80b903de14fc3f880bb088e118422a815916062b1c340874102be51544ea8d350d4e37dc8bf8b1b2296337c032878f117a092ca32938d06a5057e0f780bd02b22b5c56387f1017643ec05c853f0c3230742f38d2f026e529455083b1057a42e20acc0bb08c202f405c81ef0a7e1fc40af815919be1adc6bf94a51cf1056615c861b02be02ec22e8455017a02e40f7853f0fe2452c66f878f1b9a250c125946502b23c3c7d242b982be02ec05c81ef0a7e1fc42f394a519bd057e05d8461017a1fc405c853f0c3230742f38e6d1e12023c037815f1c7202ec3f8853f017218642f394a5017a43ec8b084990912307409b8d2f08c2111c0f786fb1f220f7c1198fc70fa2506c4df89c91206218c6ff9309154d02ee05e80b903de14fc3f882b9170217cc30d92f90c2e186419a813901d219f434a86931f4a029c5cd8b09143e29545428ac7161e2b5ca2a876f0e860c2c1de89d513ae27647448e1d133225d413e827f0e6612a42f88137017650f42bb85a515e2436474c8a01085a395c37288550e1248ca5cdc0b90fe20ae45c0861725f202f419a813901d21a5430d853f0d263e940f786190be6337c9858137296a0f7c5cd8e5f13aa31bc96a4b9b995e2b2219ac7170d2203a215cc0bd03de15442dd8c050be61864a1582b916062b1c5878ad728aa0ef44eb899917362c6c584876f1f2a3a342788334973707bc15c8c050c3202e43f8914b0bbb337c3c788bd07fa52d215cc1ef180a18642f980bd017214fc2a887f10b760ae409c8c4509b21774656849d0b4a2ecc5cd4cad8a1a10ec4a14c4585721fc435b8c4497372c6c80c92dd0f9a4fa44df9361276e2e6c0524c458fe214fc05e80b903de0ae460286191cf235fc66f42b981721fc429f8c450be207bc60286190c2e32b415c930b19bd32b601084bb169614347f342b981721fc429f8c450be2136425480bd180a18640f786170c3617cca3884b90d2e11dc3e48cdf18261db466489bf19c215dc65693791c46049c15c4ce18b661f340288dd0999350ac615887d0ff628aa622c7f103de301430c80b9229631140ac80170f1e337a622cc050bba02e405e853f0fe239e492787c91d164e32602c0b90fe22e025d9c76d19bd2e4e6bf81b110792e4603884b7010e057a5c0c53f2a02440a50ec3f729210a0e3f88283251527b63b783a305021ce23b2c6cb0dfe07dc248cc050f9d0cd63408e5f12fe275c4cc927f17250c063f883f902b647c205ec0bd0c3202e40f782638fe2090e1fa94b4838f09cc39c40e58e662e4461a40bd8a7e1fc405c85eb02aa179c6958cc9294a390a05cc1ef092202e456b8ecb057e295450f83010c5a14fc563830b017a17cc97c861905222c3ca2a83bd13aa23e470e80e515423ac40e38e3c81cb11842d98fb70aee2c2406480df0ede498c19a92e701d21bfc3928ca304862ad205ec1ef08c2195429f87f1246e527425480bd003e12ec26f8263142a2c3ca2a8b090e86275c4cc8f94817b1fc429f8461246e527425481ef163a16cc3288ecb0caa4c140728b81214612ec8408817087620c4416873f221a1f2458480bd0ede3e54117887d1e3a2ad205ccbb303de124476583f7060211843f8923713da0b7c05c853f1439124662281ef0eca18642ea92f90be60c0432b86550c5a14fc3f88ce119ca1244672884507f60c6441b8a8306960d543e889bf1856386ca79449188c212449bc4ce5982e43fc9148ed321cd12462308fe301d21244050920f0111338662287650c32185c2f9830108c21944316853f0b6615dc06f8ce10cae19548f380191d89338623085b30aee037c0648fb7057e3f8c90086ff0e4a4f8c7e389bf138a271c4e48c2b16e225d44318e5f149e19c45118af315922c2c56c8ce10a3e1a1c6804c458eca2ece1fa925e94671a4403647658602118491b853f163a16cc3f891070bde12a43b28bb3188a28ca670cb5716162b1456a874312792e0629f8461246e2c742d991070bde332498280e500de01ac25d837b0d960084392821494672e04519874325aa1a1ca8289be988b0c043f8853f08c248dc58e85b3220e17bc670876503de21146224ce18cae19548f38017260a12ea622c4610fe20fdc4f682e3106d2ece38b92648ecb1fc429f830108c248dc58e85b3220e17bc32886570caa07bc8408831105a2ecc3b2826309761a4c3e48a3323ce02f411787070ede1a1c10e8fc7188a1f52519cac514662b52131c7611f2502f629f8461246e2c742d991070bde1f1405e9293260a339403784bb00420a341a882eb06e6097e131825f0d911d9638b8d0b0b2207943b24bb3860242044188461246e14fc58e85b3220e195c32a87f11bd22ecc8f380171c520452618c0eb1ae92ece3f88301210220c423089ed05be48dc5d980b9863a02e41a94bb38a7e0c0450ecb1d0b66118491b9107214631924f6ccc51ab51d9638b86910b22460c1189046838f071c0e0c1c119790c060f789ed16061d043408ecb143a111c5d985f325f21864587876512fe1fec0bf8dbb1636275455a87911a6a0c0411886ad0df6) (ReplayFast.packedGroup 6 0x104605c862d0ca21f344e38975149e31dc4e28b711d6626fc43e8c7d18562fdc63787f107ee17842dd81110aa61a7415f8617100a2bbc5078a452a721a1c5ab8e5706b642cc2ef821d15e617640c0882d1bd2155c5148ce315321e7c59d8a670a3e19c420886788f3f1f344df8bf7083a1e7c07b808894cf11bc49689331246216495881c30ab619e483a88511c9528a63e689bf18fa21f44e28eb30d0e0d6c4e389750c5a42cc2ec85570bc237a45fb80eb14521e7e20e841f0f3d28a6075821d0d0e28a22abc21d0aae1cfc3a28747102e34fc1d792911e91201605c8651022216ec31685530c2e201434386170f9a26fc5fb912f137a332c3168f0b01d6451429490fd1892271c4ba8a4f138a2dc4759887d07ee195c32a87f106b620143b78b5708d608745338181105a28a65148b3b861e0c342ab8b550e8a407a533c84520dd28a62f083150f923f8c0ae82e1018e0ebc0648b72900b1f3431689c712ea293c3f883f70bc224ac40244118f620a7c208860722e124ae16f8cc51fc63a3a402c7cd137e0d6c4de8ccb1e1603ac29489c910c6271c4ba89c51d6631f45fb875f0a3e1dcc77c91e903962acc3cdccbf153d1d7e07591450a5243f462482bf1bd21d7c3cd8471083a417c3cfc0890abe057418e8b3a8f3724b449988591d3a068494490748ebf0c241a94617817218b43e689c712ea293c4de8ccb138a2dc44df8c2b07ee19443f885bb1416290456e8ae30bbe2d5c72b846d15ce08742ec85e31862161a2f1c7cd138a2dc43b78f9706b6271c4ba8eb3137e21f463e87b90bc60f148b48b728bc71dbc1ad85e30f5647b47ca82fd0a42378a2f1c73f0e8a1d1c40b8d3f075e4a446c745578f561cd41768d1c8aa70afc58d80f1096f1f344e38975149e27145b88eb3137e31ec4de9019096e2af451c8a031bb6501c55d8ac515862afca9386dd20e23e5c85982fd25a6536a25bc7cd138e25d452789bd138a2dc475989bf18f6406411884b715da519c56944b78f9a27145b889bf18fa2fdc63d89bd0e8237946b5917f14c6471425b8a45159e1ad4185835b20a512de0ff8ccb0a5243f4514949f20ea2b54466822516ad03c615f83f70f9a271c4ba8a4f137a332c4e28b711d6626fc63d9019046e2af451c8a031bb6501c5628ac3157e549c36e90711f2e4034859846d1e160bf474a92d31a7e03c45aa42378f9a271c4ba8a4f137a332c4e28b711d6626fc63d8231046e2bb458084b59e162d5c216c0eb043a35d211bc7cd138e25d44e28b71137e31ec3a08d6b14c635f48e2844d046e2bbca9c8e571b3242cc28f8d3f125611ba11bcde503fe1f344df8c7b0e8247146be8a631ad60dd44de8ccb10fa2fdc29490fd228a3c2c35a912f05f234fc07888e1126a427c140877316f908c656e8ae115c60d6c3a086291bca46c43b781ff13dd044605c86510c5a1e440888231158e2b5c572830b085a08dc581442d95e214a43c886811dc22e2c55a8467074108c6088879101721944118823784761642118c791046e4cfc37f870d0e262b845768ad3156233fc2948231137a4a0ca4f43a98d02527a11bc62d0f9a271c4ba8a4f137a332c4df8791046e0ea45618abf1f621a04785891d01d60c243af43a98f9a26f466589bf18f60afc1d4871f04621bdc37d867d08ce4514567830b293e0d6c1d893bd0aae2dca1d4c9c910c6271475989bf18fa3f1c1d48a17149a2bb45698ab1223e135c81c926b197a1dcc8f443a9937e31ec4de86811bca45fc74188f1293d08de3e689c910c6271c4ba89bf18f60afc5058a41157a2b84566879b14c60d6c26b8675100a19c2088c7910172194431683f71b6221142ec823702222b1c5788b0315ca10b452f83a8885b2c0c3a080b915ca2b1c5428a55143e0fdc3c887f1156a1c7c99d823102ba0c7466292af05c209cc15482d709520ebc216861706aa2a842b181cb122a25c44cb867908361e7c39c43a9a2fe08141ab82ff12f6261466588df049e087429485831e16119c0758deb0df908de3f883f70bc2195c32a8717046e12d418e8a3282230fdc3c880b90ca2195c32a862d02221bfc99f8237096a331416f86fb08ce1c345708aed232233fa088c62d0f9a271c4ba8a4f07ee1e446d88845022212da1d0c71f1b65044605c862d0ca21e6c30587cd137a332c4df8c7b07ee1e4432b8655022208dc25a80a7198a0b7c37d8467074245149de43a18aa6160c2f14111817218b4328879b0c16181c3f883f70bc21e4438f83a91f8e1f344de8ccb138a30f44df8bf718f64ef46b58ce90a523c2c2c18a4d15862ac45e6855f01d6119c6208f2b01920344088815d063a031a088c111256e0e8437e841d043a2d540fc824e87531c7c3f883f70bc21e4422383a9259a01b400e801f0dd243b23cdc7cd137a332c4df8c7b0f22282c5208add157a2b841ad8681236245fc92b8de503fe417c555845126763b9c49045e3948a2afc57682f91bc912de3f8879107ee36c442286510172299c22383a90c5a1f344e38975137e1764338887d0fe20fdc2f092cd26a63314957827309521cec3cd873c875317843e2831d0636022423b8e010dfa178c25b82df262a0ea25c3c815230220425bec73926ee3bb22eccb610bb22df22f0c7c70bc22e1c7c64c1d96b20f8487b4c05a3fe1f3a5d9c04f1ead2e6e11992fe96eb)) (q (ReplayFast.packedGroup 6 0x1fc441e40f182be0fdc294857d0caa02e415f808d01221fc42dd8b1b20321f344df89c5137a31ec5fb8b711996312487e83d70eda2a0c1718cc501e20d1436d8467062a27dc1a983ad020e3e7409281230e5213822ecc7cd1392218c4e28eb3137e2fdc63d8de52966486c104434595022c046be834487af039c1eb434596022b1431d863714c644bc5ad40f18afa03c2141c7f10505057e0af83448aff1dbc3e689bf138a21f45b88e571f2e15fc6ab891d04fe512211bc4d9271d057e15f80b9148229c411b86370c7601fc486865515ca039c58f85d902bd0a0e1418a1d16c1176605c83f706ea0afc048881b0f9a272443183d705c633147f1825f1556028c1f785d887af1fc491c425f8e4a3134844415f95c61dbc5728b1f15c21f3412f8de50e82271437981ff02be3acc5b889ee846f08dc1a2c65501720f5c57242378caa02e45718ae501ce0fdc58f876f068a0afc3f885bb046e060423683f7148229c45058ae50f9a27144de8b7119962af45ab821d062a49741a9880d01d6178c2c3423795ca2b8c57087030afa08dc12f465581ce19463f883fb234917861d98b5881ef007c34b86fd0a9610ec73c40e7817218b432886550cae03dc28791e7268e005c00c80410a52011c2f0802301ce305ca308e5f166a276422389750e361cb2073c5e1107e195432b80f70032479c00b80470172008c095807d008219449a387f101ce2e1a095c7150d22117a073cdfd21fe005c287862d0be6187c706920901ce439c1b7812a8e5b414425045e181ee3b2c2f080b90caa195c2878651268e0e6c91491e70fe2025459189bd003214a44ae949f21fd178607b85e08c2f005c00c80470062473c5d68b5c8bc33b2c8f386570caa005c00c839b245202e42878651268e24dc48780371bfa18b43f885e1105a20cc97094d9061228141aa90ff0f9a4c041d893d9137a1a343478b7323de332c05490011e1517868f386570caa005c00c8031073648a405c850f0ca24d1c49b890f006e37f43168f8f25fa19f43e286910dfe0d4c1a78b5d0f9a0f7c1aa8de52362271c4e49301089e11344ba886306260c4485982a116a517661d790408bab00ec4aa4557961e2b9457893b50e8644fc4ea89d7185633344cc8411228a3e54380846d173914b689f8b0a896b0edc4df89bd18de30ac4818ccb1e0a33dc3a8874f1a7e14b448e858306260c4425a452d914e1ee429a8d8f04fe52b225ac46b16a912665788abf155a0ec48da40f78ca2195407b80b9004612d4296807d0cae1fc424c44dd95da1c3c55644998932155c37f862d11da13722cac36f1d9d13763c884dc8aaf2b4c476870f155114b607b852d096b02e40118791096914b607b80b900461fc432886550cae01f429687910c5a1c6c2ab88ed09bb08ec1fd84dd0dee1bec41f87c508ce50ac998835306aa0dbc07585d90b2a17522eccabf15da2ab45218af28bab14a42c2459592a6256c61588a519ee32222abc71b0f2218b45678abb15a61a043a088ed1d062aa4354835705fe25ec4c28ccb11be093c10e8eb90df514b605c80f700fa008c32b86550ca21fc424ccacd0f22126425ac7150d223afa24cc7910e3608ec26e86f7107e1f1457388ed26620d5427a438188d61dbc29487cd137a332c87e89bf17ee31244e28eb3123a0c4c1888b551402222449080ef01b64ac40094345a01a26f4591425f8f9a27145b88eb3137e31ec5718ae10e8237946b5876f16ae39d46f387ab25a624a417e834482230bf45a740f781721944316811104be287c52a8ac715e22c240588ae50a521a1c07b870109321d0c30485df0702165459a89d5061e0c34666905f202912665848709156a2c6c37f87f10ca202e405883f70bc22b945788ac70c5a2c3c2ec84b5009e2a8439680eb062a126225ac651017202c43f88de90caa12d422b86931966545c61b84a102aa4d342f744b58ca202e40588f9b12ee057495794cd225903de3f883f70bc20dd4584876f0d0e02e4572862d0ca22bc488f8529057e16ec76d8411001212d43968aa1062a0c1c3e480f71fc512d607583068823254c4c484b480132c0c3a08b090ede2a1450f8c7b10fa1f745318d7d0012018443b893b11ce0a045be4307862a155c3e4425f817219440888411085a097c175caef159e0a3655f86870a59097e05c865102221044216862d0a52097c590870714362a0452894ff15aa0ec467f91ef06164f644df89bd123a31f4665868d0d1e0cc430b8f0a84bf104408880b90ca210b429485bb0c5a154c3e689bf138a26f44e38bf718563acc5b88ccb12ea31248a28f0b21fa293c075825f1bb62b146518687043a247418492a484bf18b46658f0b01d6119c29480b90cae19543f8875f0d0e1dbc5ab949f043a177c1fd835106a608d4a1c8e7b0f8a0c2418c894108ae11142ea929300de0a3412f82eb105a3d9440883af0e7e508465f86c084bf097c183475f8a5253fc56a83b123de0c2ca4f93d916e610ac347861781a24002216cadd07af2af458f83d7159910462dd80b90c5a194408885530fe20fdc2f08411163e2c84383871315022bbca7f8ab319fe14a44df89bd138e27245fb8c7d199625d44318f0b01d624ac3af8ef903961e6a208c3f701721944088862d0f9a27144de8b711996104455e8ddb158a2afc651842d1e15155e7f1920506a5) (q (ReplayFast.packedGroup 6 0x1dd42818b3c853b1d046cc8ed50f550a3601f803b081e2912141c7411b32298c3d582c51979097e9a3922916ba43fc29483a88223039c05c80f10fe2390c1fa83150eda1e3c41c839b02b60c0463283ad022a2d8498a880b04e6079c0f686991e1e2c542f584db13ee03ac07d85270d960d541b9823f09521c7c088846704be287c52a8a8515ca2c0c5638aa10e82158c4cb873884bf1f444df89bd138e2fdc63e8ccb18ee162419c8a75148a2b745768abf1a8a2a620afc699045a31c207bca5f23462ad2078c0b901e2195401140f181ee097c56b80e701e22bc42a280b915ca023404887f124720fec54191d91cf2057c21d8bdf01d603fc5508ac706160ec46468d2284bf03dc07380f115e2151405c8ae5150a295404680910fe22dac1fb862b161220f4563868715060b8c18a80a306a60ebc07580ff0d5e2a849738ce316062c6c44e874118f631f46c48eed1e2a1aa20afc0910fe2092c11a808882230f6c26c8237206e127207bc0f725aa024404680e70fe204440af854507f648e454191d91cf239b426c84a90eda03dc09c80f1057e02e44df89c5138e31f443e8eb316e231dc4ba825f05061a1c38386dd0db6442c2338bdf01d6092c07f841d0942014411f946b12163e5439e874704fe089446688d1118624c4105846f09e613fc6a78a0320ea19c2141c87d18fa2b544858b011fc61b2481e8ac484bf4fe439995250e7e3f8c36240f782be1514088808d0122039c3f891a50f220b9407b824b08fa2f7a0afc11101e2039c05c8add159e19441468aee82230a741fb80e70fe22dac1ba80f1057e0234048811102be390c18a88390eda2a0c1718283075a27dc1a98cc5075e20341ea83d306aa03ac96b808903a21f444df89c5138e272463d8bf710fa3acc5b88c7710c6097c2a28e6701fe179c6f4867d06720dcc2548b1b27b61b74885823f044a233485f88e305ba338ca598a9c85bb3acc56194072a4e0bf44f6425f857e02340488a0f148a3e74a608aad0392070c1eb8ffe82bf044407387f116d60fdc078808d01222bbc56294ff1e521f4454189c718ee0c541a980eb01fe338c54f41118172039c3f88b6b07ee03c415f808d0122282c5388add15c64fe455e8b1f1e520d6c97b876f15060b8c4df89c5138e272463e8b7118ee218c36d8ca308ce2f7c07580ff13ee028c54b8373075e4c540e58d69047e4a442608111083503c615f80b90b7615f4078865502be2c2405883f7161e2b945428a550afa155c9da913f0e8618dc31d89d710b2266449d921f1f29057e3f880b901ce03c432a83070272097c2dd815f05ba1a7415f8381164610464df8c2b227d0e061c08ad885bb0234048852d13aa31bc6bb87d10e260d54559923915060b74137804f24f9097e2088655060e02e412f44118caa0c1c05c80f115c62b9c57095151b450c1e078829d8fe2039c1fb94b482bf2b9c5718a7114162c7c59187430ede26fc4e28c2b10fa3acc5b88e5f186a3e543d587a91f2e1834307829d09e2378a078c0b90afa19540af80f101620c1c34e80e7057e10442a983818a522c8c4de8ccb21fa26fc5fb8c49138e25d44e28b711d661c1c343876f264a395c5e08f9722161ca42c390b30701154e05c857d0caa057c29480b1164626f466590fd137e2fdc62489c516e23acc383869d01ce04e415f8a6d0d0e1dbc5ab8e5717823e5c10e84670e52161c07583fb0fe248e40468091017208d41a994390f8a0c6473c8f1b09b2529465f85b90939104609c87f115aa10443898ab314a22a0450d808d01222b149ec8a9f06d6013c51b9238882314a415f87cd137e27144de89c918fa3acc431834594a22a0450d94ff158a0c2c1d884d7293e353c5b9867d0d1a1a3c0fb80d110961b1c59e873f0a3e1dcc3d4430782be02e42be865501e202c412fcb1b0b76097c2be8b1b0f9a2714759876f22162dc42949019137a332c5e090fd137e2fdc62482bf0aa618ec42c8b3d127615fc56989471575097e80c85290f9a26f456a949f158903c60af8655057e023404880e70b760fdc0788b09158e00241a28a8305c633147f183070e12097c55a430787ee33147f18ac716121dbc5428a5506ea0afc048881b060e18ec31b807f10f6243412f8ab505fe0d5c208891313461ec41f7924088232b1c55a835705fe2a1450f83750a52206c5fb94cb07de27dc0518373075e4c5408484130982245446c8f2a860f0fdc6628fe3158e1a1c3b78a8514aa0dd429482bf0122206c76d846d04be2ad417f8357082201fc48683ef062a028c1a983af01d60c1c209441186ae0bfc0e1831501460d4c1d780eb08360c1e4a88f0a80132c243b78a8514aa287c1ba852916362c0c3a080090c7618dc59e8947134641c43d487ab05fa3a5460094cb1806266a004cb1b16121a1c3b783750a523b6c2088bf71636532c00440f187ee195404880e701e20d141718cc51fc60c1c383871304be2aca183c0f107ee039c1a282e3198a3f8c3b6815f0a5219543e689bf138a26f45fb8eb31996312487e83070cae1f344e28eb322162dc47cb8529137a332c87e89bf17ee312434e82bf0d0e2f04394c63b10b22cf449492b119723faa32bc2bf01222b1431d912f04be2acc2f1cde707af47a43a38cbc860f057c29487cd137a332c07883f70fe2161c075808d012250e4183434587ee) (ReplayFast.packedGroup 6 0x1fc456a82a1058a1c4c58d8ab3158a294405c8ae31502286c1ad830b27b24c0454f867d06d6013c0ac90bd1e450b1627780b915c614a456a81390f9a26fc4e289bd13923acc4318ac5120631f45288a1b06b60c2c1c08d9307c20d12150c797012a08c61fe883c824700d407880e70172390c1fa83150eda1e5c28a850b04622afc56e8aef25ee1c1c4e289c716e231dc651821d13ee0d4c0758ce315320dac0918125081e4fca118c0b9006a03c41fa80e71c8635fc1fb876d0e0e2c8c4e28b711f2e3acc88589bd199626fc5fb879709de142c28a8511062a0dd42dd868716ae4f6c10e89f706a60d540758ce9046214a41bb8f0b016e0b1434e82a10e521e1455342c58e0e2c8c4e28b710d0e4f6c5ab8eb3221626fc63d940715863ffc1d192d3058a2cf205bc707164627145b8868727b63acc1808f97221626fc5fb89c9225e06ec3a293211a7e229c05b423181722c8c4e289bf18f6039c3f88abd04620c1c2a6843b020d0c1e3e483070be108c65b88eb304622b843a083a28877048c092840f894a1af424f43f781e2039c721879709de14443b683f501721fc457194ff158a1f441bb83f7137e2fdc05c8ae30e262c6c1508ab287ef1f444df8bf7225e26f466589c51d6631bc2948a511502286c18081bb053a1d145ac88731d2a224c49287b107ae426c6998feb01e633f495843d78cd22142150c72505410dde3e889c910c6271c4ba89bd19960c541fa87f10c76070c74e8f0b0be603ac0d0942306a610541d78f3e860f05747e1414d8786104a088c797022222f205bd12f029a02da180c2fd11610b1646185d885431fc49ca8511027a17cc5b08dc30ada111c809413d9a5617a47e1813c84bf3a549908963213506ee8858c490f561ea42668e94827b3e140aa8c3682231fc41fc883c806b044407380b901e204f45728af115ae0a84563825f06160ec455a8357215a0b3c01a82c5117900d65638ab506ae1a440ac87f107fa20f43b68f69006a1bfc0dd42cf87620c2c1f0827d242a36320ddd35f12ed00d60c882ff07620c2c52a8a1f006a245448b88f91d6640e465e87b0806b064417f869114aa287c20d89c3037a2a8407d8f0f037625dc0a892d7186e0a4465e87b1134a23e419781f700690a865818ac715ae02e457280f117e22ad45428a55143e08cc1d488bd26ea4f645504195938e25d44de8ccb0c763c2c0ca867884bf1fc459582830a2a0c045cc413d84be04f41b3835b1f8e2a4c0f1cb2b04660a0c9ba8b98827b02e43e889c910c62714759825f0d22044407380f10fe204f4047819107fa0c0441e876d05420b3c0f18abb157e2a9c294871305fe4c244b180fb1d4e3c3c38b904883c71f444e48863285e26f466583050322271475989bf17ee0c1c38982ff210647a4641841902e63124336866f0396078c785909b11210c1e3e889bf12062aa41d88dff1e4e49cc09b80fb037a06ea167c7d1137a332c18289c910c6271c4ba89c51d6626fc34e82cf15762afc5018a69154e0f8429483070e2647a46418cbd123a147c1fb42cf8fa226f46658305138a3acc4df8c7d06ee1c4c8f48c83059e2f2c84283e119790b3e4e28eb31bce1cfc17f8c3d137e2fdc34893f5140e532c65e8717059e1b1c0fb824e86ef332c1828aa9155a23c44ff8a6506160ec49ec83e107ad0a863e889c910c6271c4ba89c51d6626fc63e8a0b14822b3455e8aab05420c1c1d8871305fe41cc8f483e1247a106c65e866d22d104f609e82c58f1e460a150cacd157a3634555428384664e4212fc0f101ce1fc412f836706b60a0c1fe8fc7075243fa141c355107a1e3ca6c8fc7081e2a4a12fc0b90222039c07887f10b761f444df89c518f62fdc75982a104be06441fe883d0eda0b141bb82830fa22724431942f137a332c1828191137e21f421d870d236236644858b970a3e487c13e8e3288771f444e48863137e31f4561830b076236340f0840f15610a0e1fe81910505103e119937485071f444de8ccb060a20f43b6828287ef42cc3468728860b00fc01d92a714890a0e3e889c51d6626fc63e8c7b060a283c5768abf0e1a0c2c8108282860b0f843e889bd199626fc43e8c7d17ee14a4624830514fa2b0c18583b127b20f5ea4f83310d1a1a3c068884f109621fc44980f30d490c163408305172d0dde3e889c51d6626fc43e8a7114822b841bb870d23620f844858d9920e2108428f904e858b2b349fa8a07147a29b4569870d0e8235f46cc87ab0a3e3a54a658aba854302e408880e70d9e13bc3c7939507be0a841bb82c515da0ea424c42c589de1f444e48863137a332c4df890317ee14a462490fd075203dc1c08ac3154e0b1417f81c308310ea61199372870350bc18583b109ae37fca3e949f16e602ac17b868d0d1e2cfa1bbc7d11392218c4df8903137a282c5208add15c21c346f28abd06164a141d891211ca637fc5b98889179d0a863e889c910c650bc4de8ccb137e2fdc56693f5140e28f45678ad3283654ec7ef924b058a113415080610c7624cc238914484bf1f444de825f0a1d0c1e17f871307be0f841bb883d08361db40e485e2827b1a4400b80190e2e04f2180c6910e32313483f815105cb30dca54927885bb1c346cb42c58fa227244318de5054226fc63d870d0e8247146be942f137a332c4e28eb317ee14a4925829d16b2))))) (q (q (q (ReplayFast.packedGroup 6 0x10c4338844725750c1e2958afe85d70db49368022858b0b140758acb15b60ec41858aa500462ba41ff8c7d12260d640e5906708360f7c17f835104662ae2162cacb15b60ec4552835903960c2c9c08acb15b60c2c1d882c507062ba2162caa5191a0ffa150c3c705fe39dc209429d95ae24f4563428d8fda43ea131c6190c662b4212fc6910f91092e004864f08fa4462121c6810e824f2c46d423191ce0a020acc9a30f6504ae759851b1671048e1858d2282230fd441c40f1a9ae082a073c759245d02e61859250806b13d456640098fe2039c00480b9004600d403e81110e2a1a4493280f10a8a1f242f385f102463af2078c0b90012008c01a81110e2a4994348807d01e223dc0ac91b70f1e04ac09183fd0a4e1f1c87884811e1e08e4a63834b0be6119471286c5088e4e841188e5f13aa276c40088631b8652f41e394c484632b9c56c8aa30fd22b220ddc447166904ae348871501062e64095412381720024011803502221c54932869101ce1fc42f385f108ca38940a8946d00e9044605c80090046039c08885451685044608880e70fe23b940048035017201f4011871b02461db441781bb0f86149c3e390f109023754787846701d64fcc6a58c33233627520ddc123105e00d40048111017201f401180e70fe236946da808f037608c41258fe5128508c638d84770d2e120496d41bba71a304c23b92da8247044407381228313346457341238fe208c2088c1890222002405c807d004603c407387f11932006c00c81230f8646ca0c4c111006a002405c802301e2039c3f8882f0e36020c97e87c3173636946da8b408247005c4a18e79002e2e4425d4111801202e403e802301e2039c3f8883d0f1e2e6400b801b0032062438d8045046e044201ac0e70fe2002441f883907fa00d405c80090046039c3f8883f193201f40788017006200640c4812b0e3608dc37c81118f8639e201ac0b90012039c3f8883f1072008c6a083fd1731002601a812315ae02e4572800901ce04447288f2907be11e45ef80ff280506564818dfe824700d400480f101ce1fc472180b915ca2a1452a8545032a1e3c28885151612179c5ef85f301d603fc0918aa116062c6c3a08eb7158d065618a8e43117a06ec09ed34f244d02de0ad8942806b00d407380090222394405b93fa806b00d405bc0e70012044405b81230fe21514907808f01e204f46839367092d04f600484790221048e2a287f11c860c542888306816f02e4088800901ce023c2a287f104862c6c80c81231ca23ca41ef813d095214345ef80eb01fe1f344df89c7139221f463b886328d64ffc05b876f2422242ca9e9406827b1adc73c412381ce090c80c811100122c6c05c84ef0a8a15f43f885bb07ea390c41c876d0a22145428585e717be17cc5b0861d101a03ac07f829101461abc3e68273050a4b144df89c5138e1a6c9068bf718fa21f47598c77083a08fc885813d032a048c237892d123e355a09ec9c718ee27145b88a0b15c62b8454b813d157a507c2378d6926b9090e088800901e21fc48e584850f1e2f7c9b383492671065639b8b00827b2b8c6558ae082472f943e6411181ce002407885450222048c2a287f1036a06c45ba8bde8247039c07880090a8a0444794879726d24d3c5ef8f0f23b24daa088c017162d02de55e9121152d02c63838ca28013002407380b90fe202dc08882430161044607380f1001202dc3f885dc816f048c96a8111082202dc07381230222002407887f10b762bcc56c8b0b0d0e14a452c8a231512337c3cb8b230ede1c1c27789bf138a26f44e4887d16e2218c6518f970329048e088800901e2039c3f88123108a326441c937b07fa182430b41238012039c3f8884519be326473f4111801202dc05c85bb141629c45208add15ce2b340888ae327f2048c306860f027a0d6c55e413d876e1f444e884b50ea230748fe41239a7a2af2088c0b901e2039c3f888451932048c41c40b7801200d60738262801300d407880e701721fc405b8b090162390c18a81110a22002437f870916362ad4183813d0f863132004c0b7017203c401a80b101ce390c56381110a1614443b6831515ca1fc42dd8009060e1acc58a81550bb630dc96084ec80130fd45848af1150a295450f8b0300121d0437982f707462ad43d5894b114223ec4d28d451c3a2a845ab836b043a27da0ddc7971c85048e1fe850e816f00d405c8123016e0bac56e417382e63e8a05bc0b9006a048c15087f101ce03c416283770b7613bc2948707051a2c8c4de89bf10fa27244318bf718921a1c3b789c516e22d5c759910b1f2e065405b8aba832b26bc189831122fa0d1205bc0b909de2c8c4e28b710e0e2d5c10e876f1f2e3acc180910b0d0e26fc5fb8c491392218c146852901ce1fc41ad9325225e0a741c080b707be06540dd874504bd06564e38975137a332c4e28eb318de18ec74e81951e160f5c07580ef0d820d3c1b58a94816f14a49928b23138a2dc43838b57043a1dbc4df8bf71892271c4ba89bd199613bc2dd837d06a603ac05b43818f8a0c5c18c8f2286fb18ec74e8f0b0be603ac8ca94d2853b1c1c759876f06022b4c3a0829d074618ec25b4377817200d4091842c868b0c4c188884b001e233449d8d5704fa0df48208224858b1e5c41e83fd2452143c294932521fd0a86073813901e2) (ReplayFast.packedGroup 6 0x5c03480950e821a042668135117a06f43e989bf18f61aa410189c910c62714759890f006e0bfc7888b390eda1dd403387c502e600c46fe8d6680d3006c00c80171bfa00c403493550fe204d445e804120f20d94385806917da4d52133d3410ab501a66fe800914f604d445e804120f21c2c00d8019002e06f43e989bf00d214c49a3852b1352011c5d740698036006400b806884331dbc7ff4069a1fe01a47ed40418032006c00b8047006201045ae81bf012a43fc1a881bd0fd24d5400d8019002e01a409a88bd0fa2272443189bf18fa4a24481800914f608fc01b83030a620e6c4a0951f076237fc48e833101563e0a0dfc719037d06f609a8785117901063f493550032006c00b8041182e04d445e879b137e30ac0de8cf7100906f60208749182d010609a88bd0d3a006400d80170fd24d5402080310fd613343e689c910c615bc87f81bd102e086415a82670c0a0dac873460586a21fa49aa801b0032005c89088048607006400d80170c0a26a40238dfd175e4d1a15ac2b5060506f63f493550036006400b90ff00d204d445e835b099a1f344e48863137e31f41a883af0662105406481bd1efe439a0dec1bd0036006400b8605135237f45d94833895e172a2b7d0ff0032006c00b86051352371c09a88bd099a1f344e48863137e240c63e8351106615bc404885d1fee250242ec8330fd24d5400d8019002e002430289a90c460584632456f90661fa49aa801b0032005c03486051352371c1488623026a22f426687cd138e25d44df890318f615bc3f5869d06a2002453d8937121e00dc409873f055e3d1459290571bca0b744a081ff07620e3480b85c5268120ce3f493550036006400b8069026a22f41ad86051352188c26687cd1392218c4df8c7d06a237f41d783311efe0324a3c90e68c0b1fa49aa800914f614ac09a88bd06a208fc00d8019002e00dc1cd894121fe0d6c03483b10fa226fc4e48c7d123a218ca8f833125121814068883290a330dc3b183d510b90d4687f87e926aa006400d801706a220161cd894086a31fa49aa801b0032005c0348135117a20144cf83df1bfa00c41d8835106a60dac2b793ac90673e0c04a4805826a22f43cd89bf18561fa49aa80090036006400b90ff149634923f4c7e9137a2f9c761801b0032005c6fe80310fe30f7c1f28d7512811fa609a879b11791e7e2fa852b17f9181633e80190036005c02380310df21c643408958899b04d445e80190036005c02380310dfe1c343838b5d012a06fe34886f8832b05140df83e30c8a03bc0ca8886884b0c2c30242459842190c5b141358032006c00b80470082091404a871b0269091600c801b002e011c0208245026b04d42704245884a04d609a800914f6006400d80170b6226a42fa85b721ce1e7c9a3862f0a620912212c01b0032005c39089590cfe1bfc3b786cf026a00243cf840f084a267c3cb8d40884b006c00c801712b2011c0208a4b16be361c792897e848b33e487f41358032005c00d9355229e02543bb879f26aa005c00c801b229e02549a38639026a207c38089e316ba20043f441358f3e4d1c9aa86390d9e207c4f18d35026a387412241358f3e4d1c00c801b002e011c02087b50a5214c44d4893f0b621384390895922c604d49e042458f3e4d1c7cb86cf0c72006400b801b126e243c01b8dfd0062207c4f189e113ca34d44008ccd1d66161c21290ff0fd225648388b7f10e2402c48e8941061202cc122834f16aa41e41aa836f1a7e081426680d321cd1fa687f80190036005c02380410e4223dc27090e70b6226a401191fb14f510963cf93470032006c00b80470082243c01b867f0d162d7439084e10b6e16c487389a9084a43fa3cfc5ab0032006c00b879f1352011c6fe8efd0b421f1c3f48a77073625ac1ef894121fe089c87347e98036005c00c8efd0a8a011c6fe86630b411f766148d228f3f169c29e8efc8f371f443c2c35b21fd14ce299911a8f072104849475f95d21824589474f8b3206dc22f47378c6633e2396cf0d07fd0116595848304661c643488c710506476402283171e1e4724a8747298eee39ca35ec5690ae91ade25787830e651ace53c8009151905b60e4816d08351abe8ef91f68cdf01bc31345e1876a1782332cb130c662bf21cfca9d073e505a32fc699249e4adc04592fc8caf2bcc2fc8aea8cab14fca239433010e5164a1f46518c723342315c89700120f5e31583d715b918ee57b874915f918ae1eb8f208c2f382454c45e383962a5a2eecbfb023117665899155103d15fe8f88d05074d15b62d38cba89ff1fbc98a84ff074d155e56989b115a9154e18d88a28a5b1d54437450f84662eea27fc31d1c5113d623085b1226a15ec3e180c90d9213c60fb833689db0814387875323bd10f62fd843c89d7107c237424197461eac969829b048252aa26dcf5515fa17d457344cd98fa24745bf8337061e2d541e28d3e896f1c743f044b588ba15ea24fc71d0901126688a84ba892f06dc207447390b224cc2948f0b0b062554005847088cb11dc22b84a0887701d461b8f18885b1f143e38444882311d4239840f8cbe002433243ff89d618921fbcb5716110f5e295852915d50d162fa862f06890e066788af486fb1f043de8f1304662a3a179c2f307c239321bbc6911d490d164df89bd138e2fdc66589751b86)) (q (ReplayFast.packedGroup 6 0xdbc3f2849b0265046e1ba87ed1862186429f85732222056c8b0910702aa0734614865518761dc408e811b188a0bfc3798b010e122dec3f293df02fe1cfc9e94c45a2c218643f6853f0ae64444883811b023a30c40ad8155039a30a4223877116f61f9437f872715624fcc31c824298771dc456181fb19762a9a32ac7ed0c3214fc2b9911102ba00245a884550ca930c63f686190a7e002456585b10ae644440aa815d18522c1c1628ab90de61dbc22a8b0d16a2021a614c463186e4c5a60ecbbb1b8e1d8c8014c17862a0fd408888370a2e35fc3cb92e105c6028c1d683d5017e0582600c357168e0f1c27689d4926f3d5449b8d2497fb0eb497683a497f73ddc561449f8f8e1f0c24f46e78dce2a923adc75b079248925f6cbe524462a4a5f2c35906c62a9a5efd1211b1a2a425e7c22d23b52f2e14584851bad1cb65c3872d14f5121e2438ae8978318cc0e592b497771fbc9894bb385ea20fc1624bad953e2be48fc8ac49747403c5714b9d845a2eea4a3c7ef107e251a5cdc69108fa315c5ca89bb07252e465688acd152a47ec55d4b7d895e3eb25bbc30b11d52d9e54e8a9113a62a4a53dc8131dee29ea5b1c63315bd2d7e57c852b15c52d7657b852b15c12d4e557852b15552d3e43c8aee944b2bd42988afe8e9f2bb45678abf155a109457745e195c22b345558ae3084a2af21dac3e515a1031e063808687671a04561410195b60c2c56540438202010a183c30715d1025604a8810872716ac38d847d1686145c3a7438f8b56424c23e8841105a4da42d0420384060e3c1c983b3076a0c441898b5284070f8c1f0887f167a17841c88311273507ee38787411bce268c43e8b9704e626946378d9b135a218c4d08be70de62b1c55d8f7707be07ec5128ac083f71bcc7bb83e707d228e4534870f0e82379c4d1887d172e242c2578b3d11c62d3c10181fb0501289618a82ff0fea0e941d78dad13862afc5498a2520752d3e34090d09693116c3654b3ba27a2aa2592c3e107c60ecc9a141c18cea0704338499b91de266a58bd38505110ffe40a83ff10252c5655f8fd50c7200245654a8196ee36b2285c5ab0e42389c23e90a10a16138253dc8111fe2204a53bc6950429299e2a78de894bf1fac41f89599072256441b4a4b8a2e103a51bca97039653144208919001225d456f84db19d90c7618e80868b03144c0db8016802b16041998015066e0c3c1e2921687731c1443983b9242d28a623a8b30940b00746ea8f75236d27ce4dd825e93df1c7c1b689ed90821f823bcc7010ef2509c3d449bb8a92151c04349b5993a252a4d8c3c71b6d252e17f870f049d121e2fa8afe858b252c1b68551090e008c0428ecf0589121e2a88c1f0c563eec243494ba6462ba2243c5511362008c72a894a839f16dc027872728123cec00f81cf011e121c270494b95fe17d42a8894a936315447678df30bea2bfc04282c493532d2420449a78cfe11340168e1d0a5622a43bb88e927b6207c0ee89e113ca241c43e8eb32356442c05a884f11ca1d049e98b971a362e7a120c70110e21d5c120499f87be3e024bbc7771cd5257655f8cf91531256e63d8bf7232d256628b8d7f081d255618d854f27a125465608cf91535252e57f852b1be5251e64d90111287326c41c93271283196c00b493f8c66398a070c0e1010d17662ec8b0a927b3d1c2bf4937990a4a32498c68920a924ae2a18541010e1f0c487c461017923c614e8b0e893b115424e474f8b3e1d3c2cd48ed8d221c5c468d0b708bd22f65528a9b048a2a62458c70d15ed228e4d387ae91432c1c3198af6913b471450b408b8bfe2baa031d36b0dfa022c03148978dee31c43cc48918a9a152c043408b83723b1a044cde515ed021e043808b0112005a443cae50bfe2bea437c64315f9217623e925926b520a6a1589ba8fa72c3c7328b108f372bcc32b8a99157e2ab426ecd2520b6257a1cdc6ff07361bd42338ca50f3600248db8c9501060c643e983fd02020d341aa836f09ba20ec41b8db10c5a1fac3ef85b10fd2217443783d709b600d44148cf9157d1376004883f0fd2217426e88298bf220a2437ca9d0e1e2a4242ecaf70e1e2aba414c5310c5e0e7c402c9d5199a160a3f4cb050e1e2ada1cfd23f13690e6e3f483a90fd21e6c37f86970cbe1a443e9839b0d321f143de800925fe11ec40283f5067e277c76787e100a220c441f823709b650ac28c851b073e1c3c5568ab715562abc79c8e591d3d0e7e5828fd1073d201600486ff107a20dc316883f0fe216dc3ed85b1069a136c07580bf022a20a444e94890e1e0e7c58247f18fca4cac7da47e98f361bfc34b865f0d221f4c3e287bd002e4dbc1fe81010de220dc1a687db265613823e9c0f704660ea49b780168f371bfc048808d266a2eac20747858cb2196c23e83a1002d18163868ae08adf48ac5df8c20899b0fec1fe8b9b002d0e6e08186990f8a0e6c913835307f64d249b3439b8de208ec9b34351809e3b7407f8b67035a073a181c6431ebd0ad640f82d3104507861d788ef13b24a3a0dec72506f502562738ce680d30ff400b406787620cbc03393c31b71019e0f08ae0808f27cc2ae40418b624f0201bc1e71e8100c62d3847d0e36270400dcfb509c100663a08ae0802f00c45ae8069012a006c00b8019008e1a4438b90c48063010483c80190036) (ReplayFast.packedGroup 6 0x30ac0d58375158e515418587ed15f614c42c1846728a23f6c5958b088d6f06ac1ba8b030d022b1ca2a830b0fda0f9494d8afa83572b5c3f987ef161e1d0c58887710fea06ac57d466180121fac26d942b10062754400881b0aba4a343158b5d0b56473c57d465f907e1fac41b46558dd208e42f8c1610f9117762ee855c84834f6c990405f80be09022ecc009182d16be3fc8c328b1f055c876454d98923fba2a5c67f0ef109de3fc827685430d5c150454983662e4a2a3c70d1b31150e1ac89b08a231a1c35b450d862e27e2277c08723c9132e380887087db26eca514369937640fa18ccc1302ad05862a0831882af0c5c0b0408782ae021a081c103010d037e06f808682bb057404340c5818a021a18cc543010d058618c80868183030404340a7814e021a00fc01f02c1007600e8160820f0074083418995c62b343b7818882cb0d8c90540d5952e2a6c9478aa2819711e42d685a081731f1c065834d07fa152400483f502ca0d3c4dd823526360a2c1ef822b0472087429e8f8708f216842d68bed017203545728ac715ae11e42d082270b5a2a8206ac7070f9e1c1c5f140cb937615243e387bf0012041406583f513ee07b49778f3e819714342c7853d01fe312c293869d0196426454a8abb159a035c702853d159a00242fa8ad0819704142a4800902ca03fc87989bb0a7a1f1c3df8527019620f41a5897d0eda49dc10e80d5158a2c846238b2281ab03541858361164e02e206aca93153e2a441858369164d032e4dd81d10a7a149c1ef83fb05163de40658a9f15260d6c0048a9b061628c454b87d10bea26fc4e4909b18fa24744318d4f26123d0a065c4ef0a4e002406583ed1472280c5348ac106ce072c3e885f5138e27247028e1b12ea218c06a86350cf6106459084ca87db0c2c1f640cb8a4e2af41d8830b06b629045058ae3163e2cbc97a8b73137e272434480cb18fa218c5aa894d20824a243d2450d8b1e14f407f8c4b020a151c2a487c70f7e2a845728ac70a22143456b451180120fd45178bfc8a1b0d6406b800915f60ec4185833111fa300c8fd44f19522363454a40b9958a2c245718a9f263e02e456a44d98bea3a6a265ce95097314ac2fe84cb1d4d127e57e862f15e5126e33285d88933072c551448d93aa236470a44018c662aba1edc6091a610e4e2948cd30fa10e3e2948c54870714a4606431d86360c72175c8170d9a0ebc27842e58d1623a216cc3330abe417c86f41ab8bf224fa098c53d01fe0dbc18a8b31026212548a44133942a11844049023186d04c61a68133026206ac07181cc851b32d4197422d8e36424c64a883f071d057e1b780ff00c61f1c67789ba80c70dbc2d78edd166212140af81b900c61f144b5415f94a6057a031c5af1662121476e81b912d62e3418b831900c508467f68c71216e0d249a2415fa6d61664787415583723fb20a9c47d17a237544dd80be82a3248449488e110f62d540308b9f0c6a14e488b411d8a7e4be42b98575222211743ca40c38b623972042d323010902de3fa80b6810b02142db82ea817f0e4c64a40859872010405f8009010a48748608c3313aa273c3408749018604748438acc823b04746e58abe823b2f9c40092c90c7251ca061ca97152a2a4ca648a98817f00240428fc08083054c08e80bf0c3a187c5b080410046002404287ed0e2a1a443b186c50422054487880510f92030c2858154818743c400480c3086612e488c40c3a1e2126404380c30be1055633090b7002e4464219938c82a701040118009010a1fb40a9871d02be0554184848106da127c1468f13081230e4a0a84971105057e00482c482ab054c11f811d00120104042921d02aa29b45668a95140e28f455d85631872278c6d68ace82ab054c08e8009008202141f28c39243a421c8558529200e3b0a0a9c009008202148b941518d223132096c59d241204b205fc0bf023b01042ca8022817f054408e854d0082008c00480850fda057c2f791130bce030c05f815302a905fe1b6926c82ab002438d817f02aa103c77a92490fe105fe7978ba882bf0024020808502be047400f80230fda0f6c26c817f169612ec2868b410e3a08cc37d417f89be52a20afc11d0082008c3f6815e82a3047402080230fda05440afc691225105463f68041001202145c3411d8082008c1468009010a1fb40bf871505ca0104011817f0e2a0a3408e822d1ef60104011811d02fe0a340af805100e214947138041023a05fc011822d0e2a0a343f694e905b241fc0a88fed1e1d0b6608e804100460a340bf822d0e2a00243308a04845b1c5414687ed010e43c488985e711a242dc241840e82bf010401187150fda00245cd815f21e2444c2f390b7081d057e38a820f02be08b45ca80bd23b612343cc82d904d505fe0208023051a047400480850fda05fc7868817030617a42f785450a9619840438f99179e45ca0bfc00900820214011828d023a05fc8b9428d8d2e1a64043417f8082008c38e8009010a10043f68e670f920554878815f045a1e648ed4155801202343308dee823b01040118009010a1fb40aa881702fe3bdc08e417f80823ad20aac0410046002426f871b023b0474543865f0931047628887991696023495b84408237062c68f4041823601041468382823716c43f686190a7e15cc8b0911102aa056c88381cd0236))) (q (q (ReplayFast.packedGroup 6 0x2b3a401c8f7152a11cc56d80090fbb2b440f78acd0e722aec3178e0c88e70a843408ad30e2a1ed40f78acd0e721b3c5368a3d11ee2a5455d8d3108e62b3c28585ab26561f92239c6390f6a25145fb8be7199631544b78ca71942068415a8675039611ca0f7c8030fba0144150887103dd1f7615081ef0d221c542d8892b240107be9918aa915a62aec0f7898522fd07be55d885d10c6200c54a8abb06b20a8417f8e13107e07bc56d83c50fb921c638a85b108c2128c253847b0a4921766008ad88267384c2da8132836b06d408348058b6a4b1a39cc73915b6201430785fb0d822b6239cc739159a0a840048ad10bf22b6441f8e12900b1ce456688030fba4c8c55447dd952a0a845038a3d047e0bfc0288031159e18e455d87e3100a146c3b887dc900b0a842d8871b094e1184a4147e385fe072c4d589ad12ea218c33c89c30d760f0c3f148038b2a0a823eec7b10f5e1c3c39f8a1515a51de60f282148e7315442fa86c129a1192e3258c5285431ce4566802315a217d439c80230ef20a844b8880117210a8639c802315a21de454a81cb0fba2b6c15087210f321f7c41f8ad9100620044ea8e5e90071ce4011877917211f763198c9107711de647b82a08e734c8c15086d191ee16c4230872100a2155e25384a30a0e149623095170a4a0dec366807314ed0a862ab800915a60a8441f873885430a8460d86d08ebb388499446d18eba2b522abcad519822b642ab86c180822b422abcadb0c662b541508ad30aae2a5499186d08aaf2b4c56a8adb0c661ddc40f89e31c3a279475989e712ea1de42fd855708ce1c048388ccd0542281c5368a3d1caa2aa436082ff2822087c61187570f622b3c65e887325663e5c545477995aa2b6c3bb870120e2281c5368a3d0cea19c40e581c90386147c54a8e951caa1eac5548757282232f2150cacd00462b443bc8adb05422a542fa8633039619d44b68be71c691e5631985f50a561c044bb89e31002269c2ad42a18ef22b541508cc115b10a861508aba8ef31de43ca8ad28f3316dc2d58a951d2e2b3a3cac0230e731ce455d4779804620fc3f5872c8ebb1dbca3444698b6a1f92150c02315a252fc56d83b913c60a8447b8ad2877318cc71a42a1959a042456a87010cfe1a745038a6d147a34d446c88f9099639545548e8306ae11a415086ab0772036400a473995b22d1c60089d51552200472a9323172106ae0ff81ab16fd1ba6119831906a51b463bb8aa90e1e0bfc5038a3d103e278c4f289e713d23874759897510c6504436087b1087a1aec3ab8df087071f444df8c2b0c2238c41c146b78eba515c5ad44e58eae0f0c10391dd16990fae1f48f02877f1dfc1f3882085e30dac2d6835085430c3c068833283571ed43dc906281a71a5c34c9496819f1ef437f83eb1622034c06781ab0542217407b42a18f7e1ef407241ab8dfe1efc3de8b1b01cb169490040cf81a60fac58887eb161e1d0c0048afb0356287c52a8a8515ca221c29587fb13ae273c4cc88f3019e346c0728b090ede403a072cae50a5623cc2e584af095a12c42e68147028a2a1452a8a1f1a36266458787430dfe1ef4072884f202e21fc14883bf05e21dd445b8b9703ee3db458140e5950a295450f8ae50a561bfc3de868f209a4012067c3eb16221fac58787430012221c3fd89cf11e624044eb899913aa20045728afb0356287c52a8a8501ca033c347827f0e76171c15040cf93322c440048afb0fd62c3c3a18a1f14aa2a1406786d1028e04fc101827904fa18c412442038e721cec3ba877322d5033e58887eb161e002457d8a1f14aa2a1425884ad095e171c0678202854312c425684af0405033e25784b104f209f459e8b7d1096033c94640e587d62c44004863515f5034e1f58b110fd62c3c3a1800915f606ac50f8a55150a2bc429880d3110e1fec4ea89d7139e26640728b090ede1a1c2888f95201e23a480284b104fe09f41898645167d03961f58b110fd62c3c069800915f61bfc0d586b707d62c443f58b0f01a600244438ae515f62bc40d58ab5158e0c2c3a187fb139e23cc4ea88f90a62287c52a8a8506ae0a84167866720420f8c5be862f0b95034e07280d3161103961f58b1100122bec57885310fd62c3c3a181ab06ea287c52a8a850ede1a1c7dc862f200a273ca2a40d381a62bc41f58b110fd6002457d86ff03560dd43df87bd01ca4804230837b0b6603a43b5805109ca128423394550c5e14c440240e581a60fac58887eb161e1bfc0d5837506fa0d54a188ac728aa275447c894d03ee43e2069caf107d62c443f58b0f0e86002457d86ff03560dd450f8a55150a1ef45818b1b01ee1a04652837d0eda0d541b5943111e22a84563819501ca4c3c06982791d811ade572837d06aa0dac55089dd158d0fae37f81ab0f7a1adc57283eb163603dc652837d0eda0dac5508ac71d420ec418587dc87d7206c1f5944d03550fae35b8ae50dd22c24343877703560dd450f8a55150a2b1c1858779161e51543a183bd13aa275c4e78e8911d226645f3827f217e3e5446d8ec309f60faa3bcc30b0fda2bec29588e92a191ba659586b715ca1bfc0d587bd0ee211f4578837d06aa0dac5508ac71d420ec442489e28d6f206c3748af1299e1ada374c6ff0f7e1ef42d292011636344c4e090b722311ade40d88db13c627846668c2b0d6e) (ReplayFast.packedGroup 6 0x1bcc4388b0680c7018c040833f867e0b141cd8b070e822c3455c8035038b0714565439b8aa2121c183839b1f7623dc6f9439b858a2ae42a885ab05fe23dc5658aa51be634c4316894f06d22294431831719c6270c35d80eb075e0ec41ef8f33002a3cfc1a9433f806a154419f8b07058a23dc243830700a237cc2858fba867f0b146bd8ab8810344fc5894063a27e2e6a01ac06309ba1dc45a5876d006a2bd40408b4315e5020601a80630ee22bd400484dd16961fe42ca82370f3500d626e80810ff200d44f7803509ba2d2c11bc4cd06da0c647894035810213743b88b4b0eda00d455c874300122abc31785f90b2a2a440e5867512de30ac91f8a73156204ae5ca859081071fcc048808d081e2daa01ac0810ff213743b88b4b006a00244208e130fbe01f42db8fc0806b02043fc806309ba1dc45a58035144a3eec7d588411c261f7c2db8df2806b02043fc84dd16961db42ca8051006a0fd41fd83fd002e460c23d92ff073650ac19f89df0fc216bc11b883113ae04ac28c403589ba1db45a5859501021fe437887bd0fe61bd437b8ebf0106005423b823900860edc5f68035107619845ca882913aa276c47c8863199e2d9a330c081002a0edc5a584dd0eda1bdc3fc80630ee218ac7aa8e5f146e27544ed8b3511f2218c2238ccf20662d9a01ac4770fe61f043df87bd105606cc70987df018e122406490330cc200d2378c4dd0eda2d2c2ca80510102018c41b883d177e1f1434c86f1092e1fc42d8809101023d5403187710c56125c284802f0ff213742c0811528624b6c0dd8a368de31f141a990090de21f6c00d4bbf8c5a1db437a86f71d7e020c2338477047206440ab80a7055a1f24a18852702c23d5472f89d513b2276c3ba8773199a25d44318585149e333c2ea408180c613743b88b4b0eda2e6c0408b431766277c2d8932306aa4cac55b8ac90aae2c148bf820517e2261400a88df1c860c541fa894b0fe2087424b835297671654551849f15ce136c5d4ce0d159102063b88b9b00c613745898fbb0b2a2a940408ae9090e383456540818ee213741628ab90b2a2a941b182ff00a2018c7688557136645fc1028bf1130a005446f88630fde0c544a589c30d7608741d783df01012e6e004804116252e562d88fb708c205840f28d0a9687350432f883f07f606e43f08017067e144c37d446986de11a2031c4dd0eda018c3e1914280c72e5426e876d00c61e145a1406380c613745a5805108fa16ac00d8b42972b2e543c184dc972b018c26e877116961db45d98c9516c22f42031c4dd0eda018a5c9c83f0fbd13763b78771169a13745a08b4b107e1f7c2db8771169a13745a0883f0fd617646ed8771169a1db45a584dd168220fc54f87df0cbe0f7c00a82270b622b8a26ec76f0ee22d340048b9315f22e5454f84dd03962bbc317867512de30ac2ef8dda972b376c72a8ab3180223dc97d44dd8ee22d34004876f17262a7c61c8ab309ba376a5c9c5f90ede2be25c8c85b12dd2e362958fda96c301440184b5da24a37225adc3eb177e362a5a5c77116672ccc5a5883f18222d6c38d872125f52d6e5a5876d0cbe0fd400a871b1bb61dbc5f88ab2969b1dbc5864b4b8e421c6c5a087710e4e1bfc3b78b0d16022acc0048af9247e275469a918b1bb52d063b78b0a96671dbc38d8b0c95171c5480e4a878ee2242a53bc71f1a2d294e09b85ce947b07bc43d8d0d235925de883857e915325dc70f88a88aaf118439085b10aad191e3be864717d1018e38d8c950f86018a517c31d146525ae37e896b06a523b631790d72565166e3f983ac87b71fd41d640fd98d216b407e88ed0b3509de36783c70e8627e461a8a65146a2aac55789d507b634d440082770e02317477686b525190f6e4ea8c6f25ee20044fc8b53156a0f6c7de43eda58e0d1c1f645c190fa17047ca49f98e863fd2464c77b119127761d783bd074a00524d8c0c51b7d25ae3c78068929b2b1457c8ae313ba2a7a4a4caa7155e2aac4ee8a9092832a6c06b8ade927f1a5c08149378a621914077858691fb0fa47ae43518b5a26ec1a848f186d60d4224ec47509390b4637082d10db5234632c89408693375c08183490d2e1bf245bc80124c1220e329864f002d2176456819e8fbb26dc00a478b86d61e2a3ccc7c3166626ea3c5c0ff135210243a4c48302ad1ce63a887491c6d1936326908c8e6f1cdc0d7801c8e6f53540d7801e8d8319c433a84cf1abd192605791768c27330c3c5927a88e72a3c1a542a18f9a30b430941ef8c920fa4411419b878e4a3a00ac2a10e361ce40cd847315b239143fd89d912ea07bc56880150f321f920f7c00915b607bc2398ad90e72066c72287fb13b225d44ea82a10b2a2a5456688030b563ecc56744738d820a8438d8739002a1f943f085ab107e2b3c56d879912da2f9c019401583de2b341508595152a14ac2dd819b15a611cc39c8a0714da28f41aa836d1576510c5c88aa901ae253c38788ff002a25220cdc1ef159a1ce447b8a9503361f7441f8adb15762174568852b0e6d2176020819a8fbb066c47b8a950542424c56780410fb9066e0cd8adb00122b4456c88f7152a07bc5668abb01ae24da0cdcad911ee2a5415086910e3607bc56687391036200c2d58acf033618e4705480390823842239c4730d022b4a239c47315b619f41508803045a)) (q (ReplayFast.packedGroup 6 0x1f42134c0030e862c4a118c471206a11420c0c63509b1040628f87730a8d000e0018adb16222b2c9fe87d1137e31f46a781f70006210c5658fa716224ff4080818115d22b6c1d88231160e1c3459491b10d022dcc4df8447123a032429392470aee16945124231847e1a748408aff04621c6487c42318762289c52e8b0d169a1c1c97b9325137e271429c853718fa3acc5b8830119464a444234181847e2b6c1d88b11144e29743e89251137e27145528c7d1d662dc46a7833101a206045838231161a1c1c1348b4d264a0c047a487a484d3074c5ab423195b60ec44df8c7d066203440fb89c910c6135c4de89c51d66154434887190d8e1cfc17682310d1e527c3c5862a8463289c52e826904610bb64e4886318de0bdc91a83e10eea09f445c4269909642fc6a64231951a297459e851f0ee61ebc176836b046609a20c0cadb16221f444df8c7d210a353c63d8a8d14ba1a7417c942c8007210c27087ef06ea2c445468a2714ba08c45838181183a2bfc574830715964ff43e8909b1c0a26fc4de80d917ee241c2ad8003064e0f0c82b89af0d1e129442984c510b9000e3f78c1d15d2060418393fd0fa226fc5fb855b088e2724431887d18fa2b2c70280d921362bfc5dd8a8d144e29741ff86ff0e0e2c343488d0b066a0ddc21d81f70e7e000c0c2832f06120fba1ffc7ef183a2ba40c0830727fa1f444df8bf70ab6111c4e48863138a3acc4838acb1c0a036484d8aff17760dd45468a2714ba0ffc98a80030982108c252868f061a310a211c30106ee2d321ffc87d18fa2b2c0c087ef183a0c1c57f8bbb151a289c52e881307fe1cfc3b1818507de1f14184832f1fb607dc36943ef874e0b841d583df051209cc209841503a20bdc17e81c316fa080a118cacb0d021d0438687ef151a289c52e835b0f9e46c46ef89bf138a271c4e4887d1d66218c118870d06b61f3c4df8c7d137a1a043f78375151a289c52e89af07de02bc29c852f06622bfc57483af0c3220521f7c35b23621a0438687cf137a26bc21189c51d6626fc43e8c7d0e82377c0ff820710aa003c473892907de150c810845087df45bc2628522846307fc10386810e820dd4184830f06520c941f7854322de112c262877510aa08c439d43ef8d021d041ba81c9082a106c44083df05ee04dc0ce83ad07de09cc48682030e6a13f403f44e18fde0dd45888a8d144e29742f98bbb160e1c3440888150e7e0aec1d793150d02296c26084e915964ff46ef87cf2362081c0ff89bf137a31f443e84e115d2142c18785430bf62bfc92393c1266648ea2a1c68110ee21cc473884f0842242c291c73b0eea0a02285cc0b0a4e26ba270c60b0ab2470417c44a590ae21cc456884f0842067a200c7f3055a04421aed4b127ae0d3216cc0df0aed0a9615b818b00e909de0ab87c8824322843198665130e2be205fc0bf08fa37544dd408b8036022c06ac84120b1022e47b8bed00361c840318771024201f406a808b157a2afc56087430066336471540d595fa2bcc01989e31002136c7ec408b81160f1c13b82a515be2b8c3a180330d220352152c3c70bbe27544e78be7054a39ac54d42a5900221246998691274d022e1eb8add15d62a641e38277251e2bbc4ea869111f2022c83b85428243018c3b88015281a0edc1ae408b9002035c424808b0ac103564f189e118561ff406a8ae710922bca00dc06300821f7415288f720b23e1c2d587210ee2014428582d915562b8c0908e1d00350b6616c8401154e2abc5a9937115210b6639087710b563e1c82c80510a160b644008e1d00362d7c5d6401b862a1fbc34387090db6119c00d85a10806129427083410a36148c98a83a505561b1c39f8e691c2d0b664b88121153e2f0457c412193c6269448a870914d63cc462c910b190629245098ac1153618fc17f8219077e333c59e87b1099e0482152c0630e4201043ee87711f76198447b85af17da0f5c3f7872f0c0e182c2fa8a7914922abc5758a1315822a6c4a082ff0fc636b454089e313c227a4076880111f23334152887d10c60c5416c8c4115f2258c3db844706ee0f7c70b472f97da0f5c5058a4115562af456e8a9715be236c17f81cb16b617ec4f389e90fc625d44318679199e258c1e195028de3370c22386711c064512330c0410fba1c840318bbb0ee217cc47b85ae8bc7279c4ba89e3199a20046e18c49219a25a22d7cfbb07ae014440f8b65103e278c4f38ccd12ea185c33a86710b06146c23384a1088e156c2f144dd89ba48fa179c97112f233344318431126e4acc17992a289bb45644ea43bd877a498a243c1cb06c6045a1fec0df0ae906c60d8801c86bb0f94750853b13d2433c5534081874a0fcc1f8801680c7018c020808080c70d7455c932306ba2ae4565806313aa2004574875f07fa021457f91fb1caa2a921fecf8b18721cba1aecacb00c627544008d3522fe2c1c0e28ae91626210496490b515490cfe39089ec81030cfc040406380c62ba404081c500c60204589874315d200d4583923f1a522bfc2f9853f010a2ae438785b10ae6111c162d1e31dd907164209028810302041ae81c5058a2ae20e2cb0d006a071447b8b06838b1d040e2439b8e4211846138127198d0d765748035058a2ae40288acb0aae0d72040cae90e360202077c0ef01da2cfa040c035058a2ae423480511596) (q (ReplayFast.packedGroup 6 0x94c244805686e3015c246835120b2291202bc673146229541a88a4506e20d541b2805714690dc63398a3114aa0dc452e803d007e3bcc52687d1138a2dc42708351148a0dac05c82f08ce72954308c36709eb00e401d81cb18f21f421b8c351148a0dc430889bb0a1a13d451a450d86d61432308c37106a229142d684f511e228d227ac3650e1600f401f84f486e328c451c803d007e0dc4696458d9c2a30f44e28a2c891b123451c44f586e21f3a270ca350e161382246c48d14aa1c1c2468a5506b61f3c4e28b7109c31a1c9ed437186e22712246c03d0072122451a8a3909c22974004883f149229642fc870906ae123469244e19472122451a803d007200fc3bb870906ae1b8c5c28e1489130d4461c8a4486a300ec01f8351149214c4270848914ba13d4317858d199a25c4308883f14b217e43808709149a28d47c58e091461184627086110e022932308c4f509c2263c3848a34890f121c51844f594aa1c1c2704213a1d6084c6e344e186a22924298803d007600fc317858d12ae2dc47664489807e00ec31c858b007a12221a8c00914ba00f401f83510913255c1b8cb7118e90d460048a5d0c7200ec01f858a84a7094c51a42bd8f86094634a869305b1073e2fa8adc835b1bfc3628b1a82b3023c040409d90de2bca04cc8d1272d01de3088fdc80ab014c013916d0099014e03b8055150a014c9918a6480ef29a402a8a850132008c53c8a7102b229d40298a65013a06b406b8a6106e201dc74f8971199a451c0e741ad80aa2a1404c802314f205641eb8a7114ea02742fa80471d3d05660298a6500aa2a141b682bc813309440d68a7100a6299402a8a8504a21c740ac8099013a0af453a80770a5219e44b88ccd194e160c075846713510af60298a6500aa307c542425180a6299402a836d1509093638e8236835b01544ef8a8482b30154542805314ca1c7411b8a8c81fb26ec23e80fc82571c1c3b791ec81371694230892b14ad025e386874123d901ee4958b1c80f30d2c270835280ab29a402a805314ca026c04b80990fa201e44e389c90c5a01dc63b897510c629d4a3b9133083213d42f983af07620f7c5448a6d062a1fbc1d392eb220e298408b811901d6035c538853d0af215d424485a280f301546aa40778c5e18e435940578a1a0d4202ac35b14d1014e0ac8a8506ca01dc03c805500f6014c02b812b13721c2c04e876f17c247a20c3c53d0b6a3f5c5bd81ad030d056601a815915120934546883f0d6601dc03c805500f6014c02b812b13721c2411f910b134a26ac46c897504a232dc5308be50579094604e902920b229c474f8a74849b01dc03c805500f6014c02b812b137205645448709047e206c3bb910b13422f9c1268a7d011616c48af8ed714f1093603b807900aa01ec0298057025626e43bb87092216269446c823f0d3a29a41ab82bc82b329a43fc812b02b216ac2d885b7049a29d4538802314c2136c465897082b3056453e807700f2015403d805300ae04ac4dc870904a226b44318c4b06aa13d61e3913284a3026c04e80350f61056603b807900aa01ec0298057025626e4384809b013a08143a9815918b909363fc8099013a1b4c2d8867b0012136a095c24d150a29a409587c10f8a08fc04c809d006a1bcc39c8a7d03d21c5482382150d8601cc03784f51512010493c825114f217cc5468633192513d653487430ecd094641f8094849b1a84534415998f60562095c12b049a2a1439c81f700aa015c03b807900f6014c71b87110ce5093602a805700ee01e403d8053025638dc39c81f7049a1c3c04d809d214a23644d280350e821eb2126c3551d9e0d8c530412b82561ce438b869103ee08fc04d8097013a094454286f9043a2e54538808b017e23dc40d8a7514c21acc1b18e9f1c920932128c7170d221c4c04d80970df21bd410e876d04a2234c885412b8e7207dc11f847d025613d454287130ce71f344e28c3d0ebd13d65388a750136026404e808b006a206c00486b30bea18bc339897112e62004759939f088e321c1bb412b88fa29d438b87390d22026c04e8461142a03a439f92df0fbe2a1401a8e1313be04ac89a83550f7e14fc0b087af14f2079c4d289a114d223e45f384f51cd62a3441f882f13ba2a223efca150e7e1ce40fb809b013a1c4c3af88d9134a1eca3afc36521491ce65348739150a1a861af86a10dfe1c5c3af46a186be1c4c350875f80f601e403b805700a6015471b9105193a45fa350c6910d411ce639c8a89008229e4534875f134a26ac69a897522fe29f438a8d0b0fbe29d43178a4e8fbf08fc2309093107e022a39cca690e721d9e1e3835722f644ca39cc07b00f201dc02b80530e7e1ce434887150d8d1d7e01a809b013a1ebc885873f0e821bfc8658a7c8e5f1c5c36346d3951a293c31c85ab14e91a8604d809d0e261a8451681f7138a1b1c75987668d431c4c5168bd92149199657e8f5b15e5198633f8aec8b5f295450f8b3e8acb0a8c9a885ae82ab42dc0aa427788b6159413b45df9856436a2d7c6a1234115660048a488a8f114c81a84708a4726ec858450b9d921fea274c455258e15da270c36b005d136610990ea88970c9ca8344238a3e18c433843ff887a03b412043ef88aa040a183c6c501d21daa134c6910a1d000e001826916262c4418389bf18562d145654307a7fa) (ReplayFast.packedGroup 6 0x27b456042778d7e09dc200c839193201a213bc9591c8e0d543488715216e05545e2898f1ff22abc5608a9b13da20dc4a18a4b15d6125c7878401208e0054223827706160ec48fa8ade93db206c3f58eef15fa177c489895e92b32be435f87eb131e256455746bf95f2263c55786bf002a17644accafd13f22b0235fd059131e2abc57c868712b20f7c81483d70d7e2b024efd029011510b6216831c93bb0244046840e93731dd443942d583ba077c16a49ab8ab2233c11249a1868e15e24c8d117227610f24c3c27d04f221ca491c9230b1525a631685e91f750df61b6871d06f9258e4978558900f01844944057862e015a283c15702064862251c4610946129c2838807214e480249ac93506a1256e3f089a087f711844e591350e42429c2bd892b07f5255e3e1837a922315b42ab839b00a1243641f90288ebb1d745d048f182ae0d4a109c7250c46084a04dc72522ce026c109cc370425196632c93ec8cdf01cc33745d387ea174c63240e58a7a0392451c8a30cf113c600a83e5224613c2358c57b0aee371c358816087370e6c2ab470f8e1e27c236dc91f0b1516f63b6828287f7049c028434382ae0d0c063406987f601a2263c62123711036a398aca85873cfc16f8f66852f070c42440058e0e0014123c6870eee3cf440f89e313c2387443e86db09f23e52002c7071c5e236c6048707058610340d28559119e138449d858b0eee3e54807800513aa275c70e8c6f1d66367c3e787ab03b6091c11240058ffa1fec0bd8297098e16f41ae8005096517961f484f4881b1c1c3bb882117de27844f28c2b1d661ff420687aa85871a1c3bb82c313ca3b0c83682cb0bca3a12161c7771d662dc43d582c31b3d220e3928213097724ac81241b9862a06e400b405980b2289a0adc53f11062dd499440b7816e00840ad808d0fea0c540dcc3f3022902de29f87f5063a023c05b81b90bae444c25d807102b613bc88885790ae616cc1a348e79f422c3a46fc34f069a087448848d381fe49bc97148cb8ef63982464caf1299e18bc0048afa8bcb17944d148b98392070c5fc8350914319cc2ac454d93c620042a68304829b21240a6489b8d6622b2440c3c51ac921fe55f8531158121ee7a78ae28cc3198457745af8c220d422b2c4f506a1014e02985ae8a87014c2b243ff80a60ffa01cc0530072150a252c03900a612922f1c0390bc50bce02982f281df00e402980ee8d8300e402986c090ef00e40298a3c90eb00e402988c882a300e402981508407014c01c820290e7014c01c8b7c8d6f014c01c86b680bf014c02f487180722c92296c0530a5921be01c805312b5070601c81c090bb014c01c90de90b300e4029921690af014ca5548558072014c66e4173807205ca2eac0530ba9214e01c805329d509060298240909f00e480a419980a600e40cc484b80a63caa3d3c0390f4d158e01c80530ac5212601c80531d291ad602980390d69211e01c80531a8920c601c805324d120ae0298039283920a601c8053202d05d6029803902e90e5601c83948fe3014c01c92f08783014c01c83c087a3014c1e847e380a600e4972416f8072014c0b747e18072014c80247df80723142049c03900a6024a17cc03900a60be2138c03904e11eb60298a008f17014c8e84789807242fa3b3c0391e911d7e02990748e73014c01c90e08df300e4029909c849300e402982488da700e465e46c38072014c87b400f8072003a359c03910a51a8601c884a8ce700e4427461180722d522c5c03900a62cf22acc03900a621fa27ac053007221ea270c03900a62162246c03900a621d203fc03900a601fa244c05310ad121e029887680c3014c030445f80a621ca1aec05316b10d460298d3e860b00e4716428b80a627d20dac05300721e2207ec03900a6346a04ccab5160637645844057869e06d41a5403f85160d2a01ec713155900ee29585f51c0900e601f8a5501fa00e401d803f14aa15a42938056807700fc52a80fd007a291401f803b14a9015e8ce90fc807b00f452e803f14aa0c1402b8a51007216a47eb8bab013100f601f8a5506a228d41b2803d007e295401c835d0ad2291402b90b114a10d7601f8a5506a228d41b2803ba33a00ea1a8c05714a208cc38f831906a211ec23b845f090e28c41b5835d22ea1a645474487807e19ca22fc05714a20c6401f8a5508120d541b5803c86a3015c528871f046600fc52a86f91baa1bec34b876d06a21ba44d48a3907be0dac4108a311eb2278a1a8c03f14aa45d41824039807e295401c83058c2228c201cc351007228d4520805714a226f466582f506090d4601f8a550fa200fc52a80fd86b628e201cc03f14aa0d445ea845f007e295401c8711149a1bfc520805714a2332c182847d1baa03f222fc03f14aa0d4401ec4f5146100e601f8a5500720d7c51c4039807e29543e789c5187a00f401c8e1486e311f434890a10e2e1e3c37c934f08bd0d4601f836514a90bd638f878a807f0dc466582f5148a00ee01d803f0b164acc31c835086e328e41b88a411136015c528803b19c6165451843719136015c528871b007200ec9918469090e28d21a8c55914b90bd602b8a51017f16ac38d8bf502fe02fc995803117a1094e3b690a080af015c2468351148a094c1b88a4d0e0a0bd451a42538d0e00f401c93db1322237c1b88a4d1472)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c042f284db13c62adca1d8d35134e43d204ecc39010b08b404e807d00620214a06409d95e6027401885e5162600d4735409d8062035458989e313c2333443e8665013a1df427c8a2a813b0354582822d15ce2bcc01885e513c620040bf8ebb1626027408789e712ea27947598a2302160d743ab80351e222adc2fa867510821f9c24c410b81aa2c141168ae715e600c42f289e3100205fc75d8b13013a043c666866513ca3acc69a892d02160cfc238844d09b6370a19fcb131446455402f88a882ff113c2fe8dc2821f278448389e3100218042ae816b0b99042e4968af30062179458989e3199a3084075866513d2218c4f2809d045a3aec57380d5160a288c085817f1545042e1a8880116b603b4424858b072a1dfc1f388e905aa21642af810f021610620bfcd35006208b475d8ae701aa2c141b785b7067e2c2c238817f089a1a0ca1d87e90d550cfe589867f22aa1c04474830911bd0c5e0f782b50b1508b6018822d1082306a116c0d50cad021604280d58062035401881c5045a2b241b6803111ee2a8c5798ae727c238344db84db00fa2b62116c031067d049e8ae85b7001211842518113024e19bc2bb92df12ad044e2d883fa806308b436f8009026623dc551849900622fd42d5835506da4cac55b8ac90aae136c573852b19f247ec06b862d129e0da44528863062e044c35d8ccf01d60f7c1d783b11e660d4c79f8ad8806308b447b80310dbe121c2d8932300a2128a243c22d11ee2a8c5798009026614c424f84db0dc22b9a116c009103608b455184870b5616c424f84db15ce18ac370ccf91591121e36f87e506da195a1d0c6a1228108b672a8656806300c472a88f70cad00c63708aa30dbe2b243cd8031090e2f44116403188fa4ca49ad8031105a0e84028479b95e6002436f8237176601442ab86568dc30024709909309b62b9c24f8af321162ea455146df8e4e1c8432bc0351a9519163c88fa911a21bac9944487801204cc26d8ae70a5633e461c849e87f31fcc6f443cb961e2c24343876f1d11053e3f9808d07f2045209cc139026617e40a7424d91c6162a0a7c743049a1e6c17f80351cbe275c75987af0cda2c5417f8357029d093609c81330c5e0932132c1830e6d09361328139026618c431a8a0f049a1f5c01a87431e7227544eb88f913323e542568e5515322c540e58359029e336c42442658e8604e41268265006a04cc31886350ff2195c3eb87fb141e08fc4eb89db1332218c7ca900f03aa12b414a820b1caa23044638a9909ea121c0e582f705960f2c20b4265849a1f5c11f8139026619fc58a87530e022d1c1e389d513ae099469a8e1d1d6637dc62e8cb119aa07fc32286350ab224bc27587d7135600d436f46459c3a14c432288e913560c3c3d686e0849b04e41268fba8803212420d437d81a203642d7413982721fe4004884081870024061413982720df4916879a86fb10041be87d713f22c523ebc38115dd1e6e1c08aac8803018c01a88b70fae00521bec03508021e6c1be838127e51e6e0048401216a04cc3fc837d0c5e1e6a200c62d080122de09c88b7178601f245bc62d101e3eea1c0c6390c5e018c0048132827322dc7dd862d02723eec03e80630c721fe44a0871b070125063fc81c4916f22dc00481330c5e005440d86ff0e421c9c5768aad0ea62ccc8a648b78c5a203e3f9811082731c6c09c455395362b441b0837e8497092c4e043638d6203243e187bf0ad61b2c40b81f7075e3aac3e7400f801e4b420b1c6211b8e18643f7931502c6154a1afc35f06c51c463e1857489230f9494d43c9a62a31921b1c711040a1242195c96308dd0ac6007892884df1dbc7ca900f20e21eac0a880a484db09b4158826e833321d48f4413382662bdc0cc8aaf006a1bcc560427186c6382419591e11c9a0f241ae82d304e10cae19587fc8f1b1d0457b476b8b62200a305c77d0b151796031860b0bca0dd40cc8aaf02662bdc334c03503f5182e0cc8aaf06ae2b022f2c063076a00540cc8aaf05fe04cc57b880f158106669918adf03321794031836d0632307c2048aeb01d62a022f2c24d03332be445b8ff31caa2a6c9918adf047e04cc57b8a130332260c4c28c0318ee23fc4238ac08333018c9918adf1caa2a6c3b5813315ee08fc5098ac10eee181c30587010ac6132c4f1819906a2147c33488230f1a179245bd32309b61dae3b5932315bd1dae3b58e5515351dae560876b15fa04242a88c3907ae304441f8fbb12a120e644086d28ed7035c45b8d330aba2bac3dc8c1f06aa0f1c931413382662b0213bc0e90d8a129c68a876a826704cc0318277107e2bf441c8aeb11ee2a6c4888adf09b650a241cc83915be118441c8adf04ee04cc031883f15fa250438a8a8b1a1611a439f81f715362d141ac81cb13aa276c47c8863174e257c9b28015133e2aba4a0c83915be15f43e58e410e42272c436d32b094520e613b813300c620fc57e86091a4a275440092c911ee2a6a099c1331036210413b46d185562fca099c81b02661afe61c8911011504ce35f8af902661c543488319090104ce35f8af91036022c2ab813300a11afe40d8ac10d7e1b4404546bf8f961ddc575881b1f761a7411f8d5111ee3c5c54d83590396200444f8ccd1c822b7c4a08e0d18820464303905f10d909de4c789df216a2a6c13b898f155e) (ReplayFast.packedGroup 6 0x2bec50986d306ba19ec26a85f30ebe47b456f84bb11610dee0998afb06b60c2c1d883311a9e2204944841322420bdc1bd80ab1bfd0dee24688ad09ea2224185813315f6284c06e814b0df207541c4427781561cc212dc2f700fd06fe3e889bd18aa0e0c2b241559376168a035c4450b6e118438b8691066a0dec96f84bb02aa525c3748277088a05540358a2f037e3a8c14141bf888a11ec59541558e2e11842228d0b08ee141412d81be80d7111438b869106f6118419a92df097616dc13b859100d61a442b387170b22055413b92010b661184222837b066a4b7c25d91071db210ec2f484cd0fed159e22283190bca111438b869106f6118419a92df097616dc13b862700d701c403580e10fda159c74546278e2e1a4413b92010b661184222837b066a4b7c25d91a90dd1179634882770f911646348844504ee0c643e44567a22a12f2292c62d1f761fd497c8b80888b1c5c3488277240216cc02885b108c20cd4685837b0a0a149461b8dc70af203840f483730889141613b84610e2e1a441bd84651d161414a8b45258e2e1a4413b92010b66118419a837b208e4b7c03589a084ef1f1c22285251256159c02882770b620dca13bc4610e2e1a4435882768acf149423083350e2e1a441bd85b325be15ea292c92b08c20cd438b8d0b0ef2164478387c70a4a53740348ea28a4b1c5c4958461066a342c3bc85671e0e014429284a6888b1c5c348847308c20cd438b8d0b04661de2220c7170d2211f44dd81050206115c22084448b6f1a5448743cb93fa0f2a2b0c1610ae615d422e80e100e901fe03f93928a1b1b4c33c44ed83fe127e7ca8511093b12c4137449b971a2b92243c79d10ea065e20981970835009e013802b04ad0e6e5718085297e2c2a093c009024e2b8c5af808516160e6c8728a9e87370214585883f20b2002457c85f50fae33e45624127824e2a7c486800915f22c2c2fc8486824f439451f87210736049a243cb0b039602145718b910cea19ec31681390a361c842d3853d1742127487492010d2a525a1fdc5210bee3682175c57901920baa1fccc3701c61ac21e0cb0b1f5e3ce21cfc4ad0bfa172a178c2f10a1a26ea1cac5a5275d0de64bb85750aee139c313818516d90d263398938867f0bf43ad42d58c862f9c4798c55062e173414dcc5f029109c655f8aed18022ab20f0ca9109da2a720d8c02d00521582087c1b10755042e33886170a3635bc8a24085821616540858085021e0784116cbab11a10786042810b021e06ec0bf883d0f7a450a0ddc78f0f224da403480171e1e4d3c4dd92270e92168a0bfc06902772f2c24289bb0692168a087c6091cbe18244ec89750272185c338851b010a27540858009026614ac400855b088e33348a284670e3608dc96d410b810a0024099852b0c12043c09c810b027644fc4ea89d7139e27644008ccd11e625d42ae85cd0cea185c21180ab032636a478585d5153e2a743a983a282771a74042810f021604e400481330c12397c29586090aa227544e78801199a23cc442855d0ab637e42e585cd0156131421084530d0e05ac427892111d2229c186831115262afc6308148821716dc0858085021e04e400481330c120ebc09d94312826319409b91ab11e6273c91f413b8c12216c4b781390c120f1c70488ae821702140878139001204cc2958609251e27544e789d91002333447989750b9a042c0bf89af016a04ec34e8139010a002409991fb061a043462492ad20be4d04427417f82161a74042810f001204cc94789d912ea04e430489d5199a200409d91fb021a050e8a28c4914de3a7a09dcabf0e421bc2085d019010a0024099810f027214ac94789cf135e04ec2958609251e273c47985cd016a172c4ec897513aa20044eb8e5b110a15742ad8423268205a40c984210216212444488a709ea184404e877507c20b5209dc085001204cc08781390a56182494789cf11e617342e589d912ea2754666880102fe39f44d7801506120fd409d814282ff19848a28c491d3e43741bc8a6e82870d34075852b0c124a3c72d89d5139e276469a8801199a38744798975110a156c86394cb2566172c2e68423268210843308aef15da343c0c984cb048104ee1b7836d0285043e2d5813b021e32ec0a1cbed010a0024099852b0c120e7c4ea89d713b2276c4008eb312ea218c5d68143078e4b2415c84ed1521050e3048a93154e280c56181cb0e120bfc3a980770cf609c43d5413b86de45240878e55010a1bfc00481330a56182401a90191cbe1d0c4ea89d7139e361c69a8eb3133223cc2908cd70f562f34354897f0536379c559900f0782075431a85cd01fa050c09d8038821f23dc08783551f0d043e0428009026614ac30485510ff2043c3f9831507ea24f461c80510e4216ac0bf87c3037609da0bfc08507ea0c543f98009026618241fc8e8f06d21a4c31688d10206031c1a9813705be46ac0f080a2821f30e430480850012397c4ed88630aa200544a694311292333c4fc8a92821714ac4ea89cf13b2200447989750aba173470490b30156036a06ac8db00c5021606a80630272021206ac7f90f0644fc4e78be713aa20040318551004604cc295863301aa31645d640d58ff22104832409d815605ac0a440858c122192018c22d15ce03545828031162602142d588031616008c24d8121013a)) (q (ReplayFast.packedGroup 6 0x31f41ad8a13039631fc2c58559112a02246718343213603d2044cac102662bec1c189bf18fa271c63b80ab137a2f9c47e81290afa0f9c4ba81cb18fe156444a841909ea25941ef848d15a21fbc3fc8adf01120b1c3168e1b221e185220cc3c51ad24ba407a434399c61d7c07a83c325d10b1e18a8e8f0d321a5c2778103268a0d4a094c0ab15820e0c4de8be711fa272443189c718ee12345688ca1104620846318aeb0c5a1db40948a9b138204cc57d8a13058e2b7a094c0ff025226ec78793631bad04a607f83151dba168c241936320760d4c78781290686021c7b142c786b622040e58ce31efe106407583c3058e309437c81d11375143659694fc8a0b0f945eb91c71f7d02ae0558ac089b3169487441918e26095a0b8c7b50d46004a044c08902c104ae17f81cb18d6333c1d788710f66360433d40afa6821142055caff0322064c57e813315f602ac7778ad106b62bfc34380af0e0e2cbc3b787410e8a26fc4e28af710fa2dc472b8b57043a04ac593852702e112ce3498b4882e30fd418a8353241e1f240b8869329aa040c1a4d1f1022a3bfc0d4c9dd247104ae0558ad114260c24186830f07ea0d4c0b882730e7a13e42138349096502be0998afb06b6284c057830f09b102be0998afb06b6284c3838b2f164e1dbc09584d9137e2714290851f001602bc43e8eb316e63e5418083c5035113663438707165e1dbc09589bf138a148428f887d16e23e5439a8e5716ae109c25981db06911356187867283273bc40c941b5836a18f42c541b5937e26f46158be7036a207a243c5b308ed082e290915a838f17cc2b984da832704cc26a8afa811304cc57d808915fa064c3e889bf1856071c5a28ac0838f02243a18afc811304cc57d85690a4e022457f9153038e26f426a41c797ce332c62d88230b0e2be41ef80eb1e1d0226560813315f6082c4df8c7b0f8e1f0c2a8808901562b443e3820b038e4c640f381e507ea121a0e3c9c51d66071c39f806b15f208642db8aae838f04cc57d89bf18f61f1c3e1855101132bdc45880890e8204046b581f7038e06460c88af8838f27145b889bf10fa1dbc651821d24fe071c0fa41638c46058a105c13315f61f34591820a89ab33fc560433b830600720a7c1b3029d06460c8862d045a2bac0998afb06762b0457e84d515a20c540c987d1137a332c4df8c2b09b203ac2c38527168a28cc31d44d982662bec19d8ac109b22bf41e384d515a20fd418a81930fa226fc6158f0f02c228cc6b98af689b304cc57e8afb03261f444df8c2b09b6349226ac33b02662bec0c987d109b226fa19dc7eb032208b44ee84d506761234568831506a606dc2c092771bae1bf408a869729a90cee282833b04662abc11c821d09aa04cc57d81930fd6064411689dd158233fc05589c515a230f4368871305fe093c1028af70d2221443974505847213540998afb03261fac0c8822d13ba2bac3168ac101562b4418a834d01d606dc2c0919f24ee2b7c32a8b1929aa045226ac3f509a913666158afd187e33dc26d806b0c7506460c884d595a212360558ac0832304cc57d8a130fe62dac18a83f50222390c3c78017032204f4575848d13ee0d4c1aa80eb035e03ec632814f15360ebc34c884503964c545608e8f09821f4429389bd138e27246658c7710c61a946b48400891b04cc57d83151c861fcc5b5878f002e0fd43b6821d046608e43768aaf022a13bc38981af069a0d543ea89c51d6630f46f3878d02662bec38991e91c2a146c0248464890f05c41a9447782c24e0c2b0440b8e4a13621dac0df06e50e4610e887887130c54040837b84ca0eb214ac535123909de3168be884172be403588b0835324d4259419382662bec1ad8ac082e31fbc1d283ad07aa1cda078c265074902ae18583b106ea02ac1da8aff03260f841f183df02662bec1ad8383137e31f41988d4f138e25d42ef8a1301e2102c17f82fd02e22abc31681a9272a2bac3b6820b0da60bc42a9420b82662bec8f68a130cf62cb40bc8543091224744b385550c2903c618583b106ea02ac1da8aff03260f7c1c189c910c604cc57d835b083603c4316866b0cda4e543b69244832704cc57d871306f62aba0b8c40b05fa064a078c383137e082c0558375076a2bfc1f083e302662bec63e8d4f03ee0d6c18583b10662272443189c51d66240c509841b02e203c455786670da61ec459c873f0ede2be4348872e81e3106c0e58a9b02e21a74509823f03c62be407882a3052a1eac1c8827710e903c636987b10f66121c62f88c301e1082e05583e107c604cc57d835b06160ec41c189bf18fa0cc46a789c712ea27147598a1315ee081c0c9817108161b4c95e41939426052e8b4850c81570ec40998afb06b60e0c4e48863082a0c2c4df8c7d066205c46c684132512353c4818a13071637fc0ea819301560b040a588ab115a2314244848d041614743b98096870704cc67f8afa86f704cc57d870711622be403581e315be494454d41a98afa18b456883b102662bec1ad8fbb19fe47bc31b89bf138a272463e89031d66218c1bd83df07c21b0c9ca876d0352106c0e5866b0cda2a6c92291e90e0e22c455781e315f106a656883e102662bec1ad830b076233fc4df8c7d066203244e3897517ee47bc17f82fd08162abc1c18167225e154c56f836b009e16cc0d443838266) (ReplayFast.packedGroup 6 0x40c5d0859f055a4472090c6330a6239ac4f388ef0b9617344ba89e3113e091419c86750ce205a47fe84c3114e0d42089c07d0062035408787ef00360c542f881610b6206d4037869b087e13a40988158821f01f401887ef00360c5406a85f10d2224444e585b10e4221b206ac07d00621fbc00d831502c603545bc853d00d6044a06ac07d00621fbc0878b510d32035438d8a0518e20fc48c783892971043e00d932300c602241ba8633021e2c043348ab2821f035403e803100c6022446d810f02a6278463d89e51d6621f4483810b03a2006c2a88121154e2ac44ff877709961d04485824703261274121410f93c221f40874153862a0f541cc873706a5048603e80310fde018c18a88db13c227a443e8863021e0ebc1ea8121075a0f7c8138bfa8243006c18a81f3070614f4986410fa032006c18a81630fde205c786810e81ab01f4018808900360c5410e823903e208ac98691530a7a03540858063006a236c9ee8b4f13ca22a47598d0282171c3c58087091561035603e801b062a00c40f8930d0a7a08e40b1811280fb01f408587f900c6048404480630e864cdc4f0881f106a02242fc8d29139e2f9c06a410b8ff2071400d408b93c6279c66689752566185a03ec7f90ed6006e085801b00620214555807d062a022c1fa84db02a604e403e83d7010a1fcc04487431e9a275c4e78eb311e608642e68ae3026e020c181811482a702140858aab00fa02243a18f4d13ae3acc10c81408117006c03e80630062021426d8b63011505060a98ae281172194031401b828200d43f7810b00fa0c5404592a914ce0e84085801a8117050401a810b00fa02242fa8391091a018c7dd881f08861044084808b021a4fca208c9e712ea17d403186170117022c3ca85e315851026047808d03710e460a087ef00fa0c541818391074320fc1fa8db106d2053c525439188ee018a1b4c83f101d0c0e03e8954836325b45f38035103d05b6181922a828305044a3848c82831afc2be810b00fa02240a980352032123403186330282074495485f5088614ac40f89e313c227944f488011c3a23a44838eb310c606c48d585cb016a05b43878cab09f2109c1d0416d95862ac45e683570e12320c0b682948283054c24685ab0fde042c03e89bb06d24b0c156869b0822198c21c8b310a124bca085c07d02820e44246810a87230db403e8089062a30e41198f81081227dc1ef80eb00c615bc23b8adc828300c4042839115c21d4c03e836d09b61fec4ea8ccd1c3a120442084b702811206018808507222b841fa8f8115c619fc380836d062a0fd41a680eb1f022b8c4fb821d1ada01f404486dd0eda390c46892b315b90e46018808500fa02241b683150f960e4426d87ff13aa3334240834307ea30e41a6890915b9120640d8841131d0e4604283c71579042e18a808900c61fbc01a87930902354461c872314ce3eec32e83d711b6279c4f4897510c6042c55e8a0b15c62b7472a8245152e03ac3d383911bd9042e4f3897513c2241c4f18ccd100235b404485f50b9a172c2ad8671026e12a4223851b1caa06e408584930a31120604480630c6612045708a0b15c600643808c5910f24f4c12189e313c227941d182fd1a6a241c43e8eb325a6127a240c063011218cc01a8443103e278c4f3897500c617d4319836d1caa1c9c5fa86750c2e36a43ca8a9c88ef02140188035062a0224295855108ee165438d81531f7612041b6840901d6091445e8abf039e33e2240c03500a24fcc2fa8e6b13c6279c4008ccd12ea370c223810a82a71c6c61c815288ef0c5434887150902006a221c0350a562b1431985f519f22a7c47b852b0bea33e454f8b010de639545594397805200ac19b4383a03211dc020848d1f761f2c1a188db13c221f40ac87ef062a10fc1c1810f262a07b41cb834b0fb60dbc20c84b4821f00d402083150fde205c39f8f53021e0e9221fc0210a8217c421c8573100a15e20acc041091a3eec3e5834308ee236c4f28eb313c221f4483865d0f2600d418a87ef0be62034311816302c217c434d843f088605641d582e104e606e428c851b0b6232ec27484690dfe1ec45cb8bcc82b3022409b801f0b9a05642988273172e2bb223bc041062a1fbc23b8dc70c46058c1e985f110261a6c15783ab02b2007a23bd01b062a1fbc4088f9f1e1a11da246c7ef107e176223bc5b11c2615ec20cc347258e0e0e34d85f086bf005456b434380c62c4214ac4b1095a16ba0dacdc708ed06661ad923083271dd47304177a21e19d41a88179078a0cc20bac2050b7e0d7c19781770a5904ce17f87071712106c0cb81c90da60662094c6710b0613cc3604089958202240c98afc81eb0f1c1ad8d3d0fa22744307860d137a31bc3a88be702ea0d7447e83e7036902ae3d6830f052902260998afb01562b041c189bd17ce23f40448af91a4229ac2ac88cf0b16247c4e28b71137e21f42468ad1103603d47dd812910420f7c18a86870686106428e87071b3d147611281db001a355a20cc23f0e160dcc848434382662bec07f92eb06a62abc10e870b1b3d04a605580890f022be207ac08915f22b041c189bd17ce3164055408995820e0c4de8be70156206c0448fbb11b5022609483df01122a6c07f8f0f0a4502262be80ab02520f9c0998afb15820e0c4de8be711fa271c4ba8c77137e))) (q (q (ReplayFast.packedGroup 6 0x2a5c1d881cb032a04d41a1883f0fd608dc4088aab298a00d439f82ff122a228c16788f90cce1b4a033c01b0b2a16ec38d80b7000e00543e5806715ba3f4c54b83b1039604d433a834312f208dc94c40678b2a006c09080310b760f5c0038015016e0c2c033883f00c63eec4ae8cf907ca06c44fd882302da4a6c211854c80cf165400d85bb07ae001c00a871b016e30445f68067019b0c2c54c80d707624732033c5bb07ae0e04003801506161f2c5f690e3076233e488f8a9105fe019c48a896112e22f7c26b85cd1d3e0f841c286d30e8e0804459406787620c2c40088f90ab6019c817832e816f006c003801514062af455f8b15010a14a401881390012022441f87eb0bea02dc39f8c11154e0bfc0a980350b2a2a4c70481cb12e225cc4b688a310023acc3f085210aba156c67a868d0d1e0334427415380362af40428031027220fc00480890bea30445538007002a2afc2948b1514062b1465b8a931c1225c4179831105c904e658a8abf00362af4003801500c60f947df89b70ca2278c4f38467199a25d465380eb0272008c0448e550bea356209cc36d0e3a26a200dd323003504d61f2902c8127001c00a8aef153e521471f401b800e005409a801b08d2406c06a8009011220fc0188093158a2acc093835714862c02049c03102720dbc049915d04e1024e2fc8007002a30fc4e788f313ae3acc4ea8d350dfe14c488b85cd0b96335c0a2814701260c2c47486890d1619cc350887517b639bc22f40938bf22a9c3908ac307b2137426284210125006e06a815302b22a4c0e58aa7026a2b143848a0307022fb40288007002a0024044887f1322006c561951d02ca245448c88d9199a38744ba8bb5126e10c42c3910f08d603b4120828b0e55059617f8007002a1aec4e183df076e297c018415982a60e045f68051026a001c00a830b07620594004808902b214c400d89ff15662a4455881cb032a19fc5bb88e9171626444ba891508da443c2004165800e00540318fbf205613c20acc15317da014409a8007002a00240448531003605640adca9f084a2a720acc531000e00541d883810396333c0ca8c8f1322245448c88d911f233344ba8d11176a10c4085910f08d6161c076885d051605920a9c051026a001c00a8abf15322ab41d88ccf122a006c47c89d315d904d606a8007002a002404485951c26111441f8031027217e45238271139e14c44799117000e005452389db10c650c409a8aa7199e2a4a09ac0072862005452389db10c60ae44ec897513aa23e45f6830b051a07845e48bdf040e0f840e0413180120222097c007002a00c426d8085076e30fc4ed88630242307ca624121810a001c00a8c3f13b225d454b81cb027219d208fc1c9052d047639a89870e65010604280410061044e7f9803081ab001c3ee40c38d0e072c31783b1199e065448a89171232333470e8eb312ea3e5c18092b3221e0ffa05bc00714f501f61268280803716c439084a2800f030c995836f00fa010418a87f5003614fc3e485b1023a01bc27480070d2a1a44874872102ba25dc25183f102b5001e00d807d0fea16c408e806f01860dbc29f80d5068e15dc05b8007022502de03e804100620024061801b06de1fd42d8811d00de03541a383150a7e1f2438885f31cbe275c4cc81f303e207443a182910cfa018c05b837507b6175c1a983a5005e0ebc15993ed1ac604d43b682bf1cca18fc31e858b11c60a0439a411380fa010401880090186006c1b787f50b62047403780d5068e0c5429f87c90e2217cc72f89cf17ce4cac03183df1b060d047da859d0272208a06ac0c306de006c2d8807d0a7e1fd408e806f09d24cac18a87c9016e1a6c0ae871b23e20fc41a08135018e45442b8809e818701f402080c3003501f618a807d0fe60fd406a836d1ada068c1a681150e6e037e03781830c35035603e83f50fe6006c18a80d501be044c32f83691b8e145c0a783d3143a04d2089c0df01aa01f4337811107ea0c540518c65030a1cdc58b40df81aa01f43f9801b062a058c33780df022231942a48185003904460c783dc81ab01f43f983f500360c5408985f101aa04440818439240504460b0811129aa00bc21c811e82231fcc1a4859a81ab01f43f9801b062a17c40b080d507ea0d341b7897706f23b8c2bc87db0872044441b84ef1495044e03e80d50fe60fd418a80df02260d4c11a8f3f1916060c2a4801c822701f406a87f307ea006c18a810f13ee0dbc4bb81131dc6041a089cd7f036e390a087c7f303da3cfc132859a81bf01f43f98035011200c41fa801b062a3c3c34c823916a236ac4fb9287092e0dbc1c4880f0ba609cc0f387d9075e3cd43638743186a4cdc4eb891313322e5c15c40d587ea1fcc00d883f0cbe0da424686450f1e292c24b8f0f055901f600d831500fa00c43f780d50be2044c34b932301be043c0909107025e205c1d583a7055e3612097c07d0062006c06a812f07a606d2097c5b1003504863f7801b062a17c42d88710821f05842da83fc81bf01f4018801b0c4617cc0988fbb021e044c01a87ef062a03542f886970112018c9f985311cd6278448385cd026e10240e6812106de45d406f85b5025d048603e8031021e006c01a813127e6371c14885f300c602241ba8bed024104c603e80310fde006c18a80d50be2044c34b81610b4e) (ReplayFast.packedGroup 6 0x6bca129287010e211495c4087800e00d43b6942b010e0f2c5874087a03226546024067800e2c3c9878b028083001c1fa897d06d643cc020403f822a022c0784031806a0fd418a87f300120d4c0188233045604542a489b101be007a018c31507ea0d4c3f9803f0f9207c411e86ef0061018e0038b0f16062ad45638f4d166e462a01fc007062a0fd41a6835506a6087401a87f30012022401f823d203207b479f8067075a0ebc0d98e430eda018c5818b09156a239c382898b13a9018e80c8c0523fe26fc4e28c2b16e21b747a68b0a807f001c18a83f50fe60024787811502c2031401f8289074a060c00f814f008100fe1fa8f0f062a0d341aa803500120224037801f029e390c3b6942b1a96001c07b92a9012617fc285403587ea0c543f9803f06a6021c79f80a318ca0b7c7b38037006a08f4348806d0d9610dc0624035800e00fc18a83f506a61fcc0438f3f01460b7c7b3803704e60d341aa803504660974366803107961db42308062810f0c541fa803f06a61fcc04381ed05be0e7408a40878fe60c541fa83ad0306288401f8087011e0c541fa83530dda00c2047c007007e0c541fa808704ba1fcc1d6835300121524033823d01224b62043c31507ea1fcc1d68183075e00fc1a6835506a600d40048087017608cc11582590a920f7401886cd003e005c28b8515088e03142d1840b0012206c3158f73000e221c59a8ae4810f0c541fa87f3075a00fc1a980cd011e021c2a48a83081e390a043c31507ea00fc1a9808f0fe60eb4787869104761b1400b8457010d023e1fa83150fe60024047809100ce08f43c78691216e390a066c31507ea1fcc1d683530012035403380cd0122472c11e40d5862a1fcc2a4813d16dd0336003831507ea1fcc96c40bf85ce02de4ee8e42807f0fd418a87f3001200fc1bd83a4807f00fc1fa83150fe60024045809105c6390c05b83a713ba040c2cb85990d260c7c25e8f6a816f00243f9831507ea00fc04582e31c860244a6a87370d2601c425e89dd0b2e16647b54093800e381a045c115051201bc39b403f87ea0c543f98009010a0a1c01f4085a752019a031c7d1137e21f461580090112397c2ff8743174500fe003804107ea06dc4688a4b006100d601f8035257100fe01f83f5062a1fcc031808501160454171859a8117002439b806f03063bfc0514085800e1db458783f5062a0d4c1a6821d15060d543c78b0b130202c2031c03f07ea0c543f9800900c6019e1d2833b0759018e003803f05c6005c28b8041908a203a01fc0070fe6023c02081b7007e390a020c3f5062a1fcc1a980411c860ab40d981ed0b350106003831507ea0d341aa8353043a2c3c3f9876d008213bc1158f0f156e2c2c3858f4a8083001c18a808f0fe600840a7803f908a39fa01ac007108900c6003929e804716cc251401b84660c643488472802b03240718c37102e15c412887650d89000e0018007800e005400d85ab197626dc01a8551007e008c04280310036001c41f87eb20b21cb201fc0bf003500d600d80350282006c0208063045a06ec9948ba102fe20f441d84850906041408187c11ef23d8c01f87d92669018e0208035000e005456281270762022c54f81cb06b24c8ca618c811a21010601a801b000e018c02094850116001c9ff891511f215b402885571a21010600d815f26462d8201ac041264600d43678067000e00c4a18801b0b4e503c00480890bf22f744ea89db1c3a218c32c806901160ae433f853d0e0225fc2238a570aee13a41f691a902ae119c654408b803611a40c384951845019e488801a806b006c488801b0ada035400d856d0d9e042c29e85a7000e0024044883f0fd6196480d875d00d22fb45c3862d0cb620dc64f85f30c462a0c274815706a610640758577088e1b3c80c803517da001c00a8067154e2a4455881cb0e823bb44bd8985171e23fc0d3837f0239019e367901900ce022c18585ed1dc20ec415c408b9586501c4ad8cf480cf2fb40338ac3280e0b12033c5390a6e0ec417f91af153a0ae460789151bba23e43a2837f0e710106367801b000e16ac65d940515561c240208b930e4200d49544041800e062200dc0070036010401183d700ce022c47b8e550bc1022e00d804100ce001c00a808b073639544db408b8116019c08480070036010401183d7021a39543a7408b810a00c400d8041004602240338007002a02dc3e58381011652fc1a1408b8bea3efc3ca85e280cf006c00380150082008c04483d7016e0c2c3e5806700c63eec0908fbf012617d44f189e7011623a44ba8bd30cfe0c1430b40678036010401180b700ce0db4066898f107e04ba066c01b0082008c1eb8089016e001c00a811315322b740e783590199044e0038015016e0ec400d8041004602241eb830b0702044c5058ae3152e21ec57081cb06b206543dd88bf11d21c0447f886316d22dc44b883311712132c0a54113803602dc0208067010a044a033c007002a008c04483d717da04d42fa80cd0702019c67c815b1521019e09a80850062001c00a802307ae049c52f83df0616019c5ef41358046001c1eb801506162b8c54b8aab0762333c033cfdb1225010605b801b000e00542ca806701120024031804102433b7c56e40678b761c6c0038015016e0c2c00d87cb0b2a019c2f985f509b6073c2fd8a0b1fa6)) (q (ReplayFast.packedGroup 6 0x11bc49689330d42088c2704035806a01c402d407b88622afa02dc099158a2b0c381951d1bb6501c59493a51bbe26fc4e281d318f63acc1d1805b1bce430a038c009013101262fd8848806b026400481c5158a280c0988071009201ec04f8aa705fe00d455f8b150a621f544e289bd138e27247598c3d199625d44318255032210c495982210db247a46f382a3025205cc2fd81a10da500d603881c5013201ec04f8051154e0124004858d043a03fc01a859f0b4226ec11a88d0813f0124098809f0132002402787251526072c3ea89bd138e332c63b8975022e046407580c901aa08dc55e85f5132618b405e859c81ab2afc58a84311c0619e203dc071009204c40e28099013e0024249807b0faa013c4e38a9318ee25d40e58117023203ac06480ed157e035467685f3097503b604c81310b4a2af42fa89930c5a168c05ec0bd137501c609881c50132027c0048ac500e21f544e289c716e225d403d872501da16b42d28a93157a072c2fa867b0a36418425040ed938e25d44de8ccb157e2c54218834508ce2af425085b30a36354c549407b838a026400487d51392218c4e38975137a332c4e28c3d0d3a2b145018131154e0bfc03d8abf162a10c49598bb508d603e42d98a93039631ac4e18937132610f40768679221e21c414585f91af20f4207ccabf0a622c5404c87d5138e25d44de8ccb157a03542fa803b1d3e3a9c85984b9021202a4818407b954e0bfc0e2809900121f544e48863138e25d44e28eb30262280c40d85ad0b4a01ec549810d157a147c63589c303020f7c43883af157601fc3f989f71e7e33ea038c131038a026404f8009158a01c43e781c5158a27147598b7100f6146c834407b954e02646ed91e880e3026400481310e4a44e4253851b09c601ec55e8b2f0bea0d144e38abf12ea19ec03890c8813f02642238461257e2af2038c725013200248df9139013e129c23a80712a2e138c366807b041e2af44dd80f900760324096405d9cae36744c48e1d18f6241c43e89a50d521ccc5cb851120e21eac25880a503aa0172160c30b2a15050e34c823908e5017e317814280bb0b0402f405b80ba016a146c1e1051900163a1800486331fbc60e43118b76198a182c5bb0c4900762dd801c860716ec25e42f38b7612fa044c5ef01110b962f3808885c717ac044415d82ba022216dc61f01110b662ed8088859f186404442c58c3a022215cc65301110ace3278088855b2244044429d8a8a022214bc53f01110a4e3f68088851f1fd404441438bea050a0a8c0290949017e149815080b7016c02f4027804e212a0fdc77103f50a3698190ae8497092c8254289862a174a143c54109d10a161ad84e4816302c40664271a4ce0332136c52b073d0996014837c8463107c11840ef82c20b62000c00101dd0976016885884b300ac42b42518f9a0332126c57d0729020618a8080848b1c7c26642418e2e119205ec695017908ee3f98a1c846f14f426c41638636058a01ec03d0189085e34c8b9c841b181405b4201a67e02620f0d2550199073e84c835e839b4ff41a141c7963e02da0e2cb21013107067e2810a8377013c0dd400986b63f1c1aa83671526071458a804f00124ff40dd872929fd06ee38f81ba80133f1c1aa8009158a0c6438f84cd1e2500260e2800910fe2afc0e08b1506aa2c8c4df89bd1996161c075834f06123f6a0e2c36715260bc47e341c19f8e08cc59094ff043a53c20ddc233063229dc13682db1e2506de564835b019906ce3b8808f011631645db8b9683631a4c34a8102835b1c1c36e41a7811e042c3848164834703343948b0a800f001c854418f800e0ed20c4c0070935061e00388c88307001c4694053800e014a0bfc007035905b60039126819f001c0674169800e1f4a0b2c00707ed057e003829c81ef001c07b415b800e51720acc007051d054e00389fc829f001c1064141800e33ca09cc00728a904d6003941a825f001c2c74127800e5142092c0072779048600393948227001c9e74065800e0192088c0071115043e0038d08821b001c1b9410b800e2ad2078c007143d037e003884281ab001c2dc40cd800e2c3a062c00715e102de0038ae48133001c5634091800e2a82047c0071611022e0038b02810f001c58d408591fa0ad427a40678a5218243ff8e5b13aa273c0e581c3100233345f38c550aba161c05482b50ba901062fc8ac8807f30ac004808928622f7201ac47908ea01a44784031800e387463787cf07ed007e01a83f5062a1fcc0048031011a00fc1a9823505be08ec1d283ad1362060c00f403f806202441fa87f300120e2416f82e3050e27dc72183550c5a00fc08180ff13763a3c2c984390082071c48d936c8083001c01a803100121fcc04883f5071200fc1718e4301fe18b40448b0f09162a847dc93371c1500fe01880090fe602441fa838905c602da018c007062a1fcc1fa808b074e0ebc0188009007e02140f987c9008209cc0878035010e2c3c581848b156a019c3fe876d13aa390c69a88d1092e513c10b8098810f001c18a800907ea00c43f9803f021e27dc04583a706aa02140f987c90082149c13981e7050a03ac01a857f02220dcc07d80ff024a50942a786bd250e301404389bd1c86332c31685868117001c18a800907ea00c43f9803f021e27dc1aa808503e61f24020827303ce) (q (ReplayFast.packedGroup 6 0x3a3a023c60910563822018c743008e02d404580cd00620a8c05cc0df063100c605a80cd008e00c43dc830901161cfc04c830b06be1fbc04c80b7012202e498a80df102502fe0ae80c681731fbc1a180b919f218b40c38633053a0b149618b7905c61a4c0ae40b98be6044a023c12f008e18b405f8031016a0104184808b061604341af80b913ee1fcc7218a3316f24a82097c0470c5a02fc09880310122072c3db8309016a022c09780b70bea026418591fb06be25144a78bf70fe60fd47218ba5114a25bc03d876d19c619ec04780eb0f423642097c2a30136007a023c0bf00620c2405a808b008e14f404c830b06be007c96183f503620d3404d810c808f04c40188047012102fe0988031012202d4045873f030e02fc023c0b7008e035c04c40bf8122061c0f387eb06120a8c1fa820f1f1228cc5bc8693025e08bc05f823c845f220c1179107022904be1fa831905120d4c09783d5101a46a425d420f82c24c6401081e5041e043402b41e78262072c06685f91cb60edc0d34031816a022c39f8031016e0ae416680c106120a8c0d4c7eb02620fd40d48f8902c24c640b181e503ce49c41a9859b07aa03ec00e41a98d221a4c34a9175069a0d4c1b5823d05ce06a2166c3090a7a16a46118fd701fe144c04c88d100d20c2c1a9835f05be007c05192c3262a118c15e42b9806202dc05a808b0e7e16cc230874301be0af40668319037a049a151c35f06160262129c9bb1db900c639f80310e86033412985f30bea0a4c12cc0df1021094e05a8743019a00c41a1825305461d1c12c425f853a097a151c7b90f6e0c2405a808b0982133c26484d30ab625145fb8be7171e25bc338810f0c660a7412f808f000e2ee4750873d07be0d7c145c273262a0e9212cc28b013203343dc873f06160c34187835f0fde0d0c06f81131d86204c4f189e1262a2004483825905890a2e06683430612022c39f83df07ca4bac1af80ff0fde0d4c10e80df0226204c1e993150ef2139c16286cd0d9618cc37f869110f2023a018c03101321fe43dc87b71cfa069e00f835e806304c42fa82530f720c2406687eb01320c2c186830f06be0fd407f92eb00f640ec1a9810b011e0d5410e87470e8a1c240d38031131225845fb8259a99615740a8855a84a7094c04c8187018a03c488f825905031d1c3a2835084b3061c062911f061e0c3405a80f10c221d1c12c408597ce3154042425986160d7c187830d019a061c06280f10e7e0964098825484b31ee42fa82950b9625844008ccd20be156a12ac187018a0d0c08988db0be6178a129c187018a1fe4129835f01320f1c033801f0685094e3db830b14fd0886149813c83af178c04c41d3800e39920e1c4a905c906860ae82d90d261f220cec6332261064615c82b3002d011e29585f5008e38220b9c2f1012104f61729499011104ee7f08e6d22ae0b8a096c5b318e504a608a89dd05c5045e0e481c30ac903e69ac8e8e81db0f9406d89e11b91036e1858903120e0e2c6ff80fd04fe14dc41440b58d3a02d206ac7170de903063a180cc817b01a43c7822d027502d63a0808a80af015c060834e80f708b48e5883d234a04f400b407195e603341c98ae680830264098807100f62b0c0208abf0a620b72020c035008204c403d8ac30132002437f87cf137e30ac91f8ac90fd61c7c23f404180f600d40388099001204c4020862d162a270455e83b3017a14ac166404181320024603807b006a01c404c80090262241c05a80410fd60ecc48e8531157e284423f40b581321b3c70d8a93013e2afc29887d1137a271c6658975256610c43388e9d015a10ac4d740ad89e614c42388933113203cc86e85cc813f11f46ea852280f700d404c80090d9e04c40358abd0a5600ec2fa87d1137e26f44e38bf7199625d42ad809f0ce20dc455f84310152417c279807a813f00d41b88b14809317dc02440718132002409880710082246c56440718132002405e8071137d01ee2fa809900762afc58a839311da42cc23880db111e24ca038c0710f72026400480350d9e04c45fb890710fa01ec04f873f00d60ddc55e84471a8d027e3f587b90f6e026400480350262027c05a8abd0076156c056826d095a2c541298732815b111c348869d0612026438b83350876342c06a8167162a02b206ac7170d2211f469b89f2815b02b43dc8e1b0b96036c258888d124e114a05ac06b0069027e06a803480f702645618201280e2ca48d889bd088e332c04f85f30bee17d455e823122ca01ea04fc0991652271475981931392218c4e3897518f61edc35481d7236221f448387b9140603e404f85590b16249447180b501da02942e5873b24360a0205ac90717ee1ee405a80ad2a0e02942e7409f81322ca44e48863138e25d43dc87b71406070c31a8d5d0cee173404f819d02e503e659489c712ea46c418980ed01f212c4256800e81f321f448387b90f6e1cec1c385ce81db11340c088a0817b1f4404c40718132002403880bd1ee22582038c03500e22b0c06ac1310bea01ac55e40bd826218c43dc883280e3147c09886310f721edc04c800916521c344df89c518f6241c75980bd1bbe1ecc59c87a903ae0bf427e85cb24ae01c205ec69d280d027e17f82f705fa026459489c712ea26fc63d8ddf0d4e075c10488c109ea070c31a93410cea01c62fd825880b7) (ReplayFast.packedGroup 6 0x26fc4e281ff040e241c43e8eb30746127a04dc5311cd60ad432685010a06258a027c9bd17ce271475989bf10fa31ec2a887711042236c31681a513824f7c34087410d4e2a1c5cb8cd5014a0b2c49140378e121c1c085400580d61184392809b0046001410984bb019200dc0de86c90e7e30dc3b0910703ee0a940b380e1009e023c04c8091018a1a1c3b780f101d204c40838c6506bd041e1d88195066e04745c788f481d3037c1a18319102a0d7c5ae8292809f03840028213097600dc23087250d9207dc07480c900d6026c495804f0fa226fc4de8c7d17ce0ccc184830b1f12000c46d8525295d0386004806b0136008c090403780d6026c01180370012048201bc0050f7a084c2db84bb0d26038461b8817075e1c9423086cd03ee0324035809b006e3704027c041038a2b145658abf17d61f5201bc7bd000a084c2db84bb0d26038461b892b00d6026c39284610132061c17588f517ce236c01b8342800b01ac04d80230b6e24ac02781070976000c8838771023619f43de87c50d26525c0918005001a023c06680c5021e17e462d8d710111001600187d1137a2f9c46d93e1000a4ec2091c35502424a5c4de834d17ce0f7c761412181320d64048411b80d6026c01181070976441c027892b00061c9423081bd04360c1c26f896911b6068c4f189e118de30ac3fd9297027217e41478088820f17cc027806b0136008c001810f252e000c4de810717ce36b482e410f819a061c4324107800626fc4de8c2b17ce1fec727404f826201ac04d80230082041c027811b0242043c298905d165e1c1c4df85c10a150486035809b00462a7c3a183c0821f046c027806b0136010401181070262007c0878b268237013c035809b0082008c0838131003e01ac04d80c50a62023c343810f242604e2027c06b0136010401181070262013c298811b011e1a1c00f81cf230a04e208dc04106c22a7c00f86870e86073c8c28df4809f03141b08a9880471c94035804f0045044e1af8acf0a622c9a087c30b06be1c1c3a185f90a15041e09880cd15e62c2c551853106c22c9c18580bb803e2b6204dc92b0b4a16dc11b872501ca1a4ca4b859d0c5a026c23091650be602ec3b8881f13c230ac72f80ef819a2c2c0db8c6c817724ac2d285b7046e1c940728693292e16743e2800301762342071c1071e1d030e308828081833c3c0aa40b5833a048a050c28f02ba0b8a04ac2b510ed01ee8058098801b1cfc05a808b01820d0c03d8743019a003401bc4610fd600bc392840b0b6e084c44181bd03ce1b3440b8487220e1f14a4b811b01760fd401b83ac805f11843f5808f0d0e04c408580cb018a14c401785b3057a1ac404c80c901c60d5c04a815703523e242b59292812b00840b08f89062a0d7c1d882c0805f04c40628531030e023c08587090fd61dbc343809103963b6c233846d005e008425980a1042a0adc25488170be60252017c091018a023c08587090ede04c40788157005e083c04c80c306bd00be0ab8091018a023c08587090fd61dbc09880f1241e03b42bc8099021a1884061921906be00bc1e440ed82ae063ca5340cb88c214f42d2920f14ae032c08682870a0d032e2d28c2308ea03ba034c1831fad00c62d680ff04a6032c11a879700d20482006c0c1068602d4018813100f6023c3a38745016e06244c486870a5623a44cb88eb11de26bc4a285f50ede03c48c4855d01b618d431880ed00160034258841f0b9e1cf4372816b05920922076c0f108a624a403080d90131036e29585cb235612c4229816b100d02562e5913b0ce901ee05a808b01820d0c39f8743019a0ddc38b804280e702f403d404380861fac34881310d8e0254039815703d2116c22c80db042901ce3f5869102621f2403981e51baa050c37b8b99021a20bc0f54073842a058403980db80de0c1493c40438d221c6412c828304662cac362878f08662e64034815700860d4a060c09901da030406d80b7103602d4045873f021e0d7c3a180cd0226061412a8691053a4b0a0c2c6910e2e1fbc36386c505560254273880d060a01bc0c2821503d20eaa087c53b01db02d404580c10d22036c05b881b01e21cfc38c80990e8603343a387450d8a037c04a87ef021e0a4c1af85f5076203b20adc233112d030606d8031016a022c39f819102b6030440d80df0545056e1af803101b6056c0c8823f011e1a1c00380b701e23a841f289e313c227a425588e91206218c297819d07160e3413e829904fe1d14350867311721fc446684170c7a08943d18878833b0ec404c4191811e067405b415b811e036c05b8031016a022c506835f0516067414e828f062a3a3c6f48693036205740d082e3056606440ad9386834306841488f7c83430a7414783151d1e37a40d082e10372064423c840285470a3c5dd881305230b1498a428b818a061c89542598d2a3baa03ec2cb00f9079e349845b0d8904be0d8835281b702d404580f10e86033409780910516023c0f389e104b21efc08782930fde0d7c1f291090be6371c04c829107621d1406d4259819a022c40d825901720d7a12cc0cd0116096404c82130a750966066881b0e7e0962145c0b500d6022a097c12f013108be3f784c105164112097c0b501161d0c06683590396206c06f831906be0f941d88dbd025d079e0888c58825f01ac04740c7852e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a6434b811529aa0d4c80486e9043a019408680f7040a16cc71d88d712950166184806d0d321a5c1fa811529aa1ba41a9810b043a08144da917e8073015c1ba80410262154400487d1137e27144e38eb312ea016404d8038814b19d433884230a42045a01ccaed0e1a31f463d8285141e21f409290ef1bca04049a08193014a07fc08b830f043600e2052caed141e31eca3f8125123a379482b80af0a7207fc158409b80ae002409887d1137a332c95980eb0a6227145b889bf01360294580808720324bec48e86dd0612087443040a58136016402b81310a62010400487d1137e2dfc0438c7b18ce26f466592b301d6271c4ba855120322474184830f07ea3e241a981f10d3610743088921015e1a9c040852c813700243e889bd1996015c098853100b2160c02092b301d626fc48387eb010627ac18a809b26a6273204dc6cf02620c5474783f51e1e1a5c08a80a7026e10bc2e840598012015c02081310c5a18bc31a863115da1c343e889bf18fa31ec1428a0f1392218c4e28eb306ea206c877819300fe20e402c4097878a14b2044c04106aa0d5c03289f6810307242fd8cec80b3390c3b6809680af000c02b8059052e14f40f2829722a605843e380090ad202043e889b7137a2f9c66588231f920f7c1158a0880b3015c02c809901160d7c1f28089013618cc41189e313d223e443189d3224605cc085409b8136022602c809900ae0d7c1d883e5018a40b404881e50b66022202cc05700b2029431980e30012154407c89e313c223e463789031d521f3c6e7810506160f941d88d4f1bfe0cc41c581d5028e463444490570c2104165698a9523761c0c55482f515a903e602b8059014a18cc40f876d07722f1c4e0847d21624d640828dd71a860c44081805126ad038e0048bd70819029602c809b8b4a015c044c2cf0275016600480570fa226fc4de8c7d17ce332c02c81cf183247cc754948705a620744838fbf03de2b3c21885310a062dfc11d82310135016600487d1137a2f9c4df890300ae0b3c14988db0c5a2c54a5782e307ca520202bc00306ea01648a9808101160264078829702c207443e385270f861544006816d00ae023c0038c59177a278c4f0830f1a6a21f431487350e66042c13984b1045607d430881f7124210d202bc37500b2454c29e8081052e058406280990f8e1f0c01980e300ad020614b816103a2149c00485690fa226fc4de890717ce332c62a82b51046207c3268f5b1f92162c2ac823b13d61a8449780b308e21b5448e40598006029426393150b4a016404580990fde00340b680890c6603e44f189e11a6a21f418a8e8f26b2023c00386290e6a042c13982f10756020488384790aea15dc5d7816307dd03e662c80f9011d02262d287ef059e04b404440a580b2061c062808b01320dd4006816d027a278c4f0890710fa046c29891d511d20c3c05283e707d204a40b7c4b1095e014a094c16f0f0e1cca052c099027a278c062811b0a6223a418791d513d2218c4f0887d1a6a003407883750aa204a400387350e6612c4339861111ca24845cf80a50d5a0c941908412825304f44f18099018a046c29891d5199a1b3c0788f5b085e383a08dc9e910c6279c4ba8187013203c42a887f9059e04b4048835903960c5409483df1efe220408d413d830e236a02cc00917ae016204ad3590495016609e805918320f7c26393150b4a1fbc18a8e8f074a07cc0da806f012a1a6c5148286812b24fc5e34059827a00243f787d1137a2f9c60c91f305a620743e889c712ea26f46658be7137e241c63e8375031601645078aed109a07bc04a878715de162c2ac8e8f0d2e1a6405381850f721f7c0cc81ff02ee10141974185920e2dfc0f4816e80b30b4c40e8ccb17ce241c2988f5b030a31542ac892f0476140436786d527ca01645bf80aa8477002c213816e83170b4c40e8abf18b61e1c298809b0016062a118c67f0155062e258816e827b1fbc167812d027a1694044d165011215d209ec00904621f444de8be7062a3864094411b8786046a096c7ef025a4c540c54129859e1fbc09e931507aa11740968579220e0d1c094413d859e04f2118c2cf0fde062c1e9931508ba149210dc5fb0ce907ae747869903d508562ac81ff0fbd07ae74782c70d2e0fc41f981032692168a0f4c4b10d41046e33a910f0235079e88392c709fd07961a18099018a0d7c0b6830b0921073e55f8643081906ee1b394f681c7278443e89e31a6a022c006816d0ee21bcc5cb810b04e608ac04681f5010e3a1a046c36b0375015e01087c30472015c086871f02b602341f880e2837b2afc0198aca8113441c044410f852e043a03ec07d172d02b682f80ac82770a5c09d857482572b54559812b153d06e65eb91f2811302247f082e2827b1fbc0c5413b85260a5c09e813b0ae506de3dc85ce8343371c0b18289047608f20ced13d159d064614480a307ea0b0a0c7c65904764044468935b1bf5062e06f8814830b069483d41838c662fa20b5c6350b1505563b4815480bb4064078808b001a023c3b7805c82bb27049ad87910f09055603a8dc70aea062c40b41239e620d0a090d3410461046e30a848912cd043e1498811102a0aec17282e317065482083c00d0686023c0038c590d0e328c19686130e66403c31f82c9084e0caa074c77f0c1503863e68de524ea) (ReplayFast.packedGroup 6 0x23454a40a181ee0206040808b03f6042a040d3e31f8e00744df89c5137a3acc5f3887d0ee24efc3d582fd179a06ac00b407d909214b43d540398a56113c7e640378d221c64141804505d2056a017c29304bd007600c8ae1157a1a041ad87cf1bbe26fc4e289bd040e07fc43e8eb317ce005e46d8ec30ee233540d2807c802b0ab40504007802e005404c800700d6023c09880f1001a0014343876f021600dc10c89a5134626b46668e1d10fa218c39a802f0ec603746e3809122ce1aec06282cb126e395c10f80aa800f005400b806b011e0d0c04c800d000e1a1c00e835f06160f9419e8ea1192e278c4db88e9095224ac10984bb0b92088200ec0b9002d005600b803900d61fac00280cb002e002401c813100820054002806b08c21fac34e87d1137e27144e389c918fa3acc5b8897510c63aa400e830b0762353c19880c90d6216cc82b80810ede1c1c5ab8687164e0c04948853900b5020655987130255007656a8acf1552044c3b7870701020864186830f1f2e030a00ac01700d6118401c80410012007400a87c30f8e14f40bf83630b66083a00ac01d002e00e4002806b063200240718dc70c4618844068015062a06a40d0401580821fac11b85a50cb2063c8088309002a079a071c01700d611849388b1d0af20f542d9806f868e4b1c076401d802e00e403583190fd604c40048809101609343e889bd199601bc3e381610ad24acc075801c81bb11842d983f880df2c742d9819080bb1cfc61b873502ce47ac470835080af0c3426a40398072002400b800301be0c640028771009214ec56a870717d2060c3168263021d01260048ac515760f945f7403980d6005e01c808b00ba023c33f80570082005c1af83b1061604c4078808700de0d5c1ac810b012201a406281870a62247447588e9117e26244d188ef120a2da488b80af099601241f082d10ef6088c0a0846b20e220a2024c67f0a6224744c48048815f0514a7140a7811e19fc1d8830b01e203140c38531123a23ac45f8913131223bc5b484d7017a445c26580498da601243aa852d06ba13d443a846d1955012633f88eb11de24744d1898923ae152c3d98049109213142e5406f80720174043808b011e19fc02b8041002e0d7c1d8813101e21fac006885f0ede042c053853d00d202440e584c70b4a37740aa82fd00de0a1c0ab8dab0d3607441a38577088e3bb44bd8985171e23fc7ca837f23860a52053c08f061603c406281870a623f6c47588e9122623bc4cb84d7222e047202ec057008200e402e809b86ae0d64054810a80bb00e40b6803900ae010400b835f014e244c4b787eb013602bc47d88f511e626640458bf100ba042a057c35f076202f404d80ae817b0f848c340af81160c2c1d8832f040e274c0858331030e135c078808d0122072c0a540a9811a0242053c057008200e400b835f01161fac63e890710fa274c085809b02da017609880c50a62061c88b80f1001a023412283a901221ba40ca84971e6e047202dc6a10c2204cc3d2403980ae0104053801715a60ec418580391602285c00481310aa2406402e857d010e4bec3e78b73264a26fc4e289c705da14e429b80a91d662dc44ba83e30602395c233805b184618c4607814a81530ec41858c7d120624c448e8d4f066237fc1c585390b8a04fc2e181d51c361acc44694e6814f00e4004801700ae010480c87d1137e31f475480a900820ec418581310aa231f448e81991a9e0cc429c853703fe1f7c359888d014e1f441d889c7139225d443184d7082a0f842ac8631029502a6098855115aa1c0c3e789bf138a31ec483887d1d662dc453180a90e824b4c5ab40a98e0604d43a088cb093d029e0e486488073015c3f58039013714f4032c073045a02f40ab883d09064da42d14039802e002402b80410262154401c805c804300840ab8699026210c4959846701d608d404d405d8fa226fc63e8ea91392218c4e38975137a332c5768ad30c5e0204298830b1a9e0ec4a4f8533066207640548611111203740e58d5d02ed00e600b8057008204c401c80090fa226fc63e8ea91392218c567947b28fe353c26b83b1123a0bb408082148073002402b87d1137a332c09884310c5e271c4ba86cf00c9005e01c853d00ae01042a880a7018a017401c853d00ae020c09880a7011605840b180210f8e01043f580af08f64044179801704723c3c4fb858101f606bc9d48e43101e0a2408684ff05ae0aa4375880b091e09aa057cdd71baa1db438f86f30215029e01c853d00121f444de8ccb0ad2015c0988161256603ac3e387c3014e00763f5813107ea0d4c0f68f3f075a0f542a4801c814f00243e889bd199604c42188467256603ac041809a80cb1544032409b847225aa032d1b10202048201cc05700ca00e2036c1170cf619e42fd835d02d5019626393150cb216943f5813102aa0c0c0c7831d08aa11d42164059862a01ca01cc0570072031402c80410aa20224367805c80b300e402b80c50082154402c805d8116023c33f8087026214c4078800d00ba1dbc236846b00ca3f6c45f88e923ae26244d18b6913320e8c4b0816506024b4c1374065811e1dbc379800d0cfe03c4184830d061e184435083f5124223340328989134605940c9822480cb31ec43e8eed045e114202cc08b00821fac367808302da016418a8e8f07ea)) (q (ReplayFast.packedGroup 6 0x10403c813115c62b843818a0b0032038203cc009003601043f58131000e1b3c041807901661f4401d89bf137a271c06b8bf7120e332c4ba8a9d0302027457682f508fd02ce03c801b001202cc02040138652004a059c1310e1a1f444df802f97ee03745d8802e80f3001c00d87eb010601e457040839036149c032862a80f3001c004801b0fd61f444de8ccb00821a0416e949f1bca0c245668db900e60fd41198add010601e4010811480af17d4211855b0c5e10c482f80570a8d02b613283330d3e05c2054c30b0a5603c40ac89af120a265c4a280af01ba0472050c8d10061027e4e38975137a332c4df890717ee2bbc0c0809d8bea156c2ae862f08624acc74f88ed015902062338691131a1db406a407b832606042ac40578c0e099a028c9070a56172c02484b100ae22aa024c52b17ee0122026c2f1021500be63d802f14c62fdc34081ab0ece2474187825d0abe0ca49e44049920e157404e91aa805f35f4071402d9a92532a015c6070a424912014ce3710920a7c1e192aa803b00b4014802b249a280a00dc0df0006001c00d80b7001a1dc400e808f005e012402889e313ca200447c8eb31ffe042c1788099012202d48fd804c80a3048c750804d821e0d7a024c687018a061c62d8529013e278403d835e805f006c00e808f0d0e000c3b8800d000e02dc078808b010e091c017857d0092278c4f089e513ce34d470e887d1d663bb46be86a91cae2d5c8078f9519ea1eac18081d509d6047c49688c311c6247c1ae875f041247ac90f80d9078a4662024c0070006006c00e802f0afa02dc3b8808b011e0034043824701e23a841df88fd09ea219c04c81fb0102013417880910396158c1ac80d7132e04648358106805f021c045808f0d0e0034062818718b621e40d993d3048627844f381db05fa25d4017401d8006006c3b8800d003a01444f28eb3014202a437f80cf006e042c17f80490f5d02a60068de7006e042a050c05113c623e400e80030036001c05b80df018a061c054809f8d3a2eec2f981d680a30074001801b0ee200346d680c5006e042c17f80a10f561ebc37f80cf0093146c04f804900a209040ab40a1935a218c050835f0fde02ae18a804881433ab404c401d8d9e000c00d8771001a001c05b80f102da022c00e89e313c22794666887d1d661ccc39a8cf50216028417a80910ac60262050c0b701e203140c385291502160c48e80b303be10ba017c0b7018a061c2948a8121662474059825c803b006c00380b700061dc46d680c5003a0d7c1f288250c660a748588091044e026200ec01b000636b40628007001a0dd43f780a108fa1c7c10b87990a1e08cc34b86fb03d6040c7cc83f10dd1006e07c89c718ee26f45f389c516e20074001801b0ee2037c0038ea11dae043c71a80fb15aa18b414e87071cae119c2d180eb01fe51aa00ec01b003a021c3e6401d8006006c017857d0ee226f45f38ea1010e26fc63d8c67003a3cb44de8be7138a2dc475989bf11b60c0447e83bf2486162c270891f0ebe24cc03a8b011cae10a42758ea680eb21f463d81051ad500760018007003900be001801b010e26f45f389c51d661dc44108dad005e43bc20387aa805f1dc44de8be71d4227145b88eb3137e21f463d9019010e2fa41808dad27be4ec487781ad25a6005a00dc0f9003602ac03a8003000e26fc4e289bd18fa3acc5f388fd077e490c27a81010ee2236c7508633140e00dc0178b3b06120d944c6930720420a02080c7712621006e055807501f6278c637801b0fa102ae03a81010156278c63787cd1b9e03dc38682f5153902ae03a800302261f346e780ab01ed044e089836706ca2cec055c7710155044e4df887d248623f41df858b123e1dc446d8ec31d4218cca438135020b487c543410181f6278c63787cd1b9e03dc046870d153903ee0018dad033901d603a87ef0012000c3e889bd17ce236c761862d0c660f7c14e82c6810b1c3463d8c7d050a2fdc1df88fd248606ac2c586f90f12532a00ec20d003901d61ba80df000603ec03a852b010a2eec2f980090fa238144df89bd138e241c5f3897523e606f460c881d213603641f48c15062e0a6c8d5408581f601d4295800306ea001c04285f300121f440808bd7213638144de81b9183203644d983e905aa43bc082407581be01d4087cbbb05460b6c61b40758fde037c04282db058a4c544098075262a03ec3f78003000e1cfc15780090fa20c544de83a5020a2f9c1ef877127be209a042c0fb01be000c0038113103200241d793150fa213044de8be7021e00243e889bd000604044df8c7d072e2fdc08290ef0a5244bc31c874d010a0d42089c0fb0006001c39f80090fa226f45f38105021f36b457641058006002408087d1138e31dc4de8be7137e31f45fb8375014208fc0468339108e36b454c410184023b4458a8be881f7000c0038add1b5a278c63780f980121f42071ca6306a1037629586012935012638b847d1baa27ca00dc00700360d0c05b80c50ee20d7c2948ea113c6278447c80a901325464047401b803607341ad804880370d5438b801b1f8d02a61af8099024e02d405440b98a561f443218729137e26f41c9890717ce0e3c1f58823077e02e2065c08d0215030e0ee8224812f2ca44df8c7d18f613d40ba89ab25a6025c94840b989c208ec7fd40ab9d42) (ReplayFast.packedGroup 6 0x244316818700ca00c201dc13100820d5c1ac81c10122078c04786870ede0bc40544039a39a02f406888730da62154029804300d900a618581310bea14ac0788bf7120e21f406e90c700920f844398f950b96023c03281868017006c0988021001a001c05b85f50a56006434e80410fd6206c1ba80550072244c4a9896f0302108c028803b00160bf4209807f05a609d401e91cd01a2016c34783750262003429580f100b61a1c346808f0d66016445681490051016ea888734807b1edc39a8997133a20046e282a680770fd418a804102620d541ab835903820d3404892eb01d64acc062400b8016001c00d81310082008405b83750fd6006401c89a312de06042fa84230d3a0154028805b001a14ac078868f00be26bc0ea92ca8017001c00d81310082008405b83750fd6006401c89a312de06042fa84230d3a0154028805b07ea0c5429580f10076002c06890c7239a25144a78089171e23fc343876f045e214a01dc03b0d1a00f202dc7b7061e0c3401e4051826200342fa81c901ba03648598945129e061c5c7817d00ca171c7ca808e807b00342fa852b01e200f2021c449008500e634e80b700aa04c42fa852b17ee47ec2ae809100720bf402e832300a2065c8bc818080a30c341ba81310bea03c4028863100b5017663e81310cce042c0f18189011d016e098852b17ee1574863887d06ea003407887b70652014445a862d04ea390c029876d09621cca01cc1310bea14ac5fb855d0ab6037443e890707ea0c541ba800d01e200e402d863504da036a02dc68f02620174139827b0b3621cc5294055826200342fa80f1075e0f141e18c65014604dc139805512de060402d83750262003429580f100be1a1c346868f011e0164014405f917e266402ec73513721cea02dc52b061e0c3419382950aba3f3c0db405586ea04c4483887d007246ac347862d21761cd2024c3b10bea14ac5fb8903120e02bc1c5827904fe09f407e863110a900f614a803b007a1484224908f0087200445d403d86ba12242c588ad0eea0524399899b0b9d00ee00680f10ce6014c22f82f70eea14843d740398a562fdc2ae855b218e241c01c908f02a100a62fa80f1018a061c627802912c2254c4b7880100bd00e62958bf7120e431c2ae8673052a22ac0cf402997ee0124863889a8043006c020835b0fa226fc09880390a5600a47ed801b00820d6c3e889c712ea04c401c85f5004226fc014852b084600ec068818117ee47ec63e94bb153e027c82b891d0d1e19cc2ac82bf014100e600d804106b61f444df80291392218c4e28b711d66008400381c715c631f400d804106b652ec00c869d0262206c3b793f9035a0c047ed9057043a149c315853900722b341d88d4f2522016a01cc01b00320c541fa812f258500a600d804102620d6c01087d1137e21f44e28eb316e226f466589c712ea00e401d832703022fdc5d885f523f631f4016830d06161edc4e4886310360144316862f0c6200a43ba9235035a2a7c0188aee8073001c57181c700360104003830b159a0fd450587b7061200643f581310ede0c045ab822f043a01744fb835301d64acc56e81b101fe1f2408689bb0e4a0962010c01b0fd60194098804106b61f444df8bf700422ec406e852b1392218c4e38975137a332c4e28c3d1d66241c3678019103600ec8fd85f5030202740688a990846078c01e8aad0072247482b868f0ce61844140807a80730bfc185830d08960ca40149235049d00a637c807f20850086003801b00820d6c3e889bd1996271475980190d221fac098806501062b7431780210b06119c38b8b2b208e2aac021873f0101006600c808b0052006c0988007016e0104043805506ae0d640e0809100e625bc4d182f10bea108c0c0808f007203c40628187223e212405a4055800e006c09880410032022c0148087016e17d4295881b00e6235c489895312de268c0c08423014e01540e48881078a01e420d830b04b5015609885f508460604047803901e202cc42480d500aa117c048886b00960bc4085820504ad00e63aa844f17fe00e206ac4cb040e0f0c74840558bea14ac0e580d70f3e17746ae820500a902d60069294816704c421180f110360c2c1af80b31c8618b44688671057e148403f814d014902ce078876d20e2212400687aa814f04c42fa8423030203c40628187014e383488f92b31d3e0d7c04880eb0a420c541fa834d06a621241b5821d0216081412740738036001c09880410032022c0148087011e02dc2fa8bf701ba0034437402980360064020809b0036006400380410fd604c405b85f5011600a446b891312de01940628187223e38340598091011a03da032c0650f8e01ca059c5f50846060407880c5030e383474f86750122148408f808d0216081412b8027049e012c27a923510d20f0c1ae407981b20f148e640298d9e04c42fa852b011603c45fb8c7d01ba00e48fd90c70ab6024417c844d011a042c07b89d305fe1f8c1af8869112624b402c804b018a061c12b88d511ba332c4ba8181084603cc23885848033006c00480790032010405987d1138a3acc09889bf138e25d40c085f5084627244318b71137a021c5fb852b0bea156c58080dd17624bec80c949f164e2d5c028916f089648d401440b38032002403c801b008204c43e889bf010e00ba00cc0070036))) (q (q (ReplayFast.packedGroup 6 0x1940e290d301510196053871300121f3c4df8c2b00ca02a60c18be90c5a0082053cab315561c1ca7d40a59fae18b4052807d000d02962d4800f049a11842f982bd01ca1bfc5f48c2f078e434a011c009001e000c178802300c2020e00487d1137a2f9c05180090fa226f45f380831a7a369c30482ee8147434c6d38abe80cb4a0417740438086019401740438012010a050c5f30bf20a5c884409d86160ef2013c02705f60d7200ac62d002900a685080290139027e1478691018d027623e87171baa11040604097a2023d84921858b1df60d72043c08715a902565168b2f156501fe002800e80c3018403f408b8262007401785310d0e00ca044c0c9046d021e2ef8c06807b00f405b40439856397c0218609009e177c566406380b2018c31985f903a5020602c85df13c20202042cc2f0be60932024c7d1137a2f9c0248085143603d4562408598b62afc041ca0f01e9018e18a853d051e3a3c6f48693036203b405f4049805e018462c404380aa2aeca1885051cbd005e00b8131001e02640458059002648fc4e7804301ee021c0ae80c50a620122021c00f00b2022c04c8017026248fc4e780130086023c02480630a620574062404380b21d4c098923f13aa010c4e788f313ae26647598d3501e215441d18c5d09da37da00bc00f0116026402c8b47139e2f9c02f83430026005c37f80950279005e02c8153013201641a187530d5e07fc5a389d50086273c5f389d713323acc00b808180b2177c1f28fbf122644840884007800e03ba038c00700e101fe00381a280c7001c031407d800e098203dc007168101e6003849880ef001c0b44075800e3aea039c007016101b60038fe880cf001c98e4065800e41f2030c00727c1017e003814e80bb001c09c405b800e288a02cc007019901560038ac880a3001c551404f800e2b9a017c0071615007e0038b12803b001c579401b800e2ada00cc00715b1003e0038051000e003c00c8131003600bc585401b80320104098800f0026154400d80070e061f3c4df8c7b0996319c4e28eb310fa241c33f942b051a0e8c2768dde80371c0c3e789bf009e0066003800f0026000c0438e930f9e26fc4de8c2b10fa2f9c00d8b0b0bbe39c491f8ee90be60a5c00c401b800e003c04387cf137e31ec63389c910c626f45f389c516e23acc7498003002619fc30992cf11fa13d42ac88cf003645545f49071035a01f431693e1012e0f147eb80c3199e1b9a00dcc2b23a63d8435b400f800e006c098800f005e2c12007c01b02622ca44df8c2b247e1c3459489bf18f631f400e801b0082004c2a8801f000e2ca44e38975137e31ec386813128564c0c14686a9006607fc3dc8531001e2bcc17a8aa28067001c019402f8e8600ba027cc2b1e9a04c2019c9bd293e02ea00fc0070036010455b801f01760eec8da401f800e007c0038a23260609c43a5874d08be24943f4804128762adc8dd89bf18f61aac09880130aa22b64185905708a1006e0018025002600cc02c804f003626cc7b78aed0e3e016c5e385a50496219406980548037001ca15870d1ce22ca430689bf137a183c63d8c2b17ce2274880924300c2006a02dc62d13824f7a027c0f70f9e013c0094059800e00cc5828b29137e26f463d887d17ce001c582828d24b62a1c46d8ec3059613ec9db81a50db500ce7a8800700262c1459489bd17ce001c46d80330c5a469a02ac5f30e210146582805128262742028c0070e862c12017cd3b1e7100960038acb15862b2400987531ce22ca42f989bf137a30ac43e8be70ffa05ec0128297003250c2012c007137a2f9c4e28eb3137e30ac3868a031592180c01283bf03de0d740174019851e0062009c0070026022c04c8051029e021c02a8007019a02dc09885ff0116023c33f87530ff6275469a8c5d0c520c84085815906b205ca02ac007019a02dc09885ff011e19fc3a9809912fe1fec4ea8d3518ba1ad40af8053800e007a028c0070026022c0668753016e18243fd89d510020264028813123f6024460080ca80a3001c00980b7019a022c04c81531b963004048810b05ea00f2024c16d007626ba021c3cd040e477a017c58b01d213dc8c94013800e010c0038013160a4fbc69e8ac28027002401780490e1a004a017c009000e078412889bd17ce26fc5118049005e04c404280028093001c9038ac880872af4570939d15cd00f60038343019a061c03380c480271f444df8bf718fa30ac8e9803d18f60074009403d8f6e00f2009c0130fa100f63da86850d0601dc056403b800e0c2c0d34039879e30bc0bc8b72802726fc0d587cd137e30ac8e98c7b05424f1c1a8876718860c3c12e80130d7100c63e889bd19962f9c32681be80531db413b400fa0ae0fec16e8539001d008614e9096803724ec03a401991b62a1c31681c2801b2af42948abe801717d4211803107620c2c29580f100f200e2003c01b0262001c01080b70bea14ac078801900820034005835f06160ec4018802905fa09e401e891312de00ec21191cd017a162c06880430d4207f49c4832e808704c4006868d0962544439d403d84f20bf41d8830b01e22fdc481887d116a431c1c581fd07c205bc1014031830202bc480896c8053006c020802100160d7c1d8830b001a04c400380b70bea14ac07880190fd600a4489896f0076473405e80d7014a) (ReplayFast.packedGroup 5 0x119c74040098042000c1ad800f0d2200a40048371003d00a6389850f003500260108007009e016c1ad800f00061b3c3e789bf138a26f45fb8c3d17ce0efc013802300360bfc004864703de14ac27a858b0ab2219c467822901ba00a41e1835d0bfa349c025402986b61f3c01089bd17ce000c00780270046006c4e4886320820f7c014400980420d6c00787cf137a2f9c00480278006006403685bd1d41008e1418b2b1e020112010c3c71f95002614e8003001e1a4438b802907e60842003c35b001e00160358003800604c40028007018a14c404780350076014c50c805c800f001402c8003006a04c400380b70336275c75989d51002023c8fd8743012208640264007800a000c01a800706ae0d6408580690121001e002805902a6000c01a8131002e17e401d808924c50016001803502620014003802f009e1c1c97b852b138a2dc40178003006a01ec72b80730dae00ca002c003006a0014003802f01164bda003c003006a0d6c0298087000600d497b803f137d0016001803506b6003c0298005005e006438383b1061602245b94005800600d41ad800f00a6001c56a85df137e0012003c003006a0f1c1ad800f0e0e0212002c0050129000e0018007011e1ddc02f805902a6026400480b7007a372c304809100ee18b431980208013023c3bb805902a602640048359012204440508e648013023c02c8153013202041af8009000a018a004c77700b2054c04c80c5030e369c73289e113ce27a40508c2b12ea218c04894451689001e001800700120122003c0070012000c01187d1137e27144de89c713922fdc63e8eb317ce31dc4318339004e00ac02a807900fa013c47e83bf23d226340168de10da500ae11f80090fa226fc4de8be700860c544e38c77067225d46158bf71bf21c2c0158abd21921434535833f10622fba015c10d00121f444e38c77067226f45f389c516e226fc6158b4522021ddc5f787290eb20f7c1a5821d035a1b8c3db8039077e1e2a013c0090fa2271c63b89bd17ce000c0138055005e01e4027805111fa0efc5358a3b09ea4cf2013c0090fa226fc4de8be7138e31dc19c8975138a3acc6158bf71bf2009c0e290d3157a2a4c69c820b077e011a013c0090fa2271c63b833917de1ca40d287d1137e30ac4de8be7077e025a011c009001e001c011824d046e06340374023801201fa003c003000e009c0118082804f0184001402380121f444de8be70006028c00487d1137e30ac00780a11a49001e01181090012000c052806500b60154017807d009e006c3e8870717de001c4df89c500560f9c1f4863d17ee31f461e858b09ea00b401340658012)) (q (ReplayFast.packedGroup 4 0x5c00380098006206c01b4007800201643b880928003000c0008fc7011a06ea000c00100822b2c02a8a03000600940358abd000e2afc00687d1137e26f46e98c2b17ce3abc1df8030800f00040018041004a001c3898269154d001e00087cf138a3acc0038aa70002010402a87431da22632003c00100821f3c4de8be7138a3acc4df8c2b004a001c55f800100822b2c32580551406000c141876d104234e47359307013e2af40738830800f000402080250f9e26f45f3800100822b2c001828300461db4983400186b6003c010800700121f4400a871300360064000801e8033008400a87130036001c1ad8009003a1f444de8ccb17ce01d400780030052009a00ac021000e013c1ad8009003a1f444e38975137a332c4df8bf700ea003c34e80030d9e005400f80570261000609889c910c626f4665801d00ea000c59581e30052119c0288019006601c42c483b1017a1a34347864100010056010800706b6002400e87d1137a332c5f389c5187a01d400780030d9e0fac32583bf004e1564467802900360bfc114800306b6003c0108007001201d400e804f0fa226f46658be7004e00a41df83eb0c961564492886b062a0dd44df8bf70d3a02e402587170212019c620810d0be613440a18453083a005482f4029862a0a0c1198b2b1e02) (q (ReplayFast.packedGroup 2 0x4c402c81530132000c1af8005016e4a3c2ff89d5013a004447c80d70122078c085903903f2000405b809900b20d7c2ef896f1226001c1a181310e86002a002c005002d001e000805902a6001c40d8003002e01ac01e40078002001c0678003001a0024085922101560d7a006c003002603dc9ac850e800f) (ReplayFast.packedGroup 0 0xc000809901360004003834300a6005c00080070686))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2314783 : (runProg 6 (evenMask 217) (s2314783,get4 s2314783 0) p2314783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1011 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1167 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h48 h53 h56 h58 h59 h61 h64 h90 h91 h100 h120 h122 h123
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u112 := (R u48 Z2435 48)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2314783 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3182 u61 61) u64 64),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z856,Z3906,Z856,Z856⟩,(R u32 Z1588 32),Z2336⟩,⟨⟨(R u71 Z301 71),Z3386,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R Z1025 u5 5),Z4003,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1784,(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨(R u91 Z512 91),Z3589,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨Z1190,Z4147,Z1190,Z1190⟩,(R u7 Z1977 7),(R u56 Z2648 56)⟩,⟨⟨(R u70 Z664 70),Z3780,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1439,Z2188,(R u53 Z2817 53)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z905,Z3934,Z905,Z905⟩,(R u1 Z1647 1),Z2372⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3436,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1074 6),Z4029,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1848 100),Z2548⟩,⟨⟨Z560,Z3632,Z560,Z560⟩,Z1271,(R u56 (R u48 Z2025 48) 56),(R u100 Z2687 100)⟩,⟨⟨(R u7 Z703 7),Z3826,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1468,(R Z2221 u123 123),(R u56 Z2871 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3314 u96 96) u112 112) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z952,Z3957,Z952,Z952⟩,(R u65 Z1684 65),Z2393⟩,⟨⟨(R u65 Z409 65),Z3488,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1113 7),(R Z4054 u90 90),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1905,Z2583⟩,⟨⟨Z592,Z3697,Z592,Z592⟩,(R u91 Z1354 91),(R u121 Z2098 121),(R u56 (R u53 Z2754 53) 56)⟩,⟨⟨(R u48 Z746 48),Z3860,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1491,Z2281,(R u121 Z2941 121)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3337,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z992,Z3979,Z992,Z992⟩,(R u100 Z1733 100),(R Z2431 u112 112)⟩,⟨⟨Z454,Z3517,Z454,Z454⟩,⟨(R u71 Z1150 71),Z4116,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1944 70),(R Z2618 u59 59)⟩,⟨⟨(R Z628 u69 69),Z3737,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1391,(R Z2142 u58 58),Z2796⟩,⟨⟨(R u1 Z811 1),Z3882,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u32 Z1536 32),Z2315,(R (R Z3100 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3198,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z866,Z3912,Z866,Z866⟩,(R u32 Z1593 32),(R u48 Z2341 48)⟩,⟨⟨(R u71 Z309 71),Z3412,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R (R Z1053 u69 69) u117 117),Z4011,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,(R u100 Z1827 100),(R u57 Z2502 57)⟩,⟨⟨Z527,Z3602,Z527,Z527⟩,⟨Z1216,Z4155,Z1216,Z1216⟩,(R u71 Z1993 71),(R u56 Z2654 56)⟩,⟨⟨(R u70 Z674 70),Z3786,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1449,(R (R Z2194 u44 44) u59 59),(R u53 Z2821 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z3237 u59 59) u61 61),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R Z924 u27 27),Z3938,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u1 Z1655 1),Z2380⟩,⟨⟨(R u1 Z370 1),Z3443,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1086 70),Z4034,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1852,(R Z2563 u58 58)⟩,⟨⟨Z569,Z3641,Z569,Z569⟩,Z1277,(R u57 Z2067 57),(R Z2695 u120 120)⟩,⟨⟨(R u71 Z717 71),Z3830,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1478,Z2253,(R (R u56 Z2880 56) u64 64)⟩⟩,⟨⟨⟨Z141,Z3318,Z141,Z141⟩,⟨Z964,Z3961,Z964,Z964⟩,Z1698,Z2398⟩,⟨⟨Z421,Z3496,Z421,Z421⟩,⟨(R u7 Z1122 7),(R Z4061 u90 90),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1915 6),(R Z2591 u122 122)⟩,⟨⟨(R Z601 u5 5),Z3710,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u91 Z1365 91),(R u121 Z2106 121),(R u53 Z2758 53)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z3864,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u32 Z1496 32),Z2294,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3352,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z999,(R Z3983 u90 90),Z999,Z999⟩,Z1757,(R u48 Z2437 48)⟩,⟨⟨(R Z473 u90 90),Z3528,(R Z473 u90 90),(R Z473 u90 90)⟩,⟨(R u71 Z1156 71),Z4122,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1950 70),Z2624⟩,⟨⟨(R u6 Z635 6),Z3749,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1395,Z2148,(R (R Z2802 u117 117) u120 120)⟩,⟨⟨(R u65 Z826 65),Z3886,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1544 32),Z2324,(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3205 u122 122),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z878,Z3920,Z878,Z878⟩,(R u32 Z1601 32),Z2346⟩,⟨⟨(R u71 Z313 71),Z3422,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1057,Z4015,Z1057,Z1057⟩,(R u100 Z1833 100),(R u121 Z2516 121)⟩,⟨⟨Z539,Z3614,Z539,Z539⟩,⟨(R u57 Z1234 57),Z4166,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z2000 71),Z2662⟩,⟨⟨Z686,Z3792,Z686,Z686⟩,(R Z1453 u61 61),Z2201,Z2850⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3247,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z931,Z3943,Z931,Z931⟩,Z1661,(R u48 Z2384 48)⟩,⟨⟨(R u1 Z379 1),Z3456,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1095 70),Z4041,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u53 Z1869 53),Z2568⟩,⟨⟨Z577,Z3649,Z577,Z577⟩,(R Z1292 u58 58),(R u57 Z2076 57),(R u53 Z2713 53)⟩,⟨⟨(R u71 Z726 71),Z3835,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1482 32),(R u100 Z2263 100),(R (R u56 Z2884 56) u64 64)⟩⟩,⟨⟨⟨Z188,Z3322,Z188,Z188⟩,⟨Z974,Z3967,Z974,Z974⟩,(R Z1715 u36 36),Z2420⟩,⟨⟨Z431,Z3505,Z431,Z431⟩,⟨(R u7 Z1129 7),Z4081,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1923 6),Z2597⟩,⟨⟨Z610,Z3716,Z610,Z610⟩,(R (R u91 Z1373 91) u123 123),Z2117,(R u53 Z2762 53)⟩,⟨⟨Z792,Z3874,Z792,Z792⟩,Z1506,(R Z2302 u61 61),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3373,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1003,Z3993,Z1003,Z1003⟩,(R Z1769 u36 36),(R (R u48 (R Z2456 u44 44) 48) u64 64)⟩,⟨⟨Z487,Z3539,Z487,Z487⟩,⟨(R u56 Z1167 56),Z4129,(R u56 Z1167 56),(R u56 Z1167 56)⟩,(R u7 Z1962 7),Z2636⟩,⟨⟨(R u6 Z644 6),Z3760,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1421,Z2161,(R u56 (R u53 Z2808 53) 56)⟩,⟨⟨(R u65 Z834 65),Z3898,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u91 Z1571 91),Z2328,(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3210 u122 122),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z896 u90 90),Z3926,(R Z896 u90 90),(R Z896 u90 90)⟩,(R (R u32 Z1612 32) u64 64),Z2361⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3430,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1067 6),Z4022,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1839 100),(R u121 Z2529 121)⟩,⟨⟨(R Z553 u44 44),Z3618,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u121 (R u91 Z1258 91) 121),Z2005,Z2677⟩,⟨⟨(R u7 Z695 7),Z3806,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1457,Z2214,(R (R Z2856 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3260 u123 123),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u91 Z939 91),(R Z3947 u90 90),(R u91 Z939 91),(R u91 Z939 91)⟩,(R u65 Z1676 65),(R u48 Z2388 48)⟩,⟨⟨(R u65 Z396 65),Z3465,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1102 70),Z4047,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1889,Z2574⟩,⟨⟨Z583,Z3665,Z583,Z583⟩,(R u91 Z1349 91),(R u57 Z2083 57),(R (R u53 Z2724 53) u61 61)⟩,⟨⟨(R u71 Z732 71),Z3841,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1486,(R Z2272 u112 112),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3328,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z979,Z3975,Z979,Z979⟩,Z1725,Z2425⟩,⟨⟨Z440,Z3510,Z440,Z440⟩,⟨(R u71 Z1142 71),Z4088,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1935 70),Z2613⟩,⟨⟨Z619,Z3722,Z619,Z619⟩,(R u32 Z1387 32),Z2135,(R u56 Z2767 56)⟩,⟨⟨(R u1 Z802 1),Z3878,(R u1 Z802 1),(R u1 Z802 1)⟩,(R (R Z1529 u90 90) u96 96),Z2306,Z3096⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3380,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u53 Z1013 53),Z3997,(R u53 Z1013 53),(R u53 Z1013 53)⟩,(R u100 Z1777 100),(R (R u48 (R Z2460 u44 44) 48) u64 64)⟩,⟨⟨Z504,Z3566,Z504,Z504⟩,⟨(R u32 Z1174 32),Z4134,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u7 Z1971 7),(R Z2644 u123 123)⟩,⟨⟨(R u6 Z651 6),Z3764,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1430,(R Z2168 u122 122),(R u56 Z2812 56)⟩,⟨⟨Z847,Z3902,Z847,Z847⟩,Z1576,(R u48 Z2332 48),Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3183 u58 58) u61 61),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z858,(R Z3907 u90 90),Z858,Z858⟩,(R u32 Z1589 32),Z2337⟩,⟨⟨(R u71 Z302 71),Z3388,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1032,Z4004,Z1032,Z1032⟩,Z1786,(R u57 Z2496 57)⟩,⟨⟨(R u91 Z516 91),Z3591,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨(R (R Z1213 u96 96) u120 120),Z4150,(R (R Z1213 u96 96) u120 120),(R (R Z1213 u96 96) u120 120)⟩,(R u7 Z1978 7),Z2649⟩,⟨⟨(R u70 Z667 70),Z3782,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1440,(R (R Z2191 u44 44) u59 59),(R u53 Z2818 53)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z911,Z3935,Z911,Z911⟩,(R u1 Z1649 1),Z2374⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3437,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1076 6),Z4030,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1849 100),Z2551⟩,⟨⟨Z561,Z3633,Z561,Z561⟩,Z1272,(R u100 Z2038 100),Z2688⟩,⟨⟨(R u7 Z704 7),Z3827,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1471,(R Z2222 u123 123),(R u56 Z2872 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z3315 u96 96) u112 112) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z953,Z3958,Z953,Z953⟩,(R u65 Z1685 65),Z2394⟩,⟨⟨(R u65 Z411 65),Z3489,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1116 7),(R Z4056 u90 90),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1909 6),Z2586⟩,⟨⟨Z593,Z3701,Z593,Z593⟩,(R u91 Z1356 91),(R u121 Z2100 121),(R u56 (R u53 Z2755 53) 56)⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z3861,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1492 32),Z2283,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3339,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z995,Z3980,Z995,Z995⟩,Z1736,(R Z2432 u112 112)⟩,⟨⟨Z460,Z3519,Z460,Z460⟩,⟨(R u71 Z1152 71),Z4117,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1946 70),(R Z2619 u59 59)⟩,⟨⟨(R Z631 u69 69),Z3739,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u32 Z1392 32),(R (R Z2143 u44 44) u58 58),Z2797⟩,⟨⟨Z814,Z3883,Z814,Z814⟩,(R u32 Z1537 32),Z2317,(R (R Z3101 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3199,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z868,Z3917,Z868,Z868⟩,(R u32 Z1595 32),(R u48 Z2342 48)⟩,⟨⟨(R u71 Z310 71),Z3415,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R (R Z1054 u69 69) u117 117),Z4012,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,(R u100 Z1828 100),(R u57 Z2503 57)⟩,⟨⟨Z528,Z3606,Z528,Z528⟩,⟨(R u57 Z1223 57),Z4156,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u71 Z1994 71),Z2656⟩,⟨⟨(R u70 Z676 70),Z3787,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1450 u61 61),(R (R Z2195 u44 44) u59 59),Z2823⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3240,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u91 Z926 91),Z3940,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u1 Z1656 1),(R Z2381 u112 112)⟩,⟨⟨(R u1 Z373 1),Z3445,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1089 70),Z4037,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1853,(R Z2565 u58 58)⟩,⟨⟨Z574,Z3642,Z574,Z574⟩,Z1283,(R u57 Z2070 57),(R u53 Z2703 53)⟩,⟨⟨(R u71 Z720 71),Z3831,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1479,(R u100 Z2257 100),(R (R u56 Z2881 56) u64 64)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3319,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z967,Z3962,Z967,Z967⟩,Z1699,Z2399⟩,⟨⟨Z424,Z3498,Z424,Z424⟩,⟨(R u7 Z1124 7),(R Z4062 u90 90),(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1918 6),(R Z2592 u122 122)⟩,⟨⟨(R Z602 u5 5),Z3712,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R u91 Z1370 91) u123 123),(R u121 Z2107 121),(R u53 Z2759 53)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z3866,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u32 Z1497 32),(R Z2297 u61 61),Z3052⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3353,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1000,(R Z3984 u90 90),Z1000,Z1000⟩,Z1760,(R u48 Z2439 48)⟩,⟨⟨Z474,Z3530,Z474,Z474⟩,⟨Z1158,Z4123,Z1158,Z1158⟩,(R u70 Z1951 70),Z2626⟩,⟨⟨(R u6 Z638 6),Z3756,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1409 91),Z2150,(R (R Z2803 u117 117) u120 120)⟩,⟨⟨(R u65 Z828 65),Z3895,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1549,Z2325,(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3206 u122 122),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z884,Z3921,Z884,Z884⟩,(R (R u32 Z1609 32) u64 64),Z2348⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3424,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u6 Z1060 6),(R Z4016 u90 90),(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u100 Z1834 100),(R u121 Z2522 121)⟩,⟨⟨(R Z550 u44 44),Z3615,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 Z1235 57),Z4167,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z2002 71),(R u56 Z2665 56)⟩,⟨⟨(R u7 Z688 7),Z3801,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1454 u61 61),Z2203,(R (R Z2853 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3257,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u91 Z933 91),Z3944,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u65 Z1670 65),(R u48 Z2385 48)⟩,⟨⟨(R u1 Z382 1),Z3458,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1097 70),Z4042,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1874 u5 5),Z2570⟩,⟨⟨Z578,Z3651,Z578,Z578⟩,(R Z1293 u58 58),(R u57 Z2078 57),(R (R u53 Z2721 53) u61 61)⟩,⟨⟨(R u71 Z727 71),Z3837,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1483 32),(R u100 Z2264 100),(R (R u56 Z2885 56) u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3323,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z975,Z3968,Z975,Z975⟩,(R Z1716 u36 36),Z2421⟩,⟨⟨Z433,Z3506,Z433,Z433⟩,⟨(R u7 Z1130 7),Z4083,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1924 6),Z2600⟩,⟨⟨Z613,Z3718,Z613,Z613⟩,(R (R u91 Z1374 91) u123 123),Z2122,(R u56 Z2764 56)⟩,⟨⟨(R u1 Z795 1),Z3875,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1516,Z2303,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3375,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1004,Z3994,Z1004,Z1004⟩,(R u100 Z1773 100),(R u48 (R Z2457 u44 44) 48)⟩,⟨⟨(R Z495 u27 27),Z3540,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u32 Z1168 32),Z4130,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R u7 Z1965 7),Z2639⟩,⟨⟨(R u6 Z647 6),Z3761,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1427 u90 90) u96 96),(R Z2164 u122 122),(R u56 (R u53 Z2809 53) 56)⟩,⟨⟨(R u65 Z837 65),Z3899,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u91 Z1572 91),Z2329,(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3211,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z897 u90 90),Z3927,(R Z897 u90 90),(R Z897 u90 90)⟩,(R (R u32 Z1613 32) u64 64),Z2362⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3432,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1069 6),Z4023,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1841 100),(R Z2537 u117 117)⟩,⟨⟨Z555,Z3619,Z555,Z555⟩,(R u121 Z1260 121),Z2011,(R u100 Z2681 100)⟩,⟨⟨(R u7 Z697 7),Z3808,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1460,(R Z2217 u123 123),(R u56 Z2862 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3262 u123 123),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z942 91),(R Z3948 u90 90),(R u91 Z942 91),(R u91 Z942 91)⟩,(R u65 Z1679 65),(R u48 Z2389 48)⟩,⟨⟨(R u65 Z399 65),Z3467,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1103 70),(R Z4049 u90 90),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R Z1901 u69 69) u117 117),Z2577⟩,⟨⟨Z584,Z3670,Z584,Z584⟩,(R u91 Z1350 91),Z2086,(R (R u53 Z2725 53) u61 61)⟩,⟨⟨Z735,Z3854,Z735,Z735⟩,Z1487,Z2276,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3331,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z980,Z3976,Z980,Z980⟩,Z1727,Z2427⟩,⟨⟨Z442,Z3512,Z442,Z442⟩,⟨(R u71 Z1144 71),Z4089,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1938 70),(R Z2615 u59 59)⟩,⟨⟨Z622,Z3724,Z622,Z622⟩,(R u32 Z1388 32),(R (R Z2138 u44 44) u58 58),(R u56 Z2768 56)⟩,⟨⟨(R u1 Z804 1),Z3879,(R u1 Z804 1),(R u1 Z804 1)⟩,(R (R Z1530 u90 90) u96 96),Z2309,Z3097⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3382,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u53 Z1017 53),Z3998,(R u53 Z1017 53),(R u53 Z1017 53)⟩,(R u100 Z1778 100),(R (R u48 (R Z2461 u44 44) 48) u64 64)⟩,⟨⟨(R u91 Z506 91),Z3568,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u56 Z1176 56),Z4137,(R u56 Z1176 56),(R u56 Z1176 56)⟩,(R u7 Z1973 7),(R Z2645 u123 123)⟩,⟨⟨(R u6 Z653 6),Z3775,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1431,(R Z2169 u122 122),(R u56 Z2813 56)⟩,⟨⟨Z849,Z3903,Z849,Z849⟩,(R u91 Z1578 91),(R u48 Z2333 48),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3184 u58 58) u64 64),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z860,(R Z3908 u90 90),Z860,Z860⟩,(R u32 Z1590 32),Z2339⟩,⟨⟨(R u71 Z303 71),Z3390,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1035,Z4009,Z1035,Z1035⟩,Z1789,(R u57 Z2497 57)⟩,⟨⟨(R u91 Z519 91),Z3593,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨(R (R Z1214 u96 96) u120 120),Z4151,(R (R Z1214 u96 96) u120 120),(R (R Z1214 u96 96) u120 120)⟩,(R u71 Z1988 71),Z2651⟩,⟨⟨(R u70 Z668 70),Z3783,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1442,(R Z2192 u44 44),(R u53 Z2819 53)⟩⟩,⟨⟨⟨Z35,(R (R Z3235 u61 61) u64 64),Z35,Z35⟩,⟨(R Z919 u27 27),Z3936,(R Z919 u27 27),(R Z919 u27 27)⟩,(R u1 Z1650 1),(R Z2377 u112 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3439,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1077 6),Z4031,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1850 100),Z2560⟩,⟨⟨Z563,Z3635,Z563,Z563⟩,Z1274,(R (R Z2061 u112 112) u120 120),(R u100 Z2689 100)⟩,⟨⟨(R u7 Z706 7),Z3828,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1476,(R u100 Z2251 100),(R u56 Z2875 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3316 u96 96) u112 112) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z954,Z3959,Z954,Z954⟩,Z1687,Z2395⟩,⟨⟨(R u65 Z412 65),Z3491,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1118 7),(R Z4057 u90 90),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1912 6),(R Z2588 u122 122)⟩,⟨⟨Z596,Z3707,Z596,Z596⟩,(R u91 Z1360 91),(R u121 Z2102 121),(R u56 (R u53 Z2756 53) 56)⟩,⟨⟨(R u32 Z751 32),Z3862,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1493 32),Z2289,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3341,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z996,Z3981,Z996,Z996⟩,Z1744,(R Z2433 u112 112)⟩,⟨⟨(R Z468 u90 90),Z3521,(R Z468 u90 90),(R Z468 u90 90)⟩,⟨(R u71 Z1153 71),Z4120,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1947 70),(R Z2620 u59 59)⟩,⟨⟨(R Z632 u69 69),Z3742,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u32 Z1393 32),Z2145,(R (R Z2800 u117 117) u120 120)⟩,⟨⟨(R u65 Z821 65),Z3884,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1538 32),Z2320,(R (R Z3102 u122 122) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3200,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z872,Z3918,Z872,Z872⟩,(R u32 Z1598 32),(R u48 Z2343 48)⟩,⟨⟨(R u71 Z311 71),Z3417,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R (R Z1055 u69 69) u117 117),Z4013,(R (R Z1055 u69 69) u117 117),(R (R Z1055 u69 69) u117 117)⟩,(R u100 Z1829 100),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨Z529,Z3611,Z529,Z529⟩,⟨(R u57 Z1225 57),Z4157,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u71 Z1997 71),(R u56 Z2658 56)⟩,⟨⟨(R u70 Z677 70),Z3789,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1451 u61 61),(R Z2196 u59 59),Z2824⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3245,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z928,Z3941,Z928,Z928⟩,(R u1 Z1658 1),Z2382⟩,⟨⟨(R u1 Z376 1),Z3446,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1091 70),Z4038,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u53 Z1860 53),(R Z2566 u58 58)⟩,⟨⟨Z575,Z3644,Z575,Z575⟩,Z1286,(R u57 Z2072 57),(R u53 Z2706 53)⟩,⟨⟨(R u71 Z721 71),Z3832,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1480,(R u100 Z2258 100),(R u56 Z2882 56)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3320,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z972,Z3965,Z972,Z972⟩,Z1701,Z2401⟩,⟨⟨Z425,Z3500,Z425,Z425⟩,⟨(R u7 Z1126 7),Z4079,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1920 6),(R Z2593 u122 122)⟩,⟨⟨(R Z604 u5 5),Z3713,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R u91 Z1371 91) u123 123),(R u121 Z2109 121),(R u53 Z2760 53)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z3868,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,Z1499,(R Z2299 u61 61),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3359,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1001,Z3987,Z1001,Z1001⟩,Z1763,(R u48 Z2444 48)⟩,⟨⟨Z478,Z3531,Z478,Z478⟩,⟨Z1163,Z4125,Z1163,Z1163⟩,Z1952,Z2627⟩,⟨⟨(R u6 Z641 6),Z3758,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u91 Z1410 91),Z2154,Z2806⟩,⟨⟨(R u65 Z830 65),Z3896,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1550,Z2326,(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3207 u122 122),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z892 u90 90),Z3922,(R Z892 u90 90),(R Z892 u90 90)⟩,(R (R u32 Z1610 32) u64 64),Z2354⟩,⟨⟨Z315,Z3425,Z315,Z315⟩,⟨(R u6 Z1063 6),Z4018,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1835 100),(R u121 Z2523 121)⟩,⟨⟨(R Z551 u44 44),Z3616,(R Z551 u44 44),(R Z551 u44 44)⟩,(R u121 (R u91 Z1255 91) 121),(R u71 Z2003 71),Z2675⟩,⟨⟨(R u7 Z691 7),Z3803,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1455,Z2205,(R (R Z2854 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3258 u123 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u91 Z935 91),Z3945,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u65 Z1673 65),(R u48 Z2386 48)⟩,⟨⟨(R u1 Z385 1),Z3462,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1099 70),Z4045,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1880,Z2571⟩,⟨⟨Z579,Z3661,Z579,Z579⟩,(R Z1294 u58 58),(R u57 Z2080 57),(R (R u53 Z2722 53) u61 61)⟩,⟨⟨(R u71 Z729 71),Z3839,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1484 32),Z2265,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3325,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z976,Z3973,Z976,Z976⟩,(R u100 Z1721 100),Z2422⟩,⟨⟨Z434,Z3508,Z434,Z434⟩,⟨Z1132,Z4084,Z1132,Z1132⟩,(R u6 Z1925 6),Z2606⟩,⟨⟨Z616,Z3719,Z616,Z616⟩,Z1375,Z2124,(R u56 Z2765 56)⟩,⟨⟨(R u1 Z798 1),Z3876,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1517,Z2304,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3376,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u53 Z1008 53),Z3995,(R u53 Z1008 53),(R u53 Z1008 53)⟩,(R u100 Z1774 100),(R (R u48 (R Z2458 u44 44) 48) u64 64)⟩,⟨⟨(R Z500 u27 27),Z3563,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u56 Z1170 56),Z4131,(R u56 Z1170 56),(R u56 Z1170 56)⟩,(R u7 Z1967 7),(R Z2641 u123 123)⟩,⟨⟨(R u6 Z648 6),Z3762,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1428,(R Z2166 u122 122),(R u56 (R u53 Z2810 53) 56)⟩,⟨⟨Z840,Z3900,Z840,Z840⟩,(R u91 Z1573 91),(R u48 Z2330 48),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3231,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z898,Z3928,Z898,Z898⟩,Z1640,Z2363⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3433,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1071 6),Z4025,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1846 100),Z2541⟩,⟨⟨Z556,Z3620,Z556,Z556⟩,(R u121 Z1261 121),(R u56 Z2014 56),Z2682⟩,⟨⟨(R u7 Z700 7),Z3809,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1462,(R Z2219 u123 123),(R u56 Z2863 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3263 u123 123),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z947,Z3951,Z947,Z947⟩,(R u65 Z1681 65),(R u48 Z2390 48)⟩,⟨⟨(R u65 Z402 65),Z3479,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1105,(R Z4052 u90 90),Z1105,Z1105⟩,(R (R Z1902 u69 69) u117 117),Z2579⟩,⟨⟨Z586,Z3672,Z586,Z586⟩,(R u91 Z1351 91),(R u121 Z2093 121),(R (R u53 Z2726 53) u61 61)⟩,⟨⟨Z739,Z3858,Z739,Z739⟩,Z1488,Z2278,(R u121 Z2939 121)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3333,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z986,Z3977,Z986,Z986⟩,(R u100 Z1730 100),(R Z2429 u112 112)⟩,⟨⟨Z443,Z3514,Z443,Z443⟩,⟨(R u71 Z1146 71),Z4113,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1940 70),(R Z2616 u59 59)⟩,⟨⟨Z625,Z3733,Z625,Z625⟩,Z1389,(R (R Z2140 u44 44) u58 58),Z2770⟩,⟨⟨(R u1 Z806 1),Z3880,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1533 u90 90) u96 96),Z2311,Z3098⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3384,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u53 Z1019 53),Z4001,(R u53 Z1019 53),(R u53 Z1019 53)⟩,(R u100 Z1780 100),Z2488⟩,⟨⟨Z507,Z3569,Z507,Z507⟩,⟨(R u56 (R u32 Z1178 32) 56),Z4138,(R u56 (R u32 Z1178 32) 56),(R u56 (R u32 Z1178 32) 56)⟩,(R u7 Z1974 7),(R Z2646 u123 123)⟩,⟨⟨Z656,Z3776,Z656,Z656⟩,Z1433,Z2170,(R u56 Z2814 56)⟩,⟨⟨Z850,Z3904,Z850,Z850⟩,(R u91 Z1579 91),Z2334,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3187,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z863,Z3911,Z863,Z863⟩,(R u32 Z1592 32),(R u48 Z2340 48)⟩,⟨⟨(R u71 Z308 71),Z3410,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1041,Z4010,Z1041,Z1041⟩,Z1798,(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨Z522,Z3596,Z522,Z522⟩,⟨(R (R Z1215 u96 96) u120 120),Z4152,(R (R Z1215 u96 96) u120 120),(R (R Z1215 u96 96) u120 120)⟩,(R u71 Z1991 71),(R u56 Z2652 56)⟩,⟨⟨(R u70 Z670 70),Z3784,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1445,(R (R Z2193 u44 44) u59 59),(R u53 Z2820 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R Z3236 u59 59) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R Z923 u27 27),Z3937,(R Z923 u27 27),(R Z923 u27 27)⟩,(R u1 Z1653 1),(R Z2379 u112 112)⟩,⟨⟨Z368,Z3441,Z368,Z368⟩,⟨Z1079,(R Z4032 u90 90),Z1079,Z1079⟩,(R u100 Z1851 100),(R Z2562 u58 58)⟩,⟨⟨Z567,Z3637,Z567,Z567⟩,Z1275,Z2064,(R u100 Z2693 100)⟩,⟨⟨Z709,Z3829,Z709,Z709⟩,Z1477,Z2252,(R u56 Z2878 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3317,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z956,Z3960,Z956,Z956⟩,Z1693,Z2396⟩,⟨⟨Z417,Z3495,Z417,Z417⟩,⟨(R u7 Z1120 7),(R Z4060 u90 90),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1914 6),(R Z2589 u122 122)⟩,⟨⟨Z599,Z3708,Z599,Z599⟩,(R u91 Z1362 91),(R u121 Z2104 121),(R u56 (R u53 Z2757 53) 56)⟩,⟨⟨(R u48 Z752 48),Z3863,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u32 Z1494 32),Z2291,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3351,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z998,Z3982,Z998,Z998⟩,Z1746,Z2434⟩,⟨⟨(R Z472 u90 90),Z3524,(R Z472 u90 90),(R Z472 u90 90)⟩,⟨(R u71 Z1155 71),Z4121,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1949 70),Z2623⟩,⟨⟨Z633,Z3746,Z633,Z633⟩,(R u32 Z1394 32),Z2147,(R (R Z2801 u117 117) u120 120)⟩,⟨⟨(R u65 Z824 65),Z3885,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1543 32),Z2323,(R Z3103 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3204,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z875,Z3919,Z875,Z875⟩,(R u32 Z1599 32),(R u48 Z2345 48)⟩,⟨⟨(R u71 Z312 71),Z3420,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R (R Z1056 u69 69) u117 117),Z4014,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,(R u100 Z1832 100),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨Z530,Z3613,Z530,Z530⟩,⟨(R u57 Z1226 57),Z4165,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z1999 71),(R u56 Z2660 56)⟩,⟨⟨(R u70 Z679 70),Z3791,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1452 u61 61),Z2200,Z2849⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3246,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u91 Z929 91),Z3942,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u1 Z1659 1),(R u48 Z2383 48)⟩,⟨⟨(R u1 Z377 1),Z3454,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1093 70),Z4039,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u53 Z1866 53),(R Z2567 u58 58)⟩,⟨⟨Z576,Z3645,Z576,Z576⟩,(R Z1291 u58 58),(R u57 Z2074 57),(R u53 Z2712 53)⟩,⟨⟨(R u71 Z723 71),Z3833,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1481,Z2259,(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3321,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z973,Z3966,Z973,Z973⟩,Z1710,Z2419⟩,⟨⟨Z428,Z3501,Z428,Z428⟩,⟨(R u7 Z1127 7),Z4080,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1921 6),Z2594⟩,⟨⟨(R Z606 u5 5),Z3715,(R Z606 u5 5),(R Z606 u5 5)⟩,(R (R u91 Z1372 91) u123 123),Z2112,(R u53 Z2761 53)⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z3873,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,Z1500,(R Z2301 u61 61),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3372,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1002,Z3988,Z1002,Z1002⟩,(R Z1768 u36 36),(R u48 Z2450 48)⟩,⟨⟨Z481,Z3534,Z481,Z481⟩,⟨Z1164,Z4126,Z1164,Z1164⟩,Z1958,Z2633⟩,⟨⟨(R u6 Z642 6),Z3759,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1411 91),Z2156,(R u56 (R u53 Z2807 53) 56)⟩,⟨⟨(R u65 Z832 65),Z3897,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1560 u27 27),Z2327,(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3209 u122 122),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z895 u90 90),Z3925,(R Z895 u90 90),(R Z895 u90 90)⟩,(R (R u32 Z1611 32) u64 64),Z2360⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3427,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1065 6),Z4021,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1837 100),(R u121 Z2528 121)⟩,⟨⟨(R Z552 u44 44),Z3617,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u121 (R u91 Z1257 91) 121),(R u71 Z2004 71),(R u100 Z2676 100)⟩,⟨⟨(R u7 Z694 7),Z3805,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1456,Z2209,(R (R Z2855 u117 117) u120 120)⟩⟩,⟨⟨⟨Z88,(R Z3259 u123 123),Z88,Z88⟩,⟨Z937,Z3946,Z937,Z937⟩,(R u65 Z1675 65),(R u48 Z2387 48)⟩,⟨⟨Z391,Z3463,Z391,Z391⟩,⟨(R u70 Z1100 70),Z4046,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1883,Z2573⟩,⟨⟨Z580,Z3663,Z580,Z580⟩,(R Z1295 u58 58),(R u57 Z2081 57),(R u53 Z2723 53)⟩,⟨⟨(R u71 Z730 71),Z3840,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1485 32),(R u100 Z2269 100),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3327,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z977,Z3974,Z977,Z977⟩,(R u100 Z1722 100),Z2424⟩,⟨⟨Z437,Z3509,Z437,Z437⟩,⟨(R u71 Z1139 71),Z4087,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1926,Z2610⟩,⟨⟨Z618,Z3721,Z618,Z618⟩,(R u32 Z1386 32),Z2126,(R u56 Z2766 56)⟩,⟨⟨(R u1 Z800 1),Z3877,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1528 u90 90) u96 96),Z2305,Z3095⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3378,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u53 Z1011 53),Z3996,(R u53 Z1011 53),(R u53 Z1011 53)⟩,(R u100 Z1775 100),(R (R u48 Z2459 48) u64 64)⟩,⟨⟨(R u91 Z503 91),Z3564,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u56 (R u32 Z1172 32) 56),Z4133,(R u56 (R u32 Z1172 32) 56),(R u56 (R u32 Z1172 32) 56)⟩,(R u7 Z1968 7),(R Z2642 u123 123)⟩,⟨⟨(R u6 Z650 6),Z3763,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1429,(R Z2167 u122 122),(R u56 Z2811 56)⟩,⟨⟨Z845,Z3901,Z845,Z845⟩,Z1575,(R u48 Z2331 48),(R Z3155 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z902,Z3933,Z902,Z902⟩,(R u1 Z1644 1),Z2365⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3434,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1073 6),Z4026,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1847 100),Z2545⟩,⟨⟨Z557,Z3629,Z557,Z557⟩,Z1270,(R u56 (R u48 Z2019 48) 56),(R u100 Z2683 100)⟩,⟨⟨(R u7 Z701 7),Z3823,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1466,(R Z2220 u123 123),(R u56 Z2869 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3291,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z951,Z3952,Z951,Z951⟩,(R u65 Z1682 65),(R u48 Z2392 48)⟩,⟨⟨(R u65 Z405 65),Z3483,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1110,(R Z4053 u90 90),Z1110,Z1110⟩,(R (R Z1904 u69 69) u117 117),Z2580⟩,⟨⟨Z590,Z3674,Z590,Z590⟩,(R u91 Z1353 91),(R u121 Z2096 121),Z2753⟩,⟨⟨(R u32 Z745 32),Z3859,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1490,Z2280,(R u121 Z2940 121)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3335,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z988,Z3978,Z988,Z988⟩,(R u100 Z1731 100),(R Z2430 u112 112)⟩,⟨⟨Z451,Z3515,Z451,Z451⟩,⟨(R u71 Z1148 71),Z4114,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1941 70),Z2617⟩,⟨⟨(R Z627 u69 69),Z3735,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1390,(R (R Z2141 u44 44) u58 58),Z2771⟩,⟨⟨(R u1 Z809 1),Z3881,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1534,Z2313,(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3385,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u53 Z1022 53),Z4002,(R u53 Z1022 53),(R u53 Z1022 53)⟩,Z1783,(R u57 Z2490 57)⟩,⟨⟨(R u91 Z510 91),Z3570,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u56 (R u32 Z1181 32) 56),Z4139,(R u56 (R u32 Z1181 32) 56),(R u56 (R u32 Z1181 32) 56)⟩,(R u7 Z1976 7),Z2647⟩,⟨⟨(R u70 Z661 70),Z3778,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1434,Z2181,(R u56 Z2815 56)⟩,⟨⟨Z854,Z3905,Z854,Z854⟩,(R Z1584 u96 96),Z2335,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2314783 ok2314783)
