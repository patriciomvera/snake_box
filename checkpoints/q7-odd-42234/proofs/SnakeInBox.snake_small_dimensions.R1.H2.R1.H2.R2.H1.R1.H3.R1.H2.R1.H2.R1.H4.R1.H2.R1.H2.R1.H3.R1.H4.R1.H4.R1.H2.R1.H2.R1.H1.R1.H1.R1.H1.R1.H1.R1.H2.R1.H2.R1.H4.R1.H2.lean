import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 132506789224625) (lf 286739) (lf 286739)) (node (lf 55528088969251) (lf 10201735192) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472877) (lf 119311441764553)) (node (node (lf 9961593105864873607174) (lf 141304224751841) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128104447385737) (lf 102266661453876) (lf 128104447385737) (lf 128104447385737)) (lf 9445602264933595480224) (lf 105784551419033653416149022)) (node (node (lf 118208171548823) (lf 3162411) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040452267) (lf 15705227350) (lf 16040452267) (lf 16040452267)) (lf 1646665) (lf 7382818886)) (node (node (lf 12684861595) (lf 12483338298) (lf 12684861595) (lf 12684861595)) (lf 66524279119897) (lf 6376005711) (lf 132507057823917))) (node (node (node (lf 172037) (lf 17249018089) (lf 172037) (lf 172037)) (node (lf 99517413531813) (lf 14630920282) (lf 99517413531813) (lf 99517413531813)) (lf 8523358271) (lf 8265118743802991411352)) (node (node (lf 1187977) (lf 3187075) (lf 1187977) (lf 1187977)) (node (lf 96218878664867) (lf 116560715481146) (lf 96218878664867) (lf 96218878664867)) (lf 55531042021443) (lf 140202699612319)) (node (node (lf 84122774184073) (lf 3195205) (lf 84122774184073) (lf 84122774184073)) (node (lf 106114751783081) (lf 131956428636256) (lf 106114751783081) (lf 106114751783081)) (lf 128107668906183) (lf 132506789404841)) (node (node (lf 6375858207) (lf 15436128358) (lf 6375858207) (lf 6375858207)) (lf 1116998273120764072) (lf 16040845519) (lf 69826572574767))) (node (node (node (lf 1122313) (lf 8389492796) (lf 1122313) (lf 1122313)) (node (lf 56628003266595) (lf 17046839422) (lf 56628003266595) (lf 56628003266595)) (lf 864796144299262110) (lf 16980336853)) (node (node (lf 29139004465171) (lf 3293453) (lf 29139004465171) (lf 29139004465171)) (node (lf 3020251173) (lf 125357211287616) (lf 3020251173) (lf 3020251173)) (lf 125908377247941) (lf 15101321425)) (node (node (lf 7969822190145161576596) (lf 3162463) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 30789882642452) (lf 16644915320) (lf 30789882642452) (lf 30789882642452)) (lf 1486230763086635074) (lf 9150666052579047833768)) (node (node (lf 53330676293663) (lf 11275395112) (lf 53330676293663) (lf 53330676293663)) (lf 103366643761306) (lf 132505178595529) (lf 131407411994831))) (node (node (node (lf 9887797121271134814212) (lf 17114718431) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 252227970163589156) (lf 139648178307096) (lf 252227970163589156) (lf 252227970163589156)) (lf 106115691421857) (lf 1135030265628426396)) (node (node (lf 117110136316053) (lf 3277079) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906349229) (lf 138551887888456) (lf 15906349229) (lf 15906349229)) (lf 98531217785703672605851654) (lf 59930162274341)) (node (node (lf 102815008776339) (lf 3219847) (lf 102815008776339) (lf 102815008776339)) (lf 1515577) (lf 5167996997) (lf 68726792429645)) (node (node (lf 123708011454617) (lf 15033491552) (lf 123708011454617) (lf 123708011454617)) (lf 68723570810909) (lf 14564368533) (lf 62129789829200)))) (node (node (node (node (lf 1204357) (lf 8892402629997261095088) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 12080783412) (lf 29140078370853) (lf 29140078370853)) (lf 7084401006900703232156) (lf 119311441666201)) (node (node (lf 1302663) (lf 141304224555201) (lf 1302663) (lf 1302663)) (node (lf 128105521160329) (lf 117659824472116) (lf 128105521160329) (lf 128105521160329)) (lf 4765294659) (lf 123710025195727)) (node (node (lf 963857191877664902) (lf 3178801) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8781505959783715651750) (lf 139652339056726) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 44535120437257) (lf 16040927463)) (node (node (lf 1319069) (lf 13422862408) (lf 1319069) (lf 1319069)) (lf 66524279021593) (lf 6375989319) (lf 139104127590573))) (node (node (node (lf 1220741) (lf 141303956185273) (lf 1220741) (lf 1220741)) (node (lf 6641602578041397330052) (lf 15302008932) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 4228341791) (lf 1794139)) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (node (lf 129204227498147) (lf 125356808634426) (lf 129204227498147) (lf 129204227498147)) (lf 55531042086981) (lf 8265145767599913156766)) (node (node (lf 101715094462601) (lf 3162439) (lf 101715094462601) (lf 101715094462601)) (node (lf 132503030833321) (lf 126459138850916) (lf 132503030833321) (lf 132503030833321)) (lf 114912455598217) (lf 132506789388489)) (node (node (lf 14966595743) (lf 16107217008) (lf 14966595743) (lf 14966595743)) (lf 1531963) (lf 53331750412361) (lf 13503584177088541343790))) (node (node (node (lf 79791760605864921497911300) (lf 140754468831420) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96218610196643) (lf 105563317338136) (lf 96218610196643) (lf 96218610196643)) (lf 1144019321196232862) (lf 15101239501)) (node (node (lf 46731190542357) (lf 3244303) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094009381) (lf 136352327729216) (lf 4094009381) (lf 4094009381)) (lf 8412670172896167501956) (lf 123710025113761)) (node (node (lf 1269787) (lf 3178861) (lf 1269787) (lf 1269787)) (node (lf 103366442524836) (lf 138554572243056) (lf 103366442524836) (lf 103366442524836)) (lf 120410282221763) (lf 131407411765419)) (node (node (lf 53330676293657) (lf 12483354682) (lf 53330676293657) (lf 53330676293657)) (lf 35738222026797) (lf 132506252353741) (lf 140203773452495))) (node (node (node (lf 1286277) (lf 1153061708313116862) (lf 1286277) (lf 1286277)) (node (lf 97318121824421) (lf 109962437656616) (lf 97318121824421) (lf 97318121824421)) (lf 141300197744825) (lf 69825498701915)) (node (node (lf 7822230220957683957892) (lf 3277083) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3288719399) (lf 123159530176596) (lf 3288719399) (lf 3288719399)) (lf 127007083520195) (lf 59380406452260)) (node (node (lf 837756402579759250) (lf 1089543) (lf 837756402579759250) (lf 837756402579759250)) (lf 8120639541) (lf 14027432139) (lf 13429788191944442740780)) (node (node (lf 8265006124671624741008) (lf 15436144742) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 106115557187765) (lf 1761367) (lf 132507192107241)))) (node (node (node (node (lf 1335431) (lf 2089209) (lf 1335431) (lf 1335431)) (node (lf 88253503491431971867082756) (lf 12886089792) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9298010295745849426076) (lf 136903762026697)) (node (node (lf 1695903) (lf 141303419248833) (lf 1695903) (lf 1695903)) (node (lf 8560118005452542083208) (lf 126455917625396) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 13624713411) (lf 140202833862871)) (node (node (lf 13745439023113) (lf 3309873) (lf 13745439023113) (lf 13745439023113)) (node (lf 62126769446959) (lf 15705260122) (lf 62126769446959) (lf 62126769446959)) (lf 43985364631560) (lf 15503777959)) (node (node (lf 1302559) (lf 14362386518) (lf 1302559) (lf 1302559)) (lf 101716973658265) (lf 14027448519) (lf 9298240007368015970476))) (node (node (node (lf 73735) (lf 1024091) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 1917073) (lf 1368103) (lf 1368103)) (lf 96114251527134608856825886) (lf 14698504347)) (node (node (lf 14295127719955) (lf 3178761) (lf 14295127719955) (lf 14295127719955)) (node (lf 129205167055019) (lf 136351925076026) (lf 129205167055019) (lf 129205167055019)) (lf 117111478853827) (lf 1843297)) (node (node (lf 101715094446217) (lf 3342663) (lf 101715094446217) (lf 101715094446217)) (node (lf 8855234388183685070992) (lf 138553766936676) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 119311039013001) (lf 128108474212521)) (node (node (lf 12819095703) (lf 16912523388) (lf 12819095703) (lf 12819095703)) (lf 279256166205571098) (lf 62127843418185) (lf 132507192090831))) (node (node (node (lf 7379454313395251101828) (lf 8523604031) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1035920284480454790) (lf 119856968712216) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 35738356162593) (lf 16980385949)) (node (node (lf 83418980732527781374738436) (lf 3178773) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11611234469) (lf 117661166649416) (lf 11611234469) (lf 11611234469)) (lf 47834058006599) (lf 15101272225)) (node (node (lf 10404224882845128286226) (lf 3211631) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 846777897163456660) (lf 139654889193596) (lf 846777897163456660) (lf 846777897163456660)) (lf 129206509461699) (lf 129758144315562)) (node (node (lf 106113677910173) (lf 13422878792) (lf 106113677910173) (lf 106113677910173)) (lf 33539064504349) (lf 8855446076609772716176) (lf 9372026984762365821102))) (node (node (node (lf 1679517) (lf 141304359002305) (lf 1679517) (lf 1679517)) (node (lf 128104984289447) (lf 123156577386536) (lf 128104984289447) (lf 128104984289447)) (lf 141300197728441) (lf 53332690001951)) (node (node (lf 5838675991) (lf 3244321) (lf 5838675991) (lf 5838675991)) (node (lf 7449468967) (lf 131955623329876) (lf 7449468967) (lf 7449468967)) (lf 118211393151171) (lf 130307497435301)) (node (node (lf 1286173) (lf 1187973) (lf 1286173) (lf 1286173)) (lf 3825541145) (lf 14027432133) (lf 132507057873069)) (node (node (lf 2885984291) (lf 16107233392) (lf 2885984291) (lf 2885984291)) (lf 103916399665325) (lf 5839044630) (lf 141303419363537)))) (node (node (node (node (lf 1597603) (lf 2089175) (lf 1597603) (lf 1597603)) (node (lf 125905424130211) (lf 14228267092) (lf 125905424130211) (lf 125905424130211)) (lf 35738356244511) (lf 123709622395033)) (node (node (lf 139273) (lf 9482770506746634698944) (lf 139273) (lf 139273)) (node (lf 25841543503907) (lf 138550545711156) (lf 25841543503907) (lf 25841543503907)) (lf 46734143692867) (lf 122610245099727)) (node (node (lf 252215324504653832) (lf 3277119) (lf 252215324504653832) (lf 252215324504653832)) (node (lf 91882494582086001678942224) (lf 139652607492186) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 110514274869385) (lf 128108608659657)) (node (node (lf 6375612447) (lf 15033475168) (lf 6375612447) (lf 6375612447)) (lf 136902151184553) (lf 14966972619) (lf 69826572574823))) (node (node (node (lf 1122439) (lf 745531) (lf 1122439) (lf 1122439)) (node (lf 3154452519) (lf 16644186232) (lf 3154452519) (lf 3154452519)) (lf 140200686117039) (lf 15101288653)) (node (node (lf 84672462880915) (lf 3178765) (lf 84672462880915) (lf 84672462880915)) (node (lf 1053944579064430763) (lf 116561118134336) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 125908377182403) (lf 53332622835744)) (node (node (lf 119309428072601) (lf 3178833) (lf 119309428072601) (lf 119309428072601)) (node (lf 33538930286629) (lf 136354877866086) (lf 33538930286629) (lf 33538930286629)) (lf 8560262138234951729288) (lf 136904835670185)) (node (node (lf 1318945) (lf 1105937) (lf 1318945) (lf 1318945)) (lf 105015911211163) (lf 101553901283135817486237712) (lf 132507192058031))) (node (node (node (lf 368645) (lf 17249067231) (lf 368645) (lf 368645)) (node (lf 26940786663461) (lf 15704719384) (lf 26940786663461) (lf 26940786663461)) (lf 292768064398032928) (lf 1008926177527169180)) (node (node (lf 99516339626131) (lf 3326229) (lf 99516339626131) (lf 99516339626131)) (node (lf 12685025453) (lf 126457259802696) (lf 12685025453) (lf 12685025453)) (lf 56630151012419) (lf 141302345441441)) (node (node (lf 120407194837147) (lf 3252619) (lf 120407194837147) (lf 120407194837147)) (lf 4161208358) (lf 1053955576194228418) (lf 62129722662989)) (node (node (lf 123708011454623) (lf 14362402902) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311925) (lf 5704810516) (lf 62129856946257))) (node (node (node (lf 385041) (lf 141304358904033) (lf 385041) (lf 385041)) (node (lf 101716705222821) (lf 131952670539816) (lf 101716705222821) (lf 101716705222821)) (lf 141300197630113) (lf 69825364451415)) (node (node (lf 5838725143) (lf 3227941) (lf 5838725143) (lf 5838725143)) (node (lf 12819243183) (lf 119861129461846) (lf 12819243183) (lf 12819243183)) (lf 8486430125394151096454) (lf 129757741613220)) (node (node (lf 4093911069) (lf 11275378728) (lf 4093911069) (lf 4093911069)) (lf 35737953542169) (lf 15906480325) (lf 139104127639757)) (node (node (lf 11476983971) (lf 16912539772) (lf 11476983971) (lf 11476983971)) (lf 139100906021021) (lf 14967038151) (lf 141303419347153))))) (node (node (node (node (node (lf 548883) (lf 141303419117745) (lf 548883) (lf 548883)) (node (lf 29140078338083) (lf 11274616849) (lf 29140078338083) (lf 29140078338083)) (lf 139101174472861) (lf 119311441764505)) (node (node (lf 1302673) (lf 141304224751809) (lf 1302673) (lf 1302673)) (node (lf 101716705222793) (lf 105565196386356) (lf 101716705222793) (lf 101716705222793)) (lf 9445602264933327044768) (lf 105785658228184424664121374)) (node (node (lf 118208171532435) (lf 3195179) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819226791) (lf 131955757547606) (lf 12819226791) (lf 12819226791)) (lf 44535120453701) (lf 7382818854)) (node (node (lf 1286299) (lf 12885426181) (lf 1286299) (lf 1286299)) (lf 35737953443865) (lf 7449747535) (lf 139104396091597))) (node (node (node (lf 303109) (lf 17249018041) (lf 303109) (lf 303109)) (node (lf 125905692598437) (lf 15033171985) (lf 125905692598437) (lf 125905692598437)) (lf 69823350956079) (lf 9150593986187843240088)) (node (node (lf 1319057) (lf 3195139) (lf 1319057) (lf 1319057)) (node (lf 102816082665643) (lf 117660227125306) (lf 102816082665643) (lf 102816082665643)) (lf 46734412161093) (lf 140202699579599)) (node (node (lf 119307280507029) (lf 3227973) (lf 119307280507029) (lf 119307280507029)) (node (lf 132503030849705) (lf 136354475212896) (lf 132503030849705) (lf 132503030849705)) (lf 119310502125705) (lf 136904835915977)) (node (node (lf 10805829787) (lf 1916933) (lf 10805829787) (lf 10805829787)) (lf 1116998273120764056) (lf 8781650092566125297862) (lf 69826438291535))) (node (node (node (lf 40134926082057) (lf 17249050861) (lf 40134926082057) (lf 40134926082057)) (node (lf 6912532515) (lf 92369177608216) (lf 6912532515) (lf 6912532515)) (lf 1144019871287689390) (lf 14698586269)) (node (node (lf 46731190509587) (lf 3326221) (lf 46731190509587) (lf 46731190509587)) (node (lf 3288703013) (lf 126456722931776) (lf 3288703013) (lf 3288703013)) (lf 7822338331541218279556) (lf 17248821471)) (node (node (lf 7969822186296669536392) (lf 3277151) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 32988905898004) (lf 16913350780) (lf 32988905898004) (lf 32988905898004)) (lf 1486237360290627659) (lf 131407546245323)) (node (node (lf 35736342732825) (lf 12080021511) (lf 35736342732825) (lf 35736342732825)) (lf 104466155389082) (lf 132506252353743) (lf 131407411994799))) (node (node (node (lf 1286289) (lf 17114718399) (lf 1286289) (lf 1286289)) (node (lf 252224121671548936) (lf 98967321215016) (lf 252224121671548936) (lf 252224121671548936)) (lf 141300197744829) (lf 1826911)) (node (node (lf 117110136348821) (lf 3162395) (lf 117110136348821) (lf 117110136348821)) (node (lf 8707709976289488486564) (lf 139651399532616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 98531217821735768159698950) (lf 7248584772)) (node (node (lf 120407194820755) (lf 3277179) (lf 120407194820755) (lf 120407194820755)) (lf 4362543157) (lf 5436448837) (lf 68726792429613)) (node (node (lf 7084274890716363292816) (lf 15301640199) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 95507501207548606221221916) (lf 119311307415701) (lf 62129789829168)))) (node (node (node (node (lf 1335429) (lf 9445818464107209818288) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 12482723857) (lf 55528357437477) (lf 55528357437477)) (lf 9298023808194401697964) (lf 136903762043033)) (node (node (lf 1433735) (lf 141303956250849) (lf 1433735) (lf 1433735)) (node (lf 6789194545579406164104) (lf 119858847760436) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 5033730115) (lf 140202833862875)) (node (node (lf 963857191810515078) (lf 3211569) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1450033) (lf 123159932829786) (lf 1450033) (lf 1450033)) (lf 43985364631620) (lf 128108608413863)) (node (node (lf 12684861589) (lf 14227767301) (lf 12684861589) (lf 12684861589)) (lf 106115288703145) (lf 7449731143) (lf 9298240007368016167116))) (node (node (node (lf 1351813) (lf 136904835801273) (lf 1351813) (lf 1351813)) (node (lf 8412490009117514285188) (lf 15435874321) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8523341883) (lf 51683154018330)) (node (node (lf 1543675923) (lf 3260675) (lf 1543675923) (lf 1543675923)) (node (lf 129205167038635) (lf 126456320278586) (lf 129205167038635) (lf 129205167038635)) (lf 97926090784102505085681668) (lf 9371954918371161194654)) (node (node (lf 88520954912905) (lf 3211591) (lf 88520954912905) (lf 88520954912905)) (node (lf 132504104607917) (lf 15705342052) (lf 132504104607917) (lf 132504104607917)) (lf 128107668906181) (lf 132506789388457)) (node (node (lf 10671579287) (lf 16643981317) (lf 10671579287) (lf 10671579287)) (lf 4228358203) (lf 62127843434569) (lf 13503584176538181550126))) (node (node (node (lf 110512261243017) (lf 2089087) (lf 110512261243017) (lf 110512261243017)) (node (lf 127004935774371) (lf 109961363914776) (lf 127004935774371) (lf 127004935774371)) (lf 1581121) (lf 16980386005)) (node (node (lf 46732801155093) (lf 3260687) (lf 46732801155093) (lf 46732801155093)) (node (lf 7315234853) (lf 138551351017536) (lf 7315234853) (lf 7315234853)) (lf 1630279) (lf 141302345490593)) (node (node (lf 32437673631771) (lf 3309933) (lf 32437673631771) (lf 32437673631771)) (node (lf 103366442524820) (lf 139654083887216) (lf 103366442524820) (lf 103366442524820)) (lf 129206375243971) (lf 130857723322570)) (node (node (lf 87045020344130017658339344) (lf 12885426183) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738222026781) (lf 132506252353737) (lf 9372026984762366017742))) (node (node (node (lf 1417349) (lf 141304359002361) (lf 1417349) (lf 1417349)) (node (lf 101716168335525) (lf 116559507521576) (lf 101716168335525) (lf 101716168335525)) (lf 106115691323553) (lf 53332690034719)) (node (node (lf 1237015) (lf 3326235) (lf 1237015) (lf 1237015)) (node (lf 4228259887) (lf 125358553464916) (lf 4228259887) (lf 4228259887)) (lf 118211393167559) (lf 130307766132933)) (node (node (lf 981871590655615122) (lf 1106053) (lf 981871590655615122) (lf 981871590655615122)) (lf 4362543145) (lf 13758980293) (lf 132507057873125)) (node (node (lf 8265006124671490523280) (lf 1916935) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115557187757) (lf 52232641372183) (lf 141303419363561)))) (node (node (node (node (lf 1597575) (lf 2040039) (lf 1597575) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 13422362641) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9298023808193998979228) (lf 119311307448473)) (node (node (lf 1695919) (lf 9482770506747171700960) (lf 1695919) (lf 1695919)) (node (lf 8560118009301034123400) (lf 15704948788) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624729795) (lf 123710025162911)) (node (node (lf 18143619768329) (lf 3277117) (lf 18143619768329) (lf 18143619768329)) (node (lf 62126769446957) (lf 131956025983066) (lf 62126769446957) (lf 62126769446957)) (lf 43985364615176) (lf 1071984270166769830)) (node (node (lf 2214846491) (lf 14630469637) (lf 2214846491) (lf 2214846491)) (lf 136901614280873) (lf 14966989007) (lf 9298226494919463764140))) (node (node (node (lf 188423) (lf 1024059) (lf 188423) (lf 188423)) (node (lf 25841275035683) (lf 16107044881) (lf 25841275035683) (lf 25841275035683)) (lf 106115691405487) (lf 122610245001371)) (node (node (lf 10134659219) (lf 3211529) (lf 10134659219) (lf 10134659219)) (node (lf 129205167022243) (lf 138550948364346) (lf 129205167022243) (lf 129205167022243)) (lf 125907571876035) (lf 53332689952801)) (node (node (lf 119307280490633) (lf 3162443) (lf 119307280490633) (lf 119307280490633)) (node (lf 8855301943827497320592) (lf 139653278580836) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 8560262142083443769540) (lf 136905372803273)) (node (node (lf 14966579351) (lf 17046683653) (lf 14966579351) (lf 14966579351)) (lf 105016045559979) (lf 62128917192781) (lf 132507192090799))) (node (node (node (lf 237585) (lf 69826438225983) (lf 237585) (lf 237585)) (node (lf 1035923583082487942) (lf 123155503644696) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 35738221944865) (lf 16980287693)) (node (node (lf 86321931657363) (lf 3195157) (lf 86321931657363) (lf 86321931657363)) (node (lf 12684992683) (lf 119860189937736) (lf 12684992683) (lf 12684992683)) (lf 56630151028807) (lf 17248821457)) (node (node (lf 10404368998033204142098) (lf 3285391) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4228325415) (lf 129207314800843) (lf 130857655943338)) (node (node (lf 123705863954589) (lf 14227767303) (lf 123705863954589) (lf 123705863954589)) (lf 68723570860085) (lf 1744981) (lf 9372026984762097385646))) (node (node (node (lf 1679533) (lf 141304358969585) (lf 1679533) (lf 1679533)) (node (lf 101716168335497) (lf 125355600674856) (lf 101716168335497) (lf 101716168335497)) (lf 106115557105825) (lf 69825498701903)) (node (node (lf 2080563219) (lf 3277089) (lf 2080563219) (lf 2080563219)) (node (lf 7449600047) (lf 136353669906516) (lf 7449600047) (lf 7449600047)) (lf 127007486173379) (lf 129757943210180)) (node (node (lf 2214830107) (lf 10200743941) (lf 2214830107) (lf 2214830107)) (lf 8120639529) (lf 1712333) (lf 139104127639781)) (node (node (lf 23092294615075) (lf 16643981319) (lf 23092294615075) (lf 23092294615075)) (lf 103916399665309) (lf 51682885550102) (lf 132507191877809)))) (node (node (node (node (lf 873787397950718084) (lf 1892567) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499043) (lf 14362001425) (lf 99517413499043) (lf 99517413499043)) (lf 69823350956091) (lf 136904298930329)) (node (node (lf 270353) (lf 9482770504547611443392) (lf 270353) (lf 270353)) (node (lf 32438747488291) (lf 139650057355316) (lf 32438747488291) (lf 32438747488291)) (lf 55530236715075) (lf 140202699612375)) (node (node (lf 252219172996694024) (lf 3309887) (lf 252219172996694024) (lf 252219172996694024)) (node (lf 97318524526761) (lf 125359358771296) (lf 97318524526761) (lf 97318524526761)) (lf 119311039013063) (lf 128108608659625)) (node (node (lf 2080595991) (lf 15301640197) (lf 2080595991) (lf 2080595991)) (lf 136902151184537) (lf 16040714443) (lf 62129856897103))) (node (node (node (lf 1237127) (lf 1702429936700833850) (lf 1237127) (lf 1237127)) (node (lf 56628003282983) (lf 16912449553) (lf 56628003282983) (lf 56628003282983)) (lf 140200686117023) (lf 16980386011)) (node (node (lf 1220629) (lf 3195149) (lf 1220629) (lf 1220629)) (node (lf 1053944579064422562) (lf 117660629778496) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 117111747322053) (lf 53332622835744)) (node (node (lf 119309428007049) (lf 3211601) (lf 119309428007049) (lf 119309428007049)) (node (lf 33538661720085) (lf 138553901154406) (lf 33538661720085) (lf 33538661720085)) (lf 8560262142083443769480) (lf 9150666052579048063176)) (node (node (lf 53328528793629) (lf 1187975) (lf 53328528793629) (lf 53328528793629)) (lf 104466222637226) (lf 114912858317001) (lf 140203907735759))) (node (node (node (lf 368669) (lf 17249067199) (lf 368669) (lf 368669)) (node (lf 22542605918217) (lf 131951596797976) (lf 22542605918217) (lf 22542605918217)) (lf 292766964886405152) (lf 1135030266031145116)) (node (node (lf 117110136283283) (lf 3162391) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906250925) (lf 15705112648) (lf 15906250925) (lf 15906250925)) (lf 56630687883331) (lf 141302345375905)) (node (node (lf 102814874558611) (lf 3162491) (lf 102814874558611) (lf 102814874558611)) (lf 4161208342) (lf 1053962173398221003) (lf 62129722662957)) (node (node (lf 106113677893785) (lf 14630469639) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311917) (lf 5704810516) (lf 62129856946225))) (node (node (node (lf 647185) (lf 141304358904001) (lf 647185) (lf 647185)) (node (lf 97318121808009) (lf 136350717116456) (lf 97318121808009) (lf 97318121808009)) (lf 7121298999747529801888) (lf 52232909938719)) (node (node (lf 84023517438318590189256710) (lf 3211559) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040468655) (lf 123159664394326) (lf 16040468655) (lf 16040468655)) (lf 8486466154191170060422) (lf 1062977070777794724)) (node (node (lf 4093878293) (lf 12080021509) (lf 4093878293) (lf 4093878293)) (lf 66524816023605) (lf 1941709) (lf 139104127639725)) (node (node (lf 93469629776035) (lf 17046683655) (lf 93469629776035) (lf 93469629776035)) (lf 106115557138605) (lf 14430036119) (lf 141303419347121))))) (node (node (node (node (node (lf 548899) (lf 9445818464107210014928) (lf 548899) (lf 548899)) (node (lf 55528357404707) (lf 11275477032) (lf 55528357404707) (lf 55528357404707)) (lf 139100905971885) (lf 123709622509769)) (node (node (lf 1433745) (lf 141304224686305) (lf 1433745) (lf 1433745)) (node (lf 128105521225897) (lf 109963242962996) (lf 128105521225897) (lf 128105521225897)) (lf 9445602263833815416992) (lf 105785658223678075989245982)) (node (node (lf 711652314142883974) (lf 3244331) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16040452263) (lf 136353804124246) (lf 16040452263) (lf 16040452263)) (lf 40136939708425) (lf 6912786470)) (node (node (lf 10805813397) (lf 12885991488) (lf 10805813397) (lf 10805813397)) (lf 66524816023593) (lf 5302214727) (lf 139104396091565))) (node (node (node (lf 565253) (lf 16712016057) (lf 565253) (lf 565253)) (node (lf 125906229469349) (lf 15033573472) (lf 125906229469349) (lf 125906229469349)) (lf 69823350956063) (lf 9150593986187843141784)) (node (node (lf 1450129) (lf 3219847) (lf 1450129) (lf 1450129)) (node (lf 129204361732267) (lf 119859250413626) (lf 129204361732267) (lf 129204361732267)) (lf 55530505183301) (lf 140202699579551)) (node (node (lf 88520954929289) (lf 3293509) (lf 88520954929289) (lf 88520954929289)) (node (lf 132504104607919) (lf 138553498501216) (lf 132504104607919) (lf 132504104607919)) (lf 119311039013061) (lf 128108608430249)) (node (node (lf 10805829783) (lf 1917061) (lf 10805829783) (lf 10805829783)) (lf 1116994424494424216) (lf 1712209) (lf 69826438291503))) (node (node (node (lf 79790579942186610048679940) (lf 17249050813) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6912598055) (lf 98966247473176) (lf 6912598055) (lf 6912598055)) (lf 1144019871287689374) (lf 16980336845)) (node (node (lf 46732801122323) (lf 3162383) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094042157) (lf 15705047104) (lf 4094042157) (lf 4094042157)) (lf 8412634141899923931268) (lf 123710025179345)) (node (node (lf 7969822190145161576584) (lf 3318163) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103916265447589) (lf 17047568510) (lf 103916265447589) (lf 103916265447589)) (lf 113813212455107) (lf 131407546245291)) (node (node (lf 53328528777241) (lf 12080701492) (lf 53328528777241) (lf 53328528777241)) (lf 1548349) (lf 123709085556937) (lf 140203773485263))) (node (node (node (lf 1417361) (lf 17114587327) (lf 1417361) (lf 1417361)) (node (lf 252227970163589128) (lf 102265856147496) (lf 252227970163589128) (lf 252227970163589128)) (lf 106115691389105) (lf 53332690034775)) (node (node (lf 6641530511650192507012) (lf 3195163) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1433647) (lf 117661971955796) (lf 1433647) (lf 1433647)) (lf 113812943986883) (lf 7248584740)) (node (node (lf 120409073901723) (lf 3309947) (lf 120409073901723) (lf 120409073901723)) (lf 3825639465) (lf 7315529805) (lf 13429734148748914294828)) (node (node (lf 8264866511433774596240) (lf 15301927012) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 95509714830349899919622172) (lf 14295802005) (lf 62129789599792)))) (node (node (node (node (lf 1597573) (lf 9445818464106941382832) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 12483436602) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401697948) (lf 123709622493385)) (node (node (lf 1695879) (lf 141303956250817) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034123428) (lf 123157382692916) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 40686628405315) (lf 123710025195679)) (node (node (lf 1253401) (lf 3244337) (lf 1253401) (lf 1253401)) (node (lf 35737416622121) (lf 125358956118106) (lf 35737416622121) (lf 35737416622121)) (lf 360328107062231048) (lf 16040911015)) (node (node (lf 1286293) (lf 14228168788) (lf 1286293) (lf 1286293)) (lf 106115288703129) (lf 7449862223) (lf 9298240007368016167084))) (node (node (node (lf 1613957) (lf 1153058409375531192) (lf 1613957) (lf 1613957)) (node (lf 8412526037914533249156) (lf 15436226662) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8523341871) (lf 14967070923)) (node (node (lf 1812111379) (lf 3326211) (lf 1812111379) (lf 1812111379)) (node (lf 102816082649251) (lf 15704997946) (lf 102816082649251) (lf 102816082649251)) (lf 97926681079912863791333380) (lf 9371954918371161129118)) (node (node (lf 101715631349909) (lf 3227975) (lf 101715631349909) (lf 101715631349909)) (node (lf 132504104607913) (lf 131956697071716) (lf 132504104607913) (lf 132504104607913)) (lf 128106595131529) (lf 136904835899593)) (node (node (lf 12819095707) (lf 16644087928) (lf 12819095707) (lf 12819095707)) (lf 4094124075) (lf 62128917192783) (lf 132507192090855))) (node (node (node (lf 6198790635083801870468) (lf 8523735135) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338443943) (lf 116558433779736) (lf 127005338443943) (lf 127005338443943)) (lf 35738356260913) (lf 15101239453)) (node (node (lf 46732801187861) (lf 3293455) (lf 46732801187861) (lf 46732801187861)) (node (lf 7315365933) (lf 139650862661696) (lf 7315365933) (lf 7315365933)) (lf 47833655337027) (lf 15101272273)) (node (node (lf 32437539397651) (lf 3342701) (lf 32437539397651) (lf 32437539397651)) (node (lf 101167217803412) (lf 138555109113976) (lf 101167217803412) (lf 101167217803412)) (lf 129207314784459) (lf 130857723322538)) (node (node (lf 87046200935750735069642768) (lf 12886007872) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 68723839311931) (lf 8265082710607389065360) (lf 9372026984762366017710))) (node (node (node (lf 1679493) (lf 141304359002353) (lf 1679493) (lf 1679493)) (node (lf 128104447402149) (lf 117659019165736) (lf 128104447402149) (lf 128104447402149)) (lf 141300197744817) (lf 53332690001999)) (node (node (lf 1677910035) (lf 3178785) (lf 1677910035) (lf 1677910035)) (node (lf 7449485359) (lf 126458065109076) (lf 7449485359) (lf 7449485359)) (lf 127007486189767) (lf 130307766132901)) (node (node (lf 981886983952629915) (lf 1187845) (lf 981886983952629915) (lf 981886983952629915)) (lf 4362543129) (lf 1679563) (lf 139104396091627)) (node (node (lf 1335331) (lf 1917063) (lf 1335331) (lf 1335331)) (lf 106115557187741) (lf 6308945990) (lf 132507192074449)))) (node (node (node (node (lf 1335443) (lf 2040023) (lf 1335443) (lf 1335443)) (node (lf 95119098552483) (lf 13422960712) (lf 95119098552483) (lf 95119098552483)) (lf 1564735) (lf 136903762026649)) (node (node (lf 927837191354318982) (lf 9482770506747171700928) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8560118009301034107016) (lf 131953475846196) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 111063963566275) (lf 140202833862863)) (node (node (lf 18143619751945) (lf 3309885) (lf 18143619751945) (lf 18143619751945)) (node (lf 62126769446953) (lf 136354072559706) (lf 62126769446953) (lf 62126769446953)) (lf 114912455614661) (lf 132506789404901)) (node (node (lf 2214846487) (lf 14630821978) (lf 2214846487) (lf 2214846487)) (lf 136901614280857) (lf 16040730831) (lf 9298240007367613317292))) (node (node (node (lf 319495) (lf 1040475) (lf 319495) (lf 319495)) (node (lf 2751782947) (lf 16107315312) (lf 2751782947) (lf 2751782947)) (lf 106115691405471) (lf 122060489179290)) (node (node (lf 10403094675) (lf 3227913) (lf 10403094675) (lf 10403094675)) (node (lf 837765199746654370) (lf 139650460008506) (lf 837765199746654370) (lf 837765199746654370)) (lf 117111747289283) (lf 6510329936)) (node (node (lf 119309428007061) (lf 3195211) (lf 119309428007061) (lf 119309428007061)) (node (lf 8855301943827497287824) (lf 15705358438) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 7969930299079227113608) (lf 136905372803241)) (node (node (lf 14966841503) (lf 17046741118) (lf 14966841503) (lf 14966841503)) (lf 105016045559963) (lf 62128917192777) (lf 140203907735783))) (node (node (node (lf 368657) (lf 69826371108926) (lf 368657) (lf 368657)) (node (lf 1035923583015338118) (lf 125354526933016) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 292768064666533936) (lf 16980287645)) (node (node (lf 99516071190675) (lf 3227925) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906218155) (lf 123158724870216) (lf 15906218155) (lf 15906218155)) (lf 56630687899719) (lf 15101206689)) (node (node (lf 10404369013426501156891) (lf 3309935) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 4228325399) (lf 129207314768067) (lf 1941613)) (node (node (lf 106113677910169) (lf 14228185172) (lf 106113677910169) (lf 106113677910169)) (lf 35738221977645) (lf 696388) (lf 9372022478413690945710))) (node (node (node (lf 918828892453732484) (lf 141304358969569) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160359) (lf 126455112319016) (lf 128105521160359) (lf 128105521160359)) (lf 141300197728433) (lf 69825498701855)) (node (node (lf 47830836371475) (lf 3178789) (lf 47830836371475) (lf 47830836371475)) (node (lf 11879702699) (lf 138552693194836) (lf 11879702699) (lf 11879702699)) (lf 127008023044291) (lf 129757943210148)) (node (node (lf 1946378261) (lf 10201636888) (lf 1946378261) (lf 1946378261)) (lf 8120639513) (lf 15906513101) (lf 130307900350669)) (node (node (lf 11208532131) (lf 16644104312) (lf 11208532131) (lf 11208532131)) (lf 139100906021045) (lf 51682885550102) (lf 141303419347177)))) (node (node (node (node (lf 1089541) (lf 139654621610198) (lf 1089541) (lf 1089541)) (node (lf 125905692565667) (lf 14362484822) (lf 125905692565667) (lf 125905692565667)) (lf 4362592303) (lf 136903761928345)) (node (node (lf 401425) (lf 9482761497348356702400) (lf 401425) (lf 401425)) (node (lf 1342097980676988962) (lf 105565599039546) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 46734412128323) (lf 122610245099679)) (node (node (lf 252219172996677640) (lf 3350935) (lf 252219172996677640) (lf 252219172996677640)) (node (lf 106114751783085) (lf 126458870415456) (lf 106114751783085) (lf 106114751783085)) (lf 128107132035271) (lf 136905372803303)) (node (node (lf 4228112407) (lf 15301910628) (lf 4228112407) (lf 4228112407)) (lf 136901614182553) (lf 14966972615) (lf 62129856897071))) (node (node (node (lf 1368199) (lf 2072701) (lf 1368199) (lf 1368199)) (node (lf 6912548903) (lf 16912621692) (lf 6912548903) (lf 6912548903)) (lf 140200551866543) (lf 15101288605)) (node (node (lf 29138736029715) (lf 3244301) (lf 29138736029715) (lf 29138736029715)) (node (lf 1417261) (lf 119859653066816) (lf 1417261) (lf 1417261)) (lf 125907840344261) (lf 6510215200)) (node (node (lf 6789122479188201341064) (lf 3260753) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 32989107363876) (lf 139653412798566) (lf 32989107363876) (lf 32989107363876)) (lf 8560262142083443753096) (lf 9150666052579048063144)) (node (node (lf 35736342749209) (lf 10201653272) (lf 35736342749209) (lf 35736342749209)) (lf 104466222637210) (lf 132505178595533) (lf 140203907735727))) (node (node (node (lf 630813) (lf 141304358887615) (lf 630813) (lf 630813)) (node (lf 26940786663433) (lf 136349643374616) (lf 26940786663433) (lf 26940786663433)) (lf 106115691421881) (lf 1135030266031079580)) (node (node (lf 99516339658901) (lf 3211543) (lf 99516339658901) (lf 99516339658901)) (node (lf 12684992677) (lf 131954818023496) (lf 12684992677) (lf 12684992677)) (lf 56630687948871) (lf 9445746397715736690848)) (node (node (lf 120407060603027) (lf 3187075) (lf 120407060603027) (lf 120407060603027)) (lf 3758407702) (lf 1053962173263995074) (lf 68727060930637)) (node (node (lf 123705863938201) (lf 14630838362) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311901) (lf 5704810516) (lf 62129856716849))) (node (node (node (lf 385055) (lf 141304358772929) (lf 385055) (lf 385055)) (node (lf 128104984289445) (lf 138549740404776) (lf 128104984289445) (lf 128104984289445)) (lf 9445602264933595545776) (lf 69825364418639)) (node (node (lf 87421443301523) (lf 3227943) (lf 87421443301523) (lf 87421443301523)) (node (lf 11745452199) (lf 125358687682646) (lf 11745452199) (lf 11745452199)) (lf 8486466157489772093574) (lf 1892455)) (node (node (lf 10805813403) (lf 12080685108) (lf 10805813403) (lf 10805813403)) (lf 31339638497305) (lf 1695823) (lf 139104396091621)) (node (node (lf 1351717) (lf 17046757502) (lf 1351717) (lf 1351717)) (lf 106115557138589) (lf 999917878962077846) (lf 141303419314385))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 9445818464107210014896) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894275619) (lf 12080021521) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971869) (lf 123709622509721)) (node (node (lf 1695889) (lf 141304224686273) (lf 1695889) (lf 1695889)) (node (lf 128104984289417) (lf 116560312827956) (lf 128104984289417) (lf 128104984289417)) (lf 1597507) (lf 123710025195735)) (node (node (lf 963853893275631750) (lf 3309867) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16040583343) (lf 138552827412566) (lf 16040583343) (lf 16040583343)) (lf 44535120453641) (lf 60480052314150)) (node (node (lf 12684894365) (lf 13422362629) (lf 12684894365) (lf 12684894365)) (lf 66524816023577) (lf 6375989323) (lf 139104127590605))) (node (node (node (lf 1122437) (lf 16711884985) (lf 1122437) (lf 1122437)) (node (lf 125906229502117) (lf 15301640209) (lf 125906229502117) (lf 125906229502117)) (lf 4228341807) (lf 9150593986187708924056)) (node (node (lf 1712273) (lf 3227907) (lf 1712273) (lf 1712273)) (node (lf 102815948431523) (lf 123157785346106) (lf 102815948431523) (lf 102815948431523)) (lf 55531042054213) (lf 9371954918371161194702)) (node (node (lf 119307817394327) (lf 3342661) (lf 119307817394327) (lf 119307817394327)) (node (lf 106114751766697) (lf 139653010145376) (lf 106114751766697) (lf 106114751766697)) (lf 128107132035269) (lf 136905372803301)) (node (node (lf 12819112095) (lf 16107044869) (lf 12819112095) (lf 12819112095)) (lf 1116998273120665752) (lf 53331750412365) (lf 13503521126143398363182))) (node (node (node (lf 79791760533807327459983364) (lf 16980484285) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811084653856798556166) (lf 102264782405656) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1144019871287591070) (lf 16980336797)) (node (node (lf 29139004497941) (lf 3211535) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315267629) (lf 131954281152576) (lf 7315267629) (lf 7315267629)) (lf 8412670172895966150788) (lf 123710025179297)) (node (node (lf 7969822190145161560200) (lf 3342687) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103915996881045) (lf 136355548954736) (lf 103915996881045) (lf 103915996881045)) (lf 129206509478091) (lf 130307900137643)) (node (node (lf 53330676293661) (lf 12482723847) (lf 53330676293661) (lf 53330676293661)) (lf 35738222026805) (lf 132505178579145) (lf 140203773485231))) (node (node (node (lf 1679505) (lf 140203773386943) (lf 1679505) (lf 1679505)) (node (lf 252227970163572744) (lf 105564391079976) (lf 252227970163572744) (lf 252227970163572744)) (lf 106115691389089) (lf 53332690034767)) (node (node (lf 7822122132367603810436) (lf 3244315) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288719403) (lf 119860995244116) (lf 3288719403) (lf 3288719403)) (lf 118210990497987) (lf 6778552356)) (node (node (lf 120409073868947) (lf 1105925) (lf 120409073868947) (lf 120409073868947)) (lf 3825639449) (lf 7315497029) (lf 13429788193594314162220)) (node (node (lf 8265006124671624773776) (lf 15435874311) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 95509714816837451367415836) (lf 118761551593620) (lf 62129655382064)))) (node (node (node (node (lf 1204359) (lf 9445818463007429755056) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 12885426193) (lf 55528894341157) (lf 55528894341157)) (lf 9298023808194401632412) (lf 123709622493337)) (node (node (lf 1433759) (lf 141303956119745) (lf 1433759) (lf 1433759)) (node (lf 8560081976655523119240) (lf 125356405981236) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 13356277955) (lf 123710025162959)) (node (node (lf 18143619768341) (lf 3260721) (lf 18143619768341) (lf 18143619768341)) (node (lf 62125695688745) (lf 126458467762266) (lf 62125695688745) (lf 62125695688745)) (lf 40136872591368) (lf 131407143297191)) (node (node (lf 1548445) (lf 14362001413) (lf 1548445) (lf 1548445)) (lf 136902151184565) (lf 14027448523) (lf 8855504637150434525356))) (node (node (node (lf 1105927) (lf 1040509) (lf 1105927) (lf 1105927)) (node (lf 8412526040113556504708) (lf 1916945) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 8523341855) (lf 14967070875)) (node (node (lf 1812127763) (lf 3350935) (lf 1812127763) (lf 1812127763)) (node (lf 129204361715875) (lf 131953878499386) (lf 129204361715875) (lf 129204361715875)) (lf 112713432342723) (lf 9371954918370892693662)) (node (node (lf 119307817394325) (lf 3260743) (lf 119307817394325) (lf 119307817394325)) (node (lf 7084346957107568115856) (lf 136354743648356) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 128107668971721) (lf 136904835899561)) (node (node (lf 14966579355) (lf 16912449541) (lf 14966579355) (lf 14966579355)) (lf 4228341803) (lf 53331750395977) (lf 140203907735787))) (node (node (node (lf 7379382255801213173892) (lf 8523735103) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 783718705347707014) (lf 117657945423896) (lf 783718705347707014) (lf 783718705347707014)) (lf 35738356260897) (lf 16980385997)) (node (node (lf 83417800140907063963435012) (lf 3326223) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879686315) (lf 116561655005256) (lf 11879686315) (lf 11879686315)) (lf 56629748359235) (lf 17248821465)) (node (node (lf 50029725442067) (lf 3162479) (lf 50029725442067) (lf 50029725442067)) (node (lf 103366241058964) (lf 139654620758136) (lf 103366241058964) (lf 103366241058964)) (lf 120410416439491) (lf 1071986469458493610)) (node (node (lf 87046201075363972919820304) (lf 13422362631) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 33539064504365) (lf 8855446076609906966672) (lf 8855513644349823500462))) (node (node (node (lf 1417373) (lf 141304359002337) (lf 1417373) (lf 1417373)) (node (lf 101716705222823) (lf 119858042454056) (lf 101716705222823) (lf 101716705222823)) (lf 141300197744801) (lf 69825498701911)) (node (node (lf 2080579607) (lf 3211553) (lf 2080579607) (lf 2080579607)) (node (lf 4228243495) (lf 15705210964) (lf 4228243495) (lf 4228243495)) (lf 127008023060679) (lf 128108474179749)) (node (node (lf 981886983818403986) (lf 1089553) (lf 981886983818403986) (lf 981886983818403986)) (lf 8120705081) (lf 15906480331) (lf 132507057873101)) (node (node (lf 2617548835) (lf 16107044871) (lf 2617548835) (lf 2617548835)) (lf 139101174472891) (lf 6308945942) (lf 132507192074417)))) (node (node (node (node (lf 1597587) (lf 2089191) (lf 1597587) (lf 1597587)) (node (lf 99517145063587) (lf 14227767313) (lf 99517145063587) (lf 99517145063587)) (lf 4362592315) (lf 136904298930377)) (node (node (lf 1187857) (lf 9482770506747171569856) (lf 1187857) (lf 1187857)) (node (lf 1400875) (lf 136351522422836) (lf 1400875) (lf 1400875)) (lf 1613893) (lf 140202833862815)) (node (node (lf 252219172996694036) (lf 3211583) (lf 252219172996694036) (lf 252219172996694036)) (node (lf 91880723694654925561987088) (lf 138553095848026) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 128106595147973) (lf 136904835916005)) (node (node (lf 4228128799) (lf 15033171973) (lf 4228128799) (lf 4228128799)) (lf 106115288604825) (lf 13893198023) (lf 1957999))) (node (node (node (lf 581639) (lf 1040443) (lf 581639) (lf 581639)) (node (lf 56627600613411) (lf 16643981329) (lf 56627600613411) (lf 56627600613411)) (lf 140200686117051) (lf 15101288661)) (node (node (lf 10403111059) (lf 3260681) (lf 10403111059) (lf 10403111059)) (node (lf 1053937981860438178) (lf 109964048269376) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125907840311491) (lf 6510329888)) (node (node (lf 101715631349897) (lf 3342667) (lf 101715631349897) (lf 101715631349897)) (node (lf 1482805) (lf 131956831289446) (lf 1482805) (lf 1482805)) (lf 8560226109437932765320) (lf 132506789159081)) (node (node (lf 8191210140627843104918) (lf 1187847) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399583387) (lf 101553310987325458780586000) (lf 132507192058063))) (node (node (node (lf 630801) (lf 17249067247) (lf 630801) (lf 630801)) (node (lf 1384489) (lf 126454038577176) (lf 1384489) (lf 1384489)) (lf 292768064666533920) (lf 1135030266031145164)) (node (node (lf 117108257235091) (lf 3277077) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686309) (lf 125357748158536) (lf 11879686309) (lf 11879686309)) (lf 47834057990211) (lf 123709622460577)) (node (node (lf 102815008792731) (lf 3342703) (lf 102815008792731) (lf 102815008792731)) (lf 4228177943) (lf 981897982156300482) (lf 68727060930661)) (node (node (lf 123705863954585) (lf 14362001415) (lf 123705863954585) (lf 123705863954585)) (lf 35738221977629) (lf 696340) (lf 1974385))) (node (node (node (lf 253969) (lf 141304358969537) (lf 253969) (lf 253969)) (node (lf 128104447402121) (lf 15704850472) (lf 128104447402121) (lf 128104447402121)) (lf 141300197728417) (lf 52232909938767)) (node (node (lf 5838659603) (lf 3195173) (lf 5838659603) (lf 5838659603)) (node (lf 11879702695) (lf 139652204838996) (lf 11879702695) (lf 11879702695)) (lf 7896134315035445444742) (lf 127558718357668)) (node (node (lf 2214830101) (lf 11274616837) (lf 2214830101) (lf 2214830101)) (lf 35737953542185) (lf 1679557) (lf 130307900350637)) (node (node (lf 11476967587) (lf 16912449543) (lf 11476967587) (lf 11476967587)) (lf 139100906021037) (lf 14564384919) (lf 132507057856689)))) (node (node (node (node (lf 73733) (lf 2039929) (lf 73733) (lf 73733)) (node (lf 125906229436579) (lf 14630469649) (lf 125906229436579) (lf 125906229436579)) (lf 4362592287) (lf 9150593986187843240136)) (node (node (lf 663569) (lf 3162371) (lf 663569) (lf 663569)) (node (lf 1342104577880981547) (lf 109963645616186) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 55530505150531) (lf 140202699612367)) (node (node (lf 88520954929301) (lf 3178821) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030849709) (lf 15705309280) (lf 132503030849709) (lf 132503030849709)) (lf 114912455614601) (lf 132506789404873)) (node (node (lf 6375596055) (lf 15435874309) (lf 6375596055) (lf 6375596055)) (lf 864792845361676440) (lf 16040714439) (lf 69826572574799))) (node (node (node (lf 1630343) (lf 8389500989) (lf 1630343) (lf 1630343)) (node (lf 3154436131) (lf 17046683665) (lf 3154436131) (lf 3154436131)) (lf 140200551866527) (lf 14698586317)) (node (node (lf 46730922074131) (lf 3260685) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288703019) (lf 123158187999296) (lf 3288703019) (lf 3288703019)) (lf 125908377215173) (lf 15101321433)) (node (node (lf 7969714099905612644488) (lf 3342673) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 32989107363860) (lf 16108044400) (lf 32989107363860) (lf 32989107363860)) (lf 1663051) (lf 9150634525732254580904)) (node (node (lf 53328528793625) (lf 11274616839) (lf 53328528793625) (lf 53328528793625)) (lf 855787295844155546) (lf 123709085573321) (lf 140203773485287))) (node (node (node (lf 630829) (lf 141304358756543) (lf 630829) (lf 630829)) (node (lf 26940786647049) (lf 138548666662936) (lf 26940786647049) (lf 26940786647049)) (lf 106115691421873) (lf 1135026967093543068)) (node (node (lf 117108525703317) (lf 3227927) (lf 117108525703317) (lf 117108525703317)) (node (lf 15906218149) (lf 136352864600136) (lf 15906218149) (lf 15906218149)) (lf 98530627489893313900199942) (lf 1876069)) (node (node (lf 120409073885339) (lf 3195259) (lf 120409073885339) (lf 120409073885339)) (lf 34088618868758) (lf 1679437) (lf 68727060930605)) (node (node (lf 123708011454621) (lf 15033171975) (lf 123708011454621) (lf 123708011454621)) (lf 68723570810925) (lf 14564368581) (lf 62129722499121))) (node (node (node (lf 647199) (lf 141304224751857) (lf 647199) (lf 647199)) (node (lf 128105521160357) (lf 139649252048936) (lf 128105521160357) (lf 128105521160357)) (lf 9445602264933595545760) (lf 69825364418591)) (node (node (lf 118207768879251) (lf 3309863) (lf 118207768879251) (lf 118207768879251)) (node (lf 12819226795) (lf 126458199326806) (lf 12819226795) (lf 12819226795)) (lf 8486466157489704943750) (lf 61029808136231)) (node (node (lf 10537361557) (lf 12482723845) (lf 10537361557) (lf 10537361557)) (lf 66524279119913) (lf 5436465223) (lf 132507057823949)) (node (node (lf 29139809902627) (lf 10200743953) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472885) (lf 123709622509781) (lf 141303419314353))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ada5f2c23106b12e0e16e8074932f30c44b9896d003a26ac4cb8b83102226cc41b882f106a25fc4d7899313462f944bd836313060fbc4248be38c8e2db25c1c99706c226ac618897312da00745f18983102226cc1b1836b106e20bc41a897b12ee25fc4d7899307ea0d2c1a480dd04422e0a4cbc9ab186225cc0118021132e20444d98837105e25fc4d789a317ca0d044bd4be592da00741ca83f510920d2c0c68b6c932f26ac5f1898317ca265c40a88131022263c4cf89b3105e108433789af10fe269c3cc885498730bf412a4c3785ba0d32618c0f1186130d64658953123130ce26a87009863263c0128021103226cc4178835135e264c2ec8641131530be112872b185b1dac37a4c2b8bca0d3a614c38b17f52fb61c58bec928325744a04c2787d20d22467c947115f020445788ce984b11643ee86ba9847059c31a4c21982a266a60fc5b5183b198c35d4c1b82ce0f0a60cc77f00e9305e3398854982b009401186e6982712fc3794c118f06203a607c77f101d300e3c18c02981b1e643804c0b89aa1c12604c7990e05301e1818094980b132c3804c038f0a01d2471c95d11c530061e2845697ff06d422348e592c223925fec7570dc92fee196848297f30fd41de4bf78f76170c4054bf58d32154c31a4bf38f1201d25f8c025004217625f7c43716d52fb6196848497d7155431a4be9880201d25f1c87711062f8a5f3c4d30e012f9643a888117c726cc41789ae91fb256447e4be1804600841a04bdf897e14f25eec77310912f6e26e85ed17b316343804bd791922f564ac892c97a719dc26e85ec97a30ffc2424bcf90e20ffc4244bcd87a60cf25e5c36506812f262bb8074978f129c3734bc58dee1bd42bc878100e92efe2cf8bbe97870acc3a94bc183fa0d3a5dfc30701292ef62aa82b30035277e4ef8b1e977708f43814bb985460efa5dbc5d50996125c24a4bb381f203dc5b24baf94a6032c5464b93918a02025c5c0bb0bad277e5c98b2713be2e2c5744b7983fa1be24efcbb3164a277c5bc82ab144a26642b6865500e92e4e5d98b2513be2de41558a25133220d4585854d17252e2e5d98b2516f2277c15882b3055628944f08999175e0f145c583b707de0fe41fa801b157e01d45468547012a2044591837b067e02ec06580b901fa294a5dac41d01012ebe5d98b2516f2277c3a382ab144a26642b6807503062eba5d9c9df16f20ac415982ab144a27844cc882f10622c9c58585550aa6153400d809500ea059c21f8bb1831e0ef25d7c84910b60ef25d6c43507792eae078835a9753129c2ea4ba7847a0d625d2ca53171b03c42f749df96f20aac5128999171a277c593882f106a2c94585815f1705277e5c68b79055628944f0899913be2c944188b0b02ca057c5c08075174315ec3a549df971a277c512899903062db45d08ba390ae21225d0ca251332060c5b6874a971b2e844f08a2516f22e3431a8b0b106a2c9c4188b2505620acc4cc8ba316da1dcc4218655031a2c6c4348ae9082a10fc21b8811012a2afc591836f06b617540758497094e02e456a801b09ca12525d1c74b1743278451289df171a18d45858835164e2e0421f83bc971b277c5bc82b105562e345858835164e2e7e43283bc971b28944f08999171a2c9c4178b25173b19145c9c64700e9277e5bc82b1144a27841db8b93164e277c5928831161618d45c6c6a10d3e02524efcb93164e2de41558a2513320fe41f783f5171a01d455f8a8d102e2c744088b2306f60f1419e833f13be1e5c3a549df944a278451189df132e1c0c38081ef10321d2c57d8b8109ba136c12281910102194c4638ae9114a03144518006973703142eb4b9989aa17b25cbc6f90de61cbc1144b71800e083c5b84b9396f20aac5128999105e20d45928b0b07f22e0e322807496f32de41e089e1144a2e0c5938b9317021d4c3a68b7913322e3459288311616154c04a8b95887a0f0a5c9cb83164e2de421f83c2971b0fe45b64b8b944a26642aa854b161620c459283f907ee01d25c1cb79144a26644178b2517160f044178b2507f22e0a5c5c75116da0fe41e04b79944a27844cc8b8b03022de40b28b8717022c9c4178b83164a2db43a84b878e9a1d4c170856f00e92de65c58181144a26645858b8710622de25c5ca2513322e340b3815b16160eec4188b8b164a2db43a64b8d9332278451283bb035a2e2c3a687530ade2e3400d8b8f02be154c03a809505be2e4618181fa971f060c0b54b8d944a27842aa85511616025441a843d164d2e2e0d68a2513c2266418380950f8a166c5938751105e20d45928b0b02be2db25c3cb0b10622c9441a8b270ea228944f08999078a06041f783f707ea2afc03a8a8d0a96151c5c3816100361d343cb87bf163a2e2c4088b2297170dec381833d171308c40fe81fa970f2c2c41a8b27144a278404a8b858f8e1d325c1ca25133220bc41a8b2516160fdc2a6807497031f1c3e2809496ff231c5bec06116f7229445d4b7996da2c925bbc89f000d2dd62aa875096e7001c5b8c061113e257445c4b6f918a257449c4b6d8ef61de403a4b6b87d20ef25b4c4e516cf153c24a4b65848609145b1c0070102228c4b088c696c3231c0404b5f89221d2a5aec36f158d2d6e07085e696b3089437b4b5796a62d541b9836f044a299a5aac36106922d4e1b4836f1505) (ReplayFast.packedGroup 6 0x135468bc81714592ed63cb8bb5101534563be8cac9a2720d45208a01144a33ec688c6651719343e41a8a409a1b03ac2f74d0b8cca32ea683c85b0cb9341600b8167195d21d629a8a148cbb204443a80a5014202144dd806700c625c4682886d10f2197451887af102e0eec1de8a2d056618c40b3801b04aa1d2c3aa87f50ed628a437286e303fa125c1478495140a132c64c4d05946220644dd808310ea0ef442b83bb102e28b46828167021618c450e897117861d2c00d884300ca019c3ca8487136e25b404b80631a0e21f433084b917b612542658d098e0a2ecc2f84d07908628f43aa884100ca019c3ca80a30142284444e83d90d9e18dc5048a190bae02ec09f834b069e08941d34d05810e0214041806700ca018c510816b002a005c15b85570e96210c67ac8311479337e075835a977b301424a4875908a019c032806310ea2824209887b10ee21f42388a351472198432e8845147a0f1405180a1010626ec4b8885710320da419f833d108202ec0fe87550eae28c4514874d0e961be41db8bbd0bbe02e40a3810890eb211451e83c5014e028404389bb19ea1b3c43a8879146a215c40c8817108220c43aa875714622884514874b0c6e155450c84ff0baa125c37c86f30a6a337a680c7570dc533d6408806300ce2114330865d144a0fa45088a3d078a28e444e836f19ea02ec0708a010392045c0788cfb9032287267ac36f136e25b404b89bb12e233dc40c8817143a28b4420875514621d2c3a68631177a2f6c05480b901d60d6c2f885ef06ba068426d8b6499e70d5c2f74b9f8eaa1bd235fcb9f19ea28f435f8637106228825cfcb9f146a198c5128ccf142a33cc50e86bf0cc6029c05180a10bde17b45c680eb099628043098b93972604fa675c36914112e7e675885919d633d46808a11147a33ec1e283cd10622834510862f173d340651e8d01086e340e4198a0c9a0328f405280a309020f1467d4cff902228e267ec23d06b933ee05380a5108233e63aa880b19ef1ebc5184cf599e61afc04380830c82192c3544cf3903233ae6758cf1947a33be4178a4099db03840a34ceb8d7e021c04186410c961ab25c9c5e50a6922864508245172533a620a835899cf1d544244cb1899632c2666c0bb1999339606d834e99c70e9c1a64cdf844a1d0266ec86d196933561d080e1074d333624b85e69147083437246bf80ce018c35f88a30d221a6c32c48a39146198c03380631482333432c862d19aa28d4518876d014e029466e880b0f2e337c670ca11014a028c653885499bf0294053876d10161e5c66d4cdd99ba1db43f5874a99bb1db405380a519b21e5c40788871422336e210885499b3029c052880d1086202266acccd0d7e28945208a190cc6335266bc7550dc5335666785e9136e025c2ea86b50b5a206c516879910aa1c0c38082ef085e122426f8bd797ae0202669c0cb068133465dd8a04999f16d435a4ccd94821afc3438835144132de106833c976f1db43ea4bb58eda28c2454c0a501460d841b78bd11421228e35f806700c61984343865e8d7f021c04188a30d7e1aba451c06700c6228c330868b0cbd228e50c8a1d0cc6021c04189bb12e21afc51286a9196e18a4316862f1022205c432861f0c4628b44518bb70bde175c07580bb115202e40f6801a91530cdc08689b712da17bc2f685d50bae02ac2448007113e228446880cf114b05dc35b48a3821a28e433189b712da028c0508097137625c45048369176e17bc2f685d50bae03ac05580f90912137405d813d16ca02e41ac801b03da22a40038a0d11460ef445283ef118e2ed45084bb7976e17b2665c2430e0522a650489b712da029c05080970bde17b42ea85d7015603e42658489092e03340038537113e229c45088a911da239c48281531996112c0e586b6999728e4504836914220e8420b83c70e6e1c941ac8455076228d4516824506260a72664c4cb0bd9331611e8a04996b32d451846bf8d7e32de50c8a1d196e198c6628cc7971a2802662c0a301422e2c09f4cc38c7633064178a3c997f0c541324cbd899614d265dc1c90d6d32e633185ee996f198c07585ef143932d605380a50f5e1db44054cb3862a1f8a658c7970e0132be2ac8634995b21b44244cab81e22802654c5b50fcd329e20a842b09020fbc5064ca58f2e1c0a651c4a50dc5328624d84cd0a1d327e12d8118993b03c464dc41706b5326611e8704992f12a43714c95800e23ec649c961114532460e38b7f96fe0202647c0f10be1323616482c308b5322e078835c991316d43f04c8787260a52642c0c7067d320e06585d89903072435d4c7f878e115a63ec5e1069d31ee118870298f30dec63bc3c7067931d645c806098e708345e34c71886e12025bbc8a116ed31be06585d698db032c19f4c6b894e1b8a499c95d12651036248856b098d102e206806f081531a64438c670ca62fa2633c8490caa300a607c5c9181d2fa62018be898cb15d42b886f298c7193c5f988490ca22fa2630c56d0aad317e2bd80750ca21e4a62ec5770985316e2bb84c698b3019403380a70f26203a62bcc5118ab1e245ce4c5398a21e145ce4c51909210045ce4c4f8b36163c4064c4d8f7617044064c4b872e07840a24c498c321b72623c3ff069531160c48c0298870cb423e4c41901e30fe17d8804987b09241484c3b8cca)) (q (ReplayFast.packedGroup 6 0x15fc2f64d6380e201cc2044d61869a0d240c580e69abf15d42e64d5d882e0d626adc8391621356610c86f4980f00f46034d57954220e45734d55805200b42f34d5395422ea454f4d1393ea0252684c81110322c1265ac7af15dd329e4ae88c4929f12442ac492d945a22e4463c299198122a64ae894e853328a414c8bb7172618ec5da8641143217a405380a10baa22a424b84a71402188c50a85350996323a454ca2d176a2e4c3208a190c7628942ea84970952129c25085d7115219bc45cc817148122a605d8a15021a28b44db80a70146028404b896d0bda17bc35a86b7099603ac055857f032a05dc29b813d09c21c941b0892b125a28144b089591176234c4788061019e072c450c209113f0f5419e4299976a2e4c3208a19145226dc04b896d053217542508d0885332ed42658b930c822edc2f4863b144a354c30f86231452286405380a1115228442ea8497095214dc2eb8299148233745da8bb7172618ec51286410bd2286451c8d530c46187c26588a9142228a42ea84a90142029c24b85370bae0a6452084db09ba1bf451a873d113e17bc33888c70e06329c45089b7012e25b41c88a09018a2d92450c231136e0294050809712da0a2c0fe86e50eb6018445088b8994f26dc04b896d01862d92463c9b7012e25b43ce8081118e258445d8ca70d7a1f643ee86e5196a01840bd836f08b532d61b78c8c994f025c4b686b3038e01843ad83130fcd227e05d8b930c7628945da84db09ba1afc4db80a30142025c4b680eb0bd602ac09e86b706c207045b2870306b21e5c20a84171a2621a214cca2909b6137408689b7012e25b433785ef0d6a1adc05581c1038e0a6451a879917661c0a14cc501136e025c4b687d70e6e16e45028939127625744b0889f118a22ec4698007010201840678237040e0a640f948a9972619045db8bb50bd218ec51c8a251aa6187c31186fd1432029c05180a11152290433785d50bde125c07585370bae02ec09e8397194e1cf2454ca390dfa029c05280a3014221c445485d7196a175405d84970a6e1cf41cb848317a204f265ac871196922a643888a89aa728a450c89b7012e25b42ea8497094221d4684cbdb1a112ede4088bb69a97129c2854ce18eb61b925dbcd4b148233844418a11102628b45db8a350f322e4c6a5863b144a2ed46a8c66f19b533864098a2d176e28d452087991726352c31d8a25176a19bc6708bb5102628b46a58b9314822edc31d8a250cde28d46a7c79919b52ede6a5887f196a2e4c6a5887f176a18ec5128813145a29045db866f0e662e6450a4d4d862a1f9a43ac0a70142132c26a88749a9728f46a4c82f19b1351e3b58a309a8b19bc6674bb5976a28e440a8a1c976b28745da8d3c97a3105466f4bb5943a20645208cc5146a2e4c04280830c7619045128a19103628b45e88ca71422111c2108a310eda2ed4422835b172635143cb874b0c620ef441b8a0c9a8b26dc04b8971137625b442a88370cea19cc2eb8359141a02ac1de83bb16ca059c159848700352ed65208ca7142210845c9863b144a190450c8a2d136e025c4b68bb4994f29045c9863b144a190450c8a2d136e025c4b68887194e2ed65da8d4510aa19d433987010e06175c2ea848901562d925e8c0a501460d841b78369142228244438bd09a8b22a41ad4d2d802e02dc6574cc5972633143208d3c998b33143eb8b93136e028c0508097010a25b40438a191a7a18ec512881b0bee206451687d314821e645188d2d10aa19d433987010e0617542eb848901762d9405580bf06b628041b0813c9a5b2e4c20a842b084228345088ca707de210c6964d438eae31aa6a0c7970e9934fe1cb847a998b331469eca3d1a7720646774d2d8e9618c41de4cc58d7e20645208cc50bfa132c40d8c0d14593316075881914822e4c3208a19014a028c40d8a2d1a760d6c20a842b0842283450883ef08f634b41cb8cc506b934ee05180a106c20dd45008d379716051a696c0831376041468dc0b70779344e32e8a0c9a1f16d4663c1c90d792e4e35f80a70146018c0338a21198e2e4c32c865f1a5a343a5c9ccc71442029c05180a11a36192c5128d37146a344c50e8665199e344450a8a010bda17bc26580eb1725344e6898a209a73029c05089bb010e14ec29e84b109fd34de69c8d1b10da34da69ccd1b144220d465a8a4099b320445204bb7814e0294042808719b22edc4074bb5814e02945da4ca7814a028c6534d379a1e28825efc0a701422f7a69ac4d51a6716d42854d3190422122697c4970ba934b643786dc9a5719945cc4d298e52304a663ca21198e344c50e4d23844a1c6c37b4d139032343a67fc7731461331e5108d0f198e33fa67ac0a501460e3c5e84cc79a261b3c35f806300ce331c67a8a191a46197a693c3c51091348e5108679148219ec33b85d70baa348c68b4d258e361bca691c8a91a46105443487971a4a17ac1ab87069a4b26dc04b896d0be2135426d8a150c32280405f8b6506b9348e1ad89b7012e25b42f580f11402186450a849917661c12690c35b17660d62464c8c9010133d65108d130c9633d268fc4d50be1347626a8c8e998f28846638d0e9a331c5437948a986d222a45044cc79a2617b466386191a32285268dccf51441344e510806300ce289432c8d130c06184c50e8a150cca20d452085ed1a33) (ReplayFast.packedGroup 6 0x2bc46f0830b15e6112c1d4872504fa2bb440e8c27150e0da43f18de59096285c4e9879710d2198c2f785ed01f21bfc6e183589bc31d543ab8af51b8b0fbc4244c3984f6368c579804b050e112c1d48a1713a611f41e283e918722a1a6d1c7391b2318744164d77867a0d746d581fd1b2130e61b4833d03fa0a5414587250e6e08c45768af106ba30241ac80f91b8909ee14383a9131a35dc6e78af3187211e423a83bd1b4636a454383691b66369452680f106b60d7413d8dca9b771e5c4298de484f71cc41968af1061617a42258a1713a6212c43e88170c462bb46f08ddf04f62e7e5cf87e29b6702d40bf80e89b4730e423a83bb065a2bc423c832706160a1c6e78af30bd235dc22583a9142e274c4c68aeb1b460d2c54383691b4a2934078835b06ba0bbc1188db315ee207421787251b9a0a440208dab0232031c6dd86b11112073c57a88ed0eae25743f188c50f3e02026f2c5f309961c4a6e6c1f7045d36ce2258a1713a6212c438881715ea2bb43ab8ddf0fc53696025813c9b4730e423a83bb077a0cb4578832706420a1c6e785e913aa28644c680b502fe03a403a8c27042e07f415b8db3095e152c24a84e9103a1b944388dcc98730a1c6e78af31aee28644c68c3915d61cc46d48a8706d2369452680f106ba08c41498da31b5637460dc847a9b4b1cc40258295052607f410c822306820cf405d83c5027a0eec0ed82fd056e01d43ba8d7e98730a1c6e78c39149a03c46d28af71bca37445784de595ee28643eb8dc71b3a0fbc4494da59872286443d887110fa2bc457a8d9d0eae36261e2884098730a1c6e78d77009636245748c3915ee19bc6d28ae90fae224c1f7847b1bc706e435b4c3993aa28644c6887b10e2205c42b8af115ea1d5c37281fd05162bbc6be82b3187137866ef87e50e021694265853a9bbf370c37f81a10be537760fc83ba9b97372c57b4db39b66006a6edc04b0c3a05126ecc35710a9375e6d682949bab03c45264dcf90ee373c57b4dab8082012c52680f106ea046a6bbc2870bd227546bb8dab0e62275450c898d1a360fb41f58075097a1bcc3ba8aee9aef0a1c2f489d51b5635dc57b89d5050e17a46d083ef1a3711ec68d81a50215374e16883ba9ba322446dd4dcf910636826bbcaeb1aee03ac43b887b10e22bcc5788af50eae1b940fe828d052a08c40258a4d06ea0d726bbc2870bd227546bb8dab88ea346c6d5810a9b9b1d5c57a4d778e722bcc3928aed0e6e2bc407582870bd2112c1d4825713aa285c4e98dcd15ee21c443e8af515d21d5c37281fd184e2a1c1b4835d06b608c4122828b009604240c88dc31aed373607582871b9736ec6e3c8891b4136ee6c08ae8850f2b941438db990362bb26cdc23106b90a1e5728d9b050e36e46dd4dc18eaa1bea6dcca19131a36e4193881915ee36d46e44db98e6236a4543881515e60da46e08dc7143236e46e4cda115ed371e5268731102a2bcc6d48a8706d2112c1d48a1713a62864425887b10fa2bc46ce8da304620d741ac80ef1b8b1c0c6e1c79b0f3a30d60408c3508613706304804b0286051405d8479068207f414a428795ca0a1c6ddc81915ee36ec578832d08fa36fe1f78da09b771e644178af507de11f41858ce70fc524366c583bc850f24346cd8ae51b1a0a1c40c8af71b7636926dec5b916df2dbc0404dbb95d628644c68799181208c46dd830b064e1f8c3ab8db515e936ee5758a19051a07f4372875715ea36e61f788891b3936de15583be850f28644c6873715e2206457b8799181a132c143860511260fbc6ce83271b6b2e746cf4da785660eea6cfc83515cd0a1e57b873715e2275450c898d105e2bd41f788891b3a0ef41858321050e1f8c3f287550b4a2bbc29a840d0bfa06bc3a585a1012936761de8d8b08f524365758d9b15ca2634304804b028a07544868d9f15ea369c5728d9d10322bda486c6090096051437e89d508f211dc486873705260a540fa825505fa0eea486c6090096051423c844b142e262c578881915ee1e6428082571b261d643ad8c09181a08c412284cb051607f43738497091212ac29a89230b4a25643f2890d062d36ce05a83bc9b630cb45784daf878a36b60fe833c9b5706ac1de4da3878a11d46d14da9844a309a6d3caf1065a1cdc23e829505260fa41f581f5045d367e025860913aa28644c683ef08fa11fc190832703b6025403a84eb0b7614d42578c5a9b3b1d5c6ce4d9b9b2a367c6cd4da595e2221c6d04da3867a07f41464d9b95ee366c6d0c82f15e9366e1f78d1b13aa04140d58d9b077d367e57280ff0202365450c898d1b2e2bd41f783bb077a2bbc0c182ab173a05aa6cec7991b25366e50c898d106a2bbc5738d9985562e726cbc82f15ed365640c8ae49b271b943f1870303fa0c2c6c8c2310515363e1b48a869b1b20545724d8b834605f40f24d898096078430c81449b0f125c2d285349b0b154424a4d839122172c4064d818cde17ba6bfc4bd0de535f61e183bb03022e1a6bdc3e908f535e60408ca7116130663aa87e68f1b1e0460c478b8f1601cc3c64d778eae1f843f186e50b5a0b0c6bac3171ae7020465389089ae3137c484892992ba24a2222c07100de1e3a221c445011e110a27bc4f70b22167c4044d6f86020ada6b6c6550ca601d26b5c64f0ca201d26b4c6691975359e33686bb1acb))) (q (q (ReplayFast.packedGroup 6 0x1e642da87e50fc2302442a82c7048a37ae33a8d749bd3073c21b8d969bcf0d9c5d54de58096051a6f0c2230529375e11186f49b6305f423f4dab85460c226c9c7750e9615ac3794cb583060ef2653c1af077931166228848986b1dbc3b88074983b2db44244b9f85560eea0e7cc351432263457781cf15ea0fbc42483bd03062db20e7c82f039d2e06653808084f70b5415b41cf95ee073c567827b072e293440c8ae5191e135465a427b986a09ec57981cf1b262a1c1b48b9f15d220645728c1d06160c841938db110322b942258a19131a36ac3f18b811ad62bd25c0c75513aa28644c6875715d62bbc6eb81d9012a2e0434a88689baf11fc1e283ed067a01d40fe8dcf8aee1be26d5c3a91bc932d640b8aec983b275450c898d08fa120c1e281e1067a293402781fd01e2366c1454b9f986a073c5678dab07de2bd460e8755173e2bc41968483037232d4434880b0cc6372e2d286ba973f073c567827b15e630d46d583ef15ea30743aa8d93150e0da41e2833d03fa0fac50c898d07da01d440c875715ca2bac5778b9f0e9615ac37c4dab88fa11fc185832d037236ac5784c1d839e2b3c61a8a19131a3074578832d08fa0fb41f5807510622bbc5738dbf8f5e1dbc6ddc54d0e9530762da8ca90fc20c2c3cb848310d206e460e4d9384f630d40e78acf13aa28644c683e91b5211f423f8aeb06160cb419081b915e236ac57481e1009e205c6f0873b1b2536ae2da87e50d761e5c3318868986b30d46d54db98dfe0d626b8c2f305e20d6268dc66f171930d661a827b1a3611c46e38d709b3b031c1f0833e9ae3212c3eb8d71112530d60e78acf1a360e5c526836108960ea450b89d315ee21f457485b510322b94078835b06ba0bbc6ce86710cda30d26cec6bb0be606fc2688c349b0736b437d4d1b9a362bdc6ce8d971a37346c0e78acf13aa28644c6887110fa2bd457488190b6a2b945cf881715da1354288850b15de010424b8d7d05620acc12a8293061632a43aa87570de62baa68dcd1b15ee360c6cecaf507de35c26c1cd1b1b2d230603089451181346e13d8af30fae073c56789d51432263443e8ae90b6a2064572861f173e205c576873b09aa36a4285851115de2a1c24b80411afa0da415882b304aa346c185827d19521d5437c4d1b851607f419e8341078a02ec68d81431b392e7e3cb8aef0f7e30cc576492582ee1af2486c6d7101d15d64038575101909ee4088af7131a28641cc8dcf04f52316078836706b909ee6d083ef109211f423f82db0af6062403a41cf84f60e5c526838b150e36ec12b844b0a020d846e58af7121a03c41ad89d31316285c216842f0bde19bc33e8081119623144a9895d11e622c402481190236031c0e7490d95ca36e457282570896140413d8361072e29341c58a871b76372c57b892515e20cb439b8a191b7e0eec48685cb1b06203c3a28aee924b375c12b844b0a0209ec1b08397149a0e2c5438dbb1b962bdc50c8dbf124a2bac3988b9f0902379c4864b9f861609e45cf4de7943226340ef8c631b4124966068c091bc2091437184891249377e0ef84809baf095c225850104f60d841cb8a4d07162a1c6dd8dcb15ee36e43cb879915de2bc41968737100e1db46d04dcb8752285c4c589d31096372c6ca80f106ba0d6c177881715da332c38084dd09b6375c0cb8c349baf046c08b8049017a22cc649cc93000d24364868480924b112c50b898b1bc21b94371820f0fc61f8418b8563122212ac4a289249b971e5c4348819102e198c5728aed01e20d7437f85f29b7709ec1cb8a4d1bae03c46e5827b06c20e641c58a87072e29346eb80f106b60d7423883a9142e262c4e9887d15d236ec40b83bd15da052438084db09ba03c42f7867116ca02f40584dbb846217a46ef8af7103a1c946dd4ddf8896285c4e9884b10f6205c5788ddf15d9375e13d847115ca206457b8d711b912dee18b806116f6242a6d5caf110f6221c6e44d7780c212ac45e892392b2248a143cc09048a0a1c6064d71906a2b9c50c898d15de36641dd48bb80c222ec4b0890b062e30e617582e906b10a1e37286e30fc61f841078489062e16b46b8427b9432263461c87311b522a1c6bb8a4d06ce375c193827b078a0fb419e807503fa12f437b427b850e35dc52680f1187236a4543836704f61cc46eb83271bce2bcc1ae8231064228644c6847f077a0eec0dc817d1b5601d414884bd04321bcc3ba82b69bcf286441688111bcd37060fe8dc09baf30e46d48a871aee29341b382870e6209ec50c898d08fa120c1e283ed07d606e403a84bd1bae36ac579882d0c2e1bcc37b8d8b03ca1dd410c83c3011e0ada6bbcc391b522a1c398827b143226340258da315e60da46bb8321064e37a403a84bd0de61bdc3ba81fd04320adc19e83c5077537a61f681db08fd35de23e8daf052930e613d8aeb050e30e452680f11bd22bcc1ba8d77065a2bc46f0830b08960ea43f18de515ee17bc429835a9bcb205c6f28aec924325844904d7788fa120c1e283e9037235dc5434de9987209ec50c88110e7220b46f3caf70c2e20bc57a83ef121a11fa61ccaeb04f6012c61c830b065a0c845788de11bce364c3f385a50dca07f414887110a6e125c3714d9395da275450c898d1b261e5c5778d7d0dca0acc0fe82550521379e14385e904f6368c5758c39065a) (ReplayFast.packedGroup 6 0x296271bc5250a56202271ac0e307fa0d2a719c0f10be538c61ba8373148538be0d7816a9c5b0e2402182669c570c0418281fa9c530acc61a874c9c4f30d43a54e25812616643a989dd0569388e4198aac9c4316742cc84949c3f06cc0844e1d8b3a13fa70dc831162138267048b3e9c3329fc64c8b3c9c2f023c35746ab805600a41a646a78d5602443534e158fd61fd43a54e13906638464178ab49c1f06cc085404f8142013a706c36b06da290a704c757165538160788a5093e306342f346bf8d7e18fc4f84e01906237a64198aa49b9b0b3c3a64c6381c205024f6c01513d927f63a589dd0f2927e63a686f913ab07dc4ea49f5841a2f324f8c62d0c86277403a49ed81b627a61a6834b05ba08aa4f2c377196d27862aa849493bb1d2c16a875293b307241c1845a93ab0b4411449d1882e0dac5d349cd84161b924e4c88918c5006e4d4801a938b26444e849c1931a27324dec985139126c64d889c4937726644e049b9935a26f24cac9b5137525c64d289b892cf26244b3496592fa25924b1c97512c525864d0896092bf26744af495d92f225724adc98112b525664ca8958812b25c404a495392e2254a4a2c96f128900e60138038805f25a4017491d803a24724b5c02b1b99014617a8de8809f009c028404d804e0132024c027009d00c604c8030808b0264022404781320122018c031008d01160188044809300c4024409592d60252009c013012900460088094801f003c04a401b93e2006a4e8c9d9003527364ea801a9393273400d49c593f2006a4e0c9e1003526f64fa801a937727f400d49b993da006a4b3c9d1003525964e2801a92c726f400d496193d2006a4afc9e5003525764e0801a92b7272400d495993ba006a4a9c9bb003525164dc801a8117022c00d40898112006a01fc03f003500f601e801a807300e400d402f805e006a48ec96700350236046801a807700ec00d4061923a0182003c91d000d236648e88d891d724744754081928a020245fc953117d22b64a988ac9157254c455493d92a624f2497c953125d243e4a9890e916f254c45b48a792b2229a47cc95911f1237e4ac88de91ab256446a48b592b222d2466c961119924d64b089349207258448148f792c223da469c96111a5232e4ae88ca9203257448048db92ba236a41dc963107523364af883a9197256c41d48c392ca20ea040c8cd010122fe465808080c3230c03048bd917a0182456c8bf00c1001e4568006915722ac00348a7914e001a6e1c7991b852ece0198bb296cb00d45b24c458146311227bc03f09ed314e4438c5298b3029462c4da3873a368a6edc39d1bb537e61b48be081f700cc07d4319813a0c620e5c09b0395073604d81cc81a300840684317813a0c5a108c0230421084e0118212848f00d412344df806e137a271c03709c5138601b84e0895b009425644ab804a12aa2dbc09f0b6d011e00f8046808b007c02245b9813e16e2024c01f0091033e01080ce9b9b0b446e64df7910637126fac38f184d37a60528de89b530e2c6d44cf5910633d26afc0a71abd31760168c5c98b700b462d44ff807e13fa27dc03f09f513f601f84fc89f300fc27c4051807201422e8c0a70ba1173605385cc8b9f029c2e740e580520392073c02901cd03a601480e886630294198432f814a0cba19ac0a50669078e05181e283d3028c0f4404d807201320f5c0a303d5013e01c804e83cb028c0f24bbf807e2efa082c03b0209042601d8108820f00ec0834253807a094a127c03d049d042e01d810a898700b42614333814a0cca0f3c0a303cd094601e825084ab00f412a44c7805a131a262c02d0989132601684c8845f00ac117422b805608aa116c02b045908a601582289b17028c6c54db3805236ca4a7c56b129d1036016840c9bdb085c11082b69bd30b3c1994dc78eea1bd26dac1c906f2115a143c18f0cc201cc20941cf839e10dc57b8a19131a0a1c6da84691bd22bd46298d9e9b6b0a1c1968a19131a37a457a8d99910e38025f1c04b02890a1e0e7843715ee275450c8433086a025420a828717c60d841cb845d149a37a457a88490eaa366440d8bab15c93666578857d142e262c4e98aed1b321e6457586e3181a302442a835b091238125f1c287039e10dc57b89d5143210cc21a80951bd22bd41f788491b6a28645f14db58eaa2bc457687991bed0a1e0e7843715ee371c6fc81cf086e1ac44498287039e10dc57b89d5143210cc21a809517c7263457787c117c50a1e0e784371bf21ac44498af115ee275450c8433086a02542be84150896095c50b89d315da20746fa87990bd22bac6f68e09150e0a1c3aa88351b6a2bbc57382ab1c17154c3a84e09839e10dc57b8469184e08846da4e078b7614d26daca19131a36d26fcc1cf086e2bdc50c898d073237e4196888d1c0236826fcc1cf086e2bdc7038df915d1381e57881cf086e2bdc20a881315da1e6440a8ae50cde21525f1cd9f0aa62f8c3a54e05833e03b45b24df9905e37e2701c76d109138061f78c45090937fe2a9874a9bfb076c2424dfb900e16544074df995ea20d431d8ae69bef28644c687e306162bbc242818916d937d60e7843715ee275450c8433086a366404a4df38aa61f043a54d9994322634417883515de2bd457387730aa636643a84df1809614ea6f7c5530b45371e6e38ae89bdb)) (q (ReplayFast.packedGroup 6 0x81c5b84f99806e2df47c94f97871a309a7cac1ab02093e4e2c48f9183422d827c7c35b05de0d727c6c4cd0be13e2e05e833e9f131cc47c3c04b0a713e16008801300753e0e0f081469f030dfc65b4f7f8982346277dc09f01323bea7bec76d16813dee195880a9ef3192c31b8b169eef03144534f758eae1f823b2c8c10ec93dce1bc8c6c9ee3145c24784c48d03233c3404f658ca23d927b7c4971edb02ec2ec4bf3813e02743f247878f0e2fca7b5ced3041a289a7adcf5b0ee63da6015802d0df13d9e325898c9ecb30742008d6a9ec700dc01985f09ec316dc7aec061127d3aae25487591d553d6e5ee840313913d6608785d69ea70bb417882649e3f255c3d3423384663bba1c1c3831de7072422c4ee38eb61f8a76ac2370e053b16248856b09893ae638c8c1284673bcc41b8a7f1d722d441198883159a3b8c53f8883159a0ddc1e3833d03fa2d143b98ed50de93a8e26a850a9d2b22d445e4233906e2d4453f8a3f13f626cc5938eb9169e0dfc7a98af71d463c7c7628b33041a32dc7258341075a2b3406580c5178e1b9437388870ace12845a588bd115a22d445388f3006207cc13382330fbe3a54791c6b503321af2762c83716a22d3c7a98eb91eba3b126e7cdcf1eb53b1641b8b511ea63d6436f8b2714fe2d3c57b8f1f1d460dfc5208a3f13f626cc4da8eb91696210c72e85d5168a2e7424b8eb303fa275419e874d07561e5c7af88c112961da47918ec49ebf16cc2b387e09eb320dc5a78eb91eb23d76443877d159a31e40fe8e5d168a19147adc6f90dea1fac3948b5f09853d665938a7f169e2bdc6378f1f1d460dfc44d8b4b089628fc4d98e550d6e1ad42d988ad11e6072c0cb835a9eaf13342f64f55838e1ada7a9c83716a23d463208e5c9e9f02ac07d4f299e5207327a6c0bb02853d2e3ae87e09e931bd437c872d098538f604f8e3c8ecb252c3b24f478b6a1f927a2c8430e9539c61e38e709e8716442e74f418996125279fc76b0de53cf6169874c9e771be479cc9d50ea13cde06685d69e6b16cc35a4f33832a0d6a798c7150efa1bd272ac6b70d6a06540e585b31ca93cbe20d8ed69e5b010c2874f2b83963ca645f88f29e4f05fc05a80e49e4b16d43f087e5058e0c5a791c19f06b532163b986f887a30f446424f21808a144278fc37f1d793a5671e8e949e3b1d8c4e64f1b8aca2dfa78cc5690b993c5e1e68f158392115a789c4a30a253c46504800f002600444b24f0f9d261c0a0cdcaed0f322bc2057c19b015e054a786c0eb19f93c2e2d484d10a213c260d0866d16c13c1e008895c9e0b00444dc42c183e20b0414e4f03815617ba780c5a90d7530c6010801f1862046277fc54d0b993bf625f86fa9df7144c5094ef983fe2dca77bc1970d6d3bd60e58d669d733ae4779c3a91c253bc62c585ec9d733ae4777c83715353bb654a87991521315662a88489dd72e045b085d70baa12a42508c750186324a774c0ab06b53b9e5c08b610bae032405f8c75093a324a772c93516c13ae675c8edf906e2d4276ecb811192229c24e8c749db307e415a4eb99d72397441b8b4514fe29044da8ed9169e397c5668377136a290472f8acd078e0ea476e8edf1dc7392c5994ee18062098a76fcbdd0ee61cb437a82dd17393b764da8a411cbe174c65b8b3317ba1dcc6b18b9d05a60b745ba84c30df13b6641b8b4514fe3b645668e4b18f22ccc0fe87731db734bc37c4ed9906e29fc1bf8e851d7a290451f89fb136626d462b8b33041a32dc3738341075a12a425080c518ea2ddc11a81f29daf0f1c6da4ed58e2e274459e425b84b61c12769c099013a099a768c2ed05e20982767cb81119231d424e8b9b114d127624e85d49cb30d6c6b88e5901f53b3625386e89d971e645614ec9902a2642763c99d0ee62692762c7e30fc20c3c71e4ec385521d32760c3c71d7f070422b4ebd87a23aee066833e9d73397441b8b511d6f190457b4eb58026003c01e4eb38eee1be2758c0430a253abe38a86f49d5b1d642d987e09d3b083445187a51d393aae10686e89d53034446a88c89cbf19143238e5e9d4f2f745a24ea58ee62d12751c37f1d093a861be8cd29d3f1d546544e9d8dce2d842b38b7c9d371d9c030894c9d3328ac4f38b7e9d2f0834666c6e7199a0d0274ac1cb0d793a4e11d823716c53a462d286b49d1f2e0448f4e8d8b5e1ad2745c6f70de60b7c1144e8998ca1732743c31508a93a161e7820906793a0e494891e9cf739ec6b64e81862a1f9273fc6b51cfb2cfc2da8ada9cf71e2442482dd05a61be43a687510972166c6304e79895a033c46c89269cef1dcc42486f30aee063c32c4e758e4e1bd2739c42b174d39c618a837708a939be1cd882c9cdb23440684e6b8ee61bca734c3151951399e25c84949ccb26d45208b451cc22b32731c09f01361aea730c6550ca6397e5b68be9109128865108013001e00444ac4007895a001c4934173832a02bc0b981509cbb20dc72dc8391631396646f88c89caf072c72ac8ad11e5394e25485d49ca32a2c3328a889c9f393c1c2837b14c5393e533837f150539361b9836914c5392e1e389e49c9320dc41a8aa49c8f391c7248b0b0cf22bea724c6690cde2be2723cb271612199458c4e45854a1d3a721c5930b3a14ea720c417079a115271fc2b31af938f62d985ad16fd38ee2f78e3981e2) (ReplayFast.packedGroup 6 0x258481a903112ca3874331884b171a25d47f388769fa33f4481a881113593f965ea84e09fa3002c004800d08e220644c88663207a002c004800d206e25942388663109621dc40b881912c238744c88e0f1fca3f4404a82e51fcf112c4b78969005a009c006800b003a01b400485ef0bda2e6407c80f706ae13744b38fb1117e02048168ccb1232255421883af0f5207cc3eb81ff040e173c4bc899d0e6214da7e8c00b0012003433180690052009c03681d50d2e1a8409f8b991fa2259a7f2c66300d200b4013800d001601b400485930d3e1a545cc89670a6a3f46309865890ef198c4b78969001a002c00e8009102e20644b0899106b20d6c122824301f203dc7d885ec88e33f440148027001a002c004802b08e221a420a84390876204440c89b9102e2644085903512c209541ac835b047a03c44bc8975072e0a2c235813c88e3002c004800d08e22594425844b12de25a4014802710fa21c443b887b133226c44dc801b206a20cc40b881912c226448208d55207603ac07c80f112ea184c4c485b50d7a3f940dc8dc3027a0d641cb8fe6a07725bc4b4835b1dee40ec6e1904389ba1c0277bc6711ded4106034806d0cc140fe07c85ee88e300a4015834d069e11c422e88689fa33f444be800d0016002440889b9103240c44c8503d971a258a818c029001a002c004802b102e40d41a6896107160e344ae8e3312c50f8e456891307c511c6014802b069a11c41a74fd1801a002c0048fd11fc720644e24fd19fc640c4005800d001220444dc8369087606443cb896f12d201a400e806d1fa2263432c8c6f17361a844ba81d5102e2584665903f207a06da81fcccb03aa06444b789690052009c006800b003a00240d58165027a26041cb895d047a1c1c1ac84271f613f4640881910f2e35547e88fe5999640fc4ba86131fc940fe005800d001226e42f4899906d225bc4b4801d021a03c45c686251f1e0d742f8866d0a0208f47d88b81017a22c40238118a0633f8c006800b001220444dc843b0f2e1a5c40b8961206227046aa860f0c1a258c68e8988a0630da466581d90bd206444b78969001a002c00e8009207e40c44b1810701e2032c0db8f8f0be205240588fb0a06300a40138619131213542f8870701d608f4818813ca07f0da44b789690052009c00e8c6f173625d409f903d81d63e3c7d885f0a07725bc4b48f8f06b622fc48c883308613f9638084d513113f8e7f28fe2a0730fbc1dd5037805200ac1ff834ea06b0d841b486ab12f940ce1f483ba9d8310647604c6d870231b260bc79f182d40c61cb8978a05f1e7c33e8854a05b00a401381e10c3204fa815c45902f21152814cc6f12c9409e2b185d4a04b408422b902382ee175a810c17b0bad407e3f284510d7940761888d710fc5406e3328ccea03316d435e5017906226c27ebc02d00563f5a44fc20f113d4056158874ca0270024005800d202326c4807c83112b140362108358a0170d0437085dca013071435e50078ed62692800c027005640020d7c1b5035e0efa802c6970129400e07581b90279400619682949fff1dac37c4fd59faa26d27fec82f13613fee18a82609ff30c547fbc23d04c113e604884f89feb0f6465b4ff389aa32627f8c83313613fbe0a38143034a079a7f6c76d0e953fae3208fe9906a25627a1c5391e8614f27f3c23d12b93f963e389a49fc702543e289a49fc31d5c00d4fdf9736083c1038fdd819a3f6e25484a116e53f6641789b49faf1d543ab86f913393f5641b89809fa706b42204fd193421efc4d24fcf8ec60f6c4204fcd8eee1dd403a4fcb872a3f26070834a9f8f01c403787929f870f141a74fbb8e6614f27d8c4db09ba2d8a753c405080e01d25e4c849080a101c5e44b8390921bd40c78b82818f031c7538823092e3f1452089b50c82397455a8fb1109235b43bd8b449f630fdc6b640c790262cf440a8b09104a0d845a880c716663eec3aa86f51f6229840788fc3073233f453f4fc383fa3f0a7d8c0c7166620947dd87550dea07f45a8836107363ec45664fbb96a23eec7d78acc9f8b175457b4fbb902a2c244098b3d06c20e6c1cc8a6114fe38ce0788cfc818f2d44753849710262cf440a8b0906c23eec1cc839d159a29841ec8fc5018e0cfa2c3c48f09fd031e107820707b2031c05e80f1147e27ec4d98587108117d63368e328b0f1d8403088bd126e229c26d85f5091a161c41885429f8b2d447e1cacd07b20d8419e4fbb94fe3ed610686e69d4f20941b08ea716a23ed41ce839b14fe2b347dd8fb187b20cf2753c82510460d847d88a7f1f763f1c3aa8fc51d4e3f0a7e3ca7f1f7621247e2c3c506793ec640a8b091046209c1b08399073a3ec45664fc391462cca7dfc18307813eee0fe820d1f753ec653080f119362ad45308fb1066e29044da833f078a21247df8fc198de2bda7dfc5e71ada3c9c7dec2d507813eee37b8b329f6b209c5308fb11f6a2d427dccacd082e2ad27dbc3bd07860b4c2094fb5904a0d841a0833f03fa0f6437b8acd16660e641068a7e9f670ef416983c29f6302ec06585e715ed3ebe1ec88409f5b2b347d5c9d114fd09ee1de83c105fe09ea7d4c2250de93e9e1ee81c308b53e961ad8f8f083e2e027d1c9df10722a9a7d0c2250eee1dd41a4834d031601d27cfc8331f3b277c5534f9b944a004400789ba96e3)))) (q (q (q (ReplayFast.packedGroup 6 0x84a368c6d111e226d2368c009001600347fe8009001a002c36889c511e226d478986871fd13c4e138898511e226d42108e0f12ea0024006800b0da2271430383631e26221400d835b01d6003400580090bfa206c2658c0d12c13c4e138898511e226d42108e0f12ea0024006800b0da2271430383630052009c40d896106b625c4075813f0bfa06e42658457078a21243b68c0d003538be47e824698870c1c22348f1801200340058fe30da31b444788fd0812b01a4006800b00121a5434b868b1c5e02544ac883912e2256c5cac2b1172926b63458e2e91e3003400580091ffa0034005800913591b46621898d0d62383c4ba8271130a0d8c7c6861913123aec80086d1083a30e422c81cd11de23c445a8f12a0030d8c20f8ef981f20d6a368c2711c1e25d47c6861913120cdc4b789690052009c80088b316c213442f685f10b0203ac288804504ae0e84368813c8413082477c500184e226141b18c43131a383c4ba8f8d0c323aec4c4896f12d2007478988b1116a2e0426885ed0be2160407b850b0946126445e8c9307aa080c19e4ebb87ae3aea789c96f003a3c4c1ea90009e270cfc19e80c512de25a400e9007192607fc10180451e25401e24c85d49e3725a400e835703de3c6a800cb7d1fcf128c2ea4f1396fa409c7894fd9837204fa7c6c33704e2383c4ba85e91f1a0e8412b8c43131a17a4707897504e226141b1896f12d200a4013801d00123f647f3813f01d6042c7ea8f8f06ba17bc2f88191078a162419f833d119203140f788fd1f62091a7f3c271130a00340058009037231fc7f3895a98ff0d8c20b8c7e9fcf383c4ba81d7037209c44c2836300d601a400580091fce0f1422b8415084226d4437863b02d60f0c8008869060202543e282b6a00300b4013800d0016002433186c90bda132c29a8817131213544b04fe79c1e25d40eb81b918862634138898506c601a4004900708ae0d6c1ac902508b20f5407b80f91872404c800827100d2002422382ff1fce0f02809c96f12d201a4006800b003a002431d816b077a10f404a857d102e3b741218960a00f01a4004841520030ef47f3c63b02d53f66138898506c6310c4c68e0f12ea0cdc4b7896900d601a40148027001a002c00e80091362104c1ec833f067a03347ea813f0372115c22d8c8d0842107420f89b5102e25845ed8b6117022df448483190eba21027eac5e904e226141b1800d00160024075810b03560d6c0d884171ecf0ef44ad4c43801a002c00485d31ece310c4d84f8d8052009c0048143028e3e0e0d2810a9e373e346494e0f9c1e31bc4c64e0f9c1e2664006800b00123c6c31b89589e37383c4cc800d0016002432590169c1f003400580091c1e0cdc138810d074626141b180270056072478d89b11f060d6422c823106160a2c4ae825d047a04744d080cb138219044ac8cbb0cd2205c4da4f838012002c0068f1b136209c44c28421136a32ec63789c10c8225643328fe29e3709c44c281c906c60f646ce833d1b6a323420e841f039225bc4b4801d1976210435e85811e35383e13889851c1e10847e84ec78cda3c02707c271130a0024005800d1d8e26c41ec8e0f1b6a2662763c00d001600247638e0f1332003400580091f0627043208d1112b13f4640889b49f0703c413889851ed307241b180cb022d3b261ea8f989c1f383c6378f669c1f0024005800d136231bc4e08c438c6e403a238c757108109c6006800b001211c44da8c43136209c44d6c63b1fd109c6004800b001a09c44d68471136a383c7c189631332003400580091a363b1e40a89c49c1f26647648d1b12ea18747e8898890ef2234399882c84e321dc014802b04e225f41f4834e84e321dc23889b5001a002c00482711ffa0034005800912ba383c4ce8ec71ed1383e1d4800d0016002441789b107de08341b488a306820cf40bd8009001600344d8844b12de00743aa82cd07ca245446087591352221c424427184e2310e2388fd8983f401c016802b0e561bea138c471136a00340058009136209c44b18009001600344d88c6f1fd62702489c3e50e1722b44894271801a002c00483971886006c23889b51c1e266443b83ef06d2207c4b7806b00d200a4013801d00563f5409e814303720754385830b08d60c8423c83bd07760adc04a8bdd02d615f42a982710522307c4b0873b0f3230243808609132219bc26d8e9f976617ba60fc7250f82262474f874a84e30c2c0168027001a002c004827104aa1f043a587550fce16942da896709da14da385c00d00160024621801b133221dc1f7806b00d2009c036802b05160a541188359082a0ef41dd816b05fa0adc04a82550aa61c943e0870b1312174460f85a2988721dc1f78027001600ac196900118860a2c390843304a9310e4438c429fab0e5c707899910ee0fbc1b4802d004e00340058009005603ac1ad835d082a08c41de83bb051606ac17a832d0216025400d8fd50372049c35e85a50b6a259c27585349fab00a401385f7028d383e43b83ef0052009c004888903c2383c23f813d0c0e10d40854fd18cde0034005800910262e644b04f838052009c004839b102a051c0a181d50215383e01480271f0521de2388fd488bb0d3422e834e88e30024005800d1fa211c440889b91032383c80986a10d3e0254172800b0012003440c8991102e) (ReplayFast.packedGroup 6 0x5544da8271130a10841b18be480d709c44c28155136a10841b18be51312069c7078975004e00a40d8813d011e09c44c286d109c626440aa89b508422664337836300d6240c197828510aa0d642f687970dfe132c38989a0920726240d38e0f12ea009c01481b1027e240c09e498984e21b4427181551c1e25d40348029004e00240f3810b088e04fc09e82f90606240e4788827099b2624138898502aa26d421084e30da21332478c4e313221b444cc8155136a19bc13889850842383c4ba8363066e009c006800b001200ac30e83a1051e1c944b0885506b21bfc2f644cd899a187a0aac81102a9143618a8f4682ab23c4004800d001605546aa89c082ab143413889850da22664271899106c623c4600890312de25a400e8ebb1d8e0d742f785f102aa3c242eb80c50baa3c6c2518ec906793b1e27189910da226644788c011c1e25d4014802701d60d5c09f8ec71bc530063688e0f12ea09c44c2836300d200a4013835b01d6300409f49039c1e25d4138898506c600a4013841d18723e3c22c80eb1fb123c627189910da22664138898506c6383c4ba833711e22634481825707423f54801841d04720d62801c271130a0d8c27189910da226644508ebb200225bc4b4801d16c23b3c5be8235204e0d7476386b49fab00a4013866d1ace400c2f7490384e226141b18903083a0d641228fd4920725e4138898506c6138c4c886d1133223c44c68ebb2002240c1ad835901ee3fa480982431fa9404e4b78969003a3b3c33685ed1f62325626b8c95048d3fa61ea833d1ecf0b0c22a490389c61b44478861f0a0209c44c28363132200340058009131a4004286896f12d200b400e802b02aa03dc1ab8ec70bda205c4b08fb109ba2d844818f67040e267439886f69ecf0cf40f983d5053d3b1e2f587051fa90556138898506c6138c4c886d113323aec800896f12d200741ae85ef0be21994784866d11ca23240aa8bd51c5e17542448b6509c138be06280b091e309c44c284e313221b444cc83632002383c4ba896f12d2184c4c484cd083a3d9c478800101ee0d742f785f10cda135471788c891e325bc4b48ec7116623c45b04ec78ba625bc4b488d320263b1c6b98fe8a027071c22780d1067d3fa646985d312de0034005801d00123fa4068833f07b20f544d88b7d0c8216bc4ac86650d753fa602d83d708b6406418c4f6784e22614266841d09c6264436889992002383c4ba833712de25a4014802704ae0e847b38f0916c2134476390030be53d9e19b827104ae0e84004800d001614344ad84cd082a174c27189910da226644c28e0f12ea01ac0348029004e234c7f480eb1ece04f40f381a3077a3d5420986650c8225627f4c271130a0d8c1ae823d1fab205c4d04f6789c626443688271130a0d8c004800d001614344ad8e0f12ea01a4014802701d603dc09e80d103ce068c19f8f13878a0ef2266c6d1133209c44c283631c1e25d419b80690052009c1ad80eb116e133412b83a1027a30060dc81e7034e26060d18f66916f0f5c305c1c708ad1336271899104e226141b186d113320d6c07b83590ba640044b78969001a002c00e80090c160f641ea89b10c8225643328e8d0bda2df445e84d1099a2d8411f88a68c17138c4c88271130a0d8c368899906b603dc8008e0f12de25a419f88b708a9143627189910da22664707897504e226141b1896f12d200340058009082e0f1c28689c10c16184c4c48457038e070419e833f06b20d6c22a80ab04b222de61c80d111a2235c5c088b711e30114785450d8a1a182e138833700d601a41d48409130a0f1c20b84e31322383c4ba83630052009c22b81b91faa04fa286c81104e226141b183c7067a138c4c8841706b207bc11890011d761b444cc85d312de25a4013800d00160074004802b0c3e115418582c31872096476789790cda0a3c2f6872509ba2582271c271130a138c4c08417078e31fc0dc8f1289c709c44c2850d11e2068c8098e0f12ea300430582710da21434080892f131a26141b1899917360cdc0148027027a0e8412b8ebb0c1226240c885e906b6138c1ac48f184e226141b18e0f12ea1b442868101125e2634600860b13323aec3048989032217a419b8029004e3fa420a81a706b60d6409e83a104ae2e6c271c8f107aa138a7f4c271130a0ef41e28fe92027108440c89b49fd309c44c283631ece0d6c0dc88f09ecf09c44c28363001a002c004845718fe0f147b34c019c1e25d4286810104e2009c014813f0346069c0dc898506c600340058009103226d4210883712b630041de4fe38c06179a286ce0f12ea003400580090a1a24bc4e0450d902a09c44c28819136a1084368899900d2079c2f48e0f12ea0d8c19b8029004e0034005800913722e6c2eb80cd06b60d6447880eb07aa04fc09e850d0c120e84229898904ae1adc33a84e29fa33a54022492f8c063552286c81f0bd21b444cc8e0f12ea09c44c28363066e00a4013835b06b2116407581c1027e04f430483a11312095c5cd84e392de25a400e80fb11ba23845be88b7125e16bc74684a3093a0114649850d048616242714f8d8b121c02789c271130a0d8c1ad88f18da22664138898506c6115c0e084550bd2383c4ba83370052009c075813f027a182c3048603074226244c68257173603ec46e833d06b223dc16181ef1752)) (q (ReplayFast.packedGroup 6 0x39ea714c0091c5138fe0048e3e811700240454e278012389a35fc0090d7d022600480888077002401d408d8012023201ec009007900fe004803e988b00246224d99801236626b6c0091ad91e36004878c9ad700246b54d7d801235f261ac009186935860048d6098cf00246334c5f8012317a601c009180531a60048c6898af002462b49c9801227225f4c00917d1314e0048c52973b00245ce4bc580122f125cbc009172d01d60048074970f00245c34b6d80122db2764c18f03060efa763cfdf0bad3a4e7568c749c1f184c09f4dcb8ad6155a6aac2d90665338e1c38f14983f0aec1714c01831a19642f285e10a6926d616882b4933b26d44ce8871132a0ffc1a580bb106a25643208b738bae27024dac99d10e226541ff838d08d220dc4ad800917f202244a989b5030605ac1dd8b9d16e30b441a749b5831a3fac07349ad830a12024cec3ff133a21224d4c18903c926961b4833c934316047c8499d92e22666004877312be254c5b684070ef21dec3b6803f0072023432a8d6b031a270426385cf06960d3c115827f0baa14dc2538966932306344c4498d9072256a4c4c34b069e0e4c1154985831a0d2a413c009104d25f641b895a92f319fc212885492eb19bc35a496f895212845b849698f5a1c4a481cbdb09b6150c24644e38d56138c4788902925f17c42c485ee89c71b944e684e292073a4c5b08261058e2df2478c23b1da21c0a413c8891ec91aae10584e384022dca266c0f1022d09c639a882c84bb1f0c80a423587be0cf20e1c6650bd906f66e5853482ab11fc23d87ff1125044e24d86e680db169429b406b8cf217ba034c5c3100900b60e48116805719942f740298b3e21a2013c5a10e9500764388dc480170bbc005400d83de0cf2005c2e908a9002627189a9003a26740048c1f12f1002600680090016009c4b08069099a2e9a013c01d133a138c4d4802d00561c5437b401d801a002c00484e3135201a4266806b12fa09c44c2802700561aac22a84570616044c4b389031322007439b81c3052a08c41c88154803b09c44c284cd00d20034005800900da1aac22b811312ce240c4c888f108aa0974163896f12d200744ae8029061a263441381bd12ea18644cc81c1046a232445e866d0aca1ad211ac00d001600242668271130a01a4355845704ba1154163811312ce23c4481899112ba0c34014898d104e06f40358969003a22d446a8031019e176437084a104c608d445341bd80d21334138898512de25a400e80f1037a2e341af85f10b1208d476e490380da09c44c2800d00160024304860512c607244cc48f180d20034005800900da13341ad80ed01ee25d430489c4904f13340348271204a261212ec00d0012002c0898967099a09c44c280690d56115418584e3135223c411881c312ba09643724029904e01b4035897d04e200a4015861319c5070e013802b0e6e0a3a089c11304ba328c0e1425d8d56044c2668271130a01a422a82c30dc9044e2668271130a01a4006800b00121aac22a82c708ae01ac4be8029005623c40e184a50aca144c12e8979069a0e444b1811306b5070e006800b00121aac4788271130a1334034845708aa2ea40e189c091e313340348358838725bc00e81c316fa242c014802b00d625f41a684e3104e01b4138898505d20c6412b83a70c1e23c40e08998838701b41388985038e070c4cc860f12e923c6014802b00d625f41a684e3104e09c44b78969003a31d45be8b8111de242c18c825704ba0e9c086892f039a3c2c4c846ab80d625f4014802b1f8517fe35e85810b71138e03684cd001a002c0048271130a138c4cc806b12fa01a41ad802900560d341a783c508aa0c544bc839112c603c44e285ff131a3d6422b44e384e2261403484cd00d625f401480270056240c1e2845508ae0c2c18a81b9039225e44ba8391027a0a2c075823106bd01a6035897d005200ac7e18009001600341388985082e256c21089b5082a01a435589a9134a1ebc478887909c621a44d68b9491e30034004800b04e2261421089b5102e258435589a900d625f420b895b11e226c44d28989133a20644c8841f083a25bc4b4801d133221047e7876117b62e04040893918ea25540e387a90d7a1c0426a85b889c721e42718868931300b40158ffe8d570034005800904e22614035897d082e256c47886ab136126063ef845a904f01b4035897d005200ac413834c920701ac4be802900560d3a478c02900561b461fa834e82ab258c04ac0f106bd01b6035897d04e226140348029001a002c03680090056055420b895b012a0d3c1fa8d550cc10256138898502aa10844da8009001a002c04a886f10f226c400d806b12fa00a4015834f078a1aaa04ac00d001600240aa8271130a105c4ad8421136a1054035897d005200ac1a783c507ea26c404a886912e21ebc00d86ab9fae21020aac4cd02a9138e34a9004899b01ac4be83610d5505561ad80eb00d625f413889850052009c006800b001200ac1a783c508ae06e409f8963021e35542eb898c80d701ac138898502aa26d42108c0080d713340358271130a05544da84210da2383c4ba836300d200a4013835b01d604f40dc898103cd133627189910da226640aa89b50cde09c44c2842106c60cdc4818827074221541ac87970bda133426586ff11e2268414287129207) (ReplayFast.packedGroup 6 0x28a405380a109aa285425f85350c26345e6458a00917320bc45c424f83ea093a385c88d1cdd0a6685182988cbb07dc1154299853219721f3c70b07cd301660285349a0713643804cfb8c2614d2655c4371af5231e25381fd0bba02ec1a8465d918e290451e865d1066341c5064a0985661d3232eca39118e290414c8a3d1956340c50888c71482197450283851a2e08f4504870499f303841a74a09847a1c0c2c588c7148226dc04b896d1dc233ea32ec36f0cba28041c88a09014a028c05086e503fa0a2c118835d01d604f405d80e120bd32ae51e8a09010a020c0438f1119563ebc5084cab918e2904043808501063c4451e865d140232ac1cb8cf9140932ae05280a300ca018c655848499f328244514cdd9182230a62cc3910c2603846f24a09918e29043ab8cf9146921ce3ab88a28cbb231c5208875144a197451a8cdd147a282462c887310f628e45088387214e283478bc4171e2d429e4638a411412197451a8d0718b1426e1ec89a498b3231c5208cf90dc9282666e8a3d0cba28d44638a41136e025c042808312da021c5048a1110f633e462c86e321363c44106820f040e281439a8737147228541c09005093636744198c75141a2ddc63883c51f15426e66e8a3d118e29045048a110cba28d443d8d039a060fa46384a0983fa197484d8a2d021a231c5208875144a26dc04b844b039220644088a1d06da03c408b8c8d0176429c504834d069e0e9c1e2825708ae116c85482eb083e2424855cb8109ba17d2853ccdd147a3ebc32e8a35118e290466e8a3d19f221cc51c8875144a0e1c3b087630392025c4b6820d07b2367485350a988ae116c1758318a14f115c22d8b7d05d6242c18c4cdd8cba28d44638cdd148131664638a410dbe029c052880d0f5e3162852c0c90bad197614c88750fae231c52090a50cba204444e465da14a0a6451e88c7148220cc50684370cb9429614c8a3d214e28443ab88c7214a2902853d0a3147221d45128299147a1d5c5fe89b7012e25b40e48387191a32ec23886bd20fa0f7480e8e3d0b6631d40cf8fa4a14b20cc4208a0d078a31c2851c8c719b1428664686e4a13f07bc372509da0761eaa84dc8c7117142662d6879f0fc1425e2b38912a12b07f43725093871a3f22848cfbb0b0e14ea847c2c7059a116a846c5650d79422e16283189e0319cc78050898eb631d214cc6df0531421e14a829303ea08ba463c6df118d42163d087e4a0eb1d545bc487590ea286431b8b9290eb41d451e887519dd176e24b85daa107028c0508063028e051405980e89f0b0c447c250818ebe0c4c3f148758baa21d468b48cf819e07340cc8f0290eb233c24b9081176a028c05088750bae17c405d80eb027d4206467809712da181c30c8a1d142a135424c85ed0be2175c0cf80ab17b641e65b287049a8f1bcc37c827f0e8134f66a38a28919f2edc5c98d3d140218a43588a3906ea233a826c36d20f11a0e45789470d053bc62c68ef0919f26dc04b80f1171a3e3c5d5892f0342233c8264d3d943a41d469e507f81ce0d3a83ec5810b1a1f8283dc31508b541e62108baaa0ef032c50050758c762e4a839c1bf0d6d41c61638454a0df347450e506d8baa2862835c167078141a62448c98a0cf0f8419e506584aa0a2a831c3d9067d41860bb8f5d9eba16e269cc93b0b7133e605380a519f131c605280a318e132ae241843708212f7e4188a20925b028c05080831e1d01ae6558d39145a24b403580eb0142028c0788a01027e02ec38a8a3517be285482e905f8bae2862660c42d0f422152496cd39125932ae69c892d1956330267fc4970de532ae67f8cab00d5416e320905a99571bcc24b80eb014602846618a190bb202ec09f8caa998719045c9406b810a020c043806b1b0228846618a24a0bb2e4c31b8d4514492f7e69c8bdf12593c3e0a281470166042a5efcd39145a029c050871917be14f46978a189a7326dc05380a1012e25b482e88c71732285469c8a190bde17b426584db09ba21d429d84970e621ca42ec8a05146a3c0c3cc8855033a3c3a69cc6fd0bd234e439484bf146a21d4606505d8cde28940418085010e19e46618a20a0b720d451050598a76161c29e505789fe124c3a54d7b814a028c6bd50558eea12dc3a5859f0929414e1968806a0a3100c5b6504f87ea0eea770c35d01ee03c41ac819d0e0613546b88fb1170208044588ee0a09b214434147658baa2e6c06687651081412e0c68c5d002e039a824c2b30ea140f61a68349031640f2823c349208b0fc41f98074a0830d341a486f50dee062c2bc903d85c201d281dc8af12ad2e463a182df172235f25c2c2b1170940de15883bb060e1d3281ac3bd0786063c1698074a0630e4c1ca804ca05b15ec0c78074a02f19446b58c0320270fdc42450058ec2328a801c911062d3ffe443832d101d3fae5658d5d15653f7e01280230dd13f661bd83d91f5e2e6c19e85d51d761d96165896f0ace1d927ebca010022004c00789629fab0d8c1ac4fcd8b6625d27e1cfa106b20d6c11e80f114ad3e865d38afe9f2314ac62e4f8586262dfa11ac20f04692f2624485ec801300245e44ea780123a9a7b2c0091f091e1e00487869e3700247e64c1d80123072730c0091cc13c2e0048fa0970700245c14c558012315272fc0091cbd31460048c509d6b002475a4e7b8012))) (q (q (ReplayFast.packedGroup 6 0x5fc03a465b8f96024c3e646578cae01c432d476580421d924fcce631ca91aae01186aa92df008c4b749b7806e3ec24dac76b1b9d15162a290549343026c795496d933e3a62450c3771141254e3bf8f7e925b168471248b9813e268243ac0371f25031e40880c685330bf476c40a583ee26d2051c0b71f29028629c85910a79025e0318011001e004c4b0408780c6004400780131379021606b80b88107018c603406780223ad2032cb511b022c1a031c0630896019c5c98a15053228a4032872d0e621ca438c8a39140a393c51a8a2d062a33ac11e826103fa1be424b84bf0a56018c04380850106019c7888a1908960e842ee908320ed01ae0fe8cee80c72edc5c98a15053228a40318a050e62025c50c8ceb00d5025e04380850106019c78883691422018c502829914522e4c50a8731010e021404180671e220294050809703fa0a5437b8397092e320c5004097810e021404180671e222e4c50a80a50146025c1a0833d140202ec1e283971b4a2f4423d4097810e0214041806719a63c42035cb93142a0a646098a2880c7018c032cceb053228a483686f280c7021c04282571726285414c8a290e521c640318a410fa62ed414c8a2917262854033806b146214ac5e689f880c7018c14c8a291726285404380850106019c788837f0e3228b443a8a2504ae207c50889b7014a028c050809712da0e9411e835d06b203ac20a819d00ca28f44388c71090228341e28e85084e269419f81ff017602ac09f8e0f0c12286450e80cd1d9e3ec4208c66d0bd9019614c8a29172628543948a35010e021404180671e220dfc38c8a2d047a0d741ac819d136e025c419892c80c7284445c829914522e4c50a8729146a021c042808300ce3c441bf8719145a26dc05280a3012e0194031823d06ba0d6420a819d08f6120c4388411075224b66e18bba91730a645148b93142a1ca451a871912a628b2033c8b91472019c853806706c22e4c50a82991452029405082250e620a5245cc29914522e4c50a872d1172284467a90c3147922e66438a0506d6019e14c8a291726285403388b9142233d451e872d2185019e14c8a291726285451c80670e5228d466288b91422019c14c8a2917262854661808500ca33443cb8a31179a1d3449684bf0df2087c15a83e91a0d24b650e8cd10f2e22e45088067053228a45c98a1519861c645168a31179a1d343988a05047a24b41c68d16925b0a645148b93142a02140328cab056a087c67b86f90a5624b2668c067053228a45c98a150e3228b43988cd099870a645148b93142a1c643948731140a28b451a89539482029e3cc8bba80cf22e45088b93142a0a645148875214628740338a4100d6336425f84b3143243243118953071a087c8624067a14622e4508829914522e4c50a8875014e029405180a100ca019c836853d0de634f45e6879107fe330c4388623071a1212836c29914522e4c8368a14a193287445c8a1110ea289405180a100d6188c1c680d520be04f2863c42b06b12ede5db8a3891730a645148b93142a432451e88b9105e1d545208817145a430c3988729140a28d418a823d218e0982864d0c9198628646978cd8a1930a645148b93142a1cc43948719140a28d45168315047a098467590c783fa1be4836c497097e41b2861c8b90eaa2e4c50a829914521bcc86184bf1431431614c8a290dee3dbc1a650c3853228a445c8755217733fc2ea4cf7802a087c6b04cf187b233be1b1833c972733bc50e8819172633c2677cb93147a33bc85d8d3d053228a405380a519ee202438a8a2d09aa1c1414c8a292176029469e80a719ee20243958a050e2a08f45164cf799ee42ea5c9cb93092e330c83650c1884242fe11e8fd4a17742fc66190bb19e142fe5188085010e2e4c85d8a4119d6019c28084c316be1f4c43a88131036287430f806aa17b134c5b050bb902e28b451a8875144a16d45c9849710323a8c50e4c918382324285cc369067d42de05e8340a16327541dd4b939726336614c8a2919d61bca5c9c2991452428c50e8b9314721c9c38b8a35145a336482ec4d518192e4e43a90a3143a140414c8a29103e2e4c38a8a35102e2904035905d0c3d42b6384874c99d72f345184b93853228a45c98a310df22f3614c8a290eaa1dcc8584b93a172207c2808741053228a41128ceb10ea28948518a1d145a135485c8a350b6a0a64514881f0a021d04112851104fe1bb40fe90b71482021c04280831e22207c05280a3134a0f141a08b93147a2f341ec8a0d142210dc23d4b9390ea28945c986410d7a42b408a8a00a173428c50e8a2d09aa0a64514872b1932281285bc875144a42d63378b98a16700540724d3d853234f2858c8b9147942be00b8168a15b0a6451488750de61be4398827f0c3e420a638c87107de31c245cc8b910ea019c031883d0cc1429e1b98a04a0bf03ac6c04d3b86ce334a643c29914521cbc05280a1190d22e60438085010622e482f8f10917334ec14c8a29044a22e4837c0e107220d3245cc299145234ec11288b9145a280485386f70e6241ba853c299145222e45168a01097e41be50a882f1482206483750a38bd22ed282fc82f1f5e20cc4208a41142228341e28d079a0e31c2643c225190d35ee1128d4987160d2269dca051a9228e445c8a2d19320dcc11e8d7b1a7628726bdc4cb0532) (ReplayFast.packedGroup 6 0xe5c0f08140a28b15ec44191450902062403a914785aa0eea8a2c57b05b632d403a5143873211f423f8327031201d289fc847227d450606e834aa27f0d2c06e8c02a27b1ffc3fa82e2a2770ff41fd8074a273153403a4b9f87ee2e7a89bc37506de2922633ca59070e2b123c1cc670f0644d642491338ca63a9a15cc2d3057144c61ff8349109244be16f878f8af61e3a896c2190ded44ae4418e6087070c541c15129842e0d223c1c7831d4d449e3dd8010a24b013429a42af855e0042891c1b908ad448641b8aa2a23f20dc584511d878206b40b5511b87da0fac03a511987f20fdc03a5117906a2be288ac8351611444e436911198ce443e1fb8d6c97132e241ac510d90622be2885c34919aa0d3a80bc885202d442626a867915a541c616690709ecf0b247b3505182d601d40d683f7054e0eea031c06320a140b6031902ca063018c818503580c640d281ec0632079411e0319046a02f018c80b504180c64102413c063104d002603180089d4f018c753478780c61e1a78dc0631e3530760318c1c9cc3018c7304f5b80c63d6a785c0631e152e0e0318b8298ab018c62a4e5f80c6397a628c06318a139ee0318e7a9c53018c7144e3f80c638fa713c0631c4d00460318010801f018c007401380c6004a6ccc0631b3135b60318d6c8f1b018c3c64d6b80c635aa6bec0631af930d60318c3498cf018c6334c5f80c6317a601c063180531a60318c6898af018c62b49c980c627225f4c06317d1314e0318c52978b018c5e2404d80c60132024c06300912efe0318bbe80eb018c03a4b8780c62e1a5b6c06316d92e3e1e083bb035a2e3a883c33d06821b9c0bd85671179441610786e5059a0cf2881c06300ce003c0098011007e1c4a880c76d0e9d43fe03186430c7e01d287ec1871f91052e45e814b119143ee16e822ea1f3018c753884921ef0b7c1a74f0580c6004c7824d1380c61a7c3508d12a1eb018c6b68790a1e7018c1128fa90dee15e481e50f196961084563504580c64112877c0dd071a0d2a876c5d70d6e3c0c0bb810f0396033c46988ee9ebb1ad47aa8f5ca1d7018c5b6874c973b018c5ce50e980c60fdc5ce4f0780c6004c78350e7844a0d32872c183176d329e0da8ca6a1c7134c2d48510a1c3005c00a84c700e608ba86fc0630c92193403a50dd936220bc4ca50d59ad2429e5a8909590622c626b4c82f106a2c5a685cb49105e2d2a4edc063218643543aa8773108e2db43bd8183031a19444ed90a70782277c1a782b303fa08ac1c583911a161b945608b0d166635a452a4d0b93be1dcc3aa88190dca2b045868a551a162bf24ccc063001e004c4cc49db80c643545b6818d108e1dcc3aa89db155242541a750d580c621242028ea707ea15b486a90d78ea21d2c18082b4a1ab018c86b89db10920fd48618e49156a3a9c2b684051ad6063c1ff801502de1d443a583010f8a431486a81eb1032218408381b6a1ab018c4ed884907ea10148618e49156a3a9c2b6874b0f2e1d4418080a51ada2a8440b8aab21aa436e5c5834ca1b3204455850d780c6276c42483f52186392455a8ea70ada434a86ac39121972eec5324ee386263b8a862c0630022003c009895a93b7018c8618839218a0ffc2028ea7108e2af46b6856d15ce432c4ed8b14a1a7218c3a549db8e9620e472e8817161e276c4c98a1f0f2e1754380848910322be4868cbdb219f105c866c36f1a41432e86188111cb9432617f82b4a18b018c41c90c3183a1944585865515ce0ea4424876d218a06340b88bdd161a1d5441c89db1326287c37285d503fa1284254835106c2175c8648a6f07160e4455e8a51082e407465d81c9017e0d641ad907d191a427c0cf8edca1930d8441c89db143e397435580ab017e0d6c1ae8a51082e08f41c688171585431655788391625430e03186450c8e3a9c60e50a780c60fd44c28c1ca123018c4418e5e9f270e644088a9b10262a4440a8a8921222a1439c8f931059428e03184bf0de61bdc4f8857b05be01d2848c811153609c482e8a949f27220c7c942718732223413850838b2e124c2ab50778032154415b506d80c6153431e8074a0ab2df464980c3029a02c2715c2191c552ede0d58bb69f63057c1e04f9585561d32500c73714013e4e4178a989eff16b43f04f65847a090c1084f2b87b60c4c22a4f1787ba21022d8c5b1094a142a76ccc75203a2e0275ac1e10db93a6602586229d0b10ec21c8f109cab0cac2424e25820602226e7c1b1017134f6848828380c60a0c0264d33873a379268bc58f1e31341e40382cf065d077e03186c903be30d44054cf784960a4267ac2dd07752e4603185550a9a057c0b380751722022a675c0630e66172c30b887707360e640268fbb0a7633662478c5a99a315b42ac4cc58cca1ad2661c363193532ae5578aa910e62992643caa9041a2992638c1b10881301e31a818302d12f460378660979b2abc3ab8aa8976f02dc0b44bb5950629145408b9386da3c5a520c4a71a6528f6031800f1ec928e65188635030628d62b986609463163c2b485ce945b103431a81830aee19820f4c1e703d20614025814294531f145a14a2580c60044009800f1361287627f8a198a7214ec2b884c6942b0be41494a1183fa2ff2506c20d19a5281602582949403012c14947cd860a019e03180668ecb0cec3b247cb80c6)) (q (ReplayFast.packedGroup 6 0x1b72947d2a724da21948ff92bf097e17942ef864121fe4a3c40b92c5252610ec96090d2a52710542208c712526069c09f828902814b1695391ff082a1d0402787af0e961d342a982cf2442202c43d9293074231c40a14ce399c63f5a947d2a724da4afc87f85e510ca12fc2bb8817258a1d04954928ea58b219495386ef0f5e1d34961c2d3069d4afe95388650dde15dc62e87310e524ae48ff8577257e10ec94d8661030618d4960c55325154afe20a84970baa2a845358af1157239c454352bd92c226e44ae92bb86e62e9a95cc85b2556430c330526d802e155493652b79106315a95acaf725672a6c958cc6f14c14abe31e8074a55b4a8c419926aa55706340c7834ea55344ec8c852a7a4f24a72952c23325471754550446788ce11a436e52a195424a7e41b8af6a53b125c8f6529b90e2315a938c5d515e22ba45358a4d07062ae275ac87d1d6949be2d0801290cb2194937862d249206d493884490c8206d494cc69f251549c662d8019125a004a937d27124de4a5e3209254a52b38445594e0b8552382c008526f90ca49bc93884b10c82179429385771ee24a5421d8439251b4a343e2928aa52b43fc947c863251d4a4e9498ab3164a2b2c5a68a9914be0f1c671529390662a9c54e8a4715622a041ec8ce2a5230f4c1e68a82a51f3b0c86991ff0c62110463880b901114a366f7928ba4ba2892900c87b1ef538367278e0d159147be8f7920117563e82944cba714c94a1e59d8ba714f94a164198ab0a50720cc554526f8aee49ba940d13b0695459e183916688cb11941a5526f9d8a49bc262527f911a3dea93ec66f160149ee2fe8bb70c69219643292798c8247ca93bc0130022486293ac091035a253c31a4865881a316c00b92690c6a219490b52738baa2baa938cc5b081a49be00b926da4d218d2935c5d515e949a60c181ad02d1499e1b78ba6a4cb41141a75263905e49864398b4aa4bf0aac431874ca4bb20cc862525b867e2a6a92ccb4f24af20bc5a65255a40a494e55a883316a149463738b2ea49f1b9c926caa9249720cc5985249860e1d2a923c16712e1491659a8799167d490e89d8ce49e5b2b6c53b8b3516023cb452c52418ba2168a91fc56b0922130a91ecab1247720dc5a74fa19f4229b291cd13b069d48de76f8ab29e5b13547964c31986225ca91acaa3171a291a919c233156948c60498440a45f225c405873aa45b253c248808ca457321c540522986d22a6a913c833155d489655488371665488e1c8834aa443149c2b885cc845b08b417151e995b647a459a521f801e006a90ecebb1d35486e5a98363159148660078970a42f47e45a2521583fa0a2a8fbc0b523ed484e5598a991596392c53e52118a4e15c426452098dde4822907cac107b22a3a906c74d23e5482e18a8ac0a4130c0c15681faa40f10f421f80109c1338245a152059c26480e41b8ab2a4032e9c52151ff860e0bfc3a651fd94fe2d3c54d837f14fe2e9c59e51fb9122202a8fcc837155947de0bf8168a3eb1b8c55451f39c462d0a8f8c143028a061407451ef963a2aac5618a911dae295a5d7cbaf0bb147b62ea8aeea3d708cc55651c9a3922c228f4cb991601479e59591e58dce2a4c8f1c20d14ed11962348465101547864178b429de72b1458f8ef314b1477e3738b2aa3bb20bc59d51db8dce2cc28ecc6e7166544a61c99128a3af0e4c1a451d5966229f47da8a98a3a72d44583866f164946f68de8afca3a32c743378afe90e729fc59988731535473e5a58b030cde2c828e6c4d51601472e26a8adaa3932b8c5cc8b3ca38f2cdc26a8adca38b094c0fd51c383f61cc412951c1960a19bc59151bf864e0b8a8dec66f163546ee4178b4ea3730d241a7839101cd46de5a191b5905e2d128d9c37b174d46c63718b2aa35f0fe403a500f801e004c80791a99066256a807c013001e06340c791a9030606240b88071005e251448e8039147a40d420a882f22ca205c40c8437012e2714043900f0c8618f44e08f9b06b60d645d58ba701ee03e4121824512c63c1c4db813d0bda0e443368f11235b3fa476e51ab96ca0d628d4c36106d20d2c4b251a7905e45925d0c54d174146968b291a3905e28928d0c5770929467e03a854d1c4d46763a6876f186a466e8228fb0835706c40d583c2a3330c0c2235197835602dc085519591223ad28c9c42708522d828c8c22507160d424e4c6511391463e0df86b7033e046a8c6c6930d1e45960089164a3170cb439082929dc310143c2884897af08f4381858b1dc20d741ac8d7109be06745eb518981760cfa8c3c80b100a0bd4167872b065d461625785370ad212528a0c0752276450267bc21719ed460e2bb913a9893172c624518184420d427e8c1c703923f428bfc909062d45f60bb89a0a2f703847f14e87870a3a1a8bcc40d0a6d45de4368782a2eb01844a68768a2e7059404b50a9922242a2072c5e713e203928b8c321051545be2aa874aa2db004c4b8516b87b2115a8b4c7ad1689459e17c880aa2cb003c0098994a2c716840da83070021458605f86aaa2bf203440282db065d457647c88bca2b7155486b5159801e00fa8abc013001e00444e25155831a039a199c29305220b5c19951538712010e0218118a2a30e240218262a29f0b5c198514d89d617f236cc04f028604f436c861ea2971ecc1918808a293) (ReplayFast.packedGroup 6 0x205c3d78c5b1de64b6435f92e50aee3dc426285271bde08b440b88190f5e316c87f8ec31de64b6c2f2849710d238543a68631054a0b44169834f1f02022405c80eb01fa27d470691ef1562105c5644f81801e3c1c8628f051e22257c9488f8093eb39344fa8aa924561b9a4fac35b082e2b0453389f515054bce7618088a5e3105c5d352ef90662d32976ca9f15462e645554f83960e2cec5cc8ae093db051c4f68f8302854bae2bb84c4a5d32acc20d8acaa5cf083454c52e5a3e64b8e3208c5aa5c30c9440552df8d3e1a8493b52dd801e05a296dc63718b54b665598b4d14fa2b2c1b98417250d4b5e20b8ac0976b2ed454647238cc618d222ec38f06950ed632091b6845b11741da926f045a20443918d31236d4b4634485a29a630fdc6984723973a46da1dac22d08ba15dc1da92d10e461bbc38b8f4921fe204495c4723a5a215dc11683b508ba125c7b884c7098a190487f85270e464ae421e843f1bde382c0078a2525ab006c680895ea5a315dc11692d10dde3d243208811236d4b4e0088970a5a315dc11683b508ba125c26384c50bca190439c8e0925a246dc21b91d515263ebc56252d1a08a20941a543b58e4e1ccc262422d88ba125c116926f076a12e48f6525195de31bc52c43b588ba08b49379275091e12442bb83b5253a18dc32084b10ba21cec92891b6a4df12443a891ff16be0ee431a81b524dd494621e80130d3e1f242d14ce3887a1a7c00943b5845a124422e8ce321fe497c1da520986d22a3a1dacce30c82125c22e822d0922123c87f84b124ea46dc21e843710ce004c4008593102e18d439f83b9076a0b8c0fe822124a2476c3738ac121362a3a671c22d092211746718b9d2412497e1558750a413338c22e8b9d242208b42478491092e49d462983f710ce111c17f920899c715dc264871f08ba08b4248848f2422219c295849719c628b431a863d077201d45ba925ea59f168c009525f876a0ee492f9195259e207292fc81d24be482659582f905c642b60fe86e699c711741168491091e484443381b5236e47fc5af87b10025219e21e843f00261a7c3dd85a2845b11742bb88670c8243fc671822d1de6482438d90aca413219c6718577045a3bcc22e84c50e4a190487f90ada57246da779c72b0e6e1312116c8670c82338c22e822d1de610cc21a90ad097e1d048db8df323493bce1168ce310ce43fc31b845d0aee42b425f874110363bcc90492cd888e49d60da9274a413024c04792090d5e341404550ad88ba219c87f8ce30c8208b439e91b71de70aac856422d90ce43fc2f2845d0aee105411686ef0e2a499477983eb06560b8c1558b411c9a3e4659a8ba714ed3bce4338641045a1c5425f863719c63e4444b8ef3103a13e692f84f9088d3bce049922122cd08b643390ff0bca11742bb8497259a10cc21a83eb06563bcc8f382ab1c1608b2967c0a30bf94b362bb84c50e3e149c7b88ce310ce190431b8f91112e459c40e925f888e06c40da85fc9de749940fe82d104360f040b386e712bd338e43390ff0c82179432186371f2211742bb8415087a10dc21f81e724be1bbc25f9265259a1c6c39585d1103213ec7798e0b1bde003c0438f9b147a3c4451289b90072338a779cef300920a2454981412436337a779ca9324360d6c1ac80eb046204fc1d1828b06163bca966c86724be12fc96688170e814b36433845d21fe4b1422e8f9110ce10fc92f84bf009e18dc21b864303ce17942bb86ef24ca0e840a388190e2a125c79652c7960e2a646f38a5ea4bf219c31b845d086e190c21f81e7087a43fc32085e51f2215dc20a84971ee21314296852710324b1c16e82d124be4b34967827f2592051c6f78fd7010e3e6c7888a2506ce07248b552cf902e1cf2966c2d105ba0884966525f8e6e497c966c34b07820e9c8cb8e0ea58f49949634def8d3e1f146f7525f8e3e1cdc1d081471c1a497c15587af0e9e154c00792cb812e2e9c78352c7887e10dc21e8415258e4b241558e0b0e9a1f1400780871f3628f47888a251372338e1ec813f19c54b2670491b0a58f1c7c39b83a1028e497c962c2ab0f5e1d3292fce0d23ca2ca45d38a7290cf3e4422e8c5b18ba145c38c872910ce497a960c2a712e14ae68ff82ab0e9a1d442a987d2a4bf125c92f52a7811a1f4a92fd1ed23fe4a5c92f85530ea249c61dc8634a4bf47fc40e85fd1d0b06c451e492da01e2892462cb9d07ee3152433cc5b18ba1ca4398852d0dde3e4422e8577092e206494e88670c7a497c03a4867887a10dc19a88c525720e8443348c5973a43a415582e290cf10fc21b84150cc20624787927090cb17544e0445d8aee219437792a723fe219c4968f911d0a1c5c397872d1e92013c31b85e5088611240d881a7102a117409f823314ca2a045558aa3148e08f4462492d803249b449681b500253a1643392a723fe3a140da8448a52f18b43a585a10fa53e462ef8f909d0b219c953886523fe4a5c74252bfa50a2d32947c8331dbd3a1662e8f910a2e1c6422481b10bfa2072433d2a710ce204474248678c5a219c3a54e85a54e21943778577092e2064936928f0c6e18ec62e8f910a5a149c38c873123fe105495f8e850362069c21d83a1028a3834943883325453a168ff841508823ad486985531d0a455c6f38fd6a57f4afc220913b08ce0d2295fc1a710b6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x479e9238577045a125c997933f1de6479c9ded0ff05564ef2923c641045a12e49979247236e4ef687f8751277718c47d953b98656446c1715247897243fc2bb82a70556491c81a53b78e4e1ccc26453b585a61d429d9d22716914ec688d83bea75f220c62853ada6c646da9d5ca9f14d22b644e88ab6a74f07045b04bb987ee2ee29d2c13f074d4e8e9d293a325394e969d1864123e618bc2bb822d20694e8e9d1862d092e2dd401392fd00261a849d293a70a1d4ea670a8848a74f1a841558b9d1f8a20bc93553a5a74618b497e802700261a843208b7521fe0aac92a53a38c5e15dc1169035265d4e8615383c2a73f039c4f4539d8b421f429cdc6890d1a004a8e6d1cd13bd4e661f4838f27294e5e417933aa72b0eec17a847ca7272cac56d8a77152631cc5775349a2364d2403a539195b629dc8a88a58a5af4b5c554538f864211ec13a8308a71b2a1c1068a6aa7170fac9a4c2a326914e262108ac884db0a8c13682e2a70f0dbc1b98a66a70b2eec539495d92ba3fcc4b34fb592ca257c7da895ca7070cbc405538184920c229bed37d07754b863de887b25c14dfe0b283c2a6fb0f149bb537b854e07ea9bccd1d14c14dde5a08a931656478c4d2426d84da0c22973d2e714f94dd65f8898aa6e72b6c59a8c33160141ee59f8ac520f629da9b8c2b307854cfe997822d267e15dc2f290ff1ba741146e99264a6df0fa4849536d902e46da9b5c42115894cfe997822d0aee316c62e9045077a059c99f4135869e04d41a453698116023404492d4a5a70594969507f87d23e5c83f53678f5e467a9b2d049011a4d8e3a592fd0fa54cfe37784bd208a49941dd83bd0f960aac960532fa65e096c9714e178126385a99dcb3b1692029c53e425ba65e190412d532fa65e49527d6cab51f5a2cf212dc25b0e5a3172997c81104b532ae6558a80a473105c56144c5869e0d241ca80e684b7096c26286410a1f125c28744c5898a096c3208c5d0e621c643778497253648e45588b3914f627445645239a5362e743209221254648e472785d515da29ac9858ba6a47310141a780bb0bba2bb44e88a6a84b7495440b825b24a948862ea8ab88a1f1754950425ba57e08b4262936326c212fc40c90ff0bca15dc3778497265e1cac12d92210f5e143c9b38b428a1f0cac43d848108fa0b8c91c850f03aa0e92910c87b1ef621a42c992208a1f1ef43d787bb00220aea12dd2d926ce0d3c4198a9f14ca2aac5408a9d1546135484d825b0a1d4cbe11684c526c64d8425f88190bca15dc24b874126ca4aa469a9227265e4cc499d83d3267d4cbe99788410fb220cc54f8aab1d462a8a9b3c2d3265e1e5c3a68e22a6cb22748f98d3526ca218435f536590d21e5c9974d3596762c1c5a48b251a6a2b829b1c63726c3125c956535f90664d765328bbb15554d6e8fa883714ca2a742108e8690032004241535986d22a4a9abd13b1a914d5605d834ea6a702dc01d51c1a3822d3a9a8c83715414d3e8c3874ca69b20dc4178ab29fe33fc44ad415582aa0a14240534b854a4d2618e82e2804f154c0135347954e19bc551534595360dec5664ecb9d962b1a9a1caa1268320cc57a51cd966a2b6c73e91cd0a154cfe54f8aa71a6a2aaa99ecf630e062f6c1228080a6772a145468d3515214ce602483a305154cde57f8b8d14ad38ee71d8b00a66b1f9416387e0975f2ebc5745333960e30cc570533190662a8a997c833153e2aac996cc3315454cae97d8074a6531ebc434532797c225ea6d8c1811b614c961d0813ca6472a8c55d84171f414c865768ae517322b3a4d6c18b13594c7e037815d01160ad298ece6314454c6e4198aa6a63320cc550531788fa12041cb8d8aa62b253c97a869f10d14c4e95183b10baa4c2a988c6e70dc61d6c8aed15d04214c3e20b8ac6a417482c53944c5a5c61312986cb8d14c102ce059803aa617105c55c5309874e27a2983c38b0699131696d84c4a5fb1d2c18087508beb20dc55444c5898a125c2fa92fca6072dc43cc91f5906e2aba5b8c83715551ba61529303011517d626291f30dd22dc439d85f50a2e149c6f78c5b0d42125c87f862d260a47d451253058f8e3912981c24903f542e685c8a8ea5ab003c96a5301a3de022a96aca2500224b5297fcd01003517d626285f5092e4bf68fa9236a5d708540fd528d9c1e050c1cb81e69e2b023c3e945f5898a47cc3748b710e7628b425d85270a2e14b424b88190bca43fc97d928d032217d43cb8f1523ea2cc44d78a3b160e2cec54c86e70e0607f41038231048a1c044db80a901120aa40fd4f1584420d3c1a69239078a0d841c8924f15662b2c5928a5f082e3c52927d2eb108117d60c882bd0e9a3b0c4fa82d305a20b3c12a808901720d3c14580a901d603f41b0924f004647d45598b3113ee28ec5a48b0716762c9454c8a5f0dc63e3c10383d10eb226dc63a85f517014bee3e382a50e994be63818b3aa3eb47d4975c833179947d641991f496e31c9497546e9a3e6131424b873d18b6179487f88170e7a1ba4384874d05a62dc2374d23704662f34554922b0dd14bde1108348a5eb166c4a744c5a5c61312979c40925cb0b4c875529188422a72262c4c524a9480641b8ab0a3df0abc3a64f8184364712706c2a90ea127d60ac816325e601d2262d2e50f5e15dc62d90ff098a149c90092e50aee) (ReplayFast.packedGroup 6 0x1982128c2510612004a5b4cb6901194cfe11686f8a64b0fac6ee937aa2a308b43958729236e4a94967915122ca2cf457193250cc61a74997cb9916114c9695292cf22ca059499286f9044e087c31a854d0aaa01d481a931313294c9695292cf22ca0594997937126494cbe20a91fca64b1be4263c9d5098e08a28a8d151236e4c9434e881ca2830e348a05151a36e4b3c952872b045a45449648165265e1be4113821f0c6a41b487f854d0aaa40d433089b9262706c4989532fa54a4b3c96486f902ca27543a8854d13aa4cbc03a818f07814cbe16e83c0a593003c7825151a36e1ca4395822d25921be40fe8227043e454440e5325a59e4a948d15151a59e4a944178b3b14fa2b845128165047a18d48a8854d0aaa297c03a808902024c4e0c680b8a5934b248db52cf8f664052957c639255d4b268ee872b045a4a9437c8e4d03fa2754417874d14fa2a643d9823d134a28941ac83c502ca10541df4cf599ea08a2952c5530f621d2a951c38914bd49ee00a816701b63dc431f822724c949ce31f9264a4cf3ecc87f51cd85ba43fa8d9c1ff046e07ca8c3c54f00252f460398bd09adf35bc8c34f718c6a15b48228e39877a0f0417f82b69a633dec03a4baf94ee08f49c8452b94ee499c5624527967629f45a68acb23662a62287c2dd0825131e16e83be845b096c40b822c857718d40b2927684db004c0b28634845b08b4320850f045a19045ce849704da1034964426d845a2e74320825b092e1c6491f92c8845b4954116933f21fe4eec99f93c521fd096e13688110a4e09b49d18e390aee096c26393b7081a18d43238017092e0aec0b480911ee10aee13685271a622e72136ce3904b610342bb84c72746149c31a8149173a0af431d8647002e1324296852b092e09b49648bb702d2068c15d873d23da2d7c5ba829705a60b3c168884910e21e5c12b93ad175e0cdc93993ad0f2e4a8c9108517182a1b8c38186e70eb207bc5f9931107964c4a5d7d27301d204fc9519221175e2fcc7568517182a1c04381823105160d842ea8a87149a0f1c65d8db507a2002c7cc45178baa2bb215dc4c9098e125c8e6886d0e6e002428b426d9c72096c2068577098e4e8c29386350c8e005c24b826d02d2024415d8f71a6c647b215dce3904b610342bb84c72746149c31a80170c8e09b40b4808f0c762e7415d8b7505a64ea215dc4c90e6e131c00c849705764a940048ea7227a07f4373927284db38e412d840d0aee131c9d185270c6a2e749088f71045a0fdc92f816524f61cf432d85a300260c6c136527b9c72096c2068577098e4e8c293863502ca2e741fb92111ee208b442487eb259e0eea293ce39092e4e849564517a3ca49ca12dc527102215dc9d18e390a2e096c2488527276e005c31a818302d202449924dab88fe0b642414c1f830618d2293cc1f0a4e2e7428b825b1b562d7c5ba82d3174536ae71c929c983f20742bb86ef0a2e096c00c84910966149c5ce80170c8e4e8c31a81690122023c60f81a3176e18ec2478e3924f6189c6d580e9265d307e6298be90e824d8c1938c1ea65f479c3959325a6c6485a215c42b1f71479e02793249b573a9c09a45278a2e38e49b04517845a4e845ce8b9f045a4e845ce8fb30c6236ac99793a11c72149c28b8b9d07ee4e8c2bb822d17460eec2d182a323cd4eb62ea8af0a74338e499fc577045a125c8f6933f0cc24df60af9034a67f18f49e38074a65f38e49d18577092e48fc31a818300ea4b2692f91ec9b5738e49d185771b561cb491f8635030601d492f91b707ee208462a52c1a48a2d12923d045098936ae6d586ef1c724e8c2bb822d248e2e74323863b07ee315444d93492592145c29393c70cb64b048f3c4b3092e34148f352c9a47e130c2e8925f091e196c31a85a302ca004a923c577045a491c03a815f17614b069dd85a2a48f08b49e38e39092e46d493551e790ca05949d0808890cb00444324fb58daa12026d5ce39274615dc116872b0e52479c91f84c30032123c81a8fb504a2060c0b2801300ea1ef418f8daaa3cf1bbc71c93a30aee1ca491f84c3091e18d40c1816500ea479c1fb8c550ffa1fac967913ca3cf38e42bb8729247e4e8c31a8183278a01d28e5c23d14d53b168e587069c7338e44088ec49e5b20cc5554ec5a7463b1432086431e5a4cbc00b84910c6a05a404893ac9e5b190411693bc9de70b641844ec58c8246dc71c87270e663b1432093bf21fd38e63208577045a125c7968e390e7612c49979247259138e68f386411de638e48f991cd8f5e2d7a71cc22d2746479c2bb8f2d1ee23bcc2488fb521fe12c439f83290bbe206431a91970c6e179492f81652786004c3de82a304da0c241f8823104ea09dc5a0814316a60d7471c8b009f6b1eec43487fd0b453bce11685771e5a43fc24b932f267e3bcc81a81670c62497c9be8fb49e5b479c31b8577045a125c25f84b910324cbc79691cd248f43fc92f863120693cb625c84bf0c6e08b48f385df10324cbc37790ff0bca190c2bb84970e5640d4027919702ce18c40b2925f248e079c09f8f2ca48f4b049dc51e78c8208b48f392470e7612c499793bda77a46da9e4c24925d54f1e9dd925ea78b497c8db53c38652446c98b83bb0ffa1fac967c2a3259d4df6153937ca78300fc01d85fca3cf190487f91e7236e12449dfd25f24a9)) (q (ReplayFast.packedGroup 6 0xb1e74e93d502aa1cfc1b982c69dab16e435e42c78a0220bc51d8af5164a08dc4e6820b058e3fda11bc23b27b2305433786730cea4d6c11b88c89d3b055439f93d50cc6094474e863926ba20bc11d8c5715961f2c1c28ed498af315c974c797177508ee11d87a50e051f2e20a92e9208a0eec6d383bd055608ac3e5834e9dab4f6460a8663278a3b54583867d15ea2c1c9ef867f204a2dfa9efcaf5095249aa9aec5cb27ba0e141c48a0f26ba27fa9eec09d01324f6e11e8264a7af0aac03a4e9da7b230543eb93d7105e2a6457a8e9d1eee1e5c62b8acaa7b300dc01a8704a7af281c1bf8f6aa7ab05541288b2914e64f3c9e98aa918a6274456053d38eda2e7415583f716ea41ac4af8da7254a4b3c1e081ad00214f3e4178b30a6bb18648ca4ed58c0a4d7211bcbd5046d315e62b8cd78ee24aba128c15504a23b541da93ce84b7125c66b825aa79f29dc59a8b2b134627ac517833715de46dc41e863b18a62c7c5628385106e3d549b588550f461e949e993c5279d4f4e25491eca79f2df41f38ebf16c14f2e168865c9dab29dc59a81551656268c4f58a2f0e7e14048db863b18a62c7c56286730cea0e143208aef13b221343818ed504763bac9e2d071139927661c286750ce6214c2118ed526b623244e6820b058e0b3445a826713b200c29aec23d0e0a0d7c26580eb0bf94d6e33a8eea846f001411b84df0e09487625487610dc547ae0e386bc84a305543eb8251107a28bc4d18b2b152629dc451820d0dce19042b38aef220f3e4415e8b9c9f230dfc3b3894b118203341a04e9d841a0dfc37384a111463b548828e9c9eef08341bf86e71146159c4788f770f463e44212907124393e461bf8b81129244143b34f77841a0dfc37384a111463b544508e9da20e3ddc1a04251968605541284c579122172c7bd92ae84a329dc549837f1656228c3b18b35134627ac51793771f220f845dd842f0f463a720aad1eb02aa3b149ae8c5711124d6c3b982510df214ac2639232a6bb47ac5a781551d8a2b349ad877304a21be455a81fd0a5631e454d535b968a47ae9e292011d8a05549e587730df2131c762815527961dcc37c91eb278a4d6c29588270ee627543a6879704664d729add3cf078a4d6a9e8c83715014f3e62a93cd8c76226a9e5d3c523f14f1e1ba8a44a78b055412886470f0d4f0e53b91fd97762cd28f5c1551d8a1df48f5852b0df147ae0aa863b0efa09443958ec523d61df437c93ad18aa0b745ce415582aa47f492953bf8d0e18142fe51398eaa1d7c3ae86f916fa086411181712272435a5adc61316b53c2e1128f0b0df13c8645a8f20a77b0c5c3f2538386d22a128fec15524093c161b98a649d8b1bac12d415584a21bb48db8f1b255609448db8f1b0eee1dd478281550e621d540c792af11264e0c9cb91fd082a3b1476482f506614e0e9c1882f0a4e4e262108aca82ab49643aa9389223605528a8c747078105563a081710312190c95781cf1126055420a84350866454451f89b313f62cf45a88ae3153648a45a58b2722ca21045cd835b06b2333c2be83df033e09141218edca7131d549c453b99a1620bc59d8d4f15954e26957915127072d44965cacd24333ebc54d5151905e2cec5708b49164a1e646444f7187d6451a782c2510ed646da762c47d0902076c1d24d6f81ba0e9a5d7d389169d1b6621f843d001e16f620a843d087e025c78292bb1e0d0d16394872b04a208b437c81fd0b7a35bc113821f21fe3b141a383451ee2216c1e18819232e1b645d78b3915be342468e8a5ca24f2b8426a8b06975f2ebc59a4f71876e21647b84ec59c72059c318881910b60eec15b8093011613f424a4d6f90f621e439589d51ade43fc143885b077535be39582dd10b642c22dec5bd1681219e3dd880a8b7b08b437c872b04a216f4113821f224e41141f485730ada35bc762843d087e0cbc4058bbf0f76219c90c4ec58e521cac1e181670c5e059443488190f2e1ef43dd8b011e0e025c11e8ec4a24f38e40af862f00ea15cc893843d086e218c9c15127877621a43de82b68b7b1cac12889d522a24b2c11490ff0b7a063c1438075086e15cc1e192e10c5e059489388688b7b0f041dd815f087a10dc9038075065e1eec2de880aa5971cac4ea825105ae0b7410e8bd120d642c420a843d087e4af400987bb0a9e202c2c88e66a2a31cac4ea92af05ae0b748358e4d0776105421e843f17ee4b2a128c22d22a2094437c852b118a4eb49dbcb9d25724f1a9d6c72b0fd64c4e4ea874c84a3454411686f904a2131e1118b9c84a3454411686f9098e1d04128821d1739094637c852b13aa196c11482dd18aa41ac31d889b12e2275411482dd20d62da412884350866004a263cb45098e2d02295c2271739131e8a88c530e5614aa128c22905ae2754263816504a114ae59a936b0a5545461169151236e4ee49d693a9132a4edc98953bba08a0ef29dcd04905664e8c2a685530e9a087403a87d302be47fc9b853ada36e45449d693b7804e18b49b153ada36e45441168d0b105e2cec3cc870304624ea49899365136215342a982b303f608743a680750fa647fc764531382ce4e4431a92b923fe15342a980752626003a9d4c555092a1d2c2cf9362a747412415981fb0aa61d3418287d2a743139c24a539182ce3ecc1de863521fe4abc0c793618ada) (ReplayFast.packedGroup 6 0x3a9ca1350e9a6c243a4611536198464d847d5c23702aa19047d5543198ea2df45c0893b03823b52a13caf7156a2b3454d83c7284d3eae57b8ab5159a2ccc59e8fab285f2ea45714fab8e6e3eaa9b0cc23046e4d845a25423846e2d129b0c76d173a508c3f58848984708dc0aa8b33167a2d449b08e13078a2d3c61190ff05ba0b641f88a9b268a2d1487f877127ee01cc31b8897067e0cf405d820d14fe1cdca1686350aa6173440587970f661c0c8b28dcf04624dec044542d8c62059c706899498472d3c57b83c5168a063c61a93f7284e41142b6904918462652a13ca9b268a2ea419e8ae3041a1cdc53f536182aa08dc5a88acd16662d3c5a28833156a2d444fd89b3147e1f5c9b087550ee230d487f818d15ee3f643728bc115354d86a1393f726c25024a1489950aa6308a9b0c16526c243fca15c2ab07814d860b283bd078206c41598995017218d40c69360a85350248b28995056241aaa13c63d255e30d4a12d42305561ec43d9916502ca0f02a11c2ab27ee3b0c8358994a8430bfc1de541f85460eea363c4810d8e0784026825b0a693e6e0098f9aa7a730d43d98e44a45f446c2198480975f0e2c110828a88c71cdc56d423788c6055411b8737175e19046a9cb2b15b62ea45774baf88c608dc0aa8baf1aa617d43b68b9d0c5a497a6a9c7370eda2e74320862d24be48ba5d7c463046e05549e987370c8220dc6a987370c822ebaa0ecb9912cd4f4e9e985f4a8330f1c1bd8454a8272b443378ad4a45f20dc6a94ffd813e026c35e4baf8eda4fdc5ce83f706520aaca028baf20d62702231d1b702aa4f3c90294131ffa08dc39b882f1676096ca0d8f8308c64fac4d88e3f26e21fa40b2940888c750644178ffd046e504c59d825b2836105442a8797164a1cdc0aa90ff0d6a1dc419482ab1d8616944d8880b245e118c835541b8c86501aa0cc6372825505e04f8099143613542885415a2363ddaa09c155046e1cdc4178f7d9efa2cc2a08c2450e0509463b88250a81f0fc497b4ffd9ffa46daa06c1a10d01502695294090021502e0c692ab04fe0d2a8adc01922b550263d991ee9ffb3ff490254078aaa12546588e26a80b085415482e2a80701142895401872e078424253ff8aaa27729fec833153d3ff60aa82370e6e3ff43aa877121fe20bc9fdcb3115c231ac57a4ffd82aa3ff49e753f98a9a412292bc54d217f063403a4ffd846e1cdc85f863723ba43fc1558ffd1d86495c9754ffd8cc643fc1288329055601cc9fb8ffd02ce4e44835863507d60b742a988970b9a459c6e780d704aa4ce26e7d3911b9e003a9f7d3ef23354fde2aa92a5259e09b29fac075208a06341a853f3930a01d29f8c15f0c694fbe2a68750a337466c03a50bf846e1cdc85f52578f2e31ea900d2cf002142fe4178f7d95c22ea457a4baf85c641ac0fe8215178e259a128c3f106520aac11082e2846f08dc1288f7d24ad094611b8b4124ae314c11b9201046e495c3228251152e29ec5648b39175e42fa128cea710922e743f582ab1d862dd41285257846e495a8b7ce3f22de26e29f5c16727222fd41e1869d0562003a9f1d0491b4e153488d50438f46410a951c1c10d71094683589b8846f08dc320815504a24f3a3e5c5552741094611b864104a208dc9f391dd04a208dc31b822d27c6055439f863f0fae4fac2259205106e20bc4d78a3b14fa1f2c54c92e706fe228c373910506820cf42b3817b12251f2e5ad92a30f954fb641b8aa6a7d720bc7ce89af147629f456593eb15324b9c9f653eb95962d6c65d8a5ea7c74f8c8ee53e78ee243fa9f1c82f109a3e465dd8a7c92ef026c04e8458858f116482284151eed08de12881550fae08dc515899f14ea2ca457691dd107a191441b8e5315564fac548820d06fe228c19e82cd1f2108de11b815504a21cfc28087d7058e25dc4cd8a2715d618ec58d93e18baa1ad42b193e727c525de322863b27c229ac53888371ca629949f58a6312ee314c53349bf801e3c1a4bbca03137e25dc41e87d71eaa0dec88288c112961d9c9f4c6e30dca2e6c4b753e18c76191441e85010fae20dc9f48a1713162a849f58a87271a4f849f6c8a3070a0cf445086e707ae159c74d53eb9d4e276c5ce87eb055646bc88053e99f3a1f5c60a8e53263a4f8c35a93e78f464f962bf8700a7c72e742eb86b70d6a0af483051af8c620f0274ecf77173e46ba163c155279e3a7411b82c7263a36840aa873f105e0dcc4fb89af0a0217549eac4a117ae32623e5c7cb082a2e9a3fec7fd0a690b1e1b982c69a6330d469847cba2761f2c5b541df8f660c9421981df0901315e4178a3a858f0554128873f27ba0b1c4178c57159545ce8228f77877a1f2e1dd815f27ad0b1e6d0844b27b2305431c87d7105e3ddc54c87cb174d08de0aa82510e7e4f54163823716e21db45ce82ab07ee4a9481b9173078108de11b93e3106e29929f1c76d173a0aac1fb906b254a40dc1e081651e0d08de1b98237278a4f866298ab8a78b10845d3508d8392423435e89d98ac61b8a11bc63b046e106e04f809b0d7a288a11bc23b27b218ec280823704161b9c250841b278a19bc339867511922f5426f884d0e01106e4e693d9182a41c44ec841a846f18ec11b53c598a62afa11bc501046e3e7641b8f9c8837105420d8aa726bb2e7c5ce42c7a3ba0b1c74ec82f14f9))) (q (q (ReplayFast.packedGroup 6 0x34de3ab8bfd0bae0cec420494196962ccc5a8838b17fa07f469b4633997a08dc5a5815516662d443ab8acd243232f43198b27046e2d2c0aa8b3316a22cf492c873b0e7a095c6bb8a6103920e1c5fe81fd04b620cc55a894116123b9c57b84cd017649ca773c1c90eae0e1c85089fb136628fc852921d17b632ec3388ed8928307243ab8387214226cc51f85010c5217a44a08af70c02179c05d811d08e2423402383dd1d2925061c38757214a487465d8c75117a41f44a088b50d0a3766023918e9aef32f40aa8b3316a208dc5a5873b0e7a0e445fe81fd04b62d6c57b8471078a2e2c1a84633846e32f45a5815516662d443ab873d0e7618cc54d92cb1bb20e5c0f086190096051c5c58d769bb329846378d778c6e2bda69bcc271c2518ce0aa8237197a2d4439e88330c6e18cc55a4cbd82aa32f49e74cf3810238f448893bc997b08dc6798cbd1a1620bc59d91d3160e1e646048dd90bdd32f611b8cf31aee055492c873b0e7a34dc65e8d0b1dce20bc59d8a5f15322d0c3cc8c090702096c42a8231240a1f2c20a93eb1362369c15983c51b5a07ea773d1dd105e297c54c8381181a132c9b08c6f1b4134de0aa82370e7a1cec92c8d7719e632f46858d37105e2cec3cc804b0c12096c60688550996478490284150a6a1f2c9f585a5146243743f08755209134de41789af13ee28ec59d8b2515321e6433983690e0609141219105181a4d6c265936115e932f665e8d0b23ba1e64417825b10aa478490284150f960fa49f58da7136132f665e8d3723ba0e2c19b85e90a02095c3cc882f135e27dc51d8b2514be19cc33a8ead181a302441b8ee715662bd4a0790fe9dcf332c1228ee71192016c5ea93110942137a65ec04b2306477430486631a6e096c6068a391979460e8bd9183212534de4178b4899e705549e791dd1aee08dc0aa873b0e7a20bc69b8b490f32096c6048855046247849028415265e33cc363532f8f964fac86e82b31b4e4f8c975902c9a6f18dc69b5171849245c269bc2371b4220bc5a48d7702aa496439d873d181a3024265858928362a64a0686c70bd64cbc1cb81e10c32012c69b540d947627dc35886290bd24efc0759355048a5032997ca5f06ea4cbaa0dc38b106e2acc6118c26a7a725ac145535586d20d6a901c2b303f535de11b815524b21cec6bb9355279e47744178b491596480c54c837b181a132c9dc93618cc6474c428860119bf337c2fe5203905e2d2412d8c0d24062d6c26591e126c2198c9dc5361a1fe01cc1f882ab22e60f0483581ad020a4ee48e986010bf94d560aa82370e7635dc8ee93cf1b4220bc5a48acb164a3034604935523a64ee29aacb490f323ab451d89f7135e14042f4842110aa305c33a85d70baa128426f892b126224a4457831104821f8c649875b018631d26bbc63723ba05549e78d77046e055439d8da1255e0af49aa86c70baa009425484a10bae4f648218d0b105e1e645f98c0915962a644bc8b9b019a31d45bb824117014d5692c8d0b105e30345658a9909960dec9df93b901d64cbe428835a9aef35dc9024ff5906e291a7d5ca471066297a6bbc155046e1cf46d08639255e175c822822126a918ce31991b69847088495746c7905e2c1a319c63d0c724abc8228221055641ac8dc4237846e314c3198fab046d18ce11b8c23173a18b4a11878524bd08de6118155046e2ccc5a886330e6e096c3638e1316662cf45718ba915ee198c99786990d3a45942198b4528361ecc9f58e3f13291b1e11b8b511c2608dc0aa8b331846198c319873715c61b1c59e8763112e4cbc5a286990d3a459419187b305624f9c4058f190e9d1d8e57b84a71f891b1e319823718461cdc5718b3d0d0e2c243318b988c6708dc5a88e1302aa1cfc280823714fe2d44611866316662cf45a789b3147e18cc3638b271fea174c9b08a9b168a08341bf88a30c7e1d543b08763223608b4373941b27a62c245e490671aed4f4e34c869d28514d8659983e9284d3fd6611866302aa08dc5998b3d169e2bdc12d86b7168a3fd454d837f28593fd61f48ca71fea057c0b38c35280e50244ca4ff587d2329c19b844b0cc60ef420a843306e608f48b2835f0d3206548768b088d8f18cc11b81550e7e308c344868d1122172c8b283251fea29fc59986c711462a6a7fac3250eaa2d143d991fa8d8f1a24346916508662ccc1f494250d8d18ce0aa873f0a0208dc53f8b511846198c5998b3d169e1f5c566838504b63c743198b2726c232ec5308b5b1fea2a6a9b0c663136628fc57b921d1eaa1ad45be893b0b72160c9f24633959a2d4431b86890d1a45943eb8af7168a18e49b090450c654d865a789fb136628fc7ec8a9a8c6718e415883c1233618cc0af93d298474d846298c22a6c308dc5a893611c2550ce4818b76a84b132c70c53f98ede4fe29b0c23718464d8457b90ff168a0fac3b89424a6c308dc9b08b5102aa2d3c914942d96662a6c5d48ae30e6e29fc451820d107e0cf29b0c2371846055459983e926c2509e59e864321fe096c5a2941b186a0aaca1683c0a6c308dc57b8c2307d205545998b4f26c20d841b98a7f0e6e2b8c463c8c7178d4d8611b815516664d8439b942ea6c3055411b873f0a022cf45998a7f13f626cc51f85d509422f5c70c50e9845607dc9f74c23846e05545998c2326c243a45a786410c8a) (ReplayFast.packedGroup 6 0x18ce00792bc8a5f18cc9f386330a5e197403790fe8cbb055432e807326cd197603a82510f5e4f8432e8f0785a62e1a32ec2211d861d2c1a7855501b63fc2297c22d0c6605543d7873f0c7e18dc5ad90ff00de197443d942322760cac7bd881903ca170429784850902179c1b084150872036c7e18f068cbb055431987af1e7a1972943c00f1fe119763a682d1221518ce0aa86330fea1fdc61a876f0cba0ff4943928987162fb40c2834aa07b003c009903ca50f50749f083fd031212142408361082a4a1c41992891555507621b91728cbb18cca0e865ca84f0374911541da6b630d281ed157283a025a32ec1550c6630d43aa873f0a0219749f0818d031e0d2c1b08d6fa5b23cb49418c150dc620cc9ec8a0b15424f54532465d8ede1dc461a83f32336197481e8d6f069d508e21d86a110d1506e9988b068c6705549f08632a81b10dc434862f16d54f8643690c2a3b310fc9038013001e2702319c63302aa47649f0873ea7d74ff457053e19d6e4d6e0c7940aa60703fc01d52518c4614d28ecc7370c6605545e887af1d6e06340c7874d0cba0d3a75bcbd126cd18ce0aa8cd70f5e18ec3a692af0c660aac9a143b993ea0ee42204633a55e0b4c16881bd97160d3a0aac1bd168a18cc9ad8154997b012c1cb860923e10eb63ce870305d21f8a0aac6330c82055211bc3d118e9055665e8eb702aa06f45a78633046e1cf45a58b3d0c8a2e745f482bd064e50148508ab524520eb24fcc9f90bdd3c8e3ce87d91e462d821d6ca9b15ee2e6c59989fb136628fc75e89630eb231d41d686e10ba90eb654d8af7166627ec4d991d9067a12841d68b77048607ca850c2ab137640a65ba89949d6f06f48508155046e2d3c319889b168a2b34861934526b63ada797c0c512dd3ade75b8b3321862a6c4fd8a3f12c22e6c55a8ebd18f237ae4b785d48f9706540e641bd82aa06f459581bd02aa08dc39e86330c761f2c6f58f2e9feb0b0c19e4f2f94aa2a3c3208c6f15d537ae861931111351f2e0aa82370e7a1cec31981bd165a18ec58d8deb089604344cd86410c8a2e745758be9057a1dec1939405045a4fac57e87cb12be26ec2fa4deb913620dc5548dbda6b625824b1c6e512de1b8a0dec633197a06f44b18641173a1dec4f7496392c606f465e86330c8227be9288a9292c706f465e863302aa08dc39e86410c8a2e744f78be9281a258c41b8a81180b31bc523496385562dd44b149ef8c76190444d89611fea4f446378ae915723cbc55045959462173c2ca874a92c70c9ca0281cf137640a44b149c595020e0452349bb855641aa4b0c645223221220fcc2fd03f209520dec155046e1cf439d8633260626ec59a863b163a2cdc225810d037a18244e28afe837b18ec58e8397009625848e88aff04b617bc07585ed028a132c0dc81bc938b267c3208b9d15da0af49f54961a6b6012c11687cb072e19043228b9d15da2fa4193940512c203fc5c58142937726ec4f7879902aa08dc39e873b0c664c0c31d89c5182a2fcc6048c0d163e2c046c0904309b62eca4e2c63b0096182458f87990896095c3228b9d057a2fcc9ec8c09180a16942e787e50d6a15f41748dea937727bc0aa82370e7a1cec31993030c76012c65e93e10c2618246de8c09046230541cb844b021a2e7415e877b064e5014145896b16ea27144dd940d839e4d424ddd3eb137527164e2906b22414fae3378d810bae1adc0bb89f8937726ec83593eca7c327bc0aa82370e7a1cec31993030c760e5c0258cbd0c8a2e743bd8327181230141188a310b9e0a2c2ca896b0e9d4f3e0b3808c93df055411b873d0e7618cc9818cbd13de2cfa6dec64517d127be4d38a330c7627bc6de8609239e2c0c997c5ef0e02136c26e8bb30e0536f64f7863b16420e5c0258dbd0ef22db40ed8147028a05fc075825b0e0236042658b030a6a2fd42e74dbd845a19145ce83270e061c0411884cb051614d44b58a310b9e16543a749ef8c762c844d38a330a0227bc309860915e2473c9f049ef8f4a1e8c3cb863b16420e5c02589ef146614043208b9d15e21dec761822d1b7a03ac6c08b030f9603fc00d4dbd8286051405d81b90bba1adc35e84a90cea36f2981d32f260618cc41b864522322ab2997d303166a055411b873d0e764c0c59f86332142226c4248755248a012c5ce82bd158a4cbc38186e50c1200d401193bd963e2c04337897512f23d5442a84231c794d6e3238b6ca65f1e643f085a5180b1e6412d8c04a60732f43198155046e1cec39e8641173a18ec15e935b277a0fdc16c91f5279e0d849939303265d4f3e025828b23ea2dc41188c08a77b08dc319863b1136191c60e532f97e620dc4e38aab154e2a7455087030842332c66d8245265d4d863bd8051063643ac3a8859b0fa54d6e11b86330c76226c5ce864705ba3072997cc1726b532f63198cbd02aa08dc39e931187160ffc97b8b9ca14318ec3194cbd8c6618ec3208633046e226c8618aef0c8a2e742eb80bb21f125062e785348c67055411b873d24b232f459e8b3316962d443ab863312822a6c69b8af70dca20cc0fe8ab504b646dc6bb90a1132a4c4431f911aa62341ac15590fea5971f2c4ca816727d62fd421a843322c949ce2f884db16ca0d72850c555092a132c38087971dcf277487f4d77856607ec118870324521e5c1ac84151af9)) (q (ReplayFast.packedGroup 6 0x102c21b887b10d21e5c59a8b01135a30cc2318a768e7f08d4629823502aa32bc21b873f10320ee443d87d7166a28bc4d18aef16022d0c58f91ed1aa648742eb84a70e6e2f6c53b8f1d135a198c35b90610d6932be11a8c53081526b697488688e7f18dc1dc8155046a21ec3208b4310322c0459585d30fae212c4d6873f0a0249e421b8caf07d24dbc5b58d8b09021fbca064caf966a29dc78e89a3145e2a4c8f2837f041a228c83388f10ec22df40308951124e12ac2448bdb0f521c024d6c155046a21ec32083b910322c0459a873715b630cc3cb91f3086e338c43449659456505c509493b81f22dfa11ac93b0e6e140411a83b9255924ee11a8cae8c3f3b845ce42358c6e055432082351032187c1dc87d7165628bc4f589a3158a2c7c5808b4304b62594280873716b629dc4d68c6714b219c433681c91e3a423435e85b9127224ec5c08b7d061a3e9a4b2cb010e7e43fc31f8221281e49941b08391017625927f8c0110026257a11ad1510e6e08d41dc87d716562a4c51789a315de29dc7f8820d114620f47299106a2a308d46574f3d973a1e141fb8cac846b08d439b864122a108d631b815510320ee411a8ce38cc647a211ac1551e7a190440c83b916562cd45a18a93158a2c7c56d8b0118660dec3cb823510d210548f4866d19c54a4e75b8ad6a01f18bc9334ff19686403c5494f3d82aa0ee479e85010e6e4a4c7f892ad96562cd451789eb13462b145778a7723da0dbc9ea4ff18e6e1fd4116887916b60e9c71888191fe227a41a6821b21fd4a4e79e873702aa21b48a8c3b9168644f65498ac507b24dda79ec3b91e7a354a869cb43152628bc807c9eb13462b147ec8aee9e7b1cfc0aa88790c3e0ee487f863f057a3bfc79e8221281e49941b083911fe302ec7bec96516013cf643c886d16a62cd45808adb1e7a135438283571a3d3cf659a8b0117b6338a77fc81902a9338e5958b3516862a4c51789eb13462b1458f8adb22d640147ea82451921187e30f840b0772338c39b8b9d1dc22ab45958a93158a29dc1068c789d6f2ca45cc8afc9adf1e5c3de80971a630044007801322ae30cc4b34ce388161904657c3b91aa531de5768ae518662b3a5fbd2dd002632ba4d6cac5163e32ec52c4965958a2c7c52c87f78392133230fc15510da102e8f983b982aa1ebc1dc87f50fee1db461a876f0816187c32ec4372829187e0aa94230cba1a7c30f47ff872e120a30fc189031e187c240465da84621a421c81830c6a154c512852f8022403a205c3b90ee24abc0aa83b9081630d40af87af0eda14bc3eb865d0ffe1a8434f82870c5a0ef45e1843d19c625923ffc635050e454232ed3e7077118ce21e8e3f0115102e1dc8c350eda1d5429786430816140439b8d6e88174fec9f592c52506210477f8ba906762a1a1dcc40b257a102c1dc815510f636fc3d79423281231a431b864321fe34c463887370b8218cc3169305251518cea118869082a10e49368632881719740aa840b1b7e1ebc1dc852f0c821d3431b90ff059e202c4d68c70881719745fb852f02aa1cfc43687ff077208b43d7864321fe18fc761840b1d6e31dc59d8acb15662a641e3837b18f2501c19f81fd1fe227d479e4c7782aa14bc11683b910da19745fb873f0c7e1ebc87f8ec308163adc32187ff1e5a20cc63b8a81153a501c0fe83d906f63fc44fa833f1e7b02ec05c825501fa4ce275bd2a51f8531de41992ac88170ee487f865d0a5e0554436840b1d6e07f45a98eff15962acc63b8a989dff4a0c3728833107e26945404eb7854a44f25fbc15510da14bc32e89ad8e6e4f82496cf9521fd19761dc865d21fd0ee60aa87af135a1cdc49683b910f60cb44058dbf18e218ec5fb4c7198e21a7c2e64c718f5e21a486992a51dfd2fde3d7887b28461a2c5fb88690c3f10e494543b982aa26f40aa8f3d103224b44d687370a5e0ee4a0d93eb0c3e198ca0e461f8f5e206439b861f10d247fc75b818d25250ee64d6873702aa1ebc79e892d0d1618e443490d30e9a47fc2aa83b918e241b47618ff1017202ec7be92c58bae4c6279ec92d135a1cdc0aa886d10f24fac79e92c50cc61a6ca0d941da83a50b65cc8b3aa83b2e6479652c58f5e20643a5941b0aaa15343188661031a062496280eb017206dca048ff0a58b4a1c68f8b3aa50f347c7964f3d90b60552496c9ad0e6e05543d7892d10f60cb421b880b10d21a7c3458eff0e9524b60aa892d137b4a1c5ce492d8a5e05543d787d7137a24b471f88690d3e1a849678f3c925b10f421f9409258a4a944969366937b21e442d87af1c7e1f5c14383bb056226f434f86a11e7b004c4b2c00f12c926f63d78e3f0fae4fdc9c88965936225144b289c1137a00bc48e8fd8935b055439f8f3d257a314ca0e887b26ce456c3d79423281220643a690c9056a4c7c43492e1064a022c331868b0b4a26b405c80eb285a50d62f78b06a85b1ad498d541d8f5e21eca118f7b0b824bec94552bd82aa1ebc21b865d0e964d9c2a683ed1eed3cf679e8b9d0a5e4af49f0d2d9106648ac956ca8121362a726b7ce4f25b235bc95692830dc220fc419833d15014af679e8b9d0a5e3cf40aa92af050e1ebc952874b0db215b47bb4f3d82aa3cf4943c06f0f5e43ac1698cac9e7b055439f8f3d17a13f0e00992869e7b1ebc43c85cb1b9a202a32ed2c502a9) (ReplayFast.packedGroup 6 0x53613b8ab3046a2d2439e82570e7605542de87970ba62cec5988b25147627dc4d7850104b63ab4381870110322c1c26e84db219e2ecc122814d085234849aa837515322d6c52f414d966228ec4fb814d17021d6c48f84ab0dc516f613b8b31156609d411a873b02aa20644348b07082a096c31f85bd19f62b2c1b78bab14be184c5ad85e7153202ec1e3833e8b7b434c5a14277846a055440c8d7304ee1e5c2de920084ef08d46b991f304ee1cf26b9d1f302aa08d440c91db23d21f1c92e81910f2e1cf490a844b04ae493c79688331552271c5578a0b154e2f341d68bfd0fc61f8416483170b5a35ca90ac797046a4806941924f1e5a20cc41f93d9182a1b8c3808aaf14162a7455184dd09121f8c22690cca3d3055411a881923b609d439d886923d210e43fa51e9882a4a0c9278833107e096c54e8aa31f5e0dbc5d58a8116b6291a8edc63f23e61f14869c55313f91fd621d925c84eb434c59d8b3102aa1fd443e8acb04ea2bd45598a3b13ee26bc40c8b0717b6433c8d4c4a10ba9434e79681550fea21f413a82350e761ac4280881920a9103e5c382d3081d415641993d9155225fc5578a0b15422a745e68aa3075a48743718bdb0942433420f88af127e16dc3f3844d249d40f60d381b10289400e5ed84a121991fd68f9815510ae1fd27f0d0550eb61b9416187e29f4f003c0088fe112bd3dee16483e28feb08d413a873d02aa1fd459d8b31156620646ba4f1d87164a02679c4a119e535d657a8b0717b628ec4fb89af17a22e84935807509424d6c54c8cf39d8e0da419e83ab1a411fd611a889d04ea16f62258833155225fc5578a0b15422ff469b921d0bae493c1e8c2c902f60f8a13bd24f078a2e84330940b244e20cc5548aa11a6e2a0213ad1f30c6e16f411a873b0e7a055444e87f516762cc440c825b15662d2422585d30a02095c87f863f057a173c13a87970f8e28940c8814d960e2c94598870109b613747568703147627dc4d78ccb048a2ecc5b28cf31702053447a891f016212ac060821123b509d687f8327057a18fc67d8b07164a2acc59d89f7135e27742aa84ff04ee064478e875505c20b5416f83ad26ae2a641b4827508f606e40ea86bd14be0f4471e4275947626bc1cb827514be4bac6ba80a913613c760c8808f21fe277431885550c7e28ec4d78ec30e9a26c405280a924862a641b48d7514be021607e80849aeb03c41ae8f8f048626dc2f84277a1fe0c9c67d8a2525f60a9418482e104ee4e3a67dc439087628923fac155046a1cf439d85bd113a1fd467d8f2c9aa70c9c23d4cfb903233ec3e3925d21fe0af40c887970896095c6a9875510661c0c5578a0b154609143f1933d2005354e92783c521fe0c9c11694051aa61d2417181fd244e2ff49414d538f2e18d40b18bbd011133ee67d90ff0c7e27742aa82bd0322112c12b924f1aa61d5416f935710663e7c913897f138e282c5518a8107c20eb471e8bdb1aea1f9a6a9d24f078a0c9c15e8191011e112ca02874d0112029405492432636489c4198aa912fe271c5058aa3179a2a041f086e5040e0eb44db8e3d17b617c435e80f1134133ee87f89dd0aaa13fc67d883304b62aa267dc63f0b9e43fc193924f078a354c16a928b271e0c2413bc9a904ee33ea6a9c9dd0aaa47bc97d8c71801e46a23fac89d087210ec23684690026003c033801112be00e400d921517f916f68f9823502aa1f142a985bd0af627f22dec55302aa1f143a5434595ea31bc54c423582aa16f46388fa702aa08d46388f7b0b7a1cac3fa8d53068a3dec3d7876b2079354e2de8d528feb05547bd87f50fd63c74943903d970a4fdc3a692c90566418278ec7f502aa3dec95292869adf274459c495d8f7a10e443445bd846a1ca40aa8c711ef616f4331869f0d421a6c8f487290ed63c74900903c8b7b08d463881550e521cac4ae8d6f250e0d161a2877f0fd234142de88689adf055411a872b0e5231c46b7895d0fae1eec9438869086e0d14376878d2556434a943c7f5068925763d7876b170a4fdc3a692a5056620648309157001e257404b5061887e4e440444d6f82aa35bc7bdc86d118935be0aa8dbf1ade0d126dfc78121fd35be3d7876b125931c611a872902aa418434f86a10d361a2c638877d10da32b45ce864505b217346b7880a98e30554830868b046a1ca434d86a10d3e198c94391e90f5e1dac6df8c710e9a47bc9a78f7b25c20ad2830c2351d8a0554830877d195a2e7416e86f8a0c30554830928710d21ebc8f9417d834605f496e5287a50e47ca95ec22721fd4ab64e88a62a50f08d476281550fea1be43f5887b10321ca4395874d0e964eb405282d103ee15549b3808b263e036405c92d901d64fac943941aa3cb067c341506182aa418411a516f8ada18d28a8d1cb06b1441e7d0837314d9419e008916ca0c33b148f987af0ed61cfe8ff874d014a1be211ac1550e7e3cf411a440b973a1e1480942358e7e08d40aa840b1f4f344c5a08f1da59e30d40af8b949dcf10f4807440b846a055439f8ee72722102c3fa87eb22de2d02773c23502aa1cfc21e843f2592354e5a08c1f8aa6307c2314caf8aa63b9a39fc2350e7e05544decb41135b1db44de473f846a4afa231cc352549102e43487af16810ee633186b4829723e40a5423587722cac0aa823510320ee439f868b18a6)))) (q (q (q (ReplayFast.packedGroup 6 0x3c2c54950d1954e2a845408a9d1ed2291a85ec59b0ab141e659b8ac713a229e2763cb35158a274453b4e4f96022eac52c414d963e072452c40d1829a393c7628b9d0f120344638c2270df103460aa814d01a2393c7628ec7173a1e2494d8aad0df207f46388ac49d8f2e743c48ec504461be2727c2350e7a03440a681551c9e21c43208b9d23da10049888ce7152600945958a2f13d62bbc76386e4a0070dbc56247f7954e2a7455187f7148d393e0a6864101a2055440c8e4f23d93bae2eb8aa09c9f2ab40128b2b166a28bc4f58aef158a2c0425090d09a432bb44e98a171a422b922a7c091002e153c0b4863481a3053411a80d10e7a055494d87731d8a1be40fe852b13aa1d343cb8e4f10ca31c45618bbb14cd31c663c92ad152121965558aaf14ca2a7418a8c7081a305340688ec5053b351c5ce40d1829a18ec0a681550a2e055414e814d01a207c642b90c2829716b42c486b481a305345ce877b0c8e19040aa829d0f8e1f143cb823504ae20f442586291dd6206460e83c505a62dd483c8b53264e0af43148865032203445478a91140e270c5438a890e062f6c665814a81a34c9c8768c792006105c19f845701a207c2432ce0b10c903460bb80d0a0070034103870316513bae14e885702a90a760a68155053a145e4388e5e8297091477540d1a64e400c4bb84551ece03445478a91152a270c5438a8904220c447298bdb029503467b38977067e02b40a988e711d2235447c88ad042603444f38aed1e5e145a82bc417010d33ce9aa8a80853b05540a68641046a1cec14e82e79032430c0aa8b9d0c8a191c4218845044208b476182e70122173c82b89e101120d3c1a480d505124942173c22125f6096c00791b8853b05540a68641046a20f4425862920f2206449d8f450aa6155414e41f1878e50640f882e707610a765a993270c522e74421884525f63b0c4328191011202a4679829d150533ce9938cf3053b105c14e4cf395822b0c4e58a0f217a2ae2432c00f012e3c448ab895f128a00bc4e08cf310c924ee5ce864725ca307214ec2bd264e25dc80181fd053a2a3c5488a9513862a1c54485d51ca62f6c81286e11db10a764bb82bd28320f1c1858457067e0b8c0bb82970762054c47388e911aa22b40688b291ca62bb2068d3d901a21274455824306b103465758ae9211a03420f8d32712ee400c7b381f1151e2a444e18a871512394c5ed902512760d6a0f8cf6712ee50641e38457067e0ec40bb81f1053a241c4828901118223e4484821306321d6437184a9093e2bb44e990d115c943b65608ac31396283c55c8a83217b2aec9108cf397b633ca801c97718f22a3c54889c3150e2a2480186e6a0f32aa44bf8a0b15422a0454e883b06f6394c8828ebb115941562cf859b092a0232785cc79158937fe048808f0f9d05360a691f29a5b024491843af91de07320a6c14d1a5a0ebc3cb8f0a875f05343cb8d2d26bd05361d7814d1d8a37fc7f0c63d1e3537fe37c874d05a24aba6bac7c51bfd34b61d7814d1d8a351c95740b7816e45bc69643af875e47ca514c62322490ebe0a68a290e620ebc3cb8d751e1729f45dd8b3a9aeb05341d78a290e621e5c9af4c719fee2992514c14d1d8a08d43a08d73075e3bfc6388ec502aa1f143e382350e821e5c4198a29032243126b9d0ff1a8f088c7594a2990663e7c4bf89c715562abc5058a9f0b6a1f943f087010e060ba489c90bc875f28a45a1814d1d8a09dc5148d4714fa0dcc59d8ab3164a28ec4d78af51dfe4b645d38b07089608f41b9835d01ee109c2148c99075e26dc2f591b321d9351e5148235029a3b143988eff04ee31c65708b3b160e13545928a3b135e2bd42f880f901ee34d4a1684990cda41e2514c14d046a28a43988eff1a8e112c9af88331f3e31c44e38aab155e282c5518ef71b85351e11a8a29029a1cc40aa889d10d21054638c833155629947828ba6945347cc0a68ec502aa08d46b98eff09fa27845148d751a8e10ec21c8c709a8f05540a68ec5046a3bfc5148d751a8e2f445d080750312060c0db80eb10662aac54f8d1f1545351e762823502aa35cc77f84fd13c231c43a083211d8a2e8433081890306063c9c7847b0c6a1d1c6a34c71802231c2772c38b1e1535d64b2889d27d6506c43484150e7e1d5442083c516ae4c6498d93750baa3cb45cc8f63093219b46904d738126154c12d87530e960ad43ba80190ba237bc40c84fa94530534762827723e5240e50583e284ef190c87f8f1b1d660b443a642759b8630ca12dc55313b9053611a8155109618a413a814d0d6218dc13b89af13ee28ec59d825b0f2e20645838bdb0e061c0451484db048a2ecc8f985ef0f8e28940c8868284b72cc457a8ab3147627dc4d78629103221a4583841517b647cc9ef825b19f62b2c1b790cf06b20d6c2508903048a03e4772427782aa08d439d8275029a1cf413b8d73103218dc2808d751fc247cc3e3925d03b24abc1938481078a493a7f0c3070fe935d635890551e5935ce3e291f284ef055411a873b04ea053431b86b10a0221a413b8f2d10324154a11843924b909de11a814d23e6096e31c90d2829b08d439e815504ee2d244d789f714762cec5988ab3164a053457a825b0f2e3ab438187011996091440c8b0709ba136c5d985ef0ce216f67f08b6084b72acc40c8d7523e5) (ReplayFast.packedGroup 6 0x2f84a26c83715992f86777883d078e0dec63c8be1067e3af40fe80c50dea20dc4fd8a3f20522cca9f0caad185a2bbc5628a9327aa0f1c1bd8c79067e3aec06281fd01a22c045f0883d0fae3d8c517902916561df469786faa7ab31dc5a04c2d8fae31dc9ea8c2d23e54f565058ab115422acc4e38a9d1502175c9a0c765213530b663b9341185a4a9e4198acaa16b1dac9524c2da8761f5c06883c725de0dec41989af13ee28ec63c833f1d7607f40629029185a2cc2814ce53220a3a6c4b14c77a7c218ec40a946527c2519c4089029216a034489093d516e231dc2fa51218ee61bcca2686f4a16b519ca32881127c2448486190b5072a2e74422884306960d2406a82d104362dd43a6808b254d513e1e38ceea24340a440893e128ce519406890b5098e448285ad029102220dca305029a7c2519c85a90c31022513c1ca8b9d108a210c1a5834901aa0b4410d9028a8e31dcc29586f4a89f204453093e128ce2c248489361959a4d6e64e8ab4a16b20449f0946728ca034491992b5098e42d43b9944ea16b2044a3280d127c2519c91992b5098e42d459e44c7a6b61dcc26386f4a6b70e7430e804b1b4642443228647173a21144219361280a16549ad853d081a1d42036c4cb00d951be5818a5b239e2e32a36cae515723274526546b95ee2d2c5998b09167a2c9ca34ca4115c5519640893e101a24b8e43f946728be04c63b6887f10922e741698b750c76519440a82d91bf613fc40387b305ba4b8ca348da30c3a094c4168539025204c43a881fb0c6202e401c5469a80e18ec40a94611dde20dc98f54679022485aa32c6450c8e2e74601884905b2518e4078dfb0b9951865538aa3156a346c523545f8c8a1df45c14dd59baa2b92a2ed041044a0a54148832104a9410610f9040a8b711b41494d338c3a34ca292c88d04e20cb4292880ea8af186ca2b54598c360e544164f398ed61bcc37a923f1e71515e1ce882ca8ab18d4957923f0f021bcaa29c88b0c2e172c41686dd03c607749578bc50f1a0b5c40754518eaa1f82a27c6f30dea48fc111821921ad513691f92dba5fa02943a84c499116185c4168c4903c539be447861b1cdd34f63698d3d0a7932761b68c9c9f77132c2d285329893222c2e58c49026e3eec69ec53b091e4b6a0f1c88b0b961b740c492af03c602440478d3d2897203c40687710fa924361968293052a07d487d822f090a0b7c48646d7865a0a4c14a81f504aa0c14181880d0dae120aa24cb25105e2c9aa23c2dd00e9511605a817f01cd50fe4db85eca87720cc54c5417a82e50ec33054178af6505aa1dc18f03121212a0bc573101d26161fe8984a4a3494459d540d9f3e2c92902d1d31f050346902864101a14b965608a67047a08341314ea3802e42f431a40d181a2204475152ad8c8a2e7475382df10913a8e902863b240a03447518815244b1c9c397872d244a4f54a1d92330f3208cc97252259042315662a86451d4d3a8e902863b01a22054751512184662994a1d80a727a93a8e0688ea30e721cd492190b5a44a4f52751d2ad240a03447518733216a50ec90b9091281942d6a0b8b369d4742d49214c778f3231dca1f9231094e16d47519120a887220c72f9216a87f2b546198afaa87708cc555541781a242d439993d4a16b481431d92ad246608cc5518a9f216a2a9a956d20501a218eca1d94170e724ab4921943da87e50f2a0bd4172485510641b8b3ca8770344a1d9204a87b50f4595543fa876430c4409225a44a50f6a1e8b0915c62bdc5208b26a87b1e6441b8aa318662a7aa1dd407155e501ca0454398f322adc6198abaa82f03449029407282e2cfca069437a80e220c1c79130a85b0b7c1a4541d9602360458f541781a24814a03909127aa5036a058ab5014e2992a05d40b014e3eb2a05c83714fd502641b8b4aa80f21fc30f53fb9e5a2cea9f0c81124a94f7e007895ea7ab47d45a553ad95c22c1c9b38c32a71f0c0c12a536796921e645a8535f965a1e64599535b92d60a9402890649e2b024478a4345868a297a9a7c57b0f294cf61068ea0a63f4ac457b52eb90662ad2974cb3125ce1b924a0c03f011a2502972caa314ca2a7c970c4d5047a1c1a90fc011243d4b7608480b8a58b129c57152ad902a0342943c2d705b20d3a940c8111c2549ae5928b0716922b84520c4d514813fc60078ff0a4a7204455a5251905e2cf2921cb71167948160688811240a494a4f6c0e1072a18544f65231906e2a7a4f2ca6d15762794544480191161ccc39a804f0736078430d81450dba3c3c0d88800a443078430d81451e1e06c423f521583ea00f2902c0d110224812900c1c9023944e616b82dd090144966ff9422853b0d9454b40d181a20a745a050e5a1ca18d277fc0f106e20d72173c22305c50a761738ec501a22ac459c8155224a4a6c564829d13a229ea173c0d116820b9c0aa851722490b9e0688b41224a0b9c0aa81f1224a034477f8b0515622b2454b83c7165e28dc4f9864115e6486c20b893b22710b9e06882e7168147a62eb91db819a3cba173c155224a145c173493b81ee0d6a173d125173a1dec76180d1159219045798b2f156208d451b89f312763d142aa89b901520b9c54b83c72273175c06685d512de33ba173c1550c8218ec39d82e70e79449606892bea1db1e2410e86f898e32e744218c709e17)) (q (ReplayFast.packedGroup 6 0x2e047718c74a52b20bc5668b3316964a061ec8470a44b2f449a7440b903e04c4912887f08154896408922524772a6491bc82f153548964089225160e2d445928b3b15ea2b2c8e98a3b13ee1f5c2108b990d6a50eca3088550f462e0449c90270b714896408882f0fae2cf45668b3315ee2c9c1ec8a3f13f626cc58485d71e6e50ec4208fcf244a1d8463a866d1702091420e8fd4a44b2e6435a85651aca3d728add1db0679447e2a993f108c50a1e04781650c6a15b41438bd10cc20f040c68dcf223e156400c82b6a23f1554159808898ef185c396882c937326e463b868b293d26f644586170b9620b48189058937318eca4d8c76826326e4558923b026226e44de8ab09d8b08948208be09adf1dcc29594711d8a1be25f0c29505220bdc12a4131937204c454b8be1169a2c145a089db15922ac488f8d6f14f5447e5648ab1223e0e4464e8a5ca23f2e7442292f69ddf18b45ce88432609187e436861e97c34a144dcc13113722f844088d13252a20446898833246d344e95b9091286d2f8654088111ddd26e609889b9155651045558a9110662cec43590c3166926e609889b915022a7463b866317c252445574be1a80e4a024dcc811223e2f8409889b91022502ca044be1826226e44088eef29262f841c98c771c2e4894112904104aa0a346aa834897c304c463b89b910223bbca499409287a06a441b936114c126e6408928f280e3bba098cbe102622ac44dc868b247526e60988ab128ee26e24ded48125dd26e60988b0515622ce451b89ab17c2198c564923b10661a7c3508d13169a0b944de8b410f8e1dcc8f792fb22b626e405484171e5f40047ea85ed048626da4dec13116462ac45648be10c5248ec4198b4d137a198c7aa918d1e5d52861cc8739105952760f0861b1e1d3a967528b329883185c4458733105a172c620880f0dea004416b8279045104c65f081310d165274a4fcab50c764d32a4ec1310c7652721cfc39f105952765f0813129371a2c94754998c2e172c1389497809a4162486c399121a09c2a4ac0c71059310644587330b963102a45c3232915510e3b98c2d014a1d326afc80d1abe201a098c13115562044a20413182622044a21929521222ab2a21c81128864a3a940d2811565524e408928ea53f0e6c30e88769dbf003c0098ede82632f843318131253e2abc54e94919022353c55a548f81f24b8e4668b60a53f2f8494f8663066e204411992e30352447c41b8b9915c506a630e804b0e72390c35781b30352376a971c337106e4aca39fc7730e7d259e00780130022259a94fc811253d3b7e00889c082632f8494086631dbe2a8c559881102622e6454f4131a91a1ccc0984edfa5020cdc40882330e6a4b8c76f41318262485a4f2c3c713c9523643f872728bd522e39a8806a91327d40ac8f1aa90f0c9c1118a0497c32f8431d94869be318642e58df0868731d445e8b7711f2031419f834306ee084a66cc53b19b214f2a43cc77257d51965bb88ed123e51942b185b509592f8663b8ab128ee2f82608c5c7182151de419947716995216729947f29073cdc5be54818a2e2d02a3fc75b28fb083c37254118f3a50425f0cc7715620cdc5f04f5d80423d72828c04b20a134f600a8d3c9fa3026c7e84847908e37da877c3fd21dd51ee3bd925ea4371f5c90d4e7b8c8239eaa3cc8851dc235aa9cac64f17d146ae1ad80f901ee46aa76ccfdf1db13d767318f5ca5ab204c8e24d2193163482946c01325a92436448890c9b9f059c6e750518c264a324a0c039128134f6828816e8d9f1b3c69e490392fe240a400c8011cdd451621993949fa3007c7e84847908e45125c8c747172143e603990f89f4f004c7d34c1f8d3e307a638cc7118a94e6621993989ba701cc6e9499980222662960c37b116d39de73d8e768c671f1c3194baf864e2eba90dc6fd258143d62bd90f488570ea4215495d90f625728c6c33724351a46348918ca0ef024c83b504b8bca412a7adc8891eb5372e2488dcaa05b0b848165477968220dc28b8b4ea8eb2df463a8b6128e709045bb54678ce240fa502c3971409519663786b50d7a19c40e54ebf9ebe12b2646c2c30596323435987e68833106475f53e198f207f41bd8ec1078e0cfc06680c513ae286c4c790291a062bf46168b009a0744144b182070eb23b3c63a879b1a062dda9eac09b013a116a616c7730de92f865f08c2d18ee03445798b23152e2b249ea94651e6e4f82a32d21b152d50ee338943383821ada120c79d04821c0a9f0c3c70c523cbc3b98dad0de93cbe5a383c715e62c1459c8a3713e626ac5978f2f018a0cfa814c79d00161c0a797c3c7067e0cf410782071e5e40a43ac8962a05331d44998b7709b6150a6e0c79b16c1150e24685ed0cda150a616cc7701a230b45588aa115662a7454083d90baa125c92788411b82426a616cc7725de503495393432876034431483c706f620cc59d89af13ee28ec5838b4918f20cfc75e8ec103fa2f6c6168b310dea1d547f58417203a090c7f48ece985b03147299105040e3cbc0308c75126e50ca5f0cc7701a21f5c61693e1135a1db45f08aab15622a845538aa3153a2a0455a866f06f636042f68f5509ba51844e38a0b12fe20f407a90bb155103d68149105000203d4767546188461e9442a4be198ee30b49f089ad0eda1f5c068923b253e) (ReplayFast.packedGroup 6 0x44a6159801507ea413c89483c102be2db426292b921d13b2e40f8131047651dc765948306920d3c1ca944507820ef415582b1088e4a5c04880890fa60364a46cba100e9520e82283f10a9a4a5c86e8167269e18d401393629d97207c098948304564f2c16f82dd1d95520e40f81310726088494b90dd269e4fbc9f980270d5e4d8c653854d20894fce0b393910c6a0ecc2a693f2a52f4d3c2aa93a925fa4a5c516547787ea430ca3b948190460d22a3bd46904560b7c95c8b9ea8d308845ce440b9022102aa20c77f1afd50e6038806f0f21502e037822717894e9e822807502be38e2205d3a7103e04c411d840b236d4e9e40f81310476102c9d38727216a272c3b592cf0dea087c113857722e6411403a926f088e329c04480d91b9d4e9e11d881f02624edc20593bd22e61054a0589df274e2b344178acaa74f4e9c5a58a61070629faa05c39525294ef63ba854d25fa4d8c94b85450c6a059c9b253b78e5e0e4c87953a78cde2e34966c82f14bd4a5682290470696089c06e80749b231cb46c84c558eea466a205cc5507ea102c8ee88430c8a191c5ce852b098a411c0b3906b10522fe415192cd0df547763b9852b050f1be411686f4847720441438b090d8e0a1c11d881f026252345808773118a21145ce82ab1d97497c95c8631077d0a1e11d828710222b0c40f8131167a3b2c8ee8797291a49143b9874d05562e72765cb1d1aa22cf24cbcbc909c10a1e40f813113be207c098823b132e3b2c94a8811050d47ae4ab87a8a1e3398c35a8583207740ec3d44f2187b21e749ea8faf0fb61f643af875d08aa1ad45be8f631e110dde79088c8850f0ddc40f81310476265c76590f1050e20bc54d8b4b0e4e3ebc3aa91ea850f207c098823b132e3b2c3cb936723a61c9c5a18d9313961dac85a92cf0dea2d7c3a68a250986275414381a924372e3452f50f18fae1e743cd879926ce2a6c51f89fb136650ec7d78b610ebe1d74a414ecba91a102c8788b4b1d964912878c40b291a3b2c90d49978476207c098899721e24a56565882f10222b32878d48d158a3b2e3b9840b276d265e7658811252a30cc11d8997238e35447d78ae30eaa1cb48f54997932e0ddc11d90f11aa229fc5718cb30eaa1cb485d49979022265a9afc41d062211624cbc997252b354454d51eb87b201ac37a50f1a91a3da65a591cf21e221524cbcc33132d3b8e2da91ea932f08ec1bb8f69102235443978ae30c3a265c5a8948d1dc5265e41e85d5092e265a8f5cf850fc9471e5a891d319b53da64088c6f1aa22982771cd2f00963e2429e859118ca173a765c81f13be04c26a7cb77123e3afa66cc4db0e01272e3938f3e9387057c1e149978e5e18746d1804b113214f43fc86f286ef08ec576837713862ae45748d51132d270e3cc899790222bda263c1f504a9102e43588c486ef2bc4a468af51022365a11dc40b102208ec50389c312f62a445448a8d15062a3c54a8a9b1dda19bca05423b8816204411d8b3316522b048de935f19b508eea20840b10220ddc5618abb159a2afc4c189cb141e2b1c765866f098e299c7e6885511461d6c79b866f0bda13745be899704762d824cbc19d1b01131e1bb8abb1586102c5638abf10222b343379439252a2b142638b8d14910de60e286b686ef102c4088377131e286c4eb8aff15f62c24581879906f216d464487590fca25cc33a867323d63e124b9c9970d750de6205837716062bfc4088b090f32510494a8379177629b21bccafb15a225cc1bc81c70d7a16944bc899f98de293a4bcc7390096187466c437995f62c24339867516062bfc3cc8ead13ae286c4c78f850fca1f8c359875b277a38f42638423149e0de422c497396062bfc6a78b0886ef51042058811252a471c1bb8b1d12e629d41068b3d0cde3d544f3899f1f9a25e43d0879f0dca1d6c3ec92a312d925e618a866f12f221543f28cb308461d6c71e4973963a2cf43378f5512e616d47e686bb0382265c3d0879f12da0c4c3ad8ca8932f215422887e492e72c7456c8b35098e520452b4377903e04c44ef91c72882204494a881f02623d8c4b98bf106ee19bc3cc8f55263a3b8a1bbcf63107a0ea431489b3147e29fca3b89970cda19c41bb879d25c53aae8f58b7c86ef0c541bb88a30fca1d54359845b08b20f1420a8da721422e724cbcf631eaa265c3ce879b11463aaca3f87d916fa4e9c35d49979eaa228c756875b19b925cea2091c71ec620444b994690cde1e647aa8b99263a261c7714973a882471c7b1840b10224a5440f9477098e524433787991eaa4c7477189971ed225caa48ca61290303c47b454779ec6486c5f98b450cde3d544d18ee2a38f204494a840b238e29e41bb8b21239e3d5451989a7169620f487888a320e23a6c2b28974a38f102c40891cf167e51dc8e385eca8ef102c40891cf16424a542638cbb14b5131e39c84c6a883102c4088ae515da2ba457b8af10f3219bc66d8ab8a87b0c443f15295a52a2a64417943790222a6a94ac40b1022512494a8b0716762b2c4d789f714764d9c5988b4916a2474ca05cf551dc54f7e21f9408972b4f7ca048ff10c6718cc0b38b94a81305949b893f0a7bf10f4903843f00264f7a9f8c08f0d424c148305361887a10fc04353058aaa09b2319c7c7056218cc2aa8752a3b310f48ec4ee38bda13747e6946112f2))) (q (q (ReplayFast.packedGroup 6 0x27541dd86cd22cd36ce0278727202e222c30d945928aa057c8cb8db3178a04fc28789d50776310c22382f90daa2032a2dc23b0e4e222ca2b804928820c8c607863d06461c9c3c680752916088c3e6828ea883021c8ab9165209a3f5a4e5c9cb0ed64fdc62e54298e4e08ec0b29454899308ec26489b8a7f30c74917439b9cde0e6c0f0861b1e1e1cbc02753a387365272910c88f07364882264c23b0992198c31d93a2a7e70aac78d8750a7474e8c41791c8a1a722046de44c9847618ec26491b68adf4eb4379856f00e913269f9823b0c7650a49d186392236132421a8433234a4fe486944c9a55e26ec6d384c8a7f31e5c9fc542984764fcca0bd3bd0c7a4abc78d82ab2572497c31893b0a7e708ec31d93f3282e4e8c8da8639255e0aaca148c43088e4ae49f18b9113f950a67bb9035205a18c43a85417847618ec9f99417236d50861139246a82f08eca0b84471fc247faa0bd3bd04764e447bb9173280e43749b8815f1e36143c7a454078aaa4abc816925ea7f320bc9fc44c9a1ba155431c84c913fa278482a84fca7f32cf45848c3315c54fce11d863b02ca18e49579035236e4f8e95c82ab275f40b41e053ad8dee0b7c37953a3a75a2cea982d2d502ca4e449b88088a5ab023c0489304a56301c4037879493c7268c4f58a2f16fd266e4cd89e3144e2dfa937c57b0f2149465fe8b32a40b095414951dd954e2afc4e88a70a3af057c8ead4210781430659d8a991596430453e42fb901e201417d832ea17f191c6015079905e3ec657a8b3115c2129c8ea4f73927e16e2765c0cb02393a8629d85390ae2173a744d079155d37b65538ae9157e294c54683c71ee5371e55c8a0d150d364641b8a9c9a272a7c2868a6499a3334431a4c6586c60dac5314a0d86c60d6a4f4d36b254925e63238b9d0f0e375a11dc815047514961708412847720440d48b0904761b1c8488b00835320440d4440ba7960eea0d4c23b0352314c6e4852504760e3c40f813107d20d2c0d4888d273237d42058c5312f226541e09445253e283459588c713d126566f693ca92f30e3c1f48df518a6471c4bc8a0d132a08ac3b8882f2141283659888c715c125e61c783e9069637d494f9445078226549e54525902208ec0d48c5324a206a411d8c531b92207c09889df0352102c11d8c5312f226542928a0d0cde2a6c53f820d06ca50bc669929f14c128365cc89e9253e20bc98649e9905e2b8a4cacc53111a0cb439a8399282d25e68e9921b253e48120d4c811047606a46898dc9071e207c09883e90a5b2e2c1a54525905e2cca0d4c811035246dc0d48b1f03522bbc11d881f026206a4205852515362ccca35852d06c20e641cd8a7f141a2982296c883275e2e7416d83ef05aa41ac16f847d090a10d4219810b1352459430e8da3105a47c496a852d16d11496423841513d106a6408840b047642446e48525105e2a6c930946b03524ac2292c40b1676474c9b38b9915c22e3452f8bbb14fa06a60d48a3912f1102e11d881f02624adc2058df507d20e3c10f82270a4a1c9c44688112732265471c93a702ce1dfc63286f3100a12dc04687d4932b089c10f90b513961dac7658d91105e26549f994289b2326c49f98a248a4b204411d92b7103e04c42058df5044e0e3c1f4834b236e4ef485f440b902208ec20592b7103e04c48db8727256e42d44e5876b259e1bd42928f3913aa4a7ca2084b3223641ac6e38e891dbe36444e04e898ed61bd40fe882f153629fc7508a609b8f28944d88d91886a4f8a292c88d0e4e0cb42928e89101d102e408823b256e46dc408823b256e4944205881f026208ec4178d9114fe08f44178a9b14fe0d949de911b19d23dda6c8c72f0476207c0988d91056608649d18dc71e36446c7d84d91903e04c411d882f256e4ef488d8f77086a10cc8b282550aa6364433191298c6a057c3304d9187321cbc8e48b8d14c23644025945a881708ec95b9367177629f411d92b723a62d4440f81310e5e102c78d877507da3ddc20a885488171bd411193bd223601d47bb903702be10d45128553004e18d2136d0e927e2455a11dc81104da2c041368b090476207c098840b0d8d3b2e25b926f22e5102ea0391dd28ee4774a03912884db204413691b70816207c098823b07ea00543238b9d04361312205c26d081646da4f4c66f2549102e40f813104760fd4136840b02ce41ac71c827b05a25204424440b903e04c411d83f504da102c7658aef23ae057c262822b05be21244118b8b13d14a969228854a3af38e41e0807300de4f2c9234ecb903e04c41fa946923ad09b640f813104763b2c8e3881104d9471e159933b233a1ec4008816507824fe48224e1f905e471a136c81f026208ec765933b280e09b40b392a50122520c70f94918176175c6e452a582ce111c00783bd205a4a929f9c1670122520c70f834720d6329c9f94e1f82ce02e470f8dcea907035407e80b884db207c098823b1d964ceca03826d21b94cee3d982b1233909b62aa823b1d96207c098933b012209b43318ca7208a15dc66489e0a8132b340e48a60a38f471c565533b8026111c231807122e53b2e4088ecaa1d318cc008920728113b2e205881f026208ec76582b321d24e8c0fd933b04a60c0c1828d7ca67740b48eb50e9903e04c411d840b1d9644a410b821b269e43a294bd33b16a1) (ReplayFast.packedGroup 6 0x24c199439f9c1220bc974439b914629f2073c0e7047618ec6e492b30476039c31d882f06890cce30b87390096515c1ce90590db63c3a0e9c5bf09ca461c96840e781ce010c11d863b03a60866931929683a708ec39c804b0d9e515a073c23b0086185c39680e7043201341cf81d301261b4c82c41d38432039c11d863b00861cb4199825303a65104344939107350cce073823b0c760cca10cc23b0c76010c10c91b705621b043658c1b01151b2e2598fe127511b067158e3e8433010c11d80e70c761cb419981d328821a249c884c90d960864a1c86c10dee377425e937b00e91b2e6ac84c88d8350e429244c996d212cc04641d38c761a340b281d286670ccc264944086671a3498240e7847618ec021872d01ce1b041998167196d0cce36582ad07760f0c199815f0a4a1bd2365ce8b0966022a360c72d0c76341c12991a50d124e441cd863b277a46947bb86890aa6501c816939126c913262a9863d27e64aba1cdc4c90d821b1425984bd0de20e6c04646c5a1621bda360d0b10de9132626486f70de650e428744c9896612f404683330dea0e6e9bd8790866727544e1850e81cf1cb411d86170096515c1ce888101ce023c78786cb2722042c8f840e78666095410c8ddd1aaa0a52021c23b137208ec26480e7008637d41f4838f06960e6c3628049288a0f049e587350d811b1673792210e6a013a1cdcdf5044e4aba021c0e7099208ec3f48415086a10cc021890d009e20048a3839b0f62335c6b0439b95262c046f38a58808708ec44587270736012436080430d8a1f346fd40439dbe3f5c8ab89671e2226fc07880cb06ce010a3f4c4c90476405c4e594770fd1272e264823b202e1fa40738db3121a308c4e591470f624e4a6efcafd15ae2ca47f98a729b6708ec44587271cde01243608f390faa1b146078dfb2236377c3c647e9899208ec07387e9121a30fc9c94d618b8649fc957480190021a349d14c3f8c72505236bc5c30dad308e344868d228d24364458735121a515c02447e98476222c3938e6f00921b0436b85c922361f348588e748f9b1e0495746d7901a1b1619592ae8d83222c1cc86d704e1039e11d84c91846039c80b933b236d186e1de83bb02be059c9e584c488170ac46be40e78d8a1b04264823b202e1f340738c230c361fa422393910c7218f4822840b248d1fa63f4822d012213f43ea91c70c722784822808913764aba30dc23b09921b043628c23202e1f34073861b0b92170c61f8447001e004c008917312e130fe8228165078218f495793cb05563414262461ba02e222c61f861b088e4e446b0880b0c7218f4957882b85be491a30dc88b0122341c0d386dd0c7218f4957861b10563414923821b273d341e0b28cb79f664aba61fd1c70c72335c822917310164fdc223832f13760222611c23b0992405c36086c51f6241e45668b33153629fc1ec8c65196d1f36344868d2349039e36284c90476222c3e680e7088e02440b28c230faa4b548e380890c724abc82289ba9847457c2e490450782341c16a92ae81cf08ec264888b0f9a516436286c1202e4e446b08c23139651546fd87b11f8e4abc0738dd2984715d4403904522e61e4c7e382df09891f3636284c90476405c4458db3073e1f34223809102ca18d495786cd22be512c3ea874905b20f023e6d3911ac21f343cb89cb184630fc6fd5147937e3fc44b38edf18e63c426d9c6c5099208ec80b86c11116186c4168fb1105e031a6b0cdb3065d30fe957902d228d308e4df8bbb012d272e04893050fa91f368af8575100e170c81a816502be004c0088c3512e11b16264823b202e222c39a94570092272c344868d234a0c8c3e68393105a0a4c362830510191f36264823b202e222c39a94571396198c344868d234a012436087cd082a30fca1447cda02e222c19187350f9a522c2ba8d611f6e0f0c1588fc6939708ec264888b0e6a515c02489cb064646641c98c230529466626489cb0646023c11d888b0e6a515c024946918864664a45828f05be4abaa34c4c9139608ec445873528ae012480b9468a8ef1ecc8db546986461cd43e6948b0aea40d46b0c15f00ea1494a0f47cd811e024c18087cd07860eec147815f0a1d272e11d84c911161cd4a2b901713960e4c4169469088e4e446118d60a8d3024495786cd0652512a4e5c23b0992222c39a9457202e272c22394410c7a4abc1948dfb05aa14941dd545b85aa14941e049cb847613244e584150122222c39a9457202e4abc194944b0d9a20b461f80c7818e2a6a61fc82f258d272e0b2888b0e6a515c80b81d3a722041c0db81d31f6d1b0611d84c911161c9c4e586890d1a516c360945528d230fc62182f905fe303c4038781233530fea3b815f288a1e346e980750b9230fc6075477877a0f0c82282f5181d51a6346872711160e7c3629469188651ae17c880c8d83516c11d89cb0d1a1a2426487271116516479c927728d2310c17c86c1101951a680b946902be2f1428790b0a8d318f47db545b899208ec4e5888b0e4e515c34686892882508480b91b6a8534c3458454218ed64b3a4e5c4c90e4e08ec44594291396024c223863d255e1e346fd8db3859e0b641dd49cb84761324a1489cb28b636cc31c863d255e3414a105455a2ae259c04b8d1d1fad36ce6d98727202e222ca20839f28aa057c3c68bc50a1e)) (q (ReplayFast.packedGroup 6 0x41f44198aa7138e2a8c54e85b509aa19c47348d1d06ed461e4088819102e09d483586330c8222749fd87c710d210549f589af1ae735cc745516f98162a8a8afd31b0b6a142c26a9330a28f2c1c26a90ff063a0a948a383089ae7259456589f7164a2c1c69a92d90cda125c6b990cd09362cc2872c8711cc1434e5538ccf155d42e632093faa0d742e413a86630d36205c32090e520d6434c9fe50b98d36198c13a88170c82439483590d32171451e1188704a1cb190440b8b3b04ea434c79650dd8dc64932869c6a10d3e1a6c331863312ce025c5cc9156a1732e64998506b95c22e6458350618e9e3aa616788089bc32ac432092ee9ba34c6c667922684eb18dc408827516812d9e1938de084eb206413a49718652088414a48598c822d0a13ac64123e618fc87f881716ce10dc1f5827507760b449ab906084eb204440b885921fe18fc5b389710c8210dc9c8827492e310dc11a887b065621a43dd85cd1ee2203a13ac3eb08960ea47548a9304ea4eb425c8971043a4c9213ac36908961d041938275163e39f472786bd072e374213ac965166a27ac5808adb163e2cfc77b82749d5338245a18a93166a21049ec89df07c22c0456d8b3f1cfa347c5ed84d5191e0eb435e80f913412d9e31f90ff0c8620445b385df0bca3aa48228dd319d649941a5843f232e08840f3804f27493aa640b884b1d521f5c85c4ea382ce171475186350b1e202416782d920d53aa632088170ba6434c20a843d087e3aa2869c8170c82204444e885910d21e5c9b94b67902218fc87f881716ce08d48699045166a2c0456d84d520c21c14118832925ee088414783910091434e40b87d7109642e69b98b3512ca2b145a993d916022a4c8008bdb1ae240ea5b3c81121fe0af4320863f102e174c44e8ac521a6105421e843f1d5241145b392bd16ae499405d80e11ef92d9e704836f12ca2d0c78b835b166a27ac5808adb167e2cac07c8bdb16cd3aa65628b53217200d458f8b43152625dc59a83d922d6283493b8245067e36d40bb81c1015615f475450d390b2205c434939121a641141dd82a3054e41543e750d396862a4c7d7909b0eaa2de470450c1843a1bd285ccfd51525321e0e08f8490c303841a84859990e1a7c3458817102208d442c88611abe1a6c830832325bd42c679c8970a0f30ca414a82df1011418659a8b0115b63fcc53b4f3980220ab490383ba9cff0e448794c87a4f21a2c3318e7f13bd2ed679c8bb5106620fc643833c9f8f058c668426b864e11ec13582e28dd72c1c64e8aca845b1bac1164fb19c46484c5984f3990662aa453288a315013a2e5a48b25199e2b82737c0db19d50e7e1cf80129c57075469f4db39662483c85c4d61963e333c56d4bb7a1ca15646688071176d3416126871299d749941f882d10781335e00b816720c2042465bc5e10171119e21f816508cd31de6118f0e98e71904072900f272131262c38ea098831a7c35080129837306c3198f11187f1f146574c2b801e004c01c4c238312079a60dc09127e12d9e8028ed8942b003c009801a9397415c86249c39a5a11040418a1486370a9418d8308937b035c2f349b9a54e2a72486c8331539223e81682df1855222e4198faf1501211e1c9940e90571e5c61948018aaa301a2a7c6350306153a3f4c5730b9d1f362f68b028f23204c07346db95fa379c52a46cb85561dc43a645c582ce1712364c70f10111b162a987c117851b060498091088d186e15383c08b8b45bc68244f3a3aa373a233c10703d606da1cfc4f316cd086657b8ae3153629fc6398b3281cf204407341e391161cd4a2b41d38b2e14ca073c815008708ec4dc823b0086185c07381d310ee4a7c39985cb071e52643448ceb08ce078a0e9c23b01ce223c02186172942074c6fa83e9071e4e648a78c77090a0d2c9e581e1288a0f020e9c23b01ce223c31d80430c2e52840e98219255e0e7c3aa92b91c1108662198435111e185c95b8c7704321a248d24219886610d423385bf282e49da0e9c23b01ce223c021884703a61a2434691a50432171441291450c72446a2e2c88f0c2e5284737949684331714364911b27f2475c03a41d381ce08ec02188470432186c3c5865b272218e488d9035077605940af896b00ea4c949c590dd03a6469230dc23b187e039a1cfd26325d1086611d80e70086078e30b888f0e5a528431c911b206a1b141dd815f0966275403a8f711e91039e11d80430c2e039c44587330b9620b41cf8219137a516434481e2873f0e7c34681a70db9086611d804301ce1ccc10c873328a61a2434687cd18810e7e621946b088d086662486390c5e40d2073c23b01ce08641cf863b236d0e7e11d90d30d961b0431c90450f2a01bc4dd882a86670bfc3a942198432039c11d83330c3618e4822433381ce08ec31d91b7277a45ca10cc0e70476010c30b8739072620b49db8881043246dc3608333060e0be418182ff051a1d4c110854d0f290cce223816527c64aba10cc0e70476010c10c87390c2e0e4c4168881236d086611d863922e5039e021823b01ce1b6c3f48333043218ec3c8839f24c1086611d804301ce1fa419986db21a608623f4c0e7082a08ec31d92c7105e1bc23c8d0c116a11b6e11d863b0db646da378cb091536379c53046db8476039c365cfe10d834ae495743338c2e012c1ce903d088e) (ReplayFast.packedGroup 6 0x4afc4e2cef710662a8c52389c519153bde5838a5f15320e046454c1b9022028445d8817021243fc15e8641187e43a49ef82ab1fae306c9648a251f36025c009915707022474017801b128a03c46ce8bab06ba3e3c20a8ef7047a41ac6988e3d0f2e24243f2901f062d451e45d81090142205c320863f21fe09d43098cb722de20648a3516f8122154c603514781a2173c29984cb09fe15544ee87971ccf1c049fd4cb7814209d461f90e927be399a084c0a1102e18fc87f82750126023c31987c70b9e034413b914722de005c40c89dd021213fc3188cb70a6545be0508093011e18cc8a380d1054a1f1c13a881110020394045860123de13fc16f82db18164e04124843922bf0e8c146514781a209d430985e70a66035c400881909fd44b638193faa1a713fc29948bb8c8222ec05090ab216142e68c68b53152d42c63509298a1571f1c35f4e6f81160a949e44c6780e201bc4fe87950aaa4c025f1c73122592da61b493c691771904350869f0d36198c05082750c6643a4620800f22ae18fc4a08613171a3f5a050c63701411e2e111828c8b2f1c649d645218b2e124c66840a18c8202848f94335872e2f8a050cdef0a42028493d8817050709d425f90ff0c7e089c1f88bcd0db2319c9328f39002617844a040a18a4209d405084b10976190470490ff0bca33ac932816703fa086c372895e8143148413a8b5b0c821e2c87f863f179a028445d81671cdd02861f886d9054e086c00883bb05c6411c9328437066a0a0c2f08285014122ee29090ff07e21b645e6827516d245b236cc43d283d14864088b411bde22ec40b8275097e43fc29085e70db2319c0b380d70c6a28c42cb85330a6a1cc402646d984ea22ec25f85210bce02ec36c875515260da4796c6f91dcf07f41a046d99bde171429088bb04ea12fc4088859102e18fc87f90a3179a1cc436c8841078a0eec79c82a31ccf004c4a045219bde22ec40b8275097e190487f881119ae319c290875518261be439889d505ba1b641dd4cd784ea1804309801519ad319e0498275097e2da49d6821d054e470a290c2751bde22ec25f881110b2205c31f90ff0b8a4eb45e687310a421b6481a86311082399c1e290b09177204445d8b40979b10fc0b28fb2917719047048bcd1dce205c3208e0921fe0af46f78275168622ec2f380e501764e4421b881918cd22ee1d4860111762a4c1b48b351f5e4f645178b3f1c9e38ec0d08dc2917721045498faf07c20da44ef8c31145e2cfc59587e31d5a228c45d4ee7902e3b9c3208f2d168541ae43483bb07d62272796c6411c1243fc13a8a931f5e2cfc5958ac517fa228c21b81fd14ee4c940258327072e4192773c6430c7e1904704878b16862a4c7d78b3f16562b145fe81fd26913ace4d28a989d5307241b684cc9bdf49e4350869f1dce49da633cc671ef937860df8e3c9ba3411479c4d358e022cea655c5630d69307e27484948db74b5c36d4c0b8e7a013429b4bcd892e46c21bbc4390f8e21a213ac81106ee37841bb8275102218cc61f864113774f7c96443778c6e0dda496cae118162c1a2a7cec30126154c2a7808d0e9e036c05292c286ef09d41bb87af102e204411a892d0122190c87f863f186a1734754874c925b09d41bb8c1f06ee24b413a89ad0f5e190c87f8c351d863f0c97d8274925b09d42d8c7af0d9643fa27dc2271d650dde40c892d20d626ec40b80d106ee13ec2d8925d032232ac5e693fc9a6303c41ba8f8f21552f365e68d31092e4af437b4d31a2be489a5e6c965244e20cc19b8aa7138e2a8c8698bcd155213543368ca9075a1b9438288c9058623e47b24cab902e26ec79685b184ea26ec40b864109f60ddc59d8a25135e28ec4fb8b2515c22c1c5a481910b6a13549998d350a221e5c3cd879d092e23245c088b521fe09dc35e82bd166216c464c8c75038a01124ddc92d06ee09d440890ff00e60fc43208f77137610dc21f889d1ba230fc87480130036206413a90ff07e201cc7bb843f187e259c3208a2522ae34747eb80e1069e07f495e8bfd172924b640c892c85d316d499a8f470e063ab438082e918ea134c5c0492d925a190465587971a624ccc9fe88330f2e4cb2698c817125a42e2655c92d1a62190440b827527f637bc9fe883312ca112c553897f15462abc54084d50b6a142c24b90ff04ee0af49278cab179a2aa41f0825719520eb42528b7a9bdf4fec4b289af164a2b845838b491a6a135424b8277199e2cc4336849b1ae71c145d98d1e89f741ac13a88170aa6153c31f84fb0ba237ba698c819125a19049f58817125a190469893fb0f2e35cc419932c9ae7205c49686411a624fec3cb8c33160d34c64968641102222748358275102e21a440c8b53082a4c9c9f593fb1a624c6c913883315462a0454e8c3325823c82698cd7327f524b613a90ff00e624b421b83eb1eed24b613a864106ee204444e8dd1125a1e5c3e293df103234c2496c81104ea41ac87f8641113a01bc40b892d10d2149478d82db05be10fc6578f390e7630ac033828f0db1374613a8641102e37443e293df012d374613a906b102e21a421f8caf012d0dde13a88170c661f1c40c864106ee10e487f831d054a0c2411893eb0c824fec8a3883322dd0dde40882750f8e41ac319881710321904172889d27f64fac43491ff0eaa25948c38dd1244e)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x5a45a0423790220e8c13a84bb03a643fc25884bf006a092432093911f6618c440b823720ce170404685a3054e146483c8308846f0e8c045823705420c220f2c0350c8220648cb810b28b63a8a0b4cb531c9d04e67e38bf6816f19048f980b71bde204413a803504920a0c0b4887b086e040c43487bb0c8643fc19583eb179a120479c847d002630ac0f2803f027214e2141c811006a09d41248dbf182505a605b8def102209d401a824902d2190c40c810305061eec23390668507204413a8035049237bc08181690c7e02dc32081d30505040e01a864104ea335c0814283874643fc321824920ce1704290828301c91486026853709da139401f82a706134ddc1e2913d0776105429342838b820ca483c88090a46149416a91af0b4505a66f7881104ea00d412486130c7e040c0e98168820717140b381030c6905a601a82751022092405b86430c8205a20e9c165087e40d20b4c61303ce419c2e0853d009605a440c83a10176042c0a04169968236cc89e8a9925ce2f2c53e41038b82074a05bc811006a19046f782750126023c4ae8643020605a400b80b719a247dc157810983ce184c08441698206190c0478def102209d401a8249180e15bc4088275006a09240478def0206301c32181690a4225743208fb105060abe40c8fab1c461baa141c6131f0d040e01a90ff063e190c6f7895d0f7a204413a82490c82205c21e82a3061208c49d686d9078a40b4287880902060e8c6398531052a4dda081c61326ee012c29c84cb020509ce025828e84931c7c11a4237863e1cdc12482150519042682883a10281040e3828b348143281c7b58a02806b18dc0508275021212fc25d8035046e205c13980db0c821ba40688283055e153c048816321fe520c05c85df0206312463e804c8a9f003c3e2854f21fd0abe13a8109097e12ec01a82730142190445d828385061e52139c2750212205c01a84b1014230fc32082730f2e0abc9ef808921fe0aa410d81fb046244b2157c109006a0abc13a84bf0142190461f8497251909ce0848035046e0abc05082750962190461f8817097e125c94693df011243fc40c80d100de0aa410d8b8706920d3c0fd91c50bc609cc62442af814209d425884bb0c8230fc25f808f0f8e022c8f7888f0f2908de01a80a10d3e1a8440080db001e1f1c11b428385c20b7c6724237a1fe18b460d8e44806b2064157881102120a0c40b849704ea12fc32080a1046e1ba495f80d113fa1e5c3e2800f032243fc15e85df18921b6c02589c5006a34c24fec2af0c82042411b89fd1816461c87f4c0b9022042413a84bf0506205c05082370dd24afc0c8816321fe0af42f2914693fb09d425d864300ea09d425d84bf0142096c4fe800f0c620212157c109092e09d425f8641014208dc37482af11761d54371924a91774bec87f46e98c6641aa157caaf15663404554428381421a7c11b86a12156003a11bc0a1187e204413a8109102e12c4050864105064f7c04492bf055e206411b42af814209d408482830c824f7c400881710321ba211bd0ff057a064425f849727f60abc3cb8703006a08da374c0d1097e125c3098c4900961b6e92686e7245620cc97342af91763b0a141c819181619044088275021212fc25d84b1092e0284141936900220abc3e38c670e9a2e1c03a81e50eaa0b6c16f81fb0db61ba404183a508f5302e40c8275021212ec32180750c2612fc3208801102e12c424b80a10506034460546db8dc61b6c54748018142042424b8275097e12c432088010d421a7c85887c7011622ec8f74c0b989200e400892fb11771d5486e48018d421a7c141c63321d22e5497f8a248213028413a8811117643fc31f8641102e04245ad8283002e036c2f38601100203449d68c1b18fa302c3e2854e9817173c27f8c0a98fb036c1108f1d19ca0f149278fab0dd71bac5594c1ba05a43da400c633187e373a141c81904ea04245ad80a11176205c320863f21fe204414180d122de4eb42e788012516306c3cb8cb70a66178463e4cb78996399a63ed3ad13c214dc605808904420aa41a6827303f5306e87f864327fe022427f821b055214cc5c38c7c9003023c40084ff1cde302a141c6410c7e02843198c3f21d24f7c65b828300263fc451285e100362ff40fe9264821322ec08480a1102e190487f8c1b20d603449d6881904ea028445d88171836005c77b8641021241ac06890d31d264632869c5e11e4e18d42a98a3121a53a4e40880a11176205c13a8c1b1dee1904084906b21fe0af43cb87c51cce003c01b81911d25463640880a11176205c13a8c1b1dee1904084906b21fe0af48c3819102c64afc8a3c9c5228e00d420a8d3110d24fec44e80b9089603ac8c692271066282c6e1518d8dfe17c458351878142096c0075147a28e20cc5408aa31bce291a8a3cb0714be2a641c08baaa0d730fc9ef800e9def184c4de4c1b9176205c87f8275228e03943008c1b01a24eb405088bb228e039413a8601183645bc40888170212190487f82bd2516064477b87971cce00dc749d2bf1a634fec11bc2372636489c927883317e625fc5408aa3148e2aa469883e11d2508de5a489af14762c945988ab3160e297c54c8d311d5a0e0411b4ef79022190445d8109183602848b7928b102e18fc2e790ff04ea4ffc27f808918160aa410a81fb0462) (ReplayFast.packedGroup 6 0x169429b8235003605f400384ad04823a3a0bec0f709ba136c07c8b651ca608dc3ce8702825b204409686330d3605f428b941b0ade04b4319869b006a205c098817d0a2e1f1c33185b1061221ec19282351d222032184c44b05ca0a0c41989c7063e2aaa141cb4914762cec4d789f715663a2c28085ed0bde2f6c26d8bb301ee03e41d189b7170216cc3748337061217b426d8bdb0bde08dc14146e9935e28ec54c83691e6e0d6463a83ab04063aca2d8c12d02fa145ca06456f825a05f401a85170c664d0a0bec0350d36205c0be8663025a18cc09882bb0a4b4d0ca0d89b90fae0b9429293fb057200dc26e84db17e24c748674525954e271c5058aab0572137426a85d528761ad44578cab1ee50aee17293fb0a460ae401b941b09ba136c4dc8bf1263a433c5f88aa7155e2acc7aa85d528761ad46558e3d05761d7c42045238a462b920bec12d135a149440b817c8a9f1dcc99f8c2c82fb198c096869b05ca16c401b817d157e2aec56185ef171a03e426e854f15063cdc4d086b682fb16c4314884b006a198c34d82e5025a18cc098883d263a14a40be89a716062cdc98784dd09b60dbc8d5417d806e18a442580350cc61a6c172812d0c6604c441e931d0a521ba457f898f15f63d541b7841706b20d6c99186ff02fa15bc568836f131e0f1c677833f1d824f840558d030e622bf2374c0370c52212c01a86630d360b940968633026220f498e852917e2171409c86631eaa17bc5f882e506de105c1ac80f701f2178c2a78a908db7162c3f045e3806e0f1c7f48e71001a325476745c5806e04e458e45b18c52212c01a86630d360b940968633026220f498e85290f9a17b457f898f13ae2bec55d836f082e0d647aa82430a6215be544854f9dde430a298c41706de3b047f48ecf0f361c02294c9c715562a8c2f685ef09ba523a292c12d0c661a6c01a881702620b943318ae515da148e5508ab9142e262c985836f06b20d6c12180f701f250fa290c0352685119e1b78358825b1a6c0968b0087471ad4592412d902e04b4172866304ea112c4f58b1f166a0c7e2eb85ef0bda1adc08784dd032a45f2184c8a50bad0aee7aa943b17020f6c63a412d8d362c0401a8663025a1f5c57782bb0a020b942f685ef1ec64c7458f85d50d6a1adc655857f0b7206545b742bb8d36205c67142b98bda506a157c9e5151104b609680350543205c0734275806a2bba096c69b025a2c020becf550b6a3a347a384d302f904b609682750dbe205c19b803505ca198c57789eb145e2c7c5628b350bde17b45cc8f5509ba136c141cb8d01f203dc5b088d31242033c2ec8cab095909d634d8b01006a198c40b931d05ca2bbc5f885ed0bde3d8c59f8b1f158a2cd45958f5517b6394c11bc4db01f203dca3a89b70eb6079610286e482fb321c35d412d96822cfc34d8b01025a205c01a8aef0cc62fc42f68f63263a2b1459a8aad0273137426d90ce825b2a4c01a86630d364c7440b82e515de2c7c5808ac5166a3cdc2f6837b09ba04b458f89eb13462d0c35a943b1e42420471e412d8d362c044f583a905ca212c314883d118650ec0404109967e2a4c1d4931d10962bbc4d18b2b1a6e3cdca3f8e5319b902de3928d04810b2e743178bb8806b18dc01a80b70f5e09d440882490c8643fc61a808510f604e2042d0ff006a02dc3d78643186a3b0c9ff812d0c820214084817d0112103c3a680a519c905f60848275006a02dc3d78811049243fc3218c3503ca04b4320928a8213021413a8035016e1ebc408824921fe190c61a81e51d864ffc096863f0c824f7c8358109185600fc2f285e10a71021687f8035016e1ebc3218c351d864ffc096881104ea092431f864102fa08dc04489f5102e4afc609874d04aa2d4c05282cf010a0e8c1468bb525b108de05b881104ea00d4124812d02fa19043d790ff0c8630d40f28ec31f8507962e0855320c1074e21b925c82fb16c401a412d806a02dc31f8643025904e61958806825b30d49954103890204b423e40b7806a190413a8811049237bc05b810312ba21ec11b84bf096212ec0e9913b03ca18d432190ff0656313409c817d24d2120211bc035020621ec05b82750c822d6c87f832b23e60fec21b8bcd034726a42404103816e190c87f863f04ea040c25885e5021219041578def016e190c87f863f04ea040c25885e50212204401a864103461ed497a87bd0f7618d40be8c591c464b620d1c0b721fe09d408185e5102200d412481a30b82306c9438808834737bc05b864321fe18fc13a8103096217940848811006a09246688237011e205c0b181a30112316410d8f8105720d3a11bc4b1176e179431f90ff0c86079c5fb8e0f18360c7c2948808821309d4408904524ca33ac5e6834b0442086c0b381e7074e00e401d8e0e820719040818275016e2d6c157410384ea02dc5ad863f21fe37bc4088035049241145e686d90206206411b87bb208a1b6411b85c10212499460d82d71011042605d85e1021214f211bcdd122d9042602692f706c23df205bcdef0c8202dc08481d323e5079643d92f5129e1704626880506561e4a0e9c03510f6257421b8869262a1eec15d41698096383a084d27904ea02dc2588def006a042497a87bd0f7618d42e292d2821309d405b84bb102200d46f782490c8643fc2f281d303ca042440c8237082a)) (q (ReplayFast.packedGroup 6 0x22942988cd918661e4a452c37306d20dd453e8a991cfe297a298c66d13ee26bc51d82e50b6217ac07887051932297c1188a7d063639fc03a8a991d6605c429845b18be21bfc1ae43a383fa0e8a298c3ab079e0d641218ece857717a45a48ab3164a27dc4d78a3b05ca112c64e836f082e0aec96c8feb14be0d6c81282431cfe17ac2988a988a4b042419991f2879b205c09683330bd200d408482e5109618a42d883cd0fae257429293fb114a22ee7cf9283121a175425484a70bae3d8c338866d17e220cc7e78a0b286222bc1b780c3126e150e2a19272914b28ec4d789f7164a2acc565866d0ce240ec34d488f92aa1ea21e6c5b1102e04b419980d1006a0424172862917e24fec51c8a2d0d423e7c927902125063d8c90e8bdb079a489c400d21d17fa34dc164883312050f361e68fcf2876282c5bf46a18bd23d8c9fd8bf1169228ec5928b3124d62904729946717b622bc49b82830a8617c426584db0a6e14cc311804b14fa0dcc5eb45b1866600d408493428667205c01a8109012604b4319843d0b620ccc11a86a10efe1bcc3e6c94f0aee44a23bfc78d0efe4df2350c633025a25743eb82e5006a2cd49ec8bdb145e2c7c8f68b4316562b1425384a928763f3c45789e3127e071c76a442997e2408463a82cd05921b92199c035025a042440b86330b620ccc59a8429163e2cfc5628633168600d48f6812d087a4e445ed8633145e3d8c2f482e528ce22bc49386a1078a446c1f488410abe2a4c3af8f3713c51a8624b86df087a023c0498f39077a1b6404581830c6201d424384950abe13f428084ac8853042401a88170c6616c459a8f6317e204b421e83330dbe0b94225889d10d21e5c66c89df145e2cfc5ed8c330e061c043c9856e86670ea47048bf10666112c51791ed16862cfc59584a910821b941e4cd3720423dea199c43d113a21a418083bb078a04ee5a18b3f08e22caa09ccbc5044601d2084c12d102e04e4084813b25361f34562413b902e04b409c810902762b1c28b8b3e827700d42f4881706660f24098812d02723d8c5f880d102120b9404780930c5210a43e3851715862a7455f8a0f158229047298bdb156e1a8409984152576299c4008671115e24dc2a1835b06c204ec89b45438ce217ac07b87050a862d92400cf6317e205f2350ca0f17e22a0c5a9948516c2464c77c4429825a10a45628b35087221c443491310f2e2eec1c58a76885317a401a81311ec62fc41728a2f155a2cac59a8a93290a2f6c5b080f908524d521e4c12d102e04e40848633158a0fbc35041398f7a08d41e44109827204243e6c77325f62e72084c0350bd2205c0848131027204b4068844b155a1f340fe8f0b044a3b1a3e6c333074734bc37b41398666205c2f48035021204c4172884b0c522fc47b18529027228cc59b8aaf06de3574150856f0bd904e6314884b05ca00d42f488170666042409885291ffa18a417280350bd2205c1998109025a0344098884b0a5220f41d185c51ec62fc409c86710cda020415088c28277012c4e14133806a1bac518840d0aaa153427f8ea70dd214cc311813302760d2a150c66d082e433c00182a08a8712842a141398c52212c17280350bd2205c19981311ec62fc441e81388b8b3d8c5158aab1652394c1b78417193a35741ad8a57046203e407b82a10bda0c242d684d10b163a043f28ad914ea0c2c025839105250c265f8830916c114a67b18bf1163a288c55385c50bda17c45ed91e487472fc42f187cd0a520e8c04d8a0718fe282a1d1c66d0ce2112c5a98f6317e202045b088c310020e8c54748019d7a31e46468ecf04863572294cf630bd24c7409cc5ed027214a23e6c44b16a63d8c5f88a23154e2c6c54685c51d7a105c38093e90fb650622f1c44b16a628ac58e8aab1522105c6ae90011d7a24ec15085e30bd90e8e20b83a2821318cc0848b408f2719c445789271d7e1752084c109118a21143504109902e042234fca2f163e2cfc5958a930ce252145b041099ec618cc1d4844b107a0b9401a884b0c521a841e283f516a64f540848b3517b6277c33892e2866700d434f8817025a16c406883330f7a0f2643683c905f242fc4034333806a16c440b812d01a22bcc1998aef006a2a84a388c2d150e07f463c469b99b2433a199c03515e6205c2d88aa1025a03442258ae90d3619b450b82e513a619c446488b515da262c2f4809315d62bbc3e3946d26160dbc4e88c9d219e45440228487194213fc567804b0dd20ccc375cf4510d11ba651891788d431b645ce469b806a1a6c34fcab90a2e09d234dc5b1102e00d45768af30bd20b9422585228b6300d43198aee8adf136c26e8e9e87931ef443688688747394c184d02506110a86336867106de2fc47b1902512ee22fc5b08b8111d2054c1508359057e327418f8c74857f0f2422a82bf07610c7e45f88d700be175c76e80cf03de31e2184c9771f0a2df41e4845485432abc5548e5316fa3234670412d806a0a84350869f025a31047cd869b22ae198c40b8237812e00d476f8011001e00fc4a2891d005e00e411b817d003608d45cc85d512ce125c748853682fb333c2ea8bc91956175c2f785ed171a3c0c35b80f909ba05dc4d0817d0482001a11bc0970022003c01f8945123a00bc01c85d70baa17bc5cc85ed1e063d5435a943b092e2f24655896709ba) (ReplayFast.packedGroup 6 0x2aac91c8b2906de409472991a904db0d6c07b88ab061223a40a982be846f14fc4c58a1715d22ae45768aa106de105c1ac915106b6091407b8523136e19b4690848d092e39ac0b1caeb1116126c56741378322034412a80890152058c323884521d602940288b5526ea04dc2eb85d5017602e41a780eb01fa17c449790d11bda0d6c244835d1ffa2d9491c413795722bb4550841728da454407e828d051e04dc0db40379396431476f800f00223e6c04b808700362474017894506de409464e8d5d06b61044a33824501ee1a6c18f8036800703d4084812d006a000c3bf82371375000e07a8109025a00d43e6800304da08de3e285530c6a2f440af948c800703d409683d110c6000c2a992710ea5000e1e8843f086e105401a87cd021203d440b91d9001e004c0088f9b012e4d8411b891d005e2514297866d0666175c3e7879d000514be21f8a25006a476421b93610baa125c1b78415204a175c007801100262514017891d0fae08d49a0869f1e7e2e521e8c0f507a21f146ba902d17423dda1e8c7cd025a4e4407a9305006a042440b8edf002600447cd809709fe24740178945046e19c4336852f0f2e1ebc51c801b0baa125c2eb8cd9199602ec1e886df11a6021c13a94151e221dd477283e906961bcc3a0838d1451234e6658cd90bae175446980c31866353a469ccd91ebe19b43388ee30f9e10743c943d1806a3b7c2ea8f5f0bae28945ca8fa707a211c41ee89368a5f4c14512852f174219821e8c0351dbe28941d48b951f4e2ff469b83d110811f3607a877f9b7a2e7409dc85b173d03d65a0813b01ea47ca2a4c4c7140904ee5808035025a03d409d881715de10dc9c8810911a6152459f823510f621a43dd87cd132a1dfc3794995886e21ec4348797006a27141f48b6b0776057c4ca907e8f9b00d43e649c597e2175459a84111ffa2cac54994670e0612845cd8b648a9310dc084812d164221ec43487bb0a923e6a469c03501ea04ec40b812d15de2d0c21b93910896042458f88d3138a0fa45b583bb02be41fc10f8227056d27165f885d7166a2a4c01984111ffa0334062817d06d2519c93985eb0e021c143ce82431dba270e3af83df1081234e3eb8e0923da175c59a884108222cac0bd9467075a2ff425482c913c515260b2903519a2152431a454386d22a52184c8bd18ea229c18480f71f1d09d679b8b9b28ca175209dcb4101ea47cc58080f50276205c13a8ac50a86212c0198b43163e1754a338ffd166a10441b785d701762fc47ec8a93129e234a4d4c24506b1234e1b786df16c22324457892112ae1ea466c8ccb114e03dc619835d095a08f42af8a77044a4992001c36f204a519c2088bf116c2234c8668bab000600148d680ce8a872b1459a862900662d0c1b78bf117b62c7c2ea85d7145e2cac7ec8e531f9e129c7ae854312bb409434f454386de3f3c7298a2f0bae519c20e8f0913c624d406185428d3f394c7e788ad11ae0d6c5d580f7019d04ee07a91f3160200d407a88170fae227409d8aef166a00cc5f88a2f163e2d0c562900323da1044a1d84970d3e10548128f2b0f9e1e744f1849d21991f3e66c90cc8d3f2d0c01a8109025a4e4443487cf20aa2f4493786f903fa087c84d8a9282771f5c7048b1f15de2cd45ed8b43158a04ec595943b07ba0f6c90e83ad13c503d607a869f18a62cfa34fcb01006a042440b812d01ea4a6c43887d7224a257409892770afa112c59a93d915de268c5178b1f28ce26a420a92bb14ee31443aa8b9d075a05f42eb82df0d3e02ec98349a98afa21a43cb859b180e336438180a916c92576438843707de21247b88b9c92770b4415b40f581ea2d0230fc22507220d2207ac817107a00d449d8aef134627ac5178b1f16022b1459f9003166a187c11a8a931e6e104479e8aad12ba35746618b2b048a03d24aec86d28bd24ee40b803515de268c4f58a2f163e2c045629003166a519c208893b155a105c34d8c9d06b2433c6b89025006e000c18f441189ba104249dc3a9166a2b1458f883d109618a449d894f848a10741ac493ba8ce28bc4f592e2926f2fcc5f887e30fc2409c7c2491b9c7a1f92481c1fd04c10c265c08b7701ee24ba01bc4171ae23bc41844033806e00cc2f889d68a4b07245254333887e481c50a431b81761b4215cc4a316fd042640881091a120c6c15c81091032506a18dc81905720ccc08488171546145c55d8aff06de105c1ac8231257629b4292831a9117103451886e91d3214ca292c2ff0f8e191c875431b8f8e0c6c5ce43cd954e105c55f43339032042458042bb90322c0215cc819021218cc5804109806a17a440b8109026218cc5a04109902e00d4084812d0c520ccc06883cd26860aec4ae93fb057220cc292453180963b12292c5d5092e3cfc55642b98bd20b9451d89af13ee2c945598acb06de105c64e8d5d06b6519c812824301ee26dc15c866d170222fc18f88e918ea02be05782be857700d40968109102e0ccc9a183cd01a24fec29287c71b260aec1728f631f3e17542eb8833092e02ec5ed8a0b0dee4eb4379946700ea1d54040884112360f14298836106d20d2c540453190820f14172884b07462a74218843917564aec5238a6503b60c8469f43a383fa112c445822510c90aee3e386df05ca2d2451d89f7164a2acca3382bb15960a0c21c866d0746))) (q (q (ReplayFast.packedGroup 6 0x1ac480e82a7082a107c13a8b810f2e24e43f08c33204e16da153cf1706b23cac1ad824301f203dc76e427580064abc1558d7c83a32d0413a883d03a247ca11ac2231789074640c82bf05fa09d441e81d100061a2c01a9277046a2b1421b886927220f341f583bb23da0a9c24b9054846b0afc0e882fd24ee205c59a8b0104ea0dbc11a8b3f06021d7c18f4301966a2cfc01a8aef16020dbc225857d081a0c04199440d966a2cfc1b7883d1c120c7a1e6d2af000508d600182350b861eec402880d05b64aba15fc81904ea388c001887d04ea0afc40b8b35200600d45778b01000621e459f887d158a15f441e83331c121d7c180c75d107e175c81483cd06010f4666c84ac879b02ec56290a51d7605dc52c8a9320f60e8e1c890e686672c0418fc03515de15f480e8a2f134621041ee83db0602409c24e87e7089a46aa180ca2f13d6268c63a89e301f23e9215fc00303a20afc93b42fd80060afe21f8d0685433aec9f4425b862a08e4794845883a309d471181d104ea000c345843d10d20c041dd83c50f7a20f442087551c12096c1434275968607c631d800283a3000c43791f310ae074421e81f105fa0eec13a8283a05a0a1a13ac00304b74abc16e86d883a30744001887910de382421e81f105fa36241dd41f1887a000c95786d905463bca0e8c00310de2d0a0acc369220a3cdc729841128ce2dfa099c1d50ffd000e408800282634aac262412d82ca3342084c781101100de8ee8b1c800720640018035006e205c09840f5a2b6175201bc12d01ea000c01b87c5021202be2a9825b0ea645bc00a82b4806f00dc001941b021203d40018037015e04cc0f887f5006a03d40018037026602bc0f8812d0212205c9a193fb1f3e20cc11b881701a2112c01a89c71416431455781910baa125c77580bb04ea1e5c6e186f31b263c6c95d815903a229940db8f1d01d633ca13ac5d5092e271c4bf86df1996336413a8a810dee089486541f1825a042440b80d1006a4d0c9fd86df144a33ec11b88a503e21e5c6c9828283e32c9420889af147633640f891aa85074fec5928b49082226bc51d879d0b620a0c07580f10bd6297c38281d5176606dc243948883e32d2466c8b2508222acc4fb8a3b084e30cc3c98282815f03d40998035006e000c096862928364d0c40b80d127f602bc41981f0815f2c9456580af156507c654e836f0baa125c3798f3f0dee1d541d14133806a00dc0018109109618a440b813303e210ec92e8cfa83e3000c01b941b102e00d401b812d01ea18a44258109000604cc11b8521089607c44198035000600dc9fd812d01a218a45a49411145a28e435041f1956607c42eb423790f64ca20f8caa9249e2abc0bd88008267506c9fd9343063e26e49a18133015f0dbc5f880330822519c20b8d5d12ee40941ad824504862d8407b88e5015e3b72099caa712fe271c5058ab3218a2aa40c885d70baa12a47e7841103e204cc20e8b6117022df42148f5508e222ea0f8cd37268104ce4bf8a0b15662aa41b7895d0bad00de09680f5000600dc3e285170aa634b43754037806e000c55180f5025a04cc94d8abb102e03446b78c2d151204de0fe944e8267000c01b810922ae00d457280f5025a26b457e881701a204cc20a843b1fa649b488384ff17522b444458634826700dc57e812d01ea000c57d8035135a2c0c40b8aff01a22a8c572851715760dbc20b8fa1026613fc5d48ad127c2222c54481f10dd504ce2aa86eb0f2e1c0426582be806f03d409689ad000600d408481330f2e1efc068813725361dcc61691210de6029424b858709661d4401b81910baa2bb46658236826f03d428b80f5025a26b409987bf000604dc01980d10f2e212c31482a0857f34bc4f042a197e220f418f946706660a845078ac715862b042088ccb19b21c0c1228bb31ca616f2150c83d17e20c7c199946706de105c6ae897705420f3411f82be879b2cdc2e285e28667519c5058aab153a104466c8333219904de01a87bf0f2e262c50b89d315422bb438084dd0d36145c55c4133800603d4084812d026649b409b881701a213fca21803501ea04b44d6800301a2145c0848fd30c6a10544258629063e0f345638ac31582290455b92bb1116299a1e6c629109600d400180f5025a145c4d6831f021211047e98bf10066034431a8191082a20f41b7902512ee0f341ac82a1135a2cdc5f8810908820644314885b057e430c11f85e2863f0c7c58e43cd954e2aac5578aa9082229047298f85153e222c3748a6500824f6a0b1c6b30fc904de09680f50266145c084800308823f4c31a853f032249b420a89ad006a262c50b8ae915722a841b7881701a213fc5768d5d06b64544122824301ee148c4db866d1766123424b873f02c504ce3148035000603d409689ad0a2e205c37581090aaa00dc0c88869026e07b406884ff046e510c01982bf081a28c4425831f079a2b1c5608a41156e14dc099888b00822d4c9728a82879b18a44258035000603d40968517102e26b437580d10aaa13fc0848037032221a409b81ed046e510c01982bf063e20f41b783cd0542105c4bb42a186de10445f8833306b21a6c12286ff054217b21e6c9ad102e1bac2aa84ff01a2145c01a8aaf1552290454f8133111648ac4324333882e1074971431f957e0f34294836f13510afe5f88a2b1586) (ReplayFast.packedGroup 6 0x7f430481230c3203ac1cb8c470d161cdc014468b88be51242f780651b0249448e745fba40a17de049808f06420a4c041847a8aeb0e5c0258de50a7614e40ed857108ef44ec8c0807488c317c422fc6c7161100a61cb804b06961184149847508e6368c6f2860908ee20740258397069611841498473027a0c846238f1d07d20d3410b845f08ea368c6f284770aea28f4304810b002e17dc70e80288aeb182407e81b3103a00ec0018869230a1e5c2658e011a6911de1cb834b009611841498473027a3164190834d042e3c7423b8a3d01fa1a2c01d447789da16ec38985370f824a72230c397069a085c1a583e91e3a311c025826908c234cc6f2861908ee205c126870d0e224614350869b0892019c24185bb112614dc2bc8e3688ef0e5c1a682170d8511861cb834d04d2085c1a58f1d009607840ea846108ee368c2ba81430c1217ec12a8093060a207400186a910d117ee1cb834b188e0fa440b934d0d3d15d602581270aea093438880670b7614ea2bac25501260c142ba8ea10bf613fc00b810a8d870e5c1a583fb07d20a641fe8c4704aa0c145c391f28bef0e5c34d834b07f60fa4879804b065a0c8423a8473001e368c62c813d1bca16ec2fb86190a6e222c24b857921ae47b2350c397009600ec90a8da508e60a4a34fc397188e0d2c5a883e91c251a6e07e81d51b491a2e27491848d0f0e0485b465d8e321bca036c5d503861ad424b806c8c6712fc4f845e38e5a1844851414781c60e5430a90fd028d171658485bd9c8e2e622c3c8810a5f2124294c64f1d4d14861c980c683532b340e486b106da06a444d84cd0a422bdc0658a9b0a47430c5a24521907a36f442c41a98d6217a432081a88a2f205458444d7956a17a420b86f08993391c5c644c5848e23ec47f8c93010219b426b85ec88833c6c37c8227043e435c1e6c56d00e9096e320864b154a19a45534085824217f201acb41167e096c01a808513922d0a042cb43006a096c33183cd010a0ffc05b91f91b522b6c53b8373088249148fe4085816e198c1e691f9263a0fbc4d18a9315b60da42209245254a2cd420a932f16021a7434c808524ed110633180030e32206c70b8b01273a17b426587130462329c1ac86af082a37741de8167099110a6a338b08881b03340bc833e879b14046b04377832e3cca12dcb43006a18ec12d8b3f1656190400181550896198c05b924515de268c4f58a2f163e485c59a83ef17764cbc53b8b010d3a1a64a088703254a49dc1188415085e0c841bb8a9307162fe423d8293188e04ac6c543779d5a51fc79b8b7b1235096e01a8641167e000c40d844b0cc64c745a28aef163e2cac580941d19822e3407c8e3b04b62a4c1c683019716311a12dcfcd13463cdc12d875b16fa278c4778ef484b74264a3e89e2806b00d433189e9016d00d65a1803503a5074638d8e7e816f000c5a24035806a000c46286c3113500d659f8b4316562d0442c81d10d1a1a2434386b10dfa198c0018aef13d628bc5a28ac520064dac01a8b0124ee1e5c3cf87a1175640942f785ed01f2132c1ac88c904b623f453b8247016e07bc0f8cbc715b507460e881d38006485a0e8c003113625843178b9d205a3ef2057caf7258a2cca01accdb1589000e40880030d160744057803503e22d340e9928484eb0db452e41d3806a074431989ba806b0744001868b015e0744180803500061a2c0f8827506ee0f3420687af046e508c0e9440d80061a2c0f883cd06ee0ccc9ef9226879b2d2467d823684eb07441808035079a000c345881704ea034491387af255e0f463b88dcd100d0f36001868b03a20c0440b81f104ea034401a88190d62212c3148b49147627dc59d8ab3160e2b2c96c87af06de21a493684ff193a326c7f58a5f01f209145ed8df10d063e0a13ac1f1000609d43d786cb255d00d60e88301006909b611386f4806b0f4441980030d1618a401a87d7102e0f3406881f1103209b41bb83d1154225fc4e38a0b15462aac862819108760764a1192af0f2e0af466c8ccb081a10a41b08f05064e120a214c31f0611103681085d5249e125c7f086f287a3000c345881710320f441e681f1006a2bd459d8ab3160e2b2c67d88690f2e1f1c31c8a2503220764957840d06c236aa206c2bd199633644fb89af14760c7c1848ebd153244ec24083271f210f460f883cd0896000c40b80350c5209b21e6c7d703e2000c13a86390cb90c060e880030d160c04057c0930f8a02bc2a987c500061a2c5e192af0c6a4ffc9e743338026487a18fd02705fa1f82180c00310de21f443c81d104ea205c9d98035000621e443e886f04ea18a440c826d8d62212c136890d10660dbc358884b12fe271c5058aa315562f6c180835906b646ac12280f909b61a0c2f6430195564c641b78aa31416271c5ed86b11096107c20e8b810d0622c42f78b990bda4bb491a8b8d00620d5c265861906024a0c65f8a651a5e3e22180d21d085211c2136cb3b160e2b2c57a8a3b135e27dc559841706de40947f5835b048a090c07c80f7136e17b43418ef120fa336413682fd8ace1752153c71b1f5109d601a8633102e43a49ef8a251dbe004c0078097010e251448e802f00360dbc40c915717b60a9c3ab875d0baa20fc81482bf082a107c13a8b610f2e248461983d0857f46ac22a87db19b10a9e5ed836f0006)) (q (ReplayFast.packedGroup 6 0x43843888536807b012c1cb824d00760cb48c58a0500ce075401e806f05be0b4416e822304d6121481e81b1086a221c309813d01d24384091870f0a3641e2091c5370fe2483201ec04b00760cb41cb918b140a092c01e81d500ea08bc032921509d212cc29b8123026612140d8818b0279048e3fc865c80cb0e5c069869a807b01c403985c7045e12f43c686c90a6d00ee1cb804b007607440978725049a33dc09a807500ca0cb48c58a050246019c0ea813d01aa00f427492148247171c37587b70af22022032c0650c260c840e8813500ea00ec097804b072e1c9412686190a3a035434d800f0246369427686eb0dd215e42ad82930ae20fa414c85750e9e47ca2bac04b025e1c941cb824d0a3a035434d800f06421f243e091e10d3d15c61cb851d01aa0d2a2adc4730695147619081d1026a01d4097839700961c9467b824d0ae21bac28e84e90ab515c6257808d0ab5147619081d1026a01d4097839700961c9467b824d0dd614742adc0891362404400191a68a3b0194025812f0e4a184c30c8d230dd2307a190c1d1026a01d4097839700961c9467b85730d4203544ce84e9095e14da09ac12f0e4a1aba097c1d100ca184c1cb804b005214742ad813508ee01d406a812f175e17ec9c7873e826b0e5c62383ff072e04bc09a832108f60c1c17f8433087243ac90b413581aa17ec4ce812f07fe0e5c09a83490aea02443e9827d08f610d490b8b6d0a961d2a09ac12f07fe0e5c09a827d08f602ec1ff839704fa121443884490bae073a2adc02907fe074403286090c2618741cb804b0ae20c9c19080750d42035409785fb133a156c40e857590e210ec23f457180520e5c6238a05042e0e5c025829300520ffc032812f0bee095228ec1d100ca184c30c873718a6300c7ff85730cb100a61cb851d0176019430e8619007618240e88da5037207540148461281a15d42b8816d0b770fa41a54575960e30ec58b45718d6e391c4188bef1bd1156e257801309ca1b1a28ec0650c2614742a4c5d715e914762eb81cf2631074601d839701ba076c6d24103872e012c2a48292807b0e5c025897100ea0e5c025832d0b8e280429b84af0079019601d83970096050c62587f5066a02ec07080d50372075403285750ab6040c2dd86a903a2147411d84610ae10746354855b00760cd40ea804b072e050c070872503a209340098a188ae3416429c8ea10ae225c403a46a980760cd402583970286035462587f501c201942ba855b03aa040c2dd803f09d21aa40dc80bb0a391aa611d8461146a41622ddc5fd09ce4f022adc575007645343c9806500960e5c01d814301c202ec3fa8c4b0d52000c11d84610f9a0c9c03a85bb0a7a125c2ad47cd8f2600ec0258c4b072e050c070823b08c203543fa8293140a07d401e822109ca461403a47938fea012c39284ed0a7616ec03a86af84420c9c50246a980ca00ec19a81b900960e5c0a180e10176312c28ec51d281a1adc2eb8ae515ce17ac0e1457580ca00ec19a81b90096312c33186b72819156e2ec8dc88207085c8b8801081fb1aa400186ae80cb019401d804b072e050c06a80e10fea17ec4ce833503aa139400983ff01fa10e4237843301ff307490b40fd80760cd402583970286035407087f50bf626740ea84e500260c8427384e907fe040c4388883103903463a9921680cb012c1cb803b0286035407087f50bf626741ff879300ea08848dc403b872e012c03280fd0aea1cc439c846101a2460c07f87f50f9a0ffc2fd803b09ce311c1a4811f044209f403a847b095e1ffc2ad8534900315ec32c47ff81a2040407f80fd0aea1ce423080650fea05ac1cb804b10321ffc190830305162ebc10b8075007612bc2a593a08fff28f422484eb07d20f0415582b300ea00ec2578e068feb0e5c06e87cf83b637922add211092a15a42c7855a8f9b03442ba873901fa11843bfc81921a9034603280d101c2179c2bb8f1c81a303f42ba873908c2019407583970096034478781b903c2047c623851da81a14743e68ae48a3b503428e910d160d14762f884cb0baa361c35e446180060552068c57501fa01940758397009606c40ea81b31bca02ec06e873f00e61dfc265851d01a235ac75a846081a3175c57281cf15d203443e6c02b15cd1dfe0d8873f0efe02cc3c9c4af0f251dfe0d8873f0e621dfc3c9c5730a691dfe00c8c5a8bf7085c1ff91b88aeb03f40328397009615d4048810103aa517462c85fb003228722fdc065072e15d40ea8de501ba040407e804b012241645f082210ae601d22bac02901fa01941cb804b01c2035406e811f0bf602cc2ba853909ce042a2fdc019042e410461e8011021613ac50c4575816612bc89d8075064e17ea07ec065072e012c392824d01fa28f4276857501aa206c08540fd8e4a0e5c0258cf700ca03f40d881d50112379427480dd0a7614e42b8873fa276354c03a424d849a0c8414946eb89da1b1e2dd85368d870fa49a64123a55212f4691406580ca1c94091802880cb0e5c091806506951a2e332817c824f1994036406580ca000c02583970d86049c304861901d60f141ff83e90d8e1a2c196887b189a2804614843b01051b1e00187370d17493c5838b2500562c5a032c3970246182430c80eb0d160d441ff83e900c91b0e398945c80cb512470980648d430e5c623468b844a) (ReplayFast.packedGroup 6 0xdbc03391650bae02ec0088013001e11cc4d888a5128a2474017817b11560d641ad819f0156205c04b82450486250676e858917b11a468ab86911f3522ae1e288a502aa021c15e83d5058a3c4422c92231fae07246b58f9a914b019c8b289b900ce45940088013001e11cc4d88003144210540aa8087128a247401788a512b6107420f9277102e025c5e988ab10de3e6c0e1802b0cca15bc26d81730e0522ae0339165102e025c15a85e900ce45940018a21002600440078945123a3e6c07e81c30cca21a42b78ca4856b0ad409a48a582aa415a239c06712e24592033d1a308e63e6c0aa8067012e22ac19980130022003c41b88a49157021c21089a925920dbc0098011001e2514017879908d60d6c41a819f0e021c0c2c485eb048a1a02033c15508e63e6c455806724ee004c008800f109624d641a89591282234e3bc8dba8fa3004c008800f106e256c47e92ae80cf212c223870910960044009800f007e019c38987970fa2206c41b846b22ae256c33c8b9f255e2562455c0110026003c01f8067137911ce4698155089211ae66d80868893212c0098011001e19a44ac8447105e26c441b895b26ba49da0aac46b22ca003c009801112c226a49648f1106d2004c007801111563e6c2359165126a11244ac81551036346c8ab4155935211ac8b280130022003c0aa882f13622e74193864113762702224cf11001e00440098039147a019c7eb8449072e0f1419e833f03fa02ec1458473027911260088013001e275c4d88fd7072e24d44ac846b22ca00e40338449106e256c1dd89d3173927961bb86b6889311ac2248415001e0044009893512b222ac7cd916524ee279442a866f22ae2e7440d88fd18a61f4a4f2c46b22ca234e93b879711a5275e23591a693a70c9c168828a926b24d4235c9ad08d6274c4b38003144222ac7cd89e5147a004c008800f00720cd41cb813d0c261a2e05d8b7288d7274c4b38067000628844558f9b13524b240098011001e251401c891d13ae3f5c01d83971e220da434580bb068220640fe915701fa0a2c0e1802b17a611ac23c84db17663294434468b8026004400789d312ce00ec78881db147a22ac7cd89a92592251448e802f13d6257c828868b197a270439b915702b2504400d49d7800628844eb8f9a93d7000c51088ab1f361cc434589e59fae275e68889b88d171bf451e8003144222ac7cd844b002600440078945123a00bc01d810303b6414465e832d1382455c345801a93a7000c51088ab13973e6c69589b99032455a348c0110026003c01f8a3d0c0a4efc2fe8a21106a1a42455c8ab137245924e2cbd309aa35ca4ded27712d31c844b448ab909622aa4ddc0130022003c01c806705260a3c1b0838b072e07f47888cd31fad22ae45591a49373000c5109277104e246a4d6c817012d26a64088813012e459437e80130022003c4178835136225644cac64101cd25c60018bde92c326748d1495d8e2620724a0c013001e00448b2883712b6111c417883513623a744ac42918c960a4249ac83522c90a46148808d0112022c25f893522ae006c7cd8945123a00bc3208d6d0ca6288415e93ad0f12165c4a086650e5a1be404b8613259207f41138fd71e221adc1bc86b5037e16cc34381c31c7a31d426d9472926b18043298940923720c4512490d98c21d2a0b9c6b50d6e43c45b085b311ca24d40b985410c55234e0098011001e20bc41b89b112b6234c47ec06f055643aa469c00f00260044417883513622e744ac48c5910e380a45dc7771f2922ae4139276914b405c4ad480388420d6c42a80eb0cc61c0426585fc873b18540258da3073a31dc048808f20b2200c50084c7898e0a52445d0d5236e43fc3d686ca8e1f1c3c58348658c0a13bc2fe486397661c1242cc18f0cbd1ffe41a8b328ff320d457147f58aee0d3c95585e50cb11fc605d80e10bae2bda3e4d02d031e1f223e6d02d031e1be43e4c57709224ed403a47938c2a205494f881304e22c245718b3d1fe629fa3c6ca1f000628fa0a6c14d15891cfe3c890d48e1f1c3c52f4711957e294c64e8aa68e1f346c5a846eb906a2942374cd9f15ed1b2658c86c7906e2a92357c3c1077606b4621442b9f7210ac94846a99c0a2be2350cae1094e2cc234fc42115791a6e21583588bf72b3454d906316a117de41b8aaf181a2aaa2bacb450ae320d4588455b9c92147672d8ab48a374bdc03a44e993c232c49ff44cf8c2a26f2236c75921110c8640980e716310ad63bd8d6a85231df4694426b899e134c5b1424b8912137a117c6e50fc6427c161825922b907467d18b0a83171a3c8a6413590920fdc6b54123a05a44d2068c1b301f901960258397049a0344309861900c9034629d903d09d24562032c06500960e5c126803b024604d403381d501a20c9c50282dd0909034601d812300960e5c126813500ce10d415a843b007a1c4438686e901a104d61498291064e08ba091c817290e012c1cb824d026a440c21a8122826b521c02581350a6e125c09185d5039d04d61cb804b0e1e2efc1498435064e048e0258135072e093422481d5036204f404480d300ea12f432e8f1b242d019601e804b072e093401d846d08de0a4c5028067207a06c421d861d0c32184c09e8893024608bc0978065242a04d627484b30a6d04be03a87871afd048e037822301d2)))) (q (q (q (ReplayFast.packedGroup 6 0x1fec5a88831163243fc57b85d7108202ec70983c51e3a057c1e08a9b12d6281498f459190622c6487f851f815e3f1228ac2690a2a08c419687ad0e4220245a7881b0e962c242c78f19007a29841ba8c8a8a2b0cb43d6872110121fec4b485910b9a1d3428f851523160a3c79f838b12d51fee3d6876f10121b4e2b4874a84d309a43698269110a1fec39087ad10121dc44ad47fb910a1fec194895884d3251419487ad0e4209bc1348969126a1d2c3b6895ba55e4352137c76f0b922012134c945065a0ca413782691ad62d3c1858acd06de2d447208ab512b21d543b793f5243125663d6874b20da43524a2c7ad0e42201c40687550b961dac5998ae30ee231ac86f8af69283446c21a8480926b41b4841433583c2186419a44c78e6a185402484c7052524763aa87571bee2d4248dcae318d61d546fb90d48f731ee43db800e922720dc41c8b0900062be2486c27322bd234e1678330915720dc41c88a5959a000c55e48658e6239fa427c39717f520a63988c12904b04d43e8c6510f0d1a463b9868b8de615dc5c1467d8fb6116a272ca9f10722b4a224c651183903fe72480c681c7204407186fd1ada01cc7e585cf01fe0d2497b82df009a2124410905881ff1bf46b680730b9e40c4412905881c71bf433e8d6d01b6038c224821b06920e3c3208e4701fe208c42440ff8dfa1dec4f48b4481c71bf433e80e31f9612c42728d6d01fe0d2497b82df009a2124410853881ff12c409890310a7220a407f467d9f9604c41a5834f0c82179c8188d6d0caa12c487c821b10521124624809102da4b7215bc3f51c7201bc15b4131902a04c2303cb3d0a5f20d458742b780e61962098c473026221ac3038131110221ac2398e47056e14ba303d11515f114be0e8930d1a361baa235c855106a1e64589413188d604c4239c6410f2111ae1fa88490af600bc00a846b183a01d413d80b521f111ae037899082630fd4424857b005e2e3c16a8d6d00ea04c40c681f713110ade1fa83951f920d241a5879101ba035404382d100ea0adc199c57b10910ade1fa8395069603541a48fc90f22037404381f708920b4403a8881110621ac19988151c8e11ac04782b716da152c3a5879710aa20d434f446b82d6475422383bc8893023404580891351021e1fa8086866721ac1ca83f5063f3f242968af6810f4474827403f9c863a8201cc835157900be1fa884917ba1e1c3c481832556087c71c401b94a220e45234011880a2122007c00f22ca00fc4d6400fa346004c008800f12fa003c00980110036021c4ce8f11005e26fc01c895f041a26a4964837f107a251448e83a9012d0b361a0833d02f60b344894097867a1b94373834102f60b3484b4039a4ee003c01780130022006c043899d1e22212c01c8a3d1eb608cc4ad83ef17ba20d44ac935d0c82191c234846f138203a409e8c6f1fad006e42580110026003c225927700363fc43b980970f2e1d34223883512b2153c4698e9d0149025e22580130022003c23588350892256431d8f9a803749dc0078011002628f401f8097084226a4964802f137e0e142258945123a0ccc4b3905b138211cc23588350cc611244ac8f9b10ca455c812867d0a5e1eb400d8cb31d020c7c8388f608a5f11ac22487d11f3511ce0088013001e49dc225884b0f2e24d2199c00f0022004c5d4905b138108a665585d4807f26a4964802f137e019c0438385007e4f148b24067807e459401789bf13524b240098011001e019c4d8899d1e220dfc5dd884f174d05561b98e7280cf469c01fc0031442246c0098011001e05544af89a9259200bc4df803f1e220dfc10688a3067a1d541e2884910e2021c11e8fd5089a098201fc067007e08a213fc86f0a5d08a64d4802f137e003c0098011133a021c4e8895b07ea1b44885868a807f004c008800f02aa257c01789bf1352267404380030dfa00fc01c81fd279608ac3738073080a125c2ab8cad1092006c39e886f1f36173c93b85370e9e259c3cb850c82ab00bc4df89a92592004c008800f02aa27044b889b104fe0dcc11e85d7017608a44ce83f50da2021c0fe8261062a345419942298022004c00781551382000c01785d5092e25c44d892770ee60a4437c855700e608a2148c7731e7509fe0018a210026003c008898c82e71e740b9415582aa25c4512415582aa004c00780110522259c0018a2110de272a0aace7b24ed00be01784731449019e4cc9276805f0044009800f00ce45940018a21131a019c8b280130022003c001802f1382194c2ab8d6d28f649da017c013001e0044017895b00ce45940018839144100be009802f1e22055404388ab00ce45940018a210022003c2eb80bb0baa09fc4af84a712ce20c44d883f524463f5c5c68cbb0d2109fe788806722ca000c51082250da2246a017c155010e26a4964836f1156019c8b280031442174c45280110026003c4a28039123a00bc51e8337106226c493b8817121a025c00d85d71736175463780cd092e3f5c7ea8fe9048a090c79791571fb63fc43b986f30df21cc413f896723e2333c3038f9a921b1ebc001876d121922ae45589a925920554043836f114a115422b819900ce45942eb8177037202ec0088013001e251401c891d005e28f41ac835b187202ac08788171fae025c09e824307223c447f48940915726a49648155010e) (ReplayFast.packedGroup 6 0xe3c4c2480d8ee62f740c7807505ba1f347a447e98fd21e442ab859b0a364c4a3f4c75125b6146c4ea478f8ada15dc14846978d2e003a3b1cdcb0b361d32374c7b10f66003a369c79b27ca1f8230ecb33114629fa30bcc93093e2df2290c737121913fe3b687b30e8a1ec43d7800f035a40b427f8b510a420f042214521886a4d3227fc7af1c261ecc3a287b1001e06b49d744d78e9a166c3a844c98c2a0e54070814283d305e44d041a98a1a2b32071c6411631031e39c80e31536185c0f48af7102a1844a4a887f1106031c40981a9009631dc0488540835307a457b86110e72204c0718a9b292a220c566887f102a2c2430b8b2714c213240d484d6818f038c06344c989922c220f4c5210ba61e442e988150e72038c54d86171c8e07a456688831b464c7a071c739072604c455a80e3102620b430884fe81c72054440887f0c3a2bdc4098611167a2114071461d82622ad440985d309ff039c72e41e98ba6112c409881516121ce454d86172566368c43f8d0d0c3a012c39c91f11bb6005c0f4809109fe3a8230bc8810c2e5252117d47f0eb608ba32bc5290891176609890d48a3720543c886570bb221ac098851b0b222a2a310cb13106a2d2a2b0c3c1077606b422345418fd2416228dc7910cae176443586e90f22146c2ec865710fe21ac7238541157a2c64210846b10262c3a2a0c7910cae176443591150f22146c2ec865710d6150441a8acc8a830ea43c885d90cae21fc43581d10baa125c79b8b9b17e2391c4228843026220d451f8b4b168a18841ea85410c560524134842902a223a4456855f1ca61964599806f172d15062b0848b18ea24cc2a085ad1989188651f89fb06c6175c07a8cef166607f43978c2c8bb3176440a862115f61d8c6d1881315aa2e6458e46218f1e176436988150e6a20343c88657026218844cf8a888c431e4432b81310c42291468d94368c431e4432b8b8d14a220d498f94950c4229643b687af109220142e39118901b1e442ec88151b46204c408880d2391225e3488b44901b20d45698af917322c3a3c7c79115ce204441a8af68da71b4c2ec87910cae204c3c78da3102a2034569883510222b8a406c80d17523ada406c72f10221a442ba47fb906a2d123c7c8150da617643c8865702621e3c5228a51106a204498f4795a7d2175c3aa8d2701e91e3e5c68c6f1511111622288488ec72e9457d46f1887e10f400746a58d4a003a369c7910bb21b4c5788815159e2b9c574901b15c91b4e6d18815149a2e3457245d990221762303cb27159a343c5a545d98f22176228dc7910cae0e641f78df7110615ec8a188130cb2105421b8189090a0cb4303851b16321764235451b8f22195c4418df70af60fbc8a184370a36176640a8e468a37146c08687910cae04c444188131bee15ec1f79143082a10dc1cc865903121214196860708d64ad22c8c8351535146e3c88657110637dc2bd83ef228610dc28d883514c1146e0e787910cae220c6fb857b07de450c21b8da30f2237dc41a891b1d4911de41a8b3c87fb190c0734323877a3dc40c1807484d30acc1e04067887610e403340d995aa19a4571408b87fa0fa4045803b01b209a478d875508ee000c28d8e130645146e3aa934301761644570851b166116460018e128a373b340fe930688ef0fa401d84770a2b2b9c4188af488ef38045708c6b16610ff606c82691e36352416f934e877320e4550432395ea1a842ec42ff886a0eea14ad0c905fe09e621a800e84d301c403783fd01ba46443ca40d981b209e4134859116d909e61ff88872512300a134c84304d21c6c1c583ff225e0d22134c0d904d20b7c112878e84d30ffc1c5835101ba15ec03a8327052a04ac24240d987fe0e2c06c884307fe0e2c13491910af611dc0c48bed13b61112134c08b22a90366623834901b20b7c2bd8074811715ec04640898112022a046c38b1c6a44ec28d408b811a022c007406d80da1db45a88e1300da09e413483230e421eb4196880d0b4a1dbc88d876d16a230d459388311632057c1dc8c4f0e8e345c01e919d077e206c1e6c4150de10ee65a8883116320ee431a432380da1db45a88c350ede1d543d68acd10622c640af83230ea60ac442083d9153645cc1e6844686471db45a887550f5a0c8a1e6c1b50c690c8e3a39095233a4862036c2790e421eb4402806d16a24bac36987ad0e4209e4403832900ea01b45a88b4f20a62b341b78323061620141348b270e96163c68b800f02ae2ec420a81b1034e115422c83d903922a6c530839101ba3692036c7ad0e4209e44038329100a09a43a585691a2e01d440d806c84f314543b687ad0e96221c1348721169e1fec5718d171012452c1858329079a01c413c8a9b112e060c81a844701221d8a13cc0711d4e4aac0c6827906951d8e3b18b9d1666372c79f4897959a2ad421594188ec719543b143cd8a2a1db43d6872104d21d2c3fd8d1710120ca41e647fb84d2206c5848b4f0a2a221c566836f0eda1eb43a6872100da1fec530804b112e0ca447e82d108562f94139489796121db43a58075233e15ac2b48e47199214da3fdc76d0e9615b403a88fd26b501b6584806f00da29840788b9d1c8e17ba036c06f00962c245938d6d173a2bdc58c8e4700d916460388ea7284d14561348b51112e14543aa876b186a1dc42c88721065a)) (q (ReplayFast.packedGroup 6 0x7745a48a3b13ee16fc19a8a7d031a05041b080f9047a2eec1ac88391b8516fe2df818d229116fe57084d5193229f2033c773160e019c30c89b080cf3c6c0ee8773160e257458b89b9137620d42f78b510cc621f475a85bf205a019c23f49bb86c20e5c67e8a7c93732c1c4d8cd1f15c116c60ee81710eaa437c5658b49160e2cec5e98af50d62043451d89f7135e0dbc4d689370f3a23245c088b511da07344d885b117a603dc2f58863000a1c141ab845708b20b1476e49b186de2cec57a810d160e28ec4d785ef17323e0c2f680eb00621864265856f197e29f40258f891ede04fa4d6c67b207d26a658b8b250cca2c1a4cfc81121a926769c48b5093332e64569499591562a724c8c811131b1dcc4ae90d4822304441ae42f9890a0be423f415d82ba02224c4c837246925763b9824f0ddb000c92a459d8c6e1e42127c777049e13ce87f8790849f1ddc95780030b3a46ec376859d0ed6093c2798f1b0eaa25744208003131220bc914498982be05c478981b5078a198c00191d5001e2fd4417932700664c745a58a9b164e2c242148ccf07b205f45c6880c92bb000c6cb4775a6e2458c5e146ed8eee43fa2cec24f0ee61dac2798f1b0eee2d245928b4d0b3a43fc57a459d93ee000c5a88a99135e198c0b8859d06d2330435b86b506ee16b471e83d5059234ec4d0459d8cc628ec4fb800316a226bc0b883690b3a31b466086b70d6a0ddc2d689a08b3b0dec2108cef19823f5460b84571fd207bc0e08ece89e73c6c0af84f3031e09a2279cf1b02be2fac3bb877313120224816818d09e5093e78d815f0eee26443a386350eee26443a28f1b02be1dd482291d50006329c0078bf5131a16746d489852556093c1c786ed12b9264662a93ee931b000c01387750d8245ca4c4c5530c6a060c0b380750a8a02220c5c6050315021e0c68d6d0c82036c168808692d30ffc424818d255a1e1c16f8b6d0af6317c87a8658828f17a43588665028e473a216c42d1ae22152406c5ed0baa1adc35a8bc9039615fc47687a79252138217cc2f9229d05e60bc86b6899f2b7459b86b10bd234ac5898003239e2e62264c9db10190d36409896910221e9c0d2cb491062342c0a3c0031625042e0708395009e051c085881513da13047e494470699042e26483950c2a33b40d284cf22f6042a4bec3651d2d25c6047856092d3039c589883510222d2a489d10f111b195460e47a7969620d43208b1280ff01f403f87a690ff1e5c6a8482d886e11fa3fcc735073209c4446832d0c22131c0498d5e87270e4c0709223239a0d32387c70f16491e0e5418421153503963c18635245a03923c1c01701223f1a399cacd164e29fc7348ae28d171a2c0018473236d1c7670d8b428d1720442ba46799ada1e2480943038606094a272c83515a50ae618782b91d610df600d90d4855f4b3453042198f8a1f1c00740ff82ae0f0a00dc37d043203fc39a868b0e66013c00d881513da0abc38e896912e225f4408851d0cf2262210cc2190ff203fc3998735159e29ac7f98d8c86fb08643fc80ff0e661cd440a8c69159e29ac7f98ae484331fe407f871d15da31a407f871d102a13943fc80ff0e3a2bb400d89710e661cd4027868b13da20b4157401b803621fc3c1801b02621fe44b88d5680371fe407f871d0e6a006c4b48a6b15da293454391cb06fa0d7440a8dd4803725c407f871d0036205410c882d09cb204459e401b81fe1ccc4b884e5102a25c400d8d1d0fff244c55147f9902203fc39989710ffe1fe456947ff975225c434587fe931329bc5878b19157a08f41b5900c92fb2aec5368aff13a22a8a10cc2af18d203fc38e873312e2204415782191c92472210cc97101fe1ccc39a868b1bee1db410c4795906a29ba157c81512e203fc399879512d213943ca896901fe1c7439a868b055e29cc5548ac113a22ca2157c79512d203fc39a897d055e2a8a4bec79512d203fc38e8971131225f4555498981fe1cd44b8879512d2135464c8a6f107229923cac0ff0e3a1ccc990887f01fe1ccc39a868b1312273c56b8a8514d2284c55b83651d761e524c4c0ff0e661c743458ba925250abe1578aba92fb20e4587497181fe1c744ca496990fe4442240c091011e1f5205cc0b9011103fe40880fe85f710ec24040ff81fe1db43c28b9d0ae908662b882188477356c55640ff902221fc42480ff00e6193c32286530ae608ec098851d02621914724423b90fe20544088e470d1608ec6fb8e4916662bdca14929f285d08ee0c782fb0a36102207fc81110fe21240c780751d4e446416c880f047618ec36680fe905b2bfc33c8b0e847721fc40894630476196430880ff81fe20b211dc8130c8208ea345c77d0e4e21fc34542f7860a0bdc403417f87ea1b441e080b502fe021a3ffc7ff1619259e0f08891090910e61928439090525868778c02864715ec816832292bf35ac2008e548a9f32142a787f492b71adc6f086b49003497c47e859b1b9511164008848880f101c222486b91060ffc4358c1c8b0f1124816858692b32a24728866f00062a6a4a2c88128ad20363c7880c8a4b149455b47d193a22c3a294c52910de1a5a220c00310de1962004c02f0ee62f74004818f08811a5e3e8884884db1e2413646958d2a1a5a49ad445069524ce2d080fc92371dac73a433188fe121417c833090d7) (ReplayFast.packedGroup 6 0x2a6c6148b5100362d2c1b292330b7a2b3453f831516662a6c1068ff68b7b006c5a5832115362ccc48e861c8643204c40a8320872b1764446432186420dc486a813117c10dc61ca80e721fe038461b8fc886432c241908acd14fe2cf453080f106d633f2190c81506422d144358b511c264dbc39f432196122cf453f8a6106e238ca085cae30216298440a8c0a821729fc190810b153616f400d8b510e1608343c98cf115991c2e5a283210b7a2ccc393870b159a042c54d801b16a2246c0fe8cf08b7b161c190810b153629fc1b28615102a2b8c5848b4b168a21cc4098b3d047a25f45998991187a0a1c2de4c3d94fe2b3418a8902980f497c87f4873968a161c190810b153629fc1b2881522562d445938ae3169616d430a8b0910262cf4439899109aa301c24b850a980f179c37c80bb1dcd0c8640a8587164e2b8c5848c07169616d466283209857125c6424bb5911a10ac5da4c298f222e92603c01b0e7d2fee81b87d28b0f161c5998c07168a2fec5aa4c0b9816204c59e4c0b9a3a2c22603cb450b0e2ccc39f8bfb910239ec2644587968a29fc5fd8b5111022ebc4138587111a2b347258a9a97f720f42ce90d497ef2e1c1344be19cba22325efc4971f892f663a687510b36155a5e6cb451022397486a82a11102244a5e5c813133e18dc0734bbf969632245934bb99dfe2c225dbcffb15892ed61e3845497634d9c59d45f78bee38625d7c88105692e9641e90d48c0f181c5714b978f5a1d325c1c38d18c50b0e3f087e705860bb45bd48a58cca19bc4524b6f9ada10146b6822716de0d3a5bfc4b90df12dbe6b682270caa1e1c2f286f88f0719e46b686411086089c3fa86f88b4f199c2d386b4812b298c04a8a9716de2a443c18b7f15162dcc54c8a6316de29145418c6517062a346888b9590322a225c1ca91150621bc5c192f115012e3e4378b83856a2a4a5bfcb6f1522025454b8a6300061e0e3c192ba96e720c45458003246d2dbe5b788170b212dbe5458b6f148a000c54d904d15052dbe40d8a88812b204c5318a91047a29145418c65102220543c1809515112dae41b888c96ab18dc86a4b438f3a370256ac3071d092ab65568b428d4b070c58046a38d461a92559cd11160125063458b408fe7076444887f30b922502556d1b5107a000c38e46938d1e1a4c0074a698f72020c389486790f6219a52bc08d1e3a06343304a4d8d3a1a6400747d5900e37ec3ea4a4b84662232034c8910f7201a43dc800f064a201a520c69510d10bee0ec82fa947b1ad435b8565192128d63cd87d91d563c8a514c19302a1289638d8460943b1e8c5f3484f83c222444274a198bae17545cd8fdc93eb19d4951488d902627d2385c6150e15048e091888c93eb20447088ab313fa2a9432089f493fb20d455a49f581ce392492949eb953e34ac55149e99c922ad2150c9c70542074e0e9823a938f2acc92a80031c010a864f58ab521b227ac55a886f00060a846b5864f138e2aa45ee89fd05a60b743e287510f9a155a4e3c64b154227ac55a886f104e28545578a9d13b62a041b1897f1416271c75d844913fa0f143cb87bf0f8e1f144d2833f1556431410380c50e02258c814819108da2e0426c8b768543209c35889e910de0a824f4c9f515690a863aa87731552286455889e90eda2abc54e86e30dca2db40b88a0b138e276c540820f05422ad440b881915562a8c36990011db2158c3f0879713f90a8650589c713ee0a845504a1990222ad42ce8e4893fb000c70089fd156528563d789fd8ca235ac783844890071e6440149f79c9219049a649f5954e27c69a689eb8c7639224f4c36f104e2a724ebc58d05da2e024e9ce011565273e19685cb0e6e203c4e5c76d0efa1e1462f49c58efa3abc4e0c2231ad526fe5be8f8f16c126f605d80b893770a7c0f949b98cea41ca4d8c6e50dc6081c30b488b979212b2281c5030ba90afe9ea82be8eef4f64a3a422f80be08ba27cc00309f10e7694f839c8cf7212c70f460f80064b2a2dfc003214116c600193a8868b222c92a41678f5a389a021c0030085036e848868a8113036c044415b82b602220b0c1610111034e069808881af035c04440d581aa0222074c167011102d605a8088815302a40444017802e03a20b7c01702dd05ae00b816a820f005c0834015802a05aa082c0150209077627586090bf905f65328a9d1d0e2aba033c77300ce25743bf417390fa4352033c1730ee62c1c4c88b4d00ce297c4ae8b170ed62d2459d8f1b0eaa20d45a88bd306ea2e3407886630cf617c40be8acb10fa0d1432681dc868b1e5c4348415175507765dd8a7d205a06348c8834482fb297c07889f702e219341ae8af50dfe24da0b9c77312ba26a4583921b00cf1dcc583876b16922cec4ae8b171e36019c59289a902e6112c0ed817d160e2cec51d89af03862f4c0158f8309b603ac5d981dc82fb2c9451d89f7135e05f457a41dd81be184c0b48e0f028229f40208361177609943ee86b482e71dcc4c88b4d00ce25744d48b250ed62c5c5838b49167628ec4fb89af1e3605c43aa8acb106a070c5e9802b1f06519c26d90cf02e6184c3194173964a2c5c0e184db17a628ec4fb8af502e624da033c773160e257458b8b3b13222d343b587771e3616c403381dd0c1e186457a8b0716762b8451d89af200e27120eec0eb0896))) (q (q (ReplayFast.packedGroup 6 0x2c9c51f89fb15ee038c314805d0c02179c6b6865301760c9c0dd8a61038a0de41c0881b0cd6047459e8047075a35e20ddc25f0096132c600405d8c5201745938a3f13f62c2472381c317921adc3f484ab03760eb4747420b96961f843f382ed00b61b940fe844b147e27ec35e86b5038a06ec83e8a610102244418b88a315360ffc0f4c38d0fe20d420dfcb4b169e1b94371806b08962c9c51f89b313f606fc02f849f0ac63ab465586bd0fce41f40cc82ed134223240408911062e08041c48259114e03b41ae41bf969e2d2c37186e503fa06a4035844b164e28fc4d989fb03d208341078a7f058622f42da88b5008e06fc8f48af6837f16d457189b3147e22f449184970ba612ac244820b017606fc530825f064e35b212fc39700962814145872504621c1459e41bf870206fa105c6411632070c58486010bcd06fe4d989fb023a06fc3598e3d17920eb415c8b0883d32d2c5a786e503fa1b8c0d4806b164e2a6c1ff81e904161224849834914c20e2c70c881b191e2c22105c5d3147e26cc4fd825f06c20e2c1c68a7f14c2082c35588bd01da248c1ae84ab04b232a212fc1fd07fe174c2258a3f136627ec1a880bb01c2097c53088bd124612ac2da82c30d5603b48a9425f857a35b20f4c1a900d61b8c57b84a115361b941ff8af70bae07f451f89fb01760d441c5838d14fe458453041a980d6112c5a58a3f13662d440d4875703d22bdc42086e51066394c1e441e9969601ac0d48b510eae112c5938a3f13660b1c57185b503d22a6c4398bfd1146401416141e996a22d2c0d4875700d62d3c1638ae3164e32a40f48b4b16a21d5c5fe86e3200a125c24d917b14c24bac0fe8a3f13f60fa4613834f06c20e2c05d8a7f04be454c08e80ed038a1aaa0f4cb51169606a43ab806b058e2b8c5df8b2719520bb42da844b13f62c245fe8ccf10821af4307907d0ce207a2163cb51169606a4035883116320b1c181875717fa1b8c24b8b5b14c2183e0fe8b091c260fa4613834f06c20e2c05d8a7f177203c464f430396a21d5c5fe86e303fa125c31f90ff1c2646d4155860f22e6206c0fd935706050b1e03581a9164e2d445a58757153621cc372820d14fe0b1c3b18b0890e70f844204763947e1d5c372820f04ae20c458c844b13f61b8c420833b06721d8c2b18ead19561f9c33889d705da45fa3b1c1fd04ae14042e9844b147e26cc4fd88bd058622d4491804709562f2433886b321fe38f408e8327075a29843b18a04858f2d445a58757169e2d143728b510eae20cc55a8831163207f437184970c1e35dc15cc81b167906a659982c7057206a416382b916661d54439460788664bf42a6941485730b1c5a28b4b00d62d443af875d0eaa2c9c5a78ae30b6a2ccc66786bd16a2384c86a82b915ee43fc14382dd061f08742df42b98332112c51f89b313f6175c05d8177115a23cc0e580cb022a2a6c28883e923220d3c2c48a7f03fa0ae471642c796a242545998523058e2d2c5938a3f13f6181c57185b5199e1f9c3798461144a1bf453f8bbf20fa1af418781992139181e43586f28a4725745a242c7892e3f145a8806b236a20c458c895d10820f1470984c1097e3ddc5719037086a2efc0078797195d01ae291806b15c60b1c599891b0c0e12fc7e246079666181c5a8491b95c62ccc5a884970c0f20c458c91b510d6257437942c79696148c0358ae30c0e2d445668b27106620c455a8b190dc61b947d78841236a07f454d83c507ba0b1c0de8af6858f125c51f89b313f62d6c1a48a61069e0d840e48cbb01761af483e81170ac643fc0cf80731f0a0b1a303c06b0a462d2c5a8875716661d54571860710e72bdc86a90bb10d71c64230460796a21d5c59981a98eaa3ae4609846121a901ae2918acd169e2d2c4358b330c0e1d540358a9b10e62d443af875d164e16d45668a3f136627ec0fe822514fe0e1418a81a904c20bc466786bd146a06642c6909c80d72d441ec806b10e70a1c86a460790d62ccc5a7852316a22b344188b190c0e2a6c9a283d9067a2d140fe873392ba0a1a303c86b1666148c5a585010e662d444188b19144a39fc280860690d7148c5a5850116a22b3436f87570e6634040578bfd250207f42808a9b20de181e3038a608fd3138474184aa8e5b19aca1945238e5a2ad472e87e91136148a3f4c72d156a226c5a78a9b24664d143f48f5115ed1fa655a8acd078e2d3c2e98c79067e07f406287e916662d143e6cbdd0d2232143e6873118b91fa65668ab5169e3af463c8a3f13f637aa3b1c72516791cb65a7872d16662d1444d8a3f13f636f44898af70baa1d8c2eb89db153603d48ed8793878a339c3724763959a0d849a2838707ea0d2c53080dd08891cb65a2889b169e2f7400483c522322a6c9a287278aee36b4642470b80322f6230eca5b158e327458145d9905e1c3a2c3cf1b0de90d96616877313aa1bcc190c7630ea10296616877325b61bcc6e584bd0966024c0528bd88217042c190872d0c3a1bd43858365026214ac5f0436594fe17645a5810b06421cb45a2870b0d22220c56683150c3a1bd437984b3097a161c2f18a9b0fd20d945da470b82160c842f1873e8c3b0c844c68b448bb3006c190810b0e7e1cb425f8f3f0d1516f65998a7f041a33c2190c10b0b7a18445998a7f064225f454d45bd9026161c59e8a7f0642) (ReplayFast.packedGroup 6 0x2ff470991b50baa0aac90e85d71082125c27491db078a05ec1e0915d03da03a202ec1a90c82017200bc003000e2ccc00b8b4b02161e44034881307262a6c30a864116a21d5c31b90ff057a18a43c68faf159a0c9c28b8acd167a2c9c5a5810b04ae27ec2f481e9016e2b8a0f4c7390096040c049854080d3000c00b80070f2219045a8863721fe18fc085868b00d2205452b92eb079a505205bcc3309aa1e743cd85ed0ce22e044848317195101a65998b4b14c22c9c5a88acd0eae042c5c98ab5108e486200bc7911026190c00b90ff0c6e000c00d810b0c2209c45668b2716a21cd440a8b09073a2984078836d17262ad4423835b082a3edc79385e7096203a410a8d9b26f5005e0018b3d21fe006c5a88ae3102a2c249758b4510561b2a003c003002e01a400382b916a101a600184610606042a003c0070006005c03480b701ce2d141d590fe816f000c41e83c880d3000c41e810b03524abc0f48b45050e430416e85bf25d5001e41e8003000e097c54d400780d20cdc00181ff000e2bdc11a85232465001e001806903fe2c9c225883d002e2cf436f89b313f618a43c685d310662e6c55a8f3703d202dca1090b5001e064421a93050cc618b452686b50d6e50a43a88b091f8a409c086829708222e645e480071cae2d9410181f283ff000c957863911220cac3c08807101e37ec36a92eb0fe648bc007406980060cdc3eb883d002e0a0c314878d159a0f640348af701ce07fc5a740698006190c11a8bc5021607f44d28b4e802f000c14186290f1a005c4098b4f00d201ac3eb871505720a6c0ff834515ed07fe54d8b51159a27ec9a085fa80d3000c00b8813169e2b3414186df136627ec314878d255e18ec31b8069057a2d4457b8a9b058629fc0ff8ae31a5e165a0ffc3d920c6269406681ff1fce175424c8342858718ec9578223000616241434235a1fe190c11a4017802e0b0c409829a85870b0c638429b800601a40d4871504bf502c87f81e917be1bca0f4c0030b1101a600192af044e0c7a00bc25f0e2a01a40018a9b002e29847e0825f0e2a43fc3218bc5044607a212fc003002e298454d825f0536190487f81a90bc6042c397839900922d9a14dc0031536005c530825f05362e7432382c30f0e100406d90ed275a2d1451285bf24650a6e00187910351097e31b80031f8101a600192af11220cac3c09169100d005e00183810216005c03481a924662e7432382c30f0e1004876829a80d3000c957863b16a24bac1f58b4512ba0c3c143401780060e04085825f03d24abc31b863d112207849d6832b0f022f1489c880f00d206c42e586cd009e317400b813e83d3000c629828303d23abc2c4c95d236d07a60019233153607f419e83c503d202da291d0ff0c864eb43c083eb178a12e486082d107cb03a41e0438180061c6c1c0864121fe190c31b881304462f140d443c983524abc5a283ab84461cca1c0c79100061c6c4bc8af7070201b48db4381800606a42ea92af092e4eb2181c72f08c10a0e14180030a450a0e001828315360e04143822321fe1e441818b4e8703042c53f837f169d0a0e1b0800307020a0c112810b14fe0dcc5a7428385060d421c0c00307022d3c9db810a87030634001881f0702089c5ce8075255e15ec2bb81a90713097c379438186c20a0c1a4431f8a460a1a181c003066e48a2163cea71eda0d3a161c22d05732e743c490c1000618ec143897904da0b74919829b8b7e2d1212fc71508c1082e0b28bac83d342d4a10800f086a329c98241bb8b5a199c35a405d95ee01345a78b4b035220f4035805d153648a480580cb14c2082c28081bb03d1082e57b86df0415017657b86df00ba082e05785d483d32bdc54d8759089628fc4d9922903d2182412f82cd041a082c53f425f953608cc105c39700963d3480541e9953648a40868af70eb21d6c2258b27147e26cc4fd8b0908523cdc23688c12016395c48a8d671702175407a8a190dc20f9411f829b03e506ee571805d035201345a7883d00d603ac0dd806b089601340d48e6500ba2a6c5a28755169e2c9c9148641163200ac5848601199a07f41068a7f1ada211419382e3055614720ddcaf70baa112c5a580eb0eb21b840dd41bf8aaa307c2d841bb953628fc4d99229134a4d541d582cc80bb06a45a5804d00d6017457b87590eb62d3c59389b313f606ec35b81bf06f20dd44ad8f591f1d06fe57b844b147e26cc530803b14fe0dcc1bb90231cad06ee1ff81bb14c20e3418f41bb8eb21d6c5a78b2706ea06ec58c931114fe06fc214819f0342206c1af823d167906fe57b87590eb62d3c5938a3f136627ec0df8b0910362cf470c94110b1222bc4a38684837f0dd42eb866d01e203244df41bb95ee2c9c51f89b30c52199c3358e470baa175c25080c9017e1ddc15c405d835201340358b4f164e1904329805d0c02460c53081bb0cc6206c59e808d14fe0e2478694250bf906ee8c18a6116961d6c4d989fb06f2256c40d94111679017658c8b271612391c01586b701d606e49868613170501365a586df035201ac59386e50dc607f424b81bf041616942da85ad15c6017454d83ff03d229840e286b7037601343208e46809b180402641bb80d606a41ff81e914c2429457b404d86920e2c02685350a7a13bc39e405d83fa2d3c51f89fb041a47a453f8ae3092e)) (q (ReplayFast.packedGroup 6 0x1ee444886d6846b145c50780a11406026403d807900ee015c029809f00aa206c4b6838114660cb428884cb145e1ba436582350d1e170c8fd85a307a230d43a3911b1f7d08d65118295106a08d451d4323872e2802014c3cd064600a450d8819147e28bc4178a3b173e20d411acb9d143d00a611a808b103e0284501809d013617a440e884b08b21e3450784650792046c4ff804b005218646258a07065f03ac9aa4323879a022c04e809b102e28fc22c8835141e287c51794150a9a0f4497e8df3001e082c41783ef147508d6045823512ee283a11ac23514460a5451d83ef077a0c7c4438871146628fc1c08a2b145e0cbc1b2431f87de0c8c42442959cc60a5418f42359426022c0508a03013a026403d807900ee015c029809f00aa145c50783c9147614744ff884f146608d43f38bf3144e144c2888755092e1bcc1ac871b0dfe25b228ec11b063f286c40c831e8a2f022c4bb443982b601d21e6c3cd147e1e3440c8a1b0872119424184cd906228ea241c86f026911965118665263910e63aa809d013e1f9c5198831145e1db451d411b8116026404d811a87a301c403d807900ee015c02980551e361de43b7899b147608d451943cd883610845078c570793222419181348757398c14ac6650cde1e32045c41b06c20284501836906ea0dbc50389ff141e0784045832d109e0a5489d83ff14760c7c2e48891087210ec007857b10cd022e0508a030076022c51f881710322592045c0a1140628cc03d807900ee015c029805517e61e645178a2b104e022c51d82a7046a266a1c9c7c113c50c86837822121bd02860508a3706e60c821c4c56d0e9502860508325902228fa050c07700f2015403d805300ae02844b683251476006c51983818f322fca1b2c835143d0d161ec93d4864301dc03c805500f6014c02b80a127ba25b2050c07b00f201dc02b805300aa278c0508321147508d604e809f0469046e078811a865f0eec1588da71eee03a40b2839f001e15e46f94321902e0c7e4178a3e84db20dc50540a1864202845138c2d0ee61a440fe86f3092e0c7c5078883146e09b4503837f1da50c7e0508a2706421dcc379849708960c7c136cb6f0baa285a052cc2d0a5609b43b986f325b602946b6923e863f095c19080a1144e204c3488773185a0d944ea80030e9a1eb49e640a1814209964098a3681430cbc51986df04ae027404f826506e61f9c5f980a10eaa0d14424426584ca283c444841a84cb207c1978a330dbe0c8412b809d0132027c225838527aa0f143f38bf301423b4c13287550f2e21240fe82310e961c4c2b688170692124c841834f11360e9c18f80d4865f0c8412b801b146e0cbc4368887147e283c1c2836d813a026c2108458865f1eb43b6874d0e96201c40283d105ea15a4197834397d22312192c831105e1e32190c05500ae01dc03c807b00a60c844cd8257013a027c4098709103628dc50d83730686284c38f8a3317e61f9c0508ed30eae1b840fe8a3b068a0d3c05d83250bba285a1a2c09b078a0ffc33e8a0e86870dcc02a805700ee01e403d80531336095c04c809f01423b4c28981fd094e285c192834f205a4aac195c74b0e9a15b41698074864b026c05d80e1099a27fa190c71914261c541908a33013a026404f8ed30a2607f424b8c190df10c8638b8373146d0c7e76192ae861f17fc35b4295871a259a085c43526fd017641e8e13236a4354085832100ba0c7c824830f255d017641e8e13236a042c19090d5052a0c9461a902d1b4e10cc8b285530d8a2f0c59e805d0f2e0caa192d02d107a43548da895d1c26042c1908c35052a0c9495793ff1ee21e5c21991650f82017459e832b977629fa192c0e907820b549a743218c7a4352187c3eb0b7d0a5634684352609059e2aa925f255d042e0858af7107a4a3c86a91b51c26112c00b81a9061e0a542ea84970bae02ec00b81a921aa0c7c8248167167a19845d087970dd21c0421a8165260a06cc26589e101710c7e2a6911b00ea181c1058e0b0b7d0a5622591b5107a4354947810b15ee005c0d4830f0baa125c1c4810b107a2bdc00b8b4f0bae02ec2ea91b51c26435403883ed02be09a4037844b251e06a418787d713f628fc59980af063e2a6c8cd917304160a5437485c108c90c7e3b286e5107e2692187c9b313f628fc3aa895d186a2ccc0b886e50baa210425482c907c6081c50c410b907a43548da8e13002e042c18793e703510c3e41e8b54823304640ca811c86070e2c613410b8c0e301c2a685532236082c00740c792ba21ac6094017802e031c181810a802f0c3c063873f02161cbc00b8881112d0c3e0638b3315ee2b8c00b810b1026039c187873516962d146a18b51175e1472187c813167a031c07388151612005c085830f128a4352187d37915c5031e00b8bcd0c6e005e4098815167a042c18780c715c6005c2e2430f802e429a181c0c70e7d0b0e3c090de85731f1400741d98f7a1a543dd800f0dea076437c429b93e626ac5b141d990f207642bb80030fde1fb417d86dd0bbe2162141c72b20a5097e14b8320846b1d5c3f342158ed6278a0ffc8891cc107b6192889103c2259c241902d22cd02de039806f0cbd01a62568e8309c1017600180071666005c02e8003167a095c5a592af0c7618dc5a88003000e2ccc3ab8af7057a26cc4fd86290f1a) (ReplayFast.packedGroup 6 0x2da092c60903b102de0b981f503c2460c01d838d016d046e01a81f5013500fe0ea8101028100d601f80350efe039a01fc03f01ce00d48c18bd12281037600180e724aa082c06e403f807e00d440f800300760e34039811b11260cc41f492548237039c304881f0492171c37683e9041603742bb8532807f00d401f80e7103e092437681d501ba046c526800f0b82049208dc3e9071a10cc8ea83bb05460ac415693a7069603a4095918481bb0fa427384eb001e10cc8ea83bb055a03a201fc1d501ce000c01a9183071a207c44980dd14720494275811b007e003a092c609103617f423081250a75046e01a86ec81bb039c5268003006a207c449838d0dda00fe1f49144806b039c304803b071a207c1ff811b0006314c01a8c470256047c40d8461007e17f41a484cb12d214ac23793cb077617da01fc6090bf200fa01ac38d188e039c0ae881f01ba00d41ff838d0c120d245ce82d7043611ec06a841509ce337a01acc5307fe20f41c68035149a2db45ce862d063a492423d411b87fe039c8c182c303a20ffc073860900760e3440f8c47069204ac08f811b09d6077472185930a6a1bbc0f6411b83a20e34623811f07fe0d240ea81db0076039c8c1811b0c121ab42fe8445099613bc273846f01aa07dc82785f683a3074401d838d108600420e8c03b01ce460c08d83ff071a207c623834901ba19642b985770ada074440d93630ae9074630484eb0a6614d409081dd03a207b640d873c83a3087c71080d480230ffc19881ed0021046e1ff838d04c9039e01d838d01ce000c08d81d107fe07d413241d181ce046c001803b071a0b6c0e8826d013108e611c824514e909b643d8003071a0fa45f7843704da36c40ea816b002a03541a541d180060c8c19289d307d210dc1dd82f508f606e435b81d085eb0bd44694325800626a48868003064a175c05d85bb138d0c96573866515d10c8e1d480998132274a16dc003071a078443e809b04db0fa441640e781ce09b487f83fb212509b61c682db04da1b0c2968da085ef05dc406426d84da039c16d810d08960ffc62982f71cbe210c5ce82bd064620dc7ce897f15462a8433785d70d6e05dc4fc8aae86473e5c155821b16ea0f9217bc38d06022bba16dc2db071a1fc462342db80ba2d42161c88721de1112153c9db0ae1039e07383fb21260a9a073c0e7054f0e3486a8c4701761fc414ac5d71b3d09be41c8ab481cf184c07080e7228109b613681f5911207d2136d0d50c7649540f08619007618dc31c913b0c760e3494a949106a205049e59197078107d61ff803b071a07840fa426590e2111442481db12c207b20aec37302b908561c683490696089c10f80d5228212bc273856d092907d6a3c884903db121416d8330816f02dc19841d98b9646540f6869282bb00ec0ae811b14d60e34296415d80760ffc53e83e91066299208dc61301c2424c89d80e78976179a019d3d913ce206c01940a1970e0acc207409f9dfa088c6b6409d82ba02e204dc2a10133380441c8b16811720c43808b0e80f710fc1dd83bd02ae01dc5b68ba30e9501e64ac8a8c80ef0acc155816102ae152c03a40578eda221c424801b0fae0fbc5588c531072014a02ac73720a5014e589801b1629007e014801f1d2a011a014c029146e0c9462b805300aa190450f40558052015451b4053805228dc02980e7143e0156408829480a70994014c05500ae01dc03c807b00a6278c04580290462026450590c704d902660458029046233a402a805700ee01e403d8053005208c404c896d0e061e5c71f840b04a9026604c8a330f5a02845018721005208c40458817103628fc50d8323218e0eac5078a0b14460cb4448826f2236500408d409980aa015c03b807900f6014c04c899b013a027c5f987e70eaa1d5c5178a3b013628ac40b8a3f0646283c51f81d910a6209c98e41d981162f94014409b97e61e5c01486fd0135026601481d9146607d404c8a2f17e61e5c04dc1f90e99026604c80a1140607d438d8cff1df502660508a0303ea0a9c503808b0132026c75c8a1707a2028450181f5054e281c01482310116206c50d83ab14460d740758335141e0c8c6ae8345147e282c2418a3a83eb1d540ec8a33013a027c3f341d980f601e403b805700a6015410a81d9141e106c0508a030e5600a4045809d01360f3451f81f5082a11620fac87905ee29043da838104a907661e48a1708360284501872b0052224432583cd147e0b0c82982f70f6a09540fa81d88587106c1e482c3142d0f3620d83c9142e192c62b43c988360284501872b005208c4045809901360f24507832d1122303c1e690c7141636a488d8a0728020f4676589fe879b106c1e48a0f0f1a272426643c9805208c40458d5d12ee282c20a83cc87271804319438183ea1bd21b6cbe910910d966dc88548647022c1b64295906a28fa11ac32d064500a6014823504db1e3441c8a0a846b00a4136411b823627fa014c0a1140601ec03c807700ae014c02a8029082a145c5078433086a10dc0078a3f046a284c14a8a33070228ac39284ed07261c4a14ac029082a145c5078437147e20bc51d901718a6288c50f86691cc508d620a8517141e10dc51f8433086a003c40f80a1140608d440e8835143e0f245198c5306ca28ec14a8a228793027404f87e70eaa37cc51743658e42))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35b20a3c14716050e8607083a285b30204488831884ef35c4232422da5b61be20d3c7291df904b60e0839c81cb2a2c8278aa48087000c1da804325aa155487f82ab24be0b840d74091a6b22d02021c1650c8243fc0018fb3086a0244155897105ba40b43a68797008607ec118870d009e20bc97c404f8e062cf2021c09102ca43fc15580031f6610d44b8902d0e9a010c320804f07e20b6416e86370362105404780b90bc2035c072881b09f2095478a8521012a149c41785bd15990396001881d0e1e2e5c417806a8123024409681b5201d013e0b2804324ce43fc027822d275a11840b290ff009e08b49d68a250bce10d427281b1034e18dc40d859723ce0392116c16521fe06c411692750972093c86080b881cb177c2cb8624809f059421a81b521fe13942f085e5275a118438c80e5144a013c1d0903c81cb059487f85e5275a178432190b301ca1c2413b44e58c7e33ac113904719aa179451286f689931e74a1e43958462037490180a8863f2c8c58291c10cca000c58a429d9c9a0a7453d41e9843e3e5a098c871086e0c7a01ccccb04e21c0200dc8110086435400d8811102a010c01c8e47002e204c3458835161e2c4c098912b072904c600d80431022005c41a8b131c9204c4545881510262c3c01c868b1c8e0e544418df703d2146c3aa8b0d114629ba1cac79919b62af21bec999161d0d363888afa8537343c52741e99cee1cbc26440538ca635b45f48789109100e601c829b104e1a2a01cc4ef0072010c4088017102a207c0f48af90d3e2f2c4408053069a2a2c0538a6f1b46379c528434d9022005c0218bcb11020a9a0f4c811106a005a0f1c1e9023500e60f180431022005c1a680391022005c02186eb1022005c2108de70086204400b8835151620dc1ca434d902a010c4089117002d078e40a80431022005c88b8811002e010c272837d09de078c1a6881120ba005a277c0431022005c409852e86fb010c4088017102a204c1be84ee89e7074408d44ef869a14bc3cc84ef1576299c9708ab689df445c3ca8799047a1c1c8848cda86fb2044021837c89db3d9437344eba06e158214dc043133d00a6014829a806700cc0148a1889c700a472b44cd805200cc51a44c7806600a451e44c5806600a45a144bb805200cc4d8422f805208ba236c02908d91216019802927d1120e01480330c2d11ce019895a841300a4019820884d700cc014826a812f00a404b4465805200cc84e445f8052218a22ec03300523f6a20dc03300521312166c02905990ba6014803305d1103e014915c87fb00a42b74309806600a418443fb806600a434140f5805200cc07a4159806600a40ac43e7806624da1f2c02923550f8e014948487a300a43bb43cd80522dea1e4c0291d350eae0149174873b00cc0148f84873700a401991da873300cc0148f22871f00a40198962870300a41f14371805200cc8674345806600a48664335805200cc3404331806600a45eb4325805200cc76c432380520f9a18ec03300521d9217cc03300521aaa16dc033005225ba161c029006647a2157c0290066138a156c03311710a8e01480331f490a1e014887484e300a44db426580523e62129c03300523b3a124c0331341087601980291db908560198e3c841700cc0148e5883eb00cc64941ed8066229a0f4c03316ed0776019802916c107660198029119107460148033170106fe0198029115d05ce0198029117d020601980290101057601488ac825700a4460406180520182092c029117904860148b7c823700a463a40ff806600a46e140e780522eca06ec02916c9010e2ce804281b71ba47134043902a204c02180db1022190400b83710bb1036e23980dd01b6205407f8811002e039ca24889908be368c68d82ae81cf204c40a8811008603fc06e8739002e0e742ec40dd902a204c0218811002e19049cb88151026010c87f868b10221904119888d05560ff406d8017186a1b2c07392cf16ea1ba4357863104a606ac287937b0172035c2ec40db8d162054409804301fe18fc08d80db0bc6204406e8233111a446c1058f770866003c2a9801721fe497c91d8755105e0e6c59840dd8236036c40a8813008603fc308863f0d16204400b80dd1f26117c87f832703d20abc41b888d22363ddc20a8de68237205440980430c7e023440880db01fe1a2c92a88151026010c308838f10ee178c1f48df508ba4f2c87f85e507820b7c10d81bf01d1042e55f88a5157503fe34588151026010c87f80ff12ba0a1c4088223044e0b4410e82dd16ea0f9452540ff902a204c021881101fe1a2c08d87b109fa13cc03987710b9a042c92f87511c1a223496d81f905a60b3c090804f046627b41a7904b13c20222090c735101e208c146410b81fe1a2c08d86e90f2e11cc4088017102a1d24090810b0cf504864088b6b002d046e34580ff102a204c02190ff0ee227743a68d17059e202c410880881ff11cc40891b708e62044a24881508be204400b866f102a204c021863f106e22349dc9415082a21544178bb081cf1d443a98c3509fe03fc37440dd8ff209c41cc832d0f66184426340b7a09215b4385404d87ea3efc222403b809a2cca01ac0e710360e340738035024a07d40f0803b103e02dc23086392276085406e93bf06960d2409086cf05f102de1c680e7006a04940fa811b07d2) (ReplayFast.packedGroup 6 0x115c22a8e7114de0c440e981ed161a30b43b98c850e361cc45878ad3015a097c1d840ad82ee064c056815311d223940b984c517cd07b60bb83c71326081c12c82c10762064c056815311ce23a447181ed02ba11b424f86e284b3145c58a837b1326241c4828901025611b4371849f03da02ac64d400b96260f1c1d48517162a0dec63f841705b216fc63c833f1aba326c7f4845500160964055810f0631106e3f287e305961594090441980020304109821508da1f8216ccaa5078e145c58a837b0fae10642ad881708362c3c58584170b7e253c95d866d1fd20b6422a441b954a20cc20d8b1688332a944198b17083220dc5858b190837221450a8b1088332a9420c85e90835148640d8b0e8837145c58a8aa5078e0dec3eb8c79067e3b0420b8d5d19363fa422a8ed704b2002c055831981f60c6448788e08833145c58a83c7066e105c1b7844b13262be420c8c79067e357422a81fd1e0608c40f7825900160c2c537841b0a4226622ddc5bb1c0117fe28b836f162917de2ea85671f5d169e08683370592145c58a89930eae350c5698e53006a17dc55e83dd0236048445488b3006217fc6598d4d197e20bc2c18f530b4d17fe72982c902ba235c20780010bf7033c2eb45f98bf22a2c19d85d68bf32af41648517162a350c5698993066e00d452890a51ca620cc1c045f78a2e2c541b4837506de2a2c5288abd006a31ac56945e39de241f46b287e08bbf089486d42fb800614a417ac833162d0ae621b887d1b520fa481982b105ea290417d82b88bb32cf40018b0e8b9b2c340018b328b9703e41ad85c7834217ba2cbc43102e624621d9c81721a9031e38c8c1307661dcc8518611102e031c86a43b3897e1c642cb8c1321ea1c64609877d26d90ade3b6874d07662122026c3f5088a0134955818303ee0ada2e2c003005e0fd46568445227e013495583912795170e09088311325170637e84c503ba1f842bf808a8b7f107c1bb84568b7b1f6c262819788aa065c22d45bb907a435470d88790f5e14ca2d8cc6f15cd169e11e87aa875f04841d742ed80be169c75687590b661f9c35a86bd05da19ac0e483170b3b02044884569938230b2278c3971bf9133e83884c19ece1b92249ca4f267a29b20bac0ad02ea05420c2c18503d511be0b083bc887716dc030893e85d31244379429b8d66116a12dc29b15a1051e0a38b2083c7031406681e2826710ec09941ff9a961f6463541c581c60404872816d8c82156a08fc38d10c1040673086411ada0aac5cf817f08d2021c62340e3820207fc7ce8c69225607fc8728e6101c604040b683ef0c8235b431082ab108620d45698b0f14a2264c08f85b50f3226e43f282e906162c341d184c104461d020d7c8011a8d05b64fb8100823f19045858ad314a216d4804410181c643940ff912b18d22a6c53086411632021408087550ee600ea080d12b21ca2cf45718c69169607fc59385b5136635b43298ccf03761af415e82ab0cd60714080874114fe13047588b3300761294174811382420e62080c2bd169e2cf45a589b307e207f41118687166600ec089875907a1038e87281ff18d200fc08f8101164e2b8c59e8b091a56038a08fcb03099e2c82080cc69007e07fc0808b1d15b24744667410183fe1e64080941315a2261c2f78bdb181233640734101a0ba20d43208af8810b43942ad403f9cc243940ff8603108602146b686530c822114080803f246647d41198a9f154e096c66741018556497c47e8bd90aa2206c5fd40859cc2180c42190e503fe04041f78d6d0ca619042b782ab010a035c98183bb08de11a40a040858c0612c4273816d1fc616540d780850a690406301856921ca19044f4403f872e190487281ff1cc244ac32a8d6d0ca615bc4228327007e179406b816d0202003c35691ff25fa354c841811f0bf904060808e2b036a17f440d849282db13c46c2403f864e0e5c7f1803f02da167425c84910ea24b6c40d873b03f20a322ced303017115a632081ff0b3a0e5c025856916da194c2b785950b623f8c0a184b1260516c606b84e71801167687281ff046515a606f856889831dcc61686f3098212e43208bd905a235b22c9c655180516263298d6d0c82446469e861a8adf194c6b6864105521c2a2a0c37f0a8115a61cb87ce8a8308341a0444988922c42299d0d50e3a0e84297c40b148114b62628e808a57205c3e84527904e2c42291c79f03b9146e61c83cc8927124c28d451d93aa33d228bc81f0a2d146e27893628a2f006c58a44ff99e22a2a1d0c83d21aa1c74700843f087a003c3e2857d106210dc55e8415132635a400d88171032216c58a8b0f15f20dbc95d8a6f09fe2c3428b81a5074214541ad83591e56409407b80f90486091410e45178ed61cac3a5858f10090e86418883d1ad2264c20a90d51c0210dc55e843f087a003c2be801b162a205c587881915f213fc58692bb14de0dbc1ad83591e561aa407c8243048a0e840ee8a8b11ee0f64109833c89ff0dbc1ad8359068a03dc07c824519b207740df88f712ae1ea43ab86e51e563c5c25d8f6489fb38046c483bc89f3024c04780fc89df2d044388c1d030613bc21b83bc89df000c58a88391561139643889da88c33b94260808c87e32fa48df41af835e1ab204fc7310caa027a1c9c7310726027e3c3809e876b0e448c043a385c6)) (q (ReplayFast.packedGroup 6 0xc4484241af8a2e2c5409a8abd0762002c552815d162e073404d8af906f6097c7f48a0d01ee4004812845926be0c5453782fb163240bc0ee8b1106421dcc0d78d6a8643264c586875909750bee04d8517162a04d455e83b115f20dec0e6825f141a03dc812815d162e21bc17d8b0d0eb20e3a0e6c09b0a2e2c5409a8abd07622be41bd825f1fd2283407b8de7200240943588993024223bc0e6845926be0e748178ef1163200e41ee415d84be026c09a8abd0762174c358899303da40947958321151628342fb85b122d605743e543218a2e2c5404d83b103da04d455e8ba504be0c8453783151d0e175c1e280bb069e0f6e0fe8261047a0f72190c09b076207b409a8abd15f20814586825f0bbe0e445d58a5084bf0ec409a8abd06422c5c2cb8af9026a2af41a4841d04bd0d260ce85c684bf097c1d887d70a2e04d41908895162e026c55e89930baa205c58783fb0eaa21042e083db06910fee1908b170762097c3eb8517026a225458a8abd01360ebc2ea849707f62a2c40b8b0f0df207f41128ff914dd0fee7d7907521350c8609a825f10de0fea12fc135157a0c8458b840b1ad60fdc202825e88170c842248b1687f71a7c58c4321907a04d455e8af90d62264c5888e0121aa20bc29988170f2e08645878701032210743818bdb07f60ff2056cebb1ca617542eb82c301ea1b941ea83c8813711f458b847108162c6440c8af907ba145c58a832115a604d455e809b151611f458b83d9075e16fc83189a508161ac44c98439129e0fec2d5879b015a1f9223ec64b15cd026e573809b161a192c58b8471026a2af41028b1681372b9c2058b190a52026c38e847d0c9a3c6a23ecae70c92437c32684fb09720f4a1d7c1350bfe2af2087ca0d078a446422b833f0b7e157c0878177075d102e4178f7915cd0ec609a8abd162611c458b9017154a002c205432195ce11f458783211626192c1d84321826a2af430684fd163214c440c8af90b4e2a940058c9d13a22a2c528832114dd169e3cb8b11026a2af432590df162e22ec2cbc2051619158e6be82ab21bd14c65dd8a6f026a2af4306864b162e08140a98b0c8a4f206457c44fd8a2e2c5455e836f0d3e1e6466d870106b6200c2f58af888fb04d455e8ae7018e2c343258b17040a11c62dd8b1288bf06fc78f44399eae135438085f30f36117a219c8fd1ad5102ea3c8a8a87bb205c587438194de4aec58742fb826a2af4294882504bf2a2c0058aa4826b097c5458517162a0da409a8b190702102c586825f15160bec58983dd161e21f43cb9411177610cc58b84390432113609881d28873209c6ff443394de51fc3cb844b13261d5c7ba8e1b0fc61b8c2b187c50f8e0c2c1e6800f02663674528440b87ba2c3c09a8b1907021e5c225899313922c5c419881915f2336458887c50f8e003c0c8808b0e061374122859707c90f761608135826a35a21e9d3d717b104d644483d3026a1b1a1e9c82f162e19441e943b3860e06d42d0800e83bf224443481df14810ec62dd8b1687032c441c08827162d0e0641e90d516220e0443e8a41081637a203bc2b1055601dc007854720ee10e21c0c38121aa0e041d983b087a72db458843b387de156a13cc43304f10ec64448448870310dc552852705e9097e12f8b1305f716ec1c042b9971a294212fc381107a4354588825f161a1f5c17d82b91549097e1c0844b102e2c3c5fe81fd1c023e5c12f43818a4e2c5a0aec15d11e507b628b8b1503da0dcc53741ed8a2e0e0458a81ed161a0dbc55e8da91c0107b628b8b1506de0ec45738381066e2af41d988410dca175416481ec87670e041b0883d0eae2c4c1968e0121aa0fa421b887b08f90ec628b8381162a20f41b78375157a29449b780988703145c58a836915150c663be8cad0aee4462139c0f704e1081628b8b1506de264c3ab831904e6090c37186e5199608141ac841f098a11c41a4c3dd089a04842b187e684e7145c58a875706321b9436986e3075a0dbc1a48d4d0fce0c4c2388faf003e1134545821104e60d6c47a8a5101de07421a4c517162a1d5c18c86e50da61b8c1d6836f1326158c2388fcf1f5e0f742078121174e0ce620f81dc86332c3c16cc83d07650b0640b8b188547427c1ac427383fa145c22583c50b4e2b9c190910a82330e443988530803f1b940fe801f07b22a2c1ed83dd1616145c58a83c513260eb4369811915ce350c25485a70942175c0908a51017e22cc0ee838705f2376208cc99306920d3c1b080bb01c229440e4811701de085435e401f905e2c6455e801f15162ff40fe81191bd2097e5288517162a2af41ba830314de33f412cc8190d5107b64c98ae7095220cc2eb817b070104660fe83c50b4e047c573401f8dca20bc58c8abd07a62a9421b8b0b1a6e2b9c4518a6f07be0f841e2899306720cec1d686d303da2c446d382590fce32a42b1821515a6007c0928191124613f4255848726a6056c05a90510232294212cc8a3062e1f74484890b03a212ec27e8149016206540cf86b883db1f8c7af83cc8327106c3f287010afe07720a9c731214502b618881fd132602b405580c1017a347c5288ad3062a29bc18589930e061c0411884dd04e61cc458685bf05460e7423689d90fc102b6381870103de4004138400b882e145c58a8c7903fa20cc58b837b078e0cfc00583a91fd2) (ReplayFast.packedGroup 6 0x38e0028b170a2e2c5408f8a8b154a014c586809b1616021457380b71c922c644388af916222b4c37e899316261db43d7836902b20154213823906b102de40c855a810b2c440028085162d014e0028b170ab621c4588877317ba2fa42b68577045901160718b10803f21c402940059bd220f486a809b03da0014589881915f210dc00f8ae7107a1bf408f8a8b1616264c38e80b7046e1ebc33184f9171a519c1be86b50bda17bc6be825514a208d42bf84db01ee0a5c53783e523662eec1798270803f0014589809b03da20f408f8a8b08962c2c4c98f37003e435438e8c6f0bae206421b8237063a2be4331833d28ce1adc1ef84e2803f026c5858005162620f486a871d0baa10dc11b86631955001604d811f1516112c585801f15ce3cdc00285b304761ad435e879b0f3a06646378248800b047c545801f15ce270c0f68f370752264c002812b14de241c02285d70baa0cec478829f236641a40f140459326026c58589c303da3cdc0908b9b0dfa1754420833d008e0824244808a800b047c54581ed01362c2c00f8ae7162234dc586883d21aa10dc2ea85d718de095c79b86fd0896264c09288b511f2011400281e30426121c244833d01160f141de83bb0f2e369c03b815b1e361d2a002c125124604840028241095a0f348718f47073232a2023c79b0731007e08f8a8b013604d412b815d03021e743cd844b1616044c1ef883f003e2c3402385b30fce1af435a831703321672023c257013607b45858993024a04841e688b50b8232a40238ad3231e054c3098a50803f026c00f4113823e2a2c0ae818110821e6c04d8b0b13261d743af81128303026c0f68b0b10e60f843ec829482bb04d412b811f151607b404d844b1616057411d826d030221cc1f087df052b249419f426d87be3fd211dc5b31e9506060f689930a35057604d8b0b0fc63d1c3aa875715a620a45864135875229bc0f6844b047a0d641ae819d01fe2eea08fc135162e07b40c08b0f05ea047c9b7815d14de1dfc11e8a5119162be20aec11f02ba2c4c17a8135162e2c44230823b0605047e0ae8b1305ea0ea40c08b0f026a2c5c0f6844b01362c2c5738295161a36a4537823d21aa206457c811f17763814a3380ff06bd057617a8b1102ba206421b8af9046e09b433182b885eb04d404c401f803e1b8a14ac75717fa17e4420423b83fa2ff45864181902e057686a8135962204d40ae81010d9105762258b11022a2c4c09a815d0dfa206c573809b16162be472385d728ce2e3466782f70d6d057609a8b19162204545898b0f0f3205745dd8a6e82bb057405d8b11026a2c647248101052905761c58c46826b1394588411f87d20e349b7834b17162b9a08ac3ff1189041632a8588816f041408a90e5157a02dc08f8a8b00162a9442d8912823f216c4ed4115820a02dc08a8b0f162e07b428b8b15082a026421b8abd25760d645378231240607f410b84fe820b435428b8115161e156c4898b19016e105404d881d02ba2c4c235889b181a198c21a81c5020200fc2658601020a17f205bc11f21aa02dc5868115161e047c58b80191326206457c81351c7e1e5c10c87af0e061c0466c8191162613745088394826b026408fc11f163204540ae8837026a2a920aec76d0add04d671f8da726e23c541fc8014823f045458790e5157a0604545881915f208ec552811f02ba07dc4e88c9d026905760c08a8b04762a9405b8b0d022a2c3c40c8af902ba439455e8517162a2f6c4368b1301362c2c4c988570e9a43ac3aa8171082e519c1b886e3099e127c192423b8566413a0c0c115161e05744368b1321ca2af4425883d0a2e2c54005837b154a38fc6d388190f2e08641e2870115f2064481484dd02e620ea0aec91302462a940ae8a8a816f02dc04c87730add05760058abd21ca0bd205bc2b31b4e4dc40c08f1b016d04d6528906f14dd045640b90d5022a206c57c411581362c2c58c8115082a20dc3378aa510aa0acc489879710861d3208fc517162a0dbc1ba837306d22af45288a6f15160ffc10b811e822b2c644178b170a2e026c3638e3f0566244c3d690391135026e11d8b190a2e2c5409a8abd0762026c545837b022a17a43eb86b108420d6c0ae8b0f09fa253c2358605033e2b4c50e83348137145c58a8135157a026c537838502ba2c3c11d8b190d3e2e9a11dc8190229026e17c8aa5013620dc58c886f13b608ea17cc09b035e05fc588825f855635aa0d7c2211ad5026e09a8abd07622c5c2cb809b162e08940d78ad30e6220cc5528b59092e12f47b69264835f089404d81af0eaa3b6a0d7c15d161e06bc04d83b1162e05743f08503011506be08a83b10f32206458c415d903604560d78a8b02ba2c5c08a82fb1619045608a809b07621d6464b4115875e026c57c8135157a0ec41908b0d035e057458b825f0d62264c8128d6b0baa175c15e84a10242049447788d5081629bc18a8459119e02fc08a82f904cd102e04d8af90bae02ec0ae8b17035e2a2c6b5864f026a2af4205822124ca381464d8aa4881735ac2eb840501760ed21fdc5db0df10c860d78a8b02ba2c5c17dc09b162207366b585d5092e13ea0d7c135157a145c58a837b0136097c1d88af9204a057458b800b154a1ac450690011bce03dc7f481cd0abe409c88c81af0f9623b447783210d2e21bc58c902f03a2))) (q (q (ReplayFast.packedGroup 6 0x7240e389db14a221b41c88da5027a2c4c569804106260e7425385b50a220eac36d40c9805a2b9c045884b001a2c5c0648aa503022c340e989db10da2c4c28b8b15000a2af404d8b0b06de0d6c1ac803113260d3c91181fd14a21aa467081c901da206c22b8b0f0796090c22e40c98a2e2c540168ae7000a2af404d8b0b06de00c40068b17066e264c1d486d1244608945288b0d0392394c22b8459058a4084191408b8062145c04d8b0b005a2b9c0068b17000a2af44c98b190ab60a9c1fa86d111360d2c3eb83610bae175424b869f0116488c1128a51161a07240648cbb1752394c35e845708b219cc16281988117001458c869f001a2c5c2ba876d0ab6145c58a8a6f25762c3c12e856101164f2a018c0bb005a175c573402d8a2e2c540028abd006203845288387005a0964018800d162e35b42ad8575010e0aac0bf4031801a2c5c6b686530caa00c42ad85751ba633ac1558b6d035a05ac5ec4031801a2c5c6b68517162a00c455286d11ba6205c1108415070100c60028abd10322be40188c9d14a100c628b8b1501362c2c0028abd001a2c5c8bb943b16de2c4c4258d6d057a194c7538b0d13260ed453783850062125c2f3861315a61294667850d1cd219b426686e11da21192018c00d162e194c7538b6f161a2f04373400d80621f5c41e90d510322be404d8b0b03da001455e946705b22c3c4a7800d1516386c4178bdb03a2020447a891f12aa1ea45dd8ccb0e0633646198a6f185e2c347e7814b042213b4372815d095500c6109883d21aa206457c809b1616145c0f68005157a519c16c8b0f129e0e840068a8b13262c4c44e820510d22f6c586866303a232ec667837d0bda0ff44588a510062219465f8a6e842720f486a881915f2026c58581ed000a2af4a3382d9161e00345458e1b13261e5c3d78bbb162629bc10290810476332c66c8c33161a0c2456982250e6205c42c34199824234e20a5c1d1127207740028abd01362c2c5d48fcf1ca60c3c0e385c281171c5479f40458f363dfa006c1ed01362c2c0028abd07b20cf441e90d5105e264c7d782cb001a0664569808b008a16fc1ee894f02e602044a189550d0a30cc3d4875d099901160068005157a026c58581ed1f5e0664569808b07b20cf4165882f1326131c4a780448117026c585883d21aa16a435a88190cda2be2006c005157a0f640f6809b16160cf47d782cb107a435470d87970f7e1ebc10c8b0f162606443ab902901161c0c006814b03a223d411e82128333001455e83d903da026c585833d1f5e0b2c3aa833f107a43547008993033209b420a843f22d622dc22a8db51442070461c8fd51dd215f4006821d03a239b2136c83d21aa149c70d8e01000a2af428b809b161607b47d7875514120cdc3a6874b00ee0f6419e82cb03fa20f486a89932876205c7db8b0f02e2253c13686630cda21a40e8889d023617dc3b08ae7034e2c32136c6b50bda15fc26341999c36405470041938326234477480cf02f6182a0c9c8db03a23d3c178835e83032c640c08a510c3e29bc002852b1579060668a8b130136060453782250a9e2c420c0c005157a026c5858417070505e643685c482bb1d542af87610eb22c5c5898ea71959056e0709222805b001455e809b161602ec070802d14a1052665584aa826b038c588411f87760aac6b640e38f5e1db4656911907f215b4713404587ba2c62002c005161e0b040228d68810b083404b4045800a2c3c40b8b19106e2a94022888701c610d43dc82b70ae1011608f8a8b0a2e2c540028b0f010a205c58c804515f2026c5858993162604d40a48b0d06d210b4a3389750d6e16b40e8815b042a11b4a3e415b82f205dc19f4149810a0014587809b1616031c6678ad2826b021408f8a8b000a011457c809b1616519c2258ae7171a3cdc667880c825f085427186ba81c7001458788171632026c41b8aa518d204d2042c005161e026c40b8e47008b1484002c517162a047c545809b1616001458b8045010a2b9c07185e9025e105421b8279163215f41b4935506b22c4412281490cea076446f8b9b18de03ea0a4c41507de2314235412f800a2c5c071809b16160214573804507de1bf408f8a8b1326206409a83bd07762c6458981490f32332c0ae885519822c442178da7173e1c043818bbb00ee0d5c5378e2f04d62b4c097857d0b5a51449b1412f9326077406e83e3090e2c340ad812e82bb2c643cc809b1616332c1de89930cea19cc5888b9f0e062eec1228a6f03ba3cdc1f18253161a4cd42da818315a604be398812e82a70f340c94135910e0fbc65a844481c7001458b804501c60fbc4628b1081c72c4404d8b13008a001458b80e302622c64723846a81c702145738af901362c2c2088005162e01141f783a9023e2a2c2258993069203fc0718b1910e22f74586870307c60bbc0ee40e395f2026c585844b069201141d480ff19b210444c98d8101ce1c0a042c005162e01146348b1302622c643cc809b13261c0c38084cb010a2be472384db208602de07385ee810b2c440028b170dfa07140228131163231a408f8a8b0c02014c2358415173e35b2029c517162a198c428832f0bf901160028b170dfa047c042850100a60114573405380a62c345d4808580a62c3428b8b15023e2a2c04d8b0b1326021457380b715f2038c089d41102b1) (ReplayFast.packedGroup 6 0x35c06f41f78006495400782b1170e4752013c00324aa1554013815f01b7059406d800324aa009c102862f03ee155410892af0c6e2bd42ea84970d4213a460f8b3a8423000c5a48b07164a474c66785ed15c2132c4f084b11459009e0fb8b070aaa0064001925516a2024c5f58acb004e06d43468b25077a40b443f874a804f2fac00c800324aa08449ff86bf255e009c07e421192664abc9cd816705560b8418383be83ef155400c800324aa07dc0498beb0d3a293415892fd0ea640b409a83be83ef1554001925502be059410280db03ed08160b2815f0aaa093c9f992fd00ea151400741f79692000c2aa925516a22cc40fb89e1092e15dc37180750eaa497a0fbc4cb09ea303459d40938126026e075800324aa026c13c855317ea18d465c8b068137000c92a80eb07865054158856d0c6a198c52694348127000c92a809b01be02e40019255004e09e45f5809307860ac45264093960e000c92a80b90aaa2fac331802704f20ef43e48cc90929009e5f5800301261a24013895d2449037e5c58af481272d448f087b116a2478486a92550126037c2a986350d122c9458386bf20be2bd486a8b5123c2118c0c685530c6a02e40a0cd2f1c41037e526911e80172d440fb8b4b18d22b34530800d06de050459982051536084405d80df0a820d046018a7f03fa35b40058b4484232d440fb8b4b0b262d445308d6d0c823f8c4008b44840b0504599901722f60fd43208497215a1fd20a0d01702820fd43c14141801a31a4566836f1536084400d877d1a5231a480b86031fc6194c32a84b9020a4c0c05c81611846050409f91e7051204e20fbca6116a21f5c10281f6842302ec06f87870bca3cb2102c01b26de192c03541f780361f5c5308b510c9601ac01f8b44808b000c022412d838e04b20f6c003107201120d6c1f71275068655d8d111491067e35a86b70b6a14920cbc48303b906060018831008905fe48988451b6e35b20aecafd20362b5a0a5c57b0ada1d3a09ac2191885026e31f90ff223650aa045c18f0825014e5368ad10a1a2c0a023c1c1084a115a016c39d06c6116c9af83d509e5005e4468ab0801b005c5a7400b87ee0aac0294005808a15d40068b17005a2a2c0028abd0a2e2c5404d800b154a0dec0238b0d0116226c09a8bdc827b07f4642408b808a15d40028abd0a2e2c540168a8b00162a940238b0d001a2c5c1bd808b026b0f143939118811701142ba8005157a00b4545800b154a011c586808b0556003458b877317ba35b457389b50baa275424b872b0de5022e0068b17008a15d43b9802d1516145c58a8005157a0dec04d87510e9a166c6e58c850de607f419e83c517ba1fac44d40478136001455e8517162a00b4545800d162e01142ba800b154a264c07280471136022c064891315cd032610380328117145c58a8005008a026c44d8abd005a2a2c0068b1706f61e4c19e40478a2e2c540028abd005a2a2c0068b1701ca011c569800b154a03242af8e5322322b9c6b6808b026a01140028abd01362c2c30086131c8e32ec5284135805a2a2c28b8b15000a2af41bd8ccc811701142ba8005157a00b4545800b154a0aac0068b170eda07f4106808a81cb0dec44f40c9808e00140228b190d3e026c5858005157a145c58a802d15160dec0228b19009a264c08d87d7019203940cc89f503a103960228b1901362c2c33988551de21e8c2908af88193011458c802d1516145c58a8005157a0dec04d842d129e1484723404d916e21447aa4047808a2c642ba800d162e00b45458005157a145c58a809b1616002c552837b13262ea4573891311361f5c02684a51ada032415e8046819301142ba8005157a145c04d802d1516002c552800d162e2ea4573891311361db46b682ab108a1b9445181fd011729bc029c32905c5013600280450136145c2ba800d162e264c58a8b0b157a00b45458b1917522b9c0058aa51226226c3eb837b0dce1b8c10780470b5e331c4ba86b50a16294457c84cb0c06014a023c3c90ece22dc0e3894b084a108c7808080808b003458b802d1516001455e800b154a011409a8b12808b011c5868517162a212c006802d1516001455e837b01362c2c00589931196233440b8b0f008a11b41eb88b7038e40a422d85bd0fbe1c0414386b8808b205c587809b1616001455e802d15160034425800b119a0eb402281dd03821adc0168a8b000a2af40cf81a11419011e4258005157a00b4545800b154a003458b8b1101c6232c4668b1307ba003458b877301362c2c0268a6f008e16d456988290e6242ec573404781362c2c0028abd008e1ad435e8311038207742628f8c808f026c58587e7008e1f92026c02d1516001455e8517162a026c585837b1326228402683d7023616cc6a680471d01013618a902908b6065c0e382150a5900c668a83190e560f146c1402d801a2c5c0028abd0a2e2c54018808b019229bc1c2802d16260c5402683db0da1013604580c914de001455e852b154900b6045802d001a2c5c04d886d13b601340e940c9805a2b9c07280c90ba90396045800d162e0cdc0028abd082a105c20e841f01ca2a941fa8b11154a212c0068b1700f60ac44668a210afa0772064c517162a00b45738005157a026c585836f011600c40068b1713260d6c07580c9078a0fd475385bf08ae11540e9855f0372)) (q (ReplayFast.packedGroup 6 0x6c00180051062435404c8013000e2d343a6874b00ee01741b7836915962fbc54c405d8036000c04c80130e9a001c3a58077010643541de83c5000a20c45a680271662205c59d8819160e0ac412a886900ba02745658bef046e21f423a8a99034a26a44d29411013617ba04ec01b0006001441890d501062064434809900261d34003874b00ee0ef41e2881716762c1c4d78d69089616fc4a7809d13be26a444e81c317b61f5c1fe81bf23d61c0a04ec003000a20c486a8083102e2cec0138b31103221a404c894f00261d34003874b00ee0ef41e285bf08962c1c02e82b104aa0a5c4d78879034a014404e835d0486158c28a8e530be209c426d86ff0bae030c1178308813b2c1c4d780f701360d5c38281f304e101760028831135e43541ac835b0486091407c80f704e600e40e18fa310f221f40d28acb0f360afc02e40838036004c3a680030132001c3a580770562001441890d5169a105421f8437001e2b2c2a8854706de0f4c40c8b0706b62eac075809d14bd009e00190d51032000c04c80130e9a001c3a58077010615ac81a801b0006004c3a580830ad6026424883d31b9615f424b800510622c1c0138acb169a43543a6800700ee14fc4d78415102e028459d86f5257629f43988345224e1232041c00300261d2c04c874d05624354041843f001e151c2a883d3004e001c03b86f90143006c20a800510622b2c5a6836f21aa205c59d92bb14fa08941ad92c701d6027606980b88107006c00180051062009c5658b4d21aa02641b780130e9a001c3a58077102e2cec37c83bd03fa0f144d28a99208a08941a3854b14fa3c3405c40278036000c002883121aa0264009874b0e9a001c03b8bef153210dc5a683bd078a446c4d2856b16f1004e00190d5000a20c400980030eaa009c04180991afa0aac9a7409b83fa2c1c59889af01f203c452f83570e0a24b426d84d504e60cc41038a7d1532012c1c8828a8107006c001800510622d340d28b31000e026486a8d69082a10f421f8437001e2b2c2be836f0dca119c0f7901d06b61dfc58380f900ba020423288ff1966091a02ec01b169a4aec53e836f06b603ac3728f67203a1b8c23389af17560d1407c805d14be121c250849f03a22b8457a832511ea035c7b2816907ae448a02ec6e309360f92013c00321aa205c00d8003000a20c43eb8b31169a35a459d805d004e0dcc11e87050e06162c17987a912aa0d740ce8080804f000c0028831186a1f5c04c90d51ad229f40138acb083a107c04187050e06162c049c7a9037e255a041c0030132435420a808313be00144188357103200ac583405d8036000c0028831169a2cec61a81710eaa26bc04c90d5257629f40138acb06de119c12282430dca1b8c1ad8f6700ba10f421f800f0afa206458380f901ee065a02ec003013243540418819000a20c458389a917920172041c8790a5d01764d78b0717b6039a013c87b086e0fb419681df262e0ef2003c003000a20c404c90d51c7e28240038013902e019a003c01b0006435404c8437000a20c45a68acb06de10543aa8b310dca0d640fe82312405000e0019255000e059400980e90566009c3a98d7d14122e442a98279088d009e0019255000e004c07482b30c62009c3a8404380364962013c00324aa001c0b2801301d2020c816882f1b4e017409a40138036000c92a800702ca057c31482050026009c5a880930f2e1ba40d281a902ce1d5c02186e30bb2125c3e1839e81274ffca4640438eaa155404e80750e0215e47a04027800e20bc0414013966220bc2e640078026000c0038027105e15545f5866324aa0f0c1de82b10f92293424a8cc91611004e0018007004e20bc2aa8beb24aa0ecc0da87530d7e0ac457b81410025001e00192550086024c1de83c104d20aac050809b105e017400340a1836a06c431a92570171001e00d800324aa024c1e082ab04d24abc4ef90ff077a4754417800703522bdc5668b330fae175425384a90bae3f3c05d80b90362003c2be85530e463d72049c043000649540498ba12089024e0218093105e03440c68003012620bc54d925501a2028400683c50116037c7d980bb082a0cbc05c40d180060172050c003012620bc00680a100ba4d12050c003012620bc006925507d20dbc566409380362d340498acb06de000c049804324aa034482283f30a9a18fc0508af50c6a026c2eb81b31379024e021800324aa446c2a68bc3012503465658a990086000c4ce80d101b606360c780a081b702e40758a0c81a32a641e291888087006c001925501a215342a987490e860f0c1e091ff082a09e456a83c5208a003c02190b9031e022c28780db017202ec06f882f0a91037e001925a81b7000c92a937b01b6006c11890b916a2403456540db803642e44178a9b17120cf2068c6350006495406d85a10eea4abc87f83b307860ac452680d1292202e206dc2ab07820b843a84083800649540af86310106036c074409d8dc6125c27440838c62000c92a816502be2d441598bc30ea21ba42bd902d169201d47bb82df26f608c404186c518122cea04dc0270006495404d80e90c622f0a04dc00324aa009c06f8071031e06348ea8f7704d2027404d86c1001d037e001925501be0acc5fb40df804e024c56581f70aa62fd431a8b070cc61a245928cbb14be037c68680b881bf) (ReplayFast.packedGroup 6 0x4e20f1c07307e1008601081e2842f0bfc4b8420980460822109c88912bd00f6392803c8423009422e42058046103a0fdc07319d507de1ff833283df22244e741df8e62521a0ebcb5d016d01b6009806c836b400c4a041b3a70602c20d5d209003106a66c7809a834b48a400641979bf2036a0c6ce4d01c5061e4ed800282d32afc0858cce82cf18d40024091906e005a00dc01b0121058600d90b882af006c14e415380360c7a0a7c01b09dd050600d930880d7006c0354029803600a201dc01b007501b600d806c8253006c88540fd803648f2073c01b074d038e00d8a7a81bf006c59140db803626aa06bc01b1591034e00d889a81a3006c31140c180360e9205bc01b168d02c600d8ade8143006c582409d8036189a04dc01b15e5026600d8a968117006c52e406780361d0202ec01b1671009e00d873a8033006c597401380061ebc3b68cad00260e245f440138026038c3d7818f25e5004e3b6886d0f5e21241c48ea6800f006c89b82751591000e55680270006001441890d5000e1efc04c8219087e004c598806716761e5c02e8019077a0eec0ab82ab00ea12dc37c82251f21006600180051062009c0098b310032125c25c80a08033000c002883121aa001c3df80131662019c40c86f9000600144188a99004e006486a80070132086421f851d03fa006c001800510622c1c5a6836921aa001c3df821900262cc40338b3b03221e5c4d783410e0200e489380c510522bd202ec0030132001441880d700ba0f140138003000a20c400390d500262cc43df8b3b0f2e206404584b32665022e00180051062435454c80070f7e004c59880671b5a1be202ec027000600144188099000e43540098b310f7e2cec3cb9045096e152c5de40398e061c04665824504e1009e001809921aa001c10c843f004e4dc405483bd000a20c43df8b3b03221e5c4d78819160e035c01c80eb0e02332c7c782708073000c04c8005106243540038219087e009c1de80d7078a4dc43df80131662019c05c80bb067e2a64044834707f61452013c00301324354003821902c2006c00190d5000e1f1404c800510621efc10c843f00262cc403390491b96369c1e28b4d0df207f410f8eb28027000c002883121aa001c04c8219087e004c3a283bb07860f1406b802701a60582013c003013243540038219087e004c3a283bb0f5e1b7c95882e100ea1d0c0688819004d004e001809921aa001c10c843f0026369c23780130006435400380d10132086421f83bb05561d2404d40138036000c86a80070f5e1efc36f80d100261cf412b800510622cec5a681a5013208640c88797135e20e46b483c501b600e407580b7090e1c0c121824506b60174225911b07d210c42af8a99122e03040fa405d8036000c86a80070f7e1ebc04c821903561d2415586df0e760174822808a80bb02dc068805c8073006c06880130006435400387af0f7e1b7c39d8501000a20c459d81a5043206443cb89af01322064583809d15961c0c3808243048a09cc26e803903a2037c54c90450abe00ac05840df803623d406d800321aa001c3d781a5000a20c45a687bf16761e5c3818245078a1b7c39e82570e7608640c889af013233bc072833f01be10644ef409d8036000c002883121aa206400380db078a1ebc3df86df0e7a095c0d28b3b043206443cb8b4d135e0264225911b07d2157c54c809d01831c0c19f89a5048a0304107815281630914121808304e6137426d81bf03a2249c49f88f50b6e1f8499a846d09da053c25580c30161037e05d8f8b018a297c57a81d702d1036e0018099000a20c406bc01b01ae2d32068c00321aa001c00288310f7e1e5c2658d348027000c86a8099000e086421f801301a2369c23740d18036000c04c800510622d3406880d786de0da456583e9153103461e280130006026486a8007043203440b083b701a7000c86a8007000a20c43df8b3b0f2e2eec3818a7d046207ec0fe8217067a2a62068c003013243540038219087e4dc40548819013b000c002883121aa001c3df8b3b0f5e069410c81910f2e26bc04e40b780060264002883121aa001c3df8b3b0f5e069410c81910f2e26bc0d582b30152389404ecb070107504401c401380060264009875124be026c1db80830036000c002883121aa001c3df8b3b0f2e1ebc04c8013177629f43e3801904aa1b7c04e8d55016e41144b5890d051a0a3c0949338816f12540018497096a02862ea8514813b468488d4083890e000c86a8099000e086421f8819013a06dc0c38082813b000c0028831160e435400387bf16761e5c4d786630bda1c0c26e80b68137000c86a80070132086421f83bd02ae2064041c075004f000c002883121aa001c3df8b3b004e449c02ec4af0929009e00180051062435400387bf0f2e34d2009c00321aa001c04c8219087e1d241dd801b0a96001c00c86df0006001441890d50f7e2cec5a687af0f8e1e5c04c83c5223641145658d55153243ec1bd870304620cf469a92e71032243489340078036000c86a809900ba004c041874d05621a8c34a874b0b3203f421f8191000a20c45838b4d13be0aac2a58075000e198c0138b31135e070c2f788172776329c59d8a99078a0fb45a9833d1596081c4a782728107004c3a5800300ba166463040078006004c003809900ef1d3403b874a80bb)))) (q (q (q (ReplayFast.packedGroup 6 0xce204cc56d0539010e1178750800b057c0328e290009006e0b080430366006c02b800280cb093c3a5404380060b9c0b081b300ca010c0d2406597d2053a021c83502c2055c173828d00ea0c9c425830517d2026402181a9046a012c0d983610036501403280fd05d20c7e26b81aa80cb012c392824d0206165400780651c550c160b082e717d206cc0ab80990352077c0a7807506060692174c1f927a50b9e0b082e710e20ba40d242e784e601c40d9801b062e05841f78c1c846b4e5418241a9803a06940d48003003605840d98835051a09cc03a8043020602440d5c2ab24be09e414493b0835300740d28003036602c405b8161063e222406f8837002e08d40d481b30086055c0b08941199e19a4146827300ea0b9c5d481aa846b08d40b0431f836600740d2800302c20c7c1f78090863f010c4248002803b000c0218161003a01140d983168633332c3818701048a09aa173c32707d60aac17343138f42148a081c7c10205076e0ed874a860b2224a0083271ad50c0e41a828c85d320d413942b98e961b2c0edc22f00e906ce0d98369012a2a6c0ed8a99052720d413a403d807a01520d9c369060a025454d81b31dda206c17441b383660da40ed8a99012a2a6c0d4830305d220d4139828d02c20da40ab8095153620dc54083ef00860d8415c8075035605841b4815701320d84193829306250ae66ac827300ea0c9c6a982f7271e1e2a0d9c369060a076c54c82b9012a2a6c41b8a8106060ba40b0836102ae02640218369151a0fbc42484790372150c149901903650a4e025881b052631ec548430386d2076c54c830503520ba42f4854306d2025454d883504da2a3418c8eed06d20c645488157012a2a6c12b816108960c0c60b88550cea1c0c380824503b202045ea89111e4a0c7626f84890ba90c660ab871b0e4a06ac189cba903650c0e1b48157012a2a6c1a9870315221c9418181b285d30da40ed8a99012a2a6c1828a89106a09b454680791b020ba41aa8854860b055c1b4816106c2000c1968095153636649e841db86d22dca021c043013103e61968c03110e0c12031c013128100a607c80f70051010e00d831306c205840218045000621c45b6806303b611fc21b83179072005a021c313034a010c41a8941051a2db2189c00300360da45b6828d012a164215cc00306d20ae40b04305880613c2181c851199d08d60e2801a820709743a5403d846a1cdc196830502061edc01e42e98a8606a46a287991de21e84a3385ed03b22f544cb85d4831b0cdc1bf818c813f027c001409996d202641b3808a816b05ac05a413980ba20a45dd80e281cf0d2c1a7822501cd0426395810902be1bcc2bb813882131cac0b3828d04e60ba42ac90bd00ea163c194810885ff40d437a86f902ca00141448731091e490400742fb909209cc88c42f989721bca17bc71b1bad09c6146827085eb51140d642f38306005410d827184e601d20d6c3c123aa06b2047c08f035a085a12cc27104b2003a178c84904e62fa216cc1c7038213ca160c4db0bd90afe05f8210833b1d6c4e64095902e0252068c4e1019e23644984095808a0b045468a9101a20b6404a804505822a34548897b0e061c045ca81818cca0ff204ac04505822a3404a86651729025602282c1151a2a4c0098a95012a2a3c0c08a83057e2a444bd8b950386136c0f28149032a06746124149898a24840a486e30fb21ad20f2c1c309b61e742eb8cc50e5a3d5478187d9042a13140f281f485b301141608a8d00562e52061c5d70baa128439684df059624c449480c3037e11b41d642cb89be24ac49881f5048206fa160c04505962e3c00140958582000c04a8a8d15222a4c4378697104a2a040c08a831cf635ac16e89d10f9a298a15fc18102c104b637986f90e622752093c5b51d021f9418882bf09a6049c33581d9116a1af409681c91ebe500a15fc5b5266a3a04288850b1ebe3f4435e41278b6a1aec746812c812b011404a8a85152203466958b94812b03440c08a83152a02540938a6300820584548823d197d049e02282bf03022a0c0258731148a072440c86b1151201e40e18fbb0d750256068804503022a0c04a804b148a072440c8c3b15110346022818115060afc16c80950e6220643588a8900f2070c09384cb150e14dc30985a51902291204ac18115061ac428086df1522011404a8a8900f2070c26d80d10c2632ec52240d195121ac403c8a8701a2175c66285d51eaa409c08682e19e0639e204ac1810c12025216cc2bf05b22a44549818115062a54531831502c2000c5318c8503fa3fda16cc6b10e623d0c2b9853c857f125c25f85d5150d060615f818115310b2e41c8a808583004c54942bf83da04c454042b9904e2a4a15bc36f06d6038a02dc7e30aca1f9202cc05b00b10ace00387f680ef282403b41f790e207da037c06f27e50a9e314865882df18a40b740158c5200520b5c62902d50a76314855c852f18a42ab40e98c521a9a002c0e900090a563168004851b191c00242898c620012143c62f0009057e0af800482cb059400242758c820012139c645000909c634e800484db18ec002425d8aa6001212cc6990009093e2aa8004845f1534002405980b208ba07ac0f50bad008e011841a84773f7c25d417d82fa005a032c72500c908de07c827284630b84a1641398e56) (ReplayFast.packedGroup 6 0x2f4076841f01de2832076c081111e0c6205ec0bd01da045a0d9c477106a2b8c6958b08834309d40b6c64b1f45041600e80e91e6207f404c810504ea31e44fe4105803a1c543be82f91e62254c0638025223235b408282f705ae0b4440d851d042e13dc3608a68813300941498a9a803b00740948045013205a641c8aa88283049c3ce8140813300744ca8129103202620a0c5b502d206cc0434099803a00940f5864b0252025402281970282004c7d18157107201142e98aa301322aac33281c3005614040b6415790722aba0a0c01d03a5047e2f186e319560c9200ec12910320072043c2d90d7900760948025003a192c0948141023e02844a0801902a6192c06f80450386009404a91131226132c5c6808b0c26210c74b8ccd01c635b432a8653108a07f402582ab010e0e8c29d8535050a17947f7411f8252444c0128095008a192c0b081a102d6047c55d8afd160651fc40b8aff131e253c091c6b70d6a06ec2d982d8823f009409481610342011499381eb02462ca459589130bda136c5e983e5082a211408f41498bda136c0a4834903823092091c1ed025207ac012864b02c24c9c0918045034217b404a814102d600ac1d4883d03ce055c04b8207282208da0abc02502c204a402285ed09b64c9c0158501012a174c0ab41e7922617b4265802b01d64cdc30988431d2e33346b6884503ce29d20f6c12903d600943258161264e01140918095028206840b5802b0bda14042e98ac502da2cd20f5c8170251048e325802502c204a402281a10bda132c04a814102d600ac07585012226269c5968ac701ca2cfc4898817166e2f4c0918a5b0c26210c74b8ccd1ada211453c81e783fa30ec35a82ab009606e42d283a3028a0a1429d41a18c9600940b081410252444c04a80450216051c0b586650cd6199c57e8b01102e2bfca08947f131e14040e881d917aa05bc371824b0e021e5c0cfc8fd1ad905be2368759099a22dc0e383d71302407a0b5cfa30089050609480450c96050405880df014234ac17341418c9604a488980451f4605ac0a08ab7199e2b1a0a0c16b0c9604a488980451f46050456b8ccf165905060b580250c9605840949113264e01147d1809502822b446678b028283039488980450ba620f40e1802b02b60504667881715b205b626d8157a00203dc0a4808282832b747ab8e8d09a204841e48157054605020b5c0250c9605840949113264e01147d180950216051c332866b02ba2b4407285b50d7a071c40b8aff024e131409081698eb2328a0adc1c7187505068008308825304a40b6413f906e4d1a094c64b052601ac32991191ada2d1415588fd042e1ba2091c1c9211a0de40cc86ba823b20d40064005800a059437440e98c960a4c03540e190720a8206ed01703a5036641c8a9c813301143328aaf199e2a7a044c5a90cce1aea024c83515c62c2426886770bd900de0d08abe804b44cc0f68025006e0124070861316de0d3c0ad81fd279602248bb864b0caa179c24b8819008a026441c86e71551026603d83c103ce465c09f86e700822cb4539920b04cd0226024815b006e03845b7834f2796048c32582751ada1954329884301a603a45cb88351f59021e2e78a310f8a1d3a024cb6f1ada050401b864b1ada09d405d804900a6206441c82b280a701ec10c88fc809300dc09188430ade02242f085e5017609d4325802503da034c04384e7009201043fe853880933e8c41a8acd2402298201bc02516de00dc070861319f207f42f3849723bd00de06c80dd1032037432580bb008a2c7c0d08a591d522c02013c415209e10aa012c1ed013245dc3258d6d004e206407082e904ea205c01293ab1d124c8c80d8036804b35b40138cf903fa0264024881703da2dbc8bb864b0ef6206407082e9021a15bc15e865504ea01ec5cf86d903f6003c20a816b0afa02a46ef86e50dce00947d183590472014c5638169156d014e26386650cd6082c029402781b2026440c8026813335b402481230ca6195413a864b01a6026407080e9020f20d413740e9973e0aac0fd82170d8205ac14b82b68133026406ccb6f028235b204cc049013235b43bd856f0112121c05d864b04ea07b440d8fa301b220d4a0486b6813335b43bd856f0112021e325827501d235b432a812301a6021c0f58b6f04a2041c221816f036d021e3748e2721d61544152800e8093037440c80dd22ee01240708d6d0ca6192c2e8865504ea2c7c0e981fb1ba643e4378843f10ba217c0b580990b46132c3524049809204740e9404981ba206406e8027a2ee192c0248275004e0c141a6819f0cca096c0854027a2ee2dbc32a8d6d04ea041436c80870112205c094802704aa0a3c16783c1209e10fc0b54141869e086c0a0411d96de194c6b68105044103763fd827481b330c4334866b0cce03645668a61167a07246638117023a03b428380dd0e0905060a0834e844349940a0c22102810c86332866916110c1630e8aae85cf205c02e42518eda15bc09188451ada0944094808702810ade3749100853b2b341c28a7e83db0b9c0038361053a005c15b81ed00190ba620283b485cf001c1b0829d06de265215bc00706c20a7415b8361000e0a7404842b786de364214ec3f51f9108d615b938701ad06ce3cd8be6835329fc4ea8d411d01069617b8d6c82bf19ac0ee4157883a)) (q (ReplayFast.packedGroup 6 0xa3405e411b803a001c069818680bf206c02f40f390aa25cc7aa8425084616b4094405f81e6045c02f811b000e01ac0b191bd19b5058e00e800701a601ac41a813502c2058c33985ad12e5058e7568bf119b619d44ac802d884200b2079c81b01e504ee0cb897a81e7046c003806b0f421e7c08b805f003a034c0798afd084220d41b794671f9a409409a899b1fd22a3a079cbf1000e01ac3d0879f022e03cc3ad87590fb2021a079c00700d6045c7ef87a10f3e10841b782a3109a3d5437286e306b63d9c108810501e6074209ac28d04e63a9c60e405f8236045c00e800701a601ac0058aeb00be047e4c5842106de336c60b8675030e2a1c756802d916e00b41ce816280bf002c575811b0016001c035801d022e206c02f8ae481d30b6435d405f8f2e19bc41b8aa111fa1e843cf898b084220d41b79467017a0c4c0e8817101d211b402f811e8237001c08d881b1ed1046e40d86fd000e051c58181d70bda027e2c5809e822f001c7ce806a820b3d5479a811a80a3001c58f401d83a6001c03588350039013e1fa8848803b001c069801d00930bec1468786803b001c069828d04e64464424810f00161d540d3807505be44640de4007800e09b4012901704dd001e0248051000e10ac40d801d13e22cf495d8a7e803b0074027811703a60146028810508663c5409a81cc80a300740038605009e04ec0c5801b00a208d20c5cb45158a2cfc09d801d000e18144018b348277206c003405187ea002c3988865044a039ca228bf9078247543608bff00a207e4007828f036217f428c8be304f61bea08bc7310ad1043e0058aee800f013c00e810f0036001c4328234821f013c00e8099021e045c56681370e321cc47d64137956a029461681371535045e4f8810f809e02643b986df003a1404358800b107a09b409d8105004a2cf45668af716962c2454d8ebb0b96253c5e981d112722524219879707ce0bf43b485b72669041602787730276007438c865d185a12f488c856913aa13aa027c049020a0dbc0278105804a2b32027c04f034227c4027c025166607ac59e8099022e002c57b89b3003a076c28086b1282207b40278bbb1996016453f81af15363aec0fd810501de0c2c0c8841f06b6043c07580f3031608441c7800f0dce1d5415881fd05c635aa0fdc70119961b4c26c87590042402a0d7c00b15ee06bc5c586d083db0094599801d0132002c0ed81eb167a504457b89b30a021ac43cd81ed01de107c1bb85bf08ce0d6c22c82c5048603cc3ed82110dc507b60058af702e23aec5b6813b153507ae40d811683b700945a5413988b2422c22b4117804a0034566836f027200940058b3316962c2457b86b1022e178c497875b0eb2076a0f3c57f0b0217b20edcab5159a26cc2159025193a03dc090812511de23543e58c7f0bf5045e0128b330272076c0058b4b16122bdc00e85010d622b344d9842b204a172c08b875907cd076e0058b4b16122bdc77881da81df07440d9805f01dd076e56689b3085640942e58d71099e06ca09cc025159a00341b7800b003a02640128acd16962ccc09c8b090752002c5a58af7159a26cc00e85010d6209b44d68e5303b6045c33b85e3125e17b423680f70b0a238c0a8862a83b7002c57b817116da175c09d80cd153504e65848af70a023bc44d986b102722cf43ce8e530b9607440779025082a07365cf8d6a820b016c08241b383ba0744090846d192d06a62118311205240ac02d8322834f2cac5778a930dca0b0c37140ef927203ba09dc3f504be13aa00ec01d00930094006401d8016009457b85d5003a026409d8773092e1bcc40d804883432ad441c826c803b0094584800b16962b8c04c813b003a2cf43b981a1247e20ac3a541a1804a2d2c04c813b003a1dcc379804980ce351c6b5401d80162bdc00e826d0baa2c2457183490dfa1dcc5668497190a34940fe829d14fe012418a826104ce0bbc28484650fc900760058af7159a00748908ab50e3629fc73881cd153500760058af715c617543b9800b15ee2b3424b8c851a4a07f414e8a7f062a099c284801d035105b661984d503fd04ee012800b0a3d04e637e826d135a09da094c1d1073a11b43f1411787ce0e743ad810588761f92077c46d0b6e0e743f340ed8cfe40fa074c46d0982048205ecb6d03b5027e2e58d7108bd02665a28025906a09b200ecd6b0bae089c18d400b804a00740058099097e25043b9812d0e9a1e5c06381388133002c3258129102e206402e80b1008a037c69580a08017026400e800b158a02f44ca4099804a002c04a8161003a026407484bf018e03b404f8773190a20a40fe8c7915562abc7fc8a6481db34543be8d6d05ba069a074c099001603a40768819008a20e44f58aaa81d3002c0b68044813f074c04cc00b003a02f404c801d0016444c074809f018e011436f883d1ada0af440c8b35160219940ad943b17a61ad459f85b3134629dc4f183ab0f3a32ca074c01d001602f456d800b01da03a488982bb008a19946958ccf166d03b640b800a81d3002c00e8099017b19e409d8d6c8133192c58f40899a4a4c4a005c00b05262b32005c00b0132007407480250c9609d441a8ab524661cac63c81fd185a2d12005c01d01d21df46948275013203a43eb8105004a058441e81a103660a4c4d98ae3167a002c0e48089129e) (ReplayFast.packedGroup 6 0x4a41e28004800300740238027185e08d4000876d0fae001c0058009159a2bdc5938a7f0baa1cb424b8c851a323cfc0fe8b3d0e5208f4571826304c21414284830d0e0e019435a402780020074005883d009a20e4013404d80361f5c41a89b3159a2bdc59980ad1535009e000811d000227f40008047000e002c1fa802700122b3457b8b271976175c53080bb0da2488c9e583c10d5e060c0a582a6804f00741fa80010fae001c005883d001226cc5668af7164e2ccc333866b06de17542eb8ba9095202ec368834b00a207f437283c9099e423c01381c927960e445304009906a0002002c7eb17b9000600280fd001600740238001000a0024026944d001600740238001000a0024003804d04661cac41b8136809b001c0b0842b008e00743eb800b156a25fc54e8aa1154e2a047f48ebb201a0d6c0698aa310362aac95d894f0486299403f872b10aa44843d185010452094c0cc89f48013002405287291c2a08bc91f84fb00990006000800d012200161398047003a1db40029119016501962c68092809b0a3403a4001808e00743eb8007001620f400089b3159a2bdc5938b3306de013459e806508562ad4267869b13a2090c04f8081078e03d2040ce530101027e0e383cb08ad020610283c90dc901961b789b3107a0ea405e8a9b1e6e44144618e5302550136023801d000e01b404f80e924650006005804d01da00042159351132a058409d883715522a045558359099e090c0194001801601340b0813b107a0ea40008ab915822a0c016d10500590006210800713be0074076804d02c21f5c41e80c90002011c00e876d000a1f5c0698ba706b6253c075807f10aa1e5c0328a09171602e203fc6730cea05cc04088e1122204e40e480f2800304ec5948a911ca6034c1ac835b1e6e3fa409083c911ba23ec4a888a318de042442a842d00fe000412341098cea03ce7a785d68193001c4ef8047003a1db400280ed001601340b0813b0fae2bac5768dc7174e133c4a780c90d6e0d9442a81c1039217b43cb87a30416019450480a88193198c339866f0cea03240b9855f211a238488c80fb02ce09a412780a881db001c0268161003a03a421587d71f3a20dc069881b154503a6023801d0eda1eb414682b8809b011c00e80bd1b22007402380bd0856002c00387d7013e4d4419b883d1f3a20dc554897f15560dbc95d8467048a394c26780c910aa3d543d182d9009903263398675019102f63b6800507ea02ce1e0828d04e64f5a04fc01d008e1db400387ad02063fb4032874d045e3a9c1468295051202f415c82a905a20a94221834f001e03540598185036d011e4a087fb03a6001c00e87d7168a2c7c9b581b501a62c04023881b166a027c95d8a7681a719bc07688550bda3bc46b8836508bd000600080fa813f01243be810904b20a1c42291d4808f011c4a0406b927a16e202fc28d04e617542eb8075057a0afa023c047168901460e3817b061e116c22b893905d60742026c323025642a2023cac50016001c023804d003a1f5c57781d313be3d544d18b2b036a4dac59a8e5310aa133c21687a3257604ac035404d808e206c37e801d0fae2c040da936b0bda027c42a4047958a2cac005801d0fae0144023805f02c22bbc337883d109a268c549804d1669017e02886730cea011c005800715de20f400e87d700be00743eb936b1656268c0da8b35099e2eec4a78e5301930204035c2d9122204e202fc3371656214c33a86730cde06d459a87a500be04340c985d680bf133c3398675037e24fc040894b14b20534846830f0ece31aa023c81b24fa0142011cee104e10076003806b106a008c003806b0122007400380d3022d008e00380d300d6008c023883500923642023c00701a6007401180870f2e002c00481610ee62f740c783c500be01ac7ce8047106a20dc0249351155e25fc54084091e6e0af416982dd09ae1f343e9817d05ca085480f40878ee62f740c7832a8047007400380d300d6002c41e802313062ae45638ac1106a04d40b08a8300b751fc41b802d8192025a011c05f003a001c069806b001620f408d816118423e7409780e9023e00b45948a8f1e6e016c42a897328c2109407985ad03ba08541ce802307aa269202dcf370ce619d44288fe9010e0c44264805b0755021e0438f5f0ba903ce2d9901e810f266c1ce933507aa0a6a016c83d0016001c035801d00be046c0b08f9d01a604bc074811f18423ab40b185e901e63ab461086730cea00b433a86731d5a20dc6108a910e06303402c81a9037e021c49885b50639047e08f8aea81d33e746108af1165a2cdc54a80e90bd2336c026c7010ce6394c5d4804d220a04841e4892b04961b8a074caf1028e2c0ca30904301d104be003806b003a017c069812f0f3220d441b8117155504be003806b003a034c41a8837155e045e146827322323072074c14716062e647aa8e53220a0664074405f803a001c069806b0016045c02f80090d221c6438d823302521e5c41a8049155e344c54e41298ee61d343a589d5247e321202fc117000e002c02f8ab9158e2b0400e80d300d620f40c38835106e04d454e8161150604bc09487c30f82003c12c816502ce09cc3a18749223213aa097cead1306042c55d8cc1171a519c79b8097041e04ba0c3c05f000e00740358797106e2a7441a812991fa))) (q (q (ReplayFast.packedGroup 6 0x2bbc79b8b9b166a0cf40188b0114ee070c26d82088073007400080450012004c4368051163d00760058007000202540b08019008a007455c8ac703762e6c0138ac3009a00e406c404783ea00da01cc0450752260c01c8819157500e60e184db07ca03fc01c401d800e000404a81610032011400e85d5092e1cb46378f37264e009c00486df1096011c64281fd067a0f54029806103760f542eb80c50e5a253c10a8253198a1af4665844f041501860dd85d50bae0314637804f04ee00dc7af812080a70004003809502c200640048045003a175424b8027264e011c64281fd067a0f541e28c790ee6175c062872d1e6e212c59b8aaf129e2e140298ccb043a15f403d800e80a7019411486b70d6a160c16c40478baa175c062872d18de3cdc59f81bb166a253c41c81dd03a223940ba8047020a08544f186650d7a3d7c2b3820b08a21f9a00ec009001600040228007012a009c00c8161264e2bb4577877315e220e45508053067a07f46428c2d00c21e5c3a58077247e15ac3989119077a105400e40618e06049c8e58731159d014e0058001008a001c04a8027003205849938aed129e2bc41ea81230cca365200cc001008a00647d14051904a0382026c66b13c900de46e81dd01f63e3a019c009000e00043b987bf0112321200cc00110de002441280e100890026004800100c6002400c80270002002c06b8007012a02dc02e801b01363cdca0880db01ea1214a3f8b9b0baa0f1c236821105b6240412189ba8013001c01b8001001620f4026801302c20254022813b102e002479b803315822c6c5968b290bae1cb40dd894f173617540b981dd11d220e40ba80471336094c091849d1fce090c33282cb0e09011e1ea833d040632340fa848b0c5500ce0048f371ca600cc2eb85d5090a0e6c45582cc8067394c79b8fa301ca175c396806117361754019839b129a1284372876703760f444b6841d047e119a004cae915722bac5768af1008e0504004894f038e056c45b83d70d7a116c0dd841f0fba1f7c0ec87010dc62f541254009929e011c0dd81230cd600240e8821502de1af43f3823b08a2114c774833e809f06ec2ea86650386406c5e4822900d10136003803700020254022800b103205845778bf11f4601345628b2b1602253c0ac404d9f46268c5628b2b16022ea42eb85d51736199406684a909420b6c2f6833d07aa331409281e71fc9011e10783d519dd00de0008045006e038443782b4806f000440c8027000e000404a86b1008a002c06e8c2115de3cdc59f8b2b16022cd40b689ad28222f4c0778ac4800b21bca3c8407000900a624b813c800f000440c80068013199c0af4007800e0004022803700520c5c00380010142035c0a98b8d01160fd4004861f016e08d40718315008e153c40b81fd1fee0172014c007006e037c000804501ae054c00c804d01c6011c00980b7004e017406d941100521d6c091402980ba504405082c119661e6c2f7802904021b92026c007014200dc000804502a62e340458317000e002c04d83f51716488a023c007128100de0038001128221bc32b401d95da4aec53540098002002c0bc4007800220640008045003a001c0048773102e14a400986df006e02947d185d70baa125c1168c850a7e089411a8067264614040e1802b198a199461d8489032a02ac813862b02ee12b441c815111d6249a01bc001008a007400380090ee6205c294833707520fd45c2805300f62d5c2a78219001e087c11285d70e9601dc2a88547015202ec29f8bf900ea039c20a8171021a033c46888e31f4600dc35b8a290c5500de3328fa0803b000440c800b0002001c004881715da14a40098ab906de2bc4574898b008a2b940e1802b0cca2f4c26d81811baa4c841b88119154229ac1fa83151206153a004c1d3004e043c003800107ea34545ab85d701761b440fe8225166a2cfc53b823d176d001e0008045003a05a400e80070002002419b8045001600dc06c8001008a004c7d188190e5a2fc4023815710722a8c332802b01ee079404140478baa12842eb8ba902ae06ec3ff8d11038600ac0ad80f701a100de1dc8044803b001c000800900260cdc022800b003a2c6c5968aeb1032175456085d702ba2bf428086651a22056c5e4822905c100760008819003a001c0238abf000200240098045158e175c0dd803702162aec013810d0d6e519c561817728220922023c0011032007400080090026011419b80470bae02ec36881fd004e175425085d717e2394c5d486e5009a013c58181bb0eb6030c2668700809f199468881c3198a056c5ed8f030302033c38188d70fb201aa026cba9166e2bfc0dd875b0cca070c3d38104808f001c0b58000804f205c000401d80020024003800b15720074009836f15e22ba44c5804515ca1994a338ccf005603dc40b8aed0292020a00ec81900010026000800910da074c00ac3f5009e300c9558183035900265958007000201140058b3f1f46074c1fa8ac515de06d43968e530bae02ec0dd86d103fa06b43728ce10eaa013c0c1844100e600249118a59029a42949af89e2801308ac9e582f3087e413a003c00110de195c000947910de101c0e9800584fe01141fa8d6b05aa306c82783c1087e005405a40018002011c013801d001600245668af71536175424b8c851e7e07f4394872b19de) (ReplayFast.packedGroup 6 0x2c9c4d9860910362cf401d910528221d64090900b017637940a181b901d64d5435b82ad0d7900b613a802b8016005c54d802b14fe006c106823313660004225883d012d00ae00b8a9b003626cc000844b107a00ac57b8f370bae03142ea82db1072025a015c001072e005c0058b27169600fc5848321005603ac01386130096378c0a240278642333c57140218016005c5308b331536006c0108af70076032c805402184ea005c5308b331536002c00d8b271a2231bc5848af7004229fc013860112f9009e000881b0389008600b800b164e2d2c59989b304ae0bb401d826f0eaa0004225883d07520b340fe8d6d0556078a00bc027002e0084016804123f200041c6827325290106000838d07fe47e40f48f97252a06b4623808f00e202d2016c017000200841c683ff004e2dbc41a803904e213ec113849706a202ec2ee93508043008459f802d05260104010883504e20af400d813b15262bbc021866f1602206c02c40438d6a1adc2168377081a0852020c835002e00040138031004247e400d8293027600b40008017072e008441a80270092073c138884305ee088c19381e303f20a2c0208a931736491456d8e7d166a333c3f28511199619d461c826a805b00b4010c835004e00e48fa8027106a00e43b98293002e002c010823325422994021805b1a5e1972028c001078a2fa419e84bd0279010e01c812922421c2403340398ee60004138827300a100860008397004200c60ef827080430074000877305e2448438d923127da16d4018802104e2088c193940526964192018c041050230ac289402180022fa42008475008608bc14c92db0515005e0108b3f052600840058a5b28de2bc4013802f152a005c53c883500ba206c5578155166d00be06580391a75008601382930042018441a91f900020ffc017803108d20ef4a228dd304e10186000802107fe002c0138835005309c4113854e80430a4c4f780210526002c1198001004e1dcc41a8e3104e209cc0288a650052016e0538b7080a306ac12e806e805308cc01492a11502291c66980cb007307f42ed8c8480530a3401c4021804e005c005802100520a4c58f927d00a100a600580210051014e3b98001105206940e24021906a009c010822304e10086005805300b60a4c0288663103620d432d802703a6000402480210e62210c13882731ab20c9c9c5825505fe11a43c54021813a210c13986f9098648fc247802080a300048fc8051039d016e0168053804e014c02d822300bf20d4138405b804e016c3b9800b190a30b4398809d247e4d8c3a585a10b3e20d4010c0210bf9016e00083930389014e3b98d2505ee15dc181807480674f2c06a822b00e61d44153824e805b002c58f4027804e00cc2fa4027806600b400083ff004e00d41c6805300020ffc8494053906e2a844638a9e805b00cc00d8c1500a60004225883d106e2a040168aa080a727dc019c033165600cc013800100a6016c01a8f9726de07f456d8bc715dd016e1d4801b182a0004225883d1526478c04b40538066009c0008053006a3e5c9b781fd03e2073a029c03300360ea40008c15106a09d40e7844b107a00b4549403996da00040818273035601d2013c05323ea00e40058053004e20dc532881b014e490a029c0530072002c58f8a5900b2206c68d8b0080b349149e140538526014c41a805c80a7016400580390526014c337805b00f246f42498ae480b7018402d8a5518de2a3a02dc0391c6230c41d48001089620f402f80610072206c02d406180720a4c535881b03362eec576405980720a4c41a805d00b22cb453c8af1152a4cf452d405d80020fbc09a828d04e601d41558b9f078211a449a4059852600e47188c3107520004225883d00b20174030805f14a901865c68a6d15124cf457e405d80720a4c7188c3100020ea4225883d00b2206c02e805b00bf29140428a4280bb2ca43cc938480b7016c99e8eed17762a4202dcc6f14c501666188001089620f45758a87271a025a029cb1b15d2294c546933d14e100e601c91f50072002c013800b0072014c149881b27da19cc33a9351106e30845548a4715561e64a08870300b242940d94053807247d40058039004e00e4005829327da20d49a888371552291c1bc881b24861e64665805e8073000401c838b052600cc0184039807247e401c8b3f00722a4c149801b007200040e7813b0002112c41e805b1655014609d801b14b22a4c2168c6d19a60de41648472807300cc1498837150230145504033906a0072018c00107fe309c17a8c46801300245954029906a0074013c13f131100860518166803b0004146827316da01d4155831e80330004329808c802300041c68010802f00041ff8d7a801700044138098801331ac56d4007904e0006000801d00c6007400080d7000e0254013800b002e0f1c004400b804e0064004c0010016007404d80d70012001c04a85d5005233ba00cc0090002001c04a801d01ae009c1ea83a90016026c00c8f37016e1ac406d86df107a17542eb8497067600cc02e80310162128c24c812102560eac0108907048607cc14f807d098a3222018c0090ee61bcc0038001008a002c398812d0522135c2b686f11d920a9a013c941003b007400480011a2a063c1e2877d0026009c003809502c2011400580390d620a9c2af8d631032)) (q (ReplayFast.packedGroup 6 0x2c004800f000200446348005001a0404048400f800231a401040098016003c0048013001a004400b800b0012004c007811c802700041ff8d1500410026007800100160ffc0a7800d0122004400580090002004c09a805d108609c4146838d1f2e086c0198c468027002c007800107fe053c08e40119282003e0058005000204540e98001022a221c00a400b8016000400c800b0002003c02b8010801f2504005c00f0026007400088870efa002c0e94013801e0004634800f003e003c000801b0262004c0e9401b8002006c004844b107a20d459989b3153629fc57b820d0baa041c25483a9059a1b9200ec001110e00245ee878f17d1002e6e280008013000400489c90002002c004877d0e563ffc443832d004e30441b6400980020024003c025000e11345a24009804a002c004801d1612004c580401d8016009400e8023000211340058025003a2d14011c001110e00246348115002601b43b68a9b164e2cf4190931f173200f4571401d804a00040058887008a008c2e6801b168a0114000800b18d22bdc443802315362c9c4d9800d00da00742ec8ab502b209142138358804b20d400f800b800a002c4a04021800a00041ff814e80170014000800b001a00660228131062d002e002800a8013000400c8887065a206401080090efa1cac3488fff004a009c01e881b0051009e00088870efa15cca3140258002221c39586910efa0a0c4e280268043000444383ff188a2fb2004c001003231a440c802100122d12010c0191032008428f80098032002441a800101f2221c1784009803220640048021168a006440c881b004a002401080290f0a017a014c001065a1cdc4438c1117d201543ea8481060e068a010c001065a1cdc4438c110685002640c8021005220d457780010032221c1788755001100a60008019110e1db441a82f0804b000400c802918d20092014c00103c20e5c1094025803200040f78819004a0082013c001065a221c4e587d51ffe0c1c2e48be91f69008654d8af7015e320c530401f8002221c178878504e1006640c80050022250200bc03901210046002800d001720d400e8090800b0004005804510e2003c00889c90cae0014070401180320004005800f03ee21c40228017054e06240088021003e2c7c5598a58803f003c00084e500150066000800b001e07dc5e7838b003208c403a40198002003c1c58984801f000400588710032003c013801f14f22cdc5dd8b3f0f2e021a00fc00b012a000400c89c9004e0634010801f0dbe01142258fa300562bbc79b8b9b18de00b4014402b80160254013818d001e0064000887117ba1a440288066805306ec2ea8ccf045200a2013c00b000200644e48021004e2c0c0a38b8d14b62cfc000801f10e21a4404382190f9a09f409940278016006400089c9003e008400d86df012a01147d18027005600b63328b0080571ad42d98ccf0376112c5778c6f1e6e17545cd80298d6e013412481cb1f1e23b447788db1242222c07d40278036000400f809510e22f746d787cc8043206400540198032002c00080450262055a00cc017001e002c00c8007012a011440c8aef1e6e2cac5808b351ca62f4c4d6947f2822278a00cc00b0032308400d8001012a01142258131077205a472980f503762e6c6378f37009a008461d83e3006d008612484e328220f3c555401982d6002a00bc00b00024394226400f902e002e0058017004e000400783ff003200a45a24019802e006453f83730056002c5a58af7004e1b7c00780010bae175424b8021167a08f45a28ea5190a1bcc0fe806704c600d40888a6080432c9c57b86df0dfa013c0104027802e2d2c599800f0016006453f837300562bdc013802d167a00ec11e8bbb0fb609cc13081fd0dc20b1a016c0170002003c016803514c200ac57b8b33003229fc1b98b4b1366206c5848b8d01e22eac72990a50be23e3c0ce8264805b005c015851e804f002c00b802b15ee2ccc00c8a7f06e62d2c0078b27136600045d485d71ca62b8c2ea81bb006a128453090a5017e009c59e803b28220abc3ad866b08e5009e0138a60805709d400b800f00022d14080826e8033003c000838b002e00641808af68033006400740279a22008640d8b08801f005c5a2800f002e002c0008773005648cc01c802115ee175424b8c85052227542b684d7054e09e47644021802e2d2c005802b14fe003c919803900422c9c000803f033e009c3cb80c717762cf2015c021021a003c3b980171536006c0058b270002112c0298af7005600c43b980390016005c0298b2716962b8c890871b04e20a346678d470cc648fc62e8b5f02ce3c54857402b969626cc79b85d70baa03140dd804d092e34943798b3d0e622b8c2da84991a561af40238241049100860078773002e2a6c005800114c200bc57b827500a648cc06083ef1ada194c155806f09ae09e414b817f16fe362c16b847a801f005c5a2801716662a6c005801b13660004225883d001e29fc1198084801f002c00b8b33004200b457b802b021a2d2c54d801b164e26cc000844b072e007455a8ebd17522b8c0258041161210a40898e53167a1c94126804300921d543ad846d0206138c805800f1ace02ec0ea81d11b4a03ac7c740498bc609dc3f1404384ae0c2c61c9087057a0f32020c04b156a3af41cb8b4b1666) (ReplayFast.packedGroup 0 0x18001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h44 h52 h53 h58 h59 h61 h64 h91 h110 h122 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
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
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2904,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z849,Z3980,Z849,Z849⟩,Z1522,Z2251⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3302,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z993,Z4049,Z993,Z993⟩,Z1637,Z2404⟩,⟨⟨Z507,Z3517,Z507,Z507⟩,⟨(R u71 Z1152 71),(R Z4127 u53 53),(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1799,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z667 70),Z3912,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1391,(R u7 Z1967 7),Z2792⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u123 Z3083 123),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z882,Z3998,Z882,Z882⟩,(R u27 Z1541 27),Z2271⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3318,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1031,Z4079,Z1031,Z1031⟩,Z1701,Z2424⟩,⟨⟨Z555,Z3633,Z555,Z555⟩,⟨Z1194,Z4143,Z1194,Z1194⟩,Z1833,Z2680⟩,⟨⟨(R u7 Z706 7),Z3928,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1423 u91 91),(R u71 Z2004 71),Z2815⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),Z141,Z141⟩,⟨Z911,Z4014,Z911,Z911⟩,(R Z1581 u91 91),(R u110 Z2361 110)⟩,⟨⟨Z427,Z3378,Z427,Z427⟩,⟨(R u6 Z1063 6),Z4095,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1736,(R u110 Z2463 110)⟩,⟨⟨Z576,Z3750,Z576,Z576⟩,⟨(R (R (R Z1293 u25 25) u58 58) u154 154),(R Z4159 u53 53),(R (R (R Z1293 u25 25) u58 58) u154 154),(R (R (R Z1293 u25 25) u58 58) u154 154)⟩,(R (R Z1875 u5 5) u53 53),Z2698⟩,⟨⟨Z749,Z3946,Z749,Z749⟩,(R (R Z1479 u89 89) u125 125),Z2043,Z2844⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R u123 Z3254 123),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R (R Z973 u52 52) u148 148),Z4031,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,Z1616,(R u110 Z2381 110)⟩,⟨⟨Z463,Z3427,Z463,Z463⟩,⟨(R u70 Z1103 70),Z4111,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1769,Z2560⟩,⟨⟨Z618,Z3868,Z618,Z618⟩,Z1375,(R u6 Z1912 6),Z2770⟩,⟨⟨Z784,Z3964,Z784,Z784⟩,Z1500,(R u110 Z2156 110),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2908,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z856,Z3984,Z856,Z856⟩,Z1528,Z2258⟩,⟨⟨(R u71 Z308 71),Z3306,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z997,Z4053,Z997,Z997⟩,(R u1 Z1644 1),Z2410⟩,⟨⟨(R Z525 u91 91),Z3545,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1158,Z4131,Z1158,Z1158⟩,Z1812,(R u123 Z2625 123)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z3916,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1395,(R u7 Z1976 7),Z2797⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3096,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z892,Z4002,Z892,Z892⟩,(R u27 Z1546 27),Z2276⟩,⟨⟨Z368,Z3322,Z368,Z368⟩,⟨Z1037,Z4083,Z1037,Z1037⟩,Z1710,Z2430⟩,⟨⟨Z561,Z3642,Z561,Z561⟩,⟨Z1202,Z4147,Z1202,Z1202⟩,Z1838,Z2685⟩,⟨⟨(R u71 Z721 71),Z3932,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1428,Z2016,(R Z2830 u53 53)⟩⟩,⟨⟨⟨Z164,(R (R Z3206 u122 122) u125 125),Z164,Z164⟩,⟨Z925,Z4019,Z925,Z925⟩,(R Z1586 u91 91),(R u110 Z2366 110)⟩,⟨⟨Z434,Z3385,Z434,Z434⟩,⟨(R u6 Z1074 6),Z4099,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1745,Z2470⟩,⟨⟨Z580,Z3810,Z580,Z580⟩,⟨(R (R Z1317 u89 89) u122 122),Z4163,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,Z1883,Z2742⟩,⟨⟨Z758,Z3952,Z758,Z758⟩,Z1483,Z2051,Z2849⟩⟩,⟨⟨⟨(R u70 Z274 70),(R Z3261 u125 125),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z978,Z4036,Z978,Z978⟩,Z1620,Z2385⟩,⟨⟨Z472,Z3446,Z472,Z472⟩,⟨(R u7 Z1116 7),Z4115,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1775,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z627 u69 69),Z3897,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u27 Z1379 27),(R u70 Z1935 70),(R Z2778 u53 53)⟩,⟨⟨Z790,Z3968,Z790,Z790⟩,Z1508,Z2170,Z2886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u123 (R u121 Z3026 121) 123),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z866,Z3990,Z866,Z866⟩,Z1532,Z2263⟩,⟨⟨(R u71 Z312 71),Z3310,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1001,Z4057,Z1001,Z1001⟩,(R u65 Z1673 65),Z2414⟩,⟨⟨Z529,Z3550,Z529,Z529⟩,⟨Z1172,(R Z4135 u53 53),Z1172,Z1172⟩,(R (R (R Z1824 u44 44) u52 52) u164 164),(R u123 Z2640 123)⟩,⟨⟨Z686,Z3920,Z686,Z686⟩,Z1415,(R u71 Z1991 71),Z2803⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u61 (R u57 Z3111 57) 61),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z898,(R Z4006 u53 53),Z898,Z898⟩,Z1558,(R u110 Z2311 110)⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3351,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,⟨Z1045,Z4087,Z1045,Z1045⟩,Z1721,Z2435⟩,⟨⟨Z567,Z3651,Z567,Z567⟩,⟨Z1212,Z4151,Z1212,Z1212⟩,Z1843,Z2689⟩,⟨⟨(R u71 Z729 71),Z3936,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1449 u25 25) u157 157),Z2023,Z2835⟩⟩,⟨⟨⟨Z190,(R u61 Z3227 61),Z190,Z190⟩,⟨(R Z948 u91 91),Z4023,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1595,(R u110 Z2371 110)⟩,⟨⟨Z443,Z3412,Z443,Z443⟩,⟨(R u70 Z1089 70),Z4103,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1751,(R u110 Z2474 110)⟩,⟨⟨(R Z601 u5 5),Z3820,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1321 u122 122),Z4167,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1890,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z768,Z3956,Z768,Z768⟩,Z1487,Z2063,Z2856⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3294,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z984,Z4040,Z984,Z984⟩,Z1626,Z2389⟩,⟨⟨(R u27 Z484 27),Z3471,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u7 Z1129 7),Z4119,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1783,Z2586⟩,⟨⟨Z633,Z3902,Z633,Z633⟩,(R u27 Z1383 27),(R u70 Z1944 70),Z2783⟩,⟨⟨(R u1 Z798 1),Z3972,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1512,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z2893⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u123 (R u121 Z3037 121) 123),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z875,Z3994,Z875,Z875⟩,Z1537,Z2267⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3314,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1005,Z4061,Z1005,Z1005⟩,Z1695,Z2419⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3610,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,⟨Z1186,Z4139,Z1186,Z1186⟩,Z1829,Z2676⟩,⟨⟨(R u7 Z695 7),Z3924,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1419,(R u71 Z1999 71),Z2811⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u61 (R u57 Z3124 57) 61),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z903 27),Z4010,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1569,(R u110 Z2357 110)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3372,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R Z1054 u69 69),Z4091,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1727,(R (R (R Z2459 u46 46) u64 64) u176 176)⟩,⟨⟨Z572,Z3689,Z572,Z572⟩,⟨Z1280,Z4155,Z1280,Z1280⟩,Z1849,Z2693⟩,⟨⟨Z739,Z3941,Z739,Z739⟩,Z1468,Z2034,Z2839⟩⟩,⟨⟨⟨(R u6 Z259 6),(R u123 Z3243 123),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z952,(R Z4027 u53 53),Z952,Z952⟩,(R (R Z1612 u64 64) u160 160),(R u110 Z2377 110)⟩,⟨⟨Z453,Z3420,Z453,Z453⟩,⟨(R u70 Z1097 70),Z4107,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1758,Z2480⟩,⟨⟨Z610,Z3854,Z610,Z610⟩,(R (R (R u27 (R Z1344 u25 25) 27) u59 59) u155 155),(R Z1901 u69 69),Z2765⟩,⟨⟨Z775,Z3960,Z775,Z775⟩,Z1494,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z2862⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3298,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z988,Z4044,Z988,Z988⟩,Z1633,Z2394⟩,⟨⟨(R u27 Z493 27),Z3491,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1144 71),Z4123,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1795,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u6 Z647 6),Z3906,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1387,(R u70 Z1950 70),Z2787⟩,⟨⟨(R u65 Z830 65),Z3976,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1517,(R u123 Z2213 123),Z2899⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2905,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z850,Z3981,Z850,Z850⟩,Z1523,Z2253⟩,⟨⟨(R u71 Z301 71),Z3303,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z994,Z4050,Z994,Z994⟩,Z1638,Z2406⟩,⟨⟨Z513,Z3519,Z513,Z513⟩,⟨(R u71 Z1153 71),Z4128,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1800,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z3913,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1392,(R u7 Z1968 7),Z2793⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u123 Z3085 123),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z884,Z3999,Z884,Z884⟩,Z1543,Z2272⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3319,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1032,Z4080,Z1032,Z1032⟩,Z1704,Z2425⟩,⟨⟨Z557,Z3635,Z557,Z557⟩,⟨Z1196,Z4144,Z1196,Z1196⟩,Z1834,Z2681⟩,⟨⟨(R u71 Z714 71),(R Z3929 u53 53),(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1424 u91 91),Z2005,Z2823⟩⟩,⟨⟨⟨Z161,(R u110 Z3198 110),Z161,Z161⟩,⟨(R u27 Z913 27),Z4015,(R u27 Z913 27),(R u27 Z913 27)⟩,(R Z1582 u91 91),(R u110 Z2362 110)⟩,⟨⟨Z428,Z3380,Z428,Z428⟩,⟨(R u6 Z1069 6),Z4096,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1741,(R u110 Z2464 110)⟩,⟨⟨Z577,Z3754,Z577,Z577⟩,⟨(R (R (R Z1294 u25 25) u58 58) u154 154),(R Z4160 u53 53),(R (R (R Z1294 u25 25) u58 58) u154 154),(R (R (R Z1294 u25 25) u58 58) u154 154)⟩,(R (R Z1876 u5 5) u53 53),Z2729⟩,⟨⟨Z751,Z3947,Z751,Z751⟩,(R (R Z1480 u89 89) u125 125),Z2045,Z2845⟩⟩,⟨⟨⟨(R u70 Z271 70),(R u123 Z3255 123),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R Z975 u52 52) u148 148),Z4032,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,Z1617,Z2382⟩,⟨⟨Z466,Z3441,Z466,Z466⟩,⟨Z1105,Z4112,Z1105,Z1105⟩,Z1772,(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z619,Z3870,Z619,Z619⟩,(R u27 Z1376 27),(R u6 Z1918 6),Z2771⟩,⟨⟨Z786,Z3965,Z786,Z786⟩,Z1502,Z2158,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2909,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z858,Z3987,Z858,Z858⟩,Z1529,Z2259⟩,⟨⟨(R u71 Z309 71),Z3307,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z998,Z4054,Z998,Z998⟩,(R u1 Z1647 1),Z2411⟩,⟨⟨(R Z526 u91 91),Z3546,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1163,Z4132,Z1163,Z1163⟩,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2630⟩,⟨⟨(R u70 Z676 70),Z3917,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1412,(R u7 Z1977 7),Z2800⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3098,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z894,Z4003,Z894,Z894⟩,(R u27 Z1547 27),(R (R (R Z2298 u41 41) u46 46) u173 173)⟩,⟨⟨(R u1 Z370 1),Z3323,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1039,Z4084,Z1039,Z1039⟩,Z1715,Z2431⟩,⟨⟨Z564,Z3644,Z564,Z564⟩,⟨Z1204,(R Z4148 u53 53),Z1204,Z1204⟩,Z1839,Z2686⟩,⟨⟨(R u71 Z723 71),Z3933,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u61 Z1432 61),Z2017,(R Z2832 u53 53)⟩⟩,⟨⟨⟨Z187,Z3211,Z187,Z187⟩,⟨Z928,Z4020,Z928,Z928⟩,Z1587,(R u110 Z2367 110)⟩,⟨⟨Z437,Z3386,Z437,Z437⟩,⟨(R u6 Z1076 6),Z4100,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1746,Z2471⟩,⟨⟨Z583,Z3816,Z583,Z583⟩,⟨(R (R Z1318 u89 89) u122 122),Z4164,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,Z1884,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z760,Z3953,Z760,Z760⟩,Z1484,Z2054,Z2853⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3291,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z979,Z4037,Z979,Z979⟩,Z1621,Z2386⟩,⟨⟨Z474,Z3449,Z474,Z474⟩,⟨(R u7 Z1118 7),Z4116,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1777,Z2579⟩,⟨⟨(R Z628 u69 69),Z3898,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u27 Z1380 27),(R u70 Z1938 70),Z2780⟩,⟨⟨Z791,(R Z3969 u53 53),Z791,Z791⟩,Z1509,Z2188,Z2890⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u123 (R u121 Z3027 121) 123),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z868,Z3991,Z868,Z868⟩,Z1533,Z2264⟩,⟨⟨(R u71 Z313 71),Z3311,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1002,(R Z4058 u53 53),Z1002,Z1002⟩,(R u65 Z1679 65),Z2415⟩,⟨⟨Z532,Z3602,Z532,Z532⟩,⟨Z1178,Z4136,Z1178,Z1178⟩,(R (R (R Z1825 u44 44) u52 52) u164 164),(R Z2643 u113 113)⟩,⟨⟨(R u7 Z688 7),Z3921,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1416,(R u71 Z1993 71),Z2804⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u61 (R u57 Z3112 57) 61),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z899,Z4007,Z899,Z899⟩,Z1562,Z2317⟩,⟨⟨(R u65 Z396 65),Z3352,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1048,Z4088,Z1048,Z1048⟩,Z1722,Z2444⟩,⟨⟨Z568,Z3661,Z568,Z568⟩,⟨Z1213,Z4152,Z1213,Z1213⟩,Z1846,Z2690⟩,⟨⟨(R u71 Z730 71),Z3937,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1456,Z2025,Z2836⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3231,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z949 u91 91),Z4024,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1601,(R u110 Z2372 110)⟩,⟨⟨Z448,Z3413,Z448,Z448⟩,⟨(R u70 Z1091 70),Z4104,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1752,(R u110 Z2475 110)⟩,⟨⟨(R Z602 u5 5),Z3823,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u27 Z1327 27),Z1892,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z769,Z3957,Z769,Z769⟩,Z1488,Z2117,Z2857⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3295,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z985,Z4041,Z985,Z985⟩,Z1627,Z2390⟩,⟨⟨(R u27 Z486 27),Z3472,(R u27 Z486 27),(R u27 Z486 27)⟩,⟨(R u7 Z1130 7),Z4120,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1784,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u6 Z635 6),Z3903,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u27 Z1384 27),(R u110 (R u70 Z1946 70) 110),Z2784⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z3973,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,Z1513,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2895⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u123 (R u121 Z3039 121) 123),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z876,Z3995,Z876,Z876⟩,Z1538,Z2268⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3315,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1015,Z4062,Z1015,Z1015⟩,Z1696,Z2420⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3611,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,⟨Z1190,Z4140,Z1190,Z1190⟩,Z1830,Z2677⟩,⟨⟨(R u7 Z697 7),Z3925,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1420,(R u71 Z2000 71),Z2812⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u61 (R Z3129 u53 53) 61),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z905,Z4011,Z905,Z905⟩,Z1570,(R u110 Z2358 110)⟩,⟨⟨Z421,Z3373,Z421,Z421⟩,⟨(R Z1056 u69 69),Z4092,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1730,(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z573,Z3690,Z573,Z573⟩,⟨Z1286,Z4156,Z1286,Z1286⟩,Z1850,Z2694⟩,⟨⟨Z743,Z3942,Z743,Z743⟩,(R (R Z1476 u89 89) u125 125),Z2038,Z2840⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u123 Z3244 123),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z954,Z4028,Z954,Z954⟩,(R (R Z1613 u64 64) u160 160),(R u110 Z2378 110)⟩,⟨⟨Z457,Z3422,Z457,Z457⟩,⟨(R u70 Z1099 70),(R Z4108 u53 53),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1760,Z2481⟩,⟨⟨Z612,Z3865,Z612,Z612⟩,(R (R (R u27 (R Z1345 u25 25) 27) u59 59) u155 155),(R Z1902 u69 69),Z2766⟩,⟨⟨Z777,Z3961,Z777,Z777⟩,Z1496,(R (R (R (R Z2142 u41 41) u46 46) u58 58) u170 170),Z2863⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3299,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z989,Z4045,Z989,Z989⟩,Z1634,Z2395⟩,⟨⟨Z496,Z3500,Z496,Z496⟩,⟨(R u71 Z1146 71),Z4124,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1796,(R Z2593 u122 122)⟩,⟨⟨(R u6 Z650 6),Z3907,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1388,(R u110 (R u70 Z1951 70) 110),Z2788⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3977,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1518,(R u123 Z2216 123),Z2900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2906,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z852,Z3982,Z852,Z852⟩,Z1525,Z2254⟩,⟨⟨(R u71 Z302 71),Z3304,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z995,Z4051,Z995,Z995⟩,Z1639,Z2408⟩,⟨⟨(R Z521 u91 91),Z3521,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u71 Z1155 71),Z4129,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1803,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z670 70),Z3914,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1393,(R u7 Z1971 7),Z2794⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u123 Z3087 123),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z886,Z4000,Z886,Z886⟩,Z1544,Z2274⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3320,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1034,Z4081,Z1034,Z1034⟩,Z1705,Z2427⟩,⟨⟨Z558,Z3639,Z558,Z558⟩,⟨Z1198,Z4145,Z1198,Z1198⟩,Z1836,Z2683⟩,⟨⟨(R u71 Z717 71),(R Z3930 u53 53),(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1425 u91 91),Z2011,Z2824⟩⟩,⟨⟨⟨Z162,(R u110 Z3200 110),Z162,Z162⟩,⟨(R u27 Z916 27),Z4016,(R u27 Z916 27),(R u27 Z916 27)⟩,(R Z1583 u91 91),(R u110 Z2363 110)⟩,⟨⟨Z431,Z3382,Z431,Z431⟩,⟨(R u6 Z1071 6),(R Z4097 u53 53),(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1742,Z2466⟩,⟨⟨Z578,Z3756,Z578,Z578⟩,⟨Z1306,(R Z4161 u53 53),Z1306,Z1306⟩,Z1879,Z2730⟩,⟨⟨Z752,Z3948,Z752,Z752⟩,Z1481,Z2048,Z2846⟩⟩,⟨⟨⟨(R u70 Z272 70),(R u123 Z3256 123),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R (R Z976 u52 52) u148 148),Z4034,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,Z1618,Z2383⟩,⟨⟨Z468,Z3443,Z468,Z468⟩,⟨Z1110,Z4113,Z1110,Z1110⟩,Z1773,(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z622,Z3871,Z622,Z622⟩,(R u27 Z1377 27),(R u6 Z1921 6),(R Z2776 u53 53)⟩,⟨⟨Z787,Z3966,Z787,Z787⟩,Z1505,(R u110 Z2161 110),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2910,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z860,Z3988,Z860,Z860⟩,Z1530,Z2260⟩,⟨⟨(R u71 Z310 71),Z3308,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z999,Z4055,Z999,Z999⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),Z2412⟩,⟨⟨Z527,Z3547,Z527,Z527⟩,⟨Z1168,Z4133,Z1168,Z1168⟩,(R (R Z1821 u44 44) u164 164),(R u123 Z2638 123)⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z3918,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1413,(R u7 Z1978 7),Z2801⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3104 u122 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z895,Z4004,Z895,Z895⟩,(R u27 Z1552 27),(R u110 Z2304 110)⟩,⟨⟨(R u1 Z373 1),Z3327,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1041,(R Z4085 u53 53),Z1041,Z1041⟩,Z1716,Z2432⟩,⟨⟨Z565,Z3645,Z565,Z565⟩,⟨Z1207,Z4149,Z1207,Z1207⟩,Z1841,Z2687⟩,⟨⟨(R u71 Z726 71),Z3934,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u61 Z1437 61),Z2019,Z2833⟩⟩,⟨⟨⟨Z188,(R u61 Z3225 61),Z188,Z188⟩,⟨Z931,Z4021,Z931,Z931⟩,Z1589,(R u110 Z2368 110)⟩,⟨⟨Z440,Z3388,Z440,Z440⟩,⟨(R u6 Z1077 6),Z4101,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1748,(R u110 Z2472 110)⟩,⟨⟨Z586,Z3817,Z586,Z586⟩,⟨(R (R Z1319 u89 89) u122 122),Z4165,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z1886,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z761,Z3954,Z761,Z761⟩,Z1485,Z2059,Z2854⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3292,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z981,Z4038,Z981,Z981⟩,Z1622,Z2387⟩,⟨⟨(R u27 Z477 27),Z3469,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u7 Z1120 7),Z4117,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1778,Z2580⟩,⟨⟨(R Z630 u69 69),Z3900,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u27 Z1381 27),(R u110 (R u70 Z1940 70) 110),Z2781⟩,⟨⟨Z792,(R Z3970 u53 53),Z792,Z792⟩,Z1510,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z2891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u123 (R u121 Z3028 121) 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z872,Z3992,Z872,Z872⟩,Z1534,Z2265⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3312,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1003,Z4059,Z1003,Z1003⟩,(R (R Z1687 u105 105) u113 113),Z2416⟩,⟨⟨Z538,Z3603,Z538,Z538⟩,⟨Z1181,Z4137,Z1181,Z1181⟩,Z1826,Z2674⟩,⟨⟨(R u7 Z691 7),Z3922,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1417,(R u71 Z1994 71),Z2805⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u61 (R u57 Z3117 57) 61),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z900 27),Z4008,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1563,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u65 Z399 65),Z3353,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1051 u69 69),Z4089,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1724,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z569,Z3663,Z569,Z569⟩,⟨Z1214,(R Z4153 u53 53),Z1214,Z1214⟩,Z1847,Z2691⟩,⟨⟨(R u71 Z732 71),Z3938,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1457,Z2028,Z2837⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z950 u91 91),Z4025,(R Z950 u91 91),(R Z950 u91 91)⟩,(R (R Z1609 u64 64) u160 160),(R u110 Z2374 110)⟩,⟨⟨Z450,Z3415,Z450,Z450⟩,⟨(R u70 Z1093 70),Z4105,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1754,(R u110 Z2476 110)⟩,⟨⟨(R Z604 u5 5),Z3824,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u27 Z1328 27),Z1895,Z2753⟩,⟨⟨Z771,Z3958,Z771,Z771⟩,Z1492,(R (R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58) u170 170),Z2858⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3296,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z986,Z4042,Z986,Z986⟩,Z1628,Z2392⟩,⟨⟨Z487,Z3488,Z487,Z487⟩,⟨(R u71 Z1139 71),Z4121,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1786,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u6 Z638 6),Z3904,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1385 27),(R u70 Z1947 70),Z2785⟩,⟨⟨(R u65 Z821 65),Z3974,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1514,(R (R (R Z2196 u41 41) u59 59) u171 171),Z2896⟩⟩⟩,⟨⟨⟨⟨Z35,(R u123 (R Z3050 u91 91) 123),Z35,Z35⟩,⟨Z878,Z3996,Z878,Z878⟩,(R u27 Z1539 27),Z2269⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3316,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4077,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1698,Z2421⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3613,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,⟨Z1191,Z4141,Z1191,Z1191⟩,Z1831,Z2678⟩,⟨⟨(R u7 Z703 7),Z3926,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1421,(R u71 Z2002 71),Z2813⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3158,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z907 27),Z4012,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1575,(R u110 Z2359 110)⟩,⟨⟨Z424,Z3375,Z424,Z424⟩,⟨Z1057,Z4093,Z1057,Z1057⟩,Z1731,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z574,Z3692,Z574,Z574⟩,⟨(R (R (R Z1291 u25 25) u58 58) u154 154),Z4157,(R (R (R Z1291 u25 25) u58 58) u154 154),(R (R (R Z1291 u25 25) u58 58) u154 154)⟩,Z1851,Z2695⟩,⟨⟨Z745,Z3944,Z745,Z745⟩,(R (R Z1477 u89 89) u125 125),Z2040,Z2841⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3246,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z957,Z4029,Z957,Z957⟩,Z1614,(R u110 Z2379 110)⟩,⟨⟨Z459,Z3424,Z459,Z459⟩,⟨(R u70 Z1100 70),Z4109,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1763,Z2486⟩,⟨⟨Z613,Z3866,Z613,Z613⟩,(R (R (R u27 (R Z1346 u25 25) 27) u59 59) u155 155),(R Z1903 u69 69),Z2767⟩,⟨⟨Z778,Z3962,Z778,Z778⟩,Z1497,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z2869⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3300,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z990,Z4046,Z990,Z990⟩,Z1635,Z2399⟩,⟨⟨Z501,Z3501,Z501,Z501⟩,⟨(R u71 Z1148 71),Z4125,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1797,Z2594⟩,⟨⟨(R u70 Z661 70),Z3908,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1389,Z1958,Z2790⟩,⟨⟨Z845,Z3978,Z845,Z845⟩,Z1519,(R Z2218 u105 105),Z2902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2907,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z854,Z3983,Z854,Z854⟩,Z1526,Z2256⟩,⟨⟨(R u71 Z303 71),Z3305,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z996,Z4052,Z996,Z996⟩,Z1640,Z2409⟩,⟨⟨(R Z524 u91 91),Z3524,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u71 Z1156 71),Z4130,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1806,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u70 Z673 70),Z3915,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1394,(R u7 Z1973 7),Z2796⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R u123 Z3088 123),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z889,Z4001,Z889,Z889⟩,(R u27 Z1545 27),Z2275⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3321,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1035,Z4082,Z1035,Z1035⟩,Z1707,Z2429⟩,⟨⟨Z560,Z3641,Z560,Z560⟩,⟨Z1200,Z4146,Z1200,Z1200⟩,Z1837,Z2684⟩,⟨⟨(R u71 Z720 71),Z3931,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1426 u91 91),Z2013,(R Z2829 u53 53)⟩⟩,⟨⟨⟨Z163,(R u110 Z3204 110),Z163,Z163⟩,⟨Z921,Z4018,Z921,Z921⟩,(R Z1585 u91 91),(R u110 Z2365 110)⟩,⟨⟨Z433,Z3384,Z433,Z433⟩,⟨(R u6 Z1073 6),Z4098,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1744,Z2468⟩,⟨⟨Z579,Z3757,Z579,Z579⟩,⟨Z1312,Z4162,Z1312,Z1312⟩,Z1881,Z2736⟩,⟨⟨Z755,Z3951,Z755,Z755⟩,Z1482,Z2049,Z2847⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3257,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R (R Z977 u52 52) u148 148),Z4035,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,Z1619,Z2384⟩,⟨⟨Z469,Z3445,Z469,Z469⟩,⟨(R u7 Z1113 7),Z4114,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1774,(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z625,Z3896,Z625,Z625⟩,(R u27 Z1378 27),(R u6 Z1924 6),(R Z2777 u53 53)⟩,⟨⟨Z789,Z3967,Z789,Z789⟩,Z1506,(R (R Z2167 u105 105) u122 122),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2911,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z863,Z3989,Z863,Z863⟩,Z1531,Z2262⟩,⟨⟨(R u71 Z311 71),Z3309,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1000,Z4056,Z1000,Z1000⟩,(R u65 Z1670 65),Z2413⟩,⟨⟨Z528,Z3548,Z528,Z528⟩,⟨Z1170,Z4134,Z1170,Z1170⟩,(R (R (R Z1823 u44 44) u52 52) u164 164),Z2639⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z3919,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1414,(R u71 Z1988 71),Z2802⟩⟩,⟨⟨⟨Z88,(R u61 (R u57 Z3106 57) 61),Z88,Z88⟩,⟨Z896,(R Z4005 u53 53),Z896,Z896⟩,(R u27 Z1553 27),(R u110 Z2306 110)⟩,⟨⟨(R u1 Z379 1),Z3328,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1043,Z4086,Z1043,Z1043⟩,Z1720,Z2433⟩,⟨⟨Z566,Z3647,Z566,Z566⟩,⟨Z1210,Z4150,Z1210,Z1210⟩,Z1842,Z2688⟩,⟨⟨(R u71 Z727 71),Z3935,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u61 Z1443 61),Z2022,Z2834⟩⟩,⟨⟨⟨Z189,(R u61 Z3226 61),Z189,Z189⟩,⟨(R Z945 u91 91),Z4022,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1590,(R u110 Z2369 110)⟩,⟨⟨Z442,Z3390,Z442,Z442⟩,⟨(R u70 Z1086 70),Z4102,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1749,(R u110 Z2473 110)⟩,⟨⟨Z587,Z3818,Z587,Z587⟩,⟨(R (R Z1320 u89 89) u122 122),Z4166,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,Z1889,(R Z2750 u125 125)⟩,⟨⟨Z763,Z3955,Z763,Z763⟩,Z1486,Z2061,Z2855⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3293,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z982,Z4039,Z982,Z982⟩,Z1623,Z2388⟩,⟨⟨(R u27 Z480 27),Z3470,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u7 Z1127 7),(R Z4118 u53 53),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1780,Z2583⟩,⟨⟨(R Z631 u69 69),Z3901,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u27 Z1382 27),(R u70 Z1941 70),Z2782⟩,⟨⟨(R u1 Z795 1),Z3971,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1511,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u123 (R u121 Z3036 121) 123),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z873,Z3993,Z873,Z873⟩,(R u27 Z1535 27),Z2266⟩,⟨⟨Z315,Z3313,Z315,Z315⟩,⟨Z1004,Z4060,Z1004,Z1004⟩,Z1693,Z2418⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3608,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,⟨Z1184,Z4138,Z1184,Z1184⟩,Z1828,Z2675⟩,⟨⟨(R u7 Z694 7),Z3923,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1418,(R u71 Z1997 71),Z2806⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u61 (R u57 Z3118 57) 61),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z902,Z4009,Z902,Z902⟩,Z1564,(R u110 Z2356 110)⟩,⟨⟨(R u65 Z405 65),Z3355,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R Z1053 u69 69),Z4090,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1725,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176)⟩,⟨⟨Z570,Z3670,Z570,Z570⟩,⟨Z1269,Z4154,Z1269,Z1269⟩,Z1848,Z2692⟩,⟨⟨Z735,Z3940,Z735,Z735⟩,Z1462,Z2033,Z2838⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u123 Z3242 123),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z951,Z4026,Z951,Z951⟩,(R (R Z1610 u64 64) u160 160),(R u110 Z2376 110)⟩,⟨⟨Z451,Z3417,Z451,Z451⟩,⟨(R u70 Z1095 70),Z4106,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1757,Z2479⟩,⟨⟨Z609,Z3825,Z609,Z609⟩,(R u27 Z1339 27),(R Z1900 u69 69),Z2764⟩,⟨⟨Z772,Z3959,Z772,Z772⟩,Z1493,(R (R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58) u170 170),Z2859⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3297,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z987,(R Z4043 u53 53),Z987,Z987⟩,Z1629,Z2393⟩,⟨⟨(R u27 Z490 27),Z3489,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1142 71),Z4122,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1794,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u6 Z644 6),Z3905,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1386,(R u110 (R u70 Z1949 70) 110),Z2786⟩,⟨⟨(R u65 Z824 65),Z3975,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1516,(R u123 Z2206 123),Z2898⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3052,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z880,Z3997,Z880,Z880⟩,(R u27 Z1540 27),Z2270⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3317,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4078,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1699,Z2422⟩,⟨⟨Z554,Z3632,Z554,Z554⟩,⟨Z1193,(R Z4142 u53 53),Z1193,Z1193⟩,Z1832,Z2679⟩,⟨⟨(R u7 Z704 7),Z3927,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1422 u91 91),(R u71 Z2003 71),Z2814⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u61 Z3167 61),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u27 Z909 27),Z4013,(R u27 Z909 27),(R u27 Z909 27)⟩,Z1576,(R u110 Z2360 110)⟩,⟨⟨Z425,Z3376,Z425,Z425⟩,⟨(R u6 Z1060 6),Z4094,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1733,(R u110 Z2462 110)⟩,⟨⟨Z575,Z3696,Z575,Z575⟩,⟨(R (R (R Z1292 u25 25) u58 58) u154 154),(R Z4158 u53 53),(R (R (R Z1292 u25 25) u58 58) u154 154),(R (R (R Z1292 u25 25) u58 58) u154 154)⟩,Z1852,Z2697⟩,⟨⟨Z746,Z3945,Z746,Z746⟩,(R Z1478 u125 125),Z2042,Z2843⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3247,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z963,Z4030,Z963,Z963⟩,Z1615,(R u110 Z2380 110)⟩,⟨⟨Z460,Z3425,Z460,Z460⟩,⟨(R u70 Z1102 70),Z4110,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1768,Z2541⟩,⟨⟨Z616,Z3867,Z616,Z616⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),Z1905,Z2768⟩,⟨⟨Z781,Z3963,Z781,Z781⟩,Z1499,(R u110 Z2154 110),Z2875⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3301,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z992,Z4047,Z992,Z992⟩,Z1636,Z2401⟩,⟨⟨Z504,Z3505,Z504,Z504⟩,⟨(R u71 Z1150 71),Z4126,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1798,Z2613⟩,⟨⟨(R u70 Z664 70),Z3911,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1390,(R u7 Z1965 7),Z2791⟩,⟨⟨Z847,Z3979,Z847,Z847⟩,Z1520,Z2250,Z2903⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
