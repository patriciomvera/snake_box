import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2469668 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 141304224686273) (lf 155655) (lf 155655)) (node (lf 88859811120685952352403462) (lf 11274616849) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 69823216672815) (lf 1135030266232520860)) (node (node (lf 385055) (lf 3375401) (lf 385055) (lf 385055)) (node (lf 15906218149) (lf 139650057355316) (lf 15906218149) (lf 15906218149)) (lf 565315) (lf 13208364209916567371846)) (node (node (lf 720660063086346376) (lf 3424599) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11363464594523139899412) (lf 138555109113976) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 13758980293) (lf 16980484301)) (node (node (lf 10671579287) (lf 10201636888) (lf 10671579287) (lf 10671579287)) (lf 34638576115739) (lf 565269) (lf 811059))) (node (node (node (lf 873787397950718084) (lf 3227907) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 31338833174565) (lf 15435874321) (lf 31338833174565) (lf 31338833174565)) (lf 140200551866543) (lf 69825364418591)) (node (node (lf 663569) (lf 3391797) (lf 663569) (lf 663569)) (node (lf 12819243183) (lf 123157785346106) (lf 12819243183) (lf 12819243183)) (lf 127007486189767) (lf 7047274537)) (node (node (lf 102815008792731) (lf 3506533) (lf 102815008792731) (lf 102815008792731)) (lf 104465886920854) (lf 6375989323) (lf 17114734831)) (node (node (lf 123705863954585) (lf 14630821978) (lf 123705863954585) (lf 123705863954585)) (lf 35738222026805) (lf 794697) (lf 8389615675))) (node (node (node (lf 1237127) (lf 3195149) (lf 1237127) (lf 1237127)) (node (lf 8560118005452542083208) (lf 10201251864) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11806208974138999439392) (lf 141302345490653)) (node (node (lf 1220629) (lf 3522875) (lf 1220629) (lf 1220629)) (node (lf 91882494582086001678942224) (lf 119860189937736) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1044949476249747652) (lf 136904835915977)) (node (node (lf 2214830101) (lf 3359091) (lf 2214830101) (lf 2214830101)) (lf 66524279119913) (lf 1712209) (lf 1974385)) (node (node (lf 6644129827) (lf 10200743943) (lf 6644129827) (lf 6644129827)) (lf 95507501207548606221221916) (lf 104576584825607806998102042) (lf 16980353213))) (node (node (node (lf 630829) (lf 3277079) (lf 630829) (lf 630829)) (node (lf 3020251173) (lf 126455112319016) (lf 3020251173) (lf 3020251173)) (lf 9445602264933327044768) (lf 811043)) (node (node (lf 47832446984211) (lf 3342663) (lf 47832446984211) (lf 47832446984211)) (node (lf 3959857203) (lf 131956025983066) (lf 3959857203) (lf 3959857203)) (lf 14698537163) (lf 15973843146)) (node (node (lf 8117414157133615939732) (lf 3539325) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101717107875993) (lf 8855446076609906966672) (lf 132507057856689)) (node (node (lf 99517413531813) (lf 14630469639) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808194401697948) (lf 68725718605901) (lf 1153061708313116862)))) (node (node (node (node (lf 548883) (lf 141303956119745) (lf 548883) (lf 548883)) (node (lf 100617059377319) (lf 12214255633) (lf 100617059377319) (lf 100617059377319)) (lf 106115691405495) (lf 53332690034775)) (node (node (lf 1433745) (lf 3522857) (lf 1433745) (lf 1433745)) (node (lf 3288719403) (lf 12214517814) (lf 3288719403) (lf 3288719403)) (lf 112713432342723) (lf 131407277777095)) (node (node (lf 828750302635262088) (lf 3391835) (lf 828750302635262088) (lf 828750302635262088)) (lf 1499191) (lf 14832771277) (lf 1135039063399170220)) (node (node (lf 14966579351) (lf 12080685108) (lf 14966579351) (lf 14966579351)) (lf 94905178115550791936065562) (lf 6376054807) (lf 2039989))) (node (node (node (lf 303109) (lf 3350935) (lf 303109) (lf 303109)) (node (lf 89464347790445215167578120) (lf 16643981329) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 7084410014100092207262) (lf 123710025195679)) (node (node (lf 1712273) (lf 3522869) (lf 1712273) (lf 1712273)) (node (lf 16040452267) (lf 138550948364346) (lf 16040452267) (lf 16040452267)) (lf 1035941177416278150) (lf 8121098345)) (node (node (lf 120409073885339) (lf 3424615) (lf 120409073885339) (lf 120409073885339)) (lf 31339772813337) (lf 7449862223) (lf 132507192058063)) (node (node (lf 123708011454621) (lf 15436128358) (lf 123708011454621) (lf 123708011454621)) (lf 33539064504365) (lf 598041) (lf 2072701))) (node (node (node (lf 40134926082057) (lf 3326221) (lf 40134926082057) (lf 40134926082057)) (node (lf 32438747504683) (lf 131951596797976) (lf 32438747504683) (lf 32438747504683)) (lf 106115691323553) (lf 141302345474257)) (node (node (lf 29139004497941) (lf 3350935) (lf 29139004497941) (lf 29139004497941)) (node (lf 106114751783085) (lf 136352864600136) (lf 106114751783085) (lf 106114751783085)) (lf 1044949476249747592) (lf 136905372803241)) (node (node (lf 6241361941) (lf 3506547) (lf 6241361941) (lf 6241361941)) (lf 66524816023577) (lf 101553310987325458780586000) (lf 13577312605488510992432)) (node (node (lf 93469629776035) (lf 12080021511) (lf 93469629776035) (lf 93469629776035)) (lf 106115557187741) (lf 122610245001371) (lf 1720444884832075870))) (node (node (node (lf 1286277) (lf 3277083) (lf 1286277) (lf 1286277)) (node (lf 7315267629) (lf 139649252048936) (lf 7315267629) (lf 7315267629)) (lf 5033730115) (lf 7315677253)) (node (node (lf 87421443301523) (lf 3342667) (lf 87421443301523) (lf 87421443301523)) (node (lf 3691405347) (lf 126458870415456) (lf 3691405347) (lf 3691405347)) (lf 5436448843) (lf 15973564586)) (node (node (lf 4228128799) (lf 3441023) (lf 4228128799) (lf 4228128799)) (lf 106115288703129) (lf 679955) (lf 132506789224625)) (node (node (lf 810742502000967812) (lf 15435874311) (lf 810742502000967812) (lf 810742502000967812)) (lf 35738356244535) (lf 8389369933) (lf 141304359002337)))) (node (node (node (node (lf 1335429) (lf 9482770506747171569856) (lf 1335429) (lf 1335429)) (node (lf 127005338427555) (lf 12886089792) (lf 127005338427555) (lf 127005338427555)) (lf 106115691372719) (lf 69825498701903)) (node (node (lf 1695879) (lf 3260715) (lf 1695879) (lf 1695879)) (node (lf 3154468903) (lf 131953610063926) (lf 3154468903) (lf 3154468903)) (lf 112163609419908) (lf 130857454854310)) (node (node (lf 50029725442067) (lf 3318163) (lf 50029725442067) (lf 50029725442067)) (lf 11437260579666835947542) (lf 15906611405) (lf 62129856897071)) (node (node (lf 35736342749209) (lf 12483338298) (lf 35736342749209) (lf 35736342749209)) (lf 103916399583387) (lf 712777) (lf 8121024568))) (node (node (node (lf 1351813) (lf 3514795) (lf 1351813) (lf 1351813)) (node (lf 101716168335525) (lf 17046683665) (lf 101716168335525) (lf 101716168335525)) (lf 1581121) (lf 140202699612319)) (node (node (lf 1812127763) (lf 3473719) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 119859653066816) (lf 1450033) (lf 1450033)) (lf 4899528773) (lf 8121032745)) (node (node (lf 120409073868947) (lf 3285391) (lf 120409073868947) (lf 120409073868947)) (lf 66524816023607) (lf 16040730831) (lf 17114718439)) (node (node (lf 1335331) (lf 16644087928) (lf 1335331) (lf 1335331)) (lf 68723570860061) (lf 8120770585) (lf 1711436586065690684))) (node (node (node (lf 7379382255801213173892) (lf 3260687) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12550774955) (lf 98967321215016) (lf 12550774955) (lf 12550774955)) (lf 141300197728433) (lf 1153045214564942032)) (node (node (lf 86321931657363) (lf 3473729) (lf 86321931657363) (lf 86321931657363)) (node (lf 106114751766697) (lf 15033172054) (lf 106114751766697) (lf 106114751766697)) (lf 1486237360290627659) (lf 1117024664621465768)) (node (node (lf 12684861595) (lf 3187075) (lf 12684861595) (lf 12684861595)) (lf 94300641436780481776779288) (lf 132505178595529) (lf 13577312604388730732592)) (node (node (lf 3557072931) (lf 12482723847) (lf 3557072931) (lf 3557072931)) (lf 139100906021045) (lf 120960977551514) (lf 1720444884026638398))) (node (node (node (lf 1679517) (lf 3178789) (lf 1679517) (lf 1679517)) (node (lf 11879686315) (lf 109963242962996) (lf 11879686315) (lf 11879686315)) (lf 6644392003) (lf 7315431461)) (node (node (lf 711652314142883974) (lf 3244369) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 92484965266054652776169490) (lf 139653010145376) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 5436448837) (lf 7584194605)) (node (node (lf 6375596059) (lf 57349) (lf 6375596059) (lf 6375596059)) (lf 136901614280857) (lf 6107586627) (lf 8892402629997261095088)) (node (node (lf 56627600613411) (lf 16643981319) (lf 56627600613411) (lf 56627600613411)) (lf 35738356211759) (lf 139103322218715) (lf 141304358969537)))) (node (node (node (node (lf 1597575) (lf 3162371) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 1187926) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 140200686117023) (lf 52232909938719)) (node (node (lf 927837191354318982) (lf 3244337) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449468967) (lf 105565599039546) (lf 7449468967) (lf 7449468967)) (lf 56630687948871) (lf 1908841)) (node (node (lf 50031738707987) (lf 3375461) (lf 50031738707987) (lf 50031738707987)) (lf 104465954168998) (lf 5436465223) (lf 69826438291503)) (node (node (lf 87046200935750735069642768) (lf 13422862408) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 855787295844155546) (lf 6510272537) (lf 141303956185273))) (node (node (node (lf 188423) (lf 3211529) (lf 188423) (lf 188423)) (node (lf 128104984289417) (lf 100065759117336) (lf 128104984289417) (lf 128104984289417)) (lf 11806208975238779568176) (lf 1843297)) (node (node (lf 10134659219) (lf 3277113) (lf 10134659219) (lf 10134659219)) (node (lf 62125695672361) (lf 136352327729216) (lf 62125695672361) (lf 62125695672361)) (lf 128107132035271) (lf 66527500509225)) (node (node (lf 2214830107) (lf 3408241) (lf 2214830107) (lf 2214830107)) (lf 35737953542185) (lf 14966972615) (lf 17114718383)) (node (node (lf 2886000675) (lf 17046741118) (lf 2886000675) (lf 2886000675)) (lf 68723839311917) (lf 52232909905947) (lf 1711436585126035516))) (node (node (node (lf 630801) (lf 3522835) (lf 630801) (lf 630801)) (node (lf 12550758563) (lf 109962437656616) (lf 12550758563) (lf 12550758563)) (lf 7121298999747529801888) (lf 1153045214564843680)) (node (node (lf 810733704834072708) (lf 3424579) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7084346957107568115856) (lf 16912449622) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 13758980291) (lf 16040960203)) (node (node (lf 14832378013) (lf 3416479) (lf 14832378013) (lf 14832378013)) (lf 136901614297269) (lf 132506252353741) (lf 141303419363561)) (node (node (lf 3557138469) (lf 13422362631) (lf 3557138469) (lf 3557138469)) (lf 106115557138589) (lf 68725987057755) (lf 140203773386943))) (node (node (node (lf 385041) (lf 3162407) (lf 385041) (lf 385041)) (node (lf 11879686309) (lf 126455917625396) (lf 11879686309) (lf 11879686309)) (lf 13624729795) (lf 1603340847549022244)) (node (node (lf 1677910037) (lf 3473749) (lf 1677910037) (lf 1677910037)) (node (lf 33538930286629) (lf 139653412798566) (lf 33538930286629) (lf 33538930286629)) (lf 7315497029) (lf 8389500973)) (node (node (lf 10805829787) (lf 139269) (lf 10805829787) (lf 10805829787)) (lf 136901614182553) (lf 6241804309) (lf 1007715)) (node (node (lf 56628540137507) (lf 17046683655) (lf 56628540137507) (lf 56628540137507)) (lf 69823350956063) (lf 139103322218701) (lf 141304224751857))))) (node (node (node (node (node (lf 286727) (lf 141304224555201) (lf 286727) (lf 286727)) (node (lf 96218610196643) (lf 11275477032) (lf 96218610196643) (lf 96218610196643)) (lf 69823216672799) (lf 1135028616763637916)) (node (node (lf 647215) (lf 3408169) (lf 647215) (lf 647215)) (node (lf 15906349229) (lf 102266795671606) (lf 15906349229) (lf 15906349229)) (lf 5167980613) (lf 13208364209916567371814)) (node (node (lf 828750302635278484) (lf 3473751) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11363464596172608667668) (lf 139654620758136) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 14832738507) (lf 16980484269)) (node (node (lf 12819095707) (lf 11274616837) (lf 12819095707) (lf 12819095707)) (lf 94905178124558541550665770) (lf 6241689621) (lf 679987))) (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 31339370061863) (lf 15436226662) (lf 31339370061863) (lf 31339370061863)) (lf 140200551866527) (lf 105784551419033653416149022)) (node (node (lf 1187977) (lf 3424565) (lf 1187977) (lf 1187977)) (node (lf 16040468655) (lf 126456320278586) (lf 16040468655) (lf 16040468655)) (lf 127007486173379) (lf 66528037642343)) (node (node (lf 120407194837147) (lf 3539301) (lf 120407194837147) (lf 120407194837147)) (lf 1515577) (lf 7449731147) (lf 16175194319)) (node (node (lf 123708011454623) (lf 15033171973) (lf 123708011454623) (lf 123708011454623)) (lf 35738222026797) (lf 991329) (lf 8523833435))) (node (node (node (lf 1368199) (lf 3244301) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034123400) (lf 119856968712216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691421873) (lf 123710025212065)) (node (node (lf 29138736029715) (lf 3178813) (lf 29138736029715) (lf 29138736029715)) (node (lf 91882494649641645491191824) (lf 123158724870216) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 936859236700815496) (lf 136904835915945)) (node (node (lf 4093911069) (lf 3391859) (lf 4093911069) (lf 4093911069)) (lf 66524279119897) (lf 62127843434569) (lf 62129856946225)) (node (node (lf 11208532131) (lf 10201653272) (lf 11208532131) (lf 11208532131)) (lf 95509714830349899919622172) (lf 122610379350219) (lf 1153060608667254972))) (node (node (node (lf 9887797121271134814212) (lf 3162395) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7315234859) (lf 131952670539816) (lf 7315234859) (lf 7315234859)) (lf 9445602263833815416992) (lf 6913024067)) (node (node (lf 47832447049751) (lf 3490121) (lf 47832447049751) (lf 47832447049751)) (node (lf 3557187619) (lf 136354072559706) (lf 3557187619) (lf 3557187619)) (lf 14698504387) (lf 15973843114)) (node (node (lf 1302559) (lf 3359103) (lf 1302559) (lf 1302559)) (lf 136901614297257) (lf 712787) (lf 141303419347153)) (node (node (lf 6641602578041397330052) (lf 14630838362) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298010295745849426076) (lf 68725718605853) (lf 140203706269886)))) (node (node (node (node (lf 548899) (lf 141303419248833) (lf 548899) (lf 548899)) (node (lf 127005338443943) (lf 12215001142) (lf 127005338443943) (lf 127005338443943)) (lf 106115691405487) (lf 69825498701915)) (node (node (lf 1695889) (lf 3162411) (lf 1695889) (lf 1695889)) (node (lf 3288719399) (lf 119858981978166) (lf 3288719399) (lf 3288719399)) (lf 918844288368394372) (lf 131407277777063)) (node (node (lf 1269787) (lf 3440987) (lf 1269787) (lf 1269787)) (lf 34638441930775) (lf 15906513101) (lf 1957999)) (node (node (lf 14966841503) (lf 12214255621) (lf 14966841503) (lf 14966841503)) (lf 94905178124557991190806554) (lf 5839052823) (lf 2072757))) (node (node (node (lf 565253) (lf 3416479) (lf 565253) (lf 565253)) (node (lf 89464347826474012186542088) (lf 16644186232) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 9371810785588751483038) (lf 140202833862863)) (node (node (lf 1204243) (lf 3359031) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 139650460008506) (lf 12819226791) (lf 12819226791)) (lf 1035941177349128326) (lf 7584161865)) (node (node (lf 102815008776339) (lf 3457383) (lf 102815008776339) (lf 102815008776339)) (lf 66524279136309) (lf 14027448523) (lf 132507192058031)) (node (node (lf 123708011454617) (lf 16107044869) (lf 123708011454617) (lf 123708011454617)) (lf 33539064504349) (lf 991257) (lf 68727732019293))) (node (node (node (lf 79791760533807327459983364) (lf 3162383) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1342097980676988962) (lf 136349643374616) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 106115557171377) (lf 123709890896033)) (node (node (lf 3556974613) (lf 3375425) (lf 3556974613) (lf 3556974613)) (node (lf 106114751783081) (lf 138551887888456) (lf 106114751783081) (lf 106114751783081)) (lf 1044949476249731208) (lf 132506789159081)) (node (node (lf 6241624093) (lf 3539315) (lf 6241624093) (lf 6241624093)) (lf 66524279021593) (lf 101553901283135817486237712) (lf 111225344864161882050265136)) (node (node (lf 1351717) (lf 12080701492) (lf 1351717) (lf 1351717)) (lf 139101174472891) (lf 122060556427466) (lf 1720444884832075838))) (node (node (node (lf 1417349) (lf 3178785) (lf 1417349) (lf 1417349)) (node (lf 4094009381) (lf 100067638165556) (lf 4094009381) (lf 4094009381)) (lf 5570601027) (lf 7315677221)) (node (node (lf 100615582834835) (lf 3490125) (lf 100615582834835) (lf 100615582834835)) (node (lf 3691405331) (lf 131956428636256) (lf 3691405331) (lf 3691405331)) (lf 5167996997) (lf 1941613)) (node (node (lf 6375612447) (lf 3473791) (lf 6375612447) (lf 6375612447)) (lf 136902151184565) (lf 6107619411) (lf 141303419117745)) (node (node (lf 810742502202318980) (lf 15436144742) (lf 810742502202318980) (lf 810742502202318980)) (lf 35738356244527) (lf 8389369885) (lf 141304359002305)))) (node (node (node (node (lf 1597573) (lf 9482770506746634698944) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 13422362641) (lf 127005875298467) (lf 127005875298467)) (lf 106115691372703) (lf 69825498701855)) (node (node (lf 1433759) (lf 3309867) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 136351656640566) (lf 4228243499) (lf 4228243499)) (lf 1630279) (lf 1071984270166769830)) (node (node (lf 50031738724379) (lf 3342687) (lf 50031738724379) (lf 50031738724379)) (lf 11437233557518980268054) (lf 8707854109071898132676) (lf 69826572574799)) (node (node (lf 53330676293663) (lf 12885426181) (lf 53330676293663) (lf 53330676293663)) (lf 105015911211163) (lf 991319) (lf 17249018089))) (node (node (node (lf 1613957) (lf 3547567) (lf 1613957) (lf 1613957)) (node (lf 128104984289447) (lf 17046839422) (lf 128104984289447) (lf 128104984289447)) (lf 35738356260913) (lf 1008928926708908190)) (node (node (lf 3422773267) (lf 3506487) (lf 3422773267) (lf 3422773267)) (node (lf 35737416622121) (lf 123158187999296) (lf 35737416622121) (lf 35737416622121)) (lf 5436416071) (lf 7047028777)) (node (node (lf 837756402579759250) (lf 3309935) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339772715033) (lf 13893198023) (lf 16040911055)) (node (node (lf 2617548835) (lf 16912449541) (lf 2617548835) (lf 2617548835)) (lf 35738221977645) (lf 1794139) (lf 1711436586065559612))) (node (node (node (lf 7379454313395251101828) (lf 3293455) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102816082649251) (lf 100066832859176) (lf 102816082649251) (lf 102816082649251)) (lf 141300197728417) (lf 1013431976714698912)) (node (node (lf 99516071190675) (lf 3522881) (lf 99516071190675) (lf 99516071190675)) (node (lf 132503030833321) (lf 15435874390) (lf 132503030833321) (lf 132503030833321)) (lf 1486237360290619458) (lf 1080992019110232232)) (node (node (lf 14832345243) (lf 3219847) (lf 14832345243) (lf 14832345243)) (lf 106115288719541) (lf 132506252353743) (lf 132507192107241)) (node (node (lf 29140078370853) (lf 12483354682) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021037) (lf 122060489179290) (lf 14093884496544365527102))) (node (node (node (lf 1679533) (lf 3195173) (lf 1679533) (lf 1679533)) (node (lf 11611234469) (lf 12080300084) (lf 11611234469) (lf 11611234469)) (lf 97322144410151951708749891) (lf 1603340847951921220)) (node (node (lf 819742003801809030) (lf 3342673) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1482805) (lf 131956831289446) (lf 1482805) (lf 1482805)) (lf 6241787981) (lf 68727060930637)) (node (node (lf 4228112407) (lf 1105925) (lf 4228112407) (lf 4228112407)) (lf 106115288604825) (lf 6107586579) (lf 9445818464107209818288)) (node (node (lf 30239724216359) (lf 16644104312) (lf 30239724216359) (lf 30239724216359)) (lf 35738356211743) (lf 123709890977949) (lf 141304358904033)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 14630469649) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 105015911309487) (lf 69825364451407)) (node (node (lf 139273) (lf 3309873) (lf 139273) (lf 139273)) (node (lf 7449600047) (lf 109963645616186) (lf 7449600047) (lf 7449600047)) (lf 98530627489893313900199942) (lf 7584161895)) (node (node (lf 10404224882845128286226) (lf 3391845) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 104465954168982) (lf 6376005711) (lf 13503521126143398363182)) (node (node (lf 88521357631641) (lf 704517) (lf 88521357631641) (lf 88521357631641)) (lf 103366643761306) (lf 8120885321) (lf 140754200363192))) (node (node (node (lf 319495) (lf 3227913) (lf 319495) (lf 319495)) (node (lf 6789194545579406164104) (lf 102264782405656) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 11806208975238779568160) (lf 53332690051153)) (node (node (lf 10403094675) (lf 3359035) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446957) (lf 138551351017536) (lf 62126769446957) (lf 62126769446957)) (lf 114912455614601) (lf 136905372803303)) (node (node (lf 1946378261) (lf 3441009) (lf 1946378261) (lf 1946378261)) (lf 35737953542169) (lf 16040714439) (lf 140203773452495)) (node (node (lf 3422871587) (lf 139271) (lf 3422871587) (lf 3422871587)) (lf 68723839311901) (lf 104576584825608357357961290) (lf 17249050861))) (node (node (node (lf 368645) (lf 3277077) (lf 368645) (lf 368645)) (node (lf 837765199746654370) (lf 11274993704) (lf 837765199746654370) (lf 837765199746654370)) (lf 9445602264933595545776) (lf 1153045214430625952)) (node (node (lf 810733705035423876) (lf 3457347) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 8855234388183685070992) (lf 17046683734) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14698520779) (lf 16040960171)) (node (node (lf 12684861589) (lf 3441021) (lf 12684861589) (lf 12684861589)) (lf 106115288719529) (lf 132506252353737) (lf 132507192074417)) (node (node (lf 88253503491431971867082756) (lf 13422878792) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139101174472877) (lf 6241869901) (lf 140754603065566))) (node (node (node (lf 647185) (lf 3211559) (lf 647185) (lf 647185)) (node (lf 12685025453) (lf 131953475846196) (lf 12685025453) (lf 12685025453)) (lf 111063963566275) (lf 1603340847951675428)) (node (node (lf 88520954929301) (lf 3490133) (lf 88520954929301) (lf 88520954929301)) (node (lf 11363464596172608782372) (lf 136355548954736) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 7315628109) (lf 16980517101)) (node (node (lf 10805829783) (lf 1089553) (lf 10805829783) (lf 10805829783)) (lf 7084382990303170461848) (lf 5570600981) (lf 1007699)) (node (node (lf 56628540203047) (lf 17046757502) (lf 56628540203047) (lf 56628540203047)) (lf 69823216705591) (lf 139103322218653) (lf 141304224751841))))) (node (node (node (node (node (lf 548871) (lf 141303956250849) (lf 548871) (lf 548871)) (node (lf 100616656707747) (lf 12080021521) (lf 100616656707747) (lf 100616656707747)) (lf 96111964126363120197550110) (lf 1135030266232406172)) (node (node (lf 9961593105864873607174) (lf 3424553) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8707709976289488486564) (lf 105565330604086) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 598085) (lf 13208337187768711561254)) (node (node (lf 828746454143238280) (lf 3490135) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12148056213) (lf 139654889193596) (lf 12148056213) (lf 12148056213)) (lf 15906480331) (lf 139104396091597)) (node (node (lf 14966579355) (lf 11275378728) (lf 14966579355) (lf 14966579355)) (lf 94905178124558541550665754) (lf 1531274456344330260) (lf 1666398938913718322))) (node (node (node (lf 73733) (lf 3293443) (lf 73733) (lf 73733)) (node (lf 89462576903014139050622984) (lf 16107044881) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 140200551833775) (lf 123710025195727)) (node (node (lf 1319057) (lf 3473717) (lf 1319057) (lf 1319057)) (node (lf 11745452199) (lf 131953878499386) (lf 11745452199) (lf 11745452199)) (lf 927851487757353094) (lf 62129454243913)) (node (node (lf 102814874558611) (lf 3359079) (lf 102814874558611) (lf 102814874558611)) (lf 35737953558581) (lf 6375989319) (lf 16175194287)) (node (node (lf 106113677893785) (lf 15033475168) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026781) (lf 794649) (lf 8523833403))) (node (node (node (lf 1630343) (lf 3260685) (lf 1630343) (lf 1630343)) (node (lf 8560118009301034107016) (lf 123155503644696) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691389089) (lf 141302345490641)) (node (node (lf 1946329107) (lf 3309885) (lf 1946329107) (lf 1946329107)) (node (lf 91882494649641645356941328) (lf 126457259802696) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 8560226109437932765320) (lf 128108608430249)) (node (node (lf 6241394717) (lf 3424627) (lf 6241394717) (lf 6241394717)) (lf 35737953443865) (lf 62127843418185) (lf 62129856913457)) (node (node (lf 11476967587) (lf 11274616839) (lf 11476967587) (lf 11476967587)) (lf 106115557187765) (lf 122610379350171) (lf 2089087))) (node (node (node (lf 1286289) (lf 3195163) (lf 1286289) (lf 1286289)) (node (lf 3288703013) (lf 136350717116456) (lf 3288703013) (lf 3288703013)) (lf 1597507) (lf 6913024035)) (node (node (lf 84022336846697872777953286) (lf 3162443) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557187603) (lf 138553095848026) (lf 3557187603) (lf 3557187603)) (lf 981897982156300482) (lf 130857723052202)) (node (node (lf 2214846491) (lf 3383707) (lf 2214846491) (lf 2214846491)) (lf 136901614297241) (lf 745555) (lf 132507057660081)) (node (node (lf 774711505958748292) (lf 15033171975) (lf 774711505958748292) (lf 774711505958748292)) (lf 9298023808193998979228) (lf 8389402717) (lf 141304359002361)))) (node (node (node (node (lf 9518817198302440767492) (lf 9482770506747171700960) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 127005875314855) (lf 12482723857) (lf 127005875314855) (lf 127005875314855)) (lf 106115691405471) (lf 53332690034719)) (node (node (lf 1302663) (lf 3195179) (lf 1302663) (lf 1302663)) (node (lf 4228259887) (lf 123157516910646) (lf 4228259887) (lf 4228259887)) (lf 109964384813188) (lf 131407143297191)) (node (node (lf 50029859676187) (lf 3490139) (lf 50029859676187) (lf 50029859676187)) (lf 34638307581975) (lf 14832738501) (lf 69826572574823)) (node (node (lf 8191210140627843104918) (lf 12214902838) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559979) (lf 12617996332616565440534) (lf 16913465524))) (node (node (node (lf 1122437) (lf 3449251) (lf 1122437) (lf 1122437)) (node (lf 89464347826477860678582280) (lf 16912449553) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 9371810785588483047582) (lf 140202833862815)) (node (node (lf 1543675923) (lf 3408183) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 109964048269376) (lf 16040452263) (lf 16040452263)) (lf 1646665) (lf 7584161833)) (node (node (lf 120407194820755) (lf 3506535) (lf 120407194820755) (lf 120407194820755)) (lf 35737953558569) (lf 14027448519) (lf 140203907735759)) (node (node (lf 7084274890716363292816) (lf 16107217008) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 68723570860085) (lf 8120967241) (lf 68727731888189))) (node (node (node (lf 110512261243017) (lf 3211535) (lf 110512261243017) (lf 110512261243017)) (node (lf 11745468587) (lf 138548666662936) (lf 11745468587) (lf 11745468587)) (lf 141300197728441) (lf 141302345474209)) (node (node (lf 3557007381) (lf 3408193) (lf 3557007381) (lf 3557007381)) (node (lf 132503030849705) (lf 139651399532616) (lf 132503030849705) (lf 132503030849705)) (lf 1663051) (lf 136904835670185)) (node (node (lf 10805813403) (lf 3252619) (lf 10805813403) (lf 10805813403)) (lf 94298575369917379513745432) (lf 123709085573325) (lf 13577312605488510795824)) (node (node (lf 29139809902627) (lf 12214255623) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665325) (lf 122060556427418) (lf 1720444884831944766))) (node (node (node (lf 1679493) (lf 3211553) (lf 1679493) (lf 1679493)) (node (lf 7315234853) (lf 102266661453876) (lf 7315234853) (lf 7315234853)) (lf 5033746499) (lf 6644342821)) (node (node (lf 100615985504407) (lf 3178833) (lf 100615985504407) (lf 100615985504407)) (node (lf 3959840803) (lf 136354475212896) (lf 3959840803) (lf 3959840803)) (lf 6241755211) (lf 8389533805)) (node (node (lf 2080595991) (lf 3506559) (lf 2080595991) (lf 2080595991)) (lf 101716973658265) (lf 5839151171) (lf 9445818464107210014928)) (node (node (lf 1368103) (lf 16107044871) (lf 1368103) (lf 1368103)) (lf 35738356244511) (lf 105181121531399715726917660) (lf 141304358969585)))) (node (node (node (node (lf 1204359) (lf 9482770504547611443392) (lf 1204359) (lf 1204359)) (node (lf 127005875364007) (lf 13422960712) (lf 127005875364007) (lf 127005875364007)) (lf 140200686117047) (lf 52232909938767)) (node (node (lf 1695903) (lf 3178801) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 138550679928886) (lf 7449468971) (lf 7449468971)) (lf 56630687899719) (lf 127558852591782)) (node (node (lf 32437673615379) (lf 3490145) (lf 32437673615379) (lf 32437673615379)) (lf 11437260579116744491030) (lf 1695823) (lf 69826572574767)) (node (node (lf 53330676293657) (lf 12885991488) (lf 53330676293657) (lf 53330676293657)) (lf 104466222637226) (lf 712729) (lf 17249018041))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 128105521160359) (lf 92369177608216) (lf 128105521160359) (lf 128105521160359)) (lf 35738356228145) (lf 1144037465621381278)) (node (node (lf 5570256915) (lf 3522871) (lf 5570256915) (lf 5570256915)) (node (lf 62125695688745) (lf 126456722931776) (lf 62125695688745) (lf 62125695688745)) (lf 5436416069) (lf 66528037642281)) (node (node (lf 981871590655615122) (lf 3342703) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279136297) (lf 14966972619) (lf 16040911023)) (node (node (lf 2885984291) (lf 16912523388) (lf 2885984291) (lf 2885984291)) (lf 35738221977629) (lf 52233044189211) (lf 14020088513050138345532))) (node (node (node (lf 237585) (lf 3326223) (lf 237585) (lf 237585)) (node (lf 11745452195) (lf 102265856147496) (lf 11745452195) (lf 11745452195)) (lf 106115288670369) (lf 1153045214564941984)) (node (node (lf 99516339658901) (lf 3547567) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607917) (lf 16107044950) (lf 132504104607917) (lf 132504104607917)) (lf 120410416455883) (lf 1117020816129196200)) (node (node (lf 10805813397) (lf 3375485) (lf 10805813397) (lf 10805813397)) (lf 101717107974313) (lf 123709085556937) (lf 141303419363565)) (node (node (lf 3020234789) (lf 12885426183) (lf 3020234789) (lf 3020234789)) (lf 139100906021021) (lf 1810525) (lf 141304358887615))) (node (node (node (lf 918828892453732484) (lf 3227941) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 12684992683) (lf 119858847760436) (lf 12684992683) (lf 12684992683)) (lf 13356277955) (lf 1603340847951921188)) (node (node (lf 819742003734659206) (lf 3391829) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 33538661834789) (lf 136354877866086) (lf 33538661834789) (lf 33538661834789)) (lf 7315529805) (lf 68727060930605)) (node (node (lf 6375596055) (lf 1089543) (lf 6375596055) (lf 6375596055)) (lf 136902151184553) (lf 680005) (lf 9445818464106941382832)) (node (node (lf 56628003282983) (lf 16912449543) (lf 56628003282983) (lf 56628003282983)) (lf 69823350956087) (lf 139103053766861) (lf 141304358904001)))) (node (node (node (node (lf 1597587) (lf 3195139) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 15033171985) (lf 1384489) (lf 1384489)) (lf 105015911309471) (lf 69825364451359)) (node (node (lf 270353) (lf 3227955) (lf 270353) (lf 270353)) (node (lf 11879702699) (lf 12482953274) (lf 11879702699) (lf 11879702699)) (lf 113812943986883) (lf 8121032807)) (node (node (lf 10404368998033204142098) (lf 3424613) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101167352037526) (lf 7449747535) (lf 13503584176538181550126)) (node (node (lf 123705863954589) (lf 1089622) (lf 123705863954589) (lf 123705863954589)) (lf 104466155389082) (lf 5839069209) (lf 8523849851))) (node (node (node (lf 581639) (lf 3293449) (lf 581639) (lf 581639)) (node (lf 8560118009301034123428) (lf 105563317338136) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 11806208975238779502624) (lf 6510338129)) (node (node (lf 10403111059) (lf 3391803) (lf 10403111059) (lf 10403111059)) (node (lf 62126769446953) (lf 139650862661696) (lf 62126769446953) (lf 62126769446953)) (lf 128107132035269) (lf 132506789404873)) (node (node (lf 4093878299) (lf 3457393) (lf 4093878299) (lf 4093878299)) (lf 66524816023605) (lf 16040845519) (lf 140203773452463)) (node (node (lf 6644097059) (lf 1105937) (lf 6644097059) (lf 6644097059)) (lf 68723570810925) (lf 104576584825608357357961242) (lf 17249050845))) (node (node (node (lf 368669) (lf 3211543) (lf 368669) (lf 368669)) (node (lf 1417261) (lf 119858042454056) (lf 1417261) (lf 1417261)) (lf 9445602264933595545760) (lf 843875)) (node (node (lf 1237015) (lf 3211591) (lf 1237015) (lf 1237015)) (node (lf 8855301943827497320592) (lf 123159932829786) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 120410416439491) (lf 15906463915)) (node (node (lf 14832345237) (lf 3473789) (lf 14832345237) (lf 14832345237)) (lf 106115288719513) (lf 8265082710607389065360) (lf 141303419347177)) (node (node (lf 95119098552483) (lf 704519) (lf 95119098552483) (lf 95119098552483)) (lf 139101174472861) (lf 8389369947) (lf 140754603065534))) (node (node (node (lf 253959) (lf 3227943) (lf 253959) (lf 253959)) (node (lf 15906250925) (lf 136351522422836) (lf 15906250925) (lf 15906250925)) (lf 1613893) (lf 1892455)) (node (node (lf 101715631349897) (lf 3359063) (lf 101715631349897) (lf 101715631349897)) (node (lf 11363464596172608782356) (lf 138554572243056) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 100344827939109294114947140) (lf 16175177933)) (node (node (lf 12819112095) (lf 1187973) (lf 12819112095) (lf 12819112095)) (lf 9150449853405299277976) (lf 761925) (lf 1007667)) (node (node (lf 88858040197222780681601030) (lf 10200743953) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823216705583) (lf 1135030266232520908) (lf 141304224751809))))) (node (node (node (node (node (lf 286739) (lf 141303956250817) (lf 286739) (lf 286739)) (node (lf 127004935774371) (lf 12080783412) (lf 127004935774371) (lf 127004935774371)) (lf 96114251527134608856825886) (lf 1826911)) (node (node (lf 1302673) (lf 3457321) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 109963377180726) (lf 1433647) (lf 1433647)) (lf 630853) (lf 13208364209916567142438)) (node (node (lf 828750302635278472) (lf 3359067) (lf 828750302635278472) (lf 828750302635278472)) (lf 846777897163456660) (lf 14027432133) (lf 139104396091565)) (node (node (lf 12819095703) (lf 12080021509) (lf 12819095703) (lf 12819095703)) (lf 94905178124558541550600218) (lf 6376054855) (lf 2072825))) (node (node (node (lf 172037) (lf 3326211) (lf 172037) (lf 172037)) (node (lf 89464347826477860678582308) (lf 16107315312) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 140200551833759) (lf 140202833862875)) (node (node (lf 1450129) (lf 3506485) (lf 1450129) (lf 1450129)) (node (lf 12819226795) (lf 136351925076026) (lf 12819226795) (lf 12819226795)) (lf 1035937878814244998) (lf 62129454243881)) (node (node (lf 120407060603027) (lf 3408231) (lf 120407060603027) (lf 120407060603027)) (lf 31339772813353) (lf 7449731143) (lf 140203907735783)) (node (node (lf 123705863938201) (lf 15435874309) (lf 123705863938201) (lf 123705863938201)) (lf 68723839311931) (lf 991305) (lf 8255135803))) (node (node (node (lf 1122313) (lf 3293453) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 126454038577176) (lf 1400875) (lf 1400875)) (lf 141300197744825) (lf 123710025113761)) (node (node (lf 3556941843) (lf 3277119) (lf 3556941843) (lf 3556941843)) (node (lf 97318524526761) (lf 131954818023496) (lf 97318524526761) (lf 97318524526761)) (lf 1044945627757707400) (lf 136905372803273)) (node (node (lf 4093878293) (lf 3473779) (lf 4093878293) (lf 4093878293)) (lf 66524816023593) (lf 62128917192777) (lf 13577312605488510992464)) (node (node (lf 11476983971) (lf 11275395112) (lf 11476983971) (lf 11476983971)) (lf 106115557187757) (lf 121510733373595) (lf 69826438225983))) (node (node (node (lf 1679505) (lf 3244315) (lf 1679505) (lf 1679505)) (node (lf 4094042157) (lf 138549740404776) (lf 4094042157) (lf 4094042157)) (lf 4765294659) (lf 7047241765)) (node (node (lf 84023517438318590189256710) (lf 3195211) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959873587) (lf 139652607492186) (lf 3959873587) (lf 3959873587)) (lf 1679437) (lf 15839346858)) (node (node (lf 2214846487) (lf 3408255) (lf 2214846487) (lf 2214846487)) (lf 106115288703145) (lf 680003) (lf 141303419314385)) (node (node (lf 810740302977712260) (lf 15033491552) (lf 810740302977712260) (lf 810740302977712260)) (lf 1564735) (lf 68725987057693) (lf 141304359002353)))) (node (node (node (node (lf 1204357) (lf 9482770506747171700928) (lf 1204357) (lf 1204357)) (node (lf 100617059360931) (lf 12885426193) (lf 100617059360931) (lf 100617059360931)) (lf 140200686117051) (lf 69825498701911)) (node (node (lf 1433735) (lf 3244331) (lf 1433735) (lf 1433735)) (node (lf 7449485359) (lf 126456051843126) (lf 7449485359) (lf 7449485359)) (lf 112163408068740) (lf 130857454854342)) (node (node (lf 32437539397651) (lf 3342685) (lf 32437539397651) (lf 32437539397651)) (lf 11437260579666835947558) (lf 15906480325) (lf 62129856897103)) (node (node (lf 1318945) (lf 12482723845) (lf 1318945) (lf 1318945)) (lf 105016045559963) (lf 794711) (lf 2039929))) (node (node (node (lf 1220741) (lf 3482023) (lf 1220741) (lf 1220741)) (node (lf 89464347826477860678565896) (lf 16912621692) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 9371806279240076607646) (lf 140202699612367)) (node (node (lf 1812111379) (lf 3424567) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 12885606464) (lf 16040583343) (lf 16040583343)) (lf 44535120453701) (lf 8121032777)) (node (node (lf 120409073901723) (lf 3539303) (lf 120409073901723) (lf 120409073901723)) (lf 35737953558553) (lf 14966989007) (lf 140203907735727)) (node (node (lf 8264866511433774596240) (lf 16643981317) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 68723570860077) (lf 8120967193) (lf 1711436586065690716))) (node (node (node (lf 6198790635083801870468) (lf 3244303) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11611234467) (lf 139648178307096) (lf 11611234467) (lf 11611234467)) (lf 106115557105825) (lf 141302345375905)) (node (node (lf 83417800140907063963435012) (lf 3440961) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132504104607919) (lf 14630469718) (lf 132504104607919) (lf 132504104607919)) (lf 1486230763086635074) (lf 1117024664621465800)) (node (node (lf 10537361557) (lf 3449251) (lf 10537361557) (lf 10537361557)) (lf 94300641405253634983526424) (lf 123709085573321) (lf 13577312605488242360368)) (node (node (lf 2751766563) (lf 12214919222) (lf 2751766563) (lf 2751766563)) (lf 103916399665309) (lf 999920078253801626) (lf 14093884496544365527102))) (node (node (node (lf 1417373) (lf 3277089) (lf 1417373) (lf 1417373)) (node (lf 7315365933) (lf 105565196386356) (lf 7315365933) (lf 7315365933)) (lf 5570617411) (lf 7315726373)) (node (node (lf 100615985488019) (lf 3211601) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959840787) (lf 138553498501216) (lf 3959840787) (lf 3959840787)) (lf 7315497035) (lf 7584194637)) (node (node (lf 4228112411) (lf 3539327) (lf 4228112411) (lf 4228112411)) (lf 136901614280873) (lf 5839151123) (lf 9445818464107210014896)) (node (node (lf 30239321546787) (lf 16107233392) (lf 30239321546787) (lf 30239321546787)) (lf 69823350956091) (lf 123709890977997) (lf 141304358969569)))) (node (node (node (node (lf 1335431) (lf 9482761497348356702400) (lf 1335431) (lf 1335431)) (node (lf 6715398561535624495238) (lf 704529) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 140200686117039) (lf 69825364451415)) (node (node (lf 1695919) (lf 3211569) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 139650191573046) (lf 4228243495) (lf 4228243495)) (lf 56630687883331) (lf 130857387475110)) (node (node (lf 50031738740763) (lf 3514795) (lf 50031738740763) (lf 50031738740763)) (lf 105015642742935) (lf 5436465227) (lf 69826438291535)) (node (node (lf 87045020344130017658339344) (lf 13422362629) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 104466222637210) (lf 8120967255) (lf 16712016057))) (node (node (node (lf 73735) (lf 3178761) (lf 73735) (lf 73735)) (node (lf 101716705222793) (lf 98966247473176) (lf 101716705222793) (lf 101716705222793)) (lf 96716463925156082222497824) (lf 1144036915530023070)) (node (node (lf 82814444134824463330082835) (lf 3178809) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 62126769446959) (lf 131954281152576) (lf 62126769446959) (lf 62126769446959)) (lf 99135754491495030974873608) (lf 62129453998121)) (node (node (lf 1286173) (lf 3375473) (lf 1286173) (lf 1286173)) (lf 66524279136281) (lf 16040714443) (lf 17114718415)) (node (node (lf 6644080675) (lf 17046683653) (lf 6644080675) (lf 6644080675)) (lf 68723839311925) (lf 51133398278171) (lf 14020088513050138345532))) (node (node (node (lf 368657) (lf 3358995) (lf 368657) (lf 368657)) (node (lf 12550791339) (lf 105564391079976) (lf 12550791339) (lf 12550791339)) (lf 141300197630113) (lf 9445746397716005126304)) (node (node (lf 702645114753925252) (lf 3391811) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 132504104607913) (lf 16643981398) (lf 132504104607913) (lf 132504104607913)) (lf 13893214411) (lf 1117024664621220008)) (node (node (lf 12684894365) (lf 3391869) (lf 12684894365) (lf 12684894365)) (lf 101717107974297) (lf 132505178579145) (lf 132507192107217)) (node (node (lf 3557105701) (lf 12886007872) (lf 3557105701) (lf 3557105701)) (lf 106115557138605) (lf 6510321755) (lf 141304358756543))) (node (node (node (lf 253969) (lf 3309861) (lf 253969) (lf 253969)) (node (lf 15906218155) (lf 123157382692916) (lf 15906218155) (lf 15906218155)) (lf 13624713411) (lf 1603338648525766692)) (node (node (lf 1253401) (lf 3424597) (lf 1253401) (lf 1253401)) (node (lf 29140480991253) (lf 138553901154406) (lf 29140480991253) (lf 29140480991253)) (lf 6241755205) (lf 8389501005)) (node (node (lf 6375858207) (lf 1106053) (lf 6375858207) (lf 6375858207)) (lf 136902151184537) (lf 679957) (lf 9445818463007429755056)) (node (node (lf 56628540153895) (lf 16912539772) (lf 56628540153895) (lf 56628540153895)) (lf 69823350956079) (lf 139103053766813) (lf 141304358772929)))) (node (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 15033573472) (lf 26940786663461) (lf 26940786663461)) (lf 140200551866551) (lf 69825364418639)) (node (node (lf 401425) (lf 3375413) (lf 401425) (lf 401425)) (node (lf 11879702695) (lf 119859250413626) (lf 11879702695) (lf 11879702695)) (lf 127007083520195) (lf 7047274569)) (node (node (lf 10404369013426501156891) (lf 3457381) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 855785096552431766) (lf 5302214727) (lf 16175194343)) (node (node (lf 106113677910169) (lf 14630469637) (lf 106113677910169) (lf 106113677910169)) (lf 1548349) (lf 8120885273) (lf 8389615707))) (node (node (node (lf 1122439) (lf 3178765) (lf 1122439) (lf 1122439)) (node (lf 8560081976655523119240) (lf 109961363914776) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11806208975238511067168) (lf 12986944728738600452128)) (node (node (lf 84672462880915) (lf 3440955) (lf 84672462880915) (lf 84672462880915)) (node (lf 91880723694654925561987088) (lf 13422477384) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 128106595131529) (lf 132506789404841)) (node (node (lf 6241361947) (lf 3482023) (lf 6241361947) (lf 6241361947)) (lf 31339638497305) (lf 8781650092566125297862) (lf 9372026984762097385646)) (node (node (lf 3422904355) (lf 1187975) (lf 3422904355) (lf 3422904355)) (lf 68723570810909) (lf 104576584816600607743361050) (lf 16980484317))) (node (node (node (lf 630813) (lf 3227927) (lf 630813) (lf 630813)) (node (lf 3288703019) (lf 123156577386536) (lf 3288703019) (lf 3288703019)) (lf 9445602264933595480224) (lf 811075)) (node (node (lf 47832447000599) (lf 3227975) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691421747) (lf 126458467762266) (lf 3691421747) (lf 3691421747)) (lf 13893198019) (lf 16040681643)) (node (node (lf 14832607389) (lf 3506557) (lf 14832607389) (lf 14832607389)) (lf 136902151184567) (lf 8855378520966094717072) (lf 132507057856721)) (node (node (lf 99517145063587) (lf 1106006) (lf 99517145063587) (lf 99517145063587)) (lf 9298023808194401697964) (lf 6241869853) (lf 140754602934462))) (node (node (node (lf 647175) (lf 3309863) (lf 647175) (lf 647175)) (node (lf 12684992677) (lf 138550545711156) (lf 12684992677) (lf 12684992677)) (lf 4899512387) (lf 61029808365607)) (node (node (lf 6789122479188201341064) (lf 3408215) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11363446580124630417428) (lf 139654083887216) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14027432139) (lf 16175177901)) (node (node (lf 14966595743) (lf 10200743941) (lf 14966595743) (lf 14966595743)) (lf 1531963) (lf 761877) (lf 811091)) (node (node (lf 88859811084653856798556166) (lf 10201735192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823216705567) (lf 1008927827197264028) (lf 141304224686305))))))
set_option maxRecDepth 524288 in
private def p2469668 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x232a431c95110c52f4e3c489ae97a31f3429487ca90cb254c4324bcf8d3200a401281f7045e269c15e86bb13552f36376869b16f52f265e4889e97971c4c3e44bc9906a258c3e64bc785ae11825e2c9b30f421e744c7841f136d0f461e883968e8700a401383b70606227c45088a3106a20ac4168963119a256c3e584390e861ec25e1c62b177d2f062a98772977f1cdc3ed4bbd874e1eca5ddc8a50456221e417888697731e1444f896512812ede27085d2976b0f2c1cb4bb3913e20d44b187c892af25644ab4bb1841a0c725d7c8050f961c344d54bad8052009c16f82ff061e2eae5a1889e966f103c59b4ba99056249a5d3c55b0cb12e9616b846297471c843ed4ba189c6174a454c83311512e7e1ed8074973b0d5418e4b9b906223ea5c6c7f10ffa2e3247ac95911e92e665aa88a4972f25944b14b95904604725c9c5d90f652e4632e8676971f206c445824a971b26dc3ce89b290fb253443e4b8b8f0e26ca5c4c71f0d212e1e1c188bb906a22ea5c2c029004e0bfa448c2ff1121238e41888e291bf253446f484d810a213440f888d049522463c48986904721a4411889104952e0e498889097030b841d682fa96ff25944924b7d890a19da5bdc65d0ce92dd629d8b7496f309643744b778e3e1ba25bac2af01312dce3f687da96af14142e84881864a1a6c3bc82bd03ee075c3418227124a25944404b258e5a1f9c3ed4b2381c6038459746db91620e3e49f892a871b0e3c1c68af0871f2dcc57786db071e095c12c8251143e279c4d287a316ae2b7427184e109b6008404c8075026217dc5ba438d943e0e3c36d8251134a2dcc5778b2507aa01d42818b2307192c965b98aef071e1b6c36e8b2516e62bbc1c786db0dbe095c50f89e716ee108c04c853516461f6a5bbc38f0db6094450f89a50a0601d40a9839696e71b6c1c7825704b2094450f89e7134a1e743cf8af115ba138c27084db0042026403a8b730262108c0af839696eb0e5c0c585cc96e71b6c1c7825704b2287c4f389a50f3a1e7c5788add09c62dd40108b69826217325b0c40d072d0e361c786db0dbe1b7412b8b6115de1f0c1c68b570fba2bc25b0ca1f13ce1e743cf8af115ba2dd43ed4b55905e247a3ecc0df06211ef60fb830e8db70e3c12b8251143e279c4d287d90db62bc43ce87a315de2b74097812901322cf403a86e10bea14f42e546db8fb20e3c12b8251143e279c4d286db15de1e7c56e812f02522dd45aa80750b961eee28886e08db70e3c3ec83930db61eec3ee46db8f7a0e3c5b486db164b2c943e147bd871e1f641c98a1f13ce2d845aa81850f792d8650f89a502a62cf437047d993ce287c5b487d90ba62b743d18af10f3e2bbc1cb842316aa1f6c3ddc7bb0dc11f665b4838f04ae09445b08add0f461e7c5788aef0fb21b8437d8aeb16e6107c2078a8d15661e2c3c38a7715da0c9458f4b7396d20e5a3ecc7d9072d2d8650f89e7134a17445ba8af10f3a2bbc5b085f700e92da61c78257143e279c1c88b6915e22dcc577879f15ba174c5bac6310c5e02625b9cb6915e20e3c1c683cb07a22acc53b8b6d15d61e1c57686a916e30cf43c84b6f9056228417e4b6d8fce1c843ee4b6b903a00325a2c00d03b22d125b4c38f0722094450f89a50f3a1e8c5778add07aa01d45b0c5f50ba12d662fa8074871f0e3c1cd89e7143e2d645788b6116aa1ba4371838f134a2d7c577879f15ba138404c8b6588420e725b0cb5915e20e3c211839c96bf0f5459e4b59871e287c4d2879d15de2d641cd8b578f3a2bbc1ea8b5696b31b9c59e83d507350e3e50f89e7134a2d640a8838f025e2d3c5aa8af10f3a2d5c5778b3d0dcd2d3e37186e90506141403a438f96b2054450f89a515ba0e3c3cf8b4e96b3287c4d28b5f0262049456e83950f3e2d645778b3d0dc52d7e50f89e7134a2d840978129072a2d6437186e9167a138457780990f3a2d7a5b0cb6115da2b743d1879f15e22bbc1ca8b59083e103c3718a8d15661bec1988b1f15d52d864d289e7143e0e540c18b590dc61ba42828b6100422d9409484e100ea02641408b67855607225b2cadd0f3e2d8e3c38aee96c3287c4f384e309be2b7404c87a316bf10845784b598306287c4f389a5055e026439b853715e21b9c3ce87a315de2b740948b3c871f2b743cf8aef0f462bc43738a1f134a0e3c0a883cb07a60f44559807514ee135c5ac81850dc61c843988aeb15d22d6c5768b5d8fca1f7a5adc33d16412d6656e87a315e2287c4f380990e721b8a5abca1f134a1e743d18aef15ba0f4c26d807496ab1ce439b809896a721345a8c0631083207c4204b4f967a2bba5a6c81b018e206640c800c9697138c3734b49819a2d1e0068b4580c620644a8883e968725944554b41810a152459fc84b12a223b259ec7030e0201d259dc4e1167318bc2e54b37878a0e5a59ac3fb0f952cce3768b31876e1ec226ec4dd08f51ef63de87de965f07e40fd8b2d801a021440e895310992cae4268084965320b44ad4b2788ee1b82592c7e916471f945854b218d461e4258fc6a90f212c76026824096370cf45424b19950a2c5e1a38a52962b2c5456885ad157d2c562cb859b15852c4e543859b15112c465878a85067a29aa587c32b066229ba586cb0d15ea1a6c57d4b0d8d3a1aa45794b0b960e2c262d1859315a12c1e56b858f15d9) (ReplayFast.packedGroup 6 0xaf43a84a158d3619ca033ca19142a288c32080a90146019403385d50f0e28bc3028c3b1466321c3c98805144e1a6c6318493092a30e2643c0a9014a196261dc0a9014a1fbc32c4a15987602a4051897d00ce321c50a84c90996127c2474c878b22286247bc94f11ed32163f78c70987728643608c3a99071f94638491d929e2472640c2df18420c946404c638f3a1bb45f98c630f5d32064ad88af062122d646a88b490371974376881a98ff1c2c3714c7d8efa1f2a63dc71f0ee131e64b5874f127b24fc49e4c778ffe196263ac3ef0f9531ce1888b23061d213e427808498e31cc43ed4915922e2452637c25907391b7e2e986df073931b61af846098d71e841d687b2977b1e845de4c698efa0c3a633c70d0f91319634c879098c72dfc4aa4c618f66075c4b088a905f5258e4b18c5f92ca24da62ec7430f65316e3d787430f91316616f82fa982f075c5bd48ab982e22aa62bc70b0f91315610f874898a71bac3394c5181960bfa627c1f70d052ea60fb87850d062ea44a14c4d87ea3054625c30f12d222be4a788ae989325a4623c94f125131160eb82fb17322df2621c2ff0b0219da61fc70b0dc119063208c3d987e28aa4dfc39f0f6519063208a19014a028c032897d0f1216544ff810101b200744df80a90146019c4be848f099630ee2c88a14937f286405480a3011626fc033897d091e164450a86c10956130a320c6411063287c2c78a188c83286461d86070c8230f450c8831116716544ff4831940e0294051806512fa20c4075836501b20422418c0dd1432158c05480a50146021c4df806712fa282c07a82df003a02e4084832306f20ddc5018a11188622cc41889050b1a16442498a15091e130a621c313062207dc1f383f5144628cc620c7310fb930fe2c98a18987b28643c48c3b8b2628aa61cc4c9142930de15e8748986b1c2c3404c338e161f6a469c2130d2d20ce41988d29863183c3e44c2f85ce0c42594cb29123930b62a3875098570d4c2314c29890619ca5b5c0df07d20c4240ec9531039207e40f848116d52d4e5a98084984f0b7c1884c2581920bf2611c3a1087520fe41f806290371214339481990362062610c3b70f65307e06582fc983b021438d8853122224ca60dcb990ce923964a888e487c311dc280848e87bf0f8403783de9823197438f8af4906b1e743d98955106a258c59a4c0985fe0c04191839f08c530161068242973f0f745cf4bd98e5608443484bd386b60c625e7c1a90bf619525e2c7db0fbe10645ba4baf8a1a123a5d6c72b0ee92e3634d8ad297172e2c56286b314c12e2e34f86a114b12d662fb8b58932710543ef491f86e606ac08348fb89421a3a47cc71f0d1d20be3d18c148f5b1ddc151876c8f571a6434a479983da1a5a2c5c1ed0d210c364d7830d0f320c8c3d5877d0ef600ac01480270f361e244c38787105a162c4d9891f06021eb441788f90b091eae06e89af061a1e641918b8d13262f4c4c3832513161e1c5e2831a8f330c343be89af0052009c5e9898705fe162e453883111f62294417891f0ef61de40158029004e1e1c4d986790f561612186c9af061a1e644508699064603743c4882d130e246441a89251336162c2c889970d9a1b044c189a7064e19744c5868503da0c72450c3230f351e6618689af17b21e644c988091346163c4cd48918f9a20ae3a187ae8f330c8c06e83250672262c4c1899b0f0e0c6c18e89b307ce08344d3858f134620143f789ab136e2ccc5d78743972e2552186c9af061a30044bf8789130e266c3a180dd0f32264c3cd80290f0e26cc416891f105e22944158890905b1e1c4d98699005600a45c5482b97020b7c4c78beb13151e663a1879b0d3200ac01480270f0e26cc1db8bad06051d0e014802706ca0ddc1bc898b1326260c16f82ff114220ac44187430052009c17f88a3105a256c44f883512821e1c3cc89b31346158c3c285910cba265c5e789a697f71c845b94bcf876e2ccc3d889ab0dd6156c38f876c975b2294417891f1717304433d86ed13551d0e01480250d322f3a186c9af0f12261c06e899b061a163c4d188090ff620143f78993136626ac4db874307ce30123cccbfb17150c363c48987180225fc014802706ca0ddc1bc87991316264c4c182df05fe227c45088351056258c44188cd061a26dc1fa8bad0f9607b40fb870b0d22269a186c029004a1fb44d582bd044a0c343f28c09087130663078c1497f70edc2f28bfa982f259448c4bfb8052009c5fd4c1587ea1f32480c94f120123f64b288fc979f2f3c1154c1396fe2462608c6990d762e444d34405810a1014463c8511262231a607c4950d0130361c38c0b8dd6091c3714c09876e26ca461c51b11852e961b38ba490ab244c414c08510522152603c3ad070930161fa831b1315300e37687ae980316544cd4bff82620e72444c83311112ff638b87c8910b253c4424bfb86062fe65fa87b297ef246433b4b91805600a45c84bdb8e0a2f6a5facb2911452fce3868bf18cba1a025f7c65d0d092fb632e870d0d361a0a5f5c40906352fa6106869097cf183c3e64be58e761f6a5cec20d1739145e28b84ce97c70aac04c4be189261a025efcbdd1199230e28e87c88787230c1e14bdd92b22282448c029004e224248dc95912352f6e383807497b32f4c4c34bd7873e0e5a5eac8ab12ca)) (q (ReplayFast.packedGroup 6 0x84434b4d2595262a9c6698b029a47096467986e29a4333cc3704d1f812e14d4374899904b5347635e868e81e706240794d1b8a7212aa68cc3ef07f62a12688c1850265334e1fd87cc9807024c31a4bf38122023431a47598eb21d743704bd58f421e745554bb5831203c25ccc18901e927ee051805093ef272c53549f395a2167c52249ef8f3e1e8454f49eb85b609f44f3c2710dc5165e4a38597129d278e3d08c0293bf29dc539859714f9276e1d687a10dda272c5fa87b093af01c409949d3808a010c34b49cf8dc2266438441e3838a078a35ac6b50f21272e0eb8b80938f0b8419c89c383ae0bea4dec3e9065a10e24d0c4e308f5266637082770dd1078e13981e292fb0b9c1f4832d03ee0c3c4bbcbd5087125ce0ea8b7a92cb0b7c68849598d422e624a9c69b17e500864d68020929f26744a7494d932a25324a5c98d129525264da8948928f26944a34945936225124a1c9b9128525064cc8940927f262449f4931930224c248bc9a9122d24464c28910921b26444864909934224224a8c409176902664be8098920f25ec483403f805a00fa01ac9750069232601188c8814f00c46694053853a029a028c02d00a5013e016804e809700b40284037813600dc025409992ee026200cc0190131005e00b8098802b005404c402193de00824a7c9df004125364eb80209297273c010494993ee00824a3c9e7004125164f98020928727ec010494193b6008249fc9cb004124c64e18020922f27ac0104911938e0082486c9d3004124264f18020920f26f4010408f811e0082046c08d0041011602280208087010c010403f807e008201ac035004123264b9802081230244010404180820082031c8c900c50036464800c810b244404248259222209241ec911107921164988844904f24c441342f1929a0bc2410c94d104121d64a6887490bf253442f483b929a20ea473c95311cd22364a9888c90e7254c439488b92a2222a43cc95110f122764a7889c90a3253c428490592b2250a429c95910a523ae4ac8908917b256445e485992ca2162424c965109123564b28906816f235405b48c191aa230227ec91709f9236e48b890c91b3245c4824473927e11ca3c2c94b0f09235e4a48784913b25143c2485992821e1242bc9470f0913f647584fc88e7236c239485391ae11ca428c8d908e50bc644e82f0816f216405b484990ae02da042c85301092116428808480c7212403148439086018a413c84500c50036413800c904b2094006482190420032631c69b18c5101e3868406988b1acc6224c138cba304a591c03916452cbe01d8b2e90371a9440d4bc5808a2f1268bc379197134561bc8cca993f0d7464f4c178d42305a5e7c803179d039e01c80e68587027c16142c1813e0b02162c09f0589065e04e8196833302740cc4b358f4a2cd215fc09f057d076e01481da81cb00e407241ff807607fa0fec03b03f9080601d8200893700f424d454981421522025c0250095152e050854a819f009c0674d138f3a2cc2687c79d0f95334e1398cd2814f029c6874baf80662eba255c0450955129602284a4894f011425344a9808a12a2246c0330919014e01f80528abb02a42ae4561815215822afc0a90abd035e01780d681b300bc06c42db814e0b6a16cc0a705b106b605281ac809f00fc0274051807e01420d7c0a5035d2dd60228b7481e3010407840f3808203ca10bc043042d03d602080f481b700bc06d42dd814e0b720f5c03103d5086e021821a8433010c10c448f8066123a245c03309151246019849083d300c40f441e5806207920f3c03103cd078e01881e299ab00bc66a43e180660f82688c78105d2076c33a4d0f84e20b72686c15f0c0a342e03983e49a1313843704d078a7a14bc3ba4d058ede14c43bb44af895e1d1a681c4e10e661b82680c04d099133fe19487d899fb01340844cfb8dba174267cc2fb1147253c4514cf7829a117267ac185072d33ce37e86ff00e933c612883949097212c0424cef89ae1b82676c6270fbd33ae31687de99d30a6c14c830e99cf100c672c6130f99338e0a482fc908f018c488884699c31dbc285877499bf05fc2304cb399661d1a66ec1a908bd336e3ce87b0903b20740064cd9857e21060318841112d335e12b839499ab02ec0a780d899a707140f44cd189261322667c1c707292cfe2a48715167d33364b18748999701340834cc98f3e17643d74cc78e621f8a463c70b0d1d19960fc86650d05101e3878711010a231c2034b3f967e0212662c2590729330e23e867699830cac3c84cbf892615042614cbd873e1ec265dc6ed0f61317e3768cb4924b317c4924cb98d9a1e6a65bc80b0ab61dd265ac74919671ec4658c957127132be1ce839502a22d3a656c6eb0dc532ae106831899531ab461b4ca7966a1f2c1f78a84994b084c1904c69880624ae31087cc92531a1c494892b129e24fc4b488b118d21f2a651ca5f15d62bc455082bd07de10e22fdc5f90bf601d2650c69d0f21327e20980ed063532761968c9b85ce32661f4830e9287250c3c24be380862f8a64bc72f08421f7264ac2cd0e5e1dd2649c4270fbd324617082df15052e660eb8b99182d212e4a8884a97332e6417d4c138d02304c3394c8f8be22c2a646c2e105f5322e20f832099131f943ed4c3b92b61eda61cc79d1861289e3ce87ae9447) (ReplayFast.packedGroup 6 0x37761d787b104c60e0a6ebc3ff07fa2caa4b9c6f912e535961738d649b6713fc2ae4d4189d229da69bc5a5146d06561d3819508752d8e50380150032005c49f451796561bdc5a844e98b1e29ca124c82304920dfc5b18bd51b6613a452f8a01138a29742ec8ddf18d60ffc1fd83fd07de255446a8b970c161f242b285a50b76148c2d1884b116e0d42274c24906fe2d8c5ea84e91a6e2b7469d87cd0bba145a69bc37f17aa34ec416c5e51bb9145e3a18c6a89d30924170837f16c62f541ff83fd09d227944d18a1d15ba34ec2ee856518d6256c4aa889d11aa2e5c2dd85bd0f92148c08c8d4089d336cc19f833906820c8c1248b6306fe2f5427485e518d6256c4aa895f11aa24546ab860b123a0ffc1708565113a16ec2de8113023216843cd882d0cba145c4f486c113b113a61fe83ff05c22b8c69b89f1145215943058c6b12b625544af889d11aa2e5c48a85bb0b7a1f242918471022620a442288e910de133c0cb84e90c7d36ce12482e116c60eb41bf8bd51b66297c5008983138a29742ec860b1bbe31ac1ff83fd12b6255445188d5172e323417e87c90aca031c44e85bb036e375a6d9c24916c6378c56e85dd1b65378e6da8b629bc313343744ddf8bb2182c6eecc6b1bb71d0c3e64dd9899e23a403189bb0019375e29184711659375632e86a10ced374e149824a9ba3005c4884dcf802e25125c3c2e1170d37160da8261049536e659487b09b171f245fe870b15ea1af43b786910dc60a7c16a821304b5361e1fe83ff05c20eb43088d8b16552e3e17083a905fa209c057886902390926124882395e2163c56d424985c22d8c1d6837f17aa36e441189a3143a09240408ad10ac618845c787cc8493361c52f8a1f143a268c2d982e1075a373c1438dc5064e0ce419f8a8d156629146e887cb12ce255c45e8c6b0f620e141c185e90bd61bac1238249104e2d2c43486e3023a1b9c0558537128e327c00b4dd1850e287c4d282e1075a1c2c38a8719052a2bac57483830d761a3c34888c1042625843d88c9f0dd63634296876c9b8b28744d182e1075a36c46e287ca9b630b841d68295070636c445f4dcf94be28744d185b305c20eb456885631b9e2e3e4b48967113a255c45e8c6b0f620e0c2f485eb0382098c5c74dcf93ca268c50e83ad17a22114042884b10d2224c6e68c6b0f6217a42f586f9107d3736170895b12aa228c44e88bb070a0e0c0e0824b00ba074c08e8dcb818e0c026e2c96912ce228c4ab88bd1b260ea463583850bd23714431883e9b6f0b841d68845109621a46db8c6b0f6217a42f5883f170f0ea41318b87113d36de170895b12aa228c45d8dc507092f9e1238c7e90470b841d685e518d6255445d8b97070a0e0c3e587cd17ce184c5858a5b052a256c2d983ad10460c8c6db4823852a228c4114dc983ae371e0668300904732341d48dc5039a208a6e2c2e11b260bf4063811c9b730b841bf8b6317aa0f9c1fd83ef161636e45468ab306be2b442b18d6b0f361b1c360831915d62ba40f6865d17da370e1c788569b831b043cd4dbf8cba31126dec6c70f3536e66dc8dbb8b1e296a6dccdb50646179463583fd07fe163c6dbc95b114624744aa82e1075a075c3cd83010d3220b406680c70aee16046db88590cf601ec03f86610cbe1be437b8b469b6f256c48e89dd142e2cac489879b113a1a642bd4db58bca36ce635895b1b63228c4e54daf84960e2240fc91310b219dc176881e9227198432f881c82730ce41d083ef0f4a0b8444f8bdd11762e5c466838507061f2c3e6843b02e20a542948139109620a44358913033216543114dad8ace15a440e4c678c1e319a6d5c1c704b536a62c78ad89b4f158c56c4da58ac62b6a6d1cabd07d22a5a6d0c859123219d26cfc09b013e08ba6cec10b0b990a661478299044d366e1cf810b0709217e1888ce910be039a6ccc4850cf5365e3868ab4971f2e3c41f4d95849e1b8a6c9c2e10756364606682fc9b1f05fc22f4d8d803200540214d8b90ca22341258389015e04726b9c1d70cba305c38c8d729b13075c33d4d8795da35dc52f4d8595d21c345754d838b462c0a1d4c2e10751360617f857b8efe15ec33b4bab9756271a6bfc78715c5145e2388bc90cc22074006886d11d2065c31f84e90a2d35f62b38569103135ee0658a348ae715cc4104d79868e1e426bbc3411aeb1ac43c84d738cee2cac27c8b509ae328844f48b529adf15c44824d6794ca359c57d4d6d857a10e21d4c3a903a60bea116c22f045a06cc1004d6b8b1e16445614d69906625ba6b3c2bd067210e26b2c3fb0621358e4b387c89ac314b42ae4d5f87fe0ff45a94d5d9042223c1254d5b82322d1a6accadd1aaf163c5674d55913e271a4bec2bd12f9354e170890496c72d8c5854d519542353e2c78a9c9a9b1e943d38ae690bf217c4274d4b8f0e299a5b1cd450b1e2d8a6a4ccd31a8f24144b34d458f0e2b626a1ca750c1229ca6a0c65f1a812f261f78bc9138d35063308b2c9a7f34fc19a834114d534fe528832b14a5271e1d089c69a7b1e943d18a9e9a7734ec69e8add0c2e2b4269ec60b0c1e2b3a69dcaf115b618245734d3985ce0c3a69bcaed0bb22b8a69ac52f0a721322699ca570d5a2ada698c259195d34be6978a53069628e2697c337066a28d2696c185026934ae3588a689a530aa415681c89a4f))) (q (q (ReplayFast.packedGroup 6 0xae412487871b6e1ab440487a505c238044b48967123a228c6fb8ded114237fe565859115b122860eb89b3145a27d432e865f0cc22bdc6ff86c11141380651789b510121e941bf87cd19a61f241f38a950e161c341af8af7063208546f8c9eb08c2116c0d483e304ea2d3a6dbc78715f90ae615c8d6d94ca1fe62c98a5a8d7336dc6b642b985721fe435c4deb936e06ac2a086589b6b075c17083a91b260bfc5a880c71bee244c6cfcb5510ad34960eb822a990f028404f874e98131e941fe8bcf8e2a1f2a503c1d71b3d277e0d5835d08b91fe63fc8ad70ff221be2c88ac88c83321c05280a90c82196a35ccafb158e0d0435c42b9940e277c12482b91b6a1fe45808ad70c0e185c57185f1145626c45e786510aaa2e7c59e87c28573277c6da886f0f4a09241bf8deb0ff2292c0d58c0912ce0ae456b4c09945626c43e687c91a4a0f9c385835d08ba11841ee8b4f053a27aa15cc2490ff20b843d28563149612b448d8bdd120a37c44b4896b110a24f452581ab145227c451589b1135e1e9417086390d5a075c32f865d0cc237dc6ff8323064e371c15c8b51107e20e443d88ef103200dc0638c0906020ac41cf822908ba08041f380830a9226da15cc25d05721bc42fd87510a82196a6e3c2e10756371a6ffc2e10752364c17f8b4d969a20fa6fbc4870dde36226f8c249035628a44f889af0f4a0b841bf87cd0f9234941f383ff07fa1c4c1ae8b2b08ba0e7c6c34deb9bd6165456b4deb867e1ad235cc6b90f2135a63d283ef1ada35a43e649df8492277c503cdb51bd637cc6f88bdd119a281a6f9c34106722ae2503c6b5140d37c66da86b5138e2ae26f5c3ef0ff22ae26dbc8cf119a232c45188bd172e0ea464681cd870a07341c14d6d874235b26dacd7715f5359e0dc824a940f2ae41d08d6693bf200c437cb0115fa1fe61a086b4849309243fc8a8114ee277c4378a071b62201c53783ef0f4a29dc3e6896712ae17945de4a078ff22a0453b8a071b63183c53949b78e2a0ad44db4dad8bce0ec43d94a078492277c3d488130ff221bc5408a7b14ee16845034d83875e1bd637a87b0940f1e945388a071b061f3262acbed0dda31545bd4a078f4a0f9c1fd8a6b06be281c3e48d8392ce255c2f289e2940f281c4c4870b0e1a29e436086910d1e084c10a849f094237ac0214c79858609a41d787b0971f24d438d49df8ff229fc3c3886e936f31e43e5486f8ff2277a426c1f71a71122e23b850109151fe6124837f05c204e44db89f9146229a43fc8bd5075a2134581886f06720cfc55e880715fe075c35686ed0f62256c4ae891d110a228c49e8c171b1219d41808af90cbe198424284871b0e03340638acd107220843608037108637dc15c870b0b1608a2437ca691b6a2bc2426c5a315e11fe609c8b050f0e04e40cbcd8315e104e617082490f4a2c2c0cb89e51346287452f87f915de0eb4426880715660fbc19c8b8f0f9a2f443e58db11b6e04e44ad895512c2228c45d88331b260e1421d817110de066209cca1d13ca31ac2ee8139138d2e3e19c83ad05c225a44b3896f1146255c45e88331b2631ac1c2843b0bba17a40b28b8e909b065c1248b0b0ff22bbc1d68a5f143a268c4f287a505c22bac4268dcd0f9a2f443e587151946256c4aa88a311760e140b88b2b105a15946d64db7875a0b8419f8577113e22a445d8961070a31ac0b885dd1b6d37361d68cbb92ce255c65d4dcb8382092a6ddc8a305f921361248b0b032e1fe45758aef14be21346e6895b1b96228c56889e5134628746eb83ad0f4a0b846dd4dcd875a28744d189e50f4a31ac3d885e90bd61bd46af8dcb8c3e2b42426c197161609243fc8aef075a297c50e89a313ca1e94170884d1946256c4aa8b970f921c4c6eb8ad1134627946ddc5631b5b22746c3c1d71b96244a651c3ad0f4a32ea426c3ad0f4a227c4548b9712c21f2463587b10e2617a42f586f51abd1fe652f8a1d13ca1e94170837f0ffa1fe455983ef07420ce465188cf119a232c45188bd172e0ea4646838507061f340e6cbd10f9607340b882951099065e0cb8dba8f8f255c45641979be22c2c12481970f4a377c1d687c70c26184430785e518d625545cb87cb13ba285c416c2e112aa22ec1c18295070a256c4518df5010a2114595889310d237342b48dad023a07346e347c78f4a20b23a6cbf518d5065e1f781970c7b163c5574577867e307a0cbc807032e183c2f28a1713ba183c56a82e1075a31ac4ad88a312ba24f43e38e010aee1bd415c863d0e9915de1708c6b12aa22ec3d283ad07fe03343088dd710ca182c063811d0712256c6c381c10aee22726e4cbf505f9065e6ff8df905c20eb44ad88a3123a065c4f686ed03ae1ab418085811b11065e6fc895f122a37cc4aa8b9705c20eb44ad88a30bca37240cb4e0183ae0c020cbc7a50f920b841d688a31bea0fbc1ff81d70602031c2bb889d122621b46eb81970a3a18fa6f9c5e51be537fe1d682e1067e37e46fec95b1bf7228c60f4df98bca31aa6fbc2b90dea1d226fac02700520c026f9c0a1013a18fa6f8cb0b1bdf1e1c6d44bc98f4a2f226f6cda7120937ae6c680ef063537a61f787cc8b8337a42e544ed8b7a13b42e04de9830a1742437c84510dd379e10a86969bcb22f44664ce385c20eac6714de389f62d42612c2e107563092124c2491a81) (ReplayFast.packedGroup 6 0x1a5439a82169c2f052c48b4e1583ae1ab415e8a1f119e10e2709c617105d384637d86e09c1f1a4434b8e0d8d821292705c2af0846382639b80989c0f103c3f887de9c0b1bb40104e03819a37d62438481168d37c642c89549bd7060c2144dd78e721f726e6c6c7099536d624b8499165936be1888d8b916a1e126c3c55b099135b623a84aa9acf156c32d4d4b924e1a0a65dc1530735321e1888b6f96de22b263cc39704ea0e72203c2df0d36197460b895903ee24641db8b7f16861a0c189830f02e6101a631c3a712f931561db833903ae287a5d9cca9168b246c49c4a1f923a228c33a89258f020bea452c17f0359225e242856510ef367c339463b8f420e3455044f3943e005c00a8946896717342e9815f0a0601d2257c66105c62272241c1d1168909ae1de86f90f6105de33082e31209052e3ce86ed0cba1a6c38684af0f9205dc3408c1318c6249c623802b09ee246c4ab893b16f61ec46438747029609ac03188c30c7623cc242854882ef1e7434d865d0dda05dc49d8939123a255c339857d0f5d05de3ce870d095e1f242928483007a1f2c49281770d3619743768c870e8e212c41488ed11c212cc3398b5512ba1ebc279863b0a9112ce292846709e2126c3078548895f1c3434d865d0f3a1bb44b4896712d624746238957127a2dec3398b9117da31543d787b1190e1d2413581b309ee0a2c0a58b51108e225c43b82bf1a26076a241c70d0d3619743ce86ed09061f244b4896b123a24f4257867289071c3434d8483190e24ec48e881a89071c3434d86ed090612cc3a34483807a1c3434d865d0f3a1bb449d8939126e24744ab8b9716f619cc5c887af0f621f2c1358483029624945a888a4924b1c3434d86ed052e0a345f689250e91229629288a182ee2caa1fec20d06c609021efc0c305ca0bf2115c01700320102028c2b904920dfc45087a907fa0f7c40583fb07ce19046bb8a9304560144452422b91420ae41158248945706ac08449df8c362ff21fec8a107de0fec1f382b9049208ac6bb89de84570eb41f783fd07f61d043d282e106fe16ac2bb89af13e228a45498ab9113e22a4115880b172e25842ad8c6b0f6217542f485eb0dd61be43288d5f0c0e362a4efcab91016277a452cd77149508ae19f83ad0f4a0b84452889f1152221c45d896118d61ec427d8d75135e28a4564804903ae1acc37c822b045e31e444a889711162d4409f8d670711277e54989df149522861f783fb05721e94170824911421e1c54a8abb100a0d7c3cd86bb0d8e2bdc56581d7090a19746ea89191b4e2162450c3ef07f60f9c15c87a505c209246bb89b114562c0455c87ff11420e7c5cf85f90ab21c14328865b0c0e113c0d5877314961c2c5d9857691431ffc5498a2b1362277c525833f019622842f887bf0bf6075c57182d505fe159422f889f0c962164608877280a306ac1ae846104f60f8c0af815b0cb604242ad80509947156432d48a18ffe19043e18bdb035222825c3c5650b79260e16a87729143117c3b2865a8d171bec3e142b984920ae40e68a630d1627144c18a01075a1e941708dcd0f9a30245e88ca312b6255445188bb07060e140b88845010a2cac43488931b8a0c046e380c7023a1594489889c90ab15fc17e468b875a1e941bf83e707f60fbc5298a571ada20241af8a63130a280c3d4879b063207b437687b112b6311c5f68a61042a1a2c6f841cd8572092442a81cd075a1e9417081d70d5a1bb43d8895b123a228c33d88418b020c02416cd87165507364508841144a26ac4f68607075a1e940e68339067e2adc5248809035619542ea8c6b15aa2554310861f0c2e20b20e6c3ad0f4a0b840e683ad0f4a0b8463587b10bd217ac5c38b511396227c45d8b9707060e143e58bd102e20a5459541cd92b6255445188bb172e2e041d481cc91430eb43d28cbb114232ec651895d127a352c050809f0d5a1bb43a84d4b9976328c4ad8901123a352c01e803903ae1ab4376867513ba1dfc2c64d4b99461e944aa8b970f921c4c17083ad12b6228c6fa891d07fa0ffc59581d70d5a1bb46c3867499770eb43d282e110821f344b489671146255c63581d70afe0c02420ca2513561e941f383fb07fa0fbc5488ab706be20243cd8699063207b4420833f149206ac230845d053e09ec16d484183ae0eb44e588a51152221c4b0822718d61ec41348c790bd617a44204be78c3e2b5a416cb97105a1f2a4dbc6ed0e8d26d61c18be70f95215642a82b8914332ec3e648558f521e3240fc9570bba31aa35cc95511aa16ea1d5c8c112c10ae615c83ab1a9513f615b843889a70cec60f43ab85721e94170824911420eac3c389f5145a2bf455d83ef07420ce435c43ab8f0e2bf456c88090d5a075c51789b3136a28b44fa86070f4a0b84310861f0c2e2b942b18855067e29340d586550cb217542f985ef0a8201d412e84fd111a134c1d58dc7114a227c5aa88bb172e216440f8c090cc2043c6d744fd8f4a2cac6eb89b689a71ab44738b510dde37dc24389191242216427e865f09a521562b188090f4a0b8442a889f10b2197457b8595149a0ddc3cd86c11ad3164456548558d5a075c4d98a2d13ea1e9417082ff1b6a032c5958dd71bd62932311c8550c45228615c88a10f0e2bf46b48aba9c0311e429984a49bdb195432d852f0abd35a619c8d689143)) (q (ReplayFast.packedGroup 6 0x1e6a4d4c58f129d01b60098011001e396c3c3894913521e6c72e89410d8e352c01089b913b601b44864e5d802600440078591129d26a60098011001e20243f78805132a26e401086ad1351396e01180130022003c1b289310b2a253a3a6c74d170138c639a8e308fcf1f9c3ee4e4d8e3e1b82725c18101e11d5e3ab86569c8f1afc5f44e29876607641814e278c4e393270ec67309de1342705c3a105c22562064c3bf01920c0a6d7c61f17f934b60a5802088ff11fc32f86769a1f1dac12249a98f3a004c008800f02961bb459989a912b600b470e406d8046107c3ee83190fbe0ab40364ce987f22d4a640c7a30c2e1f323fec7e70fbd0ff60098011001e1ff43f88949029626e2018c4e10e461b82016c023005a00c436183fc9733172c5b2c53d0dc1270e39b862f0fc505ae0b4816b0f9926b63988696933b0a8416e406b84320ab4035498d857a0edc65a497b88721ec44bac957119924ce3d087b092230864190459f8fea167a484c4c31281167e20a87dc8b2f004c008800f133a165c2cf8d0f13010a5e14b8908837706ec0d982fa92130a2c21c40ad815a2d1a011c023121101b63158e268047008c4c4806d132a26341988ce89213008c4c48ce90026004400785a38f22168c2d386a90d6226944a089ad00662612416c5dd0f3e1eca38dc3b305f6099421c4023933a008c2c789a483e70b7c19283e90f4e36ba07cc8cd12ae3082035c2a50dc501a6157842c8047003c0098011129e38a43c38022805f095c5b240239c52008c4dc87ef05e601b4035806900260044007894907ca03e401787a10f3e243448486270fb6382c3ef40f980da26544c680690026004400783e707d224343ef83970c4e34b2017c06d132a0edc714802313721fbc0098011001e36f44c08e4706f224444c682df064a00bc01680f90876063c08080dd173232042ea865481f30edc46788a31385008e07c80130022003c6de89811c52391c1bc89110ac6263416f806d132a0c94179806b00d20fd40f9894907ca1e7472c8bd118d2008c38d830e804725ec4ba879d076e008c4568bdd105a241238dc0130022003c6de89811c8e0de4488898d03ee25ec4ba806d132a1e741fa8e5917a231a404289330f960edc192802f005a392c080818f087623344ab871b0dda344a72cc3b707ea0b7c192896912de228c457883305f60c3c72bc21f1ca139563ce85dd0c2e376c71541f38f0e38a207cc0130022003c6de89811c52391c1bc8911131a0b7c0368995064a0fc415981f3061e22bc4678e5101f1394e3d18617189939461db843887e70b7c19283f301c60c426c8c3b51b21393e3158e4d8fe61f6a611c32507d2308a725c98d05be01b44ca83250026004400780dd01ea0604188818707d20e5c4864e29802600440078593128900ce019802d0d9638a2723c02f005a003c082810902f603d2721c95b0f6538961f283969c2f095c1ce4dbd8b2a267204cc6ed0f7101b603689b1133a163c2ca80989a97004c008800f0d8e1b0470b4099934a02644c04cc183ee352a41ac8071b7908fe6e487b080db01b401780130022003c018823f13120f14183832306ce35d448846f5842e1a4211fc98d00260044007823f12221ac4660417588060c440ba87cc89ef1bdc6c484f70f5d16be057811a8b5b0ef437a423f931a00cc01680130022003c0188e2505ae16b44d285a712821b2c2ad823f196e1314156868d043516b671280130022003c2d685af1282260436588349c4b0cac0098011001e2c7c0104ceb8c161e8c3e685bd07ce042c1cb406d80da33aa687c3731bbd33ae0078011002625140098011001e26462c9894e906b0dcc712406d801e0044009806d01f31e1c4a4409986ee377a036c9910132263403680f9131220d4674c789136120d64c6883506460cdc6ef898090bf17a43d748358f2200bc01685ab0d6226044c281ab06e6042207cc9b90f4a0fec173897b12ea008c1d68ceb01f20bf444f88a3172e2d0c45d895b1a1e334c5e8831119d20e146ee8c6b0f6205d442584fb027e20fa07cc3ad0f4a0fec173897b12ea15fc635883512b625544578b9711760c446698bd1070a02b407c816d0b12217a704c0df0196321a6efc02f005a28aa675c02f005a0c8c1948a2b130101b604c89b9132226340098011001e2694675893f001e004c00883fb134a1e946ef8909075a1ea46fc87a507f60b9c034806d12aa2e5c45d8cd3070a181c08586050b9933ae0098011001e1e24704409999d6391c721840f082e106404c80111a3d390e0078011002633ac72187dc937f26fc1cb4e4799d6391a724c4450ca9391e008800f00261f6c721c7f70fe2391a704c5a3128933ae704841919d6004c008800f1c86391e4a285a313491b7e09786de9c8b04bc2e64ceb8fee33aa721c4190fe21f7c31689a51c83163c4ce4e098e72382271fc3cb072938f61e2839499cb1e941ff8ce49c771c4c30f87d0828710fc0a184389c731fa43ed4e37856e33a43a44e35856215043a84e3383561952718c2570dc538be15386e89c5b0fd41874c758f4a31d2715c79d1841389601680311c4938a62ad84ca964b18ac5924e278c5a0262712c2d70489388e34786950e56085a710c65f0cc2206270fc06b005a00c41208245053e0b7270ecc551221385e70b80209c370af44de4e198d1e) (q (ReplayFast.packedGroup 6 0x194363855b106a19441bb8375009e3bae6e68ee9899211d45d74ee7890a125434f8c129dcb1b1c2604ee394da0b9c53544e98f1213a2770cab515662adc557865d0bca1bb476fc5631dbb37c43d74edb954a29545518a0d150627442034ed983ae29524fbc9f714a53b5e2e985cb02a604ca76ac06f0c093b4e3768a7a9da31bb45524ecf817a04ca766c69f0d362b1a765ca7b14f2206c5384ec980ca00541154a158cba2852763c5e50bba2b72762c5a1158d3b0e76085d30b96054c28486049d8314ac27f85609d7f0f842e985cb02a614343024ebd84120c6275dc06504ae265275cc15b07c93ade1b1839d038e08626f7cda915dd037e3c380df1bde2bba704c4251bad22061bb845c81bf1e1c57b87ef1d6e037c3ed82af11021cdc75a48818fde037c3ed870b07ce1e1c56c878914fe1e3c20c8427030e05f42118abb1d262aa46488325074222047048a4c96df2dbc3ec48818ac619646b4865d0ab6345457e8a67110207ce5dc89c681bf1e1c56c85630fde19743c48a7f0f1e18ac0c586271d6a2b9420b842508422aec7498aa919221e9c0f9878501be22a452689c714ce345c6b44eb78f0e1fbc3ee87df0c5618b439c8eb580ca005c00c801512913ace2558eb1898e1324283848e9d5f0a841214ead830e2dd2755c7ef0fb53aa612386e89d4f2abc56a8a5b076e1bb419c89589d4b01341224ea3809a090a750c2ad169d3a7e2d28a389ce716945204b4f80ca2d3a028c2f300a1073610e81cc85731f1415c413985e604e2300c32f1ce517f62fe80710c01014610e80509c2b0ce470a41cd8f8a0732011c029004501b6014806c9b6b00f46da42b985e60ae26eec7a11bb904e63e281389ae3269c6b84ca78f4a329a6f4c7a51bd1382e19c8e0a9b5b1e846d64df78d5a37da6c1c7a11b05347e29e8d1e9d0f1e8474349738d4225ca1fec0a107f9277e3d189de99a71e946694dab84c6372a2cbc2a51b5507160e285969d3b14d43744e9b8e6e3a660328017002a006448b4e9780ca005c00a8019129923ee47d8e949c9702f47254e9580ca005400c801713493a4e54a878715252f8e0328be2969f005c5a74e9187f634e2747c3b718b30c9462c4e8d87ea07dc5ac4bbb883e0c62024c04917763142745c7a1075a08fa744c0cb06520bf270dc3a71c353a1e1d687b09d0b0fd45ac4e83874e39dc4ba8e1a9d0307140f24be197c2130a73fc2590dc539d610283189aeb006c06c4c2f87d230ba203c6ed080d0b062e48396851b10ec220828d058135b636684ca99ff0b7c1894cad913e2d0c69c49358cc206cc33a471d926a1c7263ec01f094930f620a8bd2946732b45134a2f85be33fa508cc5d0f95282e2f28a26906337346b684c880cb01944184a038cba1a0a497c3471ae922ce378883e905f0cb41fa865d0d4207dc341892f071e22d44b58c7d1c5919063a18a268153091412181c303d10296305882e81470b7c17e408b826a0e5a044c01b026501960328a110c82202461e40878776019e2f587b280cb30f405288b31cea28bc73f8a3300ce02a432986070f121e74044808701162d8c032836506f2282c5018e591829019605280a300ca042408380b901b112ce15b84b29cff19043f78c3c9cfb181c3ed4a19865e032c1db82df16de39ca459c8b3143139ee06583029cf30d6c6554e778f420e9c3d8451b8a3614a43a34e758c821fec61e4e7387ea1f62738c4e30b9508d634b868f046a1b5a737c321046a0c6a0c8c191087539b6098839a9ccf1bb473386729cd704c42e84e6998921f2a733cb5512ba1eba732c32712b103ce07980be999f333c10b4e6388021c543e84e618212041c05c80f49cbf13242658e5d88ea123a72dc4c91ada132a720c87f03f9387e16b876e9bcb0f7445049bd87d20b9c4de8de50705377e12c86e6879f0f341e78074926b20a449a4b678db20a045b389949b7b0a345e74d8d8f5e1ecc37983b1107d352e1b78371009d15ce288815f00e915c62b885729a63053409a4d23923a228c49286769a43082c3484c298dee30a2679c4190fbd32be39e84170fb932665058017002a00644a54bf390020b5c3bb428f8f962f440b5828f16552f6e55d8aa919322a525cfc55b1016196a5afc02b005219ea4ffc66b12491e663858798926327fc00b8019002a24c25acc2df064a0c3a259c2bb16a5003e00784b28457003c1154b4f801e363259ec00f1a45274e0078d30811f003c04749b9801e2fca4d8c00f1a410236007808c8083003c0204091801e0242021c00f008501160078044934b003c4e945fb801e17ea4cac00f195d26460078cf29313003c5ed4985801e2e7a4c0c00f16b101d600780749213003c5a748a1801e2cf23dcc00f16bd101e19384068b471e8c30b87c88b2f09cc12d448382aa117a1fec51b11410a66007847d0a82011401f84b51211075631083f90fa1073e1db87b880db121c2408482806707d414c8682804707540e78b468027074417182fe80231b243cd400f804626240098011001e1e24016c9911289008e0098011001e008c191802d136236f44c08e5d1c8225044d28ddf132a0ce44c280330d9a387a016c0130022003c19e8341129a165c4c240238026004400780230b462512011c023002600440078e41134a01b44c2802d06c6245c72e894100661b340108e1f07fa) (ReplayFast.packedGroup 6 0x2d8a6a0c7930ca122463e786410e82033c3c4878714fe372c44885d50bca177460e8a7714ea138426d85cd03062f8c34886c10abe1942448c7890f0e29fc6a08a810f3a0f9c37688909b971e243c38a7f1a822a043ce83e70f9e190437687930d221a3c1558891019e1e243c38a7f0baa177460e8a750a66372a6a0c7cf0f12033c6428cbd89d229da3e7c6410f121e1c53f80cf14f2052c5408cbd0fb519063c4878714fe1bb40678a05130e1c2c784864115021cc439b8a7916c6197434d81630f9e29ac6a087df1bc2108c53687a113c60b9c733895b12ba3b742408c47127a15a450186810e8e14645974d418f1219045408cbd8fde35023e7c789019e109c3ef8795063603b47798a728c831e243c38a7f197a29bc784870b0dda033c3ce814b14f21ccc5b18f0f14d63c4c1f38de10c821f3a789c7890f0e29fc0a58a790dda3294513895d127a32a45288f1186c632aa652c0cf0f121e1c53f85d50bba307453a85cd09c606040968ca501193c3e3c4878714fe1e740678f0b182a17542ee896714ea255c2e68e77025e29b265ec7890f0e29fc784870b0dda033c7878a81029629e43998b631e2232f43ca8c5b0baa179453b81a30ca932f63c4878714fe1e7462d85e50f9229dc4b388090346255c65e845c9e231e247878a810e16033c3c38a7f1bc2316a787c7890f0e29fc78480cf0e6e1fc46798b6298b71e7462d4f0d86be3c12785c79d144e1d0c60a4f098e6a1ce43928a7915023c1e0a58a7a9e0b06240c5831a9e0709c416c4f0184122f4a067c789019e350277fcc750e8639da77bc20704813bd610a86909de30fec707c90512ce1f4a6f0c2af0f121e1c53f85d50bba307453a85371b9717340c18b62819f1e240678a729a53062c348868f0a722f8a60ec7890f0e29fc2ea85dd0b9629d2519c065026204a409784e109b6138c5b18075127e095460686e3055e34a413f8394908b24743c48563090219cc42886990926125c3478a78837f06fc12543818f121e1c53f80cf0fb62a043ce83810f9a0f9c60e43818f12158c06787db15020e0453a88450baa173408585cb0f0e29fc2f585e9050e1e74502898712ce255c45e8a3307ce0a9c37186eb0f6230345368e77075e29bc4238411112629ac17389051b960e2a606c06509c6136c094813100ea2d9c0474a3392ce22f44ab87890ac6033c3ed8a81070229d442285d50b9a172c26d8a3302161e1c53f879d1d7629b46f08a6f1cee0fbc1d38c0c9bc3019477a845d08b606a41648074946701940a88909049a01d2422c7890f0e29fc3ce88451d7629b460e896712ae289c3d989e3177a1bac1cf8a7b14de0b3c519876e983b01943c48ebb14da334c6f48a6b14de0d7c18c82a5053e116c230815712110e0614387890f0e29fc3ce8a05139217744228c1d12aa2e5c46a87cd0f9216ec2de8523099a05bc59587890f0e29fc2ee898713923aec3708a6d0dd60e0408c89131db930763c4878714fe1774513882d0dd61bb41cf8a7b1d761b8c536829d177a1dbc5378a338f2e116a422c7890f0e29fc3ce83e7054e1f344b389571465033e3c485630f0e29fc3038ef1019e2a043f7862b0c5a189c3ee8b6314ea108415384170f3e17745368a6f177a255446a8de10b75033e3c4878714fe033c53c814b14f621143038ef10f12033c53c878714fe052c53d8805183a383c77b876d0dd63c045b1818b1dfd3c060a58a7b183a201432e85390c4a29d42ee8591144e29c44ad8ee5099224743cd847d046e19cc3508a509dff01943c486071de2033c53c878714fe052c53d8805183a383c13e86eb0cba1e742b1817f0c52061453a85dd144e3b744aa8b9711aa196c3e685bd0ae60e041cb8a6c9def1e243c38a7f029629ec16782a114de3bdc3b686eb1d7629b477ece771df71d0c6f44ef992ae39da77bc7890f0e29fc0a58a7b053a1d843714e0f8eea2116363885a819f3bc43c4867d019e201435d86910d1e14e4422862916c60a7c3ba8c1d8ab6216e2c88a70908b1e243c38a7f0f8a181c2b18a05139229d431b8163031606142ee87410f3a03cc4aa8a27105a1bac1cf876f0dc60e5c138859681e72e5c46a87cd0f9216ec14d85231839033e3c4878714fe1e7477886070ac628144e48a7b0dda03cc53a85dd144e256c4aa88f7172e23543e687c90b7616f414d8713099a05bc4e788451656139c42d88e7099e002424085850276165406740f38f121e1c53f879d0c0e18943148b6301e625545cb87cd07ce3aec5368de919a629bc535821506be0c62079c7890c4a18a45b1878714fe29ec37687b1073e3bdc37486e30b92136c271839b0e1229b4037828104fa39dc5378ef9127e383c404878917c6085422f81ab01b603ca77cc21103913bde3c4878714fe0a9412b82a7053a1a4453687930f2e39dc22d8a6e9de3181c3c4878714fe1c2c29e8ef71df22a043ce87c912ce255c77885dd14ea18a439a8b629de3289c3768ef09df314f4316873d16c53bde29e86070f1229e477b8ef9150218b439c8b629df31e2453c865d0e161e1c53f814b0f3a29ec3e4880512d2247462386810926125453886c70ab61e6c26084c91dea11f41f086730dd61ddc39286e704e208dc16c4ef78d3e1a6c3508a7114f629444028d171de53bd61bb8ef38b2a28da778c71f14f53bbe27184a49ddb))))) (q (q (q (ReplayFast.packedGroup 6 0x19745dc4f238dda289a12ac255002d1d9e3b386549e430f241e380749e3f0f541e980749e3b1ac452d4f1b84b2072278cc40906310d1e52d8347155d372e1c98dca972716cc4f78b929bcb1a743588a6080cb01946f24b6780ca2d9a2b9c0650ae5352e0328d4a801f0194007422b80ca08aa59ec0651679274e03289d2936301944d8401780ca005a00ac0650029006603280188bf701942fd499580ca26524c8c06513212f160328bc4930b01944c2498180ca2602027c065009d012e032804a96eb01945ba407580ca01d2484c0651211228603288a08f7301943dc4f1780ca0e541cb8251025201d278ac6bd0e521a4e25086929e2701945a780150032005c02286929e13197434e86729de709fc0f443df86760f7a6e7c0650032373a756c7dd1d420c826e8caff07ea2ada67aca8d03ee2ba23abc3310f211d5632a86590a12157a1e7c065079d149e03288a10dc50f0e3aa87568627019400c8dd084cf019418e86951d5a1a420b9ccb10e8d051e0c58cf480670c9c0fb86a10cba075c33b891912462dfc5a188891152280c342830f062600cc11382fb05fe149c0b982670866051c42583c29d9f0fd43e84ea39d462c143cf8ae69d471e743d18ae49cf32bf43ce8afe9bc32b8c3d18b0284b71b9c37082a904b524360328017002a00644864dcb854e096a008c375100e00426d9c53308f21392062c06509b601d42f981230b9902de5a8881d018a043c05b4db1803a03c265ec73d0fc532960c08ece990b19543b18652986b0abc15386e2983b17745134b3f82520e6a519c6cb1d45262619b8a6a930f062c0c185cc90b70ee415d84388f9f06ac32c4765819e29f4345c59314e5190e445883e8b5f16fc2dd81710b5d0e0639687da833b1b2c3bb418d809a130a093c127031a1a2c03285fb0c860b54231418d824e063403289890f7e06a432b876508c506360328127019e29f43e185fb05aa06342314127819e29f4093818d835616ac51b412780ca26142ac87c10cb5033e3c4818d14f60e040678bfb1502049c4028986824f1e240c68a7b0f9e1aec38f869111f2049c3ba829f033a2d8c250885b14e506760328789031a29ec3e7871f0d76049c3b689910702033c5fd8a81033a29d409185cd0be6261e6d88a76833b182c53b819d0cb1049e03283810f12063453d87cf0d761c7c34888f9019e2fec540852d130e1bfc4c8812716ee0a942cb8b630242174c53a861714e5049e0328789031a29ec37e89910f9e1aec47c852d019e11e42728a330b9a048c0938b6317b224fa519c0650f12063453d89910be632f24c3c0650f12063453d87cf0d7623e4296871f0d22033c37086e30ede11e427f82a5038e09c42cb84e516c6023403a8a330b9a003c0ae83971123061c05f43818f1229cc3c4818d14f61f3c35d88f90e3e033c2ca858f0b2228dc53b8a71100a0e04250855b16c6068432c47cf8f1229cc2c780650f12063453d80cf0f0e29fc53b88050f9e29c4363855b0f36194432c815913221db43bb8f090e462d8c0d08831906221160328237009d1f3e3c4859114e519061bc8cfc89d314ac6d9418d8f1229cc3c4878714fe033c0c685d50bca29dc2748a6f101238cc77944e98f121e1c53f86ed031a1f3c540814b14f2033c3a085d50bba29d460e85cd1466224427486210c3e29b408584cd0c8228144c389c91cee0fbc1d3895b12aa2e5c45d8c09070a213c3c082ed05de211441048918f121f3c54080cf183a1e1c53f85dd14ea17542e68a3314da13842f28a770e163c246f08b63194a05e45358655166a20244b38ef914dd1f3e3c4878714fe179453b80cf0fde1f6c6f087de831b1d0432087890b22063453846418f121e1c53f87a10f3a1e7c5368a8114ea1904211842116c61cdc59d84e10dc214444e746418f121e1c53f879f14ea1e7454087a114da033c3f186df13863c245b1418d8f121e1c53f86ed0f5e256c62384e9019e163c2c38a77031a2a0464287ef14f21f6c32e869b186906363c48595146e13a42c4858f0f0e29fc37687af12aa2e5c2b180cf0296185c30f862114f229d40c6870b1e121ccc3e58b6307ce1b7c53683fb07de29ac64f8a6e831b01943c4878714fe052c53c86c10dda1ebc4ad88af0d2207b40c682a5055608544ca864114d5063603287890f0e29fc0a58a790d821a3c24f84a10d2207b437687af12b622bc5b1818d030e03a4076804514d6274c320ca6d062b0fec1738314831b1e2453b878714fe052c53c86c10d1e12845b181a1093e1a442568741019e34540c68045038e1ba437184db0e1201bc06c8101020612ec3ca8658831b1e2452886ad14ee06843c38a7f0dda1ebc4aa8b9712ba24f44ad88f7019e28144e4801b025a02fc10b818d0182327c1f3858514de1f2c2438b3f144513a603287890f0e29fc37680cf0c821f3c44887e31502372c513895b120239e475d89d314e6158c2c88a710d821a3c24984a109d2127c2c68b6314ee02342ca80dd025628dc0d0818c9e1f03a40464e7980ca1e243c38a7f0c82033c44887e315021bb46e58a2712aa2e5c5368cd314d61f3c3a08efd14de0d7c73c83190492085440489eb08c2116c0d4890904ea0f8a6e5c7890f0e29fc32080cf11221f8c54086ed0baa17942ee8c1d14ee29d427085cd146629b45398efd14de202432a83810346) (ReplayFast.packedGroup 6 0x2a62823cfdd205229b2822c0ed1d91410e19181069b2f1e946f48d970f9141066248b34a07f1da4230431f969e3b2418f503d954a0ae453d503b817a01026d1cda3155540e655485e5154140de55183ef156930e60c48c38a06b0fd454c4f899f122c0a61cc1810b9d30c66188c75155230e45504b9989c22e62819ca81067a2af26cbcd97156d40c674b890d1bd23d1a817c27b07c5365681686291b2a1732816c4e10c4a172a7f4c6e31d423fa439f4fe782de04727f2cfe71fc9374e1c48dd3070940063d09000a0572a748128c6aa0530edc54c4cf782a233da241c15b0905409e5538a6515ea2bec55c8c63152540962f28ad090eb21d40ed502385ce2a4a810ce951a4e269205cc0b9008134465d783e11a22172a80fc5e515d1407637082a90dcd406e1958343147134b600a8eb51d32005c6968f46a033093480c808e9a232ebc24783e100e201cc688501984060722784c0151d6a3a6400b80210dda3c2280bc1dd03913656049873f1b294056049873ea0272a946358a7aa0230934371500f825a02327edcaa716022bd47ed8afaa01b1bb4743422b84563efe104831906420d847df500b82962a42804c14b156d401e7438a76a00b2a641fa8a82909b21344b4500383462e7a800c3ad071134462e88d110036096a6cac123025a365403a4fff905e3262618cabd155e2acc7d58c309f37172c7cd85d08917122c72686d49b2b36540464ee399223b8a7cdc1851f3508ae00a822b169e0c827fec5a514953fee55483fb15293f860eb8a7e9fb30b3c3b94b27802a04ca4ebcfd913ae11dc3738c35164e0e4c2e9818b1fc13fe612886e69fef2b6453f8a95145e29324ebcbaf13ad3fd661a82511fe71b8c37384e10e7d3fc61c985d29f9b3ea42c98fcd15b53fbe2e186e10a7a1cfa61ccc3915393f7e3d08fdd1fbe31aa5dbcbb700293ed600e84e31f693fb62d28a4e9fd717cc03a4fd7812a3f5a223c2af0fb5111622284470cb13fa60e4808e9fcf16ac2c98a408f9f1fdc3e74fe595ae3f8e2ca8a4a9fc314f400c4fd993ae3f642e18fa703162ebc00f8d1f00313f667ec89d69fbf0eac1c14fdd875a0e9c5374fdb8f4219747334fd987c22ebc00e8fb4909b22bc3c88aa714ca2bd44268a929e930abc7a44fd7812e10ba7dac5d302a6060c0994f8d9f1a2bfa4ebc9d707c21b9c1c985d09e8b1b1c360873e93af3d144eb4fa396062c047da8af493af0f847d18fa713ae347c2e549d787c2275c2e84fd5802a14d47354f5f85c23d7a7d4caa716063ea45324e49888e39227e9caa30e1a2a927e8caa9160a299c0e68a7e9f9f2a9c53e82e107093f3654e8fcb857229ca7e4cacd0b222b6a7e3c2e107420e127e2c09708513b6676c8a6c9f872a5c1958a809f8312546094fbf817a03c27dec3b71c292c6e2d08ad0961f2c3c549832515712c3e5878b1a9f77164c2d38abe93af006400a89d7091d3ee640087729f3702ec7cd4fb78ce621dc5aa8f9712ba39da7dac14b15f53ece2c98ad8897b12f428384909e8b3d144c38c35002d3ec6155825384a607227d7c4210846005a497ca5b125e2aba7d6ca69125e2af27d5cbd50f4a2aa27d4c1cd14f93e9e15786e09f4b202c3b94fa38316060c2e74fa1884e109400b4f4589c21b847a285ca9f3f3e7c1248aa89f3f09245558aa31f3b052c5524f9b829e04ca603c2e1180d0556082810702aa03627ccc56315a933d667a8a5e9e5310547944f978ac62a727cac2d910221dca7c9c9f5145a2bdc5338a9514fe00ce16f80329f232c1456c860f15dd3e3e574860f15a53e3651889f914d22be45408407152d3e2e57f8ad50c1e2baa7c4cad70c1e2bb27c1cf831f0f163c7c2c59514893e0e7398ad09f032cc43d785e515653dfe1ea8074965f2cbc1874f7d80ea136c4d84f7b855610b27bcc181017a03d27bbcaf70bba2b7a7bac07100e60f8a7b9c80b0f9d3dc62c98ada9e8f005c7a34ca39016328a7b7c5070a1a196a7b6c2cb1ed710442304f6985ae1afc1214f678e461c947644ef783be3bda7b2c2ef10b13d8e0f083069ab7044c6ad44c587c213127b0c4270c5a1f8a7afc3ad1d0e3d761d583849eb70d7418f47e78e5e1f9a7acc425084e00627abc209063d3d563158e388d271cec3494f538b56169c51f4f51876e10ea7a7cea10d293d3620483969e9726143e14f4985421dca7a3c0150032250a7a2c53d03160abc00b4f419e820c727a1c41317c60d4c2088ec906393d0634b8f3f8e6a1ccc7644f3d8eea1db413e82d890eb21d44214f3b86aa32aa79cc2bd19693cde00c8015002e253a79acbbd070a17546ce4f338486090413c82dc9e630d5475e4f2f8d22085447d4f2d8a5a1292795c215084a0c62794c8170fb5031631480c49ca31c946f1c2cd0ee133c614f82da8cff0d745f545bf992e1f743968ec887af17742df428f87b20f5c03a42698b9a172c09484db00e902b63ce83f50cfe198c0564145876e1e74467895b12d2394421d8d13184209a414781451bc531ce457889d0cc631ca658c6e91332165a5efc43917be0bea452c36506c6013a1e9c3d319e10cde19b8a3d066228e219bc349066e2a1238dc65b114a1942056c3b7064a0b7c3e5896912ce25bc45188af12ae20cc187831118422cc438d82fd0376052427d80ac985b30b46588e769e4f109465e4f25938e)) (q (ReplayFast.packedGroup 6 0x410a0dfc1bf0aae432c7c441bf960206fc7c450e38dee43145f3cb29141506fe30390df0f3a28a44f889af0d32171c55383ef074e373c2f585e916a243844b48967188e07d45f381bea1c30fbc3ce8a2913e22f443e587191656188456b50df92e62ca486b41bf923622f44b9884716a2224c5958171070e06fc1c24dcf954e0e9c3ce865d145227c44d786990b664154829895b12aa14a438c891d218a2b5c31085631656216447382ef05da134440e8db5090221422e3c3cf0b8e2da473885cb128a138412c89d7073604bc6e745c796ba09445a58e6d073625142e38ddea15304a485450dd9e423c5a86dc2ef1b69435604e809f087d0c4e00a83128a33146434050d38df6136c2ab85f50a253dfe78b83d31efd0d2e1a587f89f2b2ff46af87cc86970d2c5854c659f2a1dcc14e86e486971b542ad90cb18ca0c8c19a83410696434c314862521aa202c2c98fe5151229cc79b81ab08220a3c22e50d38ab6432c86990d4a1b30f4c4c050cb8dfa00b486550d78df20ee466d50d58b2624ba869c55b1016433c7b986590e461c940d1893083eb07d438c8a02a1a30f3c78b50cf8ab6202c7ad86ff13053d6e03a81a91eb543361288074a1971bf426d85ef0a25432601e803b0d09431e2f887ff2179314e26d851280cf0efc03344bf8d3211f462984be9d0309cc7404ce9810e33a20f8c00b03e2126c34250c5890e1bdc33950c3901643060d58ba6a17f05e40a681aca17b156c3284d738e2e35ca85dc40907293d0e7a1831aa173156403a50b78bd617a441f4dfb9bf6051279cc3a71e7142d60758040a15f164c56a4ff38cc61a02107c06b215e083c7f950b38dd626d2858ca7106562a1a4dac8bf12d226d2857c1c700d542b61d682e1070542ae2c88ad6a1533c84850c5d10dba0e6a846d08d1cf21e7457b8a9515761c34767508d8f9a1f2483d870d135142161e38277072941768428b029fab3f545b443818c5e0e02821cc3503163b527f7c4e308f61b8429d90709fd7377c12c81c909c21b8c156873e905720ac3e54fcd82622da463c83970ba62d740af85030c09003e63c800e9eb72d7432a44538ca2114c329400f801e0e5a76ac0151b9d34465ae826899af30d466b4b5d8bde3faa4ebcc35112b1c9475d475988123d6a2e1c40b21190b0e4258895058512f60398ed4891720844474049864e0b7c0fb8048826709fc1f2402d897e04cc016850d1fdd04ce25f85c313ae331c0994477803204bc2e94133805a323c25f85c3005a14344eb90a91a22007423b85d302a604cc03a81791696122c13a8271097a124475f86c50cb23f34407845906d23f9225fc5c313ae12fc8218b5d097e410c2e1802d0a1a123c85083e10ba617dc00e875920b9410e0168c8f097d1d661f0802d097e3fe44c0403393e228a457a803314c912fe2e189d7097e1d646768ebe897f00b4286848f003a124425f84bd07c2170c2ea847d0d323afc2e985f30eb242a4652813302f219643f98fdb0f22410c7f24759805a143424785c31d7e17cc1f085d3003a12f48548133012a05e432c875920e142a6016850d0b863afc2f9807507c23fe2853cab9076e29f2852cd191b45428e3d99098a12f2c0c553905315714176099809520e1303e32e8c0e83cf3c841288cc503ce0b5479082849fdf1b042484c038a1a12422e1cc030c6218bc01685c30a1a41742474c03a146425c016850d214a300c24886c11fdd429601685c3175e407484a50a3805a425c28690a18d8e124284fca9b14b22b145438c9d155942765778aa11df62aca019c0331525426e62a895aa12f425c01685c3203a425458550999f662c0284bcbaf0059425631286290031424e1528318a1231794546508f872a0a7422d508d859e117a845c5912113165451f47678ece194a016c02d08ee2e62843c3b71889421654983f515712b0e2d38ac2a107075c5324b1996320cc419a8a56973317045cc905da03a00624a3caeb091b163c56a42c18fda325a016c02d1a220f84837402d805a34444eb8787058242142e542c193ae3444662802d058233b48418946858312344eb8d11198a00b41608e6b20ba41aa246c02d0d8e1232842c5011e2d41be83785d0a10718c4098802f1fa94206097839c89171af4245507f8a7214f434b507d84a6084400b4fe19fc2299a83dcdd1152141e6405865093532ad41fa8a8e89171afc24549479352251a016cd1107c239ac6ef802ca0ef04bc31485cea0eb164c569425384a6005a2cdcac50b362b4a839cddf012241c6370901d0e7d41be1c886e6a0db165c3714c39987203c2601c097180541ae0478091011a34b2830d061160941a610a83189c1729a45408e0b1579419e771906720ca3b6a833cee315522bdc57e8a6714fe2a547fd81f70e1a2cd41938c4aa0cb0ae453d8a7914a228dc53581f70e1a0ccc1fd8c4b1669418e5288c4f14d525f653c8a5114de25f4535506195562be457f8a69157a318c54b505f875a15da82ec6c109193b6e76d8a6ca0b7298455a89c714f1416659486729d071bb47414e0b8dda382a6b5cd6b16372c6c55f5025a04a2b6282bcafd0bca2baa80fd01f15ed33b63f78cec9df73bec5de505597aa1eca829cbbd0e8631d2828c70d18e9413e5ea87b31fba2aac5368e2b153141362c98aae993b07dc64e504b8f663f7453690499842) (q (ReplayFast.packedGroup 6 0x2bfc55e8af90f16377a0b3c16703310f7e1ef8be0984b19745bd806d0ce52f86612806c936b158c237495f8b56292240ac5ab148d02ae0558fe48f732adc67d8a7a8e7f0944736468b854a071c10d40ab815600cc36886cf1b1e0a44585446f8f4a358c163c7a51aa50a461b9804d0be2200c0d5891f0caa18943148e611eda3b22055cfd91b1e00cc368821d0d9e1a2c57a8afb157202ac1cf81b90f720b1a0dcc70d0cba29f44f889af154e1e941f782e118ea25a44b388a3188e227445e8bed12a611bc7e78383016a06e4148882510fe224c0fe8dc518b10b1e0168f1f0bea136c0c98c531cd612e423d8944815700cc3458afb15ea1c3432e8ab91fb229f451489f11b1e1a645f0881501561bac45081370bee1cfc55387a505c231d44b4891d113a2dec4af8672815700cc57d8af50e1a197455c8fd914fa27c44d78d8f0da200b43e189810bee3dfc12e82c71fde2a9c0ee87a507de0e841708c75136a25144b38c47113a02ac45e8bed12a611bc1c181b9052235725f0c03315f62bd438686cf0da201346c786990be2365437588a10e063d2c5538c7512d225ac48e8c47127a2f827a5c12904d218943148ed51b9f095c1cd4d959b1e17c457a865d1fb229f401986cf005a3d2c7f7902d1b2a3b5466b8aa70f4a0b8436a89b499f726d4552473f825233ec59f468b9fb200cc34c873f1b9e3f643458b5b20992f863a385410d32197438684bf17c12dc632e870d16f6246448d8b7f12721a0465f87468e7f1a645b842c78e06014c16385270dce14dc39f4f7f93021c0c2fa8ff51efd26d63d283ef07420b844da4fd98f16363a7b2c36d01aa069c67e4f4b8aaa314a6efcb5b1501363e0198fa31b1e3dc2487c14b15d517b6031890f0bd92dc655b8b7114f5373e53c8b711569363e0198fa320ea00cc7d185931855360657e8abb20a22aa2674c6eb1fe931962f785550ca130ae56a814b15b12f9e37589d6806700cc5e4cf7116052d262d58a4e960f35f47b28818937f125c429496d8316363a4afc56900d924561708e0e91df2cfc09482a7072d237e1708858912322b4187484d8df600c442687c30ba21704837901d07ba2c9a426c6fb09b63d2a383c70707b61f0a279c01909e51d76790840b08bd1d4e48d8bdd1b02241236ac89d0ac62b5a31fcf1f0f85184e55082e114ed07c61b68a4a806707c401986cb0c2342ac56443af8df20ebc66d454b8b4e2ab2127caa118d629da0eec1dd049e0a121a5c3730356118a0f8c0330d963eea0f3caa3177a2ad20c9c4db1bbd05ae7e68891002904e609485d2806700cc37d834b02722a9c58080330ea61d843ae86eb14ca2bd451489af0daa12b43a086990dfe264437e813702d63bf455c81e715da09240c9818f0f3a197450585e521c60e1c4aa895f16a22e5c48a88ef0c7e2ff42a541e7954e3bf455c8b5d03522e7a0c9caa707b230ac231845f15260c8c1f3884d19a505ae09b8a650c0e2a9c580865d145227c44d784ad0d3205ac576860f0c22184c87183871abe07c20b5c607154e28a44d790cf1572437c73b8dcf12aa17a45cb8b5121c104e61a580330e821bfc4c886fd0daa2bd45328b01027204dc3ce86eb0cba28a44f889af095a1a640c98aed14161794871838712b625544af8b51188e2e5c48a88ef03ea2ff40b5419395ea2994580813902521a645ae8193215229f40eb8b011572437c8538df311bd064e1e790a0827304dc375865d145227c44d786990c0e344457686110c26282c871838712b62d4462381f5165500ce36a8193005a434c1a58033100226143c587c3006229f44c085f10272079a019c34b0daa064c4df8a65157200cc5538bc90f1629f2019c6d50696064c01690d30f520dfc3c58a7d12da00cc7bf818b083600c476a496d8696064c36a802d21a61e2c53e837f0f5200cc4b68f7e806729946f981d715722bd4549905d006607dc16f8b59115a2f742c082fe937f181c8638f8883cf079c553496d883a106c76a84e10e463fc4372416b9656152c0b5863e8327064c3c648df96021e7432e8a2913e226bc56b856312da1e7432e89bf12d22ff446f49bf9146348c257889d060612041728b488b8f377c66284db1e41079e2e381e692db17a48628b292145237e3ce895b028a22361fb8ce890a3228c0a241bf8e2e1264340419386962bd432e8a650daa064c0df8b06905f0d4c18c4811940607b418c41f18f3a19740f887191cd207d20f8cb2b109e237c0f8438792e61be45f341f1911a2d4409b8dad076218144ad89550b9a311c45d810b03e2092c1c345c78816103476a41bf8ab6171c4058aa7037e18a43128ed50e4a3f620dfc55b21960a3c40586991eb6433c16a870b0e461c9476a81a318562a4c8208c4e83272c043ce865d14ca28a44f889af0d3216cc55c90df037e064c5538efd1bd23bec37b896912ce17ac6238063108623a456b881109a2147c38b8680902319742b1890505de0bb44108481092e21420c9ca6516022ae486f879d0cba12b43a086990b8e2bb42f290e30326434403984db0aae204438587230e4a1f2476a8967025e255c4df4811902231920c9c5e50f3a28a44f889af07ce1f344b4896712da311c4ab891503ea021c0318b5111e6064c28a8717105e2a4c821c41d08363b520c9cb2b0a96064c31f45c78ab6432c86885c70c4a) (ReplayFast.packedGroup 6 0x363e3f887df0fb61cdc8374cc194c62a446c78cc0a147168455f505f8b1e2baa81fc7f10fbe1f6c20b84190e6e403e00a80171e6e00642c889409b271fc44c94d559856052c647c591158d160e2c18af7025a2fec3688aa3025a2be43648ad304921654523881110a329e451089e9134e29845518ab5206e416c19c88508b0704b45fd85830cba2c145ea8aab0d8e2b343648a690d3236943c48d931501160e2c1812d0cba1b1c5658aa917f63eac364869915b2158c3c48a7f1fc20b846474c8785c2417a408cc871fb5160e09686c710222fec7d585830da22dfc32e86c90d8e403c52c8aad11be3554538500f8d923f7432e85911ebb296c5578a7306720b846224583825a1b1c5bf865d025a1b1c36486990f123d7452c88df14e224644aa889f05c20eb40eb8c6b0b060c027aecf5d1fb616442d48a409fb7201436386c913f60ddc0d581070cb239840c3903e9ebb19743648c870b22296c5208a7305c20eb4737c33f1889364e17081d7191f216448c8b7c990f0d7c36386c913f606ac08381090ece03ac2f980d898271e241244b7f953a2c8e2c88a9a928b158c52d4811825a2fec36486c70f1209243ddcaa10b422a6a368c789025919964ad8cda88d717bc26a85ca85171cdc7ae40b785ce19742b188570f0a21dc1c7848709021a043418665093207ec59180b716550a262ac828e83bb0c9c53e412d88d61eec14480330e6e1ce476a8419025a1fac3ef412d88d600cc14487bb0e6e1ce476a841902c61c2c57a865d05161b445538afb145226bc34c8b010f421bb45bf8e710b9a172c09681230302136c36c89451cde01d40d88ad715260b4417381dd073e1ec44ad895d188e204444e4b7f85120a2c57d8b010dda2a9c3d087bb00661cdc39c8ed502c61c2c57a865d145226bc34c85d50f5e256c4ae8c4715ae1b540cb868105da436a408c1970d0215bc6da446b88d61e2c5bf846b05121eec0198af505161b445538afb15ae323c55c8a7d07420b8439c87371daa058c385865d145227c44d786990b9a172c4c38fdb0246060426d81b11cde01d45498b0f04ba0fa44088c871b6a304c3408481090e249c4108bdd1b26210a5bfc46b0f162dfa7edce71201e17325bfc46b05121eec01987390e6e3b5455c8af50cba0a2c3688aa715f629f41708b7f1fb617344c3810b030239bc54986d507d222fc7e34fdb991e11aa5bfcad7154e2ae453e83a105c21bbc37887390e6e3b540b1870b0cba28a44f889af0d321dec6478e710b9a172c4c3812d030213344a281b11cde2a4c58783e9190e20446da8681124e2f7462c8d930ce2210c429882090230adc0fd843914062dfc465446b85121eec55c8af50cba0a2c3688aa715f61a6458087a10dda39dc1d3895b12aa3f1448e88bb179a19cc23580330e721cdc76a842715ea311c38586990f1a0d544084291819a0a42643c0e1018e321a3ddc0330f7638e45854edf917e0e123ddc28905162bec58086ed154e00cc34c87e30f762cec2e6848b0216060c549864f1daa105c55c47bb8fc62bec58086ed154e1e8457a865d0baa1eec3d78fdb1fb2256c4ae89550916247445d8bcd032e3b7c55c8f5d882e106476a4edf8f420e9c2354d958bca3b7a327c2e70f420e9c73b83e91eb9122e3278f611b2a1f8a235c9f1135e2a4c17383e9070a0e0c44e81b51b8a11ac05a848a9f8b0adc3888c5e972b2adc5488c9d14c510ee04a8fc4853310943f14289853200cc58587e90be2195471c87370e722c9c2e64165887210ec144816517293e8629d853708f602427acc7f7132533ce3fb8cf29e531b3c5ae85ca9a131cdc68440c596ba03142e54f09a05629ca367c4e11331193e79487e285333ecc019828b0d9e193c58586d10d32433c39b8791215e3f94191804d05321f7c15790a7215206ac21442998e16428c3ef895b12ba0abc7ac8fa1084e247449e80151c0a3c2414c8746a1a30abc20c890d1d323cdc64c87a105ce158c86850a393261f7c1578f59084e428a868c65d10b1354e3ef82af1aa5433e32787db00653f6627089ce8c9f00cc58587f71fb20a2c36886990c9e1ce43ea879106463f9485590cba09a1d5c863c593151142b664c87571d2d42ae18f80ed1cdd193e0198b0b1fb20a2c36886cf0d321f8c3c88fe506460134854864d0c9e39c42e584ab07c20632854d0a7020e39842128ec8a14f05f40c38106a147243474b8e771c0b005400b8e04a1432bcc551901f13c5363e7cc8d8f15211eee26d87baa0df105c20c8eb4a0a30b4422c417b82f60c6a0c6c18d1fc941065548ad9152a158c17388589fb30a2c019873709c23f647f889ce9ebf1e847af4ff18a22172a7ecc4e100661cdc3704f7f8b2a2b626e5cdcb15e93db62118fcd01192c9e0bc814d164d3d2e3d090ac9d5b171463c4e658e5e1f72713c2e7075a39926efc9910061372e64e8a9298170e9c3d08957117a39dc60583829b2b109476a4d8f85ce24126b1c341139516fe20f85bf1d59237e55f8a710ac6237a6aec4250fb9354e2138eb48b07160c33b4c538842274c04749339fba24ca5ccc4e317310a2e1458b0a97c32acc5de8aa096931f5c6e585d2851700cc3908e26832f0e3c49e871114060a2c3a44033815600cc0cb4291818e01b2019c0ab00662c0c6c786cf0da22f841488b4897c302ac0198b031b1e)))) (q (q (ReplayFast.packedGroup 6 0x2ba44878af08da31b444dac58f15a51b460a787890da243ac53f865d1552237e5828ad91f2226d2368c14f0f123e7c03686d08ec73b8c53d8a911492404c1d683291bf91b468378bd50da22bfc56d8a810dda19741708d948da335547c18195809a3afc76184ca829f0654191814f0da2237c57789a313ca28745508af10c762acc568865d07de158c3b18a770c262f8644e81448ec70d641b88a8d0ec6291246fcdc306e23e0a3b5c33b1bf5145e6dd8144832b06545748af10cba053c5598aef0c762a8450e89e513462b442b1878914ee184c163889d12ce256c6188daf1bd23e0404390d70e32188428b476385ce24144568600832b053c0ca86d1a03e32920cac789029e06545548b0515b23e4455d8a7f0cba188e2b185299bd2079e1638966832b1e240a7819500da2f540f3879b0bca412c6b58955172e22ec0678c310b9a3afc2e58d4f0e1639c408584e105c24004255824709821d8c37141e797aa2aac55e8da515020b842f28c210cba37c20a7c789029e0c8c1ba835f06ee237c5778aa115e229dc52f8a8d19ea272c1fd8cac829f201c06bc06d0f3502ee05d814f01ad06560ca88070baa16cc36881e715de279450e8aa115e218ec559909d17c219741d383ef20a614a44ad89550e3222ec31187890c25188e1c2889d02e2158c31146d18baa32920f3c195100e12f42ea806d0f121e5475f8d4f03ce09246b5804d1b9a131c2a8876b09560914127c01f03d1079e32e8fed1f56079c1708d531b51079e5398a7f198229ba0cac1e70f121754036879b0646093c36883790329093e036879b0baa093c6e1cdc30492353a6e1c3791f05093e577863b15a2184c127865d0ac637c26a9d04b12b622742b18e7283cf1e24036879b06ea0ddc46f8b94832b2a8c57b8af915d22ad481b8a4703ce25d40ca4cc18c1e3bea652caa315ee2be47c78efb156914262888508988b31140af815908c531164c886050a1314243bb4bdb875a31125cacf8515a1237e12485a5147521de5318aa515e629ec55b8bab172904b65288ca914dd01b6096878700d91b461248aa28b070af45ef406d80da237c096858310ee33b43f787db0da21b3439b87ef0fb60abc74c89db82fa1d52368c8df025a21dc67687ef0fb60abc385806d15ee160c57986ed15461b4453c87a10d3229844c68ab519e63a6a43bc06d0da229e446f8af71546160c579812d203e31ac4ad88a310ee25de53c8a6120b6276c6c98327151d237e03686d114f201b457c806d1546160c09682b910ef1b3440dcac50b222b4a3ddc327067e28e23a6c97716b112fe764801502a909767718a6d20ca2a020b2c1d102c901b6368874d1dc612fc2c1812d0f761b340368aa914ce2a5453f832703ee363c55d8bab17b501b609686cd1db63b8c34c881b04ba1f7c3ed83e70e1601b46cf425d8fde1fc446f406d8dda197436686990f4233042b18ca510ee227442c890518ca00ac45f895b1232249c7ad8bcd2192097483183ad180e305c3db8a0114a617ac05b811500d933065398a5b1c4e2a22652c563120a249c3418d9519e9206e32e8aa503e61e8466087f118651eee6ff84bf025a1b442c18699194a1eec376881b153a2a6c2428d6b1aa63f023ddcad50f76417c6a9c70b1d55329625f903f02591d3625f812d0da2160c34c8d930e9a33b43f783e70fb632943668dc30e6e354a6e1c70b0d32367e0f986ed1a82295454c8fbd14d9350659385630f423f74376865d126632d44ad891d188e22745e6868305c2087c52841f38cba2a947cc8a6314f62adc3d082e103e532966ff870b0f761bb440d8a9d181f3b9c54d47bb8cba2a9456a8f99158e29ec3d08c0f05c2370a3a6c7bb1bde1b3434c874d0dda237c81c8a55153229b462a895b039d237e37686cd12661e844ad88df164f29cc1708ea691bf19742b1889d0b1e184a3a6caa514c6415c53d8ab703ae0ce43a647bb9bde2c6c82f87bb10371bb432e89330f42256c4aa891d1036237a25fc12d097e1b342c186991bfe2f5483780cf05c243cc8784891a1de41ba25fc4bf0da23b8c870812d0b06382c40486d318ca3d6c12e8699019e3d145ea906f1b3e2bfc7cc8a631522197419381f707f60b1c44844bf825a160c36986d11c16438459385d5019e20246328f5b04ba1a6425f8f44964f0d7c4048c651eb601bc6a086550b9a153c5938ca508220c6a7a2caa9136627d45168afd14ce2c1456c8fe121d60b8432e85631f560b1c3c28859124e259c454891903ea06fc6e38df71abe20fc3e98621109512fe09680cf0b061b44705835f21c22f5483783ad05c2367c7cc865d10ae2d5425f8f449b3f0b8432e814b0dda29a46d28d9f182d3d1640486d318ca3d6c7cc8a630cba1e1444e88a912b615dc3db8a490dd606ac7f786590a9e3d1287acbd521e719740a586ed159a36942428876a1e3323c56a50efa0ce29a454b8a81064e276a705d0ed1fa241bc0a58e0aa1db40f457f50eb95fa1c345825015812a4052874c80908b53dfe7bf8a4ca1cf144438450e58dda389a871cadb0b2a293a5b8cb051fc22dc27a2c8091e8a0b2461a84609e8b20243698f4513d634b437181a304ea118a870c6d10b063e7a86dc4ff0abd434e15d8c5e8b3b2b54563859d1491434667990d10032005c00a89190042206c4a050cf82e61eba837cf9d1555) (ReplayFast.packedGroup 6 0x43047f241b99bfa19bc2f8809915722b5c57a8d0103722c0c65287e90e721cdc76a8fe5039b068432a41b995f62a9c1d082f3039a06e2680c5f10ffe164485e8ac88cdf026457a865d0cdd33462ad8d008cdf02645538b010f422ae41d08dfd05c22b5c2b18af500da216442b8955113e0e3c2698a4b0f622ef42bf859105fa0c0456483230672072c532804d048207b4376866f15f61a142ad8cd09bfb02645854dfb8e1a11ba6e1c6f103b22dea6b9c6a11ae51dae1db876a9b1b360c6c64daf9e6236ba6cfc2f31b3d049e401812686d70b7c1b543d78aca0f5a6ddc7310fde1f6c313862b0fba062c5f186971d2a0a9c3748c350a0a36ca597c31101c6038459740f38f4603ca446c79d111936363d08d8c82d704c40b54c318f8a30c2056c03b01591d36192874c9b5f0db48554da98f423ce26cfc2e11fbd049e3c5812680a31f14028496596be25926cac69b1f89065e34d81969b1f3f6c43b42c3813e0b0a6c0c40b211d34b60498fbe981b006469646dd8dba30326b4c8071dd92d9e12c8b66839b0bcc0e64d55803238120fac6a103e90f5e3cf83d69a9f0b84745484d90022132629c73918a533ce3168cf29a830b848004d319f6a39c2603c7a1180d33062ad8ee4995b0dfc852414f8862053a383c8010e0d32963138e38961f0bcc5874c0f8f8a3eaa5edc1791a6115ce1418572978b0b842f287a11be231aa5b7c3731d492dae04e809f088125de1fb87190fa122466f8904a8ec7413455c40998f0e02621b5c0cb06522dba1acc3710f3509761bc879a83e70fbc5ed414f832a0cbc51b40d788761f8a04cc09915ee053c03680d71b1e37fc5828fab101219745548eed15fa1e6c34d832306be0dac1ba904114fe3d14533889f0751035e04c8ad90ac62bdc32e8aa9029e01b406b8b0503e636044b382c7019d07ce56c8d69100a1e6c4bb876281af037c04cc14f0132202406b806d04ba2a8c768906f153a1f6c0f9870b181d0976036814f013221dc06b825d15a60d64845487790120ddc3cd4359901201b40f9879b15f20d7c1b5837506ee419a12ec14f01322024036825d06be1e6a12ec14f0132202406b806d04ba3b343cd836b06ee3b8c2ce90f519da1f6c20b84450a62434212ec65d0f42053c04c880901ae01b43cd832306d60dd41bb8ee303e60f7c12e8785112222a44e58a6283e720243cd837706ea013c6768bc519e6105c7248445098e153c00c8bae8133035c0a7806d01322a8c8378a9d0fde07cc551906f0fde1e6c3c48edb0b2a0de451d409981320d6440d47b98b222b1204cc7a101ae053c036809906b22bcc55a86ed074e39dc4ad8955114622ec3dc8b6b0fde1e240678af920b60b8481b804d070a32946ce47b98dda39dc4b08833151e193c70d810b14c20de4026879b194a17321acc14f01ae19743dc865d029e035c1ac8876994b192477484ca90ef026406b806d0f360de41b888771c161a6c3ed870b1a8102660a787a101ae01b404c89a713d228845798ab515a6291c37683a70f62256c45188af0fb22a3c5b587ef15f240dc0678bdb874e0b843b54b6b8f361e241b1905a8fb30b9c1978b6a8133053c06b865d01321ee60f983598fde0d641efcf99029636921acc7a10f12033c170889d12b624cc37586ed0f722bfa0f9c0d7029e01b43cd878906c6382c0f98ced0fb61a6c1f3870b1b3d026632e87a101ae026456a8a1713ba2abc5c68a8914821bb41d382e7065e1ec47db895b019e228c1ef8a1e813319743ec83230cba035c0a787890ac61e847ee8ee3113a216445f895b113e0d643d08ced07ce033c1c282fd0216032c2e68a490baa02623ecc14f01ae01b43cd87ef0f120d662b187a11dc622744ad89330dda2bfc55b8a491522286453d40d7829e201406b832306b20d7c776836b06ea0ddc77189f70fb22c9e8458a9c93ef422c56947d98cba422c55f8a7317b6296a1acc0d70fb20d9442880d70fb20d941ac8ad313c71654523435981ae1f641ac8fdd06ca0d8c0a7806d0cba1d8c84589f68fb3053c06b832300da1f645518a990cba21441b8837912ee29b47718a55210e2a6a428ca9d1063165451d47d981ae0c8c4188ab5151e2b4c1f482e713c61f64523837106f221445fd8af893c70e9c3d088ad115e255c5fd8af92166336a418c14f01ae01b432e8831155e0e9c4f1837106f225dc4fbcf5d157d278e0368a410ec616a455f48318cba1e84036856310620dc41bc8ee3120a22b44bb8591213d25de402855b174e194407e8eea906301b48458763900a156c32c865102b22d740d6809510621bfc3bb40d7829e201406b46d19cde296a0cac325065228f20a7c14f032a363c0a781950fe21f7c1f38d930da22c9c191836b06ea0ddc76d876320ae407c2f290910dda29dc7138a5e8ec73b6c771876313c6256c45188af12ee27dc69c81f714a228d41d68c1e964f053c0ca87f101ad06560ca80df029d06563c486d1032a2ba431d8aeb1566184c5688a770cba158c6f88b32832b1b440368b2715464284569895b0b4a16444518a47158a065482d4b278da201b459387a1154a3b4481c8a9914da1a6c0e785a10b4a256c54d8a3b18aa065452a4b278cba1b440368b271a9e0b840674b278bca412c4ad889d1f2e158c5938b1b032a354a64ec2e71b163272368cbfb029f053c368890f95de)) (q (ReplayFast.packedGroup 6 0x305a58dc2df07ea0c9459740318f0e00c43c78529163629e453f8a7b02962a0459c839316c6357e2118d4896732ce4098802e9a9304bc63780930c622cec7b64c538842108c74b4b3b89c611da59cc73904ae314c27186e8872718bc4e184e10e6e2ce42e984bd21ce0e4c3724b1b9bde00c458d890f104626d64da858f18552c6e0188b3b0f1e14a458d863b1a92163c6ed8f36963700c46af902515a62b445578ad51636308432e86ed0d36256c4ae8e6718aa247449e847d14b62f342d286cd039629040268379048a38d42654d5f9c9200c43c785291abe163c5594d5f9be2107c2c78aeb0dda1a6c599895b18aa297c1b18bbb063608246af4df18cba158c2c78aeb151a2ccc684c2df1be12cee59d8d091bf712f48734ddb88421ce475d4d5f9d92352631887b88adb311c45782df07e622742b6856f1b6a2084340870f109d303e0a38c791d7202fa5f3c31b1d6e0c825f0c7cd0f920f9c38589d285831e7416f83f5064a2f82018c787019e0b046078be7104614d4303878f0a52377c01881290dd61744686839707ce37bc3ce8ddb1f01303e5f3878f0a5204e627081391bbd2f9e16087870f1e14a45f38635028e06140c4818b1a1a0e7463c85d107ca056c05f87ac97cf1e3c29487870f72389c4eb86ff132209a468688ee91bf2af454b832505be0edc57c8a6917ce25623dcc093025e17342e985031a1a18141cd815d02d61eb6271825901190b063c7852905821fb41c08bfb0c62005400c80171e6e00fc68d8591128a1b1c75846d1a0162a52311c7a10f4a2c122d6c74f0dde15222bac7a505ce3522145c7df05161f6a2b3c24504820a7c10d4529961602ac06741b9884a3812055c1b903ce2bd455385750a5219743138b0301562b5c57a8627160618a43128ed50ac6181c2b38dfb15f5159e2c88ac9059e159a294c1e7037215d43138aa715ae158c57a86070cba2c0c2948ab88aeb079c58543df86c23d5a0f3c1b90aea079c1ef865d15450f7e31386250c520f7c32e8ad30f722be440482f308aa0ae4237c37519710f7e3c387810ef2189c31286290c0e19744d38a211d322be455a8af7050e40dc77d8efd0f9a17a42f5896712ae22f46ee8f4b108e224c6d541e7837215d431386250c52181c0f38ad315462be42b182c712ce0f7c237878715ed11be569856305e611bc24189e288df2a8c1d68af90f4a0b8442c8955058e259c51089a713d22bcc743846f20aa019c2d687cd09f61c4c6af43df9bd22ad212ec6c904b9079e0dc85750c4e189431481e7153a3e5c555890d07be1e1c54e8b2315520bcc22a8f9c87bf2aac3c38b2315523e7454c8aa9181e0bcc40287ad0d8e1bac3cd8d1312b6227477183651061079e3c382e1037215d431386250c52181c17981e710120f7c56c8b050ac61e9442c89051232259c2c88acb08aa2bf487587d31ff60d7c3cd86990d9a370c7a2445589061b1c31143df8c521894313860708aa1e8417083df10b224144aa896718d6019c743826b0bd21bb44f689ab144a3e5457f445585e6079c24184548c47156c0088569809e396a241c80910ee06ac1bb8e390d9227ec7308109020e03ac76480d9059e10442414455875a0b8422a86c90d8e422c5208a5b1cde2afa22ac3ad05c2115479b8a410ad22afc00886d08ad31eb400888350dd6188c52d44558f420b842b1859110b224144aa896718d6019c743826b0baa17a43758455159a284c4cb89d91f291156404855b173e115441a45678e4a32da0f3c2e103ce285c56d899b13ba2abc56c87a51df60fbc1d085e90bd637a44b48967114622744ab88bd0ad2159c2bc8ddd07060c0442181b51041188e191895883cf158c17082f30c461e8442c890512aa259c2c8893320621bac46f87ad03ce1bb457f47ad900a1b1c2ad87ac91bf2ab46f48acc8aeb15d432e88de9c93163c5744cdf900e0dd416b8d070c6a062c66f4d458f0e40e22bac57511bf26d457445758372181c17985751c92399446f8a9d15b62b543d2870d0f92259c4ab8f091a89237e7328e4911be39ce3c38bc5a0de2aa246fce651c92181c3c3856311be2f145758dfb15e1237e87588de9ccb1fc4318862f1cca375c4864e658c5e18c43f88e651bae3cda732c7f11cca375c2794e65978a037a6ebc4171bad39267c18d6b1c730ddc41a4e2789e6163c79b4bc58ac62f12705c4171c0b1fb47324dfd809a1b3469a8635031205fc68a41e783ce365a6a9c57905f9251600a8019002e25022bac1b90aea2514680c787155125160dc85750c0e25143c3862395762b643118b04928b06e42ba80de8cdf09ec3b945759aa219bc3d082e11dc225147cc8563171a1bb42ba8fb6928b1e841708bc510b22bac4aa8b328cdf354430382e10f4219bc4a28563113a2f144b48ab31bd22bc24a2c7a9204a2b6c77d8aae8cdf18bc31887ed0e421f743378d010ac640ac5688aaf12b616844518abf138e345c4a24d018f420b8442c8bc512aa227c55984f31f02271c15086eb14be1b243b7466f8f420b843d482f30cde158c8128d5315a119be1798fdd0f420b8442c8bc5113e29142698ab28373026457a865d0371115622a8776837306e46fe8099154e2b5c33788030be238cc7f1466f85c22b5c2b18b010f420eb442c891912aa19bc57d8b0d0dda19cc2be87b68cdf2b5c40585911592) (q (ReplayFast.packedGroup 6 0x12ac247831d19820d947194035806204cc01a41e386c6270a099c6290f0e1894606878903c6095c0998e2f0e9a01a41074133872a0e7409485c50b92064c73540358f121e1c018803502aa04cc458874d055e083e3848283139e1b746e7413382aa003c7e681291e2e3bb40c981331fd641aa0aac0730bde09a2096c04d06f2055201ac031006a1e1c3c480cf0f5a083c11583e70726153c81684e10bde2d744e78ff50e162dd43758253025a2be457f8b2f1579094e36684c9009a3a34871422b80621e1c3d680350f12003c0948cd50456094c81684e10bde2d7478b81931ff1094e60682571d760e547508252841f00c43c387ad006a1e2457b90eb041e0e4c2a7902d09c217bc5ae89cf1fea2dd43758f450d9a13240268f7e841f1e1c57b90eb00621eb401a8789001e33541158f450dd6083c1908ee1063108ae366836304561e6c18d902d0c9a190472540358f0e1e240188dff006a181c31286291f9230344a181e388363aec12b8ea117fe0c8418c8365176900d601887871bfe1e244838035094e12a44158e70806b33a40f18e2f11621d3424882570e120a0414189a11f6239b401a41e39f9a3c2477580ad198a274c4158ea103c533a66748e2f11621d3424882570e120a0414189a11cda4062674cfcd1e123bac056825913a62d744158ea1202d241e01887871bfe1e243d680ad0be62d74128882b0726241c7e6819302663bb47f4482b96ba09442f985ef0baa20ac270890703261b9a5b8c69919d22dc22b4c80908de21dc2b442c98aaa191c79082c911de01d27b3d0e30b8e165476dc6a514992dc60278b711f1a3a362e385950d492dc657b8afd1f2611f45b8494d80d2253421642378d8e345c11b894b0e4a1dd2717c5ef09b641dc0348e2f085939ae7358b9920e539163538c36916310b4314812f1c8a3b6c062474d986a3fd42168b5d0c5209a236fc3b7057a07dc3a6468395ee2c1457e8abb152a29fc7468a6721d61b7c16f88b10d4e07dc1c786830ef20e327aecadb157a2a5c5408a4f1eb70edc1b54f578b2a2932597cb2f14d104b63ce87cb12ce25ac4ab893d19b63b941db812d14f53d1657b8afd157629fc5978a669a8f0b7c6a347ad8c521eb279ccaaf1cdf165451e42539f9a025c776808f03c7094c0f18e6f02653c263148c389e0f24c42ca8f369b1f363c31489489dd30e7c765c79d0f9a1d0c66d4dbf95f22b3455e8a97150229a41db86df05be36fa744c6250c52403a719c9310b522512508c79d142130ae16c827104f60e5250cc3131d2e3ffc74c494f850207a24a6c2a10ee9252e74b8eb51e6e3d1c64c893114322d8a164c2c90eb91b4e404887706ee06ac73082398da608e4230494986ee06ac73049438da242342e3879d12d2259c2b1891d12ae3b2c16f889d0cba2ad45998af29283227c62c493f901238ca494c3770356040a48bcdff0baa17bc5ae8f21120e10342058c0d10570f9c7fa8fd90dd61c2c774879d1055241e5ae873f198a3baa2e3cc2b15a5114e5b48e7120d600c486e85c7198a142c22948c985be3a22352ca4702962922056cb690b9640b41348eeb002e2d9c66b827f1fd500d649f89491296250401088c9006a245c4a7894d120e250c352870d092a158c1fa8325058202b44944eed89c639c45ae85731ff13bae83584e31ce217bc24889cf13423e842544ee995f22b6c7738acc9dcb402455a4ee186ca392a76dcff504a215cc1cd46d1952e1b44547438185be0c941c04c39967604bc7e68c6f01192cee049809516751eb60978093083a2f9c1ce8c791f9a03b45ae87ad18713b3653c8a811e0e29fa0d7c2cf082206ba75ec07100de1c2275bc32918a13aae1668ea78412090a46fc8df16093a3657b8a7f1576299c7468a9491bf237c7a34e6588362252724c7770eda0a8c16c4e0b959612147c94cf58b42169451f4ce785be1daa2b0c4c9098e141c2b04cb98622359481a4c4b8b422a1a622cb4f1e65309e1b18cb89387106c75e46df864a0cb45284529864a309a1c9c41b083a30320f5c28103d50e1e151824283270a0c1f2406b85062d5a018c78f0a5200c40c9806b081e1e1c4e141af88c2116c0ab81ae80d7064c035878914e501ae0c98ad115b600c41c9878715b21e743a08ad30cba2774218878f0a5201ac54482df0dbe296c0eb86a1070e0c9c0fb87531106249c4b38227140607d4673871705850e4e0c98adb15a61e1c615438d98961f2a1c0cdc90f65064e0188393100e1e3c29481931c160e0473241938f1e14a401883930e821e1c0358e490dbe033c21885630b1e0e344f28af115de2a3452f8cf50cba0b7c0eb86a1064e241442b8883115a249c5aa81928dbf1e1c40382d70d920dd466f8c45027209a42e6807300de1bfc1e3812f13ae1ddc2318b4f0aba28cc0d7419383ea25cc113830f037e100c161406b80621e3c294840906be0c6418d90dd00e201cc37e81931efa01ac7b386c919be1b7a1c9c0310f1e14a43c38ea70fe20e4c59c8e659cca163c2794ea78f0e163c4874ea585d6208205fc0d301d202fa6a4cb39002e3ebc6a44b578e12439c5ab40318f1200c24e1cb391386352479b4c8b969e3b246458c9896932d243744e9b87e20adc21f4e8b892e3fca0e9c837107e00dc0e9822e9cdf04a41ce4e658c6237c621187de97670b7c44e4b2f9766) (ReplayFast.packedGroup 6 0x3b247198759129104b63128269025a08443128452805b04e4007802d0d7605542228bd90906005a222c00f027200b435d81550f0e1e2438f88f902d63df409484450c52124222acabb07ea2a52222c269088a3c4a0aac5390a7a1a3a016c787001e04e40aa802d08aa120e097818b18dd11560358016805b003c3c481550272115434c86c3094e01ac251812f0906023427185c11bf61b8401686891341128e00a80190945129e00784550d861a643c481550272129c035ce310e6a095c37485c900d6373a253c629212a0054251ce9716c63a547a38eb506260084385879d1aaa263222ac45502aa04e431a8455001e1e2409c812f0923062c241804309c617046868396890706240c58c0e88ab003c0aa81390c5204b413484538552111639a82570dd22ffc2718044855318a484a801500850a8e151829f0d21079e15282a90d2105563c3800f063e003c09c853d0a6a189404b80951a06273c6fd850f1faa08e44dc4139801e04e40f38154872703f402742c98b522b1a11bc87710121324237804e8457247433c82f71139079e27087331e51055609c800f02aa1c7c688816b84a21bfc37141558272003c0aa816b0d821e1c0f38d110f261d540be801720fa0a0471841e7987208420b5c15504b204e43c3800f0f1e34443c4806f019e05ac1f38269083a103409785cd073617541cf890904fe1c2c0e48207059105ae61c81e7050241f20aac00f02d61b04361869902721e1c0aa8d110f12157c037822b088a036411b83930e6a3cfc4948e32888b2da439f80150ae638c21c9c2370e161cd45b18f471d6a3a5c00c83130f3a35544c68020846f269427189ce84571e1c784817d0f2619620b5c1390f0e003c0aa822b1e1210340b5422b84d23f3402184e300321cd44e7416b801e04e43c381550f123444037822b04a21e3c0498b3b1e1202344c3816b07ce061c0be873f0baa036c1cf8909019e1c2c11b8695094a3454164c2c914222bfc55e8a690dda3852164cafd1d26299c55d8fe105be0c942c14237819e07b410b8d151bfe284457f8abd152e1bb45ac87c7039d08ae115826903ce064c78b422b883a3c220f5c0711a1504e609c82c90f0e003c35d822b0e3e0c7c3488269040e10340f54139859208ac3c3800f0d7604e40078269081a08da18fc4e10e662de2164c2c90f0e003c68184e11bf6172a164c22b05920c7c206840b002d0c7e00783930d860b243c381eb801e1e2418f801720fa07ac718439384561e1c0078269081a0c7e3c487b8859308ac00782c9081a0c7c13442c985920c7e00786c11ad50b263c3822b001e09a411bc12f046d09a60968be316ea1a4211bc00f0f1217342e98d0d0a06138c302804302ba373c0b5422b84561e1c7e6800f0d7609a4394868f094608da134c00f0d7609a438f813284d31e1c00786bb04d1010e02180450d2909a67e681e70e3e26444d281291741094e3c9845a8473128c26e422b8456003c11c8d0321b237ea11cc22b001e2da43998e71046f274c048422b801e1e1c6b586c1045637ec0f3422b8f0e08aa0f3cfcd187238c400c8017008a079a115cfcd001e30e47388d6b0d82079c022821193a61cd400b41e79e9e4082099c6910422071c8408f12825b1a54750868e818b1ccc47d40ad8a6e14cc34740998d2214ec34a400f8062003c3138bfb006b003c3c487870062189c04c8ced0fde1f6c70380c50e6e108c2108ec9002a00d409680ac818b003c3c380310c4e1fbc3ed870b013233b439b8423084225147d78019002a3a6475a8f3700421bb477340ad884610841f38b6318a6322c75a8f371eb624c201ac42308420f9c5b18faf18a6322c00c80151d323ad418986df0041003e3c780cf03ce1e243c38031006a2024062800f0c4a18a40568455181a0b242b487971b023c842f7865b03563d9a056c7890f0e02b42058c0d1e6e120c84540ad8f121e1c0568483112a38ca056cdff1f921b4c746400f806a0314018880906fe1e243c3800f08de35a4099840d081630342a784450ca219643cd8b5d03562dc2007c035018a00c400789fb015a363c09c8d110dfe04cc4eb840d1e0d04ce0aa90dc815b00d43c38031122e02b42068452801f00d43c380310022003c20680ad922e02b2007c031006a0dd4007812902aa3c8403a82d121d10316018880908120d7c5f58319045603143128629063d03161af84090062202409980c503563194790845c84570a9414f839d08c206ac72540c586be102401888090f12003c0998cd510ee06ac4088239021100d63c48787006200d440280c50c4a18a411582530d8e156c3cd8e5b129a08dc1bd80fd1ace3ab45ae4253845600c406286290c4a181c01a837f0f12033c3c382531d12382c46f889513ae0f9c37589911d960e7c4774253845600c406286290c4a181c01a87890f0e083c4a5889513ae095c1f386eb13223dfc7ae8ee9167d08ae01880c50c4a00d4402822b0d8e156c3cd88a51cb508ae01880c5006a39947444133801e392c18d40c5806a0dfc3c48787006204e40aa81331a22094437f8ff91696275c37183e109561c2c66080c5041e382c6df8a19025e30e42e6839b07ce17541cf8a10841f201412e40c58272252c0978c39018a17341f382510dfe17547bf839b0dc63d741cf870b142104ce3c380311cca1eb400c8ec9169e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2de11c80bf01ae189c6388ad705161f6c3ef8ab90e721c8476a8423084e241c5538a93016e2c0205fc23901ae1fa418f87f30c4e02fc245858b05321f5476a80ab14fa17047f241b7865e292a05fc0d70fe608e43f4831f16021fdc05f90270c4e06dc76a8aa715260b9c55c83e915ae02ac53e80b70fc618c40be88ad0fb207c45258ad70c0a42a205bc163074e1e8457d870b161a434c57a87a115f628a44f889af161a1bb405b40bf8472035c3f4831f154e1fdc55c8b010fe62bec54982e707d21cc431888cd1c36299445681b70c4e331c6f58d311daa2b5c3ec8a4b088a1a440f6820716b2269405f8a7c888b08e456b86c510dd06de11c80d70fd20c7c5538a9305ce1fdc55c83e916021fcc57d862701261ce43f18631115a233470d8a65036e01b45498aa715722b5c05587d914fa292c0f884450c0b013443741b78472035c3f4831f154e1fdc55c8b010fe62bec17383e90e7218c44668e1b14ca189c3f18287074e1e844f889af0e7630d434c86c50e7a1bac32787b10216256c4aa85cd123a23dc45d85d50cf619cc1c181b70efe197c6e28585112602bc412431f84722ce4302423981ae189c18f8bbf063e08e406b8627174642ba26ec6ff13ce1dba11cc31f01ae189c6388239102213746eb85930e5d20467048810847310c406b862718e213747048239112a3a62483c0d70be2261a318c7a10c610c7e18f80d70c4e1cdc23587e90d9f1fcc7ec431f81ae1fcc85780d70fee413418f86cf112b035c313829916420cf41a485931e6e29cc44a8a408ec704746e946cf81ae189c83a858b998e1094367431f81ae1fcc18f90af01ae1fdc26ed0c7209a0cc426e431fa18e035c3fb87e90fe60c7c7d987630b160b9c351c5931539162e19880d70c4e331c1f387310b262a746058757115a1a642c58d38863f035c3138b39063e35246af8019002a3a6401086a32159217e51d88c914d9204606b86271eb208e474b472f9e6e33cc557463181ae189c408462f883e1f7a26ec59316422b4a154c6f310bd08e63188c92842b1cbc6ae40d79616010c3178215001e331c39887db0fe2241c26e82391bd6035c36086910b9a12f46fd906c84731b3c2708d031fe208e206bcb0b042a003c39887db0086331c69880d7094a1e4c34740d78086003c15487f101ad245e23c84a4920f2c2c0078215190523be08e81b50711216e6c190b71b191c46388885a91bf071c10b46cf998e1cc42138e94863f331c39884230fb63a54270831f0d9e2d220e1cb6f0386086a458ca89065629ca44ac4270b81216e0fd8a028b8303b42e0482b8b262772344c82b0d122bea415c6ad0d522992357c82b15f61abc563482b8d521aac564473d890a2b22317c21501262c2c007873d008632f4155862f012e1cec70689ac9023255c45e87c7874e3cd23dccaa1151a0fa455947ad86622c5a262cec109890a6639c82988f2f43542598b51074610e23acc3a316a118be00e869708f23b5a10ac6310c5e389c59c87391616003c3ac8e0518821fc43f2875d042a35ac6a88def0d82079c37187890dd624cc4b088330f2e163c5578a8915aa386c52d479795661e5c5754215801e1d646208739042a1e4c3484797951a297c17383e91c36302c466475d8d86094a3acc00f0e7218c431782ab054e09a44d686e90d823bba3aac78b14e50f8e22d84611e420a3c141815707c51d362f2904a8e7f0af4533473b8126025c1348cc68deb37943c841f1954e07c455c4693841a1a4a36fc361009a3aaa36eca05140e2802369c04d1cb51a263588a628cf32c3c5888a7c8c9b406c4c48a368c8f0dcc66546059abe3b522e4cfe7071117166c1897510b517061ab831a83e32a4c6e587d903e22992142c45d205e1182118c2d108b208c4142458395fa299c61b8aba8abf401c550453395523f1c55d4491950e124453840d78e76035a26ec72716e5124616f83b7092112a61068f32894f0ce451a44a3876e0e020e7c3b7039e0b7c1928dc8892337240e74483923a2f32229c6ad1ccd0e1e6228ea1070d111621d842917c63aba1c8d05b15450aa63178be484a71cd469042398e663f62108c20d06c6099c65541338e6a1ba2021c00f005a010c3188423198d010e016800f042218bc02186c104a608e40994253803e005c252873d1a4d04ce0168211001e18bc59c8019169e01144d64043805a0844317800f0266010c11ccb39002904ce00b8faf0e7a04ca021c02d042218bc0078b390032010a108c02d001e0aa410882530722003c01682a904721cc474a4239805a003c39d80910472322475f4391801e00b41548131176d0aa62108cbc84a700b409ccdbb001d01ae4578528805b04e41298629001e01ac35d802d19be062c09780931e1a1c7c63786f484a700b4007806b0d76201c09c81550c6a055412980170551094e39582cf175a3384323875c80d704e4035802d031604bc3c386290c0e051c86e8c79073e136c5ab85c10dc217543858def104604b63ce8c5d0f9101ae3c38139001e01ac0968211863e005a096c00f027200b43c3812d042201ac360869904a613cc74a8f471d6a006400a89450e1617946aa879d0042151c86742538f0e01ac361907f0a6a14f468186cf042e1ba44f58b5708120d7c1c882528423055431a412d801e1e1c312812d0d861b0403589fb169e) (ReplayFast.packedGroup 6 0x1a6c6e186f1043d2dc65638acb02962b1217bc91d11ee22745be82f70b09060e1cd8395030610b25b4c70d0b452d8e211842100292d7639b801496af0e5c842815300e903ae16f8eb6811720143c4800f1d461f343e48be107ce1c2c18d8ebb01d603b400a808d09be273c03881eb01150f4666a83d0969f09641cd4b4d951a334c55046638cc635ba5a5c419082e00521c3cf3301260e1a5a4d09716012cfe3768c1c96773d4c52585a915911b662828db30db12ce60c48e60965f10341ca4b178e661cd400a4091830e040a047c40d002902360468091011e005236cc6d90d1d2c4637e85590ed92b6e790840d08bd287e0d586469433083435f8b8894231774571472b8e561ca400a49eb8c2e2b924f3c803130a11724e3c4a11a39098e05b8ace83831e7c45f890b12b60e141c185bb0f6e070423884ef04c6356a4e1c65d1b76291a4dcc6ad14b926963568a6693432b54524859915d526262ad8c94930f09c416d4975953a0b9c5444211809a08424a6c5651db9252e55e80b715611a4e21284270d2600524a2c039007633fc4e6429b8f920a6c3e6494386e62f1a49acbc3002924c6404879a9253256c416491f958e292468b8a62920f134c4648a849167109c00a48959562271c52e486f8cba2272408c43b0fba14f43ef47e1812e10b23dac485147d1dfe6758afe8eb301346b64687a1122afa279c6ed199112fe5fe87170a4a1a1a189c27d05b908462ad86cb0991011616b86cb196d00fe1708f2480430b7c42c8955184100661fa832505be084200ac77f002e006400a803f1e6e165449880210f1212fa010c017002a006401f80450efe3cdc2c784f30b2225143d580210b2a24c43ac832306ee0d941b883791d2e32645b1831305be0af43da86c11d32075c0fb865d044e220c48d8bdd18851ed600b8019002a3cdc01f80450b223ac44a247ab8d8e361a3bfced50b263cda3acc759128a005c00c8015008a00fc34c8eb08eb31d6434f8e988eb300545a78017003201143d5452780de0944293415f82be180a39dc0a700a608ea0f7c339057a075c1fa8c1505be31344b48bdf03de2474451889d07660ed46fb82ff0cbe2d32397c9690fa51b3e72d80951a6a06b6328865902b206b2290c80908dd00263cf8009015e0f5c5c38521099d19963078609152e02dc5454635944e2ca46c44633943e1992318c5951471189e1cf812c874b0e943ac46059b661b822fecf151d91175e23a8e228b8f158c568458b9b4a02dc18245318e3e1dba034c39b072a060c034451787ce0e54283448b894a3cb404b848a8a0f368c656900489732a2c1fa8ab089171ca479e44898bba2aea23bc2a3175911ae1d387b488af03b40cd80d501fd11261048c3c847f353c814823e87a331e475c839680d730541fa806b12d10dbe65390050f950cbe83d8ab714f614a4548431f8dde22ca165c1d70d5a1bb450f427f8d822be40eb8bcc84cb03dc871421f96f61d2449a8265043e21d2139cec715ca175c577423197ba24140bb830305ca20641da883e84230edc28b420b8d8608420f4c04d06e6082c16b8f6916de2d3c0cf81e9050209cc13f90a7046107a602680e905ae0dcc7b48b6f040e07a20e1c373009a070c12140e985e6033c074804d123e2c2a0d2c14b15c103ee31980b70c6903a61b982cb01da0c7c06a80fb065e03a42a785551d9210442c540e9834a0b2c3c5832f0d9a1b2c074846b0f9e10543158dae865f06943668b0a863f06943668373063e33f2165c1a50d9a0dcc02682cb1cc20c7e0d58b0a806702dc01942cb834a1b347bc86cb01d20dcc02680950126061c0cf818919fa03542c58073059612e42558479063e144419785fb0f9e11aa197c01f04b611dc1e885fc863f06243298b0a8597061c2c586cd059602e424484c30aaa2c2a165c1870b160624366801f05962c2a182c5650ac62b3a165c55509862ebc32941a581d201340d280950596007c75942cb834a0dcc0cf8cfd009a03a407683050acd06960748373009a0cbc67e81a50f120b2c7648d35093a14ec1b7801b01d61e2c10d824305ae115c22487e108d50b2e0d280e906e601341658b6f0486077c104831e865f03a41b9804d01a6035407d832f0172122c263849d1d9203d41658ea6891702e4244828f00ea0b4424540e986e60134362820b01d23b2425081a50992034c2988be901e903a63628373009a3bdc0748187033e023467e849f01aa132426385070b170a3c82880748417082c16582428917122c1218459062e086a245c09701260b2c1218be308b106961b9804d19fa132426381a50a0e0a3c7b18074863f086c04b8093063d11ae7d18593088b171c56d436f80820cbe07a820583be0814120431f8956007407a428b9956083413342398a6214f432c41f185b20a74150839482cb04e43cd85b3001e00b45558787019e08445828623152e0eb44118809100a2af46d18aff064a171459986ed1a9e256c4aa89610c9e031c06688a3117620cc62c81651e9504e61b18375027200b46d18abd06de2a0454b8379149e2aac1d0836b15b504e61b78a8106c62a5c1bc8a4f01960dd455e8ae70f0e2c1475183b70bba0e0207cc3b7057a03e421c40d7876e0fd4715814512c2228c457883305f6395c71640bf915e051205bc0d70272035c31380b70e6e329423586cf0fb5)) (q (ReplayFast.packedGroup 6 0x1fc46eb87db0fbe1cdc20c8014923f3824213893491332b545448ad915a62a7452d8c63155d20ee3f787830846108449a47838fde1f7c3ee877f8e722ff2380c61715120fd455745838e021c343e5896712d6255c49e877f0d4e39142c18c1d15611dfe5338c1d14b91c0657b8a8f156a3ddc4378f0a8c471a9c51144bf84a60312246c0cf14f911a67fd8ff6856b302415a8ccc84ab188c5ea8aa8802f005c12a813284e3373c00a40c5818a005205ec4091c7e25441e58d8108b6117467b898704e201d45f58e75017a02345ed870121b22e62197c51108ba116c0ac827d00e90a3631c8609051a3e2a045c08b21e10a3605b8ae081170cbc3c1808b065e2bcc07b828d152211a406742c38d4207dc44188ad124e259c113817503ea12fc161446985be0bcc2568a2513561e1c57e865d0f3e15942ee8905113a3b7444189671216256c37b86f9105a019c809839f108620ec01b846914c6247c29087f10efe2baa234c1f7064e1a84692428d81160e0414680ce87030ddc3f8841506321f7c3ee8c9f0a7a3a82146c947065e022c1468ad515fe298c1bb878715fa2bcc51289ed135620240d5838120de1024622831908c20f1c67843818bba185c2b581d70d421e7c32e82e1058e235c3c28859124e236c454891903ea06fc2de8dc712e6431408b8b52851b022c290894681170cbc5798ab71b6e1ea423483791a2e0a3454880cf006a0edc32e8ae10f3e12342b2882d15d6256c4aa87ef113a2e5c57f82e120de022c30b8ad4851b033c67d832f15e619746db8cff15c21e7c234821d156e27b44d583b705be0c94610838117f2256c4b080c103b2074444e88330c8215c40c78899051933fe197803499f70cbc3c185dd1b6d11a66db8cfb016e2b842ee8a631b6e2adc2348a9119f602dc570879f019e31861968c60817f02fc5ac4cfb88d241ec6db8aff14c62a4455b8a2513da26ac0678bbb865a0b7c68f446999f6298c6db87a9156e0cbc5798a2513da26ac1b286a10f1229ec1db833903ae11a45dd8aff1cf2437c01a8cff15c12eee5dd841f0fde1f7c3ee862d0c563a8267fc565105a17744ad8bf9114612bc69182e51c060c0a234c78914f636dc5318ab7065e2bcc57584690f0700d4570446983ae0ce41db86a1144a27b44d5879f0bb230845fc895b12aa1e0c17182e5123a228c62a8d2311aa25cc18186f708d2182456a44698b7a16ec09d8469168d33ee0678a63154a33ec57f80b715c236dc3d08ab7065e2bcc2b2803e99f72a94647c2b9019d0dc63d18bbe865f2b541b8802d15fa1fec82f402d99f62adc6868aff15aa19f43ce8f99019e0bcc1db8c8f114622bc016820b152241ec685832f064a27fc2c48eca805b228c1db82f315fe28944f68a6321da0ce40eb802d06062b842bf86171caa20b41fc80f312a933ee1b88ad51012417a647cab712b6343457f8a7b16620edc375882d15c200b467d437195aa0dc41b28c8e86e3343457f8a2513da26ac5488d1d156e3744690832306f20dc45318a7b05be33fa690cdb7152234746868dd1156e2bfc51289ed13561e243cd8a7b0d860b7c1928a631a3f075c67c4d1d95aa0ddc647cdc1191d250616f81d710b22502688c2df03ae3682686cdbb128d342e5d98a90995f0ddc43b81ab0d821b0c6578cf313f6302c7304c61876e0b7c6304bf997f20bea67fc1d71b6e33e60a283b719f113160c5826885bb09141208053053e0b7418980730dce36cc262427f8d9a2bfc766827f14d11ade6dc867a829f053c51c8a6b06762a12332ca8d0cca2a2231ac6b7090a18d2676c2df01af0ce406b4ce986722ccc1db82cb12b518d6376863492db0b5413a896c99bf3b9455d4a519db6293a253ca51147a129c51b4a5194a20cfc19d8a5694a329bc1a28a50832b1cdc39c80148093290c56f8ac114ea2a2c0248a5c829f053c0ca8a6e8e9b2aec5ea874d1565332e1538de7122e04ca408cc410e6231c40c580fb1022347c29c88d291af0b8446b4cbd94ba185c5344cb78b5228d25dac31b06322ed400d8218995b17e44c24ca787d22f1a383c56514b917fe039806f0bfe1c1a540ca8115562af45348af91a9a00fa652ca9d14e62abc52d803f15a532665388a9b14b22ab401f8ac4992b28e42d48a8699272b04592c5a914851f9e59287e7042a22ca3fecab107de2a7a3f3c7e717fa1ff242fc85f1505322e3ee818b0fb5322651e80ef8b522ab2020c0ef008121be569861715bd0e4677188a310de0e42641c2ad053e1dba632c1ab1016118a0d7c093035d317610a8c0a87331e7c4ab88eb0f6616f41cf810b073131663b884510ed92d5e288857316ad314e16d87dc988b116462182710729310e6788318987b0b3c7b54c0b932633cc6054c3996fa2a6a60bc1ab0cb5303e4a88a92981b200c3e14c0b8c5600525ffca731a86183c05b8a8097fb18ac5fe42db8a7a03ea150c45d08c60a8416d4bfd8c5a0052387c189002913e63918725002908c619c81d70d42197448d8bdd182e19dc71482ff09f212043be878304611ae635c87ae8a331a6c38785190e8d2f7e32e866103fd1f8604a87e097b32be454b8a6911570c9c16f8c1711561ef25e3c2e71b1634e25e1c6e30a6e1b9a282c6e30dd214142724bbf9a8e30525dbc3b71cf52eb620d8e1697470af4356822696eb025404b842a843f) (q (ReplayFast.packedGroup 6 0x390c17087c50b16228c44e82fd0196270a343d04715e60e443768c3a83831e240e044178dda39da0e0c7ef0c8602fc05b87c51b761bcc5358787019e037c3ee87db0b160eb44f783e70c0e2ff420b8687103619744f489a714422b7c7bb8ad30382278c68b83909037105c05b89ef017e0eb43e2858b113a2164485895b113e206c44a85dd0b761edc26686eb1f4d206e1d687ef0d9a345c79c8b33120e26245a94687816e27bc05f83ad0f8a162c3f7881b0cba2274482895b115a1a1c2c88aaf151232945998aab16a609745204687a13e2ab43438b33041e022a579cab714c600fc57946f38fde190c5358ee28c871f743ed842117f917163ed8d5d17f9050619285c5178e241444e885903f607e446688bf12b6227c611838316620bf40a0824b0de6190a535c7ef080d28de2ee8bbc86d70e841b547bb8f7628dc1998a6a964f1f141244b23991e02fa4b1cc3712c6168a367c8450d9d081602682050ab63344265847501a642d40824b1d80e21564286871a833b202c16b855b03392aae16f8bb911912a963f98c9715472ff43ed4aa1876e04b254fc80506ca370254ec72b0ee12a6e2088413002929b6405828f08ba116c0d482d500e9295652a81810035295681d8181026928ee13383188feb1fd439087dd0fb61b8429a8b4a93271c7c4c7cb8909ba165a49fc6bf05ae387c3b8880b09d1249630e83f90f9911263fb84491815217e32e891b12ae24145e682f50f6121460d5880b128520c61db882c902302fc3518aa68583181c32c42918ab6202c23b872b11f502fe05f885e839f310420a881082af0d7c49840bf817e055c3608b7e817f21440678d0105be0bcc1848831154a02fc0ab867d131e28344e887a916da3b444928a99208e0c945998ce9039e2fe44ad895d14aa031c14881d1114622bc49e8a9d1f2e163c2c8822b15422a6c3338913191638dc43d81ff0581249643b8d509063343441889251476217c54c878716da2aa405f8c6114aa083c6a8492590be20c454c878914da032c3c38b6d155202fc251483182ae1aec403879b06ee2142156c1ed171103c60c380f0817f02fc31c8d44817f1e24550892b0baa055c53680bf0d761b0c3608aa514aa27ec59382ad101224fc0d58377195e041c32d8993031214bc31b42ad953233a468040bf95422a745918a9d017e2a6443b8830817f1e1c5548a9d125602fc18482ac923f187c5e5485f855a2a7205fc5dd153e02dc555843114da055c4c78a0d13a22a0c2838ee3064a02fc67c876b03da072c51d86910e161f2c72c8a5506f22c72387c0dd0b19101e48f878285832aac541898f141a274454c8507017d055e42f8a83058228ec2038aa30b522a6c387878902ad1c3e1af8787106a2f120abc2c1147629b406585a5154216a454d885f1506003c2038aab1a7a2a8c54f898f141a274454c870f14aa3b643508231124e24e44b381f513be249455281570e1a0af4654861d0e9e1bbc5a0492594da2a6419d8787124a2aa45db8bf5209d1c3e61388050e1d217e1608a3b001e101c5558d3d15462a7c2b2865d061234742d48a9b0f1229b47718859113e03ac42f8ed90a42411c6804d0d8f1229b2160c40715562a8c0078d0d15322a7c2b2865d153a263c50689d10f0e033c15682c11551101e0078a9f0aca2a8c32e8a0d13a22dfc3c380cf01be2db42ee8d1f147635443f78d17153a2954156840705be2a9444e8e3912b6412268fc595153934762d28aa09a1b2dfc71c8e7299171b343f7879b1a2e0d8c42f4c39a1362cc25b9c1ab06ba1182495c92b16db2aa412a80b713dd24ae351892a8fcf1f9c39086fb16da30d4645842892571e1c553490d87f224aa2cfc71507ee1f2a156cd5115061e1c0678aa90b3e02dc3f789ef055a30e40dc8bfd0fbe2dcc213872d121930e654c8aa9154a33a42c88a55184e2a6a156c7ef06be302c20a8d5d055a0c622cfc78715523544541859f0baa177454f800f041624943878a9906be20244c98dc1164d264e404800f127e37040d5862513f6042432d90db1f35249654187871552177454f800f041617546a888050d7624941b2879a924b1aec402804f164e1eac2ad8d670942194423b817f1219167e418878715522f5406787891aa22a0c1b2859f1532411c610895b123a228c3878805041e1e6c52a8ed90d321b1c19c892518711c3e3c38aa917aa033c552906f19d22a8c1058a548b3f20242cf906f0b222a8c6e08a9a8b3f38e459142db8fe2364c20a87dd1e1a0b6a10ac2150b3e0d6c20a89930e5a1c3c18d4d0b85ca031c17f44a9809a0d843628253095133fe3f4891f1c122ff43ef4cfb90fe07fa1d5ce8707563d2a10fc061043d1f1e3d087c6817f0c9405f48998862226228cc65d0a3103e619c80f88baf007c2eb471186762eda0b2c0b702c911ae3d0846a82631a6c6e141258d361c42046c125011904ae095808c81a3034404640d381a6023206cc1310119007600e80d8826b007409a401b803604d2078c01b01e103d600d80f499cf290c4168a4c999b177452e4c6389122ac25edc7f71c12302a318c6311511268604589a0973329d415c8a9e82af1f246cb8fd2829b055c0a68b4e96a7022c52449ab835237b222ac455160925464d589ed144a2bf457f808b14f629245488dd119ce2ada4a3c565156124d66f880148833) (ReplayFast.packedGroup 6 0x374a2ebccf309f2162e6eb8aa28a4b255c2928c6a805b1b0c1078877005a1bb4499458384162822292c5250ac6285a292c2e1075a17744ab8e8717ba1e844828525018e19ac18045258f420b8448289571d0e01e403b8055117a1494433888f023a36ac6a045258f420b8448289bb12f2197c0bb88208a2f0b3c40581ab18ca11842b98f488a1f01cc037860283cb07941834501816e01a40b2c00f0d860592275ca19001d036e105800e803b036c00e90b50635131664f84f8897704bc5b0449b8d7e00ca244c49b0a3e14942dd44838cc211d6176885888ab41a4822831a81fb007c07e424d8e4a1b8c1268f7c84ff1f2413f87ca83eb07d438c83f71cd1114e37b8a212189101e222886f0c2e052c5724391944e1ae44aa88d50b7a1bb45138955172e256c47b87c90f9a0a6c389816f1656239c1c8839389d61204267439188a61614057891284ab3a8c021825486f72d4c2ca8ad486b31d0c60e42918bba185c77d427f8e0212e213bc27709e501a6034882284ef120c4ad423f8fde1b8a11cc249017d01a60348fc8828b068c56d406984722be403487fb1012201411f80ce80d3033c11c8af900d21b1c0a28787047f29a455e833915fe2c1434186ed076e1df44ac414585e601a43638aff04721e1c582827f028a1bb45aa835f12ba003c7518ae70bba1edc1cf83ad166202fc0d48beb14aa3d320a2ca9715fe08e457c8a69160a43940a24239809e1b043c38b05019e08e40ab868316822f5211cc0cf009e1e1c54b823910122af457f8b0514d21a0c0eb86ed0d5a1de460d8e8e84731b04034c06910ee438a027c6c10126156c71c8237009e0a4424f84cb175e400a0a2cb0505e63e3207ec6e30dce14dc27240d78f0e3a8a034c14501ae15542a0809303821e1c034823901fa010c7518a6b047e1e1c067827715fa2adc5708ad5076e0aae2ee82aa84ef1e1c75180cf04ee26e44d28d33076e33a452d8ccd0557185c09642779d4609dc15583590e7e2aea1acc6ed1966433c1db848885572b945588a5d0dda263213bcea30e9e24dc5cb87c904ee185c65e8ae519d22ac213bcad9155e0edc62f423f8e16181434742398f0e033c0078a511d46032c3418cdf04722bf44d989f5145a299c4f78af7134a0af43a78231127108e61db868714c62b840eb882d17ea1c42034c09303821e1c06787890f360d940458069001e115475186830d0e337a034c0930f360d940e087870f12051406b8555047e010c034815f0a9e38c400a81a1039a0614262818918de0f4408084bb1c3101a60e080930f360d9411f80430f0e035c2a7855500d208e40f3801503420734301815d02a60e5c0c3810109761a540e38e18847f1e1c1c880ce828b035c2aa879b01260704375814506ca022c3c380cf0e1209dc1418517047e0e44034c39500d2060c1558690847f003c5ec8ea30b05051637580d70a9e15543cd8323012607043c48787019e0dec3848277050605140078a511d46032c13480bf1fa20b8411f4269872a107420d8014828b1e1c06b854f0126070407e8395083a09a207ec255164629aa06bc0d701fa14440a2804f1cbd051606b80fd0a221e6c04981c106ca1e1c06790e700de101c30140fd8f36196c1c984cb0a1e397a06bc79b028a035c32c83931cbd035e0a2879b0126070472f804f1a9603f432d88a501ae1e1c0678359080f010c1c8c0bf0572162a1acc15502be08e206bc78701260704045879b064611541ac86251d461b4476682df0d06035c7724359880e003c0af8603028e054c13841458f36051426584c1009e352c07e865b0cb217e42f7853903d608e60e08ea3012629ac06786370572051c05f414580e21e6c28685011ede194438d80fd034234d480e801481271b1c402855b0722024c039850f1c91024e1c881450d8e20143cd80931ace03f472e87aa81270e4436388050f3605141b283590ab61e1c0e08baf0bae11d400787ab1d46057c07e86590126025c11c8f3c87231b1c402855b072211dc38f8f3c87231b1c402855b0f3605146e680fd0cb61cbc66086590a720d941ac87870382003c751815f0127181c18286370126051c79e8a810e160e42397c0730a2239221c8c50707221cba0a2c55b100a1b1c02787ab099611d458e848e81af0fd406b81451caa2b7a06bc99b159e285c4ee8a5b0bba035a0a2c3f5028a395452e414587ea39643de8c81115e286c4f0899f02892d060218ea296631174150807300de180c32a865b0316153c31b46938d263c423caca8f1dea23ec3ca84271e0a1f8a594c6931e752bce3f88a8f8fba34a43ed4a6b8d06033a510cb29144d27be8758af693532ad44f48a21134e2a3c4d48bba93c70eb446449db8e3e1b8a4e1c4810ced262639286e292fb1b14602494b882a0d740d58b7308ba09ec62149358c12183c4a549078c2a1864427483b96d231245f6481b8d8a2fa23f7c1e71e061dc23c1cbfd12691dfe02180be8de716945a94687829633a45304683960a2af457f8ce914d1162e57f8b05157a2a5c7418a6888ab11543414407817e41847e882b91fba25f20e0c1c10efe101c0e087ef0fbe0abc5fd8b5d012a276a203c1c10efe101a214c39f075a0e5405f4407883220ec06780bf0f8a162c3c481c10f060abc3f780b7080e36ec390842901be05f44f790470caa17543438d17029e)))) (q (q (ReplayFast.packedGroup 6 0xcc1d687a10292072c016857b15fe2f7417082fd027e02bc060880b05ae014429281d903a201f408e8a4f03560dcc42883c3047a02445f1411d85c200b41398149006615ec57f8bdd075a0bf40e58b03023a16c4566411d85ae1b2c5b7811c827f2f741d682e105fa09cc2bd803315fe22f43d0838507ce214408ec0cb149d01f64fc802912361a6424d86cb0d7e2b9c5668af90cba198c6148b4680a309cc2bd803315fe00b458188bd17ba255c3d083ad05c20bcc3d98dad027e338c5788385068640cc7e183e70e7e293a019c9570f42019c4ab80331d0e1e841d687b309f6052413680290a4a22f417088270cd621a4482804b07fe0fbc4ea86050102001c477404b92ae1e841d687b3029222f47a58c07036a16dc0404033809600cc0a488bd12ae1e841d687b300fa01447a581b5016b255c74387a1075a1ecc27d814904da00a42928843005a27c4170866b052602044824051829200a44ab8e870f420eb43d984fb04da1494019804b00fa209c45c802d01ee10c45ee82e107f60144335835105fa15e4482407d805a15ec57d88bd17ba1e841d687a905c20bcc1bf81370bce04fc6718aed070a0c8c40581ab07ce0a12025c033086205240e5802d117a2f744ab87a1075a0b843d9804b00fa179c2f1813f19c61d341c287f907ce0b5c3a1872f15ba126c5b78ac280fb255c74387a1075a1ecc27d814904da00a429288bd05c2209c423886911260f8c335890500fa18140408007036a0e0c1c483ff023902060a489571d0e09b43d083ad0f6613ec2928029108e224c4138869117a0b846e980b5023a02040b7877880fb1e841bf800100fa000c4f28b930ec50f8e0a4802912ae3a1c3d083ad0f6613ec1368525104e21a441f804b006622f4170880b03561d3433589050ff2250c1f38f4b180e06d405a85b7023a01f46be404b92ae3a1c3d081490af60b843358f99120900ce2bd802d0066257c57d40338096255c3d083ad00661ecc2f289f28097255c01680331bf22bb2019c02d075a0b843db803314962f742bb4033805a1edc52583e300661ea4179837f14ca012c54983290f75012e405835b00951eee3db802d14962f741d682e1183d1ede1f180330f520dfc3a687ab10160bcc191901b00961fe23d5c7a105c205244ab83ad0f663a1c335890517ba354a3a6cbdd1ac50f8e5ee83e31ac600b42d589c1146a181424d8a428c0b05244ab8e8704da1e841d687b309f600a4292874c87c71a640a48029005a149445e891b0f420eb417089f114960f8c57187ab14ca1b2c35f8ac915ea07640e886630cba241461485711ab618123d5cbdd190d0f8e24d90828067202c2a983e3006600b404a814912ae3a1c37584f903ae1dcc16b8a6480670524014802d0a4a255c3d083ad1d0e1ecc27d826d006616ac4e08a430e9b178c149884280671bac681803287c7154c40589571d0e1bac391876c878706ac1e18c6480970b5c54d846107c6068c0ce801500963aaa1e1c5531a0a1dd4683857307851d0e1a087f906562a34542885120351cfe16b872f90162dca0a4cbdd05c20eb418089570f421ecc2bc81488a0313e4371414985c22f741d6830112ae1e841d687b302923a1c27d80270a4a22f4170826b02ee209c42388691126374c2ee85008af7255c806450192ae1e8403383ad0f663a1c45e82e10af2031c482811d02de3d2c603857b1b550a4e4ab87a1075a1ecc74388bd05c2140439f42738a4a22f45ee89570f420eb43d482e1016e09cc74387b309f61cbc3a18b8517020bf4671826d104e211c434889318c60a4c05787ab0e9a04723d5c08107da1de66e28f4a8e9b16dc39f42938f420eb417083851a820a4c6e247438f420eb43d987a9067a318a39fc66b12091cbe4ab87a1075a00b43d980b714211c6e3fb8dd70e5d162e3fb87310b1509ce139871b0e5f1fdc2c58cf316b91c6e13987f71bad0f8e22d8f7507c51a0e4f889af16590a8e3b6876f0d221a3c2a9855b054631f410b45d78fe6175a280c5b70ae206d46a0427392ae1e8405b87a9075a09cc3d9402d8a0200b44ab83ad0d0620b457347018d9204e43cd46838a02255c3d481c10d05140601685008da30bcc3dd8a53065228d22bdc081023900b6368802d12ae4034380880712ae1b44806857b0e031ea482b8c6a8af70b841d68bdd0af6003c4ab900d0e020dfc74386eb0e0f1c7c4c786e28da300b4404857b001e2f744ab83ad05c21b44806879b0e031aec3618b530aee298a368c32306ea0ddc380402d8af6003c26987c517ba255c1d687a905c20bcc1bf874d201a2adc35d88050f360c8c17e89cb0196295c0168a3c8af7134c4ab87a90af6318c635457b92ae15ec3684701875a0b8417e89cb1af515ee2bd881f17ba255c38088770d7640345704701875a0b8452189e30aee2a2c1058a5c8da31ea4341c27318d515ee4ab83ad0af620b456f457b89a61e841d682e10296197448289470aca2b842bd80110e0d15ee5ee891b03ae1a842bd830089a722f44ab8d1307de1bac7a582470d0610c45ee8957075a0b846fc84d3105a1b444ed800e8da32f744ab83ad0f52225456e820f19cd1a0e4ab8e2b117a0fbc603813f1a2613ec7a582e11bba14945ee87a1075a1a0c01380af108e20fc4498863146e15e408e80811b562412341c2fd06762ccc5a94605911e) (ReplayFast.packedGroup 6 0x2b5a0cdc5f51099053e3c38aa70f4a075c170856310b2227c42041398d96387a05ac8010169041640087871822197457a80b58d7a1bec70f81648137015c3ae86c30f0e033c3c4820b00b2041429080c50272053c04d870b0d1e1a4424f8207016a3e0a05ccdb3139d02d60cf8f0f0c8d026e2908255006602d4021809b1bfa3afc7618758816b148404a837504aa00cc361878f1a761f244b38f83009a067c853856100f21904323849f19aa02e41cb81b11aea37bc05f81370169053e02c846f0209026e05f809b12d2259c457802d08d104e6082805906ea20d2082c6c300b20dd44988d6a813b27ac56c409b966a19943e4407988a2090c12282071de5016636180590d1e1c2c34a81ed0416015c3c3878911f2254412a80cf0066026c03c896712ae04e40828d17009a132475888130c92191473840598f0e015c12a820b0f12033c01986c300b2053c04d8b8903da02740218f7f060a18c479c82df029e0edc74288ad12ae2f7448289ff19b5026e0a782550066254404d870b0d2207b404e8043020a256c4578f391d0a18c204ec0bf0a0e324404e8abb152a29341b58ad8813b015401688ad1d222514542898b0ed628e204dc95104aa3dfc03c896712ae00b43bf809a80b3082c02b875d0d86016404e869103da066c1078d6a83371e1c3c480cf0066254409c895b115e04fc7428aaf0b222ab209fca890b222a1a09cc78704aa033c0828043017e40346ff410581362b9455d8a9515b20b7c1928e52813b1e1c12a8789019e00cc385871f0e662544252807912ce255c45e809d008602fc283802d1bde14cc84a810b174102766ff809b9e462ccc631407984fe010c1b7405986f21b0c026849f0942016438f80778d1a0e1a02cc04d06f21b0c3ae80c5214e345c3c4878700ae1a441038f0f1a2a04140cd81a107a2204c4d8899107c21b8c3ac81c51a1d015e36180b703821cc45798691040e01641bc80770f1201e402b807b814e253c3714079838235aa03bc7ed151d01660e08f8280af013416e405580aa165450b405584c228b403b807900ae01ec02a8059013a35c409f8a29013628044fe82291462089450e820f027108a609f8229145104e60a58a24813b04fc51480cf0136280409f8a290b06285c04e8a0f0136280409f8a290d8616544fe88770b1e287204ec265142e0984516813f145202741fa83251ea2233446584d3172e2834640813884c304fc13042678fda1c9c5474265827e28a4518822983822874112c58f142d06d63ff87e702931fcc5528c970e5a1e0a050c2d706e628ca046c08d00e9027e1aa820d1e761b14133409b8292026c3c38a2c8137033c0da8a2500ee01e402b807b00aa016404d8d710d4e027c05081d70dda2f345a28750836b01dc03c805700f6015402c809b1ae208740da8a0f019e1e2400781d70d42286c2b285dd044a284c71c89fd067e1b744418bdd106a03ac1af8a08844b01dc03c805700f6015402c809b1ae2197435081d7043a12b424285a916fa27ec4fe89210b420ddc5cd8a1d0b0a030451541b5819e01dc03c805700f6015402c809b1ae208741798339076e2dac46788850d421b7204dc09b0f12052209cc0431435026e0da8a2d013e02841128a250dda1ab43a881b5145a28141128a2503ae1ab43768139013e026c49d888518aa281c1148a0f06460c9c0f68a0901322a6c18c422584e6099450281b5145a04e410e8b8903ce07b40e38217044a0a4c50783b704e90a4e0da8a2d02722e240f682251106149450684091e9a35dc514804306be201c5f5828599ee295213ac88711a20ce45b5427384ca281413a81391712165c09c81b5145a0e7c5c481ed044a220c4ab8d771452010c4168a1a84cb1c7c50281b5145a04e41328273055a0892139c39f013e027444188870a4a2344506899512120f9c1e48a0f067210da132c1390e3e28140da8a2d04ca07b411288830a4a28341cd8b770dc6264409486d8844b075c04f809b044a08a419c8341067e1acc5078a2913fa38e4509426582722e220dac1b504c31e1c51441b5836a0d043c58a04836b06d435a8a24836b04e410e878714521ac40b288011af2283a0b2c71f0df61b8c370876f0eda137414e852b09fe0b6400a898500ea1f0c0a98b61132504e609c8149945204fe2c98a1682731a6404f809b0142033c35d86c10f0e075c5128a13145a1bb42428d891242248c48d88e3111224e425b82290e96124c3cc411d93c2168c4ee40919b7a0afa040c1a30c9613e47d2407d86d23192034c25708160e52028c2d100e9012e5e480339f9201a44118521157a1e1c58280cf076e00cc0b28ae7105a256c1328a4f009a257449e891d15fe1b3409c86ed00962be434d8a15179a11f40e587591c6a0912025c8231f9201a42908abd0f0e2c14067816515ce099452786cd0bba09543ae820b018a2a5c0d084a301821902019c82300d220143804007805a09cc0198b03000e2f746b18a68800f09cc016803316060bcc003807d20661eaa003c05104e600cc0a480290a4a22f44ab87a1075a0b841bf8af117263a1c3d9826d09f6209c3358869120a012c0408007036a172203ec2730af600cc57f82d700a200b458181490a4a22f43d082e105e6202c048832306863f0c527873f15360f9c1e18f4b180e126c0da826115ce046403e409184e6)) (q (ReplayFast.packedGroup 6 0x3ec00a84470fbd17b647383908bcf305452b45c9884a22ca2e2c3cf1b9d044647088dd02620744031811107c516de12688588b632bb456b8f890c1202dc57141dd9a7e29940ee8a928ac31974569439d88c200f41ce44f787860afa136c48516fa19cc1368560880f0e1c15f434399ae060a061c1d71236255c5ee84f705fe0d0c06183d08337111430b840715c10006000819a80ab0154341458380020154483414180aa0502161c001058510160008055080915ee02a8001177515e602a800119f1087e02a821e874b01541d2431f80aa0c7a118c00100aa08c22b8c05500021c722b6c00100aa37d200cc00100aa00620f7c055000207ba2b0c05510e9157600087968aaf015442d453380aa33620e9c05503a514ae02a8b1a8a4b000402a856c8967000402a84b283e7000402a81f28a23000458344fb80aa17b226cc05500023092269c00100aa2232260c00100aa356a25fc0011c4112ee000805518e503ce000805501e512de00085708047000402a802287fb00041fe44a380aa36d224dc001122511a602a80011ae511460008824801b000400643e3800220721e8c00110410f0e00088188723000402a8b2a8713000402a884e870f0154000884a86eb000402a8828810b000402a808486d70154413435180aa211a031c05500c50d0e02a884285bb01545a842bf80aa20fa157cab3126a2aba14ec20f1c72024a149c0550002266c5398a5b155e2b646768a8884ff01540008a711596265c52c8aad19da2a1a13eca7914c226a457b42758f5a1e42139c7731e920b62130c26115e903c618e80f10631099639085c484c32a9c55c8a65193a2a4a126d023154d08a65818aa715ea2a4c32e8574844b1b1425f41c580ea03540f241b181a6079201ec29d130d00ee584803b01d200f440581c4807b00ec07481c506d208943c582290aaa06c401e8c170a0614440d58f6f0cb201cc1268c5909821c7c68d801f04b509361b4878b0452155460b81ab0cb2140c28886e109f21d6c0c5846083630da40d8878b045215540d58659182e140c28883c508ba10345b2801484530a3c11281ab007603a41b481c50ab62e7c01e860301aa0932112c22921860892126c30702063a047bc839a84530da43128629002a06c4112c03b01d207162c98a5b0d6a2b520d8c1ab0ab6145c5cf411d80aa00042ee85650f3a1bb41c8403b80760cd4863407f88c609f4150403d8356202c5cf8f730a2e11745fe8fd7031618da01dc0e90ff100e60a58a60806b06ac5cf40058e563cba000c001105627c2001c7f718ba252a000c9dd00fe27740e089f9000227a400189d90d82001447e8b43007600e401e85630b1a165430b89c113c21e2443b8043139227544e88e85139a082c54f82b8800b00044f4800313b21b044ee803513aa001443b8595138100d64ee803500ff163c4f24035806a27340e0878713f227d4067889f12aa38ac16f8325076e215201ac43112aa00044f4800313b200140e0878713f21e2410589f51392024c68986ed13d900164f2858f13b9000e2c889dc8003277401c803d036227842b5800113f2071411281c10b1a279447f895700061f943f889f513aa1e7c2ec8c210f122722001c1c5000227e40e089e504521a7c35089d9138a345c2d289c0800308a4000869d13e1000601e81b113c215ac01c86170b1a23fc47589570f4601fc0028003000225c401a89e50f0e27d42ec85bb0b7a33243d986f90dee04f46ec4035807a06c44f0856b0072185c2c6890112d2047411480350cfa1c2c38689ed100a1a7c35089d9138a156c107846f0f361b3c3ba4229836227842b5803b007200f441589f1044a1634481838f17dd089630b8609006607044f241b1836207162c989f0836319f400740358b2627c401a89ed0d8e16444ec40358b2627c401a89e5038227e40a581b0806b1d0401e803b0d322fbc1c7896b125a23642c989f10cfa00e40e2858d0c1200d44f041c58ef615ac4f080b718ce27e20d8c78713e9066e1748ea4829f2dd421582af199504165ff8a76816b0964128812b0242136403a40ab8df61e1c400878b14fa053c08287c3015617e458540ab8df61e1c3c58a7d016a053c082819b0dc213e405588010df61e1c3c58a7d016a053c082819b0dc213e438586e715ea1fd458187c30cba35fc6f081b105aa17fc4b68081174d06c62b285fb00ea2bb40a9860b03622a4c16f8e0f07ce0fec1cb8aa68363327c7fe419b816a1e1c57a86fb10021e2c53e814f020a1fd458187c30baa1974266819b1afe37842b281b10bf601d457681530c1616ec48588db113a235c16f8c0f154d06c640086fb0f0e1e2c53e814f020a1f0c16a85ff0102156c7d2845f09f2062c5d3419b90021bec3c3878b14fa02d40a781050f8617dc6ef824d002a02ae25d80aa816b200437d80b50e3e1b840cd87c30a0606c468189810be215744c141b18df61c7c370880103361f0c2818787016a24fc3718ac91b661a5c2d481c7054a292c10b8c9f1daa137c29590b5130619fc2cb419b816a1c7c37d86e10dc60f2c4c283db0b2e136426b84a50d2d053e3c38610820b261437d87870aae02d457a810514ca1b2c5f940b58e3e02d2082c787130a06c458183cb154e066c6bf87a70aca0b8408281d70d42053c42c8bf683631bec3fa414f820a1e1c1e5839f029e) (q (ReplayFast.packedGroup 6 0x181c5fd8d3b00660abc3d4837f07de09cc332806d05ce1c2c618896712ae22f43e342738c0e2fec69d878909d60922036c2af0186181c5fd80331a7601b43328789020a0c94007837f171213740f685971d22276c45686eb1df103ee57480fb15a505ce52f80fb14b505062288cfa8187181c0a080c318e234ea061c141018602dc019809b164505060a0800f1a75050613980fb15a6266c14682af018602fc1d387a102e6181c05b87df0c6201241f3866512ea1e245ff8f5f0b7219740a04273855e030c05f87a102e6181c4d18ad104e600cc05b87df0fb631c402483e70e7210ac574856b0c2a1994173878914ee157c19284bb12b509ce0618173055e02fc3d48eff0e16361403686911cee255445d83ef04f21f1469d86071b3a09ca13ccdfb097a165c63f4273980e033a061c0430c0e030a0b9c1730dda2baa0b9c6ed051903ee3078609006602dc02440c384f234ea036c0c301f605cc14686ed051a00cc3078d3b0d320abc30382a3017e01b436186c114b62afc15e8c2c82e703ec69d86bb001d03ee3038bfb055e030c14280bf016e01242ec86090d32181c14680fb157e151c61986ed02e611aa07dc7a90d821b34318889881870abc303827301860a8c3ef87db08461cb407d42a3808634ea061c7a915d6030c48782858c0e09e63ef87db08461cdc07d40c38c761b0c0618a5e84e7181c05f82731a7601b43618c1284e70abc05f83a70c762b4430380b7009215ac13982790f12184c44887850b6a23041c286310f7109e632e8ae884e718ec34c86070d761b0c5758a5f057a30cc62f42638d8223ea113cab706622a4210dc361216a0c72102c21b0d1626220f8cad915aa11142798262830312842a884c882f305e40c0810682a3090413c824281fb164c56740d78d960812061cce9019d012600c81c11ab1006600c8d5715ba01244dc857b15c1012602480bf0066006452e878f133e35fc57280c315621ff43c48a7503ae0b8419c85788187033c0618ae11aae2b7406b864715bd035e02480bf0f1e030c6bf8ae5075a0b8400c8a5d03ae10c457080d7006619741138a8b06be20d45608b7d12320c1442c40c38e821e24024803300322e62034c715056901266ab8add01ae00cc00c8a5d0f0e2b943c48a7500d2012455884b919d22b84402857b18721bac061841d083613e400a85530cde09ca061c0491562355c56e80d70f0e2b94019878914ea006452e8ce915c215ec61c86eb100a12e403481eb01860a140a8807504a231e448480fd14aa1c9448841518f0e2b9401980491562006452e8d5715ba035c3c48a7519d22b84402857b18721bac03484b901860a140498ac102a231bc5d6821906320d9459240c384f630ac1f2815117590126034839f003229743c48a7503ae1e1c5728d5715ba00cc40483c700922b844dc86ed0c660c8c19f832714862a2c78c840919e22dca024c06907923c846ab8add101210c41cf878914ea1e1c57280d70066006452e87410186012422581f116222cf435d8adf044e0b3c10c8f191515089e0eb82df064e0bec4ac8bdd0df20b0a0f8c8090eb61e6a024c6fd0ab215ec404801914ba29d40eb8fa5050a1ddc27c86c7034631b423083770091030e79086fd081a102c22184f9028901a63c48a750f0e2b946ab8add0066006452e80c303e22a2c25c80690dd6089c1f388ab0c822b7a113c0330f0e2b943c48a7503e212e40618d5715ba201403489910352170c00c8ccf08be0ac43b0822717122b7a034c0330f0e2b943c48a7503e212e4190806905450c86019878715ca1e2453a81f10972355c56e80c3100a13e438f840d03462b7c22f82b1044d0a8e00c8789018600cc3c38ae514ea07c425c8d5715ba20140a282b1044e2b7c35d82a2844f1e2453a801914ba07c4545832705be355c56e80c30af6075c06b865d03ee089c3a98882828b3e942a98559028a00520f8cd5715ba030c2bd8805003229743c48a750f0e2b9406b81e7156230e437581f1083a106c27c80150aa605ac13941f1900a33141ca839704a2095c0f8828504320c840c084f917820052142c6bb0a61030e3c48a750f0e2b946ab8add01ae006452e8ae119d22ac440480c303cf0d7c5f58409050a3d32061cd5715ba006452e878715ca035c3c48a7515c233a4558803302962b7c37689b903ae2a2c193863301860f9c662864b19261b0470c8429072e128424f81e702560052325c80903562202061c78715ca1e2453a801914ba075c0198ae10dda26e454583270c660ef41df8d5715ba035c6748ab11012052c56f899f159e030c521887703560ddc360845d13f610344a440c383ae28bc456891b0cea197c06146498dda0af44bd46478032190602786bb158221dc592457b8032297435986a11582013c56f40c3867e1e0433080c289732ac400c8a5d133e2a2c25c857a8b7f1c4c1c841a5972e306200ccd590f0e0064521820f15c207040198ae50296026c56f4019819e267c06585a90b4a2b0456e81c10a421e1c0198ab115ca00645458c27041620140d28ade880310045e741b9883e1f7429e81b90b7e06240c28be68c6318bc5fd8e090fb610ac3ef4605871221f40fe410183423c3c08045ff930a30322fccc3d002910ae21587370b9117de74086e88bdb17b4267442ba02a10aa223c36d1ec50a361468ad481f7) (ReplayFast.packedGroup 6 0x82c4da40af80020164061895511aa00cc3d482550f1202bc18485e506fe010c02486f30aca182c2dd85bd099a04343e687c9053605bc3858713139e101421881ea821b00cc0218ceb0091030e01986f30bca3c8a057c5e512ce255c79186f2814b29c40658a3e80db02bc09d811a80b3016400080a500da01240618c4b000200cc305856508621ea412a85e5021a25a44b3895711d6289c3d985bb0b7a13bc09e826f0b42265c56283510cba231444e857505be0f02086c0330002182c66980bf0f5209543e683e70aca1794086890b12b616f43d9810b17ad043600087a904aa15942d08ac50cba227416f80ce81870004019806d0092182c2b280a500b21ea412a85e50f12030c086895511aa16ec26688070d76026c38f88f917121b8437e8d6108ee085c5bc8238821b201c35d8a270dd6026c38f8b890eda320c2748217038e1b92061c0330c163b142d08997023a026c52c40a78f1229c2052c00100b202946ab806d808602fc036800e814b029c01985a1150e029455640a78f5209542f2896712ae1ecc2d08aad076e033a02cc0a70186000402c828d0219069632e83b7077a2a1452b82df064e075c48282c2821b00cc00780490c160434045814b8072052c4d3811c821b1ea42d28a508187029c3608059000200cc3d482550bca00c43c480c300860694250849f021a1f245f0870b0d22141412b8216821b00040198059021a1e2406180430092259c7c1895709e6022a0d2ce190d1e1a540e3870b0e663a843138b2e821b0a34053c059000200cc3d485e50f12163c14940598136000401987a900b200444da4059800200cc08680430092182c06782f30d9a1ea412a85e500b20de40268565014e007c5f082591d62259c25587e10731029e2b38ef3129e029c1a1410d817e00040678033005a259c0188cd30b1e2a2202cc7a904aa00cc00085e50c7a30842d28e9f12aa069452040018f1235ac00086c1001e01242b28ae90cba3b1c12787a9121e1b3452f869915d61bb431d8a77021a34445464001849e2bac3768d6b0c761ea402c800f15d2243c0248ec70cba1a6c2b28231151a00043c487f114ee34442378a5e8003093c575869b0cba1bb46b584ad0c76268c55987af1cce3b744ad895d0902121c17482eb00022474623893d078623c428c88710a92188c3a882bb12c908c60248ec70f12043653b8565049e2bac34d865d0dda18ec4d18ad100621654522838115662ccc1db8edd1cce217c4ad89551b2a0b8c1728481124e24e448e88d507a2136428c85bd021a0e2202cc0590092093c57589a30062099c019811d0461099e1278aeb1ad618ec13387890d2629dc52f8ce915660d7c3f8879a84cf35ac02bc05704f1016612780b70066010c57586ed006201645a6896712ae1e242af424f9ad61b1c31d85c7049e2ba41338af10fda033c32e8b951c72345c3cd8ab314be0d941db89411519099e127800f1d8e00c46b580cf1f0638e41338ab30e162a82133c24f15d219740678ad1001e3b1c02485c7006235ac31d89a31c722acc77d83b71caa38ac1b8812d017e0f9c1fc83f712b62a3438b84af113a0d944e9838905ca0c6c85a846507a1093e0188ad11ad61b1c12780491d8e3e1c3c48e3914ee2acc1db82670066395409683e707ea1c2c5468365138e1152127c0311ad602dc02180330f1202fc53b802d12ce093c146ce391f05093e6f48ab28463026c52f40198f0e006206fccb714b1013e290804e803337bc00c8dff053a3dfa05cc65d1751006600c804301be02743c48fd0813b026c00740598086036c59140199bfe016400c85211bdd006656c8f57013a016406f8afd160a006456c80b910762bda05ccdff0d8221dc6f7409d80b202744048dee813b07b46ff805906ee037c3c48a7f14ce2c1404e8da704aa370457b89ef0cba07dc54a83191e320f9c48a80be80b3037c582809d00322b6457e8dff13662aec05c896912ce24746238595149a016457b883b12a607b4249824f14ce1e247f08a7f1baa1604118424f8d9a1e240268379048205441278eb080b3037c582809d15b202e44b48595149a221402c8dff0f1229fc3608abb01be2c146d38afd04aa26cc5338fe103de0ce454a8ba306ca07b451d40b99576037c00c8b051bfe095460a8de90b461f3454a8aa90e1627bc1f38be10d821e244638ef5093e02e447d81eb025704ac1cb4285924a0a6c1c84105828603ee2a4806311e5037e06f805701f60414398879504f302dc39886910d1e128424f850502e70a9446f410581f61b0406f40fb959607042d08aee80db1e2404d8248806301b43038419006634ec02187890062026c061cb27017d01b60618d3b055e03ec0b9806d0fda09e4024879f19d21e240824279851a2baa07dc27901f6087406180490f3e01b469d87ed055e19743c489a1020a1bb434d8b33076e256c4ae89551b2a2474623893d142a2f345c8851b03a20a14568860d07120e4425b82a3176603ec302868485471e7c23383e305ca2162142cc470ad61864292889d0c0a0b94251868484f3030c02b8d3a84e7031c06684f6818701b415787a9016e204c0198043017e030c33282730d92003c3c48105005a22b41568e8484e7010c13980be8187010c05f80c304e702dc60940c3816e01b43d48813143200c2036c60701862fec69d877f0186))))) (q (q (q (ReplayFast.packedGroup 6 0x17742b280cf005a1bb4021895b11ee228c2d48585158e19c400887111559010e376809d0092033c01688310592004407740318042004c04e80490bba1594067802d0002070401987b50b0a23dc4ad8831183a28f4376801114910086009809d00921594067802d0f5200040e08255006602940658485004230744ad822b0cba026c5234021805a029424280cf018e032c06680270026027402485dd0aca1ea400081c104aa1bb437c86f70136292415f8a47002212fc34f8a3d05ee013a009c0cf005a1ea400081c104aa00cc02180490aca1774009890b12b6019c1358c6b183a1bac37686f70b3a201402c86d1192a0b7c03d897f146a0afc0eb88630042031c2d784bf099a3934018402180420bfa03dc0cb004231440eb80928043227c4538859173619a42c24013923a23dc451802101be075c03d80cb067e161400983031a1603241de856c80f7075c0108a3f0f6a1acc6c4858516fa11fc0614043819e00b402180bf05c20eb403d895b123a228c053897f147e28d43da86b303ae36245be847f0602030e37c86f70cc209ca053c07b12b6228c0678043017e0eb4170802d0aee024e2d48a5880f7010c05f800f019e00040e08033201a3a1c81e86eb100a1aec3834059809217740168001038200cc6358e2b105a02fc1cf81e71911013e4ad88308063019c64a82df113a216442b878512d224641c788b502ea037c5c589f7172211a4627402d800207040198031017e00b414e88050d8e1e6c067804f01260d8c68c809d00923ce472a807b148100b606787a9000207040188059006602fc016805712ce026c007819b1b2d01ee60081f280b300040e080310a42033c02bc0bf057200ca018c0010f52010c02b80590a4201ec06780a70a4220240ab86c10061029e00081c100921774019837b014e256c79140a78bba159447b88a30042029c30b8a4114b62a240eb80ea814f047452d8595146901ee00080590a421ea40e0805700860124019887701161b040cd814a80b31ea400081c100ae1e2402180490bba159412a803300b21b341bd8f2312b625544518b9711aa033c0538379009a026c0cd908d17c216ec0f184cd18ae01ec37083130489029e0248f39000207043d483b7014e1114520820b11922a22053c7a90002070412a80330c2e165460a86a5041628e202cc001038200cc3d480570f12010c02485dd04aa029c7668cdf0d0e022c02c40a780021ea402b8789008601242ee80a7015e01662538a7b00b22ada057c001038200cc02180490bba15943d482551e4625545cb88d5015e185c64085a30b7616f41f3870b099a042c37083971d7a064a057c0c314e5029e00081c100661ea402b8789008601242ee825501163c8c4aa8b97014e02bc06780c394b633a455740af86ca1b040008043009207040198c810b460f9c3858ebb08aa025406240a78bba1594791895b11ee00844aa8b970f520a4c30b811d0bce294a02cc001038200cc71583b712b6228c02c85950e22075c52d405981b62d4a02bc043053a156c4028789009e015c3288659035a143c85f815902fa389202bc29d100a1b1c3cd80570f12010c0e08637028e05fc0f5815f1acd015e2ad8095035a341c4228d34809f1b1c2ad804f1ad208dc29c856880630d7c20481e706360c641e48a5518de2eb410c40218056009c2c240018f12015c0188059016e01243cf856500021ea401087410b1e2a2453981f10ac23422010cf830002022c01080a7155e38e485140218062015c02c80b700921e7c2b280010bca0084053c58f000100865448a730ac2008202bc0591ad61b0402b803180b200c405380af083e1f5c0e740af814e3e0c1b28031015e1e4c0aa8454815f01646208030814f00c402c87310062016405785c917ca016405780311e4e082c7c180590fda022c00080310bca1684213841507ce02dc024879f04c62ab452c80f9014d02be3f18058806302bc02c82db006202dc024879f0aca00042f280cf1342030c09d80f3105a255445d88d50b76133408883e7083e1f5405f8ea91e9504463cf85650bca20b44aa88d50b7a16ec4ad8c47123a0c640f685a10b1e1584569899b171a2fbc862827708da044424440f38f3e0edc55a80f30dda197417a8edc8277030c02c813b0219030e3c4805905b602bc1b28363018504ee02c80cf015e0b6c00085e507ce107c2e48425017e367c123863108563a72086c7df1e0a314a057c0590fda02bc20a835f042a0e040d78bb50fbd02be02c80af0fda1e2408686c70f360d947c1410d80b21fb405b80490f3e15940008cf50b42097464c40f3956e09dc55a40c380b202dc024800101862adc55a8a6f14ae075c13b40c3894e016405b804900021794061895b0de634dc1db85a501b70b2c51a40c38f3e33246108ed2815f1fb40dc862e80b302bc02c800100661ea412a85e5019e030c05f80430092182c06d863d0c1615942f28e2b076e256c4aa812d11ee2e5c46a829b124a16ec2de852307222194473806d0726161206dc0bf008601242b283090862201c0f3839f105a04b44aa8b9711aa1f3414d85bb0b7a05bc29184048187033c057874100b200042f287a9005a37e44b389550186033c170878904aa00cc1248ce510b2036c024860b0cba03ca061c7890aca092406d8d56815f000402c80af017e00cc3d487890492) (ReplayFast.packedGroup 6 0x87e26d804883a71ea407e87b280b7016c10f4025804a074a142c7a3050901e6226807885271e7c35c40098bba0022067c7a3019d09ce03889aa804f009c139428d8f46249206bc35701ad07a636281e8805700ac2b6427f925e057a13ecfad006509e62088f0083031af40c042778d8a2ca213ac3531e8509be2b9832e84db1ca44e34227844e05e2133d0c702fd0996458815e84c741340c94261a16205a212fcfc300650976695803284ab1fe40d6424f88a2390211bc04d007208340268236849b172c02442498b9e012211bc6c5176208dc75585fc8473174c0244237841a25f40a8899d195503ae36586df0fe603aa018c7a50f9900060008030846b000433c41dd80020772118c0010d1108ae00085b0845300042db42198002093202ac00100a908560008228841f00045a4420b80021aba0fcc0010e790636000818c83e7000482141f180021b520f5c00120b9079e0008b0e83c700047d141cf80023f3a0e3c0011fc907060008fa88373000411a41b7800237ca0dac00106f906be000880e835b000453241a580022bb20cdc001135d064e0008ab882ff0004549417980022bea0bac001101905be0008b0082d30004564415f80022b5a0acc001149505260008af4827f000436b413b80022c32056c001015a2c2a009c0130d1d04462b58edc816f000458540ad8e421fcc05b80ad0fb902de2eb81b4815b052408887210fe6175c056843b026602dc5fe801502fa000457a8ba70b3502de39087f31cfa1c843f985d7015a10ec0998001054e02dc02481110e422b4c2b58af515ee03f461a86e90dd6133435c88150b3617540af4133816e31c40c58bfd17c60a9c4d6813308f21412088c00107ce175c3f980ad016e012433e811116c61f9c07e813b0ab604fc549824d15ae2ae4553856b0cba241413088ad0fb2055c525413f8d3a02b42eb811116c604fc5418757153104fe05685d702b204fc5444159815a1fcc2eb83e702222d8c3f3813b016e01242b5815882bf156c3f9865b0ca2069c5fe89911e9105662ad80fd0cfa056417387570cba24144568e6f02ae2c643de8a5682b3156c542879104ea052c0abc6cb0da504fe3ab8aae8277000405b8049027603dc07e863902ae04fc65089af049a2b5c5648ab9154e2c042b5869f074e19745e380df120a216444e81fb03f2038c07088cd123222fc6148383070a044c0ac886b057e066412f843682b3222c1e18dc508fd055e000815716262a4a0abc1570662152a0abc001161e02dc02480fd135e093456b8ac915722a9c580856b092a1a7c1d3832d0cba241442c889d124e246445f8bef18520e140fc811304d9052e0008337152606dc55c413b80022cea088c7211c9d04360008610811b023437140fd800203f4024879f2131015e00087dd00ae1f8a084c0011882015c66340fd816e03bc3ce804a81f300043c640f38692293a077c001213103ae02686cb016e156c5fe86590ca2132c0ac850d0c05037e1738d8b185d031620a810c816302dc024406b8f460b7c1928c1500d60dc4626896912ce0c340de88a311d616f42dd80b102da11c41e8886700da031408d40db99de01d2067c9df0509032e1708117113a3b7a05fc0bf154d00ce0198b028193335c37386e3030614dc13440c5876a0bf2052c4a305ca0292061c2e507a102d628186e0815f0dd45c740ad8fe60992053c76f0c8a1dc2052c56f120902760c5842e811b1b8412b8251016a005426b84df01190146401898513ce116c0d480508137200c3e1865703522282047c40b011d024e37b82dc8117155460b407b98120e1c2ab406785f21ec202cc2d718c9015e5fe88168093012407e8ae2808f095c00a40438cba1c34356896912d624744428c47127a19dc11789530e9e11f40238cbe80632eac6e5402d83f60fc41874029887205a42204025804a00a4117401983560d5c1e2840908ba202c622400180020062010c085113500761a985590aa62a6c5364013815a245a000c7890001004630b811c801f0d646404001805a0004008801313f600744028031001e1aec3cd836500861a443478021054a122c23c86e88087007438f800e80431a443478217003e122a007c001005a004400989fb003a00c44028741019e1ea40e082550066003c024802106ca1e6c01c804309f2025c2a9804f1322069c084815d0cb5013e3718f030ee5010e01c8637002a010c0d38725132230d484986e2808704243b386590a1e057485c4039834203b40834031900a21dc0d58377020e00c401c90a7031211843b48f7280730ddc0d588050bf22522018c1ab06ee041c5158805012a154c4a48f730cb614d429c8c0302ba11ec6ba90b4804317742b28b8b0f5209f413f865d090a069417b8928803b0074008808b005a004c4fd8001019e070402b80af129220240d58377214e05e41ce401d80420044045802d002627ec00081c100660d9459180af1e3210243258a2b04260f2400e40218022022c00980cf005a1ea400081c10066003c01c8b710092177431a401380020044067802d0f52070412a8033013a083c024808b0aca17743768c1d12b6026c5b884850d5616442b082f68023004c01687a90002070401980210062010c2d4801101362dc2008c09d009200042d485dd019e00b440280110d922ab43cd833b06c61242021c09d0092)) (q (ReplayFast.packedGroup 6 0x227416f817f095216540ac415d91da06120adcfbb021904be32f8661017e06745cb8b4302de167c1c480e310fa2f7c18a40f5854e04bc293815b01ea0ad40ae412f8e6a1ccc09781c3856a005207dc0fb0e9d056e153812f0a4e056a097c7350e66005409782c8833b1e944954185863e1524259875082df18844868de91255058679d8b9d030e053a0aec2af07aa04a413840f5914203d2087c3a50aba043c1c2415b854e0cbc10f829b1e3e01d416c8129169d05362d38ac681870b8c061413d87d613f2092c65f028100b609286db005904ae10f808d0091047e0e58cc2820f0cf413140f18f4e24aa06ec24104761b2c02940d186062c640c940c1842603c2054c17f017e086477840a18aa62cf45bc8259029a0f2429a8cbb0cad007e00f8b3d16f201c41654081854a0cb414782d50dfe020423140918bba253203cc3c50121001e11a81dd061602a400382d700f2058411a800703ba02a40ce810c80f335ac0f486cb0142070c101820480430a6c370400782b60c8c11a81dd061600840b08007006602dc058804d03561fdc67e81071cc2057416d862d0aaa1f3a003c0790baa001c303816106160774010823502be08ac30b8a1f1ef20b2203cc00702c2056c0b7817901fa0084246819b061609940ee821d046a0c8c3768a2702be08ac4aa86170c3e18840d58a1f172e33f406e840101820e441c4887d10ca289c4ad88af114623dc4aa82df0ac63b742c2849b17be19b44248315060204f408f400782c2056c0b781790f8a0c2c0ee8021009a099411a8323016e06ac50f8e61030e062409585d5039a194c2aa81e30dda1b1403c905100ea001c4b385dd19a6034405f412b82c2056c0b781790dda05840af815b02de05e4132848d05be02a411a8a2718b62554385870d172e052466980bf071e04aa0adc235015207741858021016e019e401823d195a305c2aa8984804305840108067034a0c2c05482350356200c0ee823d195a26141e583db07ba0c8c32a834109fe153480e825b002a35d40c48102802f098410f825b009209340c28016812304ac7188733011e0dda033c16102b5008601082350e3635aa010c16102f2099424680a90616077411a825f050206ac010870b0e1a05241058067043a05a40b781790dda1b84218832302be380413586970256087c11986e3017e0dc412383aa80cf004c3704021841608d412f816102de03f40b4817904ca12340ee821d08621bb40108cb30e8e0be449d891d1b3100860b786ed01fa05a40cd85430a8a076401083bf05ba02440fc8066812310043e483fd0f9500863d88cb512aa2e5c20087cb0122100c01041d982de1bb407e83bd03b207e435b4207840e3c6a140c16102b60692095ce311cfe1b84151829b043e023c00a8f21025509ce38a85be84c31ccc1a840f581ea1b820f4c1e9012a0d0a11ec80306961f0c16885fa81eb087c03a408d825e13e404640a98616077411a832304e60b5c054826101ea069411a81dd061609cc19182d70152056e2d0816881eb0c2c191823503ba09cc16b8c650ae6202c14188510356328c642865b00ea062c2a9875f02b62f8c11e80f51de50446088815e8153013436580a905020912185c2650c9a0c6c2464273865605840b482730701019e4b48967123a255c033867a84e70cac11a80f903561c0c13940e381c6038402a426b82de03f416f817903360e3c2f085e3061624644aa893704d61ec417c867b07261c5429984b50ea10e4e25a89b68617185c2b58b9711fa3204634891f1cc60c2c1c3858d057e12c41de81d90d6d0e3e30b856b02de03f40bc87af18b63b7414989550e161c54389865f099a2e5c4e78c6909ce17b21c0c5a103490df638d81a486570c8c11a81dd065602dc02681ab0fee0a0c1bd90e7020d0cae0ee804d02c208d419180b706f60cac0f1437b8356200c3df810686f3163c0d2432b809a06ac50f8e61214e0624195857320a2439a195c6c50caa194c03c855520a21c220b0c26506561d92068c129169e0584068829b009109ce2fd8803068209cc285807486ef0c3c00a4007891a255c00380bf183a0c3a141c2d105060d2a1b8c3e707f6116479080be86cb004c4cc832d04990d8e19682f486bf087c12642618b4e0982083c107167219521a8c2a30dc10d0e36582d7012e154454e81c284cb09942c9817e8683200c2fd865a866f04a4024425586820952197c2a704990b6606c82c884f7156c3b9876d04f61b2c16c407388ea1442037c07300de0b6a196c2a5055a01d2194c4c90a76396a193c12f056a0b22190c553055e195a18dc32902b10c4e6cd82c8826b04d400d80d2836b06d418c430f825e0e5a051c48d02fe08d4051430d891a079c0db8e4703590c1608b8113080d094e129810882671cc43f48f5502663102181c7ad02fe0cb40d6415b86e6118c0ad810285f7084c51d42f78e9213d43a741a7834e0ab432942f5855e0b16151824c84d3013426185550a9e1cec78f826881230244162405b80ba016a046ce7f01190b9e1ab845685b716cc301401b8b66006a09ac5b302690b2e2d984e48093174402442c98b9a012206cc0d90091048e0918048825304a4024412f825e0122161c5f500910ad63148048855f189402442ad8be60122153c5f100910a962f7804885471384024429d89aa012214dc4e30091) (q (ReplayFast.packedGroup 6 0x24f44b48c47123a259c0cd84ad043a01b409d81490cba2fb4745805b037e241416382ed05de0f0c228887111da21fc0ed81fd16f60adc2d6406d8d8a0a2a029c32303260864003814b06062274041804d0cba22840a486c500a61b8c37383e1098e2f0c03b405380a6090c12281e10b2d00de02181790326009405f805f18ea25bc419815f0ac606740ad84ad0c7200dc042806d027a0e84052406d861205e40c98c7512d2311c4b3815f0ac6066c10e806d0276052432e8bed1d160734482406d8952071a01bc193017e31d44b7883312d624f44b488af110a0fbc0cd821902fe0e3444e8cb90c0206f432e865f01c2126c41c886d006e01b40a086ad057a30dc335822e80db0adc74d814302cd017e021815f02f200940ce815b0e161c3438987150292017c4b4806d02be158c051806b915e08640bf889d19721984035405f82f21c340a4870b02b6017c036c06d014b1e2c246408382963d94181405f82f21c54389819302de0e1c43580bf07de1c343858563033a18e4052808300be232c3a2843f028616540cc40a58292056c051c81b0109017e0bc87150e26064c0b78387017e09cc6f4805f043a02163c581c0810705fc10c80bf1686120c42c8cb900d7197c071405f82fe08644358873017e0fbc2b1819b033a18e40358919119616542c48d6501be22b4330849b117a043c030805f090e1bbc0cc867b1846076a035c17f0432067409788588087056c8268043215e164c5698b21067a1d52021c59315aa1aa413f8b1f0b561d5c1918a41046e2a22012c15b095a18e40ec819b032605e40af8563004a1e2c24680a512d2259c4b5896f123a22bc623893d106601ac09d81490cba2fc45f68e8b037e124c0f6852b02fe021406680830f4605dc0f882e507c621ec0fe82bd03ae010a042c48d03260c8c19d81b702b206b402682690e7611f41f086730dd61b9a041c19b02be311c0a48e8b03261234457865d037e14ac0bf817917da07b45f88493123a04c445184ad0c72020c3be8d9101f60ac415e81ad038e0d840268269023e08ea041c19b188e057c0a4865d037e033474588af0a562fb448e81310ac605dc05181f107f20b941f1887b03fa0af4082406b83b2057c012878b014a25a4451848d0ac6064c1bf815b0c7203d43d186170186071c0418231030a12a43c0866702fe0bfc2bf806a8107064c0af856312ce1e8c0bb80c3038e03dc30b867d12d222bc4428179095a021404180e5061212a40d682bd03ae2e8c1178201006e20f443f40e58ac6064c0cd81eb02fe14a45ac81ef177e038409240c383260cec0f381b703d20562042c96f106625ac49e8969115e057c0bc8193033612b404283f907e616540bf8159095206b415e89630286030a042c4ad0336064c0bc896b127a25bc41980cd02be1e8c4b488af12ce158c04281c6819b0fdc15b81430e92030e37880fa810b05dc33e8193072202140ee887f03ae06b40ff84a91d0a05fa052c48d0ac605e40c9819b02b6168c07a813b0292197405283230676079c0db8159035a013401c80c30a2a187c0df849903e6005449683df11b21c3a061c15b0b460c8c0f3804d007203940db80f502760a9c25686390186249c5f88bed092607b413483e1065e0cdc15788a120e1030e0ea85a312362f74061877d01990396153828701ca25da066c131064a0c8c0428387036a21fc476805f076a03342a48301039607440fe8bed188e24ec3a782b1086a08ec3e8820901cb181c16280148187167c05140a58b4603d40a4865d03aa158c0cd86390f52030c3be80a50c3e38ec0df84991d9e249c4968c47123623d45ee88d912761654098858d0406364416e84fb10ba039468580c705fa161421986710e9102960cd85a301ea0524061877d095a18e405288ad119a249c49c8bf117da3a2c295813707ee0adc14b8143076603ea09bc77d03aa168c1c385870fa20f9c1e98137124622a46c8831f1c8a1d240dd8604826f0e1c476865d054e12b431c8131036a017c09b8549114201d43a78555043e144c15e847d0c0a06cc33b40a583aa246c5ee81311b2206d415b897701f624ec62380a48407121c377867281f70bdc07d41b587220e1c16e831f090e2852061c1d50b461f242cf891f0146249c052c58717e1028e1c888e7071219742b1891b02ee241405280c309023874429402583b2057c2b181790326066c1bf815b0c721c2c38687130e2a052407a87a30c2e06d44b488a30f161234257806d004a08c4356818510361e0432f866702fe3134685814080db079c0db881b035900960af856312d21e8c24684af12de20cc4578885123a05e438681490e2a1c2c0c984ad00da0fe41f9859502fe206c0d682bd03ae37dc0a18ba3004a21e4100406d891a25ac49e896711d625a445188f702be185c3d181790e1a052438a87130ac6064c0cd84ad04e601b40ee83b5019a075c0e380a303d312a40d6406d8f461c543898273070e21940ae84870bb613b40368584836b185c3d181490ac605e40c984ad051a320460a8285010a0e1c1f381eb10fe20dc3c5881b091a08c40d682bd03ae0ce40ee8883045a2e8c01b81ed01ee06d20eec19b12362f740bb8d0b0936270c02a41d983b24132082c74f05ee04120ecd0af0f16164c58f833d14e5073617682ef049d009e01382fe837710cc0dd41858ac6) (ReplayFast.packedGroup 6 0x49e0008a50824b000466f41238002083a090c007178d047e00084448233001c1b7410f800e0aa2083c0071b29041600381f081df000407740fd8002078a07dc0071379021e003808681f3001c62f40f5800e399a078c007112d039e0038b8681cb001c5e840df800e2272066c00710b1032e00389048193001c63440c7800e3052062c0070f91030e00081ae817b001c2dd40b9800e1f32055c00102e9029e0008ad8814b001c1c540a3800e0e0a04dc0010e11024e00387ae811b1be4049402f883e34b4017408b80021b14112842304a501fe193822480cb0b34053405f85361ba2028c71f0ab61af411f404f90360432025c007072209cc46189b6808f09cc3a4403f8bd2114a016c12913220232013c045018613e2012c00101f1005e126829b05b1001e07e80018f16000405b8803004a029402881ad091a005c1918007067e05640d5802700ca01fa013c0010156200c2ff808b018d005e0528051091a0094118804700be05fc04d8051016e013c01f80bf05c20a9c0168015050e028c019819d004a06b40bc804b0292057c00b86eb1a22198432f8027168602e46b2861f01c5009e32f866105c2075c48c889f1bee0ea40134017854e00b458b804f002a00fc00085ff2022005a02fc0b7009e0a9c01680150002200c54d805f038d026e2b1815e80bf0d745b9829f0631011e05b80a500a2028c01985650f4602f405f803f008e17ec3df82511785011e00083cb00a2028c019848d004a06b411881791006011c3e1817f11420b7c02581a90292017c01f87330002200c1e587c3114206a40128703054204fc0dc81550a5a026a05ec0a500a202dc0518033091a009415c40b987f62e5c5a187d31aca1c5438980e2815700043df8cad100600940d5835d08c6117401e8bc315350296000802501561fe400080b70156029400080ab0d6200043c880aa814b0094000832304aa049a029c08f002a068c22e404b8e1a02e2012c0250096014c05b4025804a00041ad82d71002029427c841302f61182052c0c50df6000416b88010ee604e42748e1080970004055802580a200040258025014a00ca012c0b700a2057c2b18179004a0524386800100960d6c32e813b10061e2c05e848d017e0674163892712ce280c0f68bd307ce2a6c3e98617009d012e028815f00960de2036c59102d100960368051004901b6000804b06b601b4063404b838e012c063c0510219031600086fb05ae20041ad8279018613e400a85531f71030e0d1841308c1029622480010fd60d6c062405180a22c24051c71b0001021654d845480a30144584408380762c5203bc29b0471019e24d867280a301447b8404b80960002028c08300ee00040e381ab1f76019c3df805080ef000440181c706ba1e2c05e807680a300041ad88030caa196c2aa852f15360142041c05304621e2c003879080ef20442c98fca80bf000401f87330a9e149c1a0403f8002200c04783d31c7e17ec01f405380023eec0e3804b809a019c1b9837a808f000440183cb081202f471f87c306b600f4025403f807e011a027c2a705e9012e66e88a0805b00b4000403f80020f2c20687c3072e0484450402d856a00fc16485ff02462282000c0b7000233fc00080b1009615940c9819b0f161d940bf800705be02b4099804f02f204ec0a480bf01e200b432e8859113a0fa41d08919113e22fc17e8c8d070636440638dc509b2222c18f404b80021e2c3b2804b015a098c2c98ad316b62b52027c7e91bb6190c5fe8df10329012e0998000805718ac5fe85c91e6100a6240802b07860aec1d1802902b900fe161835e804b06942c7815e800302dc0128001032600cc027804b0f16123405f83a105c20fbc0ce81490cba1bec3ff815f03e2158c45f8969007e0e0c0d682470106021402f404b804a000437d87ff13ae014c3e18f1f0ab2057c2c8804b014605a2029c0250df60292027c78b091a064c38f804f061a02fc1f782e100ed000601285a70002164c3c586fb0ffe29cc0838052814b17ec3e082510191028e27c827a800300943c580010ffe28640b286bd14e235dc52c405b890200ac1e884c10bbe160c5c340438b261a745694001804a010c01981eb02fe1e2c24682df000e1bec0c987ff00ee052432e805b017e06741d08001035a028c2b2889d0f0a329c06f8aab019622fc4b488a903f6073c1c18083191a04640738dc517062182051c0bf02fe1e2c24682df0df607c445f838300be091c042c2b50a01016e32e878b091a0b7c37d87ff00b61e8c2b2889d0f0a25a445a87bd035a057c041c7a30c2e16443e981690e16156c365876c80ef1e2c24686fb03261ffc38f804f0dc602fc0ce824713260e841c186990d7a1afc45f81f9035a075c6914043804a1e2c00386fb0ffe010c029405f8df61ffc15387c30626204202dc6fb0ffe0a9c095863e80a71bd43c881c71f761a642ad804d06521db2021c0250f16001c3ff87911f76010c34c8164809f1c7c37d87ff1c6205ac2fd87c31e3e156458886bf009d010e35e855b0ffe071c021804d04221cac265849f0eda1c14247404b8ffe071c0d08c770cb61f040a340438d7a156c0e3804d04220684265849f175e196a01bc7a30c36147c2dd40258096056c31c8025033a010c0c9815f017e158c02f8c7512d200dc1918053010a0c240bc8c7512d6)))) (q (q (ReplayFast.packedGroup 6 0xf200fc0a1003d012606e82068007000c0e3403d829a0b5c02981a913220512015c40b04ae06ea00cc61d080602e2001c0030b26006413f4003803200ac0018079007a000e00180891612006411b8fba8007000c024402f883e067c0ca816e8007047400c90cb00560064001811f083e00bc0cf819500ad047e015811e823b00ac09d4079823a0612012c0790049007600e8024837b111c01241bb9c7a00920dcc1c5004901f603e8024836b29b401241b384ea009206bc0d70049034e069802481d303a401241b185ce00920cfc5c1004906767b28024831b3cc401241879dee00920c0c28f004905d679d802482cb0f3c012416182ea0bc20a6cba50049052e1a98024826b0f6401240d581aa0092093c17503b504960ba834e81ff0c1c01240f3879a0092075c3c5004903760ef802481570d9c01240a786aa009204bc357004902261b6802480b30da4012403b865a00ea015cfbb0056022400c8b1900b21e42044c02b0006010c024c01903721bd2016c02d009200ee01d802481071bac02840598b263c7201dc02d0075010e0218024809305941cd40438d7a001420e85c080573eec584802b004a035c01ec019219500ee024815d043e1712015c10100850066001802b03020064018c02506d20f140588b37081e38f4740803d060e116406a819f02690066012802b0302000c0188019007605342d38097163d00c6012802b0302000c0558083004a0da41e2840908b600f485d402b9f760094001802b0076006405b402b804a000c1e280e906d2016458a4003838e000c05381b9014e000c0dd8fbb01de00940188b0901d609dc09d80030162098c3518a3712b624746238025000600c413b907501d642bc05383230dda19745e68a15039611f4012804d007200ac14c80150a9e0634249849d0d0a07b410d80dd0391000e0188089014e000c6978bdb1f06000e0448031014e2c24001819d0b4e025a044c1c7004a03a4018871b162900c6053803103720094053803101fe052c191808901e6083479d8b9d013e2dd40c38db1094a3d02079c0f3024a0d2409340ff814e00c407f81ba823b1aa411340ff806202240de84a90062058204bca59066a2a1a018c1c7004a03fc7b8803101dd01de0e08362806305d40de80a70646021428a8b09061206d40d580f7011208c42188fbb215e1a8c2a784a100ee256c4aa891d172e06cc604809700620e1c45b834d023a181c3298001004a021439988d30a7e137c26b828f0361025e7dd854f012e06dc329832d03831ccc151899880ef06f40538323010a2c247dd854f011242bc04b81ab167e06dc32985d5144e1bac03b41bd8112047e2c9811e820300947b289910201062e012880b05ae1afc4288059051e156467085090e56062c83c4157804a034c787810282a70abc0a940898112055c05381bb84ce0cc413141578112029c0ab81b8834f181c0d341b98b260d1a0abc1c7004a2c2406b8fba81e703cc55e412d89f226443b9408981de009405381b50372071c7dd8089161206d47b880350baa06ac4058ba70c0e029c191856502ae289c1498955099a2e5c05c83e708ba09bc09641578baa202c19181ab0dd6050c281812d08ba104c0ab412d873e30fc0964143804a0a3c5368143153603545e18e81060d022601281b5014e02240dccd2f01ff00ec7dd40bb804a0b3c16a81b7065a03fc14490788113029c1918b090372071a03ac0250372066440582cf05aa06dc19680750caa068c2278015053a092404480bb03c906e6012801d101606ac61e81b70cae0a94196828f05aa01f20dbc2af038506d60e38181804a03a47dd4153854608e416281531361029e0c080a681ff0094405836900fa06ac16782d50642117400a8187056a03fc83c80d5217106060c08fba83671bb45af416182c200920c4c71f0d7e0d9203bc02506a601dc1308084830306040c2cb1f215d027e04f802480ef00941a98261153609d441790691c96084c00a8041031201da0c0c0ad038e06140c081b3036a2c242ad86eb0a0e06e42ee81b7012506e64c886eb034e181c13186a31dfa09f20c2c185030206cc0288b08836f1e444aa825d172e320413f4181804a06e458489911eca071a080c0250ab61af41b6804d04223bdc0c0849f036e034c08041b99612156c0c286bd18f60b4c38f86e30b2e2e220dbc72b1bc600520dac1c7004a061458486bd06ae001417d81a101da040c069849f11f106ce01281b30076071a0d1c80b03460ad432a41b3830a06be01286bd06a60bec47c826d000a127c0208274833b009401d80e9000506461f6819081130254157808904910666012880b06a601c40d482ad14da0c8454d4081810200920c2cca120e905ee2f583b103a505de151853e82eb0bcc012416f9d76015a066c65d082e03344aa403187fe00c20b5c5dd0125059e75d899502ba0596128832c82bb0c9c17a801482af13e437040c586b203120aac55b02ad029e2c980a681b705ac06d4145812e1c8c0a240318c3a00c202dc1710179001e003805a80d7001c03540a9800e1002048c007012101ce003807280df001c0544001800201ba088c007022103ae00080ea828f0004129414380020b6a02bc00100ad042600081088283001c48f413980023af209bc007045104ce00386488263001c241412f800e07d2095c0071219) (ReplayFast.packedGroup 6 0x8c00e8c1d12aa2e5c007817f0042064c709815e801f001c0778003003a05d41f3800f02bd008e0ad80070006027c019802103d6008c0e380070006027c024819302fe1b14019804d0112009c4aa8b97018e02dc3038017054a0cb402b8151214e3dea013c0ef0006001c00e8a0b012606942ea807e804700140778003000e00040108193013e057c0bf86c5003a02fc10c8417074e3bfc77e895b12aa1c2c11588af117618040518159048e0134044819d0dd2017c48486e3030e087c06981bd0135008607481c6803f0014077807912b625a4064807a803b001437680ee801b19f4003c00100f2000c0778005000e05fc0a480fd02761bb432e80b10bba024407a809305d60ba4240848712b625744aa800d188e24f40cb88d511d2146402a84cf01de17742b2805b07ad001e00080030276052432e80fd0162001c005c00301de00140fc85dd01e9001e0e3800101de001403c800301fa02c40af856b003a06b40a4865d0dda04ec0058193005e02fc20b83a7004603344ad895d12aa041c17782ed123a24f446a8973144613c4003401d838e00040778003000a01e407e80b1016e057c2b5801d0c72029c10e84ad02921974376813b0612002c0c980f7005e013405f816b00720e9c01180cd12ba25544b08015020e120424382ef05da24f446a80731066145400388b700ba0494014401d884a0632005c0030292007400f800b0cba1c6c00280ef000600040af86ed016206942ec8599022205640188218803f000c005815f00da000c0af80e902b216641be401d80162f6c05b400b8002000c07e40058002000c0bc4001815a000c077800b038e02dc0008005003a00cc0f5815f0b22003c0b4810101050006001800b038e016405b815f0b2205a42ad81ab173e145c05690c30d7a062c4058005003a1c7c0008b11013a06d2002c003021a000c010801f0326071c05b80ad000a00ca010c003003e002c50c80b70106043200fc003001606bc086401d838e000c07780b7016200740c98033001619f43a0815f0ac6007c010817f03d61c7c0168027017e06b4068802b048e1b8c375864f1dfa3bfc0b8861f052a02ba015c0ef0006064c05f83a7043205fc07d80a3056622fc45e806b12ce0392013c00301de05fc058815f0066002c33e8741005a02fc10c83a7004e1bac3278e771dfa3bfc0b889550c3e02bc45d82950145009e005871f0d7e062403281b68043007c05b801d0016025c058871f143200b40a989fb08aa053c07681a10362040c18e899104260084069401f816e007400581010106000c077800b0202156c0c980b1006600b402880bf1322069c77e4005800603bc00586bd012e010c17d8005017e06840ab8eff093e231a00ec1c7016e202c0058059031600744fd80bb00fa04d40c08559054a41e415a812c803b01642ad90c3006a145c0db400b815a000c07780790066052432e801d0326007c1bf815f004e15ac30b85dd006e06b435090df025e00fc015800b12d2259c480895711d6307404380e7017a0234031839111d205b426784970b19002e0778079000617740af86170ad60524063812b1902033c1c484d311ce256c4aa810511aa039c00580bc806f03bc03c8003003a064c0af8033004e185c2ee80b7029216440b4855b003e0dfc32e86cb006e0aac2d180c5073e0ee41dd896912ce1bac37b836b020a23ac728886901ce042c05983970236058c0e380d7085900de38581c70006057c2c88169016e007c0aa819d1322036a005c0b302c2002c267402b93be1c5c4b48967188e23ac01b8680804f02dc016801e804703bc82c8e76803f000c077801f035a02fc00e81930066057c14880ef00f2000c0af856302921a8432e8033007e064c09780bf0046048c77d8bbd0e2e18844ad895d12aa0dd4082813111d20bbc251805509a212042394023800603bc03c81490d421974019803f02be04bc86f85eb05ba008c310861f0721008e03c80ef00060524350865d006600fc86f85eb057e23940af85631bd225a44b3857d123a311c0828dd5037e0bbc01184d1137d007e0e3800301de01e405b8033003a064c05f83ef074e052432e815f0ac6007c10c8137042a04144aa86210c3e22fc4b48e77010e028c08c808d052a0e4200fc00301ae01b200ec01d016e009c01e800302be16440b481c7000300ac2ad80eb1016016460b90c300a6000429e8535003e26c403881b8804f000c0778079016e00740a4865d006602fc2ee8565004e06b4350815f0c2e16440b481c7008a086409b806f020a246438b8719121625cc862830501cd01162ad880b182e430c262814b101601144c8826f0ae6035454d80ff0a6a17da022c14b016a050a013c003003a02dc4058149006602ac16b815f0c2e1644022802702d1011600180ef00f2159432e821901be242c2ee80bf00de039c38587170e32044c08b8045072205a4046869f01e1007605b802d000602dc40581490cba00cc05f801d02fe08641fd8075035a1a840fb815f0ac6032c090892706460ccc342808102b2125401a816880eb000c0af81c7000603a4036401d816e052c00e8199101602040d1812d05ae01d2047c0ef00f205ec1d782be80f3000c0cd405782ca0e5c1ca8129219900ee75d8108805b00ec079802c804b00ac012815d16ae0cb40e0808e807b202c01580eb0156)) (q (ReplayFast.packedGroup 4 0x1284399854f02ed00660008003000e00140778009035a0af411881670e162c5c07c839f061d003e003800b004a02da005c003021a000c002807901de00cc00481ad001e002c008c01102bd003e0008005000603bc05f80330dda002411881ad0326030c1f78417074e0af44ae8961127a20cc511843d0a82063c05b82c11df9002e000800301de01e400284ad017e00cc3768009046206b40af856300d2002c0bf821907f602dc31c800f12d2259c4b588af01be255c45e893d0cbe1984087808f02f60ebc44583c305ba092c07080a5062a0c4408a8223008d003e00080ef00f2000c00283fb001208c437681ad00d2158c0648141070e01ec00f88ed12ba255448e88af01be24f4098865f01c60c54188822304421d4433d84870a91002e003814b016e01dc54d8085036641a40608e4b036e005411c829b00810026001810d000e0004004800b0042022a005c0ef00060024058801d017e1774049895b115e0434003800100060024398804f02fe1b14112869102be02540f680210326051c3ec8c9b02fa0564191804d215100260008003000a01e40778033003a0874011800f02fe15942ee8c1d12b625744aa891d11ee24f45cb88d5015200640138169041607e46cc800b00961614330887311ce019c09380610011009e07780030066) (q (ReplayFast.packedGroup 3 0x4003800b0e620024006813f0d22004c658400d8002001c0778003000a003405f800b0f8a1bb40048231035a02dc2c58193082e0e9c6d4895d12c224f44198a231c36150428e817f001e05641a28191027a15c2007c0050006000400387311ec200240d6858b03260af404b8f2b02122ff400a83e7094214fc26f843d135a234c0c7831701a6040a005c003021a001403c80ef0006002c0198009002206b2005c003000a03bc0058009035a003c0c980b700320f9c00e80d102660e7c00f81b70306094412c832d002d007e0038735000e000471882571b9e017c37480d9043e2d9c04d401d8006001c20d81f3036e) (ReplayFast.packedGroup 2 0x380010012002c006800f16c6000c4d68099094204fa001c0ef000a001c0018001001602dc2c58193001206b400783e7001a107c0688133073e108c2108731016205cc10b86e3073604e400d400f8002001c00580b70b160034398803a801b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2469668 : (runProg 6 (evenMask 217) (s2469668,get4 s2469668 0) p2469668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h44 h50 h58 h59 h64 h107 h117 h122 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u106 := (R u42 Z2117 42)
  have u108 := (R u44 Z2223 44)
  have u114 := (R u50 Z2541 50)
  have u53 := (R u117 Z2700 117)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2469668 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3305,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z924,Z3981,Z924,Z924⟩,Z1552,(R Z2378 u106 106)⟩,⟨⟨(R u7 Z295 7),Z3508,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1102 70),Z4062,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u50 (R u42 Z1701 42) 50),(R Z2615 u59 59)⟩,⟨⟨(R Z575 u108 108),Z3719,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨(R Z1294 u58 58),Z4165,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1938 70),(R u117 Z2787 117)⟩,⟨⟨(R u71 Z723 71),Z3904,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1440,(R u44 (R u42 Z2132 42) 44),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3321,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z953,Z4003,Z953,Z953⟩,Z1575,Z2401⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3564,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1144 71),Z4082,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1778,(R u50 Z2651 50)⟩,⟨⟨Z609,Z3782,Z609,Z609⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1973 7),(R u117 Z2834 117)⟩,⟨⟨Z772,Z3922,Z772,Z772⟩,Z1482,(R u44 (R u42 Z2234 42) 44),(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3373,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1001,(R Z4022 u107 107),Z1001,Z1001⟩,(R Z1613 u64 64),Z2464⟩,⟨⟨Z421,Z3596,Z421,Z421⟩,⟨Z1186,Z4104,Z1186,Z1186⟩,(R Z1846 u108 108),Z2681⟩,⟨⟨(R u6 Z644 6),Z3833,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1390,Z2011,Z2859⟩,⟨⟨(R u1 Z811 1),Z3943,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1502,Z2302,(R u122 Z3203 122)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3427,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1063 6),Z4042,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1638,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z490,Z3651,Z490,Z490⟩,⟨(R u57 Z1223 57),Z4136,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u117 Z1892 117),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨Z682,Z3879,Z682,Z682⟩,Z1409,Z2061,Z2898⟩,⟨⟨Z882,Z3961,Z882,Z882⟩,Z1530,Z2337,(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3309,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z929,Z3985,Z929,Z929⟩,Z1561,Z2383⟩,⟨⟨(R u71 Z302 71),Z3515,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1113 7),(R Z4067 u107 107),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1720,Z2626⟩,⟨⟨(R Z579 u108 108),Z3735,(R Z579 u108 108),(R Z579 u108 108)⟩,Z1322,(R u70 Z1946 70),(R Z2805 u114 114)⟩,⟨⟨(R u71 Z730 71),Z3908,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1453,(R u44 Z2177 44),(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3328,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z974,Z4009,Z974,Z974⟩,Z1581,Z2412⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3570,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1152 71),Z4088,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1797 u107 107),(R u50 Z2658 50)⟩,⟨⟨Z616,Z3787,Z616,Z616⟩,Z1378,(R u7 Z1978 7),Z2838⟩,⟨⟨Z781,Z3928,Z781,Z781⟩,Z1486,(R u44 (R u42 Z2238 42) 44),Z3158⟩⟩,⟨⟨⟨Z161,Z3380,Z161,Z161⟩,⟨Z1006,Z4028,Z1006,Z1006⟩,Z1621,Z2475⟩,⟨⟨Z433,Z3613,Z433,Z433⟩,⟨Z1191,Z4110,Z1191,Z1191⟩,(R Z1850 u108 108),Z2691⟩,⟨⟨(R u6 Z651 6),Z3840,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1394,Z2033,(R Z2881 u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3947,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1510,Z2317,(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3446,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u6 Z1073 6),Z4047,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1647 1),(R u50 Z2547 50)⟩,⟨⟨Z501,Z3670,Z501,Z501⟩,⟨(R u57 Z1231 57),Z4141,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u6 Z1909 6),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z694 7),Z3883,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1413,(R u57 (R u42 Z2074 42) 57),Z2904⟩,⟨⟨(R Z896 u114 114),Z3967,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1535,(R u42 Z2346 42),Z3293⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3313,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z937,Z3990,Z937,Z937⟩,Z1565,Z2390⟩,⟨⟨(R u71 Z310 71),Z3522,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1122 7),Z4073,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R (R Z1745 u106 106) u114 114),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z587,Z3756,Z587,Z587⟩,(R Z1345 u59 59),(R u70 Z1951 70),Z2813⟩,⟨⟨Z745,Z3912,Z745,Z745⟩,Z1462,(R u44 (R u42 Z2225 42) 44),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3337,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z979,Z4013,Z979,Z979⟩,Z1587,Z2424⟩,⟨⟨(R u1 Z379 1),Z3577,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1163,Z4093,Z1163,Z1163⟩,(R u44 Z1801 44),(R u50 Z2662 50)⟩,⟨⟨Z625,Z3823,Z625,Z625⟩,Z1382,(R u71 Z1994 71),(R u117 Z2843 117)⟩,⟨⟨Z792,Z3934,Z792,Z792⟩,Z1491,(R u44 Z2243 44),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨Z189,Z3386,Z189,Z189⟩,⟨(R u117 Z1039 117),Z4032,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1628,(R Z2482 u108 108)⟩,⟨⟨Z448,Z3617,Z448,Z448⟩,⟨Z1200,(R Z4124 u107 107),Z1200,Z1200⟩,(R (R Z1876 u5 5) u53 53),(R Z2695 u114 114)⟩,⟨⟨(R u70 Z667 70),Z3866,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1400,Z2043,(R Z2885 u64 64)⟩,⟨⟨(R u50 Z854 50),Z3951,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1514,(R (R Z2327 u105 105) u125 125),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3488,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1086 70),Z4051,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1659 1),(R u50 Z2560 50)⟩,⟨⟨(R Z522 u107 107),Z3691,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨Z1237,Z4146,Z1237,Z1237⟩,(R u6 Z1918 6),(R u50 Z2766 50)⟩,⟨⟨(R u7 Z701 7),Z3895,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1417,(R u57 Z2081 57),Z2908⟩,⟨⟨Z902,Z3973,Z902,Z902⟩,Z1539,Z2358,Z3297⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3317,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z947,(R Z3996 u107 107),Z947,Z947⟩,Z1570,Z2395⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3547,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1129 7),Z4077,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1763,Z2647⟩,⟨⟨Z599,Z3775,Z599,Z599⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1965 7),Z2824⟩,⟨⟨Z761,Z3916,Z761,Z761⟩,(R Z1478 u125 125),(R u44 Z2230 44),Z3096⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3352,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z996,Z4017,Z996,Z996⟩,(R Z1609 u64 64),Z2435⟩,⟨⟨(R u65 Z396 65),Z3585,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1176,Z4099,Z1176,Z1176⟩,Z1831,Z2667⟩,⟨⟨(R u6 Z635 6),Z3827,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1386,(R u71 Z2002 71),(R u117 Z2847 117)⟩,⟨⟨(R u1 Z804 1),Z3938,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1496,Z2289,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3410,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u117 Z1048 117),Z4036,(R u117 Z1048 117),(R u117 Z1048 117)⟩,Z1634,(R Z2486 u108 108)⟩,⟨⟨(R Z472 u106 106),Z3625,(R Z472 u106 106),(R Z472 u106 106)⟩,⟨Z1210,(R Z4130 u107 107),Z1210,Z1210⟩,(R u117 Z1884 117),(R u117 Z2729 117)⟩,⟨⟨(R u70 Z674 70),Z3875,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1405,Z2051,Z2890⟩,⟨⟨(R u50 Z863 50),Z3955,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1519,Z2332,Z3257⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3498,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1095 70),Z4057,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1679 65),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R u44 Z531 44),Z3712,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨Z1280,Z4157,Z1280,Z1280⟩,(R u6 Z1924 6),(R u50 Z2771 50)⟩,⟨⟨(R u71 Z714 71),Z3899,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1421,(R u42 Z2124 42),(R u57 Z2923 57)⟩,⟨⟨Z913,Z3977,Z913,Z913⟩,Z1544,Z2369,Z3301⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3306,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z925,Z3982,Z925,Z925⟩,Z1553,(R Z2380 u106 106)⟩,⟨⟨(R u7 Z297 7),Z3509,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1103 70),Z4063,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u50 Z1705 50),(R Z2616 u59 59)⟩,⟨⟨(R Z576 u108 108),Z3721,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R Z1295 u58 58),Z4166,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1940 70),(R u117 Z2788 117)⟩,⟨⟨(R u71 Z726 71),Z3905,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1450,(R u42 Z2135 42),(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z35,Z3324,Z35,Z35⟩,⟨Z956,Z4004,Z956,Z956⟩,Z1576,Z2404⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3566,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1146 71),Z4084,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1784,Z2652⟩,⟨⟨Z610,Z3783,Z610,Z610⟩,Z1375,(R u7 Z1974 7),(R u117 Z2835 117)⟩,⟨⟨Z775,Z3923,Z775,Z775⟩,Z1483,(R u44 (R u42 Z2235 42) 44),(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3375,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1002,Z4023,Z1002,Z1002⟩,Z1615,Z2465⟩,⟨⟨Z424,Z3598,Z424,Z424⟩,⟨Z1187,Z4105,Z1187,Z1187⟩,(R Z1847 u108 108),Z2682⟩,⟨⟨(R u6 Z647 6),Z3835,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1391,Z2017,Z2863⟩,⟨⟨(R u65 Z821 65),Z3944,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1505,Z2304,(R Z3208 u125 125)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3441,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1067 6),Z4044,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1639,(R u57 Z2502 57)⟩,⟨⟨Z493,Z3658,Z493,Z493⟩,⟨(R u57 Z1225 57),Z4137,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u117 Z1895 117),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨Z686,Z3880,Z686,Z686⟩,Z1410,(R u57 (R u42 Z2067 42) 57),Z2899⟩,⟨⟨Z892,Z3962,Z892,Z892⟩,Z1532,Z2339,(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3310,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z931,Z3986,Z931,Z931⟩,Z1562,Z2385⟩,⟨⟨(R u71 Z303 71),Z3517,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1116 7),Z4068,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1742 u114 114),Z2627⟩,⟨⟨Z580,Z3737,Z580,Z580⟩,Z1328,(R u70 Z1947 70),Z2806⟩,⟨⟨(R u71 Z732 71),Z3909,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1454,(R u44 Z2179 44),(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3331,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z975,Z4010,Z975,Z975⟩,Z1584,Z2416⟩,⟨⟨Z368,Z3572,Z368,Z368⟩,⟨(R u71 Z1153 71),Z4089,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1798 u107 107),(R u50 Z2659 50)⟩,⟨⟨Z618,Z3789,Z618,Z618⟩,Z1379,(R u71 Z1988 71),Z2839⟩,⟨⟨Z784,Z3931,Z784,Z784⟩,Z1487,(R u44 (R u42 Z2239 42) 44),Z3166⟩⟩,⟨⟨⟨Z163,Z3382,Z163,Z163⟩,⟨(R (R Z1027 u5 5) u53 53),Z4029,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1624,Z2476⟩,⟨⟨(R u42 Z437 42),Z3614,(R u42 Z437 42),(R u42 Z437 42)⟩,⟨Z1194,Z4111,Z1194,Z1194⟩,(R Z1851 u108 108),Z2692⟩,⟨⟨(R u6 Z653 6),Z3841,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1395,Z2034,Z2882⟩,⟨⟨Z845,Z3948,Z845,Z845⟩,Z1511,(R (R Z2323 u105 105) u125 125),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3469,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1074 6),Z4048,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1649 1),(R u50 Z2548 50)⟩,⟨⟨Z503,Z3677,Z503,Z503⟩,⟨(R u57 Z1232 57),Z4143,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u6 Z1912 6),Z2753⟩,⟨⟨(R u7 Z695 7),Z3884,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1414,(R u57 Z2076 57),Z2905⟩,⟨⟨(R Z897 u114 114),Z3968,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1536,(R u42 Z2348 42),Z3294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3314,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z939,Z3991,Z939,Z939⟩,Z1566,Z2392⟩,⟨⟨(R u71 Z311 71),Z3524,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1124 7),Z4074,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1746,(R Z2643 u113 113)⟩,⟨⟨Z590,Z3757,Z590,Z590⟩,(R Z1346 u59 59),Z1952,Z2814⟩,⟨⟨Z749,Z3913,Z749,Z749⟩,Z1468,(R u44 (R u42 Z2226 42) 44),(R u122 Z3089 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3339,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z984,Z4014,Z984,Z984⟩,Z1589,(R Z2430 u107 107)⟩,⟨⟨(R u1 Z385 1),Z3578,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1168,Z4094,Z1168,Z1168⟩,(R u44 Z1804 44),(R u50 Z2663 50)⟩,⟨⟨(R Z627 u69 69),Z3824,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1383,(R u71 Z1997 71),(R u117 Z2844 117)⟩,⟨⟨(R u1 Z795 1),Z3935,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1492,Z2276,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨Z190,Z3388,Z190,Z190⟩,⟨Z1041,Z4033,Z1041,Z1041⟩,Z1629,(R Z2483 u108 108)⟩,⟨⟨Z450,Z3619,Z450,Z450⟩,⟨Z1202,(R Z4126 u107 107),Z1202,Z1202⟩,(R (R Z1878 u5 5) u53 53),(R Z2696 u114 114)⟩,⟨⟨(R u70 Z668 70),Z3868,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1402,Z2045,Z2886⟩,⟨⟨Z856,Z3952,Z856,Z856⟩,Z1516,(R (R Z2328 u105 105) u125 125),(R Z3237 u59 59)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3489,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1089 70),(R Z4053 u107 107),(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1661,(R (R u50 Z2562 50) u58 58)⟩,⟨⟨(R Z525 u107 107),Z3696,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨Z1269,Z4154,Z1269,Z1269⟩,(R u6 Z1920 6),Z2767⟩,⟨⟨(R u7 Z703 7),Z3896,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1418,(R u57 Z2083 57),Z2909⟩,⟨⟨Z903,Z3974,Z903,Z903⟩,Z1540,Z2359,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3318,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z950,Z3997,Z950,Z950⟩,Z1571,Z2396⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3550,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1130 7),Z4078,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1768,(R u50 Z2648 50)⟩,⟨⟨(R Z601 u5 5),Z3776,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1371 u89 89) u123 123),(R u7 Z1967 7),(R Z2829 u53 53)⟩,⟨⟨Z766,(R Z3919 u107 107),Z766,Z766⟩,(R (R Z1479 u89 89) u125 125),(R u44 Z2231 44),(R (R Z3103 u108 108) u123 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3353,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z998,Z4018,Z998,Z998⟩,(R Z1610 u64 64),Z2437⟩,⟨⟨(R u65 Z399 65),Z3589,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1178,Z4100,Z1178,Z1178⟩,Z1832,Z2678⟩,⟨⟨(R u6 Z638 6),Z3828,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1387,(R u71 Z2003 71),Z2849⟩,⟨⟨(R u1 Z806 1),Z3939,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1497,Z2297,(R u122 Z3195 122)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3417,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z1051 u69 69),(R Z4038 u107 107),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1635,(R Z2487 u108 108)⟩,⟨⟨(R Z473 u106 106),Z3627,(R Z473 u106 106),(R Z473 u106 106)⟩,⟨Z1212,(R Z4131 u107 107),Z1212,Z1212⟩,(R u117 Z1886 117),(R u117 Z2730 117)⟩,⟨⟨(R u70 Z676 70),Z3876,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1406,Z2054,Z2892⟩,⟨⟨Z866,Z3956,Z866,Z866⟩,Z1522,(R u42 Z2334 42),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3500,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1097 70),Z4059,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R Z1687 u105 105) u113 113),(R (R u50 Z2567 50) u58 58)⟩,⟨⟨Z554,Z3713,Z554,Z554⟩,⟨(R Z1291 u58 58),Z4162,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1925 6),(R u117 Z2781 117)⟩,⟨⟨(R u71 Z717 71),Z3901,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1422,(R u42 Z2126 42),(R u57 Z2924 57)⟩,⟨⟨Z916,Z3978,Z916,Z916⟩,Z1547,Z2371,Z3302⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3307,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z926,Z3983,Z926,Z926⟩,Z1555,(R Z2381 u106 106)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3510,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1105,Z4064,Z1105,Z1105⟩,(R u50 (R u42 Z1707 42) 50),(R Z2618 u59 59)⟩,⟨⟨(R Z577 u108 108),Z3722,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u122 Z1315 122),Z4167,(R u122 Z1315 122),(R u122 Z1315 122)⟩,(R u70 Z1941 70),Z2793⟩,⟨⟨(R u71 Z727 71),Z3906,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1451,(R (R u42 Z2142 42) u58 58),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3325,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z972,Z4007,Z972,Z972⟩,Z1578,Z2410⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3568,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1148 71),Z4086,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1794 u107 107),Z2653⟩,⟨⟨Z612,Z3784,Z612,Z612⟩,Z1376,(R u7 Z1976 7),(R u117 Z2836 117)⟩,⟨⟨Z777,Z3924,Z777,Z777⟩,Z1484,(R u44 (R u42 Z2236 42) 44),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3376,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1003,Z4024,Z1003,Z1003⟩,Z1619,Z2469⟩,⟨⟨(R u42 Z428 42),Z3603,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨Z1189,Z4107,Z1189,Z1189⟩,Z1848,Z2683⟩,⟨⟨(R u6 Z648 6),Z3837,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1392,Z2023,Z2866⟩,⟨⟨(R u65 Z824 65),Z3945,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1508,Z2306,Z3211⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3443,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1069 6),Z4045,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1640,(R u57 Z2503 57)⟩,⟨⟨Z495,Z3661,Z495,Z495⟩,⟨(R u57 Z1226 57),Z4138,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1900 u69 69),(R (R u117 Z2750 117) u125 125)⟩,⟨⟨(R u7 Z688 7),Z3881,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1411,(R u57 (R u42 Z2070 42) 57),Z2901⟩,⟨⟨(R Z894 u114 114),Z3963,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1533,(R u42 Z2341 42),Z3291⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3311,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z933,Z3987,Z933,Z933⟩,Z1563,Z2386⟩,⟨⟨(R u71 Z308 71),Z3519,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1118 7),Z4069,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1743 u106 106) u114 114),Z2639⟩,⟨⟨Z584,Z3739,Z584,Z584⟩,Z1339,(R u70 Z1949 70),Z2811⟩,⟨⟨Z735,Z3910,Z735,Z735⟩,Z1456,(R Z2196 u59 59),(R u122 (R (R Z2998 u106 106) u114 114) 122)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3333,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z976,Z4011,Z976,Z976⟩,Z1585,Z2418⟩,⟨⟨(R u1 Z370 1),Z3574,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1155 71),Z4090,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1799,(R u50 Z2660 50)⟩,⟨⟨Z619,Z3791,Z619,Z619⟩,Z1380,(R u71 Z1991 71),Z2840⟩,⟨⟨Z786,Z3932,Z786,Z786⟩,Z1488,(R u44 Z2240 44),Z3168⟩⟩,⟨⟨⟨Z187,Z3384,Z187,Z187⟩,⟨(R u117 Z1034 117),Z4030,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1626,Z2477⟩,⟨⟨(R u42 Z440 42),Z3615,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨Z1196,Z4112,Z1196,Z1196⟩,Z1852,Z2693⟩,⟨⟨(R u70 Z661 70),Z3854,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1396,Z2039,(R Z2883 u64 64)⟩,⟨⟨Z847,Z3949,Z847,Z847⟩,Z1512,(R (R Z2325 u105 105) u125 125),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3470,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1076 6),Z4049,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1653 1),(R u50 Z2551 50)⟩,⟨⟨Z506,Z3689,Z506,Z506⟩,⟨(R u57 Z1234 57),Z4144,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1914 6),(R u50 Z2764 50)⟩,⟨⟨(R u7 Z697 7),Z3885,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1415,(R u57 Z2078 57),Z2906⟩,⟨⟨Z898,Z3971,Z898,Z898⟩,Z1537,Z2353,Z3295⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3315,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z942,Z3992,Z942,Z942⟩,Z1567,Z2393⟩,⟨⟨(R u71 Z312 71),Z3545,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1126 7),Z4075,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1754,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z592,Z3762,Z592,Z592⟩,(R Z1348 u59 59),Z1958,Z2815⟩,⟨⟨Z758,Z3914,Z758,Z758⟩,(R (R Z1476 u89 89) u125 125),(R u44 (R u42 Z2227 42) 44),(R u122 Z3091 122)⟩⟩,⟨⟨⟨Z88,Z3341,Z88,Z88⟩,⟨Z986,Z4015,Z986,Z986⟩,Z1592,(R Z2433 u107 107)⟩,⟨⟨(R u1 Z386 1),Z3579,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1170,Z4096,Z1170,Z1170⟩,(R u44 Z1810 44),Z2665⟩,⟨⟨(R Z628 u69 69),Z3825,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1384,(R u71 Z1999 71),(R u117 Z2845 117)⟩,⟨⟨(R u1 Z798 1),Z3936,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1493,Z2280,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3390,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u117 Z1043 117),Z4034,(R u117 Z1043 117),(R u117 Z1043 117)⟩,Z1630,(R Z2484 u108 108)⟩,⟨⟨Z459,Z3620,Z459,Z459⟩,⟨Z1204,(R Z4128 u107 107),Z1204,Z1204⟩,Z1880,(R Z2697 u114 114)⟩,⟨⟨(R u70 Z670 70),Z3873,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1403,Z2048,Z2887⟩,⟨⟨(R u50 Z858 50),Z3953,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1517,Z2329,Z3246⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3491,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1091 70),Z4054,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1670 65),(R (R u50 Z2563 50) u58 58)⟩,⟨⟨(R Z526 u107 107),Z3708,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1274,Z4155,Z1274,Z1274⟩,(R u6 Z1921 6),Z2768⟩,⟨⟨(R u7 Z704 7),Z3897,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1419,(R u44 (R u42 Z2119 42) 44),Z2910⟩,⟨⟨Z905,Z3975,Z905,Z905⟩,Z1541,Z2363,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3319,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z951,Z3999,Z951,Z951⟩,Z1572,Z2398⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3557,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1139 71),(R Z4080 u107 107),(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1773,(R u50 Z2649 50)⟩,⟨⟨(R Z602 u5 5),Z3778,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1968 7),(R Z2832 u53 53)⟩,⟨⟨Z769,(R Z3920 u107 107),Z769,Z769⟩,(R (R Z1480 u89 89) u125 125),(R u44 Z2232 44),(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3357,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z999,Z4019,Z999,Z999⟩,(R Z1611 u64 64),(R u44 Z2440 44)⟩,⟨⟨(R u65 Z405 65),Z3591,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1181,Z4101,Z1181,Z1181⟩,Z1837,Z2679⟩,⟨⟨(R u6 Z641 6),Z3829,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1388,(R u71 Z2004 71),Z2850⟩,⟨⟨(R u1 Z808 1),Z3941,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1499,Z2299,(R u122 Z3196 122)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3424,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1057,Z4039,Z1057,Z1057⟩,Z1636,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z474,Z3644,Z474,Z474⟩,⟨Z1213,Z4132,Z1213,Z1213⟩,Z1889,(R u117 Z2736 117)⟩,⟨⟨(R u70 Z677 70),Z3877,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1407,Z2059,Z2896⟩,⟨⟨Z872,(R Z3959 u107 107),Z872,Z872⟩,Z1523,(R u42 Z2335 42),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3501,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u70 Z1099 70),Z4060,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1693,Z2594⟩,⟨⟨Z570,Z3716,Z570,Z570⟩,⟨(R Z1292 u58 58),Z4163,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1926,(R u117 Z2782 117)⟩,⟨⟨(R u71 Z720 71),Z3902,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1427,(R u44 (R u42 Z2128 42) 44),(R u57 Z2925 57)⟩,⟨⟨Z919,Z3979,Z919,Z919⟩,Z1549,(R Z2376 u106 106),Z3303⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3308,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z928,Z3984,Z928,Z928⟩,Z1558,Z2382⟩,⟨⟨(R u71 Z301 71),Z3512,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1110,Z4065,Z1110,Z1110⟩,(R u50 (R u42 Z1710 42) 50),(R Z2619 u59 59)⟩,⟨⟨(R Z578 u108 108),Z3733,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1316 u89 89),(R u70 Z1944 70),Z2794⟩,⟨⟨(R u71 Z729 71),Z3907,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1452,(R u44 Z2175 44),(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3327,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z973,Z4008,Z973,Z973⟩,Z1579,Z2411⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3569,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1150 71),Z4087,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1796 u107 107),Z2654⟩,⟨⟨Z613,Z3786,Z613,Z613⟩,Z1377,(R u7 Z1977 7),Z2837⟩,⟨⟨Z778,Z3927,Z778,Z778⟩,Z1485,(R u44 (R u42 Z2237 42) 44),(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z141,Z3378,Z141,Z141⟩,⟨Z1004,Z4026,Z1004,Z1004⟩,Z1620,Z2470⟩,⟨⟨(R u42 Z431 42),Z3610,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨Z1190,Z4109,Z1190,Z1190⟩,(R Z1849 u108 108),Z2690⟩,⟨⟨(R u6 Z650 6),Z3839,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1393,Z2028,(R Z2880 u64 64)⟩,⟨⟨(R u65 Z830 65),Z3946,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1509,Z2311,Z3231⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3445,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u6 Z1071 6),Z4046,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1644 1),(R u50 Z2545 50)⟩,⟨⟨Z496,Z3663,Z496,Z496⟩,⟨(R u57 Z1229 57),Z4139,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1905,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨(R u7 Z691 7),Z3882,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1412,(R u57 (R u42 Z2072 42) 57),Z2902⟩,⟨⟨(R Z895 u114 114),Z3964,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1534,Z2345,Z3292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3312,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,Z3989,Z935,Z935⟩,Z1564,Z2388⟩,⟨⟨(R u71 Z309 71),Z3521,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1120 7),Z4071,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1744 u106 106) u114 114),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z586,Z3749,Z586,Z586⟩,(R Z1344 u59 59),(R u70 Z1950 70),Z2812⟩,⟨⟨Z739,Z3911,Z739,Z739⟩,Z1457,(R u44 (R u42 Z2224 42) 44),Z3052⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3335,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z977,Z4012,Z977,Z977⟩,Z1586,Z2422⟩,⟨⟨(R u1 Z373 1),Z3575,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1156 71),(R Z4092 u107 107),(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1800,(R u50 Z2661 50)⟩,⟨⟨Z622,Z3792,Z622,Z622⟩,Z1381,(R u71 Z1993 71),Z2841⟩,⟨⟨Z787,Z3933,Z787,Z787⟩,Z1490,(R u44 Z2242 44),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨Z188,Z3385,Z188,Z188⟩,⟨(R u117 Z1037 117),Z4031,(R u117 Z1037 117),(R u117 Z1037 117)⟩,Z1627,Z2481⟩,⟨⟨Z442,Z3616,Z442,Z442⟩,⟨Z1198,(R Z4123 u107 107),Z1198,Z1198⟩,(R (R Z1875 u5 5) u53 53),(R Z2694 u114 114)⟩,⟨⟨(R u70 Z664 70),Z3861,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1399,Z2042,(R Z2884 u64 64)⟩,⟨⟨(R u50 Z849 50),Z3950,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1513,(R Z2326 u125 125),(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3472,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1077 6),Z4050,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1655 1),(R u50 Z2554 50)⟩,⟨⟨Z512,Z3690,Z512,Z512⟩,⟨(R u57 Z1235 57),Z4145,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u6 Z1915 6),(R u50 Z2765 50)⟩,⟨⟨(R u7 Z700 7),Z3886,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1416,(R u57 Z2080 57),Z2907⟩,⟨⟨Z900,Z3972,Z900,Z900⟩,Z1538,Z2357,Z3296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3316,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z945,(R Z3995 u107 107),Z945,Z945⟩,Z1569,Z2394⟩,⟨⟨(R u71 Z313 71),Z3546,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1127 7),Z4076,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1760,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z596,Z3763,Z596,Z596⟩,Z1365,(R u7 Z1962 7),Z2823⟩,⟨⟨Z760,Z3915,Z760,Z760⟩,(R (R Z1477 u89 89) u125 125),(R u44 Z2229 44),(R u122 Z3093 122)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3351,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z994,Z4016,Z994,Z994⟩,Z1608,(R Z2434 u107 107)⟩,⟨⟨Z391,Z3581,Z391,Z391⟩,⟨Z1172,Z4098,Z1172,Z1172⟩,Z1822,Z2666⟩,⟨⟨Z633,Z3826,Z633,Z633⟩,Z1385,(R u71 Z2000 71),(R u117 Z2846 117)⟩,⟨⟨(R u1 Z802 1),Z3937,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1494,Z2283,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3401,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u117 Z1045 117),Z4035,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1633,Z2485⟩,⟨⟨(R Z469 u106 106),Z3623,(R Z469 u106 106),(R Z469 u106 106)⟩,⟨Z1207,(R Z4129 u107 107),Z1207,Z1207⟩,(R u117 Z1881 117),(R Z2699 u114 114)⟩,⟨⟨(R u70 Z673 70),Z3874,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1404,Z2049,Z2888⟩,⟨⟨(R u50 Z860 50),Z3954,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1518,(R u42 Z2330 42),Z3247⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3495,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1093 70),Z4055,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1673 65),(R (R u50 Z2565 50) u58 58)⟩,⟨⟨Z527,Z3710,Z527,Z527⟩,⟨Z1277,Z4156,Z1277,Z1277⟩,(R u6 Z1923 6),(R u50 Z2770 50)⟩,⟨⟨(R u7 Z706 7),Z3898,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1420,(R u44 (R u42 Z2121 42) 44),Z2911⟩,⟨⟨Z907,Z3976,Z907,Z907⟩,Z1543,Z2365,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3320,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z952,Z4000,Z952,Z952⟩,Z1573,Z2399⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3563,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1142 71),Z4081,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1775,(R u50 Z2650 50)⟩,⟨⟨(R Z604 u5 5),Z3780,(R Z604 u5 5),(R Z604 u5 5)⟩,(R Z1373 u123 123),(R u7 Z1971 7),(R u117 Z2833 117)⟩,⟨⟨Z771,Z3921,Z771,Z771⟩,Z1481,(R u44 Z2233 44),(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3372,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1000,Z4020,Z1000,Z1000⟩,(R Z1612 u64 64),(R Z2459 u64 64)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3593,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨Z1184,(R Z4103 u107 107),Z1184,Z1184⟩,Z1841,Z2680⟩,⟨⟨(R u6 Z642 6),Z3830,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1389,Z2005,Z2857⟩,⟨⟨(R u1 Z809 1),Z3942,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1500,Z2301,(R u122 Z3201 122)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3425,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1060 6),Z4040,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1637,(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨Z484,Z3645,Z484,Z484⟩,⟨(R u57 Z1220 57),Z4134,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u117 Z1890 117),(R u117 Z2742 117)⟩,⟨⟨(R u70 Z679 70),Z3878,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1408,Z2060,Z2897⟩,⟨⟨Z873,(R Z3960 u107 107),Z873,Z873⟩,Z1529,(R u42 Z2336 42),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3505,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1100 70),Z4061,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u50 Z1696 50),Z2607⟩,⟨⟨Z574,Z3718,Z574,Z574⟩,⟨(R Z1293 u58 58),Z4164,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u70 Z1935 70),(R u117 Z2783 117)⟩,⟨⟨(R u71 Z721 71),Z3903,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1428,(R u44 (R u42 Z2130 42) 44),(R u57 Z2926 57)⟩,⟨⟨Z921,Z3980,Z921,Z921⟩,Z1550,(R Z2377 u106 106),Z3304⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2469668 ok2469668)
