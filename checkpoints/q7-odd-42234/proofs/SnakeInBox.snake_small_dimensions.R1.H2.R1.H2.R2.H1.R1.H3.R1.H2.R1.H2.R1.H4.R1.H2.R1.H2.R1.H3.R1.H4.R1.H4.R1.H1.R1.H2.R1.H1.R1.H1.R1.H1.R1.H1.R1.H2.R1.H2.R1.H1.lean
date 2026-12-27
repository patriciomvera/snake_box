import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2438781 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1153060608667254972) (lf 286739) (lf 286739)) (node (lf 129204227498147) (lf 116560312827956) (lf 129204227498147) (lf 129204227498147)) (lf 1044953874766020804) (lf 8265145767599913156766)) (node (node (lf 117110136316053) (lf 3162383) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959840787) (lf 138553766936676) (lf 3959840787) (lf 3959840787)) (lf 16040730831) (lf 125909316706469)) (node (node (lf 4093878299) (lf 3162439) (lf 4093878299) (lf 4093878299)) (lf 855787295844221098) (lf 1540282755446259734) (lf 131407411962059)) (node (node (lf 15235080355) (lf 3162479) (lf 15235080355) (lf 15235080355)) (lf 1153025970560958624) (lf 68725987057741) (lf 16040960209))) (node (node (node (lf 1679517) (lf 1153061708850118846) (lf 1679517) (lf 1679517)) (node (lf 4094009381) (lf 1884262) (lf 4094009381) (lf 4094009381)) (lf 129206509478091) (lf 123710025113761)) (node (node (lf 117657945956498) (lf 3162395) (lf 117657945956498) (lf 117657945956498)) (lf 11363464596172608667668) (lf 1712333) (lf 13208364209366475784230)) (node (node (lf 14832607389) (lf 3375445) (lf 14832607389) (lf 14832607389)) (lf 12685107373) (lf 123709622509721) (lf 13429788191944845590572)) (node (node (lf 125906229436579) (lf 3473785) (lf 125906229436579) (lf 125906229436579)) (lf 14161600707) (lf 123709890928845) (lf 1153052362330144976))) (node (node (node (lf 3422740499) (lf 2105599) (lf 3422740499) (lf 3422740499)) (node (lf 4228243499) (lf 119860995244116) (lf 4228243499) (lf 4228243499)) (lf 7315497035) (lf 7181492323)) (node (node (lf 101715631349909) (lf 3162411) (lf 101715631349909) (lf 101715631349909)) (lf 1405189058262794264) (lf 14295916691) (lf 1621361843598311524)) (node (node (lf 10671579287) (lf 3277149) (lf 10671579287) (lf 10671579287)) (lf 1564735) (lf 52233044189211) (lf 139104127590605)) (node (node (lf 127004935774371) (lf 3473791) (lf 127004935774371) (lf 127004935774371)) (lf 125908377182403) (lf 53332690034719) (lf 135255098540210))) (node (node (node (lf 46731190509587) (lf 3260675) (lf 46731190509587) (lf 46731190509587)) (node (lf 26941189365801) (lf 123159932829786) (lf 26941189365801) (lf 26941189365801)) (lf 15906611405) (lf 1876069)) (node (node (lf 87421711769747) (lf 3440955) (lf 87421711769747) (lf 87421711769747)) (lf 33539064487963) (lf 119311307530389) (lf 2040041)) (node (node (lf 10805813401) (lf 3424613) (lf 10805813401) (lf 10805813401)) (lf 17248542909) (lf 999920078253801626) (lf 16040943791)) (node (node (lf 128105521160359) (lf 139648178307096) (lf 128105521160359) (lf 128105521160359)) (lf 15503909063) (lf 123710025195727) (lf 136905775325369)))) (node (node (node (node (lf 1335443) (lf 69826438225983) (lf 1335443) (lf 1335443)) (node (lf 129205167055019) (lf 125356405981236) (lf 129205167055019) (lf 129205167055019)) (lf 1044953874766020744) (lf 9371950412022486253726)) (node (node (lf 954862087519248530) (lf 3293455) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12550824099) (lf 138553901154406) (lf 12550824099) (lf 12550824099)) (lf 14966972615) (lf 1062977070778040516)) (node (node (lf 4093878293) (lf 3162443) (lf 4093878293) (lf 4093878293)) (lf 855786745484361882) (lf 122609976533143) (lf 1071986469458690218)) (node (node (lf 1351717) (lf 3482023) (lf 1351717) (lf 1351717)) (lf 5033730115) (lf 105180088500219139439820828) (lf 16040927409))) (node (node (node (lf 647199) (lf 2105473) (lf 647199) (lf 647199)) (node (lf 11879686315) (lf 2080894) (lf 11879686315) (lf 11879686315)) (lf 120410416439491) (lf 123709890896033)) (node (node (lf 18143619768341) (lf 3178785) (lf 18143619768341) (lf 18143619768341)) (lf 101716973625493) (lf 5839167571) (lf 135805189808295)) (node (node (lf 2214846487) (lf 3490133) (lf 2214846487) (lf 2214846487)) (lf 103916399665309) (lf 15101272277) (lf 15906726093)) (node (node (lf 125906229502117) (lf 3219847) (lf 125906229502117) (lf 125906229502117)) (lf 46734412128323) (lf 139103322218653) (lf 1153052362061512880))) (node (node (node (lf 10134659219) (lf 17249050849) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 128657088397396) (lf 7449600047) (lf 7449600047)) (lf 7315497029) (lf 7181459491)) (node (node (lf 6789122479188201341064) (lf 3178801) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 101716973658265) (lf 14698569923) (lf 128108608659625)) (node (node (lf 14966579351) (lf 3342687) (lf 14966579351) (lf 14966579351)) (lf 1432213954964602910) (lf 12765570287955625000986) (lf 69826438324327)) (node (node (lf 126455112851618) (lf 98966247473176) (lf 126455112851618) (lf 126455112851618)) (lf 125908377247941) (lf 69825498701903) (lf 17114783975))) (node (node (node (lf 46732801155093) (lf 3449251) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702697) (lf 136354072559706) (lf 11879702697) (lf 11879702697)) (lf 5436465223) (lf 59930162520101)) (node (node (lf 120407060603027) (lf 3277117) (lf 120407060603027) (lf 120407060603027)) (lf 11584834534455804051498) (lf 121510330671253) (lf 1925227)) (node (node (lf 2617548835) (lf 3408231) (lf 2617548835) (lf 2617548835)) (lf 12819243169) (lf 53332555817045) (lf 17114718415)) (node (node (lf 8560118009301034123400) (lf 116559507521576) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 1035945575865442498) (lf 140202833862871) (lf 1121531562716496056)))) (node (node (node (node (lf 1122313) (lf 1720444884026638398) (lf 1122313) (lf 1122313)) (node (lf 1053944579064430763) (lf 138550545711156) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 58829979623499) (lf 12987084341976450695200)) (node (node (lf 47830836387863) (lf 3227925) (lf 47830836387863) (lf 47830836387863)) (node (lf 33538661834773) (lf 139653681234026) (lf 33538661834773) (lf 33538661834773)) (lf 1712209) (lf 1062977070777794724)) (node (node (lf 10537361557) (lf 3293515) (lf 10537361557) (lf 10537361557)) (lf 68723570860085) (lf 9076770979996205891734) (lf 1941613)) (node (node (lf 29140078370853) (lf 3473779) (lf 29140078370853) (lf 29140078370853)) (lf 6644359235) (lf 123709890977997) (lf 15906709713))) (node (node (node (lf 1695919) (lf 70926889590881) (lf 1695919) (lf 1695919)) (node (lf 12685025453) (lf 123157785346106) (lf 12685025453) (lf 12685025453)) (lf 981897982156300482) (lf 9445746397716005126304)) (node (node (lf 10330320810210796666888) (lf 3326241) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 828761849185206420) (lf 6107619411) (lf 9076843046387410583718)) (node (node (lf 4228112411) (lf 3424599) (lf 4228112411) (lf 4228112411)) (lf 12685058221) (lf 14564368537) (lf 130307900350637)) (node (node (lf 1026919682631049378) (lf 3441021) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1459212463857246274) (lf 8265136760400524181660) (lf 679987))) (node (node (node (lf 12013723795) (lf 2105593) (lf 12013723795) (lf 12013723795)) (node (lf 16040468655) (lf 119861129461846) (lf 16040468655) (lf 16040468655)) (lf 13758980293) (lf 15369789635)) (node (node (lf 7969822190145161576584) (lf 3391797) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16711622825) (lf 51132995625029) (lf 16712016103)) (node (node (lf 53328528793625) (lf 3490145) (lf 53328528793625) (lf 53328528793625)) (lf 17114325167) (lf 122610379350219) (lf 69826438324271)) (node (node (lf 22542605918217) (lf 117657945423896) (lf 22542605918217) (lf 22542605918217)) (lf 56630687948871) (lf 52232909938719) (lf 2039929))) (node (node (node (lf 86321931657363) (lf 3383707) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686313) (lf 126458870415456) (lf 11879686313) (lf 11879686313)) (lf 6375989323) (lf 59930162274341)) (node (node (lf 120409073901723) (lf 3350935) (lf 120409073901723) (lf 120409073901723)) (lf 105016045559979) (lf 972894631594852500) (lf 59930565173291)) (node (node (lf 6644129827) (lf 3359083) (lf 6644129827) (lf 6644129827)) (lf 12685025441) (lf 51133398294605) (lf 131407411994799)) (node (node (lf 58827831894059) (lf 125355600674856) (lf 58827831894059) (lf 58827831894059)) (lf 14564335815) (lf 122610245099727) (lf 1711438235534458972)))) (node (node (node (node (lf 11275534473) (lf 140204310388959) (lf 11275534473) (lf 11275534473)) (node (lf 3020251173) (lf 1753174) (lf 3020251173) (lf 3020251173)) (lf 12175328513094859710530) (lf 123710025212113)) (node (node (lf 118207768879251) (lf 3227927) (lf 118207768879251) (lf 118207768879251)) (lf 11363464596172608782372) (lf 14027448525) (lf 61029808365607)) (node (node (lf 12684894365) (lf 3211601) (lf 12684894365) (lf 12684894365)) (lf 68723570810909) (lf 14564384981) (lf 68726792478797)) (node (node (lf 10773348923201055662114) (lf 3375481) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 13624713411) (lf 139103053766869) (lf 15906513073))) (node (node (node (lf 1812111379) (lf 17249067257) (lf 1812111379) (lf 1812111379)) (node (lf 15906349229) (lf 136351925076026) (lf 15906349229) (lf 15906349229)) (lf 1679437) (lf 6913040483)) (node (node (lf 88520954929301) (lf 3211559) (lf 88520954929301) (lf 88520954929301)) (lf 31339638497305) (lf 6107586579) (lf 66527500755045)) (node (node (lf 10805829787) (lf 3440987) (lf 10805829787) (lf 10805829787)) (lf 16980091037) (lf 136904298930329) (lf 15906676941)) (node (node (lf 56628003282983) (lf 3359103) (lf 56628003282983) (lf 56628003282983)) (lf 14295802051) (lf 9298167940976408625308) (lf 2023603))) (node (node (node (lf 7748434236364146507923) (lf 3187075) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226791) (lf 128657222615126) (lf 12819226791) (lf 12819226791)) (lf 14832771277) (lf 15504007331)) (node (node (lf 50031738740763) (lf 3522869) (lf 50031738740763) (lf 50031738740763)) (lf 1531963) (lf 1531274456545771588) (lf 15638241449)) (node (node (lf 10805829789) (lf 3260771) (lf 10805829789) (lf 10805829789)) (lf 1144019321196232862) (lf 122610245001371) (lf 13503584176538449985582)) (node (node (lf 89464347826477860678565896) (lf 126454038577176) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 14430036163) (lf 69825364418591) (lf 206716307046456))) (node (node (node (lf 117108525670547) (lf 3244301) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959857203) (lf 139653010145376) (lf 3959857203) (lf 3959857203)) (lf 7449862223) (lf 13134568224772871192612)) (node (node (lf 981886983952629915) (lf 3195205) (lf 981886983952629915) (lf 981886983952629915)) (lf 105015911276715) (lf 52232641470535) (lf 13355929156955920744490)) (node (node (lf 12013838499) (lf 3195245) (lf 12013838499) (lf 12013838499)) (lf 855787295642878112) (lf 68725718605853) (lf 140203773452463)) (node (node (lf 96218878664867) (lf 138549740404776) (lf 96218878664867) (lf 96218878664867)) (lf 15638077637) (lf 140202699612319) (lf 139104127525053))))) (node (node (node (node (node (lf 548883) (lf 139104060407996) (lf 548883) (lf 548883)) (node (lf 129205167038635) (lf 117659824472116) (lf 129205167038635) (lf 129205167038635)) (lf 972891882010476680) (lf 9371954918371161194654)) (node (node (lf 117110136348821) (lf 3211535) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550840499) (lf 139653278580836) (lf 12550840499) (lf 12550840499)) (lf 13893198023) (lf 130307766132933)) (node (node (lf 6241361947) (lf 3211591) (lf 6241361947) (lf 6241361947)) (lf 855787295844221082) (lf 12617996332616565440534) (lf 131407411765419)) (node (node (lf 12013887651) (lf 3285391) (lf 12013887651) (lf 12013887651)) (lf 1153024871049330848) (lf 68725987057693) (lf 16040960177))) (node (node (node (lf 1679533) (lf 1153061708849987774) (lf 1679533) (lf 1679533)) (node (lf 7315234853) (lf 1917034) (lf 7315234853) (lf 7315234853)) (lf 120410282221763) (lf 141302345490593)) (node (node (lf 117658348617879) (lf 3195163) (lf 117658348617879) (lf 117658348617879)) (lf 103915996995733) (lf 15101206733) (lf 131407277777063)) (node (node (lf 8117414157133615939732) (lf 3391829) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12685107357) (lf 16711885015) (lf 13429720636300764741676)) (node (node (lf 99517413531813) (lf 3506553) (lf 99517413531813) (lf 99517413531813)) (lf 15235342531) (lf 139103322218709) (lf 1153052362330144944))) (node (node (node (lf 5570224147) (lf 17249067233) (lf 5570224147) (lf 5570224147)) (node (lf 7449468971) (lf 123159530176596) (lf 7449468971) (lf 7449468971)) (lf 5436448837) (lf 6913024067)) (node (node (lf 119307817394325) (lf 3195179) (lf 119307817394325) (lf 119307817394325)) (lf 12416622761) (lf 14698602707) (lf 15638257893)) (node (node (lf 12819095707) (lf 3293533) (lf 12819095707) (lf 12819095707)) (lf 69823216705583) (lf 51133398278171) (lf 139104127590573)) (node (node (lf 127005338443943) (lf 3506559) (lf 127005338443943) (lf 127005338443943)) (lf 14295867589) (lf 53332690001999) (lf 17114800375))) (node (node (node (lf 46732801122323) (lf 3326211) (lf 46732801122323) (lf 46732801122323)) (node (lf 167129056133164) (lf 125358956118106) (lf 167129056133164) (lf 167129056133164)) (lf 8707854109071898132676) (lf 59930430972003)) (node (node (lf 102815008792731) (lf 3506491) (lf 102815008792731) (lf 102815008792731)) (lf 34638576115755) (lf 117112149942421) (lf 16712016041)) (node (node (lf 15100813469) (lf 3457381) (lf 15100813469) (lf 15100813469)) (lf 12819308721) (lf 990912328639266970) (lf 17114718439)) (node (node (lf 6789194545579406164104) (lf 98967321215016) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 127007486173379) (lf 140202833862875) (lf 1153058410315186392)))) (node (node (node (node (lf 1597587) (lf 1720445434923434078) (lf 1597587) (lf 1597587)) (node (lf 129205167022243) (lf 126455917625396) (lf 129205167022243) (lf 129205167022243)) (lf 1044953874766004360) (lf 1843297)) (node (node (lf 954862087519273109) (lf 3326223) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 12550824083) (lf 139653412798566) (lf 12550824083) (lf 12550824083)) (lf 16040714439) (lf 1062977070778040484)) (node (node (lf 6241361941) (lf 3195211) (lf 6241361941) (lf 6241361941)) (lf 1548349) (lf 9076798002144061571270) (lf 1071986469458493610)) (node (node (lf 29139809902627) (lf 3359091) (lf 29139809902627) (lf 29139809902627)) (lf 6644342851) (lf 105181121531399715726983196) (lf 17248936145))) (node (node (node (lf 148439304618014) (lf 70927023841401) (lf 148439304618014) (lf 148439304618014)) (node (lf 11611234469) (lf 116560715481146) (lf 11611234469) (lf 11611234469)) (lf 129206509461699) (lf 9445746397716005191888)) (node (node (lf 18143619768329) (lf 3211553) (lf 18143619768329) (lf 18143619768329)) (lf 103915996881045) (lf 6107603027) (lf 9076870068535266394310)) (node (node (lf 4228128799) (lf 3539285) (lf 4228128799) (lf 4228128799)) (lf 139100906021045) (lf 136904298930389) (lf 15906726061)) (node (node (lf 810742502202319010) (lf 3375485) (lf 810742502202319010) (lf 810742502202319010)) (lf 55530505150531) (lf 139103053717709) (lf 1153051262549885104))) (node (node (node (lf 10403094675) (lf 2105597) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 136353669906516) (lf 11879702699) (lf 11879702699)) (lf 7315628109) (lf 106993846205060452603936802)) (node (node (lf 7969714099905612644488) (lf 3211569) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614280873) (lf 14698569875) (lf 16712016103)) (node (node (lf 14966841503) (lf 3375457) (lf 14966841503) (lf 14966841503)) (lf 12819325103) (lf 12765570287955624935450) (lf 61030076833871)) (node (node (lf 126455515512999) (lf 1245208) (lf 126455515512999) (lf 126455515512999)) (lf 1026937276964839618) (lf 69825498701855) (lf 17114783959))) (node (node (node (lf 46732801187861) (lf 3482023) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702697) (lf 138553095848026) (lf 11879702697) (lf 11879702697)) (lf 6376005711) (lf 55531981545509)) (node (node (lf 120409073885339) (lf 3162431) (lf 120409073885339) (lf 120409073885339)) (lf 11584834534455804051482) (lf 990910679573217476) (lf 61030211084387)) (node (node (lf 2885984291) (lf 3424615) (lf 2885984291) (lf 2885984291)) (lf 17248542881) (lf 53332555817037) (lf 17114718383)) (node (node (lf 8560118009301034107016) (lf 117659019165736) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14027382981) (lf 123710025162911) (lf 1153058409375531192)))) (node (node (node (node (lf 17716936713) (lf 141304358953183) (lf 17716936713) (lf 17716936713)) (node (lf 1053944578930204834) (lf 139650057355316) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 58829979639883) (lf 106390194929471084095471648)) (node (node (lf 1252017190694215698) (lf 3277077) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 29140480991253) (lf 138555109113976) (lf 29140480991253) (lf 29140480991253)) (lf 184723389923404) (lf 1892455)) (node (node (lf 12684861595) (lf 3342667) (lf 12684861595) (lf 12684861595)) (lf 68723570860077) (lf 9076798002144061472918) (lf 68726792478821)) (node (node (lf 55528357437477) (lf 3506547) (lf 55528357437477) (lf 55528357437477)) (lf 6644392003) (lf 139103322218715) (lf 15906709681))) (node (node (node (lf 13825851550) (lf 141304359002361) (lf 13825851550) (lf 13825851550)) (node (lf 15906250925) (lf 125356808634426) (lf 15906250925) (lf 15906250925)) (lf 1053955576194228418) (lf 9445746397715736690848)) (node (node (lf 10330428900450345598996) (lf 3359011) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 846776247694688404) (lf 5839151171) (lf 9076870068535266164902)) (node (node (lf 6375596059) (lf 3490135) (lf 6375596059) (lf 6375596059)) (lf 12685058205) (lf 136903762026649) (lf 139104127639757)) (node (node (lf 1026919682631073957) (lf 3473789) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1459221259950268482) (lf 9298167940976811344028) (lf 203416228479026))) (node (node (node (lf 14161207443) (lf 17249018081) (lf 14161207443) (lf 14161207443)) (node (lf 11745452199) (lf 123159664394326) (lf 11745452199) (lf 11745452199)) (lf 14832738507) (lf 15369789603)) (node (node (lf 7969822190145161560200) (lf 3424565) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16711622809) (lf 51132995624981) (lf 15638257833)) (node (node (lf 53328528777241) (lf 3514795) (lf 53328528777241) (lf 53328528777241)) (lf 17114325151) (lf 122610379350171) (lf 69826438291535)) (node (node (lf 89462576903014139050622984) (lf 119856968712216) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1468220762757849154) (lf 69825364451407) (lf 206716776947816))) (node (node (node (lf 99516071190675) (lf 3227913) (lf 99516071190675) (lf 99516071190675)) (node (lf 1450157) (lf 128657893703776) (lf 1450157) (lf 1450157)) (lf 7449731147) (lf 13134568226422340206660)) (node (node (lf 120409073868947) (lf 3547567) (lf 120409073868947) (lf 120409073868947)) (lf 105016045559963) (lf 990909030104334484) (lf 61030076801099)) (node (node (lf 87650737709102135901454371) (lf 3391851) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 17248526513) (lf 68725718605909) (lf 140203773485263)) (node (node (lf 58827831861283) (lf 126455112319016) (lf 58827831861283) (lf 58827831861283)) (lf 14027382921) (lf 140202699612375) (lf 1711438235534458940)))) (node (node (node (node (lf 630813) (lf 140204310257855) (lf 630813) (lf 630813)) (node (lf 4094009387) (lf 1785946) (lf 4094009387) (lf 4094009387)) (lf 12175328519692063703115) (lf 141302345490653)) (node (node (lf 118208171548823) (lf 3277079) (lf 118208171548823) (lf 118208171548823)) (lf 11363464596172608782356) (lf 1712335) (lf 13208364209916567371846)) (node (node (lf 14832378013) (lf 3244369) (lf 14832378013) (lf 14832378013)) (lf 11658617006051033448476) (lf 136903762043093) (lf 68726792478765)) (node (node (lf 99517145063587) (lf 3408249) (lf 99517145063587) (lf 99517145063587)) (lf 14161584323) (lf 121510733455517) (lf 17248886993))) (node (node (node (lf 3422724115) (lf 141304358969569) (lf 3422724115) (lf 3422724115)) (node (lf 8707709976289488486564) (lf 138550948364346) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5436448843) (lf 7181475939)) (node (node (lf 119307280507029) (lf 3309863) (lf 119307280507029) (lf 119307280507029)) (lf 66524279119913) (lf 14430150867) (lf 57731273498665)) (node (node (lf 10805829783) (lf 3490139) (lf 10805829783) (lf 10805829783)) (lf 139100905971885) (lf 16711884953) (lf 15906676909)) (node (node (lf 1324083581899038754) (lf 3383707) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 15369543875) (lf 1826911) (lf 1859795))) (node (node (node (lf 1220629) (lf 3195139) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 136353804124246) (lf 16040452263) (lf 16040452263)) (lf 15906513101) (lf 15772442819)) (node (node (lf 50031738707987) (lf 3227961) (lf 50031738707987) (lf 50031738707987)) (lf 34638710399027) (lf 1531274456545771540) (lf 16712016101)) (node (node (lf 123705863954589) (lf 3309923) (lf 123705863954589) (lf 123705863954589)) (lf 12819341497) (lf 120410684874907) (lf 16040943847)) (node (node (lf 97318121824421) (lf 128653061865496) (lf 97318121824421) (lf 97318121824421)) (lf 15503777987) (lf 105784551419033653416149022) (lf 1693423836756508728))) (node (node (node (lf 117110136283283) (lf 3260685) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187619) (lf 126459138850916) (lf 3557187619) (lf 3557187619)) (lf 14027448523) (lf 13134568226422339960868)) (node (node (lf 1286173) (lf 3227973) (lf 1286173) (lf 1286173)) (lf 105015911276699) (lf 1540282755446358086) (lf 13355938164155175485482)) (node (node (lf 15235063971) (lf 3244397) (lf 15235063971) (lf 15235063971)) (lf 1153025970829459632) (lf 53332555767885) (lf 9372022478413690945710)) (node (node (lf 102816082665643) (lf 139649252048936) (lf 102816082665643) (lf 102816082665643)) (lf 15638143173) (lf 140202699579599) (lf 140754468831452))))) (node (node (node (node (node (lf 548899) (lf 1153060608667254972) (lf 548899) (lf 548899)) (node (lf 102816082649251) (lf 119858847760436) (lf 102816082649251) (lf 102816082649251)) (lf 1044949476048404616) (lf 9371954918371161129118)) (node (node (lf 810733705035423890) (lf 3244303) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12148170915) (lf 128658296356966) (lf 12148170915) (lf 12148170915)) (lf 14966972619) (lf 128108474179749)) (node (node (lf 2214830101) (lf 3227975) (lf 2214830101) (lf 2214830101)) (lf 855787295844155546) (lf 122610110881943) (lf 129207851638955)) (node (node (lf 15235113123) (lf 3309935) (lf 15235113123) (lf 15235113123)) (lf 1597507) (lf 68725718556749) (lf 17248936169))) (node (node (node (lf 13691617436) (lf 1153061708313116862) (lf 13691617436) (lf 13691617436)) (node (lf 7315365933) (lf 2031736) (lf 7315365933) (lf 7315365933)) (lf 129206375243971) (lf 123709890961617)) (node (node (lf 117658348609682) (lf 3244315) (lf 117658348609682) (lf 117658348609682)) (lf 99517816152213) (lf 1843409) (lf 135805726941351)) (node (node (lf 1302559) (lf 3424597) (lf 1302559) (lf 1302559)) (lf 16980091067) (lf 14564384921) (lf 15906726117)) (node (node (lf 125905692598437) (lf 3539321) (lf 125905692598437) (lf 125905692598437)) (lf 8338874188302428700867) (lf 123709890928797) (lf 1071986469257216176))) (node (node (node (lf 3422773267) (lf 17249050873) (lf 3422773267) (lf 3422773267)) (node (lf 4228243495) (lf 125358553464916) (lf 4228243495) (lf 4228243495)) (lf 7315529805) (lf 6913024035)) (node (node (lf 119309428007061) (lf 3309867) (lf 119309428007061) (lf 119309428007061)) (lf 12416622745) (lf 14430134467) (lf 136904835916005)) (node (node (lf 14966579355) (lf 3342685) (lf 14966579355) (lf 14966579355)) (lf 69823216705567) (lf 52232909905947) (lf 9298226494919463764140)) (node (node (lf 127005338427555) (lf 3539327) (lf 127005338427555) (lf 127005338427555)) (lf 15369609413) (lf 69825498701911) (lf 16712130791))) (node (node (node (lf 29139004497941) (lf 3350935) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702701) (lf 126458467762266) (lf 11879702701) (lf 11879702701)) (lf 1695823) (lf 57731139264549)) (node (node (lf 120407194837147) (lf 3522875) (lf 120407194837147) (lf 120407194837147)) (lf 34638576115739) (lf 121510599237829) (lf 1908905)) (node (node (lf 15100813465) (lf 3506533) (lf 15100813465) (lf 15100813465)) (lf 12819308705) (lf 999919527894007962) (lf 16040911055)) (node (node (lf 8560118009301034123428) (lf 1376296) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 127008023044291) (lf 123710025195679) (lf 1153058410315186360)))) (node (node (node (node (lf 1597603) (lf 1720445434923434046) (lf 1597603) (lf 1597603)) (node (lf 837765199746654370) (lf 128654940913716) (lf 837765199746654370) (lf 837765199746654370)) (lf 1663051) (lf 53332690051105)) (node (node (lf 1237015) (lf 3178773) (lf 1237015) (lf 1237015)) (node (lf 1482805) (lf 136355146301546) (lf 1482805) (lf 1482805)) (lf 16040845519) (lf 1044961022799544484)) (node (node (lf 6241624093) (lf 3244363) (lf 6241624093) (lf 6241624093)) (lf 33539064504365) (lf 8191327264458147414166) (lf 1062978719843958954)) (node (node (lf 55528088969251) (lf 3391859) (lf 55528088969251) (lf 55528088969251)) (lf 5033746499) (lf 105181121531399715726917660) (lf 16040730801))) (node (node (node (lf 1433759) (lf 70927023841377) (lf 1433759) (lf 1433759)) (node (lf 12684992683) (lf 117660227125306) (lf 12684992683) (lf 12684992683)) (lf 129207314800843) (lf 8302034753247350751392)) (node (node (lf 18143619751945) (lf 3277089) (lf 18143619751945) (lf 18143619751945)) (lf 846777897163571364) (lf 5704933443) (lf 9076870068535266394278)) (node (node (lf 6375612447) (lf 3359063) (lf 6375612447) (lf 6375612447)) (lf 139100906021037) (lf 123709622493337) (lf 139104127639781)) (node (node (lf 1026915284316102818) (lf 3391869) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 55531042021443) (lf 139103053717661) (lf 811091))) (node (node (node (lf 14161191059) (lf 17249050849) (lf 14161191059) (lf 14161191059)) (node (lf 11879702695) (lf 138552693194836) (lf 11879702695) (lf 11879702695)) (lf 100344827939109294114947140) (lf 15504023779)) (node (node (lf 7969822190145161576596) (lf 3309873) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136901614280857) (lf 8043744303020015894674) (lf 1908967)) (node (node (lf 8191210140627843104918) (lf 3408225) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12819325087) (lf 12765561280206010400794) (lf 61030076833839)) (node (node (lf 126455515504802) (lf 102264782405656) (lf 126455515504802) (lf 126455515504802)) (lf 1630279) (lf 52232909938767) (lf 16577781975))) (node (node (node (lf 10182836931263069331474) (lf 3514795) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1450159) (lf 139652607492186) (lf 1450159) (lf 1450159)) (lf 7449747535) (lf 59930430971973)) (node (node (lf 102815008776339) (lf 3277119) (lf 102815008776339) (lf 102815008776339)) (lf 11584825526706189451290) (lf 8117540287063797563540) (lf 61030211084331)) (node (node (lf 6644080675) (lf 3457383) (lf 6644080675) (lf 6644080675)) (lf 12685090993) (lf 68725987057755) (lf 140203773485287)) (node (node (lf 1400875) (lf 119858042454056) (lf 1400875) (lf 1400875)) (lf 14564253893) (lf 140202833862863) (lf 2072701)))) (node (node (node (node (lf 17717067785) (lf 141304358953151) (lf 17717067785) (lf 17717067785)) (node (lf 1053944579064422562) (lf 1523770) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 58829979607107) (lf 12987084341976450596896)) (node (node (lf 1252047977422446610) (lf 3162391) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 33538930286613) (lf 139654620758136) (lf 33538930286613) (lf 33538930286613)) (lf 184724396580942) (lf 61029942616163)) (node (node (lf 14832345243) (lf 3457357) (lf 14832345243) (lf 14832345243)) (lf 68723570860061) (lf 9076798001593970114710) (lf 59930565189709)) (node (node (lf 55528894308389) (lf 3539315) (lf 55528894308389) (lf 55528894308389)) (lf 97322144410151951708749891) (lf 123709890977949) (lf 17248919761))) (node (node (node (lf 1204243) (lf 17249067261) (lf 1204243) (lf 1204243)) (node (lf 12684992677) (lf 126456320278586) (lf 12684992677) (lf 12684992677)) (lf 1053962173398221003) (lf 9445746396616225063072)) (node (node (lf 10330428900450345598984) (lf 3457315) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 846777897163456660) (lf 5839151123) (lf 9076870067985174806694)) (node (node (lf 4228112407) (lf 3359067) (lf 4228112407) (lf 4228112407)) (lf 16980091061) (lf 16711950553) (lf 139104127639725)) (node (node (lf 1368103) (lf 3506557) (lf 1368103) (lf 1368103)) (lf 1459221260487139394) (lf 9298167940976811278492) (lf 2023651))) (node (node (node (lf 12013756563) (lf 2105569) (lf 12013756563) (lf 12013756563)) (node (lf 12819226795) (lf 125358687682646) (lf 12819226795) (lf 12819226795)) (lf 15906480331) (lf 15772475619)) (node (node (lf 1269787) (lf 3473717) (lf 1269787) (lf 1269787)) (lf 136901614182553) (lf 46734814781461) (lf 16712016101)) (node (node (lf 1297054836638056472) (lf 3195235) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 140200551866543) (lf 121510733373595) (lf 69826438291503)) (node (node (lf 89464347826477860678582308) (lf 123155503644696) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 1468229558850871362) (lf 69825364451359) (lf 1693423836756508728))) (node (node (node (lf 117108257235091) (lf 3178765) (lf 117108257235091) (lf 117108257235091)) (node (lf 1450153) (lf 136354475212896) (lf 1450153) (lf 1450153)) (lf 6375989319) (lf 13134568226422340206628)) (node (node (lf 837756402579759250) (lf 3490115) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399648923) (lf 990910679573102740) (lf 13355938164705535475786)) (node (node (lf 11208532131) (lf 3441003) (lf 11208532131) (lf 11208532131)) (lf 17248526497) (lf 51133398294557) (lf 140203773485231)) (node (node (lf 10994520702001000833058) (lf 128654135607336) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 15638143175) (lf 122610245099679) (lf 1711438235534327868)))) (node (node (node (node (lf 147339658756124) (lf 140203773386943) (lf 147339658756124) (lf 147339658756124)) (node (lf 7315234859) (lf 1835104) (lf 7315234859) (lf 7315234859)) (lf 12175328519692063694914) (lf 123710025212065)) (node (node (lf 118208171532435) (lf 3408153) (lf 118208171532435) (lf 118208171532435)) (lf 11363446580124630417428) (lf 15101206735) (lf 13208364209916567371814)) (node (node (lf 12684861589) (lf 3260753) (lf 12684861589) (lf 12684861589)) (lf 11658900734477227884572) (lf 119311441764505) (lf 68726792429645)) (node (node (lf 125905424130211) (lf 3424633) (lf 125905424130211) (lf 125905424130211)) (lf 15235326147) (lf 139103053766861) (lf 17248886961))) (node (node (node (lf 5570207763) (lf 17249067257) (lf 5570207763) (lf 5570207763)) (node (lf 4228259887) (lf 139650460008506) (lf 4228259887) (lf 4228259887)) (lf 5167996997) (lf 6778806339)) (node (node (lf 101715631349911) (lf 3424553) (lf 101715631349911) (lf 101715631349911)) (lf 66524279119897) (lf 14698586323) (lf 66527500754985)) (node (node (lf 12819112095) (lf 3178845) (lf 12819112095) (lf 12819112095)) (lf 139100905971869) (lf 9150593986187843240088) (lf 16980484301)) (node (node (lf 1324114368627269666) (lf 3408255) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 117111747289283) (lf 53332690034775) (lf 1859763))) (node (node (node (lf 29138736029715) (lf 3219847) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040583343) (lf 138552827412566) (lf 16040583343) (lf 16040583343)) (lf 14832738501) (lf 15772442787)) (node (node (lf 10404224882845128286226) (lf 3359035) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638710399019) (lf 1531270608053633044) (lf 136904835899561)) (node (node (lf 10805829785) (lf 3375461) (lf 10805829785) (lf 10805829785)) (lf 12819341489) (lf 999920078253867210) (lf 17114718443)) (node (node (lf 101716168335525) (lf 136349643374616) (lf 101716168335525) (lf 101716168335525)) (lf 14430101703) (lf 105785658228184424664121374) (lf 1693423836756508728))) (node (node (node (lf 99516339658901) (lf 3293453) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187603) (lf 128658162139236) (lf 3557187603) (lf 3557187603)) (lf 14027448519) (lf 128108474425541)) (node (node (lf 2214830107) (lf 3293509) (lf 2214830107) (lf 2214830107)) (lf 105015911211163) (lf 1540282755446358038) (lf 131407546245323)) (node (node (lf 11476983971) (lf 3309933) (lf 11476983971) (lf 11476983971)) (lf 1153025970829459616) (lf 68725987057749) (lf 16040960233)) (node (node (lf 129204361732267) (lf 1474612) (lf 129204361732267) (lf 129204361732267)) (lf 15637979273) (lf 140202699579551) (lf 140754468831420))))) (node (node (node (node (node (lf 141841429446674) (lf 2089087) (lf 141841429446674) (lf 141841429446674)) (node (lf 129204361715875) (lf 123157382692916) (lf 129204361715875) (lf 129204361715875)) (lf 1044953874094915720) (lf 9371954918370892693662)) (node (node (lf 954848893111279762) (lf 3260687) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12148170899) (lf 136354877866086) (lf 12148170899) (lf 12148170899)) (lf 16040714443) (lf 130307497435301)) (node (node (lf 4093911069) (lf 3342663) (lf 4093911069) (lf 4093911069)) (lf 846779546229620890) (lf 135804250415255) (lf 1071986469458690250)) (node (node (lf 8338730055520019054755) (lf 3342703) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4765294659) (lf 68725718556701) (lf 16040927441))) (node (node (node (lf 385055) (lf 1148553160883421374) (lf 385055) (lf 385055)) (node (lf 90673421238059478307651620) (lf 2064508) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 129207314784459) (lf 123709890961569)) (node (node (lf 1253401) (lf 3277083) (lf 1253401) (lf 1253401)) (lf 103916265447573) (lf 1728595) (lf 131407143297191)) (node (node (lf 2214846491) (lf 3473749) (lf 2214846491) (lf 2214846491)) (lf 103916399665325) (lf 136903762043033) (lf 16980484331)) (node (node (lf 125906229469349) (lf 3187075) (lf 125906229469349) (lf 125906229469349)) (lf 1613893) (lf 139103322218701) (lf 1153052362329948336))) (node (node (node (lf 5570256915) (lf 17249050873) (lf 5570256915) (lf 5570256915)) (node (lf 7449468967) (lf 126458065109076) (lf 7449468967) (lf 7449468967)) (lf 6241755205) (lf 7181459523)) (node (node (lf 119309428072601) (lf 3522861) (lf 119309428072601) (lf 119309428072601)) (lf 16711622837) (lf 14430134419) (lf 15638257893)) (node (node (lf 12819095703) (lf 3318163) (lf 12819095703) (lf 12819095703)) (lf 1432179320012783646) (lf 12765570287955625001034) (lf 1957999)) (node (node (lf 95668787273890) (lf 92369177608216) (lf 95668787273890) (lf 95668787273890)) (lf 15369674949) (lf 53332690001951) (lf 16712130775))) (node (node (node (lf 46731190542357) (lf 3416479) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702701) (lf 128657491050586) (lf 11879702701) (lf 11879702701)) (lf 5436465227) (lf 59930162520133)) (node (node (lf 102814874558611) (lf 3178813) (lf 102814874558611) (lf 102814874558611)) (lf 34638576050203) (lf 119311307415701) (lf 16712016041)) (node (node (lf 1008894837821505688) (lf 3359079) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 17248542905) (lf 1810525) (lf 16040911023)) (node (node (lf 8560118005452542083208) (lf 102265856147496) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 127008023109831) (lf 123710025162959) (lf 1153058410315055288)))) (node (node (node (node (lf 13020446866) (lf 1720445434923302974) (lf 13020446866) (lf 13020446866)) (node (lf 1053937981860438178) (lf 136351522422836) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 58829040083011) (lf 12987084341976450695248)) (node (node (lf 47830433718291) (lf 3195157) (lf 47830433718291) (lf 47830433718291)) (node (lf 33538661834789) (lf 138554169589866) (lf 33538661834789) (lf 33538661834789)) (lf 8781650092566125297862) (lf 1062975421309026468)) (node (node (lf 10805813403) (lf 3260747) (lf 10805813403) (lf 10805813403)) (lf 33539064504349) (lf 9076798002144061571222) (lf 1071985919098699946)) (node (node (lf 55528894275619) (lf 3424627) (lf 55528894275619) (lf 55528894275619)) (lf 5570617411) (lf 123709890978005) (lf 17248919785))) (node (node (node (lf 1695903) (lf 70927023808609) (lf 1695903) (lf 1695903)) (node (lf 15906218155) (lf 119859250413626) (lf 15906218155) (lf 15906218155)) (lf 129207314768067) (lf 9445746397716005191840)) (node (node (lf 31338296188949) (lf 3293473) (lf 31338296188949) (lf 31338296188949)) (lf 846777897163571348) (lf 5704933395) (lf 8781695141208057757862)) (node (node (lf 2080595991) (lf 3408215) (lf 2080595991) (lf 2080595991)) (lf 139100906021021) (lf 16711885013) (lf 130307900350669)) (node (node (lf 1026919682362613922) (lf 3416479) (lf 1026919682362613922) (lf 1026919682362613922)) (lf 55531042086981) (lf 9298167940976811344076) (lf 811059))) (node (node (node (lf 10403111059) (lf 17249018081) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 139652204838996) (lf 12819243183) (lf 12819243183)) (lf 14027432139) (lf 15772459235)) (node (node (lf 7969822186296669536392) (lf 3375413) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416524441) (lf 1744981) (lf 15638257833)) (node (node (lf 1318945) (lf 3440993) (lf 1318945) (lf 1318945)) (lf 17114325179) (lf 12765570287405265141786) (lf 69826438324303)) (node (node (lf 1384489) (lf 116558433779736) (lf 1384489) (lf 1384489)) (lf 56630687883331) (lf 69825364451415) (lf 1144050661371723990))) (node (node (node (lf 10182981046451145187346) (lf 3547567) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 11879686313) (lf 125359358771296) (lf 11879686313) (lf 11879686313)) (lf 5302214727) (lf 57731139018789)) (node (node (lf 120407194820755) (lf 3309887) (lf 120407194820755) (lf 120407194820755)) (lf 105016045559987) (lf 990910679573217428) (lf 59930565173323)) (node (node (lf 2886000675) (lf 3309929) (lf 2886000675) (lf 2886000675)) (lf 12685090977) (lf 53332555816989) (lf 131407411994831)) (node (node (lf 58827831877675) (lf 123156577386536) (lf 58827831877675) (lf 58827831877675)) (lf 15637995717) (lf 140202833862815) (lf 70926889492573)))) (node (node (node (node (lf 11342651529) (lf 141304358756543) (lf 11342651529) (lf 11342651529)) (node (lf 1417261) (lf 1736788) (lf 1417261) (lf 1417261)) (lf 12175256455500821782594) (lf 12987084341976316379168)) (node (node (lf 87421443301523) (lf 3211543) (lf 87421443301523) (lf 87421443301523)) (node (lf 33538661720085) (lf 139654889193596) (lf 33538661720085) (lf 33538661720085)) (lf 14027448525) (lf 61029808365639)) (node (node (lf 10805813397) (lf 3178833) (lf 10805813397) (lf 10805813397)) (lf 68723570810925) (lf 123709622509781) (lf 59930565189677)) (node (node (lf 55528894341157) (lf 3252619) (lf 55528894341157) (lf 55528894341157)) (lf 13356277955) (lf 121510733455565) (lf 17248919729))) (node (node (node (lf 1543675923) (lf 17249067261) (lf 1543675923) (lf 1543675923)) (node (lf 15906218149) (lf 128655343566906) (lf 15906218149) (lf 15906218149)) (lf 1053962173263995074) (lf 1859683)) (node (node (lf 10330428900450345582600) (lf 3227941) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1515577) (lf 6107586627) (lf 1908841)) (node (node (lf 6375858207) (lf 3391835) (lf 6375858207) (lf 6375858207)) (lf 16980091053) (lf 15101272217) (lf 16980484325)) (node (node (lf 56627600613411) (lf 3539325) (lf 56627600613411) (lf 56627600613411)) (lf 13758931139) (lf 9298154428528259072156) (lf 2023635))) (node (node (node (lf 14161240211) (lf 3162371) (lf 14161240211) (lf 14161240211)) (node (lf 16040452267) (lf 126458199326806) (lf 16040452267) (lf 16040452267)) (lf 14027432133) (lf 15504007363)) (node (node (lf 50031738724379) (lf 3506485) (lf 50031738724379) (lf 50031738724379)) (lf 1116994424494424216) (lf 51132995510293) (lf 1908965)) (node (node (lf 1297089471455674396) (lf 3228003) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 140200551866527) (lf 122610245066907) (lf 13503516619794991923246)) (node (node (lf 89464347826477860678582280) (lf 125354526933016) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 13893165251) (lf 69825364418639) (lf 206716776947768))) (node (node (node (lf 99516339626131) (lf 3195149) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 138553498501216) (lf 1466419) (lf 1466419)) (lf 7449731143) (lf 13134550210374361710628)) (node (node (lf 981871590655615122) (lf 3178821) (lf 981871590655615122) (lf 981871590655615122)) (lf 103916399583387) (lf 1761367) (lf 13355938164705535475754)) (node (node (lf 11476967587) (lf 3457387) (lf 11476967587) (lf 11476967587)) (lf 12416589985) (lf 68725718605901) (lf 140203773452495)) (node (node (lf 10994736874783114616866) (lf 136350717116456) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 14564335813) (lf 140202699612367) (lf 1711436585126035516)))) (node (node (node (node (lf 1417373) (lf 1153061708850118878) (lf 1417373) (lf 1417373)) (node (lf 7315267629) (lf 1867876) (lf 7315267629) (lf 7315267629)) (lf 120410416455883) (lf 123710025179345)) (node (node (lf 86871620378770) (lf 3490073) (lf 86871620378770) (lf 86871620378770)) (lf 11363464594523139899412) (lf 15101206733) (lf 13208337187768711561254)) (node (node (lf 14832345237) (lf 3342673) (lf 14832345237) (lf 14832345237)) (lf 12685107381) (lf 15101272279) (lf 68726792429613)) (node (node (lf 99517413499043) (lf 3449251) (lf 99517413499043) (lf 99517413499043)) (lf 13624729795) (lf 139103053766813) (lf 15638077617))) (node (node (node (lf 1812127763) (lf 17249067233) (lf 1812127763) (lf 1812127763)) (node (lf 7449485359) (lf 117661971955796) (lf 7449485359) (lf 7449485359)) (lf 6241755211) (lf 6778806307)) (node (node (lf 119307817394327) (lf 3457321) (lf 119307817394327) (lf 119307817394327)) (lf 66524279021593) (lf 14295916739) (lf 66527500738601)) (node (node (lf 14966595743) (lf 3195229) (lf 14966595743) (lf 14966595743)) (lf 9298010295745849426076) (lf 1794139) (lf 16980484269)) (node (node (lf 96218610196643) (lf 3441023) (lf 96218610196643) (lf 96218610196643)) (lf 125907840311491) (lf 69825498701915) (lf 1728691))) (node (node (node (lf 46730922074131) (lf 3227907) (lf 46730922074131) (lf 46730922074131)) (node (lf 8781505959783715651750) (lf 139652339056726) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15906480325) (lf 8634112179769926238370)) (node (node (lf 10404368998033204142098) (lf 3391803) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638710399003) (lf 1531274456545656852) (lf 15638241449)) (node (node (lf 15100813471) (lf 3391845) (lf 15100813471) (lf 15100813471)) (lf 12819341473) (lf 999920078253867162) (lf 16040943823)) (node (node (lf 92919941079177) (lf 138548666662936) (lf 92919941079177) (lf 92919941079177)) (lf 15503843527) (lf 123710025195735) (lf 141303956300009))) (node (node (node (lf 117108525703317) (lf 3326221) (lf 117108525703317) (lf 117108525703317)) (node (lf 3959840803) (lf 136354743648356) (lf 3959840803) (lf 3959840803)) (lf 14966989007) (lf 130307497681061)) (node (node (lf 1946378261) (lf 3342661) (lf 1946378261) (lf 1946378261)) (lf 102816351084699) (lf 1540278906820018198) (lf 130307900137643)) (node (node (lf 12013854883) (lf 3342701) (lf 12013854883) (lf 12013854883)) (lf 1153025970829394080) (lf 53332555767837) (lf 17248936173)) (node (node (lf 102815948431523) (lf 102266661453876) (lf 102815948431523) (lf 102815948431523)) (lf 15638143185) (lf 9371954918371161194702) (lf 140754468700348))))))
set_option maxRecDepth 524288 in
private def p2438781 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x136263cc17b0f8131de3a3869a98eb212c3d34c7385961f92638c4a909b505460a8861498df266c3ec4c6d97ea19d2635cae30ce931a635c8aa38f662a8c3ec4c678b261ffa632c4330ac92ce63e58b3898c71d2434d4c618b8a202a552caa512c1317e35c87d298bb1d2434e4c5b8966215a62cc8490ff5315e424880498ab212c4024c538e261fca628c4ad095e2ada627c63b0e2a0ebc3394ad386160ab242dc9a910b5217642e83ad15a52afe55f802a989b1bec37b8441082d312e3888c498dca1eaa623c065053522fe03488be988b1c44585487590ea0072621c5bb0c612a9e15e87d6933b2a9c4ce4c41895230fe03484da90b3266c3e9485790b2215a61ec34106160dfa61dc9a310da136a61cc9b110d321a44ce87d6986f01a414d498580561d5c4448947130930d60f781f30a92151c06b80db186710542088ab69213269c4844c31873211441e54c2f897a157a5bfc84b185a2d5439e8b7e985b1ffc3fe85ad175d2ec62518bb09857014404f4b5586722d52614c45b08ae1a22612c767038a1ab25c2cb850e83169c3a087fa970b2e146124c2782c616a43174c258ff61ff42d48b549847207c411835316052d861f38b609843118401285a90e89307e3e6800d07ca307635586b10ece071a60dc5230a6a294a60cc45d0795304e3b387a88e87303c3a087431825305e326868c982b303c39f873d18272b3c0128c1186721ffa607c7fb0ffa0cdc5674c0d8276051c1bf4acf8b3e2b3a605c48708f61ea2604c76909361ea2603c2cf180b05940684c038a6e18ca600c335055d2ffe1ef86aa97fb129431a4ae195c21f625fdc5e70c552bfe3b38afe91b31b34356486f91b221bc3ea4ab3823611845594bf984ea0dea5fbc3bb0d192fd657187d297e712942044bf183362fbe0df81e697db26fc5f5cb910fa52d863b286aa91a32d844684be98e221a225f3cb4b13352f9611a8024925b21c449684fa97c71fc45f0cb4113552f7e3ae8af097bb21c44dc8ba696432c8427d4931933e24c25edc53b0fd52b4656884fa97b326ec4964bd792ce2572476c02b068e221c4c188ec97ab1cfc19d87fc97a7193c3e04bd18e4e164c4004bcf912a269c4544b9988d62e625e6c2c316f52f2e1618b6290df21bc4d24bc985060c7c1564b7d85862df2445c94910cb00ac432888a978f0c441754bc58f7a1c225e1c923135e25325e0c7b109b92efe3a9880a977b1ce40124bbb866a1ffa45ec99f11792ee65a0895c976f1cdc5dac3c70d112ece39e87aa97631ce43d54baf8e7a2aca5d6caa511a52eae5528924975318e434f4ba78b8a203a3bbc777103d2e961f086aa974721445ca4ba184b200ca5cfc5e910452e7641785c9173718545ccc46d10152e5e4d788d0972b1b8c3f2495f935e257a44fc953113d2e4e37087e28d431d243504b9190d22672450c9a7114111e6407847910192e3e01580df1106228e4d488a2971b13ec23b880a97171b543f148bf89521372435c86b117d2e263d988cf1376262a5c3c3bd09d52e163a1802496cf1f2c5b34b8385a21f925c0c76310412dfe2d587fa96fb09d41bc4b7b84ea0e025bcc7f516ef266c5bac9af1359219e43389ad0fe92dce36587e296e30b1c3f24b6f90a21f8a5b6c5230fc52dae1a78aae96d320bc2df880e96cf12ec28b85e90a1d2d9619587fc96c709d41c14b5b897a2d6a5b0c86716bf266c3eb4b5d885e15925adc58f0abd2d6643788d896af1d8c40f4b55866e00925a6c6e3169921b6436892892c7258c4c4892696a70a745a8c929169f254c46b4b4d85a22d225a5c9af12452d263e38b1c968f2b6c46a4b458586069c0f24b4393322d064dd89b8967f09d40f24b3d92ce266259dcae30fb12ce62f98514966f20c459ac56d0fe92cce13a81e8966326e443889990fad2cbe36a87e4965b0ba446ec87111b92cae39b87fc96530f8458b4b278d8a1f8a592c72d0ff92c8e1e884fb08f21a6a590c931133e26fa58fc2c7163b21443f24b1b87c21ac2482c99712092c6632087b28b9b12c42e683d109f52c5e25d85190a212c5657088d09627213c3f14b11906e0cd43fe4b0f84f20c4414c4b0d90561f524b3c9bb12cd2c2e31c867496130cc40124aeb88a62baa583c389087a105c1d98909134e23da582c68d0d16117c39d80249607122c5794b0184161c3a57fc76500652bf63ad870e95f71f143e04af99056203257bc63b0e261bd257ac9ab12e326ec4b84af384ba00ca578c7c31072207a577c63b0df52bb6102830895d711543fd4ae9906a208a573c83515cb1da440f4ae392be2b864d7899a92db26244b64aab9556001a56fc05b09b52b76079855e95b721ac4b14ad98a762752568cad112592b5e230870695ab1ed43834ad390b6001a568c87112412ad6003819715692b3e2ce8024959b0a24565c28b001d2b26384870f047211540124ac7906a1ff2562c5250a212b0e3ae8708958320d43fd4abf91062af600e885d10ed215e42b80069577196c217870c957301ac55bc007156b007442b89a710e91cd639a888095671cfc0124735934e245a399c7350e660092558c42d0bee1572557c283063e0c0a556c3e10a152aae015885b1352220a554c88300552a9e3f88aa590d226c2551c98b154326ec4cc4a9f873a0e643834a9d83821ac254dc08109e12a661e381a70d19) (ReplayFast.packedGroup 6 0x13aa4cfc28709821f024c7c597131d265e3f98311140e15b4502499584521c224c9c0810199262600482871311256e0bb895a93230654587498f8aa2166c4bc8024931301ec4c1c2b1055e08d40d6495992b21fc24bcc707045e1c3a4adc22b03552566518856d145d255e0c98b0a92ab1aec67649538cae307a4a3c84d170923c64168c60803b23c400e400791e2001a458c8f1116100ae4a3802a9287251c4a14911928e2442457c947115d22ce4c188b290f7260c43d48639306218a430c98310c124764c1891c921f260c4874889932e222242fc99710bd236e4cb88da916f265c45b4899932e2262448c997112121ce4cb88728c9726a4325493f935225e249dc9a9127d242e4d4890a918726a4461488f9352223a475c9a711d523064d388c0912b269c44a48c7933e231a49bc9af1a0d24d64d7893691bf26bc46f487f937621fa479c9bb1269089e479822691cb23cc472439592a60e52499c953127524564a98932889b26242264173931205ca3d9c9950f6523d64c987b2918f263c3d948b593221eca325c9550c9522ce4ac864a9113255c325488792b6192a226c91508990e5647a8394844f231c1134173916a05ca43fc8b302e500ae444802a90f7221c015401d90fe007243cc8790039218e43d801c800f218c003486190c2001a42fc85f000d2c0632e8b0097af18e45eb40578fae29d202ac05500ad320e15e8c8298cb132c6324c1590963052686c6391a191a8632086a097b70b545ed4b818f922e0268bc6c71a2d2e0e36e8b829a730b5469c4c8f8d76323a612c6591849309e4268c2695fb195457e4d3f845634fa6c4c8471a81361e1638bc89a5f0b0c6974b298f9a2ca2675c45119d536160cd81a3041d360e29a87ea9b03005c0684b19885a1c324c6c9af131a2c626bfc7270ff935f621687069af705841c14d79891a11fc3d44d778f4612043d54977931225da4d6c9ad0fad35d60ef84049ae7005c0694d71834a00925b0c7cd16c12e963e68ba49aaf2cc46304b9585a21f145ca48d3933e234a4b9c7cd0f81220e4d7897290ef356c3a7802b110626a443b8d570e361c6400e4d6f878a1a424d6c9ad133535b60a283029ad712c451f4d6980ba02ca559c7fd15661ffa6b3c7290e5600926b2c2030601358e08587f4910322040154d6188421c1a6afc22f041d2e7e3e58b9e9abb053c30b4d5b8b06356618c87f49aaf1fcc3f88319062e160400e4d558b96203a032c06506320a6a6a9c10b053521f600e894710f9354625884fa9a9f15b45204d4d8f46116c3d44d4b827e0e026a4cb75125d351e0b1837e9a8b18e4522485b90b6001a47ec94711f9350e34483c50b712f165e2830091f7265c47d48f9935223e26a0c3250ff92f6e3738bda9a7f05dc0d84d3d802e03220bfc17f02fa0c0269dc7bd0c9e194c10783009a73005c29d80d09a6f15b43f849ad935e26b43f94d3584560c02699c74910151cd624987350055332e2df8cca9a63082c180450d8f6e1432697c1a7179134b60be81cc9a570f642854d298be6209a693c139021e059a692c8411045348e2588a409a43215468fc4a50f51347624d8404977b0f143444ac986120c040898ac88cbf1cec5de405780ae197a480c9a71201346e33a867b0c7a0ec268cc55d0472044c57580249a2f19341ef86b099a726c44a7858319a61fd268ac257041d344e2d685ab004934462d385a90049343e2e1861508d213ea686c6b90faa2cf434f4d0b85620ab408e80869a1320e46444c738dc631ca683c98d0f6534160ce868a9a071dac1aa88209a0309ac3b587a899ff196467ec259038d33ee36a869099f309e450a4cf78976146c2774cf588b21fea676c19519da323a679c1470a2933c63e187cb14b533be31c863b150922064d3888099db2d1c14c4ceb873210ca5ebc69b17ae19ca674c11d175d32063d98c8109f5339e3b18cd89303269c4c04ce58056024c44389831135338e13c8298906720cc3e1881e99c31f0c41c87e299bf1c4c3f84cdd8e221fc266dc75b0d553366420881e924b267c4924cd78eda207a4b0c99f12c132a628c8ca899ab30e43f84cd3820e1842668c07b055d333e28f8632999b210457047058e0a0c22654c7cd19512d5e41a8b56999720bc6634cc99686202a663cbed10152dce3e28b7292d725ac4054cc596ee1f52661c28317a5330641f8632997f21543194cbd8fa632ee5f384d899731f2c2854cb78dae2ed265ac4bb0a152d3e32681a70d921a32494c929169e0a6a659c3a709b12b863e5881e92472b8449144cd801200342664cb18dae1eaa657c63b0ce92d5e3e48b56910b22140154aa196ee1f4a4dcc6c30d111f6e4dc8aa10fb532b639b8ac6995700ac4438983115a05524a8c95312a132a625d8aac98cb002c0798c6495eb2bd437b42ff8f7e10bc55d82ff0ac9329e388868a994b0c2c3fa4ca386221fd240cc8190e0d32865ec894a993f1adc3e94c9d85060c0a64dcbe10fe932663f88be11015325e5ba894c992b03542a44c938682208263bc3cd18ed324603d82b28cbf197c3e04c8f832a2c2a646c9990fa5322e4228c898dc2321e3e38b6c990b1c44339496b937e267c4b54c8380d230ec3ec498b8e6e1a2a438c87113161eca32fc0090016197a640c92f135e2632568cad118e131fe0ca82a098fb1d1c3d24c7b8952)) (q (ReplayFast.packedGroup 6 0x18440828037071a10f44864e0d94b637444f54e0b94fe37444f8490d921a37fc4f18e0984f224da703c9ed14d237466e887d69c0327bc53a8dd100ad37ee6e48a31145628f451989ff145e28b42b4880f1c0212ac4df8b4b126a24c463d8c710a92151c1d6806b00c6380a5e7cdc9179e293c5228a41147e2804526880f096209e44df89bd1262231c49a86390c7a18fc31d8a491bfa159c6f6c5490a8e036c6f884fa979f37245e78a5514be27ac5288a0314a6203c0ca84ab1bda26f26fac2d30fcd2f3e50d84a9179e29bc5048a830ad209e440789bf137a249449888c7126a136463884fb0722151c21e80631bf52f3e2548bcf1426278c503880f0ad226fc4de89c3124a24c449a895109b231c427d84fd0a8e18441d783ad020a00dc4864bcf979e203c53c890f13f52f3e13c84a9137e26f44928931118e24d427d8bcf0ad2151c2378dee979f29dc4f78195179d372e6e58df51c0b1f0c4114df59b9237d45188a2b147a28cc4ff8a2f145a15a42558e01169624d426c8c710a92151c1d6806b00c6380c48a8bd91386252c407880b0c2204ac23982491bab375406e4e0389f613f46ff812f126e037413d885f114938065158a31145e12ac2b4892f129a26f427d84fd0c1e1844407880b08d204a4124886510f6247c45380fd0a9224e449284d9075e124a07ec129007e03f406e4df59bea27f2486c95f08de37fc49b827f10be37c448688790d76106438b89569bff18e431f8df09beb37d450b4dfd8ff61ffc19c87329beb37d450f4dfb88de37e61d988f71202215c32283d49bef0d0c6ed4ce5868633926faca1b13ca372450c890f14392f3e13c8b4b172e24dc31c863d0c7e29c43e28bcf056e37925e7c279053a338c035806306160c3442f87ff10f2159c6e7490f895609e42b4890f125e253427d84fd0c1e184423481291bea0ae45e78549127224946f788c6979f04a406b80db02aa2f3c0494df588d206542558df50c7a18fc6f78921125623cc5ac85490a8e338c06b80db0876377a6f7c63f0c7a18e463880631bdd37d60ca84ab04f2231c47a87b3127221b45ac85490a8e31c467180d7087601a41868df382aa218c456490f8ad212ac13c8b4b126a24dc26c8c710a92151c31c863d0c7e18ec1d7806b00d2018c06c8df109f62f644a5860f0c22119c0aa8419121e22b26f8c46f1bdf0f5400389069bdb09e449b8de30c720adc52b8deb8f8a379636887e49bc709e45a58b97126e0a74671863d0c7e01ac031830d10ae21d46ebc57b1b9f0ebc26c4dcb944a372c6e78a151bae29144f48a41147e280415d84b104f21f5c411899b0f9224dc31c8a469baf27f413c8dd70956378c6f289ef14de0aec41187d70f92266c6f38a709bcb12ac13c85691bca27c415d88230fae1f244cd8999134629ec5a58935126e2f644a886450c82190c63884d90a8e17343078063088637a620c885f1219379613c8de510461f246e687d713e6266c6f3c639126d379613c82bb0d7e06543eb8cbd13360ebc1d68b4b172e24dc63882990c7e01ac0318dde9bc729544f586bf0fa6208c4cd87c9126e18e452b4dd794c627b46eb86bf10b1373e6e58de51b9e28c451785bd1459373e6e78a07140a16f45014dcf84f2378c4cd8dce9bcb290c52085bd147d378e4128dd7095624dc6f18a6f0b7a29526f1c6390c76378c2de8a710eda29ca6f1ca590eda295a6ebca6314a212a441189370f9218e45324dcb944a36c46e48dcb146228ac4f38a3313fe28bc51686bf0ad212ac3e98ccb133626644d18b4b126a2f645a0895118e215242a384fd101e183c03580631bad372e6d88dc91b9537864ea8ddb13a536c66e48a95150629e44fd8a3d14be36c45278a6d1426065425887d30ad20aec13c899b197a2d2c5cb8935126e0ebc1d684db0532152431f803901fe377e1868ab69bbb22a40aa4ddb895615a43078611173221ec456815501fa04142a484db1bb3249449c4dd7825e037423382491bab228c5544dd386722eba6e8c2bb1402281c5048a050d7e15a425587d31996266c4cc89a3169624d45ec8b4112a2152440780d9068628045038a05140615a425584fb09b618442a484fd08ee041401c80a91552223c0364dcb9b9626fc5c88dcf8fae37364f282bb13f9372e4078a17143228744f289fd143e286c25482bb04f206542b487d713362e5c49a829905be15226e4cdc91b9629842e78a529b9716fc2e28a509b9329e452f85bd14d9371e0fe870a9b8b29d42b68a689b8717ec2fe80329b8311fc24484089b7f003c1d185109593082c5644dbd87ee0fec3d24dbb81060ccc1574db993ca0afc4e54db78f6e13a41cc85629b6b288c3898a1e9b6729e42b68a6c9b632a0c35f89fa9b5f04fc0b34dad8cbe00941e4868e9b57095c12d81869b53071435a4da78416359c3844da59ace1c1a6d1c6d70d11368601884851b3f1c3c4bc820c9b3b1b343554d9b8292028a6ccc48907d131763208c5c9b27364c6cbca910e262a0a6cac14501e9364e5488d8d150536466778d8f8e2619ca6c6c63b0ce5362e01686068c07197414287c08bff180c01785fe9a0f1e143c7870699db12fc32d87c098c30f0c2014c1f8772100a5c2c149014926ee32b86aa935f0a143e0817b055926a615782b5050a06b24cbca1f132227f24acc959132e1fc24d3c4f1023e) (ReplayFast.packedGroup 6 0x1d1c6fd864d142e15a439b87a10d1212441d3860f17861362496c92d133137ee5438e1113e60aec2b487370f421f5c24889a312a2183a502c6b71c2a281c5078a051bf6332c50687471c01385635b82791c2e12c470a8a750fa6266c4cc893717b22d0427d880b0d2e1b0c5384e178d6e290453484a90fa6266c4cc893717b22d0427d880b0d2e1b0c5324e1584f21adc33084b11c36203c4058e17068a0d0c3a38693176e38047088e151519386e25889bf138624944988b91118e254427d87d31c33292c6d8c5691b61385e13c86b7101e202c1a283430e8e380436184b1150e384470ac7d30ad2384e4d18c8312a2376a700c64f0e5a1c1c3fd87fd15d638024c5cdc9131629e452f8a4f14da284c2b484a904f21b547078a911c261904640893710e20f34497894d124213f4307861109b6136424880a9074e100429d89e09c2709e452f8a4f095229e42b48a8b0f8a1f9416989e100d231c44908bd911e621c427d84fd0a8e191c324808f1be1262e50c86d5131627f2708ca41148e29242588bb69317286c50e82791c1e3724258898b176e288a707c64f0e5a1fec3fe868908ba380609085b0931712c46e48a2116e614ec4c5892f1696272c5178a16931728843e2864d096213ec1e68e010d62096c0e3864d02ea262a517c0690ad2136a2b5c0fd0ad6289c51489fd145e2872706c6d50d15381e16987ea945f372450c8a1b145e27925dbc6410e9224dc4de880a945f28bc31b86d5176d28be2588279099e320449b887111ea24bc4a689bd119e24cc27e880f145e062439b83c719f5380632686c50f8a1aaa2b5c4cf01fa19846e48b7f14d629dc5088a9314ba27e454b84b104f20aec3eb899b13322e5c49a8937168215aa6fdc6b719961d243618a0a923b1b0c355456b8576203c1a1834510161eb43eb899913462f644a884fb09fa0e4434b8477145e22140c5856b111124362588a1a81fb03f450f456b90be1bcc48e40fd8bfe0b6407e84cf1b9215ac4868a6b14ee28445498a5d13f22a5c2588dcb032a381a486cdc9121a296c52f89eb14060aec35f8dcb032a09e44cd899912be2e5c5a085ad0532203c4058a59061e0c341a283430c761d3c6f6c67515521c5455e490d9b92243450989e3140e283c50286bf096237b43e98ccb1336266449a893717b22d0413f828109f613f44078477026a0d0c17288850a9e0e3442f490d9b9209e46fd890d1c0229b44f68a69032a0aec35f8dcb133626642d6895f172e2d0453386750532203c405874f0e2a1c5c1878e0b868a380e1a18abe9c0309e425888711332380454a8dcb13f538064f284cf032a09e42588937137a203c47a8933122a21c4467894b1c0232026e5c2bb0fad24366fd8dc90c7624346e585ad14cd372e31d8e031b952f765ee89989c0f266c4cc89a3172e24d45ec8b4112a213ec27e8a2f101d380e31d8e0705761f5c5a18e029c0f16b45464e03832a18ec3d684cf0b5a203c54682bb0fae266c4cc89a3172e24d45ec895109f6380651784fc9bf709e44f78a6114ea12c415d87d70b5a266c539863b126d15ae6e48a19143628742b589fc9bdb18ec2d68a0c9bbf036c55b456b8ad62dfc4fc4dcb8b5a27d22b5c2790962372c2b58ddf152e2e9c4df8ded118d377e13c84b11bbe18ec6f6880f121937b631f863d0c7212c44df89bd126224d46f6456b84f212c42b58ddf926e26f4419c80f145115ae2b5856f0ace065425886390c7a18fc4198a9715122e9c3e289bf1bf6234c49889df09fa0ae40478ddf19c520ce31d88330c7e18f40ca827909622e9c4df89bd11a624c446f84fd0ffe0c2c14f8ce305d600dc15c80d910b6225c0494dfb8a6637d26e5c19504f212c42678dcb10e223d449b8c811296233c48a8933137a13f45148a2f826a0d0c405847710f6220444988ad1bf6152430880d7145d37ee13c856f0ad621d4186829f19c600dc15c806e9b97289c31d85ad144528be16f81550572338a48ec03f0a9d24362d68a90906737f454845ad9bfa16b42d5873308df2d543fe40fd9b960d04486846f146228ac4f38a3313fe28bc5168a3b0ad212ac2de80fd14720aec35f87d7197a266c4cc83ad16962f6426d806b00c624d42a48e030a8d03f64198dfb145628bc25580fd19f224da07ec8331bf628bc5188a2d0b7a28ac2558569125e253427d84fd0c1e184467c8469145628bc2558a310ad221c447a8921126613642a483af01fa229c48e84929bf718e431d8a350eda28da237c46f143228746fcc5bd1435374615d8279095215a43eb899b1332268c5a5893717b2254427d8db1979e183a487c9ed14d2065415d87d71bc6266a237c90f148a2a045378a0914aa298c2b48279095237445a58935126e136c26c85470726018c21e846f09f62f644a5860f08ce36c26f4c3b3000e23fa237c56909b210f426d8063072611bc6d84dd1895209e42b4892f129a13ec27e860f0c2204a46e888711242136c26c806900c60e1c22183b311ee22540494dd18ad2183c2348391179e248447985490a8e036c21d8db19b6219143208de89b632d5c53d4bcf872211a426d84d900c6110c6fc490f942e286450d8a1d13fa243c4f2490d9b9237ec5e78db1101e26fc4de89c3124a24c45c889511c02381c7058e0d096213ec27e890d13d23744525490d926a15a426d854709b2))) (q (q (ReplayFast.packedGroup 6 0x272c4d58b41136a254430989b11262234c49282791c8a065414f80631c8617142548ce509f9391672185c50952183c27d8bcf10e1390e1308a189c7f27941a183450a7e38fc53a82bb0fae390615d82790622266c4cc8b75172e237c65187f303b2338c700829b0896062c03184d310ea21e442f88711142230432380df03ee0bb271fc90f1c4f0aec51242318c22202c307814f08da0df41c08881046222a419f80fb02a9243e2be8ca3136a25444d58b411362234c4928343068a09e41888ce31c02074c14d818b00c60ea4309c5c91c4d0ea644083a9155115ae2cc87fb0ffe12f4309890e80c32204554856b1c6615fc26c83af075a21d4030885a9c7b1b345d243a990ea0ea442d4e3b92162aa242ece3910e219dc13f885c9c7318fc31e885a9c6f19343278a711c6b1d245394e33895a12bc42d4e31807e0252717c64f0d15386e0be820c99cb0d146724c0f9c361ccc6074e2d8952297a715c92918e1091e29283e10a2108fe11f824703a938a61218abe875312b41d484d89c4f2e643074e238c76296270dc59f18213866261890e84c30b4c3e382609c2b14ec5b94e0f8cba08043844e03895213f2700c279061e01ac14d4dfb827e0dfa4c5c29b01fe0baa220c6f708821bea461c68d0d1205d44c548a39146230c0fb82ed0072037a6f6c64d0e4a37b26fac64d1bdb1b0c3454de38c761c5437b4de1832a18e464787551c35346631d87511bd921be0ca86bf10de338a61dc1950cf5184e19c8b5515d6117c2b1861309e5036e06d8c35982a289a5a9c243171d243e3ff87fb1a32157a464c7330ff921862428cea81fb2e9c07e82ea8c27012c6ca45c18a5e13ba06dc0db13f915fe61d87d688cf12ac3eb899b13322d2c49a8b4109b215242a3880f1016036421e84731c0505be2b88dce81b7036c50e40fd91ca271206dc2791ba203f406d89fb152e293c53684ab0ad205bc54a82bb0fae266c4d18b4b172e24d449b8951187e136c26c81d90c6e01ac031838b08ce17043098a831192338c1858b25152219244308857115a15fc43a48c9874e062439b868e8c2706546f144678716151c307843d08ce21d448488570c9210620b7ca4f0ad212ac4fd816f1c462a0a0b7c7c704f206543098df513c1036e6e880fd13ca036c15d8b530b7e172c2e48a4114d6243c53187d7133626844cc89a316962e5c441886b1682254461a8aa9110a220445488c902de07642b58c3f09b2136c0358abd0aff110c6fd456b8afe15ec55e41d98576074e13c81d882df21cc52082bb04f21eb425684af10be062c14e8ce300d601a4269830d02aa2af430b84910876004c13186d703a6383c2b5816f14ce1d1c37d4b5393ca0aec50b87d71332268c5a0895110162d4c4878a6314d61d1c7008a670e92387c532490f85761f5c4cd8b9712be1f4413c81950d7e243c6edc29d09ab1eb426a867696a7203c1a1834516a6376a400c7071c2a200206dc0db144d098629387e681b7036c13085bf191229a25c5c7c70a4e2e2a61ac343101a1d1c3a88e0114cd2db60c5819118a1098650d8a2510161d1c4078343068a09e43e38a17095615a41308b531c4e149c4eb8de11c02253c4a689db118e24d4379854696a715a42558279057201a461f8921125623cc5ac854905be0a6a130c7c7032a148c13046138572089a130c7e7056e3894113c06916a630fa06dc9c312a226f449a89bf124a09e416c8b6d149629a425585690b7e231c61f85490a8e18dc06b80db01b210343098a7f044e2a34700872d0ffa1fec3868121045a095c2d8820d08ba05dc3474227872626f449a89c5186a192420884130dde216c42b887515520c340c88261044d184e1c9863b0c7e216c00388ab12260554309843b08ce10625b6cb6d0b7e38625b6cb6d1c33290470c8a631c471f1c2918b8a9c4312b425788569c331f1c4df892504f238643d6863b14ce37f42b38c3f13a637d62938df49c3306543e389bf137a24dc29188d312c21f8c3f386b7056e19dc26a829c96db1f1c4df892516da386471184ab0ad230fc713852713b638844eb4e278fce389616989ca9c4729145248e218daa383a70cc7c7137e249429182790fc61f9c50b84ab0ad22edc61f82d313ae1b144ec4b6d8f8e2db415b85230fcd2db60ca87c7137e234c671830b1c42386435b8b6c9c43148c31c87ad137a378c5b98a469c3326fc4b08e190ce9387e32686c31749387625c885e9c2b103470a4e1b8cee2aa42248abc9c331c443fe4e178b5a29f270ac5670a9507ce4cd81f31341384e3238e11896e24da6fdc1550c2d07ce4b682790c8224dc25c84b71bee1a743a6888510be07cc0c581729bef06e40db8aaa999333243ea4dd196fe289a6d8c14f06fd2f0e6548b29174a12340a48604940b1a34344898b846e06aa2b5c7370f4107661868191053105a60ec81d702d206f207ec0fd0ad6289c3308dc91316281454a8a7913f6297c5278a6d1ba2284a502c98b1b92281451f8a5b13d629445018a53095615a415d87d7133626644d18b4b126a2d044a884db0a92203c03480d91bed28164fe8dc9131628147078a1b143a09e433084b11b62203c5e1834506861a4c5db8e1113ea2a346fd85690d7a384a6d8c4b1137e270c49289311722231c4a884fb1c321f5c15d8db113d137ee4fa8dcb15192f0e25882791016) (ReplayFast.packedGroup 6 0x24c08588d10535024e22582790622162449e89451282228400e81d3043a1c6c4678b5905da269406f8b0d0002000c02386bd116621c2009c09301b6004c09789e491cb09e44cd8999172e237c5a08ce305d220341118e28825f09e41888a1711ca0adc15d82b9138a203c4df89bd11a624c446f82eb05d22dd40f680d5097a14fc13c83111946356c3f985670b020874512812f0fce13bc27587b50f721f143e38db71396016c03a8c2f0ac60a7c00784850312181c0c3802d039504be0978694938b1714512869513171f9c3e38a1891cb22a40934029805222a613c831111c9049e29f82790622049c4d889ab11a623745a0829b05d6203c01c85cb01be229444888d700dd049e29f802984f20c4465187f30b022354121880f137e26f44e188d311be25441758abd11522464014812712df124c30a412f90ea218c43c88a1112600fc03780df053e04bc0c5850109fa0e3c42f48e59ab626c44d588d311ba262a471cd5b175a019246bc5c90b9609e41888243136226ac46988dd16820a6c17582e9101a01745a942438b92172c13c831119461fcc2c088d5157a21f4554897d048620344df89bd11a6237c45482ea848709e4188875104860ba439188e111a6264246ac279165922f652582bb11471f5c360c2790622266c4cc8b75172e237c5a08ca31ab60bac40785810b9622a2009c01313c913fe4da89510c2105561a1834504f20c440aa87d7133626644d18b75172e237c5a0889f1946356c3f98ce305361604111805d09fe218c43a887d1016229c460897d10ee037c39182ed031e07da0aac3110fae266c4cc89a316ea2e5c5a089511946356c3f98ce30b02088c0eb40138126036c0098155142e0ae415b89cb0a661a6637087ea806f00dc25a84fc83af2af40eb8aa8881f09cc3d541918e922a1a0aac0db0126389c00940ad80b613ba009ce470a7e0644009831104f2234c14d805d00ca338c0c5899103a622f43e88343068a05544d989ab136a25dc46e8b4112a2103c40580ad115221d417688c11c9a2202056c80b06860d1413c83110b02184c308802b155202b445d88cd12de1b04451440f86860d1413c83110b9220244428aa910be2af4451840f0e32191c37a4155862209e4469829b00ba019402d899103a6338c1a1834519461fcc2c088a910ea21f45c4888112fa17240aa82ed11ca271440588770e45055646980650b0221d446085670316098446384b3142e33dc50c401391a60c4413c829b0fa214fc0aa89b512a2004c2c181050c22171472189ca8d2b146c29989d0802705544da895113562d0446e88d303a60d0c1a2801303af17243098b990b0237cc30a40138622234c671818b132209e414d81d3117a21ec01588851552224c45d88cd12de21cc451806f007a231c32082630026075a0aac31111a6338c0c582790536074c1a183451946356c3f98581115221d455e8863118222ac449815500de00f444088c70b92098417688e311ca25444e28b9a84c31bc40fb41918a7e23844d889bf1c96235446788d710d6227c1308ca30b020c443f98d5b0a7e13fc405853f03222efc50b8a210c1b14bc5b9419186860d1443d8aa9114e064227fc343068a09e42e485c50c1a21ec55488a711362af410e82ed01be38c46b442618a7e392c46a886b119e26c465185810ace0c443f98d5b137e23841a1834509fe343c130880b0323328c2c083110fe6356c1a1834504f22af443b8191043a1c7c10f82ed01be011c000800310e2192c34a869903a9343e1a1834504f20c442dd85c91552343c50b4e4b93623392723ce4b13622e447234e51878e1a42726c74f03ed1b063a4826303af1b040de81d69c97328c2b38e4b11a62e4413c83110536016c4c887d7149629fc25e8e4c9c9f0a6c02d8e4d878e13ca725c53f19ca2d644d28e478fae2892687cabd043a0bb406a8c2e99cb26fc4708ca30b02356c1a1834504f20c4467181d31152062c55e887d05da2aa446285c903ee21dc4054bcf878e13aa5c4cce303a6062c55b403f896a00fc27e48af97122642454c27903a60a6c4318039114e037a130c9bf129e22ac1308aa8913323440ec44ff937e253c45388a110f622a42e482619732055430a40938a7e09e406d831119ca29e44fd857d194626c44d589b5124a24c446e89511c8e0aec15c8a9513c2098452f84a918f631c471f88c7071601ac04982eb05d205c442f88a501be171c09386108127024c09b834982561842049cc7100d631ec1c58e3f095209e41a4824105da037c45288a11132217c45480930c7e055427f8bcf0c2d0d261a488ef115e00ac0aa8d0e9c8f15f465189b11722234c492827906221f5c671829b13222a540c48069150627845c58a5f095231ec46383a70c6e1b6c3464ce581b633947238a1c994f09e418887510eaa090c5398a7105d2195436588e111ca234c4db8ce313221fcc0c48ca714dd2cb60e9821d165a233a724c9ef04f20c4453a82bb10de29bc02b899b13322dd446f8b410fe60ba440687110dda07b43a38e370e1229ca723c57d194626ac5a0880f0b92172c406831104f22374174824305d626c446989250a7e38fc43d8aa9114e037c035829f09b605ac7194e4580d60a7a71fc4af00c6136a672c0db1c7e339450e4b8d8bae2e32590c5d716422efa672c9e5121e0ae42be8ca30622)) (q (ReplayFast.packedGroup 6 0x98c0ea41338e9e266c5cb82bb04f20a740ca8133110d0e2e4248c66826711cc236874f0ea6266c15d834504f2182c099838b126d221e5268a4510923862099c60b0b4604ca1c5c99b172e09e414e819503162684186830f0716000c443888911fa250c43e897b076a22c21c5c99b172e09e414e81950316268c44f830f112e0e2c44a413393362e5c13c829d032a268c44f89a1061a0c3c25384eb074e225402180b302ae22ac49d893f026622c62c588b0912b266c5cb8279053a06544d1889f13420c3418788950b16225c49f813311631c842264897912e22ac4704895927a251444a88b111c302540ab80b291af0c34187830b05760d0c1a282790c16235c360887b115a055c470805b162a293460a8a40962b168c4458a6b11ef21243ff48e19346227c4cc8bd913362e5c14e80b303160e4246bc99917b2202c3a7846d08e611dc28084fb011e129c25988d7149a2904524884917a1235e4cd8b9713420aec30588d711c20a7402d84ef0b47168c2c78a6a91c3062c0ca885f10ae25ec43c88f70e420ed422648d793362e5c2b3858b127a215c0c580ad815a0a72376c069154e2c5414d421982d608640fb416d82da0662325c8e1137e0ba4376880c8127266c5ba8ca306221fcc2258b97057626dc46f886f068a0d0c70585d31c82024a233c343068a0aec44c8dcb11ae39042b9846687170e2c3254e37935623cc2a34e3190da23d2714c4a913d1262e15b898a911712f42c784ee8bb7222c2ed4c679b6e319c5334e279b6e29f2593c7c5164d36de6fe85a91b6d386667b874314cd37762c98e189b6f37f446483371a2136ce00e891e9ad309e41878e4499ef2c94653c339128d2ab628f8aac992f1a6c3d684fa971f160c5c5c3150fe9235649889251c0602a463848a3992e1fc2009c01313f9191632281b70d3910ee363843a8027004c02b8b8b13f6228c4288a9491470aec5c78a790576228c5278db3097a2352439c87310f130de1d38bad895613625c5c05717162a5a5cdc3c7173312ec28c84ea84c318e4545417182e209824d2cbad1945243e15c8c3691cb2eb414d48bd897612f46e448a9896613ea434cca3192e183a121c7c51441055625484fa82670ae447181d3157904be6ca856280af004c4288056824f33dc2ae405780ae2892082c7250d11015e4d2812713de0aec082853f025e290c02b8e49068a0d0c7204105820a090a097c4cf057614fc0998345025d049e6e68b31134a049c0aa8b9913d9055629f8155101e11e42e587d711520c444cd8b7519461fcc2c088e4824f2694451812710d2329c45e48a38afa2e3a434cb9b121e391a093c9a51ad216fc09388691145049e2678e471152133c72381269ad3133c4078e47173221a26a9c68f12b61c326a7cb911b9534662a4843f0a9d343e0a28058988f1d3c6234cf7828a158a1c8c08f10b612cc49b839109f53396088804b010926de13c89b6988f065435f8d189717212c00949c58e5a200a4dbc30f1aa52696009884b144d25f60c5829c91c709e41878c4691af0aec3eb8b151c01226615d889891670c4c3f9821d05d11b061a28343155108c638f895681b70afc3eb4013802627f2014c80f06860d143fa87f10c1e184c1898445157d004e51489e50026036c0148a1d194e286a014ca1d00520ae415d82b70026036c36089c5143615b465189b512a226ac5a08343068a0d043f682d904611b061a1834506820b643f68541194626ac4da8b4112a2286c2df82308a8315f46a7402993ca00a450e424394c20c4453a886f14de15044d889ab17222d04586880d101e1adc35e87471c6e090c6e44541862209e465187d71336266446f8b4105d615044074243974a29c2082ca6106220b6453a886f14de04141218b59136e26944ac8b0d0e221adc35e8a71087719345da4243862229d44378a6f14c204146718189048626c45c88b0d0d6e1af453883c7182d090e1888ce30316062413c829b03a629d44378a6f14c20d0c1a282d912b2328c388844b0af22af443e8aa9118a25f42e9843b04862e2470987228877266c4de8b0d10161adc71b868a8487237c4594105948615cc65189b11722015a014c01301b604144548ca70d821f5c5348029119e2d645a089b70486203a014cca711522644531843b13a6235c40789bd16ea00a221dcca7087626ac5a08ba71716294221dcca7005104160828b59136e328c2b68a1a820b0d0c1a282790622338c0e9829b0316286c2b685bf194626ac4da88f31682254421d8ca3136a25444d58b410c26184444081051bb910ee471805d0875234625d84f0887716fc309860f15522af442d843b096e151a434ca69187223444348ce4994f15b42df8ca317c2203a5cdc90f1482292c5ccc56d171d004e0098a28971f30e46514b53878e13c2596c6d5176902d609a812b0169250631c86bb0ced235661c8ca30ace23441888a4f10de2a0c13c8e4e916700e401e82ed126e0904130401380262872099c279062222cc53a88d5136226ac46988dd16820a6c175880d101e11e407f8039194e04cc5c748d584f20c4465187f3089623542c4810302160bac14d88d311c122ce13c8311025e22cc4d588dd16820bac099880e916709e41888ca30fe6112c46a88690b12238408182ea8b1316244318940825f30e4188886f04f2328c3f9886911c2) (q (ReplayFast.packedGroup 6 0x396e2ae8e59891a1c1a095c12b025a203a72bc8270f0a208a72ac27d126d394e09b88ec88d7185c23584929887053c6214e4f8ae61fd2726c4ab0ae6136a725c84f16e5234628e88d09c9311d434d4e47907e207a494c06912523102722c2d30a761a6642886989c8723943f94e41841e389e3b382530d5938660e386ac9c2f0c2c2b387f49bc71d3c4404ddd90961ff26e8c71d1876372e22387f09b3f041c6afc4930c2d19be47a87b3126e21b45ac899b09ba0a7433787d89aab12f42794d4f8b7e203c2a4834101aa0c0a18ec31d10c623a268cc3df08092fe64258bf88cf7112c33d4cf785620d6c1594cdb9336327a657c473082f0e2420b4ca784da0dfa360c4ab0d81319e3db881e8693171c1a44c4790c623a418d4c278bf21572611c5ef10451b0603486c097f720c43eb4be590e226625e8c31f06012d461a28d54967704340848c7096570c444d64b1584121c22333cb750cce1fc255ac4d7053925ee35f897a95571d6c71e4667969624dc33384d8945f0a7433884de9317124c0a98616930f12c42a3497b8576065431d8b3b0ce925d635f819518d61f524a3c76b12870d44410493f8c7a18fc42b46f38f721efc2f486f2927b213c29a8b9292771a7c0488df6921701ac47ec3af075a2ada47bc8711355238624285628e63065c657472f8e621cbc01248d781020aba458c021003e1d12456c6e10815226e1d0847d07d122661e783d115550cee19d833d0049225e3fe87fb0d1604845f24895895628ba447c4a900d224a426e4889872e0fa2443c115060d21fe181822d061121ee64e830704aa357a437c43d076121760c78ab49003195466d4757862e1c7c3f947218c7e09ec49b454d957a1532379cc230a151b0618885730c4f0a6c5a884da8ba70b145e445a390862e7a2c5c141013d15ae32b8659001d153623a81371551152e02e827d053512e66dd8b0888cf1b7c00b8406883b1ef46cf41d38d7e1f52049c3c31731010e021801303a612e4512860b1b9622640498467083a152a25cc855097228922a5c5370a52273a25cc3111b96266c5ba87f30e2226645a088990c16129436b87a10e8e024c40544958ba62efa0e9c0430622074c50f84951449074e51282bb008630e40098855094a0c4465187f30ace1c4431a81650032074a24ac2bb10dd107618882b90a521072226c75b0d5911060c48b0e883b292c4378a4485cf12745fd41d390aa129436b84090c6a1eac3d0848b02be025613680328087004c0218a27012a2dfc50b418b874e13aa04ac535109e2dcc13c8a21182a36dc50d8a23095619043a48bb710e2231c2e985cf119e24e44ba86c11316074c7008abd0ae2104422082e70a99010e0098043083a289c1858279012a0ce45bf8a4b128e29fc4248c151b6e29a454684ab0c7621c4467890f0a6e2772099c3c91371025618582790576372c437899b172e0a6c04a8069194e14dc4eb409586160aec13c8dcb13362e5c14c818b13322d045ec886f10920b646538a450a2e14b42b58a5513ae298c0998095101510765138849068223dc313837f04e63442099ca4514c6145c2e78a548087004c0218a250266289c13c82bb06161bb44378ca71092275c19b8b5502ca344416fc4a30c6904ce15d813310de289c1da8a1e8267289c1a1830d02660aec13c81950d7e1f544cd89a11332257c5cb886b053a018c26a885d126e22e4465863f0c72221a099c84905be0c3418781330b760ed47138c15184e2ebc53188050956174c2b38e0b082215346a78938876b2124595439184e60dfa099c2bb1b96212416f8341133624d43ff85670b260e2c531873702650e2e25585488087010c5498b7f149507ce02480848087004c15d80430b7637445268c27175e07cc4378947148907ce52682bb06160c3c18682dd03e6291435f87d51336220c4248809182a36dc5208a490ba6378c70541f390920aec1a2834119ee1d0c5248a41100a174c688827306fe18a43d586b70d861f540f98a4680870aec1a08013008621bc6e88a4d148a1cdc653813390922014688827306fe18a43d387ab0e8e1adc66440ad84e61e9a04ac4b109fa13ec1c884770d81010e6a78dcb0616010c50b89bf101624e416f830d061e0aec13c899b172e025405686c11c16223c68c84b9096e01bc4be885a815b0aec3a784730a9e152c2538567026606540564133944e212440287371c2d02564cd895f0616285c4df880b061a0c3c1a285a30266311c04a8a2682670c2c1c58a268087372c4df880b12ea24e416e82df061a0c3c1a1834504f2266c4cc89a3172e2f6444f804302660ed43608e0b10ca261c68c87ad097212dc42d818b10fe37dc3ab84110df2112c2a543b5937e202c3a3893905be0c2c1a287530e9e11cc2a7854b094e12e425b8567076a016c2778a4d148e292442487270caa20021dac30f057609e4305829d0316216c44b4133896213ec2a7854908ee10fc705404390160c34187830b06860d1430588d7111204cc3608e0b10ca21ec47c890b127624fc48f889b115a162c0ab889510160c3415d834504f2182c02140959092201460a873714c5010e4cd8b97053a06544d1889f134202cc24a80950006010c1da8937083a1bac379844c883b1c8420e844c826722241858133112b016c58a4889949a290451f88490bbe3772443c1bd08db) (ReplayFast.packedGroup 6 0x21a7c1c049013d35b60a58d6c9f031ee43de86b11376096c0e34f7f801600241e58023036138e64178ecd0fa61eb431c8e390c7a26644818b4117b20f527bec5a10b4a00927bdc70d0e0e095c1064f79814205327bac7071eea1c2a7bbc75d1b4a1c2c4108f758cba3dce12a820c919316742cf833b11910cf619e87fa9ee3047c1574f6f8e6e3db65de88969ed70f1c5e786890d1a269c230823700493da616888511cf5343e3de87bb0292343a7b3c00d0856083a58dc6d316353d96144800e9d631ae42b484ab1d613cb60a08f2c9ec715cc3f84f618d72282a7afc3dd0a153d7637284089eb71b946e04f598e9228326ffc6e51bfd3d5e42a8ebc9eab09d46bc4f5382ca18ca7a8c8c110e93d3e31d8aa29e9b0d4c7a5c35100653d261398382813b02740074f47828e016242ec57d0b8a12a44df89bd138624944988b7512a231ec63884fb0fe21fd442e83af02120f4438f8db291471ea43d184910e22228c30742d585aa35ca7a2c62102c6359c3d34f438382079a7a0c937137a204279fc48917413cf611a83008a07176440781350a0511ce5a088f3101e202c2a3824908e626126c7c63b1b1d1fbe4af8b4b0ce61fbc26c4f3b8dc2129429a86990c560b4c1688019115a10241cb8c189e73114c2194f3789523cd647b87f09e6728cc0ca89e6932f265c4f24f318aca157408a80f49e5f007c2dc4f2d809e03d22a0c541148615cc5304f2b986215942ae811508ba16e2794c5fb0ee6207a793c77510413c961f48f23880e102422b83ca9e43005c0f54dff802e07a26dfc25b0065075e41681d680870a340214057851a015a6c8c6e91b211cc638b87308d671ed46df46af822200922d9c6b30d5d16be2d780210b6523ae18c88ea8087073c0214057900e015a360c2790d8125d615d897482671ce409949578d76255a6f8c38d1be10e4e1c98dfe9b4312346d04c638c82318a6dfc7bb1b7d08c635d82309d4b1d9c75242478f9a091a6d4c6591b513ae632e8eb88fcf1f0c3f3486f871221ba78fc7c3145105c610e81709c37094c70d4e9182ee3a422c5c04f0b153c761d3840097ff2ffc0194f1b87be367278cc57d0fbb2de43ee4f1793362e5c6714f1593362fea789c2890f81021600480849e231b5458f4f0f905a1fc266ac8310afa3352786c5c9177d3c2e18887f29e131b0c3564f0790a2381a782c17703593c0e19588029e03082c3844aa195421fca59cc4c316713bfe004808885930b2429880811ae53bf635c88310fa53bee3ae88411df30d3c4104ef78dc2338277ac83717753bce36781e891b31f243b188d898ab0c9462a4ef18eaa2be41228ee69ddf002c0424eed99362032775c57d0fe135262e284a90afa13ec6a487f09dd3112c22286169dcf18e434e4ee5861606241564ee382ea06b2770c1eb03d205d40d84edf81e630ba76ec80f026a13f276dc74706822be276cc4a919793b5e2c387f49dab1b143f249498cce0eca2eec86512921772769c0910bb213f25c6cbd916822e3256ec4cb15b93b460d082b297d326fc4de892516ea2fa426c4ecf975639325e0c42f0ab90e6e1cd87c08ddb0af4376806917810e8e1d183e89d9b1f4c57186769d9703cc1834d638e2619d2045c0c501150a865cb8b750632358c1504cc5998a1fc26d9cdb309253b261ce83ca9d8f03cc2b14ec58d7a15cc6414ec380a601443e0497d84f625f25f4c3a717d21fc2359c7b50d6525be00e8abd123e2aa4095896e9d8302042774ebf881222242054ebd84ea1e8a73cc7c91cf13aee00580869d73082c3864329864e0ca40124eb7850a194c15882ad0d161a3408e845f047200921eac5c5105e202c27d847707a9325e3da870892771ee41818309024208b401244b392ce2f6464b84fb0a021d4c3d684b3096a24ea64bc96717b2325a75ac01908093ace1638e25188227f270ec4610242009225bc4b71c393ac62df87d3133626644d18ccb197a24d45a08951075e0e2c40786130c1e04c412487349d5f3aa42d48d11175e3ab619687fc9d57153c2a3813102063752754c7ff0ff60cbc5d7433d8e660cf43ff4ea7894a14a43154ea58d9e070c3564ea390a23a8c1be815900493a8e428827306f523ae1888317068e23ac43a45fd8bfa3a861a98822928720dc3bc8942972b20f45ca4e9f909609d43d54e9d894a215431a48e1803a25fc39148a9897a2384617489b8816226c203404d856201346854387870e22a274dc121022a0c1274cc5cf10153a5e2988084819714c40654e9588a210c2749c11301e93a46115820c9d1f0cd408d87fe9d1b045c1bf4e8b8236059a744c2af05660b2c0d64e878f9a1ad242ec5c50c1d106e1d783ad10b90e5659183cf08360e5210fc6391d0a3a0c096821e9d072c2c4ab8e82843f37dc55481d5043e2af2096c1b9047e1a72059c09109fa04b40594c4389fa310c0594db7909a36da742c1931d07063455b4e81831e09ec14e4e7f8a6a2dca5f3cbe709b939f629a86989cf71b8c3f549a5934a2c3a3b8c6550ee22c5273cc76d104139de3c086309ceb12c42de84fa9abb12446ae4e73812217447014e718baa203a737c37d0f3a0de2734c4b11cd139b63a4880c9cd712442024e698b9e13f2733c49d0f411f9e295883b0fcd39962e7880e9cc712c42de84fc9cc320f43f24e5f8afa31ea72ec6bf0fa5))))) (q (q (q (ReplayFast.packedGroup 6 0x130c6d486070dc23164127825d03120d0435b819110521e9a82dd0590c0d06466778bb91d9a064282cc8550f4d2ee65dc8a9483230644541505792ba2b6c5a089a1101e1f5454a5055801203d42b0803320a7093c12e88170f4d413e82790518296050c2b0504f801200cc5d080f504aa158c3df818698f3015c51d89e7146631e451b503f822203d27dbd035152a40fc54b48a9940e20b4509409f9f6e12f404f802f001222a407a8111209b0fec2774bc784f22f1a5f3cbe70fa51a76320869ca09712a450c5049898632e2823ca2d095228aa822c3fb07de142a81fc83114f140a63e98a8c9f6f1b5c3708fb6a04b40945224fb7813e00bc004800d0796008407a83cb004600846188341074e1adc366903f0ac2158c2dd85e1091a1eec253901d182a408c81a9028813f00c41448fb711520bf404f86530d0a1b64361902e813f1b8404f503d99de19dc6c88a0d032a27d2814d0291771027e7db88a905e6200c04f84851d721adc1d3834f0bc2365c81a85bb0682203c4df8961172240f2821cdcd0fa940f640186b7074e3ae46cb903520771f4c81cca8d14fe363c549503786ce0d8c3d35035a06e40d45495037905620bc53b48d7858a235a04fcfb711520bcc1a780eb05fa12f435b855d083e120c216848708f60fec36686e5013e40ce42a862a9ebf2a544fd8a91152e2a0c5098c798e2625d204fc02510060a241d3809f051209cc3e78c7904752ee65468a7f150e2a4c7368bb91b21365e54a8a9714f220c43e98ae31b25027e6778031005e00241a08f5f0a1a13bc3da809f039602041398187144e365c3d38189105240cc5468a7f150e19dc5dc8e6ca06733bc6e687d5133626644af8b410cee40b457c419199de41148168ecd03222a32816ca7d0e9229ea7dbc6e10dae3eda811ca95152e293c53c883120593ede144800d074e1adc1e58c310042008c75c86cd0dca40e43dd903f1f6e17842ab9023036605dc18f8306a04716ec144803100120d0481188030ba640ca811c28905e240ba7dbc00d186240fc35b83a70796008422b86cd0dca40e43dd8eb919de0fec1a08fb70ac2408c17e87470f0a18ac8218189207640f481b9045901a26fc4b08b910cee1f4c53f504385124106018902e9b2f365c54b503f8bee1da481150399d72158c2ae82f30b7617c42f085f7207140f65498a8114ee20bc766503b94f22a5454b8a8310623b3281cc28900120d0440190330f9e31e42e9503399de289c6cb9033206f20ac81ac82d14e940ce40789bf12c22e443e98a8d1b2229fa6cbca79152a27ec5418d97142620c44ba45d38566174c0435031952e29742e28a76a04f409c52a4afb8cb22bea817c1cb030d33be6778a7d0c8229ea816c57d197940ae52d85c514e940a65f6880ea04f171453750258afa29ba7dbd025083e3eda812c56105e6200a3bbc7c90eed408e2ae84bd0796115c1f7848ea0431f34288501f8b1e2154753501d804a109c6d241418282013c052501b951215cc53250198042008c19f4f5390aa3d4a80bc6b91dce2cf43ea4bc189922f0280ac1a705860ad2809c1b90e9a1a72236c1b708d940462f585e700650b7e42a82de9de709d4779500f897a22a46758562a01b31ec26c84ab14a1402e1db8405089e0e92804c0251612144a803c19b1e85401622e8b089807129460150038a523fe2800c28110e13ffe3de82b09ffb068c15a48d1810223426efc0d71bbd3fee6e18ca89f9720d47e54fb98c9a3ee27fcc64d0d8e3daa7fbc87501bb228406e4f5f8a323d7a0f1c26903c53fd612787a69fe722dc43c4fe38ec63f8a7f8c42f1ef53fbe41f88249fdb00642044feb804a0f242754fe99a16021c00f81ac9fcf2dd469b4fe58a5a3df42774fe3908220927f0c3dd0a193f7e2548c808b2711844238fdf06fe0dec08d82d3004a08bc18283011a4e04e4145859301ed3f7e2308233004a045474d830304960a24393820e9bc71d446f14fdd86a620827edc82f00ad144e03e82ae8a1b1434289479d8f3a1e3c11d4b0986662c227ebcfd70abd3f6625e8c2f1faf1574075842700493f564bc8e1a996b2144644451b8f8e146c65a4fcb985a3f2c7ea4ef78a5e3bda7eac7fd0ff616ac19d4b47968e2642108c22d04213f4e16387e69fa30674346496b8e9225ac62e4fcf8b4a359a7e6c19b05593f2e39e833a9f9306843474c2390821edc7e4876b0ed200cc1a98c22840f081c0194fc98f6e319c4108fc7829617b47a54fc58ef220827e1c34f1042208c3b48fc18bde00ca7dfc79b0c5d3ef61a580329f770c8c19080249f731b1c5ff4fb790063ed6197832d00493ece7d98c2d065a344a7d9c8351d513abe4248eae95eb18ec629871315e93ec6089865e9f5f12ec50c4fad856e0ac46e64fab8ebe1d840194fa99f52196c32e800e9f531c1c38682571f4f1d7c01949f19f4e27c435e8a7a9f4f1ae435f89f29f4b2a0435f89f89f4708946234be589522f943eb4fa18d9a1d941ef85b29f3f29ac7328a969f3b18e435c86729f37166c2cb80249ac718ec6b14f99846a06c27cbc5f70bf200ca7cac5bb0b7a33c44114f938f6a1edc7b54f91909e32227c7cb311cc912e625c88d69f1b01f416289a89f1715f466f47338e661c2273bc77f1ced3e264168eea9f0f121c26185651672157408a8f2c9f0b3e0c28784bb098e) (ReplayFast.packedGroup 6 0x425c3e7409f80aa08041cc839707f2423c04f845d07fa0fec1ce83a702963a1c62c8fa7153d3a1e0a583410d6e41c47438032a11f0d541ab80330bee1da424742018dca080240ac14b1029422e3e68acd0f81388e7118a548403422c1e3809f211616642c7908f1f6e3e6c274805508ba0d041d386b70d9a0d2c1a6832104e6080414182f30456067c1838bb981e6003a100ca271772080c100905697732ee48218a1f1336257c81e50978b16143284ac289035d424e3de865d20b9423e1a78054a09317cc82442f385060bca845c09f210f1b5c60c42f9828e00ca177c2f905de08ea6d0c7cf0f82180c6d04743908e1d0a83fc013147940e62ca8024a02b29342548a5c9c730a146d0c287001d2f76526836114b92c665268ed914b9207608f81210565205e01790868e032c2480a40558dae01521b3c36506ce18ca1b0c92318f5015602a809f06c2154483f814b0e023e6c1fc814b06b2205c40e80ac8e03117460c8ec9001a3684019436186c2015404f83a707f2422c1dc90390e01080610080330cba2c62380c5990b1e12f41a086b70dc21b343728fb70f9e38e43b0835902861594380908f002628a48278a2d17ba28c271cc58f0b323edc7cd8e0f206e003c01a8989002628a45198a2d146228e47998e38a11f267c301800ea0bb01640075039813e01541fc845d0eba2a7c1e58f9b1b2f2104056436187de130c1b087cb0be60fec285436180aa027c1b0814b0aa241fc1ac4361898601541f783fb0a1614343da814718b20d6202ac09f2072163c7cd805506c2052c6cb908f0c0e11fc246905ca1232c24157508f86c217c40a5809f2072365c019825d07f241747cd4d9786c216ec02a809f207216642c78341074e1adc6cb4ff584ba3fd21b0d03900aa12f41b0881506b1417642880ac86c3027c81c858f07f201547cd8599074e1b8412a825d06c21b3467743618d6e3edc1a086cd015a2ee450f836120ba1e72843c03106b1015602a83f9210d015681c84bd013e3e6c1fc8055211e21043b480aca11f00cc40ac02f028633ac2b24055813e40e41fc859b097a00c4016825d049e33ac2b280f5102a1b3402a4815902a1e9a81cc09f18620fe460c800b099241ec81c856502962b3c8478033091a31d61398c74a11f09741278c74a113259456d886d134241d63e98a4b18f6296a81cc09f08ba0ff41fd8ec918320fe41f78c3106820e9c35b9089211e052c81c9075006540e63708e87849e0974018814b1d0e181c30d87a69d0f096412e85bb06821adc2ef8e870b723edc08f811b177240e415b86e501a636e2847c09f211730642648c31001641ec2b25089801641ec2648565210f052c40b881d0bee3fd4019507b822a050c07a50538f1208ea04fc6d7013d0bce19482b2813f421c82f905305e6422483d809f0772003a844c34b20a50bce82982f3013e2f0456e800ea10f414c179809f1862414476390872112422c846c48d0065422e383870b0f760bf42b1508984ba2a7c00750878aba15843dd82fd0e19414e36b9052a103050c00784cb0abd414e829809f05e6420482f8359013e0bcc840905f20a612f4842cab10065420e25e855f20ce4132829c09f05e6420482f84bd0062097462c8a9f0f6a003c1fd83ef07f213bc8338049185e2c5c8298607049e097482c50819862414483f803320d615746d0848d1d92008c7ba507f84ba371c7ba507d95ba40ec2ae507b80661214763c4cb1d8d324658482871921192e7368a3504f20c443258f0aa0e741fc7db42f38dae0bca63cc0ad00491f7e58482b285e7027c1a086b718f212f482f9073201e03cc17980eb05f6200c81d855d06960d3c83e907b20fe181c007848d08fe0ef41ce80250fbe02b283dd07b20ff1784019507b8b7641ea83ec5f1006541ee1d38d96a0770e640074f339e6627fa7accf591415365e7db8d97101e26fc4b08b91207541e631d8a36a0ef2a3c3a48a88a0e731e4807814320ce12f48264c7998f2212c3fd5057835e08ea63cc09f18f2415c370834f186241441a083a70d6e41cc8388032a0e730c456e855d0992003a82bc34b18f140e682b8d93101e26fc5c887d520711f7e3ef87c098f3027c63c8c3120a241cc1ac50758dc241c2839cc31006617dc835855ca0e316ec2f08d97206a203c4df89bd17222dd43e9906f949629fc5468a931f1629d263cc3f904ba093c63a8c78a0db3a4c4014c799862027c835856318f21572833c04b207d31e601683fd07f641ac127825d00620fe41f78341074e1adc3d38829102e1b3437286e119de2ee482c903706d60d84303906d0a221ee48338f5f002631e44ff506d809e162c81f80d2a0d71324834c4cb001d364e6c98a96a0cf33bc1d386b707f240dc156818920cb3b3450f505d83123b327dec4570f4d04be0cf823a813f4174097809f20be3ef2831c9bf1722410a82ec09f025e417c82e8032a0bf052c0a18c2ea0bb417482f506182c6009282fc02d025e12f400483fb09de40fc807505d8cba3162097c6d7025d4156102818683230d541ab8032825f04bc04f8c310322052c7de41918ac203c47de412f801a00240c887bb0cfa0f2c6188021025e15720c8c6d70321413e00990431471316612e82550e11064604f83f907de00341d383cb18624144010904f001200cc07a825d0ac21c1c82a85630f6e)) (q (ReplayFast.packedGroup 6 0x155c75c800e8aaf015401b86d70d9a155c25e83cb0046174c37281b309860fec61883f9094e0e9c35b90690ac23edc4b245618ac22bb24b2ccef1db242bc824903d12ba2594438886d20e2418414790b2a09341244fc4aed8f7e1eec42a90a11b55155e26587bf0f6e395c007855715da3e5a69ac20b0611174e01b80550506174c85b845d09d23e6c1948d3505e542de1fd90b6a1771d1c66450b987920bca85bc5d3006e015425e84ef00f6020c14183c306520094180908783fe003a2e9d0870ba542d62be8a48a16736445528c529b5700cc82a8dab049a1e9a857ced90cee3b348448a4b152615f453a4ed99db22a022e9c6d70796008c010803700aa42bc76386e50ba60a0c0d6817717a1158607885e50ac1415682a80328ba70a0c18f85d2a1631d7480e50af8506114461883290d0a0c0464e82f301e61abc0ff903a9b1700c46c550ad897a051427750ab897a05148078ceb005e419a01bc6e1006d42a65c28a469923324452e4b85970a2a22853cdf70d3d42963a48cc6a147130c2ef855ca143178431550998ac2426407a509f933626645a58b41101641c43a48a8914ae291c72f8a70a0e32a3c52c8a731cbe292278cd0710e922a245238f1914e141c68388a8ea133132c2ae5097947628c42be8a2aa04738b4811502ba0562a52716ce2d149d4256310837e9cb710b472d509384ca08ea72cc42d1cb1420e51885c5145941965218a53140e22fc4ea41f785da0bac12081f6a0c3280c5008e5f140d309e2fc802f00aa395c3db8c270abe1144675875d097141160fe80249d1b1d744124dc7823a3a326d0c0770fbd342e074800e9923294c2be8a3e903320642ae40378dae00da5c2c57d14e11dd616182b089671c1c12b870c883b0af44e543fd8eea371a103ca5d149a284445f89de83fb1dd40fe870883a31de40e186b4825f209c027855c8197068c15640a39e16281a027c48719d500de60a803700aa0e9c35b804f0f76129c3df84bd0986132c60c83cb1862008c36686e50e0e1c346838f7b0eba1e243af8177040e028c2f2909a81473edc259902301460e040ae8d0a81470adc3a38a25199228642e28a1c809f00dc02a83a70d6e0744027845d07f630642748f9b212a0fbc37282730d9a12cc58480a301961e141bf8c0d027e04e4849850d1b41032e2598e0f001e32440c4822b0e1218dc1fe40a388ba2c2460c8f9b04e6425401b805501461e141bf837b058a3a2a051c45d161230647cd84e91c1e032c21685510aaa2e1438487b50f7a411446b80a320b9032e6e3870b083a3a443ef404f83a200dc1d386b7009e049c2138c310dca0fec36680cb0f121c0c82d84b3025e13ba82dc15f1d3904be041807b16120094097800e819700dc02781270d9a0fec21386e5186207441d386b7097230bc27785e50966020c03d80ca896712cc827cfb7002512ce51c8a3313ce3ccc51d89ff146a28f415d84b29e5b0c4417643fd9f6e4194512404f806e3eac01b83f907de0fec0e8804f0786420c2778145085a26241fe87090f6a365c30388551d3a02b48304d978a223016024800e87fb13bc0a2842d13120ff45c2c1fd0065262632e82070e11013e1e58c310042008c2ae85630e0e1c2c6ca804f0f6a19741068511006209b482d44b389662c3225cc0e501de032e065802489672b8c4a043fd804a01e603c800e828b15740a2856283a300dc3ae81d118323e6c1fc8d9683a300dc3ae805515620fe442088250f4e17e404a40cb9c1e003a05bccf913f900de1d386b7019602dc25e84c3099630641e583f918620fec1fe86cd0dca305401081d10b762e145128a29213e00dc84f90a3213a0adc60241d18ac203d409c862d213d02de60a80b6828b051483340b781960e9c35b90a10b7612e484a85df07f60fe436686e5144a28a484c8037905218d40a7816519de20ac51d8a8115122a3c4fc8a5d13be1d2415f87d9133626844cc89a312be25b45a08bd90966227c33b8ee710220f3c1e881d1068a37dc01b80b68973428406583a70d6e3edc1fd83fd0dca429479683c3144a425c82787d5056e12e44c48285001d3cb61d390a51f6e30641e58c310042158c51290971b2a3cb43ea804b056e033a852cfb72147289484b8db90fa925ae4b58a86a143032c8508855212a426a850c3a70d6e427e7db90991449427684b87d49b272a0c5488a971b262a9466f4d8f905629fc6c78a8ca1370fec1fc862aa1331f4c84bc99b12be289c6c6cd8d143d423e54a8bf51b2536365118db51b19032e02a80cb0f6e395c7cb876b10822082824c1951421032e0658ac10b323062065c3fb07f2425c02a884101963e5c3b5814184da1e9a065c84107f60fbc82486e507fa3cac72b882507861ee43b587690f12423c67584e90aca050484c803302720e0406582d6a1332c2446b8d2706fd425e2f1883f0c5642562c78c18a11f1574841802f19d542364b08b911b2240a276cca7f148a29548128ed8a0e3292478c8a72872f0b1c15742ef84020bba02ac6e100a90806141909480ab01541dd820085fb0e741cc84c90e1a316454f82fd0aca052c84642fb8f9a142a02ac2010772015204fc2030e19015660a86cd00aa08041cc839707f2423c1fd839d0992027c79582fb0ac92f766dc8fa710562f727d3ca4f06c2297a743c48f00650bee17d87c11ea6) (q (ReplayFast.packedGroup 6 0x31d202ac0370dae30c4097845d079613240ff83fb0aca03c4567832d07f20fbc02a86e50ffa1e1417a870487f71b8401b86d7025e11741e584c900160fec1fc8c3103fe3cac2b285950c3a156407a81391981156602a812f08ba00dc36b83cb099207fc79583ef0c3a30c42b280f10ab220fc019862d8ed6209230ec12f08ba00dc36b83cb099207fc79585951862159400583fb07f2187407a8139197d187630e812f08ba00dc36b8ec918620f2c26481ff1e561654012809f07f60fe42b383a70d6e1b947a9862d17ba2892316cb192112363230ec12f08ba00dc36b8c31079613240ff8f2b07f60fe41f7850d099215947a9858a87230e44012461b8c520dfa30cc2f3050608ac33e45598ed220943cd848e85eb07ec7434037877204bc7cd845d00aa00dc7dd8acd06060c040799086835f3eec1018d31035e09cc7dd823a83ff1b8460a812f08ba2b2c2ac85b90242046c54f8055074e07fc2f98fb71cb20bd20ffc12f1596156454f81ff0b76159c30c85f70bf21e7230cc3a70d6e3edc8118b1907763b6484486cd1b22427c81445598bbe178c097845d0b2a009430e86190c36363c2f28acb153e159c02a83a70d6e099c3d387471cb21b947378d930ab20e04584830b056e18b47494d938bc6177c2f285bb1632364c40589bd16ea1fd418585589cdf04bc22e8d8f0c3618642ca802504ce1e9c12b855300aa396e7dd83049cb30eec0ff4b7996f21f4a54fc1ff073a0034097855108ba0e9c35b8a9f1576396425987471b1e396c0198acb1cde3dec00f822d1a0e16e2749cfa71529341e68387fc9cdf17e42dd856704062b3c7db9023101626fc4928b9120e92c6658c8a9295970ee40ffc12f00aa00dc22e81ff0dae0f2a0ffc5531f3607fc565887e83ff0a240ff83089cb717c42fa80329b1f17845a3c5e5006525ae50e857d142d257685a8a7290270a0c18f82c704970c04125837a8403004c51d412f8dc204bc1cc84c904021572316c62d14722a4c53f89f7141e2d1c6c7462d90561f6451d8a111502412478b45579f7e18b2100c12f0732132400582010aae158c093906c8aaf155c100812f0732132400580550ac6049c6ca8e931026043c2ac8fb690071f247e2455780aa04bc1008399073a155c1dd84c90ac6002c6ca810f024e3a4c1d382f59cde1adc17a455990aa178404a837e85eb0adc84e8a24845328040ca89e8840308041928803040304bc1cc84c90ac603ac093822912ba204c1db9073105209b42ac8055004a3eec17a86e5040125764098685077e0bd401248138bee1e7601983f9184d0bd68398fbb1cb507463e481d0845304bc26483990ac603ac1ce8557045217cc2f181270bee00cc1fc86cd05e91c16100879c85eb1c141ce83a70d6e33bc1dc90af03120edc3b5802503f6099c3d3823b10260bd43e04705877e00940fd86850ed6099c3d3823b10260bd417b467d86520c02100c201060108a60978399073a155c26481270ac608a436680eb0cfa0edc7dd467d80aa0e9c35b83bb0cfa423c141830103da0eec67783a70d6e1c145498a8d150e29fc6c887130e9225744b886f68e0b0a0c18083b70b760e9c35b802503f600cc2f885e10772427c3e9467d8dca0eec67785bb001a0e9c35b81af1ebe0edc1dc80250f3a07ec01985f10bc225aa114c12f073213242b1812701d601543828283076e0094194830103f608a433e80328e0b04bc1cc84c90ac6049c1dd80eb07f20edc37280251f7600340d787050066396e0fd90928e0b1234056467d88fe12343d3455983f6095c7de80248aaf13240938e5b096600ca0d9c26903650bde33e87c082ff1f0c41c8d02825f1b847d48055006e04bc0bf85590aae0bda2acceb90ab234d217bc2f71e3211463de85590e090bde17b845105ee1564565830904060c8c0124fa9825e00dc02a8fa91a630a246984fa982fe04bc2ab803700aa3ea42ac8acb06053ea676381271f510bde2b182f70e1934d61448d3482ff1b940bf812f006e155c7eb820300aa0c841808bc50402414a0bfc037025e155c7eb82030cfa1c243429053025e00dc2ab83211fad04be0bf88290ff605fc0978a271b5728a42e9c82b144906ce0df825e82ff05fc62a8036830b27cc3a489f482ff1b9409786d70ba600dc2ab904110c2158c07581270b761b347d6828919de01541d386b71ebe0fec1fc81b3060205fc4ad81ff030a415401285f10bc20f0c4b5d0af1db2427c824908d0fa626c45468a751f16292a0d9c8610ac60bdc6778f5f01d6049c2dd828900120e9c19081b3004a0f0c04490610f6a061c0da8dab12d6288a830c30b0b761f040c0906120d217c4019826d04be1d1c40589bd16ea41bc831880aa0d333bc8578ed9213e41243e990b31519418618585bb05be0dc482c8747144e288c40590b3137e2fac53f5041806e3eb4144855700aa41840ff8321060104be3728fad0d9a0fe40978f97184f1dac4208140825f00dc144855700aa04bc83087b503fe3cf46134fad806e155c83e88611e333b1c0074dab861616ec14487cf1f5a428c5148f191991309e01b855705121f0461390410bee204c1fc8daaa0830a242ae906119d607fc82050618aba157c228903d81d60092576c0f106111ad6244848d0d692596144865920aa15860e280328aaf1b8401b8c55097a1b5c61884cb006e) (ReplayFast.packedGroup 6 0x1a7c3fa861d0616281c007903980960aca814c6b700c230c431c87d513322f6466487550ea62d044078cc705c6385e5138d9f93322d0440783411336257c4d1895116ea2e4448182310d3e18745038b3b1462382c5c5c587171530c603082e30d6e12940eb8c31056e367c2f285e117da2154252880b101e1d1c1a08de102c602541c04d9f993e26645a084a503ae40e44054c3185c612940eb80610d6e30c42ef85e50bc2367c50b4de19ace31e26e5c76104da0d2c7a2837e9b3f1f544d0896d20a618e44cc8bd9168233245df880f0e8e0d04663803310aa09b47a2837f14ba1a7c5848a0298631adc17184a503ae018481c8cc896770ca4141823f86060c040758de080c330540308a20847b08fc57c823d048a07524c5c8811b3e2afa27cc9991682266c5ba84a503ae215472a87470f121d7c3b08af900660d040af837f1c2e18c20ebc72900aa372a030d02305c61adc03089e913f213e44f785c90b961f4c2be899b134226644d18b75120625b45a089511f123bc438f8aa91102075c55e8917131513e64f486b70fa6129430586390b761adc29f899b1332257c5a080371b96215472a8c310e8e085c59d8af880c31adc3e984f920461adc03082bf142e289c4d0896d20a6266c4af82311336240c4d1895113322d045ba8a1d03af17242e5857d1102075c3fa8d9f922e367a030ca271336257c11889030d6e26844b69053134625445ba8061148617242e58aa911022af448b858309261fd4083861680c3266c4af82310d6e28744d0896d20a618e44cd8b4b0b8a17242e580612052221227cc6b70fa6408c31c82e31336257c01b84f9144d414e0dc87551dcd4106225867289f312946e586b709f2266c4cc8b410d6e257c118860b0b7614fc59d880d20731d1c72ac4a510aa30c439580ac986300940b18c309bc3080c0124abb8406383c55d800e9b971ca4213859108c513e64cd890313322d044d0896d1de2257c118860b0a7e13e44cc8b41101a1d1c23c84a51b9628fc2ec8aa9157a03ec6b38855015a2a7c81c4dcb93322d0440687470b76378227cc639134225b44cd8809026e191434d84750bb600ac44c84f911de24dc140834692072dd44af871d1b963e7234fc6391336257c3258231134225b45ba81951dae19dc55e887510f20eb4481869f1c42395442f4b3b8c72266c4af864b13322d044d0896d1de22dd45a58809026e1a6c23a8b3b0bb540e6012842708c540ce22487f09daf0c6476b5029920a1a7a6f0c855094a147c6f0862b0e562a7a642c5810e3a1fc233ec4bd0a5219f201bc6b7074e321401b4cdb84563c12663ce0317ca12a409a804109f600ac44c88ef04fe0d1a30ecf890afa334c014861c85c70b8c5114b3b8bb22aa44748abc80c3172c03048e98b0e2cec3fa469f800a06dc1e9869e8c970ebc38e867285c7192c36b86b705c627cc53d8cc719b640a4146895f16ea358c6c88cdf18a6064c223810d17da218c474880b101e1d3c705831a998f29ec35b853f0fa6266c6639029982a2a22663c5bb12be2dd44418d631b22337c62982210ace111c086801d10ea244c5778af71bc617642e58a5714e2147c252903295df11c420b42e38dae1adc3a4902305c6331c60a89f90fa6266c4d0899912be2dd44b68b411ac6364466f8c5318c63bc47368221088e04342a642e3a14a216467787d3134226644b68b4118ba318c7368749026e11d444181b9005622144778905068e0e3c1718936871f11d427c838f07a50b8e14082e31bee0e3457750238dae287a804c8551f8b05946014fad894a147c315464b982a1b5c35b864b15122a0454789f920ee284415d87d51992405c4d08999037225b45a08fad18c5192e36b86b70c96288a7dfc8ff07613ef62c78ea69f5b39b423a8137008623b26f0c855094a147c2ef80ad153e18aa58cc7531bc1192e821864b1336257c58c89f3141629ec63ac1951ac52c66821899b11062dd46e68cef0e92332458c85bb143e314c3898cbf06161bdc3df8c74997f220c5ba8cdf197e2bda7d4c3d9001d3e9e51a8749146d271603d8d5486770cec0d48acf13890cee11a872d0c9e068419d84271ef527064bb89c0953714c454d4f658c861a6a54dc4bd15353d7e28a83f50a1d3cf608a85649a0f12f40418d069e5f0c4413c82e89e330aec15f89c88c97410c4cd899917222dd45a08a1513fa288c325804313c93c5e38c8b889e073eec78186ff085e0c1c72c8f649e073b1c2b187bf09920c1c105800e845f0c8411783009db30dec1bf816105ad3b2e7cd8c2e9d271dac136825e95cb17dc5724e878ed21e9a737c4990f4d39661458eca9b273c0c0d48ace97c72f8c4064d079f3613ca660c3d9074932fe2b3840d0ab932760798add10fe0c0c2b28f9b153e048422985b898eb07b41804c31953e2f7631883ff0c5d2c661a0906310190bd64ad82f503552c56162900895971d8458a4a9f8b2240e23cecf3d03551e16216875f0e0d1c161a58ca68cfb163c275461d9f461fd22acc42900650fee0118f2e87f332741838255041d0fbe4158a26865b1c6c55f42f5846a0c120ffc2c7130504be264803301e2159202ac6cd006f04bc22e83fb006e2d545634037806e1b5c618812f08ba0f2c26481ff07f61594005859f00aa03d4016802f159e3b2417a8abb045a341a17ac3f90ef6)))) (q (q (ReplayFast.packedGroup 6 0x34b61298d2ca00314c42754ff18f62136a464c41f08460fa219ec8c9067925160d1802483c723440f183b91c71078e4688ec1200a235a0dfc1bf03c5163600e89450b193f6610581869ee3045c08c82ae9a571ee46958e389e8f164424f862a9d0718e44cd89a11332268c4af8b75126e25b45ec82310c963e741408395075a1fdc18a8e829e8b212c402838302c22eba760c5311d813bae7818874872b18e449b827f0502257c325858710ea242477588571b220e52781ce212002215a77ec587188d01860308a289dd70eb42688937050209fc42b4edf931200cc00782091cb13b2e14483069bf7052c6fd4e1785fe0c0a6edc2550605367e13c887099d309b43b08f44985b258c647406180c228922ccc599185a37f43fd8baf19d2044c8078d54998f33946aa4061982a018264fc4a9142d327639f8337100932367dd834b06fd30c64af8b971bb624da1f7c009010d01861f7806085270a4c5f34bf5946209e45034beb8d6e2faa5f6cfbb047d2c6614984dc8c3b2aec30e41d78946075a030c6e500c12b4e773824510191e46395879095930c9c0d1828305592aee38f83130fe52a963ab8874931319743c2898900652716006865b1fe126263b08988931721545e5496f9462328c503491f850e40e2477c28b193a3d1c019488b9ee20092442c0eb0ac91e4619382710406068c11d4735806603c443f8eca8d3719741448ac88bb7057c01944f99d7234c42138fba88f30a2c64e4151803a2af448f815088eb1d4c1e8869a82a32aa42498150868f124c307406180c2289217fc34b05c70d3401941af8e3a192c5528eea826b3e6c7ec4061a04601845bf82e300c2050409a872b0f1e1e446b38f9b035e0bbc009834705fe28d21a3c2ef00263e6c388863905fe27fc4ba89e685ff03ac78142ef9f3612f46838083209906be2948635022e222a09aca210d6e0b8c0308141026a01540d782ef13f227bc1a3801313ce418c405880f0e8e0d0417f43479dfa266c4d0899913462e44669890312da2d044a88ef1177e25bc10b8d0700490bbe0308135035e0bba17fc1411f7608fc69887bd05161c1c217800e85df1adc3e986b7134225b48298a27143a266c4af8231120626645a08bbf134625445c88cd312dd06be02a867c826b0b8c0308141026a28820a0c729084e12841e1859708c504d617180610b761adc09a872b1f363b2c3578bf50c7200dc6aa413580aa1b5c17180610b76407c35b81410fa627e44f785c513d614642e585c9097a266c4d0899916ea240c4b68b411de22aa401588ef026a279c5c78abd134e085c012413596820b6409a8747068e20320a0c6b717da1adc3e980550c721b5c17180610b76407c35b853f133626844cc895f16ea25b48298141035e2024322869b144e08c44818475026e00ac44288ef120a0d1c1c7861d10e2176c1408898835f266c4af8b75101a06bc009820113fe28c41188d5b0b962c620d7c80d0e8e26844b690531336268c4a885bb09f2159c7cd8217144e11e45ba89030fea28742e5898a828316ec7dd81350e8e20341a0823f05fe2b3209acfbb0b76050409a8fd904e6080c7079056826b3eec7cd8135035e09cc17744f9985e2f044e28d55097240fa0a0c5bb06520a0c09a8edf15763f6209acf9b04061cd4385406185c61b5c030813514f630545448a470d6e05043e98a71170a266c4cc89a317222dd45a0895119a63e24405880f0c261c7438f824912dd050642a8c9f1336266427c814116ea2d0438887930efa203c3f98f451879050642a84a5133213e45a085e50bc2202c0198747028104d660a81348e6b1554183469f884e1284231413580c21b5c17186b7026a2914540869f14de40943e9899b1332268c5c88cd316ea2d044a88f890fea202c5df860f044a1d54222896e8d3f1adc64684a503ae2d045ec880b177e203c39a87470eaa39542ef8a550952331c34b84fa826b018417186b7026a27a44fc869f13de1f4c4cd89a11332268c5c88cd316ea240c4b68b4112a23e247788bbf0e3e25ba34fc9e90c721adc34f8bed0e6b215425281d710161d1c6f0859502c63a7429b8db88d3f12940eb86b70faa33244cc87470ea61d545a08bd91caa203c2ef8cc713d504d661880610d6e04d45268a430fa6266c4d0899913462e444af890312da2d044a88cd30462414c5df896e8c3b2e3c70541358d6e1f4c34f82bb056e30c431c80610dae0b8c4cd899913462e444af8b751682254401b880b0e8e04d4010802308721ca421384a1203a118c3de865d0ace06b4513861d0fea2b4c503413580c21a7c15d8c3105c61adc51389991682203c1a08bbf134225b482986391336268c4a88bd916ea2e44481861d140e367c59d84a91c0613ec5188937026a010413f88988d3f30c431c806105c61adc3ea8cc9133626644d187470ea61d544af8b4117b2254401b880f198e40a470b8021004610e439484270942407423187bd0ace154c34f8a770c22183c09587348d3f26645a0880f0682266c4af89a312a22dd45c882310d3e1fd430e830b060628c482ac3151c15385e35b8e16a0531adc36b806118621f5431c899b12be00dc664874705c640a4010802308721ca421384a1203a118c3dd87bd0cba196c2b38565035a289c31c87d513322f644cd8cc90eaa1d4c5a0880f198e268c4a88b751722) (ReplayFast.packedGroup 6 0x28a2814ca3520522a2280fc31111513cae5268a2b203e293a4e2c1d707f62c7c16387b50f6e1f1c3f58f2b0a7600648318d670b720e544e284a120d30fa420250638666047c19e4c0f908e303a830ce3109b141364228bd5159e2eea820c2b9139540fe12c81cc9bc337844ef4f719ee20df20ebc6e103ad40a65458a71203f20b40094f8782ea003a714ce2913d53dde7ac8a129ebf29243a48a4e83af018401b81d70eba20a463383fd903e1ed41fe88291e9a2092491ca9f1a0d13b64918c7083af305401b8829144a075c2768f4b944e3a0e4188a1c83af018401b8a250dca20a40eb86b70a7e1b5c5108a27106220a450e8a19142a36d450b8a1f13ca12a47418fc51b721f6279eca7110622a2279bc57d1e6d3c160d4868e9dd7285c4fe8c3f13953b8e22390409afb210c7504bdd8ee635f25adc48b1f0d25e6216897889db163c5ad909b17ba04e427640d1827a051c0684ed98586424256bc42715ad3ab61a980329cab09bc1bc44ed897a163c5ad852920ce13b26f0ca4d14ba310450840378dae00da2ccc8350b3136863b58351104911e626584789b23193c3c24d2987020df4139833e9a0f157c3188caf827200ca617c4530ac91e4e6178d550286419a3c7cacf0e7e3ab21fec42d072a3cf455842ef906a1d7439382ef103d00de01b8a24872b359c3c2436582861cca0bdc7cb1a5100de50f806102f61adc1ca85e3182a00dc1a78a230fa61e4c4cd403780c20e5401b817b19de1adc51187d3094a1b9442085e303ae266c4af8b7511061e4c513835307fa178c35b8d6319be314c0c48567061618ac5ee90990a6e0d942068db915ee28643a3881f0f720ab405b8be504510e5660a8061072a0d3c01b86b70fa626644cd888316ea257c0bd8cef0a7e288c3728a270f1e358c6c88cdf04ee0a0c11484d110e11e4e4208e570f6e39545134395982a00dc35b806110821f4c4cd899903ae05ec677853f195e289c35b87d313362dd43c9899917b226844b6895f1346358c66f8c5304420e5450b4caf96ea2d2c4af8a4914b22a3c53981e120e228dc32584a90fe20eb45c786670e3e09fc7754037943e01844208d070d6e21640308da1195e21042cc817b19de257c01b8a2716ea01841a784bd1082337c62985670616378472accbf0e8e20926d0c6b710b201844208599144e0184420817b19de257c01b8b75195e337c6298da10ace0c2c6f0c5f70bf200cc030884106a209b43cd837b06fe36bc0608d549b432dd466f8567097a32fc3a3869f0e65341e2f18fbc995f05ec511479f857626423c9ca3f14a63e2c52e41d78be6075a3c7ccdf1b22314c3898d63088e0c2c0868221060221d40f689090dee32bc37c41e192ba2a3a0ebc4c30f961e7c7af8ae51cae1dac17c417b80c21d740bd81d70f1e1e4c39381e11acd0ff62f1859503fb058c31841e180c21a7c38886b703fa17dc1fe803306a220843db87d313362dd40f0830b13131fcc51341e186f60dfc76c810f03c2158c37f825e8f3712f46e3904d1aa90ffe167838087fb046c0908f4d06fd07f634f8c67104a0d4484281150aca10b401941d783ae01843ae88410d3e07f425e805507fa2ac40198c2707fe13aa399c4bd0abe419c27943fd80c22104399875d0d3e166c7cd8de109361e6c2a883fd00651e6e34f8f4b104907f637281fc8e670084011879a85df0bbc39941fd82f6018435b81d7182a1d74420869f03fa3954420879b138a1d7434f89890f3e1ed43db87b90e12410c7b9820d1a16266c4cc89a3104a309c136800f16ea2f644a885bb0bc612446e38059011a341c5268e0314b9341e4b5891f8c1e25ba0fec75d10821a7c056849b207e1ed40fe803283af01843ae834f1df6075c3da87b90e0e42c42138323047d1cce5678ac088a3129480f863085df007c3ae87b50e6608b456341d780c21d7410187090e1610b40c887b508a2395a0bdc17b03ae359c39582ee8cfb007c68341d780aa05ec030875d028219f454d81d7003e210434f8b0904e602b40b3849b1e960dfa0ebc2ef004905ee03086b703ae1c443c787931ace1cac39487d313362dd4372817a867b1ee4157417b8eba1a7c19e891f1b423b8c0d6817b1e0a1c3c21680331d270d447494da18d3e368472ac82115ca3d2a6d0c7b70f721f7c0888dc71036157a48fc56710331fc4513479f8be62b820ebc0610eba210434f89890dca075a3cdd0b11eee009234fc3530bf220920ebc06103ae015472a869f16121e7c48f80191032007c4e2875d035a40a43848f730f36003c3dc8da0a05321043da8ae520c1247e00f82c500fa0584831479f80aa395434f8b0900c221043ae8de10f3e126c8149061004a2c243ae87b50f721c240fe822b123e021c3ef50619082415e7ee903f9e962082814c2c507060dec0ae8f4a90330d3c77d8b3b0f6a1edc21388188f37018472b88211a5236643cd9028923f132c48f80330bf2157a1cac4a9204a2e141ca90969cab075c030833d0eba0fec420903f20ae048408d8bcb1caa1c243838551104a41847b9506390822f2c15a837d035a41861a98988a0af0fec8588f770b7140fe1a788250aa62aba19ec835067940e604c800e9eef1ed42138f76a05314f42014e558f7a19740d6881c83af01843ae85e303ae395280fc10f0abd05160a28d54a00b18e4585841b0ce5)) (q (ReplayFast.packedGroup 6 0x202c1a087470d3512ce21688850729004658e8010827f04fc51240b1908202c45728f971e9a34e2058c8410162208a082c64f020904fe259813e88ff00a4514413f827e32921acc3f70d1104fe50c904d144e1b8450b813f00223ca46c583590c0e123423f848910a20b1c2dd8b1f1e5a35e43d087b904e6391456c8eb51e66117c1858f71004904fe50b88511e5241341638011029604fc1be830b1432289c00885bb15b23914799ca1d0afa1fd44d889b5124a24c44a88c711c06184405489ca9e530b1c37088889e4314ec4eb4ca5802227fc60a8a111e4222a400986e31e592b7e5a58b75126e329456f4f0790aa09b439287610f4512ce2598a249cf70b4473d4c0f9e3e1f8a5fec53517f912ce78384b3163b178472286e10f6714d42528f690dcf006475f44b39e0e3ca460784b314ae291c5388a35051a2a247908a8b205220b437387b289670a3431c86411e42303c2598a33146e28ec36a8b1c896718e43208f21051a305450b86e11c8a3cb4259801314be294c4168a5c8967305414684b30daa288c58e8a269e5b214416882751af2181c0a58d4a89672a04541902514de275c41684b2981f1d0c6078cee9e533ca47834f2786a23c9a794ca15182a3c847948a169e5731044f04f299432287451384a920da23da790c5f70bf200cc6e0c7c306a220e469cc76b10411b9e29d80170dce37043038149027e34e262cc64f0e4a3162670c6e10a76338278ece3f20093c2613781a51b053c1e0088a24976712845d94ef180d6136a014c82d005121de3a888769d6320bc75849039056240a769c60b1fb5164e2c98d889a931b5c7b74bd586663b4a424c7cb1e511d064248bd51a222eea1dac84d076a1d045aa421f8d76087a30ec82d0c3921de416887690bb20b442e48a3905a228a477c0f311dd06be41681ae964320b46a44043900e010a3fcc3d11641092e1a5824a87f30a0c1fc45938ff2164a769c01f1f1933a635c8ef090f70a0c43d46238c4633a2409c34b10253ade35d90528c33008c30c4e9589d242aa747c14b210139ae32090129cc300347c04d2b8f7e34aa0f1c4bb03c535f62f78d7c9c5f09e47964aad8f9a2ab270ec64d1e11369e35c87d896371f3458d497d857625f21b5c36b1d1d1bce42186f29b4319746d34c9d90963272577c8411b4110f621e8aee9c0f00c47b34417887a105a4a1c7c9128504ce326813287330e6474a4d918472387247bc2790afa23dc6514d83859e3c826a1c72d1c5d32262e28d32990f1c946c84c5b807207da605c0690afd2ede677893697570f347354011982a00425b7c29b1b3e233a008c0110f8e075c5b7852300212d26521882d149d03d648781a703cd00460eb80f5058e00444298d82896b12d462d490f83423ada061c3cd1e3900460eb801101ea0b1c4448b1f01861ed4831865f1a8522263e18e608f6742a44ec84b399462eac62040f5802203d451381d70f6612cc50c47b382ae193c3928d910d1214d425288890a723fb2259ca151442285c05b89fd0952075c0ab88530622272c51180690c821ecc4388b591242243c14f88bf13ca06241d38b830f6a1a3207ac0f5144d0b5629d82d481eb00440eb80f5163a12cc5104b1d8c9e1c943448539142a004c56cc8ab145114e64288f6904ea0fdc3d544b3816e03d42598a31145a411c51e8a37105a17145db44b39432075c00880b701ea214450b84a9096614e429d8f068a7314e400988ab905a287229cc851170609d416887b50f6e27142ae855f1816349c67583831f621a22259ca7914262a442be83110c82418443883a7124226ac61f87f713c21c4416986890f6a1f920f3c1eb03ce09ac0e642278e761a220cbc4b31d221c320abc8530a72381a008c0110227213c79d40fd8a762762008c01101eb1f0c41c8e0501632b947a6401181ea075c42880c300220adc16882d3143a321c7958a270afa089a008c0f5018621440eb87eb022603f453b8a6f148628c45388a79140e294c5fa83110c7212a47048871113a24bc49088cf15b2161c2c2853b13aa41940348ed3121e0a7c4f78189032e106c13a81eb157a023c00888ab02ae02c256cca0718822b6207ec0fd0227075c5a440fd83ae21443f580f501862c743db855f0aba03540898c910a76349c513857d01fa2802089c8510fd641bc29d82751a4e302c1c183810226050c19f8ba1046a079258ec1d7163903f684b82790afa0c445278f2b105a09d41c0834101f9030e42881d7163e0b1c3db87eb0abe15747998c8901853cce043833d19132c2421384550942107c3d087ab04a21dea043c04b0222021a061c33d0186419c0a1837c81eb214407a4adf84ee1ec456f82ae81eb159c07a82b7058e0b441698a1d1912089a07ac1d701ea09d44e2c1ff20e616e20ffc4611e6503d60eb87e50f8e159c83781d70fca1ee43db89c520c616e4230845308b215943d087ab04a21dec017906701ea00240ff49c583ae271413a82d120e241ce090811b070541c66b385b91e6711643d549c59912075c4e280b70ace41bc15b82d3044e29dc5218a31140e294c4ea83111251089e05b8f2b144e41c482389ff1e66089c4e65071a0da004a837c0b70fd614ec8378a77148628c450389ef14a627541889041125141be05b8f2b20de411c4f389ff1e6627348208226a0df004c513906d905a) (q (ReplayFast.packedGroup 6 0x12f4663855e896b12d449b45ad906e16b2316c3550c591cd605887b910822bbc1a788250ed21cd2632c271034607aa1b2c49118f903161b288410b3212f42af88250ed232bc3998d5509d6039467280c51a510a2613881eb046e1e920c8c289006608140c88300987f282c1888a88985f2a04508897513f103be07784ca984b09bc1bc81dd04752ffe420878e8147028c5184b5d951a29fc3898a92968f070c2d94af585060bcc193822b060d2b963e188391bc92b763b18af0915701d427847778bee1dda3c7c35110051416089839f035d03ce7f48982811700443e2808b01e620e469c40f3811600443e2883902fe2b94019408b802203cc3c786570cb2195404580f102960a2a045c0110d961e3c32c87bb01e61f143d988510e862c7c3f287e30ad622ac2f88505011522ae3038d8b038e3e823d9c36f00211e3e07985bb00221f14365878f10a211e456e85e50bea03c40a58b470f7e41ac3f28d6d061234d43d9836d06163eec0f6817d0e8e28a45138bbd0d6212841e687ab0e2231cc45584c915ea40925a3c0f315ba179400886cb0bea3cb40a580f1005a1f145a3875b1a6a38625a3c01115ba00b407985e50bea03c40a586cb1e5a2d1c3e28f13051700b4007828b083d2d1e36587c5001a071c1ed86b095f730940194add80221b2c42887c501e611e40d78add07c2181a56ec479168e1d9c1368c131a9a188464644c99936202a23cc489091a1aaa20fcf3b06110946128824d0d59055e0ab88530a6a102473d801887f7293c7958a5e81e70044079836f909e39fa097c2030e561c22079c0110f1e04bc3dd86590caa15ac0798add06de15941fd8031083e13221b7c0f308f22b72097c0110d961f1457d8c25025e00bc1b74b038d4e1e9257dc0110d961f14835812f0eca044c355856507c62ee2097c12f00221f14365834d05a513262dc820f0242396223ccc2f18c90b4e0d78ba116061ab2097c0110d961e3c23c82d3098615ac5b0812f05122bea169c78f08f2004436587c50ad60b4c017803106df1d945ff42d38f1e11e400886cb0f8a21440978289184a00cc07883030fca0b4c1b78f78825f1e3c23c80110d961f145ae800f099230fc1fd812f07b606ba61fc55d0abe03c40d7839f001d2d7623c8c3f1ace003c075906b16b931ce5248a7314b22c845474c3f938a1dc40194bed87b639823d9c6ad038a05f4576803286cf291452a8a83204e05520d7c6b11b7e1aaa089c48709061aaa008c1af1f2206bc00881af0a6a1a6472286e1094a0b1c3d985e102260d9c5f646e790a614d473d81570dcd2fb629a88530db61f8c3dc87b51cf63d1c7dd8ad9060203ac4ad8025045e38325d1c6410ded0da624e85e10f5209cc1b48a9f0c612cee4078be10fe52c7611b81b095b31edc49d855e84cb0994646472f8c9e080c397870c95a3327c50c4acb953e3f5a4e2c9c501e211e469a800e938b00b40178ad8924f0d3c41148ef810e0aca0d7ccb5035d2396034829e90273d7c523408b851603cc01980590d420474045474385a22e8a097c02f005a03c4007812f041e114c72d43bf908e0efa371c6531e251a866ed830683c31fd43f981e10e2640922c9c26b03d1162e00e88ff076512ce261850b0a1e12cc1ee858b0997159479c855e873b101c1ce8f228967130c285850f073e162c2b241af835e28621c7c8e50fe90bf67188c3e843f0e3c35041af8fa204fc17e81af0506361c18f821f069e23bc66d8300843f06bc16387d1027e0a0c18f82af10a2204c6c382fd043e12cc1838e45010d12ce6c28cda843f0b1c141831f055e361c72286e1010e2c7c18387b50f6e087c66d41af8fa204fc58e8a21035e305450b8a1d144e28a42be84a91c8a164c3a48a22835f06bc510421f982a214413a86e305a23cb44e284b31fae157c39580f1159600ca0d7ca17143a0bf460a87d1027e289c50f81af0b8a28a20d7d06d0996214472286e113fa28a43a187e5056e12a43fc86390afa389475989e510ba01a449089271696249435d8ba71116259c4388adb10d6253466981af06920f3c13e821e8e871ee43da857d095228a42c98747114609cc80e802117da0d0442e8ba68b2723c429cc9bf09f3249477544cb982a214413a86e305a23cb43f289c517821ed43db84b31fae157c395832101e23b7a1dfc5931d510bf63e8813f0e8613e46c3831f058e06840d486d51e2221443da881305fa0fe47b380f30e721a241df800e85fb06a40d08c871c0a1c9417e800f099600ca27cc7d1027e2c743a187d1027e13e450b8a1d1442289c2be88510daa288c5148749105a23c47b289bf0f6a249475987e489f31b543278c871c0a1c94565868b0a72256c5de83bb1f763964019800f069a13e229cc6d50a710bf61df82fd167523be3e1883918e5222e2548ad0899703cc2658283005e3e0447782ab1cb235b444548ef81e6132c02c8d9b11dd3e06039809700b1222e07984cb05063f5c23c856505e2109c4454bbd8e722ef27b8c64f050606847ec4f6f803e06a45824f678652009407583f89ecb12a45138a23144215f45f48c889b27128420240558c9e1cb46c9868f00aa1a2a79dc87f041d3cce1e78f649c0b1b540824d398bf232961ab8822963b1f0c0bf883915ca064401985f91c09054e0a9861095b310bc097478f908a1e3c7544885901e) (ReplayFast.packedGroup 6 0xff2106c13f006e06443e580331a4a03a62618147028603a459c413f872204fc01b819104221dcc66c842d0f6a1edc4bc870f1ada0024106446981be05ac17643fd80660d4c177439183223ab409f803705df2104746423f82fa071a108c34f027e0bbc3da87b70f7208443b98bdd1562364456b823e8423084401b813f0322271401942ef806e04fc3ae8826842300dc177813f809e00dc10883fd067e04fa108ca19072200dc1fe81d7182a064429f8483144e124c51184a904221f4c51086410d7a28744f28a1508d223dc4fe44179bfe360c0ba81cc842312a44cd899916962dd44418a1d17b2397c2be8c710fe21fd438c871b02122af400e891912262884320898d038a084467c841715523e8c0f8874d0df5124e51084b91336124c51144b98fa612ce35c8a1e89272dd450e8f8b143d120e0278a1688d309d41618b45121e07321fec34f032200dc4208823104a1edc3b4803301e22b6426584230ac90e4601b833e871f215c42f8875114a07bc18680df05d90cfe3e48ce6854f29c462f8a6e8423124c10842678456083a0e2c3d10389089e6eb8963189d08464d1895113322f642e38e03025218520e2c5c302a906ce49b8858832300dc57740e59ae22c1201bc0371f2d02a62be899b1332268c5c88b4b17b225446698c7102aa380c307861108d202a201bc04f006e004441e878e806f0d442fb85f3009e2ffc072813f0ed621041368037016235343d187b91f7608bc81e8e1681cb2ffc1a885bb182a1dac420826d006e35343d187a90e2212440a282b701ca1f5a0a2c37b07023eec584823902320cfa072ca27143a266c4d18b7512a21fcc30a830b1b6103063658259049e2dcc2d983f1182502a609480a9195502f63698b46809f013c2f1883f1f79013e25e804f0eba039441480bd1f2e0ff205ec04f0eba0394414814115de09b41a88f2701821ed44c7879b01790396027875d1dee059c072859b1f36359c42080ee81cb12f40278ab1032205143ae80e50065064657781459dee059c02780c11f2d03be13987a2818321040a0875d097a09b41a880c10f52166c6e38d5507ee13ba060cd67004a099c3d140bd9ace4112027c04f0b323bdc02ccf4b1449013e2cc8ef7097a059c02c80c115de210405e83c707720f0c39a8b09009e15742b28f9b04e630240778caf20f60dfa05ec05910822bbc0608ef702ce166425e8a9b017a159c7cd8273066230240c8814500661d1c1a9882306fe0dec3da814f02720adc16182270aca00642418405092206cc5468a7514fe2a4c30b8cbf129906ce3eb89a312a2185c50e419186620a0c1a78c87018f3a2c1bf40bd80b221040608a9b017a19f45778ef702ce12f42ae855f1a4e031c0a287930ec6064458483908323128422a88c90f56101413a8018818f2a6c4208aef069e0c7c0788b7d1fc620941bf855900321da43c69068818b27c43ea40c180b23bdc0b38599097a03041e383b907862bbc4208735009e15742b285671f3609cc6048033195e03bc40a800f07023f8c411837f0f6a1ee41088235205e0b3c0d9404f9082013c675849b18121e8413987448183016477b81670b3203040638841028a1d8c3b480c50ace3e6c139803306a6208c3da822702ce12f40c881b3944a289c0d987d70fa6287c20e8f608367266c4d18b7512a21fc43fa896f0e220c2c3d58d5d06fd064605b853102ba13c41c0837f00b60adc167830b071e2d7467781c514461c4c51340c5897a03142af414590821a7c3998f9b04e6302401940ef81de00ca074c4830ac9031e060805910820d3c41288230ed21ee46398f9b190e00ca060c05915dd02f63e58519096501660a285f70bf20304019876b1dee059c25e80c70b363e6c2a984e904ce21041a887a3104236443dc837f06f6016405e8dae818f051443083c30bee17e406080330ed63bdc0b3900f018e03a4012826710821ea41fb90ac82cf1b3401b41458bee17e406080330ed63bdc25e81450b363e6c1338bff10820d4401b87a31b220dfc4558dae828b17dc2fc80c100661dac0058ef7097a031c5ff884104da00dc6a684330289031e0058ec70866128422a8c2681833e5c06383c3077203042fc85f7001e0a140c88e9502ce3e6c0cf87de82cf17dc2fc83c30772003c0c88861078e16648078d95215a22c41fb8c26818f17e42fb8033018219f42fc8a9b02ce031c7cd826710820d44198837e818f030433e85f91536059c6aa884104da0d441c082a706fd03067cb80c107720f1c77b85990ed6003c06385671f36099c0fc8bff10820d440d9803719de1e8c3888a25038b27c4821899d185d031e3b580c110c20f0c1e385991dee2ffc420826d06a200dc3d488210f460fdc3dc8745045e42b2060cf970ed63bdc25e84b90b363e6c2a88267038a00dc42083510f4636441bd837f1b5e031c06084f0838b15ac0e24b5d941e2a4c5ae8e42871f28241c78a80838b2f0446c81c5001d12e625c8d55108209b41a88dc69b03005c75f48ab8a6222aa6b6c02f085a3cc2694c6df1fa1331e20e89fc993f1b1c32682268907120c1cf84ca99370b3c6c04c73897a40046394c8786ae03c443f4c3f987e28d20c8c3290321110e22384430c1d31f6547863b15012f061ed83a4897312f42758e971aa904d6097813481cb2f042ae855f084e03946b384b898e7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x79c0ed8097059e34f4134855906ea16640e641e7812e0b3c69e82b506e2360a0dfc2751bfd06d603085250a6214dc29d82cf002e06fc1e683f507e217dc13a8dff036a079c4208d010399079e7db81e714b6295c0f48a5483cf3edc0f38a4b152629d4815857d1115079e0f38a45148e07a635c8c5f167a2ea20f3c4a903ce07a415384a903d20b544978b4b09b642a42be86b915010b561b3815518be171454541e9933626645a58bd909b60d9c35c90a883cf1f4c4cd89a113322d2c4b68bd909b60d9c5d490a8837f09a40f481bf0062079a134c097059e01f40b08d3c83d300b40f3c6e504ea07361678416837f0b3c00b81bf00e600cc2ac82690dca07a46df84a10cf906fe3728017059e06fc067c2cf002e31940128017094210141db800e80c3025c1678017019e073464d807302ba018416a81bf06be079c1ce82d5012e326c0ae8017059e1b4c2c98032873b1b9475f840708ae319401241e78dca025c64d8017059e033c03981cd00c20b540ae81bf06be003c1ed8ebf03ce068c250802486bf3ea428642d5812e005c16780cf00e61b94167801704ea126c0f48d83081205d41eb800e80c3005c7ad80971936057400b82cf019e01cc60382ab037e3ea400b82cf012e326c0ae81bf180e033c03981cd00c20b520dfc19b037e00ca16ac017059e025c06782c980e6003a030c2ab001a131435990210a221f2c3e3860500c2079c80589448557180401b860684df068c13786e51b050736167807d02c235ca04bc6e5012d03d601b8060817702e42f984da817312ac2548a50812f025c05d82cf002e02e4017809b02ba03d416481cd001a3c920e6c0bb059e02e40ae8d73012e005c0a381e705562df205cc09701760b3c00b80b90b860b5401983dd014a00240e68b3285ab02ec2e18097059e005c1348d8303d2066c16a80991f5102e604b80bb059e005c040807300fa02e41ce8c0506be101c1ec80a4873b00340cd890f17de00cc05283dd1e450d7e60283b71612009413785e2812f02ec16780170da6401c2c9809700660f7c2e18409080e02040398c0509020eec1ce8ba50149025e36982cf002e401c05d8097028e05740078d7307b601f4204840708ae02fe5848e55004902ee167801706be1b4c80380bb005e02fc584869f0d4902ee00b82cf06be1b4c2c980bb0a4a14c401986a90da6164c01983df0d3a029400583cb1a391aa61af86d3002e1a7c24b45938386164a352c097001e0f6c6c940bf81760d7c36982b1059e005c80380bf056a171c0198097028e003c2b5837907b6076c358449787be125c202469f81760d7c36982cf002e401c1db845f001e154c13a8aff1b791a7638083c5169d19f6202862d88be1e92228ca8915022a4c5268a5d14ee29ac62f85690b7a11422fcc841179517de36f80f486bf02fc167801704ea1b946ff8d8302ea178c58482cf002e1b94250835f0336101422f82750f4a07a412d81cc8be715042b48a6a8bc7171c0e681e88b8f00c4016826903d22e841bc45c3859e005c6b98409080e058422b855996123ff4012435f859e005c1af809907ba0f6404d800f17e200ca1afc2cf002e09d40f48d8302ea0b560e68031005a1562158c2cf002e2ccc16787b90562066c76c87b50f6e005c0ed835f1ae60b540e186a50d52402c00785530066125c202845f1b790b5616787b90562066c16a802d03990d7e16787b90562076c0cd833d1db2005c0b2815d06be0dd45ed85c3019e14942e385e30062096c3e780370c0220922f1c033092e178c202848b1a99178e22f87aa8b8f0b3c3dc8ed90562076c19e83750d4a35322e1c017017e170c0e186a90066125c20445c3839a166612d8d4c8ab30fa4283c00b01490b56167801705aa03246b985070a6e1f3c0e68037006218045774553812e057469e449392be358c0c7873116ea18ec66f8c531dc60a3c18c893710f212dc2c444838c9a26e2228c99b1332268c5a58bd912a231ec73a860f074e2eaa1b4c481091a18ca0ebc2c71b7504fe36d852f1f2502c619a88470ff901663268972809f07d437c4037809e00dc2f1813f0162016401b85e301821d7440f8c670f6a0da40eb8391153e114485843ff894a18c21b4c75d006e178c1b443918e5626543d14369825e2b2a108c23304720dfa074c1a90d1503063e48cd68163289410880370bc60164058877703ae0da2058c059018200dc2f180b1173e03a401940b19446286410880370bc602c40eb80c100b20ffc3db803306a6057c34f84830aa6124c254869f0e8e00dc0af8353024a178c2ac87d90d7a0e444f24559942a19044cd89a1133226344b68bd9016e0a045e689e50d7a1a745918f331bed154e0588a20899706945824493856e0e043c6827312450ffe6be803287fb1c6438d887886d31da41b48824872309d4252837f1a0e36443d5421180b2030401b85e3042200cc3b4834f1049084601b85e306ae03c469c8ad90f6e16442af40c1806e178c02c82110182075c3b58825049e347a108c7c90ef2207a060c059006e178c3164059907e00de01b8829009e01640088777018200cc2fc8adc818320a44018779018106460ae83fe80b300dc60a805881631f24058417b869e2e0209fcadd002100de01b813f032205ec5ad8ccc841b193448e417b832204fc1a7876902f5064601b820d0322) (ReplayFast.packedGroup 6 0x247e36b8bbc923b0594489c8d30d46300a469c26d06a20e0242dc7fd06ea2f545d743738f4a0dcc3d0483b87821a3a117c4611b2208ba3edcd11066e3d22143c285050d1bf632981aa80ef01dc00746a38bda3f02266c4cd0dc5174e24682aa8a271f0c41d87e2850f0a0c143903b1ef50b3616685128aa7193c3928e0c8a8b2bac22e8552898f00340048f870d461a2a1d5ce370fe10d6e42d83ab1579050e3938143144d0986141830682871d74514875d0eb61c9c6b387250dfa1d843af80330e5209841ad813d0296050c3c1877f0e8e0d041a68383056e131c05b8a150ba626c44d588d3168223744088af9143e18e446384a70aca265c1688a0f14d215145e345d38e22174c50483111e161fdc41685671cee29ba2e9c2b70f021d1c38885d30fb60b4450783111e161fdc81a856703f91f6e38887db0e22278c1888f0b0fee20b42b38e7713dd1f6e4fe877d862225522e9c82b0d721df2263c7830efe04f41c187470e220d0416384c70ba62f8a263c13d0296050c2b3812320a239dc041811286b704f40a587830efe1d1c1a08a7b069a0e0c51a82b706b6131c5e582c713e62a1c35f882b0efb1f6c57c44c7946a1c445058c3f1e161fdc41685671cee29c21adc2b7136226ac4698b4115f22a1c16382d1141626444f94261827a052c3bf877d0e8e1c446c890511cee0c2c1a08913144e0ccc7dd835b016e1fac2978113098e1fdc5a489ab16822464255887104c2204441685cf18352466530882d14d9244e18583411f6e26244d58b41101a28a2263ceed14511156384870f08aa10c2262c4c7098a003a27dcdf909f509861308a829193041c65548ab92be2d2c78e4847811616bc16883251b12211c23085b102362d8a42cc82d0b7e3262117c303045e0454012485393d2291452386390d7619d2413cecf1ec520561058eca90071d541a1880c83fb21540fe46438c8638423cdc4c1097e003c3dd8793878e34a23c7cf7d1fd51e3604187798b4a13ba3bbc479035d01363df804c8e971ee415642e3869a0c0212acf7304aa0b8a28ac3e10a291cd60a58cf28a0b1414065845f08c21d2c16187350ee707040cd86cf167d1d2e03d84c109e51cd600785050196117c22a8657097e2f02065c2c31b762c240654505850a0a1c00783b9050e0a143de800f0f7e1cd45bf86cf04ea1ee414382850f7a003c3df82c316120f6c5e086ab0a0a1dfc1c1813d02891d164cd899916ea2d043f88f9f14b91cd622a8bc08e6730e469b47238eb6195439487a5089e1c1a380c72909461e8237ccfbb069a0dfa377c75b0d9e1c9c75e41d187c207447fd46b58caa1d9442087c901823bec24286b51faa2bf2226c65508991b7632a8da48d6702f401946af81060092354c83f0bd22092284c537002e1422353c175038d1a962558f348d3f3e6c760469d8dde151a33ec80b0492203a316c2cf16f5181e36e88888c031b7c5da45f794523a6450c45f3858e214c3f545e78c9e1cb47b645e388ba225a2e1c4eb09de117c3574599803e047c744431d8e360c5c3f94299853a0a640848225063915be22184d88aa71cb43278d528a831c9465b45118d921934358450d8c7231a2284c4a51eb9120613a86e51a41115e29781b088a314d43708bf28867127c6304417909635fa209c51f07c214321ebc1210b6d0e9622b845d0c610e86527857d152d0e7e3e68509029206ba1cec0190815091e1238e3d01362bfa1bac3350e6e37721b8cfaf09dd033e209874b0de9032635f87d915c6358a036c2c31591000e5ba8b4b0956393c3f884d9044a0424224887510c6007444988ff12fe000c03682910192033c49b4003800600ec4a440c9969613642248e3f0192215a1b3c5c50b7a28a41afc03714350b56012845309d503ce18584c88093260c02480f2854f25ac513426f89e60a943e042699c5a00dc05cc269017228fa134c0b91a4509461288c1283d31b2c3e28b1e8197032c01241b190a22e4a0a9c56f02a5044e2a08a6b14ee15a452640d18bce3f82067c93f0c8e1c8a064c72104f61c8c324893681770e7c0898432812f0524155407387b60eec2024071802e0b3c2c9806104ea3bcc6c181c1006605740398071003e08dc1158235034a30941c180d1028e0d341a9884b10aa14c429280c900b602247bf80970d4e0fc41444097801616e4414840509220d047478a291b92203c4df89bd138624945ba8951012e293405d8a76812f150448f4071802e018413a82cf1de6360c0e0807302ba00940d880711f0e0f6c1dd8405012e06441c18147023a032204bc795090501c616780710aa501ce0108023094206c41e2865f16061012030c2cf002e025c13480610da6164c803826f004a09d47798d83036a00cc0ae80c900e6033c1ed8f86836b128424b87650c59018603081b483cf1ef43df83a480c30cd413480610a6214dc16782750dca30545d78f451d3e11642d841b5859e06d402d81e7050e1b9413a8dff03d20aba0f3c6e5059e06d402d801703ce066c1538b32856318e463642a7801e018429d8537012e0b3c0da805b1a7a057415881e703b60b547db814f04d2156400b85f70a6214940e6825b1b16033c25087a507420e7c38884610aba28946e484510a821fc44d889b51722254430882a685ab01842928537039a00c412d82590556209a0f4c1b500b6)) (q (ReplayFast.packedGroup 6 0x1a8c40f4b7b893600ca20cce3b08312dce2b9888a96c7093c0194b5d9056355a5a1c82b0fae2d0c74c4b5b95fe2e842d94b4790823a1a5a2c7a31aee1dea3f1c037002207a404587e30026285259ec85515fe399c59e4b3f86a63f8a59ecaff006609b43d1450b8ae6000c4cd40998f9a2a74810850b013602643bb4a9d8f9a1eec54e84c496772bfc3d2435d96120d747374b398a6e3a72599c5d91db92c4e56f892e960709cc0124afd8d4620920bdc84102f509363e487630d8637d44208e1d049a1a9a291c15f0a452bce7a98c270d451d4e5df87531c912bc63e98b771dad2b8e22683911c352b862b38e9c95bb059442a862c956b19ac55a490b98e2136471f890a95b7180c0074ad98a56392a56bc17503552b3e36a8b12959719440074ac9858e39f2558c18f13721c8214ac109052a3e8a54dc275094a1b9424087ab0e4e1cdc39f8baf184212360fe8163091a37ec579837e94db2ec439b8b551bea20140d28d10882717ac04d841294d7161c528c0670afd28263eb899b16ea161481989448cf719ec26c49c5920633a455f49c38b9604ac30840039696000c72649c184fa018c14e49b98f5a1ec4618499f8cae196460249898a323daa36ec7d10085033e32080ce851703b4145469f898a365a260c285131112fe3ad86dc811312f434f407b897e0222007c07b001d039e073800e81c3038400740ed81da003a03ac075001d0146028800e81131304007404b8096003a029c053001d00d601a800e8017002c04440f7801603da050c00b0141002600480f6814b0024052486d858621b24cec07f0b4a0f1c27a4995940629444e88069104d26465668bd2823304640878814931f3b0c05049898342061a4bfc99f19da003a4b9d01b148d25be1a0837c92c7243c03b82ae925b12a449687d692ab1c4421786ff159a0c24183834106162cea4a4c4a9171925162548cbb0fad034628f80d089a31eb43f884d10ce524ee35f8f4e92233bd423087fc815326640548b410cf92436083810d0c2121662b6885891eb05d40e4489781b22afa2b5c7c51da9026604c856a90db0ccc1bc42d382960b4a429ca711c6a29e2423c52f1ed1146e6998c630b760f3428d48458f7a33442b5481195fe16ca3f5ca1d06cf0d9c50c47e5893610223f1c0110f8a1d0a3f0c38306f604f474545e387ca26ea2d5c3070d42083a12cc2590395169e2f48ae08b3317ec3b48ae08a77038c18444378ed23d321fbc1c116350fa66ec8546877f29942558a46873727b425589e8859b008c00f85b119390b2e4868a1881631b8405840fd805e00b43bd40b181622ebc42280fd182108a63db85c083ff343c2b540fd816221140ff878301fa1f0c41083630fc903f60ff827507ee02c4393873f18422b3c6458d1303fe1e643c18baf023e04546c8873d0e2221141cd80fd163e1ee41cb40fd9b9202e42b382cd01fa1f8c16585a681fb286467780b913fa03f452282fd1e4103f645a8adb01fa08a442940fd91ea21b445a8adb18820efc64780fc877f14ec4e342cb99de17fc6e480b90ace1ee449d86a1060e0d8c1a6820f0fd600cc0068437091e14ec1e68c8105950b3613b80b706060c1c1a0836303da1f943f582430a7616641668a2287370fdc05887270e7e2b3c6458d1303fe159c4228deb03d202e41b183bf016e27f450f8e2514460fa450b42cb940628fc4e88e2305f906062d986ab0302071a0ffc1ff0e8607fc42283f701621c9c39f8c21059634241cd85ab00660aac3b58af08b572ebc08d8d910a470d4c1bf439b9af22b9a0c1c1151d360c0c0c1820e859702c416581ff163e1c9c1fb8cef108a1f8c39f8d13175e046c5678c211b22159c39e87110a4614ec05c8dc90b3200642d3837f191a1be41a0803309361ea43a3848b1e82101413b8ec9073630622ccca1313f62a0c5458c2d07f514e651e827914250b2e0ff8b1f108a1f8c0588baf02361cfc6898acf07ee1c9c6108d910ace38541bf852305950fa631d82fc85970b2c3d483f11b3a33fc2d942cb81720d043a387631b9228a429c881083ff02c45d7811f1b221ee41cb884503fe1ea4058873f1a262b3c3e380b907ee1c9c3e287b9175e046c08a8d910ace1cf42d585a70062122c183820f070600343f083cb080107fe058873f1a262b3c1fb8727175e21140ff82ca859b1d2440889c117450b2e058873f1a262b3c3e380b907ee1c9c61087c519de1ee45d7811f022a36442b3884509360b2c2d58599059a0abc00680190fc20fa420345ab8f8e02e43e287b91c2e169e67780b711ea21b47228eea8597159c4238bdb059602dc47a886d1dd50b2e16582ae83ff1f1c05c87c519de1ee408d81151b22159c1d38c19093600342cc837f04aa0c1c05b9061142d02c642287fb0ffa02c422e8b548163178c42287fb112e07fc2d3859d0b56116405887c701721f0c6e483f71b1209d41218a1f016e1f1c31c88f5122a285c50c8155079a391475a4897908a11ba2f1c8450ff61ff45aa88450fca11c61b681fe87ef211436a873707ee11c43da87e506da1ff2238c7370daa21147b6443d8bc61fea1fbc7370daa21143d5843d0e6e1b5442287ab0f6a1f8c3fd87fd03fe048401283f7046a33ea21ecc29112d093612d824d0f4507d63e1883d1df100ae23881f5118a244401585d50879248e0b288550705) (q (ReplayFast.packedGroup 6 0x325c40f43d78c9e2b0a1dfc6d70f410e963b48033077e0e9434587b510450e9641f815f074a00dc3c487870a4618c431984e507ad0efe34786910f6a395a06bc7ed06de113c06b8f4b14e90cb61e3879b09e5035e1b78037089e149c414848716ea0c4414688310ada29fc3fb8711065a035c546864f0eba1c244ad81f18db23af206bcb7506220dbc01b844f0a4e15b43fb8831105209e438c871b0bfa0dbc01b844f0a4e20a413c846501ae0d042b540d791be3cbc5e381f101ae225a196cb7506220dbc01b844f0a4e15b43fb8711090e20c453f882911be09e41df8a8d0e3217f423285fb06823cbc5e381f101ae036419645fb8ed220942fd8df50883296c2208a868bfb3d342b5cb810bfa2a1c2b588228bfb2e0454385fd0ed6370c2208a5a8bfb2e0454388210ad7110467843bf96ea0c441b78037089e149c2b687f70e22121c4188a7f1052193c1df875d05de1c1c2a9c48507321a3a299c6d91ca1149e534883114c1113e227835e8a27150c25b816b1c5d121e1af8661126a237c5ba831104f2113c4148513106215b43fb87111b6a1d74293840d077e20847ca898719e10efe13c831111be1d74293803706823d347978599085610840f683bf0f6a121a293c70b0e0e07b43da8c9305d1144e1b78a750fda3d2c22744798dca3af2227cb7506222cd450e4441896226321b7c4411dee0dba0b6c2231fe605b21dfc527103d0dbe1b78a2908f20efc46f8b7506221fb428987c302261fdc65187111b6a20a45ef875d10420d040a58f2f03da1c24385865b090a00cc218844f1fe9149e410834102963cbc15581ed090a1c2a1dfc3bf08f300dc220c36f14510efe1df8a1a85a711e416943bf86de0efc51485130fda1104297811288832e5c188836f14522dd43fb87110a4e1b54444868b056e1102293c56b16ea328c41483110fee0dbc1df8a290cc22e5c13c86370c9a1944329864f006a149c26a8b0f031217f42a98937096209a434a89eb14b2238c78b45278a66149c13489368ad72dd4651882906de28a43e18b82877f0dbc5cb8b7506221fb413c83bf0daa303c3f48829056e3c2c3fa8b0f05361c442b3818900b61a2c3dd864d09de00444278112877f3c7c1b7c3bf06de14ac5cb831104f20a347b48e4509aa2c3c14d818900b6265c29586d5159e1ed43db87791609154e3218e1314f6154c54244d5851a18544f243bf943a0dbc416884700ad0e6e01380de86df2dd41cd836f143a15f44168ca286df0e6c1b780110f8a201c5ba83110fda0b645a48f0b0e220efc33081e10caa1d6c42886cb15c61c221dfcb7506223c2c3888011172e2914362864d0d16062467182b710a215aa1cdc7b306df0e6c4038b7506221fb41b781130cd21fdc651882d169212ac26a8a6f0c9a0efa1b7c36f07370e6c50d46698fda044c48c439b8736285c2558e090c6e0efe2558573143e2dd418887f70e222d2c36a8cb30d110e6e5ba83110fda0e6c5238a6512e60efc3fb84d58e261c7438f88df172e0c4413c8e090e4218f43348ddf03ee35a47a8439b862209e431c89370172306c52084d5169a0e6a48cc919194513565cb895f032a1aec26a829e983712ac50b49698caa25a2603c6cf1d7905b6334816c980715e43ee4bff84da21540b28923070236447fa4bf38046007c2db4bf18776368a5f7cced001d2e6635e89fa89973e6c2cd84ca85930b2434448d185223fc207ac6cf01e922b629888ac8a2b1f3428a440380f614644688b9909e2269c00c800f004a0f642014127824e0aac2ae42c98ca20b225f6c63f17bb09fc438407580ea13c22a6c7190a9908d611a811d00492f6e5f08f629627193c3458b130d11299e53385731491127e24f83c508152f5e748803107312c4e4ad83c50776121a396c64f1a861cb40cb868907320f141dd80311d22121a22ccbed1c71100e22c840291f3057c37c44878e121c342438430876723e41d94ad98f8a38742978ff9078e01ec0ba8c168ac3003c15743e78f76131435586ad07ce1582565c2c7111127b62b98b131cd1264e32b8659001d25a63ad8708921b1af44c68c6e915b0b144c947e780de000462d477d8ca62b2a3bdc6a3194a00ca2d5c68d0d22194c328865f0e760c8c07385aa810b3bbc042869e8a6b15e443c42f984ba0be2289c5350dc2144a30ad04113f9146e4f189ed13d21b044e3445194ce29244ed8a0d13ea0ae4360417f9c8a36d450f8a230a362b642958a211ed200644f286bb02fe28a43a484a508a222b41e683a717ad05fe2958f6913ca2b645108fd302fe18543f3451b90a218344288a210a361aec4f2852f1cf5146e28d884713c9146e510851b1439185650a80b713fa0adc3be451b9dee14bc34c8a29058e20b44fe851b12be31d228dc9bd12d2146c6448a188ba312c42e8809109f9000e2b9800285c3122c3bd417f8f8621440bf8fc2825333a478681290b9627144408583122e357a094ccd301bb36cc30a40418b7a15b44cd899913462dd45ec89510fea089449a84b109fa243430889370a9204a4020887505c203725e6c85504ea2f322a6c71b1a6639b42a68c6297a73df47534bcd894a31225dec4a517792efe2bc8d58977b09d442a8c4a975702b47be4b9f894a309a5a3c033093a2d1a551c4b1154517f63e18dc10b3217f401945f38a6a17ca5c9c83f1a06) (ReplayFast.packedGroup 6 0x8be19287b91d5208bc3fe42e98dbe3e4a160c303053f039c01242238e6e2b0210ec99b1b4d086636c8bb084231f6c74e41f7877213aa0e9c763090d06fe363860d15b21dfc21d41998d7e1f620b6c2bb1056074a0b5c72512d101566a1872d00aa0cea0adcb55082d044e1dc84f08217057c1ff40e98c9e03a2081ce39019503d632281b7175211dc1e940df8caa2aaa06bc46b0c2101be0af86291f564162032c203060d015e1618bc8808f3eec18340439f36049a01ecbcd1b2200e62948e9c8003035c0008a28804f0b3c0df400186de289446f8b9716ea0c4413c882b0fea00042c18103136e0bac1a0838080032dd44158f0b06221fd422580390446237c13c8863114e00f402b81cf02da24dc0858027000205ac17482ed068a037a013c03916ea3c2c11183110fea112c43e88c510f222dc43188a711be09e40cc8c5303ee011c06f80270262084201ec03916ea20ac78583110fea112c1118875007a237c13c828d0c1621540b2804302da01bc49b8dcd0c5a0d047978bc702d6150c7108588807b0dbc3f6815b206a0be402b81cf007a042c5ba831106de1fb481a87f50226133c02b81cf1e16112c01c822311be2e5c13c89d314c20af4032854b154e218c43c82191332229c45b8c53058100f60ad836f0fda40d417c805716ea0c443fa8f0b0e2200e40c48b4b0a7e03d401e86610d220e9c14f853306de1fb481a8057039e2dd478583110fea112c01c822311be2e5c13c8a43139e08746ad82bd0a962a9c1fe8863133222dc45382c1968206645a88468807b14fc17c8b7506220dbc3f6815b206a1fd47858039169636d4374803d204a19c410e829f8afa1bb44ea421d972e0c444e782bd0a96086201ecb7506de1fb40ad90351e1636d4374853f05f2015c0e783110fea112c01c822311be2e5c13c84cf083a0a6c4db886310fa05b444988c5126e1f9c01e821996ea3c2c18887f5089600e411188df172e09e415e806510c621f42c488e1114e2314553818f03ee266406f8b4116a1056e1b7815b144905c63a38d2082b7182c5cb8b75062220ac3fa8043083a26dc037c27900722dd418887f51e16112c0b689370446182c5cb829b09a6042c2c4404380722dd44158f0b04460c443fa844b11be2e5c13c879f0dba0aec5e3829b136e238402184d300dd042e01c8b751e16088c18887f50896056c29a403981ae0dbc6d5803880df150c2c4405d905628a201ccb9704f20c4414f8ce311be2dd478587f50896042c02e866102e201bc43188e1114e224c17c82bd126e1bc417482ed026200e410c80de80872dd4785836f11be09e449b80430de23cba037cb9704f20c4414f8b750fea042c7858ce301ae0dbc46f821d11660bb4098803900de15cc47280df114a236c1cd82c115290e6e5cb827906222dd43fa88df116601bc2be834119c60e0614683811b9901be5cb827906220a7c46f8b751e1608741768039116604c41a087f50216338c14682f9057a3734037888d1142037c59a8381943a2b7420e42c180860b0217cc36f144905c65cb827906220a7c5ba87f502163c2c671836f11be134c01e8171043a22cc17681310a86037c452889105f105c601e84d30216112c431889305f101765cb827906220a7c5ba87f50216338c1b7805d09a600f40b882f980de0af4512417196ea0c443fa8f0b0896035c46f8279111a224c45088630eae08744598a8305da0d142a180de80bb2e5c13c8311053e2dd43fa810b1e16112c671836f126e05c415e805d14fe24fc552417184f22dd47858db50dd22e5c188829f02e2287a10cce4f00dd05c65ba83110fea042c785844b11be09e43ab872110c621f44538893118a1f9c0fb857316ea3b5c18887f51e16237c13c84d300c624dc06f81311e5e2f1c1cd817082b72dd418887f50af23c2c22588df04f2144c0ad421184323cba0adc16d126d035e1c0815b16ea0c4417c87110fee159c06b883f006e0dbc3f68279051a0b641d285e90d461dac1a8826d04221ea422782b7088229a42588a5a889f0dec80c814488831adc3d684a70e222e5c4af829b00b613cc1d386830ce629545518a62874b0e045ba831105f21c443fb856701ae20fc753438182b62dd418882f90e221fdc2b380d7100e09a42f48aef07021da42ed8e768703035c403815b070209a20adc27905f224dc06b8b7506221c443fb815b107e00dc3f683a5088225cc3e484868883190431c8a670e4a29142b98a62874b09e417c893701ae2dd418887110fee159c41f83a51d4e20fc3518211088214a431a44418c46058c32f8cee84231a8c1a8845b0f32187c310883f042200946e38c2309dd0e9606b83a50d460d4406b883f17010e9606b827905f22dd418887110fee056c3e48e46870320fc2d3415b8ace20fc3ae87630ed21dac3c086a3006618c40ad865f176d0be606b803706de09e422784e50ec60e045438441131a00dc53487690956292c5b382f90b450e0627287690ed600cc1a980d70702168c293438189ca1da43b580330ec6113c37480d7107e2e5c18887ed04f20a345db815f074a062467182b7070209d46e643a5907e1dac35183a48a4f00dc1654441888229a2272c44f01ae20fc24387c90b4e00dc1658279131a2882243c8211f8e207a227ca2301ae20fc46f875d089e2e7c57e444f86820d4479786a303da)))) (q (q (ReplayFast.packedGroup 6 0x72a09ac091027e05fc04b87030f8e28643a38153143a1f0c51488f10a5e26f45ba882d0f72159c2aa87f506160c1c50a80010d320b1c4fe4097858a04fc048817f0f8628a40a98a1d105a1ee43da87090e0e109c2178097004a383c115822d0406285416082b302690b0650a8a29143a20b40078135908e004a04bc091027e05fc3da82c50e0e10bc384815702a61f1c04b82c11429025e3dc87b5026a082c04b807908950b160ab813f012205fc3e18a2902a6287441687c70fd61edc6b3859b024e0b0450a80eb12a90b063e18a2902a6287441680910f72211c0eb801282af024409f817f0f6e1ed43af81570f0a0e544bc842d0b36158c29785c282af024409f817f0ebe11941218a1f0c721f0c5148153143a20b43e387eb14321ed450d82cb0ada055c6d2870701f61c447878f3513562d044798ba70cfa15241728045026237520abc153143a286c2b687c70596024409f817f0ebe119450f87c3145220b43f58a190f721ed4206842b0842151c1d5893512661c744de89b5174e1fd41a0861d061628540978469058104fe09f809082a7024409f8153109e024429587b702fe359c2d284ef022e2ff20a9c84f01221f1c3e287b50dc22cb4252817f0f421d7c37340918f8e1f0c51487c500220b1450c8a1b0b9e285c2b980b9048602444fe8153143e18e43fc8157143a217447b880f0cfa23b45998ca10691055e3708011094a39140ab41538dc21f1c3e18a290f8a00441628a17143615cc05c87b517d21f1c50c87c31452286c2e782430f6a3a6469987471446381439283a70e0e31ec20683e881231b843e387c314521f1400882c51432286c2e78a170ae602e41218e450be60b1c4e58a1d0ff20b2450f863910ba2b7c4f6880f0cfa253404881530c2223b446a89b100510b2642886e1058e1f0c51487b90f6a247c7b78be9161200944078397022e25ba162c82d058a287456489fc858b20b450e8e450dc212940abc41d079a055a151c31f05c5091e29b8eb4842302c451341e38cae196404e416782ca14942a58e9c829f210446941299082166429141078a4a091c1f089532042196481c401b8036041c06b40cd93e22edc63740898a620222054ca5d09da2932052cb3311d902262c188d680fb14dc0b28ae080ab12f450d405380a6287402a85310a4a285c1088a190fd601f450d8037145220bc0448c35010320bc05440558c2a014c50e8055058a020446b807d143600dc514882f0112266c4d0899913462e444b68b4112a230543e88a1d006e28a4417816716ea2d2c50b80a7144e0a9c7c487f50c261c44157805b09b6137c56883a70892029448782c8814b08944178a1f1b6a037c5108eb7025204ac464407d8a7e015446b8053143a0b1405288291e9620bc60082cd145201f44888024814b285c2558053143a15a402a82c5014e02244cd8b4b0006136c513805b1801022630a8061019902060298a1d06162c2419a8331144e3d2c10881e301020f0c04480a50fd613d450d814f0ace13fc59b42118c2a0cd4513806100a63d2c18582a70fea26c45c880cd8fa6397435b86bd143e134c51040a5866a289c198830b00a628740f188ad011228640468a1b0a6a398a029c85500aa14dc1088a27054628a416280cd02ca029c7e285bb00a6285c2528e9d014a0e0c1be827306822a7c4078a1b000626f2052c5670616364426487f50e8e26c45f5837280a705940f1808111ae22b419881490a0e3f94052805285470b14421891c819b0594414882b122628a202ac06100aa20a41c28537019a28a44158741144d03360b28e390f720b142d18487019a0da4151856a870b28747a585fb105e28a202ac6150226285c030861f1c720e141418a1504ee01541e98a1d12d61f4c2c5899b1332268c2558ad116ea2d044a88a1b0a4a34ac5c780370b7611fa1e9c0550c2a044c50b80610c3e0b1405381650a6e129442a8fc51d3a2ffc6c785fd143501560898a17144e01543a08a1c822738e43df85310225015630a8a2700c2187c1418a150bf628a402a86cd08b101563e9899916822d444d0896d1c720e1413b8a2110063c34432890707a618e4811805487a706cc25484af07a6429a02ac2830c72190450f80551445187e35b86bd08b2288230ac06113c9162e2be87d3197a266c5ba8667171e1fc43fa8449044a162a2fec50b0fa517ee19a883710b5168e3dc86f31afa141a2c1ce390f7e044e04081128ad71ee44218d7d07062d8c1be454b894a3d4c5ff901084230594162884d0421150e0b28b388a6b24bc5ba8b36807b12942408aff02be00f4293cdfb0c65148e57780328a2738e44b144e584ea1b3c53644d38c9a116448f8f6f162911be1f086d3153a2ab204cc6d307c2149404c446b9092415a234c75f0d35116e16182f90db2069c58487391add113e28c8b5280eb194c3288074849f1b34609824f1701112e8358d0b20b91106105820301da038c212802488771fac405441d9432272c50b8a1b00d2173c5b943ff8b0a373a00ac87300290dbe3e4836e87fb266c4cc8b7516821fcc61e8af8874b14641e3879b134d0e6e74f8cf508dd0b7e2d082de87031b942528d010d4612045e682750ed200cc0af85231b2218c21b7c83f1726340c3b4877a86771e6c5e742f98dbe069c15687bd17ee38e2176c00116bd0bae5e68dd31535) (ReplayFast.packedGroup 6 0x94210848e83eb1ee424341e9894a14a461386a317a618cc139815f168d079e36b83c70a5212940e5840b034a00620e5c6d7078e14a42528f7d06760e720e2c82f154e0af44cd89a3135a2d745ba82a112a20c5c3a8874f00a205420d8c4110ae2151a0bec2cf1af503ce4d1895113322d044e140d586f21e5c1be409193e634cc4fa408b834a3942028c5810e323c3a022ca0d00d2276a005c00b207100460088045127900fe0e481cb04b2096c34d4011807e3ca4008403f807e3424008403f807e3384008403f93fa272c0288091002200dc50d84ab143a15f40228069112a24844b38bd911e628842a38549081a035441e808b09aa1b0450a81f5069e249c3a382e30ba6049450c888b038a00fc4f283cf1bee03cc50f86bb1dcd03ce01b84cf008a133444583cd01e6107c14583bb03cd022e00882cd143e004401b8a1b139628742be82d1107a12ac0288a21008a18e417e8cf904ea0fa40fa834f1a96174a028c6cb036205f40458051099e004401b8a1b0956094c572817b056e285405b84510a3607a44eb89c90c7622ba0f4c6c113f906c600886d1159505f60f4864d0d8a022c0088045107a2c9c3b183ec81172e540084051802220e470a401182fa133c0458011196a17fc50e83730dc228a450d85bf105a15f40228b1f10a239140098a150362202c40787470682228c139826d06da3c3c727871106161e8402884a109360ddc751803286db133c255844a80a320b478781530e2234c43d084a10936009401980e3029a0c0c0508050836316fc255882d0afa26fc4de841d124a2dd426d8a1f1e1e393c1c2836c82fb32d450e808b0dc228a42678011143616fc25587ed0b5e20b42be804503622c7c4288407086e28540be89bf137a10744928b75201a136c7878e4f08920db67d1835980d2000a0bec5bf095620b42be880b101e1d1c1a088a304e609b41bb836d1a76247c012817d0e2234dc41389ab00b623cc64a812282fb0d643d040b9968223cc6a7408b996a10e43688373143a28a441684cf0afa01140f48e450026285404580b902fa20040a9844b89f226c20bec3cd07be0f6c22587111b6a1dc4226875b038e19540be8454889720b4590899488731b441b98a1d145220b4267857d008a19340d881e9196a02442038a15011602e45f4880b0e8e0fb635586ad07da230a17cc2f9169e0f1458440f3806e1b6c0794253808a2e541294437808a2144597442b92e221c437a86f704fe105420881ef156d03b60768302883b26f449a89bf124a15d426d80ff0a910ae649f867680eb01d47b541b1808a06c2129c0370caa1db435686ab07be0f6c22a823f84a608fa142c2851da102461ca80910572201c3f18dc8880f21440228b8300250ae651480450b7621441f4413f80c62ae2074c72b01d1024609f80450e861fb409f84071b9228a4416841d008a20a45b888a90856294c048860d1c8a022c5a489d5142a2fd415c901f12d624a2215c04508ae004220ec6e1027d101e09f8045105216ec1f4c823086e207a09fc7ed1e9604fa0c8c35303210f4e65487cd07c217d43bb40078f5e09ec13e8677000e3efa1d5c3c7196e0e8e3dd8074873f1eec277439987be1f921cbd059093a128c47c8032872b011422b4385905a32121b9c0450e850d264ad879c818303041698e7883cf079c56642e585062f42171c031005a0aaa16dcb5518ad0b5671e8ca916521b343b2839e859b0b4430342c989123e1200ec01d11fd0b1e0a58f3e858b0f1c203840b08fa0e8c44d8f6a8583040c06583b903cd0ab600784ee84ab19543b7870e8487195c5e0422f81061df47828024845b1eec7e4807a834f069c299422b8dae39420a4c149185508a60cd805684230ca435041d7821a16220cfc9f10fa5061e61c815282ff1ee43de83db1b39055e4f88cc482a736d43f841438dc6264414541418e361c6443a413f94ea296c81585bd006e29a209acdcd1449049e5598bca820320dc1a7822e81e71c9458940979a8a291a048c9f9105a27ba022c2110f8e286412187c314521edc3da809102a628743f5882d027e287c0bf863902ae025c50d82cb0ada011420683990a8e24e449a8933118e26f44da8ba711e21fd416d87470a5e285409789a705a901160a98a1d012e286c2b687c70596055c121813f143e18e4048817f0f8628a441687eb14321ed40798a15024e080c1048033024a04d46d280250e8e10e447884c9137e26f44638b75126a34dc2a4871f008a04047fb413582ae024409f817f01e6285409382090066082c1018153143a025c50d856d0f8628a441687b901c604d43fa830b04aa0c0a09ac153143a025c50d856d0f8e0b2c3e18a29105a02443dc87b713562d044798d4f024204742e041278f721ed4386870f1ace050c29d8faa81e7054c50e8097143615b409f809102fe1f0c514882d0f8e1fac3dc87b5108e004c07981d71ace1c32079c7c314521ee43da801319b6075c1638da5055a1d1c079409782ae04fc048817f0f8628a40a98a1d105a1f1c3db87b5058a14bc04b81270e1a3e6c1018a1510a239ec34c82c70025025e048813f012e05fc7d587b90e0604d482f814115da28520a0c091027e04d4114817f012e1c0c21787c714321d1c0a98a1d0f8628a44788141137a1d843e287b90f6a00044fe800f010600940cf8187108e)) (q (ReplayFast.packedGroup 6 0xbd42a182d685eb20fc1c041c9907e1d7457e82ef0bda045c01b8b9f0e521bfc2188e93001a0e040e441c787e20f5c3ae87250756193c38381c7006e0d3c42081f116d60bbc17a855287e3193c3ae87250e0e0f5c01b86d70d162f5c08243d78e4a0f5a1f6ccef018a266c44186f713ea29f44ba8a0c81db2b3407643e98e12071c38343bf89b2136c03388fc858b14c416242a58fc220120a4ce391a560f640a48b1684cf0a945f7417782ee099a1d9cd61004909c6138823a87571974780439d8efa1a0485c439587662aa21c9c7ad0cd62f9a1b9c44307610db6328883a865f20845758ad485431d7441a8727158e0a844108fb5065e1ed45758da486af266c4cc8b75168221dc405410190960c941a7810115d220842e98dfb0f06350218dc24511d90be633e81d080370894473891700360c6a178c31f05060acc15782c303590b7e2c0871919890b4e38d8313135904a63e588410252251c6e1412990821f2c7508128824f212c19a812685970cd420b42ad9576271214fc837170108d67488df481171b7c04541f780f607dc1564219894a1b5c3d442138f021e0c42a873d175e2d542d4848c841b09d410c41dd894a0efa0edc6bd1cd6190441587531cda394c69941d383321afc0ca8c6a838f0824101844100661084703829e837f215424e84a300662c24577835104da42520a5c27505860dea099c71d1579045e3e4884303a5044616182f8821301ec5c382ac8113059429682df16120222071c6390ea6271205dc275124501e60848c46808f20ac3eb8999171a282455f40438d8e19345da872501c60b041e38b4f0d8e19340238f6b0a6214bc8018c170312327c5da87110e6e197c0df80430f721f247db80bb00f204441818117144d044608a81110659045e1098a25198e0d5a03cc0bb0d8e19345da80e30cbe06fc1e382c1182e132c1968079022e0f6c06a827506fe07743bf85b281771b1c3268bb50e6e010c3e487b90cbe04cc07182c1078e2d3c0238f6b0a6214bc8018989193e305c388834101760cb403c83db1782071c5ad8435029631ca0e3c8171c0e071a05dcfb70ace166c6e48a270fe226ac5a0883280871b1c3268bb501c6197c0df80471ed614bc1e38b4f0e6e04cc16085312006262464f8c170e223a94106823507be0f6c1f880bb131e01e40708043065a159c08d81db0ec63edc2ff8a25029a331c3eb83410e89076e3268e1d03b607743d4882906f20d041698b3f144a1d1466387d6841b038c36383c7182e19345da820d0a221e046ba423595fe3ee20dfc11d1b220cb2071c6c70c9a011c7b585310a5e400c4c483c7182e06245da87110e6e04cc32f872501c606840bb817502f223640df81c7838e13cc6c88886838f339411a8306838b16ec6e48f9b18e506fe8278fb720fe420c0e240e38d8e19345da865f02661cdc0238f6b0a6214bc80189890e220f1c5028459010613cc2b381c71f6e289417889b11031011e1b687b70f360f1c64f86c7182e0b2c56b8e1d0e8e345c4ad84bb00f61efc0c4864d176a1c4439b875b0266197c0df88d915f60dcc27a85290a6222f482781c501c6011a0e2ca39147a27fc51d8a37145a27340e28a3086e71efc38885671efa364408a88bd209e3edc1838a3d193228ea1abc3571b8a283c4d28a3886db1edc3cd83c7193e1b1c60b82cb15ae38743268bb509c20f1c32f878100fe0e721abc7d7135a266c1858b7506022562165c3c700f6068460b42c18ca61e4a0cec19d0d923d0a156c07b055907464d1895101e6184c47641a784ea1d6c39180cb02fe040a06dc27506f62f2c75e813d15fd02c60088a25006e286c05885310a5214644e58a1d03a207044d58999154e27f41608a270ada34dc06d81530e22069c4f242c1939600445128aa706ad0706511803705960b045138835038221c431b863b1a92287a160ca1d14320044512803714362f6473a83cd11e61fac16581d1139615b42a3840d0822210406087d301b62a9c35b89e513fa09d417e82c10ec635321abcfcb13f90cee49b8281085507460088a2516fe3d2a0e0cfcb106a3ecc05b40c1933624d45ba856d1a6e1a7402040b18a6214a40608a210676279401b851914320b2c3f580b10dca0702058c1d1143a00dc50d8011144a193c32e865b143e00d462f899917b239d42d680b0838300dc1658a1903a228744e58a1b038226645ec8e63011e16b450e8a1913322f6473a899b16ea1fac51380b11a6e287c388860083a3004451285ad1e9507060088a25154e317c4fe8a99143d03062948a1d13960cec4f280371436004451287c90eda19540e886d314321aac06086ad079a0f6c41481c11cea24544d18aa713fa38e44bf433b8676287c1aac64f0a81030632a87c901810cee3ae833b0f962104235433b839e00dc50d8011144a286416585310a52272c6dc8a1d0fd606644cc8bd91cc613ec0478b7f0163266c49a8b75143a00445128a271e9615b469b85470e3a0e4c02040118162289c0088395142d0bf6510845b097100a64a789b1137e334c30787f10fea00a42228fa285e32e443eb80cb1b71071e3e487631c3a33f40e382e31fc50b4629883aa859b197c05642a186ae0d5401987690e4e0b34573848505421c2a166c7270f6a1c24150c2f10ff90a2e255898c84b3112447042539ace3eac3d080ad07ea) (q (ReplayFast.packedGroup 6 0xbfc2638e5a835b10b417f408d885a148c75c808c833b1dc432a83ab0e0e10b4217842705fe00cc7dd80ec8137059429b809a832301c4017819082fb1c1c0978427004905d60e6847882bb202c1b2860e828b15cc2a9411d84ea2ebc425814481a7005c3728ee1046e07aa04dc0171ae6326c0ce8c0507b6105a005c525002e057404d80d30066002c08e85c68137026c0aec5251935051619c817c81ab19345b0408d8ab611a4013c42d091e1042005ceff001500461778cc7058e28740a28a29105e004400b89fd056e09d4372802703d605d40ae825b0cbe1a1c0b0808d01aa05f481f87951a3201c2046c2ef198e0b1c50e8145145220bc008815d07ea27f415b825b0e6e1c440d689b11262197c0b08a17023a35cc69e8525011a412c50c87eb09f9096e1fa8441039a1b94013801704ea07ac0ba8a1d03e21e9442584910936128451382a700e2009481f816106f204741918d73142a14943f5886882bb00441778cc7039a0adc16386e5004e005c13a81eb02ea28740a28a29105e27f450f8ee11f3234fc58e815c839b009c372827504b607343b2807082bb0574013801704ea1b940f5817503120a2424d8071144240fc17786b9144e0ac43e98db513362f1421ac0011429064637282750062126c59d81cc82bb009c00b82750dca07ac0ba884b17f20e0c23c903f02ba2bfa0a2c2ef198e004400b82b704ea1b940138841032230240f58dbf1a9a2e840ba8ebd028a1cdc58e42c785de331c008853320121424163802685770a3415d835c858b1b7c0218017058907e6007878d086a07e43c7455f90be246a2aecbdd1e05156e23f84870049122e204848b1d7d15660af8afe841b2154106425784da095c3d3404b81ee012a2aac47f090e2c0c42a8d770f560bfc30d410b90aa12bc0854553893a123c31843058c8e0c122a8c7050065152e2528cb080d701ac31345418db2215413a815f17621be229fc74703b90c262338aac860b192409f4301959a00cc57d8e27061109ae5a088710dd6202a0fac6c103e9070e364864d0ece070c13585b30f4a0fac34440e58db21eac5a287a304ba095c182830101d61ef461480e486930bfc1a444c98ca63412260c4c909810c26270830880b3119c02c453d8b7e00a229dc3ef05091306260802484c3098435081768a6b212c6a041078d9a041a225c4bd08d600ca20ac7fd0ff613045aa438b8cb2422a115c935045610542a3422b926a24dc1c5827f1bbd085641f8afc83cf095c10a41cb8396112c32f82d08397079c0e5873b04550cee4cd833b133114ce6638add0021030641884b11336030438c8fe68a5f09e45b7452d83862042020c831008103d635d80f481b71b3c06d40818b8a0202295c7af156908061eb82008227146408942df90620b7a090c01f02410fa61d583e8820304a40804523803e1cba28dc53f0c11144629f85b48a0f14fc30244ff8a7e16da27dc53f0b61002629f800881ef14fc07b44318a7e10c207cc53f01f113e62b18a1a89df157c50d44e19772286a26acd0b1435134e2a88a1a885310a450d44cd8b2e286a265c59b143513262cf8a1a898f155450d40eb81d6286a078c0f11435130e2ad8a1a8847108c50d44c18b3a286a25ec5f5143512be2f28a1a891f178450d448d8bbe286a243c595143511fe2c88a1a88fb163c50d442d885a286a235c5f1143510be2178a1a884f109c50d4469a0d6286a233c4c314350e3e13c838e81eb001407a43fd90560ff206dc2c301b5078608285aa82931fb40f041359c7204d2089c1130291069e37281a688b30c4c82a43d387a62f0a083c099020d02a6054832e830720ac50441218242060a22bcc2f065d10061eb907e81cb1b6407241b1895606c2158c6b90561091e123840088ab196426341b58d9a06d2038c6d300e102fe16180be88a3008c57a41019d5e04021ccc6cd07310a8e14182a2889f12ec4c443e78f6e0f9a225c53113390bae42682ea850f1ef414344438eca3c6a220c6df1e1110e6161855880e71b1c03944338a5210ca132c02304c910de25d844e886b194c26043f78cb20fda215c7cd0bc5108601b8a28883f3d2c17741c79e7a071a20ecfa5065d0d766e6835c882f0eec23344118aba286a203c56514350fd616883c70a621e6c4d3865e87e340e456241ad944e25ac3f84135804a01dc3ef8ed903590046008813487af00447db43818022413a1aec01113ed0cfe008853c865f004454942d78022296a150c0111495094e0088a0e83eb00444ee41e980221f3a0e3c011150d053e4af84eb074e3e7201bc011029e00dc512414f8eba0a8441a87271bfa2b1c19b8b55065e114c7ba403783ea071c0a7812903d200dc50d8f4b1442287c31c8c5f13362dd45138a191a6e1c7402041f5829e28720f4c1291082053c3ae87c9067e1ad47ee82aa83931b946c0414f907e1d74243814f06a6206c7a6825303923f3c0f441c9907e053c1a9875d090e206c08b8a211e9a094c2b3900905ea12741a781c71b6e07d42d38037100e09a417789f11b721f640e4835d17e60b5a129c49d0c5607f4129435d86ba0ccc6b342ef8022289216bc9f11b721f644cd895f1696285c26d805b0392287c67b89a90312311481b41c9933602dc6f38a1e829f20fc3ae84870f6a0bbc57e862304da053c1bf81c90e0e36946c883330022) (ReplayFast.packedGroup 6 0x2f45408c7d13be28ec15e806904f219ba0f8c48d0611031e06388748303060417741d98646151a0c0ca17145227f40c08175139601a441580110fae266c5a58e4d03a321543ad86550d9a12946908701072209b4012855b02c607f42a984c6830327f450b8175145236d4008882b135a1f5c18b831913362dd40a9858510ea287c4e580c78fae266c5cb8b4b00d23a0471084dd0a56031a0bac0bd144d056e078810b10fe156a09fc82b104d049e05e8a97150627ec1bc8a90818f0404535827b04fa23f205ec0c7076a031c3a08b7f018e36dc17780bd0829046e31d87d91336257c5cb8ab10aca3822080c0690cdd036617f803302be0df205ec0bd13ca287c51180110d7e27f42b08a16818f2dfc17780c7066a02f420a82cb023604044038ef5162204a46568567175e09a45ea8db913ca288c50f8a17142a28643f580d9033104060638375018e0b2c20a80bd13ca0404514411b8596212c1954101943a288c50f8a17105e16fc35f856909561f4c665822701e61d3c6f18917068d031e06382ee819b38fc47e40c796fe27f40638737017a03341118cad16aa0cdc22e86d70d121bf434840cd819a049c06340cd818e056c42587371a8202dc20a8011017a27bc5218a73095604fa063cb7f082a004405e811b045628740638101006e27f405b80cd0f92250c5ab829f0ec60d4c15584650912060435b87d9133605d427e893682eb15a44cd8999169624dc5ec8e231cea37bc50f40c79452287408d80c705b205d208dc1291452046c09480bd105e004c0bac011142e20bc2df87d713322d0433e8b690ad2074208dc1291096004405e8a6f13de281c521817514e61c9c6a0811a82eb1afc2b0413f921a10f4538411d823a284a093c15b10961cdc6a08415017a049c09f415b909602f45928dfd0a8a2d5209fc2bb027e2a444fd8539149e2a2c255890c827f3b4c4f38fa7146a1af466541278e6e212c21e411d93fe20bc009411b94521ba408e8a310236004a08ec82f1da628cc4f38a2b04ba397208dc279057620bc53789ef14861afc0ca81991336257c5a58b9713721c8449b829d03b238044e0863d11fa19ec09f40c7817a20bc00989ff145a28ac15d811c817b02f439b86d910960e6a05ec2eb017a031c50c811b082a10840938101016e0bbc00884b104ea212c3728bb318122d5450f815b12862d5c6fd803282b733bc49b899b07ee1f62093ca2902370bac17780bd018e004420a811b05b22dfc50b8a1d143204762e7882f0ad21f5c7c78b3105f1046e05e8a19018e00441778415143e02dc08d84b1144618ec49b899b0fae20bc50e40c790960cd41618bcb02960dac5d780c68237148c5108db716fe1c9c16582ef04ea212c05e84150456047462a86e5176635dc27d811b0649047600880b70a1a287a063c27510961b945d9817516aa0a9205ec84b0252049c08e87370db2179c0ad8175017a031a0adc84b0db2179c39b81f109ca084a08ecb7f1096056c08e817484bb20bc1c4415b825228a409480bd05d6056c063873f04ea1b944258bb316aa0b6c26087fe818f09d4372884b17662d5423c8b45100a03f412e80c685b7056c17580bd02520bbc16d8a43148a291c40986b919950b6e05e82eb05b6106e50f83f78d72288216dc011095633bc3ec899b12be24dc50f80b70a6a0fdc16d8a0687ef09f420d415b84ea1b944258bb302b50b6e7588a0a842709d44258213168a3a7c12e84a316aa186c16d40bd8d9e09d442583f707c22ecc2628b550a922bfc3d480bd16f515266068dfb0a29105642584150e7e2ebc2608c10864b0c942a3c2ff06fd148e42586ee813f193c04f842d0a45136e4e782bd140102e62558569017112562e888ec8833366c82e439381961ee4089435d9e320d7204dc2cf01350cee50084a9140508ae2558d6a82df267c1cf40ff827e0a74332839281b318ec4cd8999169624d449b8bd917da05bc26d85490a8e0a046a8822b01fe03646f8871706761d3444c432b97760cac1418b65175e207408a8260871315a42df84ab133626644d180f3169624d45a0847312a215bc26c85470cfa12541c484188aeb05ac0e18e908adf15ec2b745718d7a27ba2b5c63b0e2e15aa1a3c9a312a215a41a3456b832619d22b2cc4f0e623804628456384fa23f458c86768ac30654255863b0fb224ec4cd827b04fa257c5a587310cee23f4299c4ab0aea3bc2292ca031eee3a6220dc711175e19d433980fb083510f6361864d087a120a27eca490c76291218dc0f1095e13ba09bc1370635131e257803282df12ac0b743ef841603b21f2c57514a10e2e1f7808710f50bee3e682fb0a1e0f941c590388923109c27c81eb83d603c47d544859662110674c880b0b7e294a218c4f910c213ba20bc99305a910465b48e6514a50426084802487e333b456d82b28707108c00740f981f241721bcc19501910b2601782c882330f8428f87cd0ece1b34252842b017a36a41f3840907e20062006c49d001a2b346d08b01041604641918485110e18c21b2c00d1b422c040108430867311fc2ad8b0904e61cac037838283cb1b940f242c79c723f3400742b18f7a197432d85608513109c386425b8ae61a9211bc3e9155d07ae07581611b4213820b0c42f0cb61c1a005c6e508820fd40128161001507363de865b09c20c1a04fc203013e))))) (q (q (q (ReplayFast.packedGroup 6 0x2684435895f17221a4c00b84cf0e2236d438e875b033a28c484189e719a61afc43e88791176233447d8004814b02f414f87d713322f645a0899b172e0e0408089fd0d26412452e9031101619f440780a508ae1eb431d8b33171a2612052c0bd0e8e28ec388819d151e1c543a782990f62029214fc101002e11f407f425b8a32096a080ca2902021f5a12dc0bd0976037c1e98ca91652078c4cf839f09e22bfc283845d0936144445887a4820305d4080825b13362dd400b829f054b13dc06f82d50a322ca40a9899f0ace0dc214fc2750d9e26645a084410822202450e8293934625444cc8b4113362dd469b856d0e22057212dc99b16ea005c11e87f10ace05b2127cbd9168212c42e78e99171a2ccc33e8984847b1b3c3888db50eb63d5a111c0ed006505be16a8b290a3205ba080c01702022a0c11180bd150208f435b824f0e6629ba127c0bd1502215407f81bb0ace3df46c887f104e626ac6908b410e8e2bfc74c8c0d1652295211ec0bd150233142b3856d01fe29ba111c0bd15021a4c00b87111b6a1ba406f81bb017a29542e784b1150229bc2b687d701e611cc4cc4101945227f400b810102ea088c35b86bf047a1ccc4f7423d90aa03fc0dd85671efa36443f88273135634845a0874715fe3a646068b2913d5088e34984cf198a159c2b681d501fe27ba109c8551b9640420eaccc50af21f544cd895f0aee2dd43ab887911f621f446688bb13322d044d0886b000904064fe8693002e133c080817513ca06f638f87d513362dd45df871d10fa233443c88fb117626645a089a110d6257c0024101817a1c4420e86bf0cc636d438e80df037627ac08089ee800b065411e826303aa06f4002863f076219da0ddc8550d9a03fc252840f1ef906461a08d4682db00e42ac84808237058c0ec410180821f5a07fc6cd0a52150c82d801915fe0e6404a8d2081a7129436687a0819b0d644cd4017802e0bba05dc0d30321005e0088a17143e005c4fe8101017a03fc1af8037095633bc0668db50176096c49b821d038d02ee05e835f006e033420f80ba819b02f42558a8914ee2a3c35c8da70ad2266c4af8b4b0e421cc429980cd09b103fe05e83d70fae266c4cc89a316962dd45cb8b4112a205d43ab8ed7017603fc08d86b914e22e145458cd5070a03cc3098a2f1b6601a46f9861682371f5c4cd8ab102d902ee05e87d713362dd476b875716961ebc3d8827b04fa02ec47e86b9170a1362080c6cd002e27f40dd835f006e1d8c420817b095633e4109811b0202266c0cc8bfb13de088c4ea4213817a2a3c109893b13f2088e0698ebc837702f400b89fd07ae1f5c4cd8b4b16ea2e5c0dd817500021d5c07f822301be089e4b5815281ff1eb431f80fe844702f45ba83d717ca24dc6488a5314be28b42558f0f02a61c440f5c75b033903fe31e83ff01fd06ee05e801707ae1f5c4cd8b75169627f43d8827b04fa05d43ab8ed711fa25ac26c40d384ea0b3c06941b390aa2f34388825b1e6a12342b38fac802f005c177406b8632161c03540c78eaa2b4a05dc95f16962dd455889370eae3b5c2b14017802e285a038c72119d220ac5ba87571206000449a85cf177e399443a89c51d56215c1c68502802f287c038801701760bd44f840bb802e00dc0ba8db500e227f41af84ab0ae6320c06381b301761f644cd8b4b0a6622aa0d9c03713fa0d7c4ed82f506ba15844e340c7806e27f41af8a8513b202ec17a856113e501f60758d6703d5005e50f8071018e06cc03e86b90d7e005a03ec9fd018e06cc0ba8a29017601c44158b0d133626844cc8b75156225b45a087571dae01f400b890319d221f445d81bb1a1a0f3428489e4802f14dc25289f30dca005c284840b07b230642a141b393fa031c05d8537094a01c40ba82230d6e06cc4f84223945220ac586899b156201f4111863902d9088e29b84a513e61b940d9c0170916120205dc2b7057602ec2a18d911799031e4fe807100220fdc0ba8a291056031a0c0c51f094a3eb431a86232021031e3e9899b16ea1d5c5a58af1156205b43d687af0c720ffc33380c713b105b63e9899b16ea1d5c4af8af10c9621d471081b304fa23f41498ecc828b21545e6827509021c446b387471f5605641fe40c38ace051204cc4a91fbe030c830407185de060404c80708237000483c8936813320fc3b180370d9a14dc252824f0f521e843518233184218aa038c071142d01f641586bf032a05b44cd895f16ea2e5c55887571dae37444e0887511fa0ae2038c17500e20604053805d0022074c0e840718302088c00880710236026403e41d38a161f5a08dc0bd151e026405e8a810a4210744fc811b0ac228ec246846705f501c60e98223030201c403ec127105601f43eb41d3817a088c0c08a5d151e31f480a80110c16074c038c50907be01c20e9c0bd150210744fc90490fb215840e9893b13361c5438b827b12be2d2c5cb890b0cee163426b810d18fd088e1118a12820f104c366810715fe0f9a111c0bd142220ac0c0822300221f5a111c0bd142220ac03ec99b16ea01f40a9418185de02f40c08763006e27f41118a45149a136c27e8db503a612044f4422386be1d8c1b7803713fa1204111410189561b045198a370c760402111c4ab042636d41ae822313ae276c4bd89c6844715cc25586c1190628cc35f89e68427) (ReplayFast.packedGroup 6 0x147403a408b9452080c00282b901161f5c4cc8b4113362e5c0f486d9078e0414160827503e6050c3de865103c213840d2867f038a203c40583410e8e0c0c3d284a11f7507ce10187d7000e214c24241438f360f1c36c8bb50d1a1f0432f818904ee132c14e805b0659022e160879b07ea1b6428c844f17360e9421b82e90ca2197c0f9869f0116143c164802505fe13340a1850685770c7443a42b984060aae3eb82a7886a266a09bce6d1a6604dc62e425b825e0eca01cc529094a00e482d85431d4e058c00c851b0912359c60f825a853f00c43af839684b721542948ea7094a00e482d85431b32058c7d58019086631e20b6c25b02d9001600282ee817b02f42884299817a13fa054c0bd01510a4e05e9014851f02f41d04249817a0a9a11cc0bd1bc108ce05e9028844302f420f41c7817a071a10ec0bd2061080605e8200840f02f483b4203817a0f5a0eac0bd212d073e05e8400837b02f410341bb817a22c20dcc0bd151d06de05e832e835b02f45084195817a277a0c7c0bd149905c605e8a88829f02f453b4145817a2a5a099c0bd14b904c605e85b8825702f44fc404f817a28ea00bc4bb002e01f417f846b009d029638f813280df015403e8017035a13e2015c8550055005e06e807d1f76396c1818203159a009421784cb09f1001e2df8292800b287c05e8005000e01bc1af8017038e2a24538856d006e061a00bc017000e02f47a54017802e133c003806f06be27f435c80370faa266c0ba8b751b6a34dc2498a7280df02f400383d702ea01bc4fe8a29000e1ae43ea899b12be18e45ba8101120626645a089a112da1d4c50e8d5b01c6172c09580a481bb13343948490814b268c4a880dc80e301f418186a105fe112c027c42d080d001e003800513fa05d417a80371b6a288410e895f191e2792003ca29014a1ae4027800700e205d2080c71f0fe6088433a40ef8d722c344cc8b41134225b44cd882b01de0c5460140ef96ea20ac55d86b90c721d4c48189c51c1639c2052c175000a2a2c415804f000e05143eb4071905605143ea404f82ea01740ba8db5002e013c25d851700de1ae466287d50ace053c4cd406f800a2882027c1751b6a0014677860b002e133c02786b9198a1f544cd89a11332257c5ba896d16822f645858ee30fe608840eb806f1426124c548406f8d721d4c292807109262962027c00704ea05d40028017099e282c5458a8514ae1f5c4cd899900de2d042e7867d009d01be6da860b16ea220c249875702a61fcc35b81d71a4210fc3a38af6809f33bc258804f133626f43ea8e990d6e05c2027cdb516ea220c0008721126e1d5c0a98bbf04fa15dc027402b88fa1234753400782ea01744fe802b02ea001400b80a5018a266c54589fb13e2000451e899917b226844b6886b0dd2133c42a80ef000e01bc52f400792be065431c812d16ea37443ab84b1177e24dc43a8007130217343ac40a582ea27f40158005002e03144cd89f113322d044d0896d10aa040409886390ea6063c7d580a4831f145c5ba8757024a057c2f589c50c5e2efc23e409590aa3eac3d087a3093a0252098c10110aa03144cd800100de28d2080c9f1018a266c4cc8bd9168226844b68001020218e43a9813113ce27ac03880ee826303144cd89f1134226645a081010c7225b43a981b712be06544a083a712062dd43ab8935099e063c5df80e310ea21e42ea890111f6203c07a886f026212dc2a741b79336257c0ca8941074e26645ec8b41134225b4038818f88fa0154093c52909d501c631c84b1126e09f403841018002133c4f98a3501de06f40ea40ff90aa01ba077c85500aa11f418d8ea70072123c31180328177125473240b581de0092052c855014900ae0ba80050c16005c267802b016a20ac093404f90ea30cc460804e816b36d467789f1018a25d44cd849313e900ae6da800513e2284c5058a0d13c63d644158b0d202e33241f6899b133206e40db895f16ea220c5a08f9d12ae1fcc57b880d05ba00aa037c1811efa16843958273007a01bc37c8faa814b06047e7803d894a2eac0c040079e66001a002c0bd000a00f4052803707ad029601e875b0902029201ec0bd000a107c08b803c814b00144148017014714a4051403d817a0014414801707ae05d44158a13024e09d4294803c81471b3425280ff03763df411c82330f522bfc0af8526800b05d400280a518720d7c01b8db51a6e05ec05140a5822e001200ac7631082301a002ca29143e001408089fd02ea005c0b680a50fae266c5ba875704920e143eb899b16ea00040c787f30632268c44f89991682073c05d80150fd6272c407867d016a23aa124c0a51439063e00e8a1482db1b3c16a8ca907c22ca40f1852d0895029600b847d02d900160028a1e803b1c440f58db4800b00140ba80170fae266c5ba82a4800b02f414f8381020227f43498017099e029400287d713362dd43f987f1021a1d5c4d1895113322f645a0895f003a1afc4f589ef05320e1443a8901031e19e43d6863d07a9063e0c78665051e12d200ec7d713362dd43f987f1021a1d5c4af824913d606546e8801d1a3509263eb899b16ea1fcc3f88757134625444cc8bd91682257c14c8c3b0ce627bc3d68385174e2d74599824911d50a66086844703ae21e42e288fb070e0dca002c7d713362dd43ab89991682)) (q (ReplayFast.packedGroup 6 0x9f479984471bd101160028007008e022c028809f0032025408e86d7094a0b6404688550cc220ac5af8b4b172e220c3eb89a11332268c022896d16822f6444f80910d7a25f40ed8a5913b612a40c18c71117e159c1d38c43080a023c1e68de9125a3ccc2dd853f03fa197a048c82b0fae26645a0808d012206144f58e2913ea17642eb8af909ba19044768b0704821bea04fc855201205942a1848f095e156c1328032811b063c4f48a490d7a0ae4586408b8c9e1c9403e808d05fe022c69a8fab08d20c6c23f809f0ab5014610686d900a23eec243865f0aa9011e51482ef023a0254003860b000a011c0d68171031e0a4c02782790242081c0dc86411b3e22d449088cf133225dc70087d90d7a04ac5e687110cbe1bdc37a848703de150c11c843f0b19048642a86d7094a1c94020854b02be12bc1398120808f215400286d7094a20ac5af8b4b16ea10d45008a0b13fe280c19d87d711d226645a08bd91666200c023821705a6156c506804102be12bc31841218ab618c208ec007019a0012072c99b13422664000896d168228d44f381db146d033642a848d1f5a0334243865e819b21542468fad0a9609cc2ad4095800e02160e5800480a309d410688551f76039432f81630aa60762020c7250129001e00382ee802702144cd400b8fae03342bf4007943a05d400586930406010400387d7133600a45a58a4f02c2284a003c0050016001c028801300821b0c32682030fae266c5ba811d0242293c1478a13152209a42bf87f50fe21c641488225060a24da090c7d7024204dc50041218fae05544b580f302410556524808114b104861b38356823b1f345b0895305fe0c0401684bd024100a62b689a312a226645a08b910b7e202c33e80f30c2626141ab802880a3001c10187d7054e0472009c16b12b637b2003c00b0406010451480050fae268c4a88999168209d4361864d000e01440098a170afa33540408711038605742dd8a1902432d8423382ff006603c420384ef0242114c09840518eb61c940ce85751bd9010600280430015004e3eb82a713f9002e177800b0082080c002866100262a2c527814514f20a3c50989fb039e2fec35e8af1133626844d18cc50fba2d2c435896d12a2089418588d102aa2a4416f898d1cd6050455e8e2116da232c2364013943a05d410180410016004c50b87d713322d044d0896d13362dd45c880050cc215f466a80810fea0c2c0be80511416278c0148a0303b616ec2df8a0d08ce01d2028c99b16ea15f43fa830b044a2d2c4d189510cc2356c0aa8a2113362d2c5ba857d0fea2344028828b144501164cc8b41134225b40348045034b076c4e3417d84061f5c4cd8b750afa1fd466a822513322d044d189510c2603cc5a589a112da21ac00989e7046627fc35e81db1ab623842248ee909b2137c3d68069052e04b4655400b80160bba0b0c8950005002e0058a2882ab1ba447084450892183c26c85bb094e12ac03a414f831e0004515400b80162872042cb4b0ae63104001400b8406010404287d713322d040058a1705b209d400286d9029e0714040800700a2280a0a7c2030fae266c4d1895113322d045ba86e90e4a09740ba807d0afa1fd40ae830b0b7620542348074810b080c0058041142e021450e408b80fa34d4384870702fa0584104842d0646088a042c0050db21f5c0ba89a312a226645a0899b16ea0b6413a80071f1215f423387110fea057418585bb00ea27f4028c99b16ea15f43fa89991682268c4a8861301e62d2c44188d11442288c32087491cda263402888ed095a24241208c4c80eb01f4203842f085a2b3470b400b8082080c03a800b0fae02140458a01035a04de0408a028117080c3eb899917b22d0413c82ed02e204cc10e818f02aa202c34b8be4810b28ac0278081145901d6503814f05da28c2005c0410406002c03a8a01035a282c4ff8a0d17f615f466a899b13322e4401482d30e322dd45a085c9171e382c7364075840601d41018a2b03aa013c51a8a3717f603cc320899b134226641ab8b4b16ea25b45a085c900a21fd4736890111022344122821f126d002e020820313fa002c03ac2ed02e9002e00287250c9e1ba436c8a2b03aa013c5fd81050d16132412e899b074e06945a584df1ef601a42168427139a0b3c005404180820bba028cd5b00a20aea020c08b0406001403a87d7010a2a2c0a28a7914be27ec0e786bd06aa2a4432082df008207a40f9404193362dd40208d36810b080c03a87d713322d040458013000a04dc100814f038a1c94042805500de037404f84cb0049080600283c70dae0414101808b00261f5c4cc8b41134225b414e8a2083e71b5c1e380550dc628143de865103c213844ad81ab06420c1a09bc9991682420c40583551f4d01d60458005026e01d40e741378406022c00981f30402053c0b8812b0fae1af44d0899912da2d047868277026e06e213bc277002d07ce002807503e50ae64d0899912da2d040ed429d9446076c4f24277800a2cc4042c5bf0e4a193c5b4880b110a0d043a3812f07d206ac1b68dad159a0c8c181407589760f1c36b8519086e01d42278f93134e1b8c04287bd07ba0d240f041f3946a279c35e87d5134226644b68b4103b60d5451b41c5840605c410e8d330371022e04589fc82870b4c16f8abc8117022c0ba40758976) (q (ReplayFast.packedGroup 6 0x2e3c5a880e2800f15b452140058dae146421b83c71736047c20584a10179000617781750002001c08b8001008e001c4fe835f000a002c0278a210456285c4e58ec513c9013e0b28841094a14dc2a1900915e636442f686a31e9a329a005c00105ea001a002c085000305d40238001000e0d7c4fe822b142e08842b9800a800305d40028043008e00040038037008e0884009c7d703822662000c005078e1b5c00389fd006e0d7c29882c505a20e8c50287110cbe1a340bc807f12b613d46c88115060e000400987d9106215c40e340478252001a000c99b000228c451b8a2d008b16f406040138fae2cac4cd8fe71461001e514800705b20254054804500260bbc072822b02661f5c2e7899916822f645c68b331cca19f44764013808a02541778175014e20ac0e98a16800f025405480130d260114003806901fa02dc11580470fae04cc4cd89990b9e093c5ba811d04d63d8c0ba4047905603b2003c005000e004c02380b7008a02a404a822b0d86026c02781451426297c52789fb147a2a441888573000238ac035892f00c6129480485bb1aa20f3412383a718f64184490892b0c8e23cc5ac81b11711013e05382ef02ea20ac0e9804f1401026e00280070136004a099c22b05ae04cc50189d1147e15cc605411d829e280207ec145023a284a05ac65f016903b60a280e5905605d2034c25300d22852059c4a50a3e0f842378fec815300140038013013202a2027c82b01661f5c0278a2a8153215436180d50f9a193401981af15f6094475283eb1409004e00982ee813f2f6c405404f813e266a020c7111989004e514804f008a001c0028013035a282c0548040813f2d2c1ac8e4c8027004c0ba405181320142009c007000a072c02780451056027c04c80130153001c04c834d000a15040af882b0dae215416c80a10fae266c5ba8e4f1ec60c2c388837f03ba09cc07e8d3101da06ac1dd86908143072c42a8a3f011a27a42e787250d7a42ec0ee409f9056072c02880410027291c0098a568083014436b80411056072c42a82d9142e15cc04f87d7133626844cc8b7512da2d047b187110a7e3a6452c81db13d5027e42a820d179a09d42408fbb0e22197c3a3819117c5014636b8855013e0144054801902ce02842388fba8153027c28f81cb0dae129442a8409093e0f7414c803304da046a050c85520120594382901080a3027c28f81cb10aa083413a84810532058c1b4811a809f0bbc0288045000e00140278145142628f429c80010622266c0a28a8b005e12940e58099149e297c2b989290fb2278435e8537039227ea027c051008a001c02781ad141627fc0428a010142280c04cc15f10aa129404c40a1895615cc41581830fae3e3c3fc899b08b2219a027c051000e011402780b302e9013e0af8855009e20ac0428a2b094a0264516801380261f5a04cc5eb199d014602882ee80d30a840fa81b680a302842b38045000e001425286d70396014403481ad0082013c13c81450266173c0c78171015206e429b8641013101a60228007000a072c028822b0142159c33080691426282c4ff8a03140220ac2e781831f1e25144968343068a1fe41e7839480d30144003800503961b5c0508567008a01a45458a3d0a72297c527813700020c444948829133627843ec90090d7a146c7aa89fa80d3001c00280a10ace20ac36b804101ca1f5a028c007000a072c0508567008a05345458a13147a293c25581450622072c52786d710aa010454886410a5e367c03489ab13c21fdc804871100a240420a6c175000e02842b38045029a282c00281cb140212ac4ff882b0dae159c0208a0d0c82055435e89e3016e06ca0aac82b161a33143ee89a113320c544b68b41100615320a6c0b3000a28d441586d7008203945868aa70d7a27344f382cf02cd0396415899b01ca2dd466e8bcc826f05141768a3c81430284003800503961b5c02280410a8602a450981ad14063ddc5a140a98152051408eca3d13c21b0452740a9845602a413c80b302e204cc0ca818f040e06e42e780690c823f7c29788c71e820f44187830d127206c470540b390560bb2054c04f145a3e9c5a140a1800e001404fc51f094a215474e862b02c6404432f805184da152a022c2ef000a01140038051012307c404f809102be12bc1a680f102b605340508acc812321543618aff0152058c04840a990aa1b0c57f808f0123197c3d087a309462c0a047c855090e0c8c2a9855080a3014408e8a13147a14e40028045000e21540238a910122278452f8145000224bc44e8311094a010c527826900d2223c494806b053602cc29784470ace233c323864918862374047838e812300140038091008901464fe805102e9024625288552012150c25784870ab62bfc166405190560aaa023c6c302d61c947838234808b0bbc0238095000e00140228a13151619840458a9100a219044fd86bd019a297c13487d9133626844cc89a3169626344b68bd9113e09ec13e8e6b164609a452f8145149e182c04f89e107f601a445f8585016637a42ee8386808b011c0038005008a06b441587d7134226644b68b41141606b416c808b141a01440ed89e2808b288404a804705b20014003808b00a2023408e8661013e01140ca8133052604ac10381b900d21af432080a90fb2266c4d08b4b172e24dc4b681bd12fa) (ReplayFast.packedGroup 6 0x26645a08bd9142a28644e58951134221ac4cd8b750d2628a450e8a1f0fd62aec21d8385171e19f40a88abd0e9e2e7423b88b91196288c2808263034e02ac4f286bf02d1004600080430f9a0b5406f84bb0a32105c0b782a5022618dc6da84f108ba26c41d387df12c2062433c8a1e801705d4000802108b6029c51080010016011401a802108b600dc1af81cb025208ac3ec899b134226645a58b7512da2f6450a89cb144619044c68a1904fe0a0459185d1142e27942b98c711cd6019c44083a902820042022c00b006e02b450e87d900160d7c5118045143100d602980008043288402789f100160bd401086b9006a3c54537404f94421f6400580210112026c1af899b1332257c5a58a1f009e28544e58a1713ca08c407140ad8252002a027c04f0015026e17a800a811300840058c6f006b00dc6da835f16ea3a0c03140219442026c4f887d90002026c4f880211062002c01b8cef1b6a0d7c4cd89a11332257c5ba888312da2f6450e8c230112285450f8f9d074e02b450c84b117da21c414089cb1446279401a8e6b019e08c42b385d115520d6c18a87f6815b00040448c230f9617a428b80ad19721e3427882c91e9902b62f485170d5231dc65c409b80160084034c83105ea287201ac0b103163632010c00b006e36d41af8021018a055c4cd85670ada257c50e8c23143e3e741d380b109d50086259800104ea0b0c0058841006e36d41af87d5198a266c2b3856d16ea1fcc18585f906f604f41a88a1d037e1a8c058862a803f0404623400b82ea28a400f8a151056002c330803501da008411587d7133626645a58b75168201a42fb8a170ae62e2c7b18e4f09b20c4c22488e10e9e0332010c00100161f5c4cc8b4103d217dc3a3809b00420ccc04185a5050a01ec27983c11c721f7c34087c08137000442a809b07920f0405a8e390d0a1f7c27182f68137000432f8855045a026c3be84f309e23df431280ac8137000432f822d0d1e06a47be826e806b00d40728000806b007c4158a15161a266401a8a1910aa2d044cd8b750016072c09084a5142e2e2c0c1894901361d1c29f82190e22197c1368cc502c6121c0fe80c3098d026e4158af91c160b4c51140358002007c51081e90016285436b8053006a193c392868b131e32dc0d08469013503be231838309e503b6415809381261f5a00fc001003e0396005845b014d0336189887511c211646f18af881370004327872501d2041448f868b07760a1c04d81a100ee135482e40a793ca1af451040418002113c3be8436803f000400f8041161a266c5ba8a151056002c22d8093014e006450b8b8b0ae6393c7b184ab0626033438888550dae147c252854b03ba102413682e0819b198437482591979029e41580a70bfa285a00fc01f019a002a01acb0d13322d04415880313362dd450e8b8f0069007e51080010082002c50a8b0d00a6116c00c86d708ce26645a089a112da20ac40180e5013603ec00f8a1d006b2d447868aa90286288a00fc001003e1b5c22d8467134625444cc8b4113362d2c4d0864f0e4a04143458197074e0eec1438189034223d4216803500ee135482e809d13ca00cc7d5896b143a285c62c826d04be03cc30984d903da2aa43d687b1095a38cc6fb817281cb1b5c1e284a1020a10141e68c631445026e000865f1612009409881a901d23dbc34887bd11de10c2020cb0d001601040498095800212ec28b878d0f1e008c19881a910aa197c139836d047638e469687df03f21df41179011160a13a417385db0aad024e5c8882b143a020603f8080808320ac005801b80020f1c5cd8437012608bc2b38040801705d402e800a80230c4c3fb400b943e28a4510801b001618e435c87d5133626844cc895f16ea25b45a081010ea6285450c8011138a2e2c50b401b9442006c0778a1480372884000801b00aa11f4305800b03d21ae43ea899b1206285404d8db50c0600ae000852903ed006e50a8a210d720252005c17500ba05d450f8a291442002c35c8b0d1336240c015860b0d722c344cd890301de006c04d402b80fe257c31c86b916ea04045a5800b005628ac03c801b198a3bf43f9407980fe393c03c8e4c803700042468db510aa147c2528099030218cc05483770671002e50f8a2914421f5c4cc8b41134225b44cd8b7512be00ac31c86b90202002c00d40e3895615cc7268bed016f017c1df40a98e2236d47d587a681371ae43ea899b12be18e45ba8101133233143f98f9d062a075c1d6887509a2157200dc07f04061f544d1895113322d044d0896d13362dd451a8a2b146207545198ce91f123c343ee801b01e62202015c17500ba00aa01ec90501e900ae514809b13e21f54054802b016e02640008999168226844b684bb0a2e1e3451a89e710aa076c51b8d671f5600f204dc09b02e9030600081a303363df408440b7944203bc50f40a982ea026c50a8a2913e2080c062899b13322d044d0896d143e080c5108b751576002a04dca150136287c51480ef1441026e0008393012713340494095812a287a005c00b1439025610187d513362dd455d8999168226844b68a1d00162882042c07f04062a0c53780818ada14f203fc28d000101ae1908d6480d30d1473840639a6e1fc42b98a42808f28640408a16804f0c6c0138032802317641a2880e80030044000400b96ea)))) (q (q (ReplayFast.packedGroup 6 0x51a076cd2701d905766da814b8976002c08480c3016a028c09b80cb027a052c0a483bd084a330206ec0550016030c06e80ca820713342658103015600920acc0c300aa1f020aac65d039900061c5800082a30984000414f87e200020a6c2370001052e158800082930b1c000414784ce00020a2c39d0001050e0d38000828307dc000413f95b6000209ec2f10001036e06d8000827706fc00041378452000209ac993000104ce172800082630a14000412588060002091c5130001015e02b800082430a8c00040e981d2000208fc77d000104765b58000801f003c00041198a0a0002065c0cb000101b60368000822f10e400040498092000208ac4510001044e7b8800080ff01fc6234111867a0002084c7910001041e1fc8000820b1864000410385e6000207ec07f1f4503e66dd800081eb260c00040f39a5e0002077cbc9000103b65be800081cb2f2c000408381060002071caaf00010386159800081af0abc00040c38506000205fc327000102d618f8000815f0aa400040ab83520002051c2c30001027e0f48001008a11a4661409d93d21af452340698ab601a203bc9ef0d7a29c2034c001050601a2038c9e90d7e2912034c07d008a01a200fc95d204a01fc31d87f1021a002c16c8ee3003d01a623484f9004e109c1084045800201f410588150cba0ca43948288805f2d2c5ba8078802b0004233831f050601c2005c00b002a00d46dc40158002116c01782f50002287c017835f02ea01a450b8573143a20c401b884104ea36d40a9804513621adc35c89251442393400a876300b606ec6a68438808b01143e940698002116c01780a3005e002c15b8037108233bc5108175143e1ae46da8069000209d45508c6d00c60c2c0c487bf0f72052c0f289af207d018e0008aa11dca31b2029c9e9057e273a017c0010016030c01780b500a628a40ba882b000202ac11e809b179a12041858b0908c21d1c57f87f302162f842fb4053800202d4055802f00160adc0298a2902ea287404e833f00ee1d6c0314077801628740ba8a170afa287c1018db502a626c44da892512a2285451189cb0c7602bc79b8a1880c7000413a86cf0e462c2404f806307b620042d981df0e95018e00082750d9e1c8c584865501aa02ac0318d9d089a0fcc0ef87a5056a01dc6b3406380022c24031874a813f000413a86cf0e462c2432a80ab1de6164c63283991c3600cc01281591796027c1ed870907961e54205409f88121e544b4409d8002035413a80ab0d9e14140d38db5013a2c240658103108a036c3dc83db02fe0ee43c586b1080a079c0ef82710d5e0ad204ec00100f612841e187a50e8e216426680ee805f000400580c3016a008401740618eca12643d2402f8002080c005806102ea02d40558a1f14520adc06a84c504ea1b3c3e683e101be05b46da8a17005e1ef471c8ea5174a2d840d787470e6a027428a813b10da2df405f830b076e052412189b3081a108c4bb8af710b229ca04ec5bb013e112a017c0010016285c1f0817501560adc06a84c504ea1b3c3e680d7005e03840a3809d0276078c4368b1b017e3aec80581df0ee900be0008275005e110c7d08f831ffe3b640ef81b481af131428a85bb01be0f843678db501ae038425e813f013e016c3a381ff1c79038657f86b281af037c6da84c5005e1d9424d846b08561e9409f81bb00b603e2030c061000103563b9800081a7020452140b582ea000405a80c30015033624784c6816b000422d8275016a215400582b7145220ac5de84a50dca033425c8a20819b20ac4cd899916ea2d043f9830b0199033e4fd82bf13c103363d48edb06f502d6000800b016a030e0298db8816b000450a845b0002080c17e8a29133626844cc896d168228745ba8b8f16a2288450f8f0d055902ce24d875f0f4902be3d8828104fe3fc46eb84d9015e0eb42af80d68043041c01040b190aa004a005c00b02e902b61a088328157044400040a38002141400a40298406293c0148a42800f15cc00340898a760002031c1a302690136000846903360132008c0010c9a3dba005c0110016045c02e806280e70004366864d1ede247c01284870155018e000800b0022014c0108855002612943eb899b13322dd45a080890222006403980a30e221fc42b3806301570004366864d1ede247c012816310aa042c2a98aff006609b410c40a380021b343268f6f123e0094584851302c621540ee8b3d1bea1d1c0d082a901c2048c2fb855a81130004005801100a6215400987d713362dd44cc8b41011200846da8153135a159c086830b013600640518313014e049408585730aee292443a8a4f1bc617da053c6cd15fe2cf469081bb04da09cc012803308be125a051c07f147a28ac5168a3713ce28cc0c180c90326311a04dc001090215644c5408990aa004c3ad81d101a61c443f880638ae6285a010c6cd013202cc08c901080270004051850517990046010835f001600440098221009f1f5c022cb7700c5004e01b87111b6a005412640118442000401080370016014c00880128043008402282030fae011e51480471439011600082030042002c3eb899b16ea1b343e683e101be01143268e1f0222035448f86b1035e307458484550e221dfc3c1806308ce1522022c2030fae266c5ba82268043000400580430406004402987d71346) (ReplayFast.packedGroup 6 0xf63ea899b16ea2d2c00582d90ae612ac72785fd198a2eb45358023889203f2002c001001603cc3ea8023007a001400d804503962872022cb91010228a200dc05503d205640a2811f020613ca002c001001603cc011803d006a006404a800500360002011c7d50002002c07982d90046291c52780450092290c050808a80932e440058081013d0116000800b0faa2e4400a808100a2290a011c3550001007e4cc8b41134225b401a800b05b227844ec81a513b5005e25583e4802701a405f80c300fa01940344001800205d2006c0370016005c06e805500de02d401180750996134c25f4001800200340bd800a8003003401a801f105220ac1018a8313c2011454880010026293c2b984ab009227ec06780c90332064c0c6899b169602dc7264049801602d404d4001808a007c1018829001a00d400580c30092000400c8061814e017e1a6815a8003002c05a803501861b3c06d80a304ea06ec000824b01b2045c3b28d4c8093007c101882900260032022c01f1056108201dc0c30d420334277402f816a11a410588151a62130c12a82fe804f002c02b81eb0e221fc42b38027049100b666d8132805719543ad812f1efa14a4015839906c9007e00582d9005a1f4c4cd895f16ea01146da815315420434024801f005e15dc5228a49007627a200fc035005a01140248019001a1f4c4cd8b7502a6159c00f810b014d007e01680451b6a2a843e9899b16ea054c4af801e809300d40068db515421f4c4cd8b7502a6043400580b505b21b3c0518a1701aa00bc2c2807f042e041c04380f109c2044457f86571376390435683e3174204ca022c00d005a1f4c4cc869300161ba432a875b025e01240228069005e293c1278a3e808b012401a804500320034016800b00c60cfc03e805381c60e6417f404981be0032022c0ad005b0034058800d005a00e46da800b05b21f4c550899b1722257c5ba8153021a01140068039006a006400580b50186012417f834b00971b347d0839909360f7c353840509ce0382024c00b001a00e4071813319b608fc07886cd1f4220444b283db09c1011669b857701ca0214539803b8ad601fa01cc00b016a00d406186cf019609d408c806101b60bfc42a80ed060500b600580b5001a00d406186550eb6015c09781431b7200b43888d67198a020c2b380e1027a01bc3538fa106c900b6097814d07560bfc09e808304b5003601c802d001a002c01a80c3016a04741a780870266336c0704039805a003401c803719de36d400580c3016a0d3c0998cdb01c2020c005834f026607b408e8035006e36e41af87d91d0600ec3a38fef042a17bc102804a8077266c44186f7144500e60068037005a00d46dc8039143d003601d805d001a33bc6da800b05b21f4c550899b12be2dd444181530aee15e4036403b805a003401d80c1007b00d400582d900a6293c0468a46807701540068cef1b6a00b401a8db90fb2266c4af8a1f0ce60e9c01c820308fa049a01cc7d91336257c5ba8cef1b6a00b400582d902ae2a840808ee3021a01fa011c055018602d40f48159029e336c0aa400d8046003401c803d105600ea01ec035005a293c4fd8a83151627840678a5f0ae60d8427681990c720ebc1d6806700be266c4d089991d0a257c435896d17b219d40968e730b9a0294554403b806a002c16c87d3005e26844cc89cf149e291404b8a47147e25b45a08bd908ea031c05d40398016011423480350046003401680b500ae01d40668db90406011c062400d89ee008c016803500160054006882b149e27ec5418a8b13c2033c25586390fb2266c4d0895f16961fbc49b896d0462192c7268067007623f401e8878801b00b40cf800b016a00b4011801500c6084c42a803900ae00d4061899b16ea1fc404c84a50a3e3eac01980a90c66003406883770091018e3e9802f1722034c5274039801600542b3800710aa0602011c05d006a00b40058db900ae02d4061802303d233b405e8fab006600e40ab8711075601ec007814f01ea04f466d806b0e1611ec81b403983d2018c2b3856d143a215401c40bd816a04841a683ee80c7002c0618ced016a00d402a807d008a01d409f8418804700b401a800b1b7203145c882d9002a02f40ab87dd0e2203fc042871d01fa03ec28c802300c503964fd808113dd02f62b3851900c5008e05e802308a6117475c812480c713dc0058371010605046d0820b02423eaa016c02d00c6002c01a80c3016a028c08e808701ad018e0168a1700c6030602e8cef1b6a002c16c87d31542266c4af8b751106054c2c3858500d9018e051800b016a015c031802d015b285c3e9899916820134017c7d313362dd42b9802f0fe101360058035014602d4026807d00ea038c2dd80ac80db01fc080821b14f62a0c53e902d1745018e414820301ca09d406c81631ace0a7a02bc34b041204ca017c4ab0ae6002c16c87d316f232f44cd8225089200ba016c00b018602d4051813700ae03e403681490182018c1af811d069e03dc099802d02ed018e02e80a30016030c08480c119de018c50f40c18016030c05a80a3026e01b40a480c119da00dc0f440c18252002c06181470406028c02b80f90181051e084800b00ae06240a58cef18da287a084cdb5006e0422036c06d0279030628b80c0821305746da800b021204dc02b813d03d2)) (q (ReplayFast.packedGroup 5 0x36e466a81870ae601840008a6f0d7e27ba006c003001228a441580350032001400580c3016a02c46dc8187002e159c006800f01e2004c018804a8027001400582ff005a2592007c00b016a001401a80190186038c350804b05fd003602a800b0282003409e84f3022a0ee4270400d80aa002c00280010d6e04d404184e7001e090c1ed900b0852009417f80e3026603c40fd803280070024000800d00e200d4002800b145220ac6dc80030fae005c0178012801b00240028a29006a0064005800d1b7200ac00b4009801603cc002800b02f6002c0028009142e02d4061809b040600542b9801b02a626ac51480b91439006e2b984ab0406002c06182d90842005c50e80b90b7e24844d5894b0ade393472782950fe1005e1018092802b002c05a80050136080c0518009003a25ac3f889ab1682013400580b5006a030c07780d7010e0542009c99b16ea009c0024009807200160048001006e002c00286b7006a030c05a811d069e04a442081330026021c0708131020a05dc68a826d15de34841714013806a002c0e58d27008d00260028001001600240b886bd01e604aa004c0050002002c079800910562e64545400980120004002800b01e6005c00d809d0ae612ac009801505b21f5c2bf899b003e019c5a58b75175a1fd4011c0230fe1006e00580b500021adc01a80c300be00fc32f80890036155423484e1007500fe0b1808e802f001400480130002002c079809d002a0b6410180770fae15f44cd8b4b16ea1fd43f882250e22006c00b8bad089201e200bc00b016a030c00b813101c213840558106802f002c05a80350186021c00b815101dd006e3288bf0802f000435b800b0186016c05784df074e0782009c001000a002c07980b50d6e193c02b80e9007e1c9448f811317e2009409180bd01ce00cc07183630165002600280010d6e00d400580f3039601041018077003636e402287d680071f5c4cd8b751696000400586e9002615cc0018bad1c9e3d8c00b84490cda08944704005883600060058005069e04cc08e80b5000200d40618037025221040048087026203840828d1502ee2094018826d0e0a0b8c310811b0cbe309a004c005108200dc005834f026604741af8001006a011c08781391a4e197c00480f70276095c107800f0209011e05a80c306fe1c141398d3b02ee03840418dac800b00140ba403d8122002a002c05d000a000400ac035001603cc6dc4005802a001401e8a16800b00140008073000a000400a800b0186016402387d4802b00140218000800b1f540028a29144226645a08001001603cc4d0896d05b20a72002c0050016000401e8015013d) (q (ReplayFast.packedGroup 2 0x285c2b984d90046393a003c035001236e4006800500061a4c101804f000e1f5c388899b0052120c5a58c36801f000435b8003000a0044326891f004a003401a80090032002c0618059007a03ac19f8052801b000c021800480070014005817b001200040068071006a00140018db5145220ac00c800b0186) (ReplayFast.packedGroup 1 0x5de05d4002800b02f6000435b8003000a0044326891f004a03ec007800700420174006822b006a00246dc800b05b21f5c4cd8b4b16ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438781 : (runProg 6 (evenMask 217) (s2438781,get4 s2438781 0) p2438781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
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
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1717 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h27 h32 h44 h58 h59 h61 h91 h96 h100 h120 h122 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have good : Claims4 f s2438781 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3208 u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1037,Z4052,Z1037,Z1037⟩,(R u100 Z1846 100),Z2430⟩,⟨⟨Z463,Z3382,Z463,Z463⟩,⟨(R u57 Z1235 57),Z4151,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z1994 71),Z2577⟩,⟨⟨(R u6 Z641 6),Z3642,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1476 u125 125),(R (R Z2195 u44 44) u59 59),Z2738⟩,⟨⟨(R u65 Z834 65),Z3818,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1638 96),Z2343,(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3259 u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1074 6),(R (R Z4071 u27 27) u91 91),(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1881,Z2470⟩,⟨⟨(R (R Z524 u67 67) u91 91),Z3441,(R (R Z524 u67 67) u91 91),(R (R Z524 u67 67) u91 91)⟩,(R Z1295 u58 58),(R u120 (R u100 Z2049 100) 120),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z679 70),Z3707,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u96 Z1509 96),Z2256,(R Z2775 u56 56)⟩,⟨⟨Z880,Z3862,Z880,Z880⟩,(R u65 Z1681 65),Z2366,(R u120 Z2906 120)⟩⟩,⟨⟨⟨(R u1 Z382 1),(R u120 (R u96 Z3299 96) 120),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1124 7),Z4114,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1915 6),(R u57 Z2499 57)⟩,⟨⟨Z565,Z3517,Z565,Z565⟩,(R (R Z1400 u27 27) u32 32),(R u121 Z2100 121),(R (R Z2668 u36 36) u56 56)⟩,⟨⟨(R u71 Z723 71),Z3746,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1534,Z2280,Z2796⟩,⟨⟨Z928,Z3884,Z928,Z928⟩,Z1727,Z2386,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨Z428,Z3323,Z428,Z428⟩,⟨Z1164,Z4132,Z1164,Z1164⟩,(R u70 Z1951 70),Z2541⟩,⟨⟨Z607,Z3593,Z607,Z607⟩,Z1434,Z2147,(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨(R u96 Z777 96),Z3778,(R u96 Z777 96),(R u96 Z777 96)⟩,(R u96 Z1617 96),(R Z2326 u125 125),(R u120 Z2836 120)⟩,⟨⟨Z986,Z4031,Z986,Z986⟩,(R u100 Z1780 100),Z2410,Z3088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3231,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1045,Z4056,Z1045,Z1045⟩,(R u100 Z1850 100),Z2434⟩,⟨⟨(R Z472 u66 66),Z3388,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨(R u121 Z1260 121),Z4156,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u71 Z2002 71),(R Z2588 u122 122)⟩,⟨⟨(R u6 Z650 6),Z3661,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1480 u125 125),Z2214,(R Z2748 u125 125)⟩,⟨⟨Z845,Z3830,Z845,Z845⟩,(R u1 Z1647 1),Z2351,(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3264,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1086 70),(R (R Z4076 u27 27) u91 91),(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1889,Z2476⟩,⟨⟨Z528,Z3469,Z528,Z528⟩,Z1309,(R u57 Z2067 57),Z2640⟩,⟨⟨(R u7 Z691 7),Z3713,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1513,(R u100 Z2260 100),(R u120 Z2782 120)⟩,⟨⟨Z889,Z3868,Z889,Z889⟩,Z1698,Z2371,(R u120 Z2910 120)⟩⟩,⟨⟨⟨(R u65 Z396 65),(R u120 Z3304 120),(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1130 7),Z4118,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1924 6),(R u57 Z2506 57)⟩,⟨⟨Z574,Z3545,Z574,Z574⟩,Z1415,(R u121 Z2107 121),Z2677⟩,⟨⟨(R u71 Z730 71),Z3757,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1559 u27 27) u32 32),(R Z2299 u61 61),Z2817⟩,⟨⟨(R (R Z948 u67 67) u91 91),Z4016,(R (R Z948 u67 67) u91 91),(R (R Z948 u67 67) u91 91)⟩,Z1736,Z2390,(R u121 Z3036 121)⟩⟩,⟨⟨⟨Z437,Z3333,Z437,Z437⟩,⟨(R u96 Z1194 96),Z4137,(R u96 Z1194 96),(R u96 Z1194 96)⟩,(R u7 Z1965 7),Z2548⟩,⟨⟨Z613,Z3602,Z613,Z613⟩,(R Z1450 u61 61),Z2161,Z2700⟩,⟨⟨(R u1 Z795 1),Z3786,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 Z1621 96),Z2330,(R u120 Z2840 120)⟩,⟨⟨Z1002,Z4037,Z1002,Z1002⟩,(R Z1798 u67 67),Z2414,(R Z3102 u122 122)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z3237 u59 59) u61 61),Z141,Z141⟩,⟨(R Z1054 u69 69),Z4061,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1860,(R Z2458 u44 44)⟩,⟨⟨Z481,Z3415,Z481,Z481⟩,⟨Z1275,Z4161,Z1275,Z1275⟩,Z2011,(R Z2593 u122 122)⟩,⟨⟨(R u70 Z664 70),Z3668,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1488,Z2220,Z2753⟩,⟨⟨Z856,Z3839,Z856,Z856⟩,(R u1 Z1656 1),Z2357,(R u120 Z2897 120)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3276,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1097 70),Z4082,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1900 u69 69),Z2485⟩,⟨⟨(R Z549 u44 44),Z3475,(R Z549 u44 44),(R Z549 u44 44)⟩,(R Z1319 u122 122),(R u57 Z2076 57),Z2644⟩,⟨⟨(R u7 Z700 7),Z3719,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u96 Z1518 96),(R u100 Z2264 100),Z2786⟩,⟨⟨(R Z896 u66 66),Z3876,(R Z896 u66 66),(R Z896 u66 66)⟩,(R (R Z1715 u2 2) u36 36),Z2377,(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u65 Z408 65),(R u120 (R u96 Z3308 96) 120),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1146 71),Z4123,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1938 70),(R u121 Z2522 121)⟩,⟨⟨Z578,Z3564,Z578,Z578⟩,(R u96 Z1419 96),Z2122,(R u100 Z2681 100)⟩,⟨⟨Z746,Z3762,Z746,Z746⟩,(R u96 Z1569 96),Z2304,Z2821⟩,⟨⟨Z954,Z4022,Z954,Z954⟩,Z1763,Z2395,Z3052⟩⟩,⟨⟨⟨Z448,Z3341,Z448,Z448⟩,⟨(R u120 Z1202 120),Z4141,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u7 Z1973 7),Z2560⟩,⟨⟨Z622,Z3613,Z622,Z622⟩,Z1456,(R Z2167 u122 122),Z2707⟩,⟨⟨(R u1 Z811 1),Z3801,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1627 96),Z2334,Z2845⟩,⟨⟨Z1019,Z4041,Z1019,Z1019⟩,(R u100 Z1830 100),Z2419,(R (R Z3179 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3254,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R u6 Z1063 6),(R (R Z4067 u27 27) u91 91),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1875 u5 5),Z2463⟩,⟨⟨Z504,Z3425,Z504,Z504⟩,(R Z1291 u58 58),(R u120 Z2040 120),Z2607⟩,⟨⟨(R u70 Z673 70),Z3690,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1500,(R u100 Z2251 100),Z2761⟩,⟨⟨(R Z868 u2 2),Z3858,(R Z868 u2 2),(R Z868 u2 2)⟩,(R u65 Z1673 65),Z2361,(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R u1 Z373 1),(R u120 Z3295 120),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1103 70),Z4087,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1905,(R u57 Z2490 57)⟩,⟨⟨Z554,Z3500,Z554,Z554⟩,Z1389,(R u57 Z2083 57),Z2649⟩,⟨⟨(R u71 Z714 71),Z3737,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1523 96),Z2268,(R u120 Z2791 120)⟩,⟨⟨Z905,Z3880,Z905,Z905⟩,(R u100 Z1721 100),Z2381,(R u121 Z2938 121)⟩⟩,⟨⟨⟨Z417,Z3318,Z417,Z417⟩,⟨(R u71 Z1153 71),Z4127,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1946 70),(R u121 Z2529 121)⟩,⟨⟨Z596,Z3570,Z596,Z596⟩,Z1428,(R (R Z2138 u44 44) u58 58),(R u120 Z2686 120)⟩,⟨⟨(R u96 Z768 96),Z3771,(R u96 Z768 96),(R u96 Z768 96)⟩,(R Z1586 u91 91),Z2317,(R Z2830 u56 56)⟩,⟨⟨Z977,Z4026,Z977,Z977⟩,(R u100 Z1774 100),Z2401,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨Z454,Z3375,Z454,Z454⟩,⟨(R u57 Z1223 57),Z4146,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1978 7),(R Z2566 u58 58)⟩,⟨⟨(R Z630 u69 69),Z3633,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1465,Z2181,(R Z2725 u61 61)⟩,⟨⟨(R u65 Z826 65),Z3811,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u96 Z1634 96),Z2339,Z2850⟩,⟨⟨Z1031,Z4046,Z1031,Z1031⟩,(R u100 Z1837 100),Z2424,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3209 u122 122) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1039,Z4053,Z1039,Z1039⟩,(R u100 Z1847 100),Z2431⟩,⟨⟨Z466,Z3384,Z466,Z466⟩,⟨(R u121 Z1249 121),Z4152,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u71 Z1997 71),Z2579⟩,⟨⟨(R u6 Z642 6),Z3644,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1477 u125 125),(R Z2196 u59 59),Z2742⟩,⟨⟨(R u65 Z835 65),Z3823,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1639 96),Z2345,(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3260 u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1076 6),(R (R Z4072 u27 27) u91 91),(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1883,Z2471⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z3443,(R (R Z525 u67 67) u91 91),(R (R Z525 u67 67) u91 91)⟩,Z1301,(R u120 Z2051 120),Z2627⟩,⟨⟨Z682,Z3708,Z682,Z682⟩,(R u96 Z1510 96),(R u100 Z2257 100),(R Z2776 u56 56)⟩,⟨⟨Z882,Z3863,Z882,Z882⟩,(R u65 Z1682 65),Z2367,(R u120 Z2907 120)⟩⟩,⟨⟨⟨(R u1 Z383 1),(R u96 Z3300 96),(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1126 7),Z4115,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1918 6),(R u57 Z2502 57)⟩,⟨⟨Z566,Z3519,Z566,Z566⟩,(R u96 Z1412 96),(R u121 Z2102 121),(R u120 Z2674 120)⟩,⟨⟨(R u71 Z726 71),Z3747,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1549,Z2283,Z2797⟩,⟨⟨Z931,Z3885,Z931,Z931⟩,(R u100 Z1730 100),Z2387,(R u121 Z3026 121)⟩⟩,⟨⟨⟨Z431,Z3327,Z431,Z431⟩,⟨(R (R (R Z1187 u8 8) u32 32) u56 56),Z4133,(R (R (R Z1187 u8 8) u32 32) u56 56),(R (R (R Z1187 u8 8) u32 32) u56 56)⟩,Z1952,Z2542⟩,⟨⟨Z609,Z3595,Z609,Z609⟩,Z1439,Z2152,(R u120 Z2691 120)⟩,⟨⟨(R u96 Z781 96),Z3780,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1618 96),(R Z2327 u125 125),(R u120 Z2837 120)⟩,⟨⟨Z998,Z4032,Z998,Z998⟩,Z1784,Z2411,(R Z3099 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z3232 u59 59) u61 61),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1048,Z4057,Z1048,Z1048⟩,(R u100 Z1851 100),Z2435⟩,⟨⟨(R Z473 u66 66),Z3390,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u121 Z1261 121),Z4157,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z2003 71),(R Z2589 u122 122)⟩,⟨⟨(R u6 Z651 6),Z3663,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1481,Z2217,(R Z2750 u125 125)⟩,⟨⟨Z847,Z3833,Z847,Z847⟩,(R u1 Z1650 1),Z2352,(R u120 Z2893 120)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3265,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u70 Z1089 70),Z4079,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1890,Z2482⟩,⟨⟨Z532,Z3470,Z532,Z532⟩,Z1312,(R u57 Z2070 57),Z2641⟩,⟨⟨(R u7 Z694 7),Z3715,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1514,Z2261,(R u120 Z2783 120)⟩,⟨⟨(R Z892 u66 66),Z3873,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1699,Z2372,(R u120 Z2911 120)⟩⟩,⟨⟨⟨(R u65 Z399 65),(R u120 (R u96 Z3305 96) 120),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1139 71),Z4120,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1925 6),Z2511⟩,⟨⟨Z575,Z3546,Z575,Z575⟩,Z1416,(R u121 Z2109 121),(R u120 Z2678 120)⟩,⟨⟨(R u71 Z732 71),Z3758,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u96 Z1562 96),(R Z2300 u61 61),Z2818⟩,⟨⟨(R (R Z949 u67 67) u91 91),(R (R Z4017 u27 27) u91 91),(R (R Z949 u67 67) u91 91),(R (R Z949 u67 67) u91 91)⟩,(R Z1744 u66 66),Z2392,(R u121 Z3037 121)⟩⟩,⟨⟨⟨Z440,Z3335,Z440,Z440⟩,⟨(R u120 Z1196 120),Z4138,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u7 Z1967 7),Z2551⟩,⟨⟨Z616,Z3606,Z616,Z616⟩,(R Z1451 u61 61),(R Z2164 u122 122),Z2701⟩,⟨⟨(R u1 Z798 1),Z3787,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1623 96),Z2331,(R u120 Z2841 120)⟩,⟨⟨Z1003,Z4038,Z1003,Z1003⟩,(R u100 Z1826 100),Z2415,(R Z3104 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),Z3243,(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z163 u2 2) u3 3) u8 8) u36 36)⟩,⟨(R Z1055 u69 69),Z4062,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1866,Z2459⟩,⟨⟨(R (R Z495 u3 3) u27 27),Z3417,(R (R Z495 u3 3) u27 27),(R (R Z495 u3 3) u27 27)⟩,⟨Z1277,Z4165,Z1277,Z1277⟩,(R (R (R Z2034 u8 8) u36 36) u56 56),Z2594⟩,⟨⟨(R u70 Z667 70),Z3670,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1490,Z2221,Z2758⟩,⟨⟨Z858,Z3840,Z858,Z858⟩,(R u1 Z1659 1),Z2358,(R u120 Z2898 120)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3291,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u70 Z1099 70),Z4083,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1901 u69 69),Z2486⟩,⟨⟨(R Z550 u44 44),Z3477,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1320 u122 122),(R u57 Z2078 57),Z2645⟩,⟨⟨(R u7 Z701 7),Z3722,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u96 Z1519 96),Z2265,Z2787⟩,⟨⟨(R Z897 u66 66),Z3877,(R Z897 u66 66),(R Z897 u66 66)⟩,(R (R Z1716 u2 2) u36 36),Z2378,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u65 Z409 65),(R u96 Z3309 96),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1148 71),Z4124,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1940 70),(R u121 Z2523 121)⟩,⟨⟨Z579,Z3566,Z579,Z579⟩,(R u96 Z1420 96),Z2124,(R u100 Z2683 100)⟩,⟨⟨Z752,Z3763,Z752,Z752⟩,(R u96 Z1570 96),Z2306,Z2823⟩,⟨⟨Z972,Z4023,Z972,Z972⟩,(R (R Z1768 u3 3) u36 36),Z2396,(R (R (R Z3073 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨Z450,Z3353,Z450,Z450⟩,⟨(R u120 (R u96 Z1204 96) 120),Z4142,(R u120 (R u96 Z1204 96) 120),(R u120 (R u96 Z1204 96) 120)⟩,(R u7 Z1974 7),(R Z2562 u58 58)⟩,⟨⟨Z625,Z3620,Z625,Z625⟩,Z1457,(R Z2168 u122 122),Z2712⟩,⟨⟨Z814,Z3803,Z814,Z814⟩,(R u96 Z1628 96),Z2335,Z2846⟩,⟨⟨Z1022,Z4042,Z1022,Z1022⟩,(R u100 Z1832 100),Z2420,(R (R Z3180 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3256,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1065 6),(R (R Z4068 u27 27) u91 91),(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1876 u5 5),Z2464⟩,⟨⟨Z507,Z3427,Z507,Z507⟩,(R Z1292 u58 58),(R u120 (R u100 Z2043 100) 120),(R Z2615 u59 59)⟩,⟨⟨(R u70 Z674 70),Z3691,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1502 u32 32),Z2252,Z2762⟩,⟨⟨Z873,Z3859,Z873,Z873⟩,(R u65 Z1675 65),Z2362,(R u120 Z2902 120)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3296,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1105,Z4088,Z1105,Z1105⟩,(R u6 Z1909 6),(R u57 Z2493 57)⟩,⟨⟨Z557,Z3505,Z557,Z557⟩,Z1390,(R u121 Z2093 121),Z2651⟩,⟨⟨(R u71 Z717 71),Z3739,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1525,(R u100 Z2269 100),(R u120 Z2792 120)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3881,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R u100 Z1722 100),Z2382,(R u121 Z2942 121)⟩⟩,⟨⟨⟨Z421,Z3319,Z421,Z421⟩,⟨(R u71 Z1155 71),Z4129,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1947 70),(R u121 Z2531 121)⟩,⟨⟨Z599,Z3583,Z599,Z599⟩,Z1429,(R (R Z2140 u44 44) u58 58),(R u100 Z2687 100)⟩,⟨⟨Z769,Z3773,Z769,Z769⟩,(R u96 Z1614 96),Z2320,(R u120 Z2833 120)⟩,⟨⟨Z978,Z4027,Z978,Z978⟩,(R u100 Z1775 100),Z2404,(R (R Z3077 u44 44) u59 59)⟩⟩,⟨⟨⟨Z457,Z3376,Z457,Z457⟩,⟨(R u57 Z1225 57),Z4147,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u71 Z1988 71),(R Z2567 u58 58)⟩,⟨⟨Z633,Z3635,Z633,Z633⟩,Z1466,(R (R Z2191 u44 44) u59 59),(R Z2726 u61 61)⟩,⟨⟨(R u65 Z828 65),Z3813,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1635 96),Z2340,Z2858⟩,⟨⟨Z1032,Z4047,Z1032,Z1032⟩,(R u100 Z1839 100),Z2425,(R (R Z3205 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z3210 u122 122),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1041,Z4054,Z1041,Z1041⟩,(R u100 Z1848 100),Z2432⟩,⟨⟨(R Z468 u66 66),Z3385,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u121 Z1251 121),Z4153,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u71 Z1999 71),Z2583⟩,⟨⟨(R u6 Z644 6),Z3645,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1478 u125 125),Z2203,Z2745⟩,⟨⟨(R u65 Z837 65),Z3824,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1640,Z2346,(R u120 Z2890 120)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z3261 u125 125),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u6 Z1077 6),(R (R Z4074 u27 27) u91 91),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1884,Z2472⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z3445,(R (R Z526 u67 67) u91 91),(R (R Z526 u67 67) u91 91)⟩,Z1303,(R u120 (R u100 Z2054 100) 120),Z2638⟩,⟨⟨Z686,Z3710,Z686,Z686⟩,(R u96 Z1511 96),(R u100 Z2258 100),(R u120 Z2780 120)⟩,⟨⟨Z884,Z3864,Z884,Z884⟩,Z1687,Z2368,(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u1 Z385 1),(R u120 Z3301 120),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1127 7),Z4116,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1921 6),(R u57 Z2503 57)⟩,⟨⟨Z569,Z3524,Z569,Z569⟩,(R u96 Z1413 96),(R u121 Z2104 121),Z2675⟩,⟨⟨(R u71 Z727 71),Z3749,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1550,Z2289,Z2804⟩,⟨⟨Z937,Z3886,Z937,Z937⟩,(R u100 Z1731 100),Z2388,(R u121 Z3027 121)⟩⟩,⟨⟨⟨Z433,Z3328,Z433,Z433⟩,⟨(R u96 Z1191 96),Z4134,(R u96 Z1191 96),(R u96 Z1191 96)⟩,Z1958,Z2545⟩,⟨⟨Z610,Z3596,Z610,Z610⟩,Z1440,Z2154,(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u96 Z784 96),Z3782,(R u96 Z784 96),(R u96 Z784 96)⟩,(R u96 Z1619 96),(R Z2328 u125 125),(R u120 Z2838 120)⟩,⟨⟨Z999,(R (R Z4033 u27 27) u91 91),Z999,Z999⟩,Z1786,Z2412,(R Z3100 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z3233 u59 59) u61 61),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1051 u69 69),Z4058,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1852,Z2439⟩,⟨⟨Z474,Z3412,Z474,Z474⟩,⟨Z1269,Z4159,Z1269,Z1269⟩,(R u71 Z2004 71),(R Z2591 u122 122)⟩,⟨⟨(R u6 Z653 6),Z3665,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1486,Z2218,(R Z2751 u125 125)⟩,⟨⟨Z849,Z3835,Z849,Z849⟩,(R u1 Z1653 1),Z2353,(R u120 Z2895 120)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3267,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1091 70),Z4080,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1892,Z2483⟩,⟨⟨Z538,Z3472,Z538,Z538⟩,(R Z1317 u122 122),(R u57 Z2072 57),Z2642⟩,⟨⟨(R u7 Z695 7),Z3716,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1516,Z2262,Z2784⟩,⟨⟨(R Z894 u66 66),Z3874,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1701,Z2374,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u65 Z403 65),(R u96 Z3306 96),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1142 71),Z4121,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1926,(R u121 Z2516 121)⟩,⟨⟨Z576,Z3550,Z576,Z576⟩,Z1417,Z2112,(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z735,Z3759,Z735,Z735⟩,(R u96 Z1563 96),(R Z2301 u61 61),Z2819⟩,⟨⟨(R (R Z950 u67 67) u91 91),Z4018,(R (R Z950 u67 67) u91 91),(R (R Z950 u67 67) u91 91)⟩,Z1746,Z2393,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3337,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u120 (R u96 Z1198 96) 120),Z4139,(R u120 (R u96 Z1198 96) 120),(R u120 (R u96 Z1198 96) 120)⟩,(R u7 Z1968 7),Z2553⟩,⟨⟨Z618,Z3610,Z618,Z618⟩,(R Z1453 u61 61),Z2165,Z2704⟩,⟨⟨(R u1 Z802 1),Z3789,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1624 96),Z2332,Z2843⟩,⟨⟨Z1004,Z4039,Z1004,Z1004⟩,(R u100 Z1827 100),Z2416,Z3158⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),Z3244,(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36),(R (R (R (R Z164 u2 2) u3 3) u8 8) u36 36)⟩,⟨(R Z1056 u69 69),(R (R Z4063 u27 27) u91 91),(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1869,(R Z2460 u44 44)⟩,⟨⟨(R (R Z500 u3 3) u27 27),Z3422,(R (R Z500 u3 3) u27 27),(R (R Z500 u3 3) u27 27)⟩,⟨Z1281,Z4166,Z1281,Z1281⟩,(R (R (R Z2036 u8 8) u36 36) u56 56),Z2595⟩,⟨⟨(R u70 Z668 70),Z3675,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1491,Z2222,Z2759⟩,⟨⟨Z860,Z3841,Z860,Z860⟩,Z1661,Z2359,(R u120 Z2899 120)⟩⟩,⟨⟨⟨Z368,(R u120 Z3292 120),Z368,Z368⟩,⟨(R u70 Z1100 70),Z4084,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1902 u69 69),Z2487⟩,⟨⟨(R Z552 u44 44),Z3483,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1321 u122 122),(R u57 Z2080 57),Z2646⟩,⟨⟨(R u7 Z703 7),Z3733,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 Z1520 96),(R u100 Z2266 100),Z2788⟩,⟨⟨Z898,Z3878,Z898,Z898⟩,(R (R Z1717 u2 2) u36 36),Z2379,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u65 Z411 65),(R u120 (R u96 Z3310 96) 120),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1150 71),Z4125,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1941 70),(R u121 Z2525 121)⟩,⟨⟨Z580,Z3568,Z580,Z580⟩,Z1421,Z2126,(R u120 Z2684 120)⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z3767,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,Z1575,Z2311,Z2824⟩,⟨⟨Z973,Z4024,Z973,Z973⟩,(R (R Z1769 u3 3) u36 36),Z2398,(R (R Z3074 u58 58) u59 59)⟩⟩,⟨⟨⟨Z451,Z3372,Z451,Z451⟩,⟨(R u120 (R u96 Z1207 96) 120),Z4144,(R u120 (R u96 Z1207 96) 120),(R u120 (R u96 Z1207 96) 120)⟩,(R u7 Z1976 7),(R Z2563 u58 58)⟩,⟨⟨(R Z627 u69 69),Z3629,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1460,(R Z2169 u122 122),(R Z2721 u61 61)⟩,⟨⟨(R u65 Z821 65),Z3805,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u96 Z1629 96),Z2336,Z2847⟩,⟨⟨(R Z1025 u5 5),Z4043,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1833 100),Z2421,(R (R Z3181 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3257,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u6 Z1067 6),(R (R Z4069 u27 27) u91 91),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R Z1878 u5 5),Z2465⟩,⟨⟨Z513,Z3433,Z513,Z513⟩,(R Z1293 u58 58),(R u120 Z2045 120),(R Z2616 u59 59)⟩,⟨⟨(R u70 Z676 70),Z3692,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1505 u32 32),Z2253,Z2770⟩,⟨⟨Z875,Z3860,Z875,Z875⟩,(R u65 Z1676 65),Z2363,(R u120 Z2903 120)⟩⟩,⟨⟨⟨(R u1 Z377 1),(R u96 Z3297 96),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1118 7),Z4089,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1912 6),(R u57 Z2496 57)⟩,⟨⟨Z559,Z3510,Z559,Z559⟩,Z1391,(R u121 Z2096 121),Z2656⟩,⟨⟨(R u71 Z720 71),Z3742,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1526,Z2272,(R u120 Z2793 120)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3882,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1724,Z2383,(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z424,Z3320,Z424,Z424⟩,⟨(R u71 Z1156 71),Z4130,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1949 70),(R u121 Z2532 121)⟩,⟨⟨(R Z601 u5 5),Z3589,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1430,(R (R Z2141 u44 44) u58 58),Z2688⟩,⟨⟨(R u96 Z771 96),Z3775,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1615 96),(R Z2323 u125 125),(R u120 Z2834 120)⟩,⟨⟨Z979,Z4029,Z979,Z979⟩,(R u100 Z1777 100),Z2406,(R (R Z3078 u44 44) u58 58)⟩⟩,⟨⟨⟨Z459,Z3378,Z459,Z459⟩,⟨(R u57 Z1226 57),Z4148,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z1991 71),Z2570⟩,⟨⟨(R u6 Z635 6),Z3639,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1468,(R (R Z2193 u44 44) u59 59),Z2729⟩,⟨⟨(R u65 Z830 65),Z3816,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1636 96),Z2341,(R u120 Z2886 120)⟩,⟨⟨Z1034,(R (R Z4048 u27 27) u91 91),Z1034,Z1034⟩,(R u100 Z1841 100),Z2427,(R (R Z3206 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3211,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1043,Z4055,Z1043,Z1043⟩,(R u100 Z1849 100),Z2433⟩,⟨⟨(R Z469 u66 66),Z3386,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u121 Z1252 121),Z4155,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u71 Z2000 71),Z2586⟩,⟨⟨(R u6 Z647 6),Z3651,(R u6 Z647 6),(R u6 Z647 6)⟩,(R Z1479 u125 125),Z2206,(R Z2747 u125 125)⟩,⟨⟨Z840,Z3825,Z840,Z840⟩,(R u1 Z1644 1),Z2348,(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3263 u125 125),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1079,(R (R Z4075 u27 27) u91 91),Z1079,Z1079⟩,Z1886,Z2474⟩,⟨⟨Z527,Z3446,Z527,Z527⟩,Z1307,Z2064,Z2639⟩,⟨⟨(R u7 Z688 7),Z3712,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1512,Z2259,(R u120 Z2781 120)⟩,⟨⟨Z886,Z3866,Z886,Z886⟩,Z1693,Z2369,(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u1 Z386 1),(R u96 Z3303 96),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1129 7),Z4117,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1923 6),(R u57 Z2505 57)⟩,⟨⟨Z572,Z3534,Z572,Z572⟩,(R u96 Z1414 96),(R u121 Z2106 121),(R u100 Z2676 100)⟩,⟨⟨(R u71 Z729 71),Z3756,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1555 u27 27) u32 32),(R Z2297 u61 61),Z2806⟩,⟨⟨(R (R Z945 u67 67) u91 91),Z4015,(R (R Z945 u67 67) u91 91),(R (R Z945 u67 67) u91 91)⟩,(R u100 Z1733 100),Z2389,(R u121 Z3028 121)⟩⟩,⟨⟨⟨Z434,Z3331,Z434,Z434⟩,⟨(R u120 Z1193 120),Z4135,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u7 Z1962 7),Z2547⟩,⟨⟨Z612,Z3598,Z612,Z612⟩,Z1442,Z2158,(R u100 Z2693 100)⟩,⟨⟨(R Z787 u72 72),Z3784,(R Z787 u72 72),(R Z787 u72 72)⟩,(R u96 Z1620 96),Z2329,(R u120 Z2839 120)⟩,⟨⟨Z1001,Z4034,Z1001,Z1001⟩,Z1789,Z2413,(R Z3101 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z3234 u59 59) u61 61),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R Z1053 u69 69),Z4060,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1858,(R Z2456 u44 44)⟩,⟨⟨Z478,Z3413,Z478,Z478⟩,⟨Z1274,Z4160,Z1274,Z1274⟩,Z2005,(R Z2592 u122 122)⟩,⟨⟨(R u70 Z661 70),Z3666,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1487,Z2219,(R Z2752 u125 125)⟩,⟨⟨Z854,Z3837,Z854,Z854⟩,(R u1 Z1655 1),Z2356,(R u120 Z2896 120)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3270,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1093 70),Z4081,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1895,Z2484⟩,⟨⟨Z539,Z3473,Z539,Z539⟩,(R Z1318 u122 122),(R u57 Z2074 57),Z2643⟩,⟨⟨(R u7 Z697 7),Z3718,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1517,(R u100 Z2263 100),Z2785⟩,⟨⟨(R Z895 u66 66),Z3875,(R Z895 u66 66),(R Z895 u66 66)⟩,Z1710,Z2376,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u65 Z405 65),(R u120 Z3307 120),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1144 71),Z4122,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1935 70),(R u121 Z2519 121)⟩,⟨⟨Z577,Z3563,Z577,Z577⟩,(R u96 Z1418 96),Z2117,(R u120 Z2680 120)⟩,⟨⟨Z739,Z3760,Z739,Z739⟩,(R u96 Z1564 96),(R Z2302 u61 61),Z2820⟩,⟨⟨Z951,Z4021,Z951,Z951⟩,Z1760,Z2394,(R Z3050 u91 91)⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3339,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u96 Z1200 96),Z4140,(R u96 Z1200 96),(R u96 Z1200 96)⟩,(R u7 Z1971 7),Z2557⟩,⟨⟨Z619,Z3611,Z619,Z619⟩,Z1455,(R Z2166 u122 122),Z2706⟩,⟨⟨(R u1 Z804 1),Z3799,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1625 96),Z2333,Z2844⟩,⟨⟨Z1013,Z4040,Z1013,Z1013⟩,(R u100 Z1828 100),Z2418,Z3172⟩⟩⟩,⟨⟨⟨⟨(R u100 Z187 100),Z3247,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1057,(R (R Z4066 u27 27) u91 91),Z1057,Z1057⟩,(R Z1874 u5 5),(R Z2461 u44 44)⟩,⟨⟨Z501,Z3424,Z501,Z501⟩,⟨Z1286,Z4167,Z1286,Z1286⟩,(R u100 Z2038 100),Z2606⟩,⟨⟨(R u70 Z670 70),Z3689,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1499,Z2250,Z2760⟩,⟨⟨Z863,Z3854,Z863,Z863⟩,(R u65 Z1670 65),Z2360,(R u120 Z2900 120)⟩⟩,⟨⟨⟨(R u1 Z370 1),(R u96 Z3294 96),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1102 70),Z4085,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1903 u69 69),Z2488⟩,⟨⟨(R Z553 u44 44),Z3491,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1375,(R u57 Z2081 57),Z2647⟩,⟨⟨(R u7 Z706 7),Z3735,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1522 96),(R u100 Z2267 100),(R u120 Z2790 120)⟩,⟨⟨Z902,Z3879,Z902,Z902⟩,(R u100 Z1720 100),Z2380,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z3317,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1152 71),Z4126,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1944 70),(R u121 Z2528 121)⟩,⟨⟨Z590,Z3569,Z590,Z590⟩,(R Z1425 u91 91),Z2135,(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z3769,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,Z1576,Z2315,(R Z2829 u56 56)⟩,⟨⟨Z976,Z4025,Z976,Z976⟩,(R u100 Z1773 100),Z2399,(R (R (R Z3075 u44 44) u58 58) u59 59)⟩⟩,⟨⟨⟨Z453,Z3373,Z453,Z453⟩,⟨Z1216,Z4145,Z1216,Z1216⟩,(R u7 Z1977 7),(R Z2565 u58 58)⟩,⟨⟨(R Z628 u69 69),Z3632,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1462,Z2170,(R Z2722 u61 61)⟩,⟨⟨(R u65 Z824 65),Z3806,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u96 Z1630 96),Z2337,Z2849⟩,⟨⟨(R Z1027 u5 5),Z4045,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u100 Z1836 100),Z2422,(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),(R Z3258 u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1073 6),(R (R Z4070 u27 27) u91 91),(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1880,Z2466⟩,⟨⟨(R (R Z521 u67 67) u91 91),Z3437,(R (R Z521 u67 67) u91 91),(R (R Z521 u67 67) u91 91)⟩,(R Z1294 u58 58),(R u100 Z2048 100),(R Z2618 u59 59)⟩,⟨⟨(R u70 Z677 70),Z3696,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u96 Z1508 96),(R u100 Z2254 100),Z2771⟩,⟨⟨Z876,Z3861,Z876,Z876⟩,(R u65 Z1679 65),Z2365,(R u120 Z2904 120)⟩⟩,⟨⟨⟨(R u1 Z379 1),(R u120 Z3298 120),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1120 7),Z4113,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1914 6),(R u57 Z2497 57)⟩,⟨⟨Z560,Z3512,Z560,Z560⟩,Z1395,(R u121 Z2098 121),Z2662⟩,⟨⟨(R u71 Z721 71),Z3743,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1532,Z2276,(R u120 Z2794 120)⟩,⟨⟨Z925,Z3883,Z925,Z925⟩,Z1725,Z2385,(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z425,Z3321,Z425,Z425⟩,⟨Z1158,Z4131,Z1158,Z1158⟩,(R u70 Z1950 70),Z2537⟩,⟨⟨(R Z602 u5 5),Z3591,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1431,(R (R Z2143 u44 44) u58 58),(R u100 Z2689 100)⟩,⟨⟨(R u96 Z775 96),Z3776,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1616 96),(R Z2325 u125 125),(R u120 Z2835 120)⟩,⟨⟨Z980,Z4030,Z980,Z980⟩,(R u100 Z1778 100),Z2409,Z3083⟩⟩,⟨⟨⟨Z460,Z3380,Z460,Z460⟩,⟨(R u57 Z1234 57),Z4150,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z1993 71),Z2574⟩,⟨⟨(R u6 Z638 6),Z3641,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1471,(R (R Z2194 u44 44) u59 59),Z2736⟩,⟨⟨(R u65 Z832 65),Z3817,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1637 96),Z2342,(R u120 Z2887 120)⟩,⟨⟨Z1035,Z4049,Z1035,Z1035⟩,(R u100 Z1842 100),Z2429,(R (R Z3207 u122 122) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438781 ok2438781)
