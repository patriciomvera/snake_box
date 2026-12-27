import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2438425 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 12214255621) (lf 286739) (lf 286739)) (lf 127005875298467) (lf 5570617411) (lf 53332622835744)) (node (node (lf 1543675923) (lf 117657945423896) (lf 1543675923) (lf 1543675923)) (lf 15906250925) (lf 128107668971721) (lf 16712016103)) (node (node (lf 88520954912905) (lf 139650862661696) (lf 88520954912905) (lf 88520954912905)) (lf 1515577) (lf 12396644407632502292496) (lf 811059)) (node (lf 1318945) (lf 35738356244535) (lf 122060556427466) (lf 3162395))) (node (node (node (lf 1220741) (lf 15436128358) (lf 1220741) (lf 1220741)) (lf 101716168335525) (lf 117111747322053) (lf 7181475939)) (node (node (lf 117108525670547) (lf 126455112319016) (lf 117108525670547) (lf 117108525670547)) (lf 11879702695) (lf 129206375243971) (lf 495455339820105770)) (node (node (lf 120407060603027) (lf 123159664394326) (lf 120407060603027) (lf 120407060603027)) (lf 106115288719513) (lf 12470404365078690807826) (lf 7248511036)) (node (lf 7084274890716363292816) (lf 106115691405487) (lf 121510733455517) (lf 3309867))) (node (node (node (lf 110512261243017) (lf 1736839) (lf 110512261243017) (lf 110512261243017)) (lf 10994520702001000833058) (lf 98531217821735768159698950) (lf 15638241477)) (node (node (lf 84022336846697872777953286) (lf 17047126142) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12953460911) (lf 7315628109) (lf 7315693613)) (node (node (lf 10805813403) (lf 128658162139236) (lf 10805813403) (lf 10805813403)) (lf 279256166205571098) (lf 122060287959238) (lf 17249067201)) (node (lf 55528357437477) (lf 9371810785588751548590) (lf 52232909938719) (lf 3162443))) (node (node (node (lf 1302663) (lf 12885426193) (lf 1302663) (lf 1302663)) (lf 1417261) (lf 468418346611163204) (lf 127558852591782)) (node (node (lf 7896026205551422750854) (lf 117660227125306) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 34638441930775) (lf 6375989323) (lf 13503584176538449985582)) (node (lf 2080595991) (lf 4362575917) (lf 136903761928345) (lf 3244301)) (node (lf 30239724216359) (lf 106115557171361) (lf 140202699612375) (lf 3211631)))) (node (node (node (node (lf 1335431) (lf 12885426181) (lf 1335431) (lf 1335431)) (lf 8486322021408760414342) (lf 13624729795) (lf 141302345490593)) (node (node (lf 5570224147) (lf 128653061865496) (lf 5570224147) (lf 5570224147)) (lf 8707709976289488486564) (lf 8560262138234951729288) (lf 16712016101)) (node (node (lf 7969714099905612644488) (lf 126457259802696) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339772715033) (lf 14027448521) (lf 2040021)) (node (lf 53330676293657) (lf 69823350956087) (lf 122060489179290) (lf 3211553))) (node (node (node (lf 73735) (lf 16644087928) (lf 73735) (lf 73735)) (lf 97318121824393) (lf 8412634141899923931268) (lf 6913024067)) (node (node (lf 6641530511650192507012) (lf 12215287862) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819226791) (lf 129207314800843) (lf 130307900137643)) (node (node (lf 120409073901723) (lf 136353804124246) (lf 120409073901723) (lf 120409073901723)) (lf 101716973658265) (lf 14832804037) (lf 8523726942)) (node (lf 8265006124671490523280) (lf 106115691372703) (lf 1008927827197329564) (lf 3178809))) (node (node (node (lf 368669) (lf 15301640199) (lf 368669) (lf 368669)) (lf 102815948431523) (lf 118211393167559) (lf 1062977070777794724)) (node (node (lf 100615582834835) (lf 14228570166) (lf 100615582834835) (lf 100615582834835)) (lf 12953460905) (lf 15906480331) (lf 15906726061)) (node (node (lf 10805813397) (lf 136354877866086) (lf 10805813397) (lf 10805813397)) (lf 105016045559963) (lf 122060220711062) (lf 1157564758855778496)) (node (lf 125905424130211) (lf 1581121) (lf 69825364418591) (lf 3178833))) (node (node (node (lf 1695903) (lf 14362001425) (lf 1695903) (lf 1695903)) (lf 3288703013) (lf 119310502125765) (lf 57731273498697)) (node (node (lf 252219172996694036) (lf 128655343566906) (lf 252219172996694036) (lf 252219172996694036)) (lf 279253966913945638) (lf 7449862223) (lf 15906709681)) (node (lf 6375858207) (lf 106115557187757) (lf 9150593986187843141784) (lf 3162383)) (node (lf 56628540203047) (lf 141300197728417) (lf 140202699579599) (lf 3252619)))) (node (node (node (node (lf 1597603) (lf 1736837) (lf 1597603) (lf 1597603)) (lf 26940786663461) (lf 55530505183301) (lf 123709622460577)) (node (node (lf 10403111059) (lf 100066832859176) (lf 10403111059) (lf 10403111059)) (lf 4228259887) (lf 50032947060803) (lf 16712016073)) (node (node (lf 7969822190145161560200) (lf 14631469146) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524816023593) (lf 15101206733) (lf 1745077)) (node (lf 106113677910173) (lf 34638576148511) (lf 6241869853) (lf 3227941))) (node (node (node (lf 1122439) (lf 11275395112) (lf 1122439) (lf 1122439)) (lf 6789194545579406164104) (lf 1630279) (lf 55531981545509)) (node (node (lf 7822230220957885309060) (lf 1736884) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 35737416605737) (lf 1053962173398221003) (lf 129758144315562)) (node (node (lf 981886983952621714) (lf 136354072559706) (lf 981886983952621714) (lf 981886983952621714)) (lf 9150449853405433594008) (lf 1761367) (lf 17181958366)) (node (lf 2886000675) (lf 105015911309487) (lf 53332690034775) (lf 3277119))) (node (node (node (lf 1417361) (lf 15704342535) (lf 1417361) (lf 1417361)) (lf 129204361715875) (lf 127007486173379) (lf 495453140528414758)) (node (node (lf 118209782161559) (lf 125356540198966) (lf 118209782161559) (lf 118209782161559)) (lf 3691405331) (lf 14832738501) (lf 69826438324327)) (node (node (lf 14832345237) (lf 139654620758136) (lf 14832345237) (lf 14832345237)) (lf 104466222637210) (lf 123709622509769) (lf 3219847)) (node (lf 125905692598437) (lf 35738221944865) (lf 140202833862875) (lf 3277139))) (node (node (node (lf 270353) (lf 15435874321) (lf 270353) (lf 270353)) (lf 7315234853) (lf 128107668906183) (lf 57731273269289)) (node (node (lf 88520954929301) (lf 14228652096) (lf 88520954929301) (lf 88520954929301)) (lf 279253416822489110) (lf 13893198023) (lf 17248886961)) (node (lf 14966595743) (lf 106115557138605) (lf 423388948615282762) (lf 3293455)) (node (lf 96218610196643) (lf 9445602264933595545760) (lf 9371954918370892693662) (lf 1089543)))) (node (node (node (node (lf 172037) (lf 15033475168) (lf 172037) (lf 172037)) (lf 3837174991453258285064) (lf 125907571876035) (lf 9445746397716005126304)) (node (node (lf 86321931657363) (lf 14228455464) (lf 86321931657363) (lf 86321931657363)) (lf 4228243495) (lf 113813212455107) (lf 1925227)) (node (node (lf 87421711769747) (lf 15705210986) (lf 87421711769747) (lf 87421711769747)) (lf 106115288719541) (lf 5839151171) (lf 7315628093)) (node (lf 106113677893785) (lf 69823216672815) (lf 123709890978005) (lf 3309863))) (node (node (node (lf 1122313) (lf 12483354682) (lf 1122313) (lf 1122313)) (lf 8560118009301034123400) (lf 56630151028807) (lf 468429893160960036)) (node (node (lf 47830836387863) (lf 15302295652) (lf 47830836387863) (lf 47830836387863)) (lf 106114751783085) (lf 5436448837) (lf 59930565189677)) (node (node (lf 4093911069) (lf 128657893703776) (lf 4093911069) (lf 4093911069)) (lf 34638710399019) (lf 51682885648406) (lf 140754602934462)) (node (lf 11476983971) (lf 140200551866527) (lf 69825498701903) (lf 3195205))) (node (node (node (lf 918828892453732484) (lf 1474577) (lf 918828892453732484) (lf 918828892453732484)) (lf 1053937981860438178) (lf 8486430125394151096454) (lf 15571148998)) (node (node (lf 118209782210711) (lf 139650191573046) (lf 118209782210711) (lf 118209782210711)) (lf 12148056213) (lf 1695823) (lf 69826438324271)) (node (lf 2214846491) (lf 1548349) (lf 123709622493337) (lf 3178761)) (node (lf 8412526040113757855876) (lf 292766964886405152) (lf 123710025162911) (lf 3342687))) (node (node (node (lf 1319057) (lf 100065759117336) (lf 1319057) (lf 1319057)) (lf 12684992683) (lf 128107132035269) (lf 66527500509225)) (node (node (lf 88520954929289) (lf 125357211287616) (lf 88520954929289) (lf 88520954929289)) (lf 104465954168982) (lf 1712209) (lf 140753327751344)) (node (lf 12819095703) (lf 864795044787617948) (lf 122610379350219) (lf 3162391)) (node (lf 127005338443943) (lf 1597507) (lf 53332690051105) (lf 11274616837))))) (node (node (node (node (node (lf 548899) (lf 12214902838) (lf 548899) (lf 548899)) (lf 127005875364007) (lf 3615931174303144902723) (lf 53332488618016)) (node (node (lf 5570207763) (lf 123155503644696) (lf 5570207763) (lf 5570207763)) (lf 12684992677) (lf 8560262142083443769540) (lf 15638257865)) (node (node (lf 119307817394325) (lf 14228717640) (lf 119307817394325) (lf 119307817394325)) (lf 35737953558569) (lf 114912858317001) (lf 679987)) (node (lf 53330676293663) (lf 35738356244511) (lf 999920078253801626) (lf 3195163))) (node (node (node (lf 1351813) (lf 15704342533) (lf 1351813) (lf 1351813)) (lf 92919941079177) (lf 125907840344261) (lf 6778806339)) (node (node (lf 99516339658901) (lf 128654135607336) (lf 99516339658901) (lf 99516339658901)) (lf 12819243183) (lf 129207314784459) (lf 495455339819909162)) (node (node (lf 120409073885339) (lf 125358687682646) (lf 120409073885339) (lf 120409073885339)) (lf 101717107875993) (lf 14832836821) (lf 7248511036)) (node (lf 8264866511433774596240) (lf 106115691405471) (lf 123709890928845) (lf 3178801))) (node (node (node (lf 6198790635083801870468) (lf 14362001415) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10994736874783114616866) (lf 113812943986883) (lf 128108474179749)) (node (node (lf 84023517438318590189256710) (lf 102266795671606) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106114751766697) (lf 14027432139) (lf 13429720636300764741676)) (node (node (lf 10537361557) (lf 136354743648356) (lf 10537361557) (lf 10537361557)) (lf 270248416591036442) (lf 122060287959190) (lf 141304358772929)) (node (lf 10773096719422698307588) (lf 9371810785588751548574) (lf 69825364451407) (lf 3195211))) (node (node (node (lf 1433735) (lf 13422362641) (lf 1433735) (lf 1433735)) (lf 3020251173) (lf 468414498119122952) (lf 15503769766)) (node (node (lf 1253401) (lf 123157785346106) (lf 1253401) (lf 1253401)) (lf 34638307680279) (lf 7449731147) (lf 13503584176538181550126)) (node (lf 6375596059) (lf 4362575901) (lf 9150593986187843240136) (lf 3260685)) (node (lf 56628003282983) (lf 141300197728441) (lf 122610245099679) (lf 3285391)))) (node (node (node (node (lf 1597575) (lf 12885991488) (lf 1597575) (lf 1597575)) (lf 8486322024707362447494) (lf 111063963566275) (lf 141302345474265)) (node (node (lf 3025491222364862709779) (lf 136349643374616) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1433647) (lf 8560262142083443769480) (lf 15638241481)) (node (node (lf 7969822190145161576596) (lf 128656283091016) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 66524279136297) (lf 15101206735) (lf 2039989)) (node (lf 87045020344130017658339344) (lf 69823350956079) (lf 1810525) (lf 3277089))) (node (node (node (lf 188423) (lf 17046683653) (lf 188423) (lf 188423)) (lf 128105521160359) (lf 8412670170696942895236) (lf 6913024035)) (node (node (lf 7822122132367603810436) (lf 12483723322) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 855780697969082534) (lf 129207314768067) (lf 15839617226)) (node (node (lf 120409073868947) (lf 139652339056726) (lf 120409073868947) (lf 120409073868947)) (lf 106115288604825) (lf 121510330671253) (lf 8523726910)) (node (lf 1335331) (lf 140200686117047) (lf 995415378645057692) (lf 3211577))) (node (node (node (lf 630813) (lf 15301927012) (lf 630813) (lf 630813)) (lf 129204227498147) (lf 127007486189767) (lf 1892455)) (node (node (lf 118207768879251) (lf 117659958689846) (lf 118207768879251) (lf 118207768879251)) (lf 7084346957107568115856) (lf 14027432133) (lf 15906676941)) (node (node (lf 12684894365) (lf 139653412798566) (lf 12684894365) (lf 12684894365)) (lf 103916399583387) (lf 123709622509781) (lf 3162371)) (node (lf 99517413499043) (lf 35738356260897) (lf 105784551419033653416149022) (lf 3211601))) (node (node (node (lf 1695919) (lf 15033171985) (lf 1695919) (lf 1695919)) (lf 4094042157) (lf 128106595147973) (lf 57731273498665)) (node (node (lf 252215324504653832) (lf 136351925076026) (lf 252215324504653832) (lf 252215324504653832)) (lf 279253966913945622) (lf 14027448523) (lf 17248919761)) (node (lf 10805829787) (lf 106115557187741) (lf 9150593986187708924056) (lf 3211535)) (node (lf 88858040197222780681601030) (lf 141300197630113) (lf 140202699579551) (lf 3187075)))) (node (node (node (node (lf 873787397950718084) (lf 14362001413) (lf 873787397950718084) (lf 873787397950718084)) (lf 31338833174565) (lf 11953832472922519257092) (lf 9445746397716005191888)) (node (node (lf 84672462880915) (lf 102265856147496) (lf 84672462880915) (lf 84672462880915)) (lf 7449485359) (lf 12175256455500821782594) (lf 16712016041)) (node (node (lf 1269787) (lf 15034122336) (lf 1269787) (lf 1269787)) (lf 66524816023577) (lf 15101206729) (lf 136354744402100)) (node (lf 106113677910169) (lf 69823216705591) (lf 6510321741) (lf 3309861))) (node (node (node (lf 1237127) (lf 1474567) (lf 1237127) (lf 1237127)) (lf 8560118009301034123428) (lf 47833655337027) (lf 59930162274341)) (node (node (lf 1237015) (lf 14362771542) (lf 1237015) (lf 1237015)) (lf 11215841098488869093392) (lf 1679437) (lf 15772237994)) (node (node (lf 1286173) (lf 139652607492186) (lf 1286173) (lf 1286173)) (lf 9150449853405433495704) (lf 52232641470535) (lf 17181958334)) (node (lf 3422871587) (lf 105015911309471) (lf 69825498701915) (lf 3309887))) (node (node (node (lf 1417373) (lf 15704580202) (lf 1417373) (lf 1417373)) (lf 129205167055019) (lf 127008023044291) (lf 468430992672604198)) (node (node (lf 100615985488019) (lf 126456051843126) (lf 100615985488019) (lf 100615985488019)) (lf 3959840803) (lf 15906480325) (lf 61030076833871)) (node (lf 14832607389) (lf 855787295844155546) (lf 123709622509721) (lf 3227907)) (node (lf 8412490009117514285188) (lf 292768064666533936) (lf 123710025195679) (lf 3195229))) (node (node (node (lf 401425) (lf 15704342545) (lf 401425) (lf 401425)) (lf 7315365933) (lf 119310502125705) (lf 66527500738633)) (node (node (lf 84122774184073) (lf 117660629778496) (lf 84122774184073) (lf 84122774184073)) (lf 101717107859607) (lf 14966972619) (lf 140753327947984)) (node (lf 10671579287) (lf 106115557138589) (lf 423388948615282714) (lf 3326223)) (node (lf 100616656707747) (lf 9445602264933595480224) (lf 9371950412022486253726) (lf 1089553)))) (node (node (node (node (lf 303109) (lf 15301640197) (lf 303109) (lf 303109)) (lf 3837174995301750325256) (lf 117111747289283) (lf 9445746397715736690848)) (node (node (lf 99516071190675) (lf 117659019165736) (lf 99516071190675) (lf 99516071190675)) (lf 7449468967) (lf 120410416455883) (lf 59930565173323)) (node (node (lf 102815008792731) (lf 16644735096) (lf 102815008792731) (lf 102815008792731)) (lf 101717107974313) (lf 5839151123) (lf 884828)) (node (lf 123705863938201) (lf 69823216672799) (lf 123709890977997) (lf 3162411))) (node (node (node (lf 40134926082057) (lf 12886007872) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034107016) (lf 56630687899719) (lf 486444291670442020)) (node (node (lf 47832447000599) (lf 15436513382) (lf 47832447000599) (lf 47832447000599)) (lf 11879702701) (lf 6241787981) (lf 7315742797)) (node (node (lf 6241394717) (lf 136354475212896) (lf 6241394717) (lf 6241394717)) (lf 33539064487963) (lf 47834259308566) (lf 17114579134)) (node (lf 93469629776035) (lf 140200551833775) (lf 69825498701855) (lf 3227973))) (node (node (node (lf 647185) (lf 1474705) (lf 647185) (lf 647185)) (lf 1053944579064430763) (lf 8486466157489772093574) (lf 15571148966)) (node (node (lf 6715326495144419672198) (lf 105565599039546) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 846777897163456660) (lf 5436465223) (lf 69826438291535)) (node (lf 2214846487) (lf 4362575931) (lf 119311307448473) (lf 3211529)) (node (lf 1368103) (lf 141300197744829) (lf 140202833862863) (lf 3195245))) (node (node (node (lf 1450129) (lf 102264782405656) (lf 1450129) (lf 1450129)) (lf 15906218155) (lf 114912455598217) (lf 15638257893)) (node (node (lf 101715631349911) (lf 126456722931776) (lf 101715631349911) (lf 101715631349911)) (lf 101167352037526) (lf 53331750412361) (lf 140753059315888)) (node (lf 14966579351) (lf 851282596235411612) (lf 122610379350171) (lf 3211543)) (node (lf 127005875314855) (lf 4765294659) (lf 53332622934096) (lf 11275378728))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12482723845) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6715398561535624495238) (lf 13356277955) (lf 123710025179297)) (node (node (lf 1812127763) (lf 125354526933016) (lf 1812127763) (lf 1812127763)) (lf 15906218149) (lf 7969930299079227113608) (lf 15638257833)) (node (node (lf 119309428007061) (lf 123158724870216) (lf 119309428007061) (lf 119309428007061)) (lf 35737953558553) (lf 14027448525) (lf 6577340466)) (node (lf 35736342732825) (lf 69823350956091) (lf 122060556427418) (lf 3277083))) (node (node (node (lf 1613957) (lf 15704563818) (lf 1613957) (lf 1613957)) (lf 128104447402149) (lf 125908377215173) (lf 6778806307)) (node (node (lf 117108525703317) (lf 136350717116456) (lf 117108525703317) (lf 117108525703317)) (lf 11745452199) (lf 120410416439491) (lf 486447590205374506)) (node (node (lf 102815008776339) (lf 126458199326806) (lf 102815008776339) (lf 102815008776339)) (lf 106115288703145) (lf 14564368581) (lf 2089087)) (node (lf 8265006124671624773776) (lf 140200686117051) (lf 123709890928797) (lf 3211569))) (node (node (node (lf 7379382255801213173892) (lf 14362402902) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 102816082665643) (lf 118210990497987) (lf 15906676933)) (node (node (lf 84023517546408279781031942) (lf 105565330604086) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11879686313) (lf 13758980293) (lf 15906726117)) (node (node (lf 12684861595) (lf 139653278580836) (lf 12684861595) (lf 12684861595)) (lf 279255615845777434) (lf 118761685827734) (lf 17249018049)) (node (lf 10773348923200854310916) (lf 9371810785588483047582) (lf 69825364451359) (lf 3293515))) (node (node (node (lf 1695879) (lf 1736721) (lf 1695879) (lf 1695879)) (lf 4094009387) (lf 468418346611163144) (lf 1908841)) (node (node (lf 18143619768329) (lf 125356808634426) (lf 18143619768329) (lf 18143619768329)) (lf 30239992635415) (lf 6375989319) (lf 17248919785)) (node (lf 4228112407) (lf 11658630518499585654812) (lf 9150593986187843240088) (lf 3293453)) (node (lf 56628540153895) (lf 106115557105825) (lf 140202699612367) (lf 3309935)))) (node (node (node (node (lf 1335443) (lf 13422862408) (lf 1335443) (lf 1335443)) (lf 8486322024707295297670) (lf 1613893) (lf 123709890961569)) (node (node (lf 10134659219) (lf 139648178307096) (lf 10134659219) (lf 10134659219)) (lf 3288719403) (lf 8560262142083443753096) (lf 15638241449)) (node (node (lf 7969822186296669536392) (lf 139651399532616) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279136281) (lf 123709085556937) (lf 1876181)) (node (lf 87046200935750735069642768) (lf 69823350956063) (lf 6510321755) (lf 3293473))) (node (node (node (lf 319495) (lf 1105937) (lf 319495) (lf 319495)) (lf 101716705222821) (lf 8412670172895966150788) (lf 7181459491)) (node (node (lf 7822230218758660702340) (lf 12886376512) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 1450033) (lf 981897982156300482) (lf 15839617194)) (node (node (lf 837756402579759250) (lf 123159932829786) (lf 837756402579759250) (lf 837756402579759250)) (lf 136902151184553) (lf 14295802005) (lf 8523595838)) (node (lf 2617548835) (lf 140200686117039) (lf 1008927826794610844) (lf 3309881))) (node (node (node (lf 630829) (lf 15435874311) (lf 630829) (lf 630829)) (lf 129205167038635) (lf 127008023060679) (lf 61029808136231)) (node (node (lf 100615985504407) (lf 119858981978166) (lf 100615985504407) (lf 100615985504407)) (lf 3959873587) (lf 14832771277) (lf 15906676909)) (node (node (lf 14832378013) (lf 136355146301546) (lf 14832378013) (lf 14832378013)) (lf 105015911211163) (lf 119311441764553) (lf 3187075)) (node (lf 125906229436579) (lf 35738356228129) (lf 123710025195735) (lf 3342673))) (node (node (node (lf 927837191354318982) (lf 15033573472) (lf 927837191354318982) (lf 927837191354318982)) (lf 7315267629) (lf 119311039013063) (lf 66527500755017)) (node (node (lf 252219172996694024) (lf 139650460008506) (lf 252219172996694024) (lf 252219172996694024)) (lf 252231819058266134) (lf 14027448519) (lf 17248919729)) (node (lf 10805829783) (lf 103916399665325) (lf 1794139) (lf 3244303)) (node (lf 88859811084653856798556166) (lf 7121298999747529801888) (lf 8265145767599913156766) (lf 3219847)))) (node (node (node (node (lf 1089541) (lf 14362386518) (lf 1089541) (lf 1089541)) (lf 22542605918217) (lf 112713432342723) (lf 8302034753247350751392)) (node (node (lf 1220629) (lf 105564391079976) (lf 1220629) (lf 1220629)) (lf 3154468903) (lf 12175328513094859710530) (lf 15638012073)) (node (node (lf 10404224882845128286226) (lf 15302557796) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 66524279021593) (lf 8265082710607389065360) (lf 2039929)) (node (lf 123705863954585) (lf 69823216705583) (lf 6510321693) (lf 3211559))) (node (node (node (lf 1368199) (lf 1474695) (lf 1368199) (lf 1368199)) (lf 8560081976655523119240) (lf 56629748359235) (lf 486445941139456068)) (node (node (lf 30238247673875) (lf 14631207002) (lf 30238247673875) (lf 30238247673875)) (lf 11215908654132681342992) (lf 5167996997) (lf 1941613)) (node (node (lf 4093878299) (lf 125359358771296) (lf 4093878299) (lf 4093878299)) (lf 9150449853405299277976) (lf 47834326425623) (lf 140754602934462)) (node (lf 11208532131) (lf 140200551866551) (lf 69825498701911) (lf 3350935))) (node (node (node (lf 1679517) (lf 16644104312) (lf 1679517) (lf 1679517)) (lf 129205167022243) (lf 127008023109831) (lf 495453140528185382)) (node (node (lf 118208171532435) (lf 128655075131446) (lf 118208171532435) (lf 118208171532435)) (lf 3959840787) (lf 15906611405) (lf 61030076833839)) (node (lf 8117414157133615939732) (lf 103366643761306) (lf 119311441666201) (lf 3293443)) (node (lf 8412526037914533249156) (lf 292768064666533920) (lf 123710025162959) (lf 3277149))) (node (node (node (lf 663569) (lf 92369177608216) (lf 663569) (lf 663569)) (lf 11879686315) (lf 128106595147913) (lf 66527500738601)) (node (node (lf 101715094462613) (lf 119859653066816) (lf 101715094462613) (lf 101715094462613)) (lf 105015642742935) (lf 14966972615) (lf 140753327947952)) (node (lf 12819095707) (lf 864795044787683500) (lf 423388948615217178) (lf 3227925)) (node (lf 127004935774371) (lf 9445602264933327044768) (lf 1843297) (lf 10200743941)))) (node (node (node (node (lf 565253) (lf 15301910628) (lf 565253) (lf 565253)) (lf 3837174995301750308872) (lf 125907840311491) (lf 9445746396616225063072)) (node (node (lf 117108257235091) (lf 123156577386536) (lf 117108257235091) (lf 117108257235091)) (lf 7449600047) (lf 129206509478091) (lf 61030076801067)) (node (node (lf 120407194837147) (lf 17047388286) (lf 120407194837147) (lf 120407194837147)) (lf 101717107974297) (lf 6107586627) (lf 884796)) (node (lf 123708011454621) (lf 96111964126363120197550110) (lf 123709890977949) (lf 3195179))) (node (node (node (lf 79790579942186610048679940) (lf 13422878792) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1400875) (lf 56630687883331) (lf 486445941139210276)) (node (node (lf 47832446984211) (lf 15704948842) (lf 47832446984211) (lf 47832446984211)) (lf 106114751783081) (lf 7315529805) (lf 7315742765)) (node (node (lf 4093878293) (lf 139653010145376) (lf 4093878293) (lf 4093878293)) (lf 279256166205636650) (lf 51682885550102) (lf 17249067257)) (node (lf 1351717) (lf 140200551833759) (lf 52232909938767) (lf 3342661))) (node (node (node (lf 385055) (lf 12215001142) (lf 385055) (lf 385055)) (lf 1053944578930204834) (lf 8486466157489704943750) (lf 127558852591782)) (node (node (lf 7895918115861830975622) (lf 109963645616186) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1499191) (lf 6376005711) (lf 69826438291503)) (node (lf 4228128799) (lf 4094124077) (lf 136904298930377) (lf 3178765)) (node (lf 30239321546787) (lf 106115691323553) (lf 140202833862815) (lf 3342701))) (node (node (node (lf 1712273) (lf 105563317338136) (lf 1712273) (lf 1712273)) (lf 11879686309) (lf 128107668906181) (lf 128108608659657)) (node (node (lf 119307817394327) (lf 128655746220096) (lf 119307817394327) (lf 119307817394327)) (lf 855785096552431766) (lf 53331750395977) (lf 1153051262549885104)) (node (lf 14966841503) (lf 864795044384964764) (lf 121510733373595) (lf 3227927)) (node (lf 100617059360931) (lf 5033730115) (lf 53332622934048) (lf 1474565))))) (node (node (node (node (node (lf 1204359) (lf 12483338298) (lf 1204359) (lf 1204359)) (lf 8486285992611741450374) (lf 13624713411) (lf 123710025113761)) (node (node (lf 3422740499) (lf 126454038577176) (lf 3422740499) (lf 3422740499)) (lf 15906349229) (lf 8560226109437932765320) (lf 128108608430249)) (node (node (lf 6789122479188201341064) (lf 125357748158536) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524816023607) (lf 123709085573321) (lf 2040037)) (node (lf 53330676293661) (lf 35738356211759) (lf 120960977551514) (lf 3178785))) (node (node (node (lf 1105927) (lf 16643981317) (lf 1105927) (lf 1105927)) (lf 101716705222823) (lf 7822338331541218279556) (lf 7181492323)) (node (node (lf 117110136316053) (lf 139649252048936) (lf 117110136316053) (lf 117110136316053)) (lf 12819226795) (lf 129206509461699) (lf 495454789460115498)) (node (node (lf 120407194820755) (lf 128657222615126) (lf 120407194820755) (lf 120407194820755)) (lf 106115288703129) (lf 14564368533) (lf 69826438225983)) (node (lf 8265006124671624741008) (lf 106115691372719) (lf 1008927827197329612) (lf 3309873))) (node (node (node (lf 7379454313395251101828) (lf 15033491552) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 129204361732267) (lf 127007083520195) (lf 15369543845)) (node (node (lf 87421443301523) (lf 109963377180726) (lf 87421443301523) (lf 87421443301523)) (lf 12953460909) (lf 14832738507) (lf 15906726093)) (node (node (lf 14832345243) (lf 128658296356966) (lf 14832345243) (lf 14832345243)) (lf 105016045559979) (lf 999917878962077846) (lf 17248821441)) (node (lf 99517145063587) (lf 9371806279240076607646) (lf 69825364418639) (lf 3342667))) (node (node (node (lf 1433759) (lf 1736849) (lf 1433759) (lf 1433759)) (lf 7315234859) (lf 468418346611146760) (lf 66527500755045)) (node (node (lf 31337759301641) (lf 126456320278586) (lf 31337759301641) (lf 31337759301641)) (lf 34638307581975) (lf 7449731143) (lf 15906709713)) (node (lf 6375596055) (lf 106115557187765) (lf 9150562459341049888920) (lf 3326221)) (node (lf 56628540137507) (lf 141300197728433) (lf 140202699612319) (lf 3342703)))) (node (node (node (node (lf 1597587) (lf 1736709) (lf 1597587) (lf 1597587)) (lf 1384489) (lf 55530236715075) (lf 123709890896033)) (node (node (lf 10403094675) (lf 12080971816) (lf 10403094675) (lf 10403094675)) (lf 3288719399) (lf 1663051) (lf 128108474212521)) (node (node (lf 7969822190145161576584) (lf 14363033686) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737953443865) (lf 14027432137) (lf 1876149)) (node (lf 87046201075363972919820304) (lf 34638576148527) (lf 6241869901) (lf 3195173))) (node (node (node (lf 581639) (lf 10201653272) (lf 581639) (lf 581639)) (lf 128105521225897) (lf 8412670172896167501956) (lf 1876069)) (node (node (lf 7822230220957683957892) (lf 13423247432) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35737416622121) (lf 1053955576194228418) (lf 129758144315562)) (node (node (lf 981871590655615122) (lf 125358956118106) (lf 981871590655615122) (lf 981871590655615122)) (lf 9150449853405433594024) (lf 990910679573102740) (lf 141304358756543)) (node (lf 2885984291) (lf 140200686117023) (lf 1826911) (lf 3277117))) (node (node (node (lf 9887797121271134814212) (lf 15436144742) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 102816082649251) (lf 118211393151171) (lf 495453140528414790)) (node (node (lf 118208171548823) (lf 123157516910646) (lf 118208171548823) (lf 118208171548823)) (lf 3691405347) (lf 15906513101) (lf 1067481769849749676)) (node (node (lf 12684861589) (lf 139653681234026) (lf 12684861589) (lf 12684861589)) (lf 104466222637226) (lf 119311441764505) (lf 3195139)) (node (lf 99517413531813) (lf 35738356162593) (lf 123710025195727) (lf 3227987))) (node (node (node (lf 139273) (lf 15301640209) (lf 139273) (lf 139273)) (lf 4094009381) (lf 114912455614601) (lf 66527500754985)) (node (node (lf 252219172996677640) (lf 109964048269376) (lf 252219172996677640) (lf 252219172996677640)) (lf 279253966913847318) (lf 14966989007) (lf 17248886993)) (node (lf 12819112095) (lf 103916399665309) (lf 51133398278171) (lf 3260687)) (node (lf 88859811120685952352403462) (lf 9445602264933595545776) (lf 9371954918371161129118) (lf 1105925)))) (node (node (node (node (lf 73733) (lf 15033171973) (lf 73733) (lf 73733)) (lf 3837174995301750325284) (lf 117111478853827) (lf 9445746397716005191840)) (node (node (lf 1243008891726479364) (lf 109962437656616) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 7449468971) (lf 12175328519692063703115) (lf 9150634525732254580904)) (node (node (lf 10404368998033204142098) (lf 15436775526) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11511056563710617518104) (lf 6107619411) (lf 1153058409375531192)) (node (lf 123708011454623) (lf 69823216705567) (lf 12839366271999406604316) (lf 3227943))) (node (node (node (lf 1630343) (lf 12214919222) (lf 1630343) (lf 1630343)) (lf 8560118005452542083208) (lf 47834058006599) (lf 486445941139456036)) (node (node (lf 30238650343447) (lf 15033860192) (lf 30238650343447) (lf 30238650343447)) (lf 97318524526761) (lf 7315497035) (lf 7315742821)) (node (node (lf 6241361947) (lf 126458870415456) (lf 6241361947) (lf 6241361947)) (lf 1531963) (lf 51682885648454) (lf 140754602934462)) (node (lf 11476967587) (lf 140200551866543) (lf 53332690001951) (lf 3178821))) (node (node (node (lf 1679533) (lf 10201735192) (lf 1679533) (lf 1679533)) (lf 837765199746654370) (lf 7896134315035445444742) (lf 128108608413863)) (node (node (lf 118209782145171) (lf 136351656640566) (lf 118209782145171) (lf 118209782145171)) (lf 103915996881045) (lf 8707854109071898132676) (lf 69826438324303)) (node (lf 1302559) (lf 104466155389082) (lf 123709622493385) (lf 3350935)) (node (lf 8412526040113556504708) (lf 292768064398032928) (lf 140202833862871) (lf 3318163))) (node (node (node (lf 1187977) (lf 12080840728) (lf 1187977) (lf 1187977)) (lf 11611234469) (lf 119311039013061) (lf 57731139051561)) (node (node (lf 119307280507029) (lf 123158187999296) (lf 119307280507029) (lf 119307280507029)) (lf 104465954168998) (lf 999913480378728646) (lf 129757943038128)) (node (lf 14966579355) (lf 864795044787683484) (lf 414381199000682522) (lf 3277077)) (node (lf 100617059377319) (lf 9445602263833815416992) (lf 53332690051153) (lf 10201636888)))) (node (node (node (node (lf 1122437) (lf 15435874309) (lf 1122437) (lf 1122437)) (lf 97318121824421) (lf 125908377182403) (lf 6913040483)) (node (node (lf 99516339626131) (lf 125355600674856) (lf 99516339626131) (lf 99516339626131)) (lf 11879702699) (lf 120410282221763) (lf 495455339820105802)) (node (node (lf 102814874558611) (lf 119861129461846) (lf 102814874558611) (lf 102814874558611)) (lf 106115288719529) (lf 6107586579) (lf 753724)) (node (lf 123708011454617) (lf 106115691405495) (lf 121510733455565) (lf 3260715))) (node (node (node (lf 79791760533807327459983364) (lf 1736711) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 58827831861283) (lf 56630687948871) (lf 15906709733)) (node (node (lf 47832447049751) (lf 16644472952) (lf 47832447049751) (lf 47832447049751)) (lf 11879702697) (lf 6241755205) (lf 7315693645)) (node (node (lf 6241624093) (lf 126459138850916) (lf 6241624093) (lf 6241624093)) (lf 279256166205636634) (lf 122609976533143) (lf 17249067233)) (node (lf 55528088969251) (lf 7084410014100092207262) (lf 69825364451415) (lf 3342663))) (node (node (node (lf 9961593105864873607174) (lf 12482723857) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1053944579064422562) (lf 1646665) (lf 127558852591782)) (node (node (lf 7896026205551489900678) (lf 14228602938) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 34638441930791) (lf 7449747535) (lf 13503516619794991923246)) (node (lf 6375612447) (lf 4094124061) (lf 123709622395033) (lf 3195149)) (node (lf 56627600613411) (lf 141300197744801) (lf 122610245099727) (lf 3162479))) (node (node (node (lf 1204243) (lf 14228324376) (lf 1204243) (lf 1204243)) (lf 12685025453) (lf 128106595131529) (lf 128108608659625)) (node (node (lf 119309428007063) (lf 136352327729216) (lf 119309428007063) (lf 119309428007063)) (lf 104465886920854) (lf 12396576851988690042896) (lf 811091)) (node (lf 8191210140627843104918) (lf 1564735) (lf 122610245001371) (lf 3277079)) (node (lf 127005338427555) (lf 5570601027) (lf 436900847076114464) (lf 1474693))))))
set_option maxRecDepth 524288 in
private def p2438425 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1aaa567c961121e2104433831f05ee07dc4f380d900da20440f980d70026113c0fd8917159e199433382c90a12245420c840b090612942a886f71222244c56ac6b515a7163438d4acf863e0bdc0fd8917102221040f98961121e219c0fb89e701b201b406b8013089e2b4c38a81db15922474567865095a7187c313891512321064568c4a708152b3e4208867063e0bdc0fb89e701b201b440881f303f6245c368891905921a542848abf0dee2b363628712959317a439d496192c2247418f82f703ee279c0598ac902f62b2e3a0873495932104433806d0e7616bc2f28539158f145c4884ac58dfe14ea4b0c81110ce210418f89e705ee07dc0f9896103f6245c368891905922afc4584ac38e8e144c37d4ac190ce20441f6835906d60da438e80590d6a143c37b4abf86ce25a41f6834f02e60504126806d157a01644c9c6c70d55258618f82f703f6245c0f981f713ce258433286670cda0b2448a890313261ca255dc509090d264e43388110b6a2aec489819d0e8e144c36586fc92c30bdc0ed884110ce204439485af0b7e244432886550c3e189c21d89151232240c4b0806d0252034c1ab89930b11258625485890256004c20c8960957b1274253805900260dac08f83509577219c40885af0b6a16fc48989110e8e0fc41b5836900b214442cd861892fb0d5c1a7814512f91b2e36686ca957307ec17b4ab7859a0e4c19f4ab5870a23121e1c20105fd0f061e1806707811da621d853c8ebb1d8c3f1878b0eba1fac3b4872d0e520a741cd805f13b6139c0c58ab3817614f2546c595151a1c7a558c39b155f172439643db87c60f6c17b4aad8cce194a555c3a9019a0be2554c8e906b623f2553c4cf0a292a961818aa3859a0e0417449dd806a2772550c3b70e652a7e42a806c953b05e42a44a9b8c3e18844a34a998fd61da254bc407095d1f7e3f587de952b017c060876f0fc61dfa549c3b505fd2a4635b871a951f15344b14a8d827217f2545c6270da229b2544c32b07d92a1e06d809106a129f653e8542950b07d432d4a83870a1caa173c2e70ca91db63b6805e950310ec29d462d8c5a1c1253fc5170b62298a53ec0b305d529ee28b8a6294f30ed439947218d6a1c8253bc6b50df129d630f8a4a94e7219c388885a94e3189c3274a6f8d6a18d2536c1e50ca129ae0688321021d29a6068810e94cf199437d4a65831217f2531c0bb0a712986100866294bf080432f4a5d8da2193a52dc5b50e51296616682ea94af1b443284a5586320fda529c4110c692946207843308c5293e28c874a949b1adc38e4a4b83ca194a524c2cd0e091d3e3f6874e948f061c4bbc97700bd1a9e35386a1096e124a522c1890c01290e343865894831d74027474d86b21c7a3a5c74d0e9528fe1bf835907e528f621d853694771ad437e4a3980be1b7c3b887d70fc91f063f587c086ef101c262842c86eb0ddc029837493df14444f74a37863e28d60fd8238946707fc32d4a31863e0bda517c4550cb128b626884269457114c32c4a2989a210b2513c03b01dd19de51389090cee2282513c6690cd6225a512c54308da152239cc3ad0e71288e1d5873494430cac0cf810e943f157c30d4a1d8896196250dc5d50c252866341865a942f0eac3994a1583f2196a509c2bf0df528460e38a0f83e208da506c1f305f5282e2ea84490a8d28260ed8662940f080417d4a058726274a501c3890e5528062da89ff87121cb24fec81f134e206a3d8c05f073a1dbc3f187b093f710ec32744df89ba137a4d8c3251361271619289c48fb31f643abc05f0eae1dca4fcc40508b127de36d872893eb10c42a449f382560d5a365c6cb00b127c62d7872c93df1b2c37e49ed8c3e1c124f5c61f0c9d27a630f865293cf0e7c17c49e583f6196a4f1c3b506a127862f4873093bf1b7439549dd855201b24edc5b90c02137e26f872893b317342a147818fd61e024ebc17d0789275639684e90e551e0e3f6878293a716d439649d18a6e139c39449cf8b7e1cb24e6c35b0e3d272e39f87329393177c4e3c4a90b11271616483ec9387178439d49c185920fd24dfc1fb05f526f61d28968937716cc39649b986320be24dbc44d0cb126d62a585d70a8526ce3fe8711101d26c616483f6935f0ebc39c49ad8a96150a4d5c5990b09269e30f89a693530b2411949a7803a006c31c49a58bc215224d1c58d0e3d266e1648238887310e432747978fd21e5a413c99b104d2686226865e933f189c382499d8a2e16f421f853693371c2c3fe4661889a1a0c330479f8f0a1f8c3cf49998c3e18da4cbc2550d65265631086b70d3d1cf639e8730893f048c0958129093e004c124824f00b2126c036449f824604a424f84a500b209140364993895609540094991881a102a4c7c0bf017a26360f381e912bb2574002498b82360d424c4c3b90bd61cea4c3c12b0b09261621884f6930702ec175498183ca0ba24bfc3b706ad25f635686b3050e132402c497b855206ea4bcc1bd037525de3b5875f809e1d463a8875e8e971d2c002497589561ac24b9c005009e1d2c3f5875c92e3194c49b496f8eae1f324b6c4a912d717942c0496986ce0d424b3c3930e55259627a853f0be1258e226854092c3110c4afc4a50815257602f874f0fda1daa4adc76b00bd256620386aa92af2314188889092ab22a44a9c3071159) (q (ReplayFast.packedGroup 6 0x2bae21d8af88e2f245c3a2871712262bc4420886702da0e841d1806d0a160b241d2891d06fe2bac395886710221b4437c8a9912312bae1b5819d07ed1c5e0b683a5123a0dfc395891702da0e9448e884110ce0e841d1806d0da224641bf89d30e5a243c2d987168e8b05b41d2891d0e8e244c3a2868510ce21041d183a100da0dfc51789d3121d2b0625486aa8f4b12a4575474582da245c1d2891d1082219c1d083a300da0dfc3a389130e56274c39686d1121e16cc48c8717922212a44e4834d0d651846020848a87d70104088432d95ba24520c8c1d1047505b61f5816d0cca219c40881910e8a240c56089170e662474196891b0ce6245416486f50df61b2c1b583f3033a1e945178aa6865b1994433832d0e2e196416486f50df60fd430884ed154d2b060b6866510ce204433686691236245416486f5065a1b2c1b583ee8e8b0b243a2836910ce20441b58059032205b433284ce8f4b244c52d890e8e8b0b240c8816d0cca1e920c8c2c907d605b4332884110ce20443a2891b0322240c33689170e821d1c48e89130e52296c2d785b3121e2444517865b0cb22b040fc81f508a60fa4036801302522bea560c84110ce1ca452d85b3121e2444517865b03f201b41f1c12906a106460b6866503220f8c5604191832205b4332884110ce204432d81f915e906463a2891b0e8e2bc40b689170cce24541f683eb0cca21044338811032224643138b070dee143c5814b0790ce204435a86cb02820d4c11e86a096070fb437b8b0703a22c0c02c4b07847611ec32441918d8a0d3c35586f704a60934275850f00da064402c43eb85920faa582c21f0cb525be0a083f087d70fac0b6866510ce20444b7836b06d2133c02c496f87d605b4332886710220fbc1f9832d123625bc481866d0ce6245c48a84cf0dea1bec365819d0a2a2b5e276865892df05b433283eb0f4b0fbc1958ad687d725bc0b6874512360fac3398693834624521f5c9030e8e1d0448e82c902da1994420886710221e9448c86d1122e2bc458286f707d62b7c0fc8693069d0fae11c804107d52c161648af503f2197423782389603091415547a582da1994420886710221e945808916960706641f54b01869e094c57a47a58e8224743a2891b059205b433286670f4a245257fc41908152bd632d865915be112c2238af495fb05dc1a84ae38a2e243a0b6caf102d92a6636386c900b129c6126834e82db05b41648ae28ebb2a6402f469384f609622aec43b0d250fe621d8a7082db2bc44588741123a1574464816d12061d1c48983f9121e274c1cc8865107e16d454683c90eba296c3b5880f06ce27143878181122a276c3008afd00be13f438e8771009e1f5c13787e5133218dc31086de87f31d0448e874707f222c257ec6bf0d82013a55ec29d05360ba23b5c39b093f16ec39643f992260b242ae88c91082219c4088367138a1c3c0c0891513b60fe435a86b712320d3c1f5824d04aa094c0c9806d157a1aaa1fcc36712262104432883f10ce204438d858b0b26163448883eb12d20d3c0c9849f025608f42c085af0bbe1cb403683990736094c127805f1232004c3b5862107f21fb435287c309252bd657a806c95f703540bf4af595ea0d423b2c04f0fae1d9257cc5bf0a2e14da57bc1510c292bd6092801295e7163448844cf8dea133c37d416d82da2bc619288b095af2b0c4338ad695df06741f94aed8c3e24523a7c74f00092b5e56b83f295d7162c2c04ae988621ca42d78548931702cc21885468f4b210443388110da2246436286ad049a1bdc129850f0a1201644c5806c8ea3013c3a887a48f771fa43dd4ae784a60d3a572c359069d1ee63f687b882db0b240b68ae392de0fba057c08f028602ba570c041020d05b6164816c95bf06e41a7416d82da25be1b388b08ee702ec43f416d8aba23240b6845f10ca20fc1f681810e8224743a3891314b616d44ed8ab113a60a7430085fd00be164c3b9896f09fd05b6487816d122e290e2268a4295bb293448c416d834605b251dc1e70c5619420b6c867102205b4164869507de0d641b5836900b2143c51d871c95af1c1c1a8416d82da1a541648ad695b71b443944ad78e8e219c1f58ac187d22b02562c5b30e512a1e12a834e87d70d4438383ec82db05b4487881100822b142aa8041021e1574325884107d60fa434a8239047606d410682a5069d05b60b681a38e1e22c20b6c867150e2b6c164869515ae0fbc0b6835906d61c740d186b50a261bf256dca8710220104562c2c90d2a0fbc11d823906ce0da40da81d6950f15744208ac5150e2b5e34a82c915812a1e0b683e9150d2b3e2d78540958b245430f890f108220442aa804101960b2434a823b047206f40da8013088a1224206863892c31d04399470782d605040d14693958a193a2aecad7063e279c4b0891b10ce210417b81f310221d1456787070d260b2438b83ef01fa1c2c0a583690346075c2ae804504752b661ac871c95af0c7c4f3816d159f0c7c4b0891b0e8a270255fc44f0a8125864b0890f063e0bdc0fd8917159e240c336831f05ee076c0fd891713ce0364420886703ee01b4564891d102207cc06b8013089e1c5455f86510c3e189c48a8919094e1aac322840a957f2104408831f05ee07cc4f380d70026219c0fb80d900da07ec48b86d112320b242538abf159a) (ReplayFast.packedGroup 6 0x22ec10d8a8f007622ba5adc5b90b76216441987fd072a29f64ad875f0d7e2dd23c3c877117e22c442c88330ffa22dc3c385930b2a29f43968397072a0e145ad8b7b8ebe2de61ae871d0d822dd253ec5af0b6a22cc2a78b2b115224cc166839314f92dce05985428f0f22fc458885910661ff445b871f0e3627341ae835f16e61cb41cb83950f0d2dde33a8b758e1a22e25b9c87710b220cc3fe85af0b7616d44598b2b115224cc1668967157a1e1a5b8c4c301512dbe1ad818907a92c9642d8007001600243e94787968a1d745af8787097a2c920b0c161010a045a5b6c61f0cd618e25b5c5970eaa1f52036c00900d91f8e00487e29643164c59040c18a7a14dc04480c096d3020428d853896cf0b1c37e4b6589f618025b1c4df0bfd2d8628d80850a712d7e3af895b0b722d6a5aec001000614825adc78912b6137c0c5860096b31e04520469d8d3a090a4e8c5c713a12d5e273853696ab171c4fb4b458b722d125a9c62111792d4634189b6969f06e412b4b4d92020e0446c4b4b8402115459f4b49822616125a3c2930536085a587c2eb157a2c3c0614b4589be17ea3cfc1170f3e090a5a1c24b0d592d060c183d4967f002c0038034884f0bfc2138662967b00ec10d4b3b8076119a59cc4f3152d2cde3e484fe966b1b643954b3381a20c8417c4b318a3e1d4a597c3850e59104e1fd8412965b19e44834b2b8a9e2ca60688542964f14743824b258316180a591c1e303be2572590c4fd0bf52c7e06882f883df087410d81ad03dd2c761c982ea963719ec32c4b1989da02a258bc397072a25da3a8c75105692c563f286de962701d4038860096231cb448e4b0f8efa1db2586c8b50b6222ca585c5170a712c264568311111d2ad6396838511e124ce447830b115124b641088c8923f24cc48f892d0b7e248248fc5b30b6a247a499c93d125616c44994aad859a0ba2553c2470d5d29d649d858d1261295e27784f5091528b61c08a2986b60f4a4fcc25512f9263e47488fd07020cfa23bc47708fa1bda448c98f11220c5443c498f861a0c2c43a4855880e161a429c8d50d6e2342427c31500760872425c1ff0cc5211e12a8a990d59211654c86aa90831a0c32c40df82f6037a41ec4f508b120e63138a56905b20e4416483b870a0e4c46248398e5a208455a4835906a253c35b8944906f05dc0964835929e20944a24831953620be35b8634905b236c4ff88c290531f6c3da88258c4218d2410c3930e5920764a288a7129629d446c48198dca1aaa40ac17b01b901de0bd80e0808b01dc0224051801a0a9412b8051000d200e539859f1005203606b82f8901709d43564807806e00d433145358a6a0bb2401c5790b421fdc02c47fb8956102a3fbc6ab04f61aca3f9c1c113311fc633389a68027205400947ef902220d23f6c80b10611fae401882e8fd3206441647e390521fba3edc8250fd91f5e40687ea8fa71ffc3f447d18fee1f8a3e7c8210fb51ed640e87d680db1fec3e94047900e1f42018c7f30f9d007e00f8030804f1fc40134015802a1ed2022c01f008d010e00f8042807b007c022401780de005a014c06f0079005e0148016807b00a401e400b801601b2004c00900d9001e003806c8027211400948359082004a418c83b002520be41b8012905b211c00947ef90aa004a3f6c85300251fae41e80128fd320d400947e3905e004a3edc84f00251f5e42580128fa720c400947d19072004a3e7c82d0025018e031801280c301840094037806e004a01ac035002500c60188012804f009c00947b58fde004a032c065002500ce0198012809f1ed4027405f8fae017a002c7d700091f163eb87c48f1b1f5c3c647638fc61d8a3aac7e30ea91d9e3f487668ea71fa43a947918fd21e423bec7e90ef91dd63f487748f871fb43ed479d8fda1f4a3cdc7ed0f851e3e3f6879c8ef31fb43c747718fd61e6a3b7c7eb0ef114863e885208ecf1f3c290405f8ee2017a3b1c76f00bd013e3b3804e8ec31d8402747558ec6013a002c75500091d4e3a98004931b00ac4c74965805a263239cc61f155914561908aaa88831d0439c40c38056030a15ac07305690ace03982b2831701c40c5418f80e2063a0c6c0710319025e00c8096838b006c0e241c38036070a062c02b0189030601580c083db00b40f641eb805a07aa0f7c02d03dd104e0178440807f00742094017802e00fa01ec0170079140603a850089ff01d427f407d80fa2a9a22ec03713f100960128a2c88b700945144459806e117222bc03708ad10ae01b845a859700dc22c41a1804a10aa023c031008d02a603e85148043008405440ad804202b2055c021015501ee03d82ca80f301e40d041a780f2069a021c031008506a603c81a8808b00c4022442782f6259206dc03301b5037601980dc81bf00cc06f420b806a082a102c0350409038601980e083b3009421340b1804202c2011c02303b1069603c81a4841300d4104420d806a0832103c035040d10b6012842c88530094214442f804a10ba0ebc02303ad074e01181d283ab008c0ea470780f21c1a057c021015d2a5e2628a9686ef00941bb4b07838e073c12c4b038e020b3c0e1863695f7054c2d6886780ae0df23a2c041021d1c5e254858082db05b4420886707420e8c03687450e2e0b243428ad70df52bd622a866295e31864309819f0acd))) (q (q (ReplayFast.packedGroup 6 0xed439d4bff8552081a50bc741142d0a3e14c828f07a5136e26d850089bb180c26e84fe97fb1ad438e4bfb8afe1aba134c26907a52fe6129835697ef13943274bf5854a1ab25f9c2530d6525fe129897e97e3176c5f7c73f0e6110de2e384370a6d2fb639689d50b952fae152865a90531adc4144be98dae1d725f3c39b05d6059c3964be5897e1c6a5f1c39b016e0baa5f0c69515852f7e2d9872d0ae60dfc089835089c7138c5eec3fd09252f6e3a6835097b30b041f94bd7817e14e2408c7410e611ffe3ff871110212f563aa87af06c9153e2a780da893f0e5c24f4bd38aaa150a5e8c1f9057a0aaa5e7c1f7074e0bf25e6c399157a1caa5e5c2530d592f261c482e8978f194c05c8b22978b13cc2c34605835201e4302816f0e692f0e0b881a48e471b041b087229783079431482ed017a1d4a5dfc05500a61b3a5dec6710ca5257621e843f12b92eee09185869773101422c4bb786ae09e41be4bb586a209e41ab4295852a06c41204bb382e201e25d8c3b5069d21b625a803e8fd321b400480070fd12ebe2c2858902a6131c02c4bad805e1d7c5d44bab82e6036a5d4c4e502d2256a5d3c2eb05320bb2219c519086614ea5d2c009001600ca5bcc55f0aae21fa2e1c5c313ed2dde28b87049437142c50d446780ea01bc233886296eb170c3944b338a221872595c19f0642044242dc08d00411f6616386f884c706bc13182428f870a5c4ad47a3833e185a2e5c7d90b95193620484f108ad17de21d8902884f17642ea8b3e8683067c2a98a6a856b1d6400b421b8aa2258a024cb7d0091086659788ac83df193c37f8536838b16541af871e81072a345908a408093230442c88330ffa22dc4478341117e1d241e48049010616bc2dd85b90b6a22cc10c88af0e5607bc4548933059a0bac5568abd04ce02cc0ee895b0eba1e8c15a85430a9210c40e288770a9e22c20e2c7790cf200ec42780b508c60714207874e83df16d445985b90b7616bc1e48859106607bc36886dd12b61d743e187a3056a086c43b8b2b1161086e33c83150076213c10d864d08c6119425c85f70e3e1c6c1ae86330d8507be16e83c910b220cc45d81ef084e21da0f7c679062a00ec0f7875185260a6c10d41ef8eba1db43d18797056a07ba10cc8bf111e1cac10c88a912662ab40f288bb151e22c210cc21911761b4445e88b10a9a15042a184450892035c06c87d3164a07f416083a704a20aaa041c72d00930f2445f885910661ff445b888f072e0e4c1ca88a9009216bc2dc85b50e4e2d6c3ae876d11661de43d187970ea22ccc43b831510b622bc01d82b5109e07bc10d8b990106187c0e2835d04e21c72041c03b0c9e10c421a8549164602cc16a80eb01061c1215ac2b504da2c761ae871c90b71d4410c88bb116215342a084310c9e187c5ba42198d0608623a8c88f0cca19e433788af117608662268a2b14be152406b87d280930e541cb83c9117e216441987fd116e223c0248a8d164222c410c8b7916bd086654688b116421ca41cb8b1d16ed01264478ba50e520e541cb83c9117e216441987fd116e012418a8a8d0f06164c5af8b7911610126457839311520e541cb837f0792216441988b70ea221dc19080490db61d743b687590f461df400b885b0436086413482b490b721dc45481db0c9a0bf406880c11165012643b88af072622a41ca83970792216441987fd1176216c3ae876d0eb21e8c3cb801703de0ad4024804d1751216e341885b0ffe136432d82010406145459f475190b220cc3fe8a8d0f06164c45887510db62de458b47518ffa21644198a8d0f06164c1ca88bb0d062ea44ed84e7174e26dc32d88b303b614f4072821904d21d425d4c395072e1d5c58b87e706ba1b7c35e871c974f276c27389b70cb622cc0ed853d01ca086a5d2c88f117e19d45d1c8b917431c344584b9f861e06241eb442781a2109c5cec4550a91109e1908b1f0752109a599c37f07262ccc4544b9b8aaa2ca25ccc62b03be19425cbc407098a10a25cac43317212e4e148821a9723146429b4b8f89e212ba5c6c58102ee161a5c5c18b0ec61e2a58ec67900762c725c4c2030cc52e1e0fe82f6970b050c0478020882700ec232841308cd2e0e0f28aac970308f43564b7f80ea01c4301434191820d0445b88b50b66163442c88330ffa1c7c1af878284cf0d7438e826706792df638488b096b70e5c1ca895a868322c43848340963b137c273846494fb1b043f94787859a2c72213c3a716490d0645f8337118222c442c88330ffa22dc3c3834110421cb454688a9072e0e541c288ad0f06162c2c98b5b11821ca4396837f116e13644ed89f709ce1b5c0c088bb117a29f41ac871d0d6a1ab413c837b028a161421385f100ce05ec1e18256884f178c5928203084d29f642d87ff07e60b041638b2514fa22cc29e80b30786095c35686b3153212ac08e806116f702840aa4a7d8bc603642c08585078612ac09380608f071cb41ca83970e3e1c6c2fd8b4506ba12f44bb4341911e15b442c88330ffa16bc2dd85b90b6a22cc53e85930b2a2ddc3958b7b12b61e0c3af835d0e3a099c19e834105aa045a5bdc3150dba2df445d8679151e22ba5bbc85910661ff41ca8b5b96f6256a53ec5b5116616e42dd85af111e0c5442c88330ffa1c7c38d835d06be2ddc5ad872b14fa2df614986dd0536) (ReplayFast.packedGroup 6 0x162c2c6896d1169058e26c806b0e621d04456873f116e1c941bf8b7d117e0b744a983bf0f26192c37188bd02c60ba40ed86630cb613c440c41638e06058a371c8590ffa188435b8a91149a2b4c2c585930b2a0d8445a85810ebe123c3f089950d4a0a5c371479396fa22fc398874112a622b439f88b706fe21643fe883311761e4c38182e905d6079c0598089149622f44188a91149a12fc1ff859506c225ca525ca730f4a1ad435686ab069a093412a849d094e01643e9899f8142024a3c9c8bb0c3e1cc43a088ad0e7e22dc42c87fd10661e4c45e870502c729cc19b88590ffa0b443d286b50d7e1b0435686ab049a123c254849d00b222d4099858d0aee1d542b8816318991e96569871b0f4a22d23c9c61f0d6e20c44cf8a91149a12fc16782d10b2a0d843b28a410f261d2c58183fb1495346e2ed87309a331a5437e4d17875e0eb45924d15904a22f25bec70b16f9035606a80609a2705e40494d11915620844544d0f872a277a686c5851169342e2758b709a13031c0304d0784ea01ea682c9ff1151181e5398607033a2a6437c4d0383ee28c2680c58b152133fe0fa823699fb080c32d4cfb82fa196c32c84f513b933e60958129095212ac59287d304a225ec3564cf794821dc4120497b94e612ac2518123025601644bd8062991f1b446474cf5952222f2679c1ff037527ae4ff88c0905f18844174669887619a44f54cf191560b344544cef898e12ba676c5890b02051c0964ceb80a616b2674c0910259339e45688a910ee22ac182838116dd3396539800717492bce579891299c70ddc2c48581028e13442d64ce183ee0bda0d2c1a5034e0524020810c99bf29cc129897c99bb093466dc14f06f933661dd873299af11242a04cd588b2334e244848b099610b2668c5d70e61333e020823a999b010411c4c7581b2150a59fca73167d2f161668bc4986f0c1463a48318d3220c22d4ca73028601622d3c5a700aa16a25e7c01b186d2576017895c964700b45914b8b80e22e2a3f9c66b0fe5213e33c884e94bb189c52e4a7d8cd629f25d4c02f175121b618f8bce87fb0ff44364b4f854a2d3a644c4f11911125e0db8496975702445d54ccb891213b42464cc994e60024003800b0f9d331e5398009000e002c3f64a1d943a330a662c44b108130ae0488c2a998729cc003800b0012201a660c09d0125277653989dc967f002459f4cbf859a267a65ec3931559291e0c18a46997700ec187821c99730ed417b4cb781a20c7417d4cb5801e04b2659c5b913ed32c6137826b042d32be0db81d2995b09543564cab83e60bda52cc38114b132a6194855b014e0faa159c3d507b20a441594ca78e820e943994ca5802210b23bbc777012d06b631281ad0c6d328e342823899431b7439582991929327e05989be8043003c0104c9d898212f43014c9b84d60aca5b2c5b916c932662dd8c97871a1cb264ac61f0ca1324e2c68a90992306d40e94c8f8c3e19ac5364c8d847608e40da81d6991716cc4ff4c8988120b2a643c13b07a93216006812c99071cb4640c1650a7131fe18382ee981715c438d848f181531f605c85c90a712d5e2748b5698f70d6c38e4c7986c20f4a63bc1bd133131d61c4898298e712ac2c04c71891e1602136c26d07a508ae17f822b05f131be095835498db1adc31b4c6b8256161a634c111021e02340704c6789fe18025dcc48b17721232632c45908121aaa631c39f18c6050c4b44c638e1e014c1cf831905b60bdc1a78351037205040e9821f07d931861ad88c298bf0b2437a45358e0614d262ec8c311da2a2c4744c5b85f62ffc17c4c5984aa1ac262bc36d06de01624bdc28512f625f262ac3b70e752f1e0f785370a7a1b6c37f85190a362f1a629c4d502a60162598c51d166131462ea84f6989f0b4c3824c4d8f0a0452625c5130aae184a590c6851429294e35f8a5289f72c842fd85fd09f604e44bb485d875a1cca3f5c85d0012001c00587ea8bf31c7c2fc83d498931cac4ea8c070526256a623c6850409311628987470c391f7600e801b0c791b0e02787dd0d852f161c98a0905d1215e5e285848fa3215c004800b000e1f42621c14f00412ebe4928b8311c12e461fd8b908fff1ffc5d744278ffe109a5d2c7ff17492d2e3ff8b4a967f1ffc59f48478ffe211a4fcc7ff13f1018e3ff8062908b1ffc42248038ffe200a030c7ff00c100ce3ff803280cb1ffc03240358ffe00d201bc7ff006d201e3ff88068d971ffc365497d8ffe25f254cc7ff153101663ff80589883134c2144c3f8b7e1ca261dc55b021130e626284ac892f09dc12b4403892e100a61ac61f186e30d461c8c3a987b14ec2728538986b26643f98c3498772c8c4ad821704da1d7a61cc1e3168e194261bc1c1186b06fc4b94c33863e0bf2618c0bb01d130be06c82f889b700ec59d84db08c530b636083610e3930ae0b980dc98531a144f24c2785961522612c1db01660bfa5f7c5d117dd308e289848498430d8c60fc5910e3d30762e2872c97eb2fd41034c1b825a1612291c5230b0930661f886f107d92f6e1cf8bda982f16142c58bda9823145c6084c158da21caa609c40f0c4618e2608c5bf0a711d6628586f280531d640144c0f8e7e1cd2606c7ef0e221f4a605c6b50d5530262f2873a980f05740af872c980b0c8406889e6980703442a989d89803)) (q (ReplayFast.packedGroup 6 0x3122128c251001119f6331865b0cfa115a69ec6ef0c2d34ee1b5836900b134e61da8cb90e760bfc19188149a6f0e7c17b4d358e56275451c426d84e609b2134c26f04d134ce18182cf03ba2f22629cc53113e19bc49f4c538cce19d44504a7394e6314a3ffca730ffd109e5398426974b29cc5d24b4b94e62d2a423ca73108d27e653989f8908b29cc422400994e60022003ca73000d002e539800a8d9729cc365497d94e625f254cca731531010e5398042807b29cc01e405994e60162698c27317a934be539834f06a2093409180589a5b1a0c695c44b0cb934a65398b3f000e002c00480370cb9349e30f86670c6929a61918a689a4729cc2d0859f00b103ee17b80fb05fd31b63108c6c9a3f0a0c0eb4cf986462c7a3f1ca7300161f8a54fca730bca179c54f4cf38f3a1c041764ce9919e079449b4c5794e6315a628c287050a0b6a036ca73001601b2620c589134a16045dec14708d12bf604680da934305f457e497b94e6168c2d2805892e7167c2c347d594e60024003800b008d1e9615382568f3b07945de46eb89e2102425646618b3a161231fc011094e09622cbc6871341148e033806b08ae003c06e446982e633a2131c6170dd61852121c4550a163142026c04d0fc223041bf872d0b5e090c35a871b0b16098c45e8c15117611a422a84f1116616044e788b488d31f84460837f0e56098c45e8c151176090c396804d09b221643fe88331082196445786650c7e02c445c42638fc2230412186b50e36162c1bf872d0b5e01343d288b704c61c5c45a42638fc2230412186b50e36162c1bf872d0b5e013403489cf116622c4386854b0a86150466b844f09da310430986150a5e0f7c078814900f1090e3f088c106fe1cb42d7804d048622f435584a909e222d44e785b3116622dc2a0854b1161090e5be87e111820dfc39685af009a305445d8243116a273c2d988b3116e28bc22a85410cf6152c38942438fc223041bf872b182a22ec39685af009a136442c87fd10662e8445c8a910b16160427888410cb222bc33280b0809b22c4002c04d115e2df445f87e111820dfc42c87fd10661c3445c86730e56275439685af016222f41318b25054e1ab435986b509921c7438d8469116e00142b689cf095a22cc204854b0a8100163f088c116fa22fc1bf89d50e5a20cc3fe88590ce61cac05888bd054e1ab435986b50e3a1c6c234858b027e0a2c2d788b50b0a12ac4bd811311560d745b58a5308221c04311861f0c4a18f41a288bb037a090c67987a10fa601fc00244698b1604fc14585af10b21ff441985b30b76164c45a895b0b0a25ec3af835d1155098e3f088c106fe1cb42d7817902ea098c45b85b50b6622cc45a85230a85098e0ba81790fc223041bf872d0b5e26ac45a89cf135a22ca058c621149a1adc54886d90c6e294c09f826f0eaa1d7c3ea895b0b7617142cb404d8fc223041bf84691166273c45a8661116e22c42cc897302ea2c944ee82a7009a1ab445e8c15143222ea026c7e111820dfc23488b3139e22d433088b7116216644b98175164a0a2c4ea883310b21cb42e4895b0f3a1e3c2d7858102261c3445c80b10d6a1c7438d813f0b2e013425f8d1f0d3233e4455835b115a0e9c45482cd068a090c13186250c75347e2648a97095e144c62584090dca120a4b9c5850fc22304305c37f13e102c623488b30cc222dc2ab87e111820dfc23488b3139e22d45be87130e5a16bc05886b51a4e18fc38d88bb0cb6162c4b989dc81632df43f088c106fe1cb42d7871308d222cc33088b70abe273c45a80b1117a305445d867d0a26196c37989dd0c1625ca058ca730cc222dc3f088c106fe273c45a86ad0d560a9c25584a3164a05e40ba85850b3a02c402c809304961f4a512c12306a919863f088c106fe274a24bc24d0d5911a668f854d08d22df43f088c106fe0aa415386611176305445e86ad1a4e1c4a234cd1f0a9a1544592817d02f21524512844d08d211c445d87e111820dfc60a88bd16fa349469386490d5a125c1d187490de5347e6918b2502fa347a691cb7d117e1f84460837f10b21ff4419828b05520a9c33088bb182a348c45e88b70d5a1ad469388b90cce266438e871b13aa1cb409f826f0b2616ec4bb4d23854e1f84460837f16fa22fc60a88bd0d5a349c45c8d250cce348a693c7e111820dfc60a86c5117934965be87129a4729cc35a87e111820dfc60a88bd0e1a22e430f86350e361034396858b0a5e16bc2898a9902921852690c6671175347e0bc85429a3b0b1411c4d178d2a122a686c69514ad333636888bc989b1a546664b03861a22a2525c17d12e705d42c249538e8e317a3f0cba302c61f842f288b50bb622dc4a98c931179254e0b187e109e61aac2f288b50bb62b5445b47e182c605f468b8b25115a0a9c1db88ab12a622f43f086ac92a7058c0be8b25076e22ac68b88ad06b629345d147e18d6a31ea3c9c1e503ce070a371c19f0c35058e1bf87310e7e1d0445b88ad02c60ee41de86e282c71cc439f87410f26058c5924793915a22dc1bf83bb076e1b8e45488ab059a0d6c4e6833f0b1616340898d0c82c72df445f81630f261b8c457867317451b8e5be88bf08961b8a3c9cb7d117e199432c86e39176199c5d1416397461cc43a088ad0e7e22dc5be862f0e26058c45483b511560d6c4e68a4d117a) (ReplayFast.packedGroup 6 0x20bc474485391aa214c4124e219c4238442c085851c3a2a5c26284eb06ee11f434a806900d6312c30a871102820dd402c812d001a075412f8d4c9c4723941c288f89c43387467186951bfa387e3888dec9c3b2e5c21484d10b01386e474838511f9386616086f89c2f17942f388289c2b001c0964e138ba21cfc3098e118b32116a707cb3f1c13339417f4dfd82c637f43328e091c1b1034705cdb51171382620687111c0f246441889149bfb1a0c3428b9708520684022873313861cec02a805712e61bc439f87410bce2f0c2f2812d001a001c12e82ab04061c44197852518d2339a6f3c38111f12aa66f7871f15222aa2673cce7116d372e15382a30511058e32081629b630edc2f2800a82c7379c0b14979849a1ac20b1c16309a210bc34189791bfa101c20286431c0e0dfc20686651b96338c2c4859d02520d341a4805912ea38240de8db09c13353413484f70015372e4bc8dfd080e10143218e07081a25646e54e07876e0ee400585e509ed3816660801e9c071a3434a84289c0317843984dfd82c614a46fe4dff8bc215026fec1631bd337a422d4dfb939a23c26fcc30b1301379600784ab1bc937de2ce80589beb246448e8c15122d37ae0348dea9be7238405d887a92f319044bc4de98d1600924bcc97902c637a42bc86aa9bd3058c2948de89be30d6c4564def91ca273447c4ded809222aa6f5c06b078d20a60058009105125e64bc8de78a52058a4bcc16308b6190c1bb837f081a19946f389791bd5372e2d78dca9bd7058c6f4c45b06ee003c6f2cde50b11379e0078de50b1205f439785e504d2002a6f2c14702ea04b26f1c4971a91058e32081628e2f1c5c0034ddf972e1aaa0b1c1631b82377a6f0c8d1061a22126efc3770d55058e32081629bbb001c2798c6a98bb239c62e88929bb711a42c14dd98fb201625d7c8cb175e226a6ebc06b077d374e2d78dd29bab1c445924ccd999a22ea6e9c40d1b6d058e6e081629ba3339406b844f006d371e2358dc69b9719941bf8db69b8f101422b4dbf81220372525c37f1621058e0b18a4b1b7e0dfc206866512f20ddc2c04dbf86ee371c206866512d6002c414c0070fb620a43da4a4b86ee292c2c04db9811e36fa525c2a30c86103437c866506fe1cbc4bcc5af1b6d190e23c84cb085d0de626586f883b3015402b837882c7058c52580091b9e190c0ec8163152e16045258009076e0dfc38885af0e5a2302321c1631496002415389dd12f2190c0dd49799b9e076403382a9054e25e40dd800d10ae04b402987111b9525e60338011001a10a402a812d10ad07660b1801103b225e43218dd1001204a40be8583152e128c6dc4dd18552372612781ba9b8b0edc1dc800892f307640b18011081a0ddc0d085810d0605f400483b7049e27741bf8c5912f237220ecc1d90d1637126e7c2a70d593716008842d06ee01546e24db1953636c26e6c7470df1372e34a80229b932a6c3328db18c7236c44a241d98022076402a84c51b8b37146e3c17d02ea160a6e2c00d025a161a6e1c3bd077600220b1c1631b831c440264dbf828604b26dec6270ca136ee48c8627122d33a6674889c82c719040b14db98d1607620b1c16300d20034008842d00aa04b41bb85869b6f1cb441a41638c82058a6d5c941124624fc483843b14b9058e6d58db709e63164332840d02c6182c41a4db79b56058c00886650b02126c25484290d061034388883506fe1cac6d78db5906222f26d9cdaf0e5536c654d872b0c7236be4a086d1127d058e2f281629b5b1cfc30941638e22058a6d5c0111b561a4434481a09b571904008840d0cca10b41bb81a100ae132c341869518b22a6c035837f0b0e16041a685af0b9e17946d581bb037a1cb431c89449b57082c1cf8da69b53253441889429b4f01ec6d2c7490df1368e49b85b512492a6e54d89410c4e24fa6d0c9290b6a24ea6cfc641085912ee25d8b6a9b3b25941744d9b80b2366625188449b2f1ab43638a991b2b315c5124d9382f205cc1ab4d9182e6024407046e38e8e1b8a1c8c66719290e3e1c7839112b5363e0f186d50ca12cce3a38b329b1b0e9c1fa4ca38592328a42bc857152e161a6c5c415090e3626261840a99ff071c67f4a1f8a26287a33fc6590cc619fc1024d87839e0b6a6c2c2a90409360e35a86ad10a53606064833484f305dc1ab89a104f209626bfc2f50cc535f63c081149af7153466b4d7983ee0bfa695c6871a5535de15e82309ae735ac2f58d728b2f07ec2cb4d75877a033417e4d739ad617a40034d7188aa0ec41d98cc29acf11541d483a71acd35be22986629adb0e7c1a8426985461be210ec269056208726b5c0d70a9135a61d489dd06320e9c67282fa9acf00246af4d658f221d826b1c4ab0d5535863a083f09abf114c22a8007006d35760a580788027002c00380090025356e1018b4b0a91031604080c48933126427b84cb08152d264e6833f0b162d22670c31b19c103ae18a803b01d5356632d82031439355e27684569aab314437b4d53857e1bda5f4c6d917d1354619089e69a9f0ebc3994d4d8de21b94144437186e60dc402c4d4b83b6079465b88d09a9316142c081231a8f128c02c4d458fee2d3a6a1cd4310fa0c1c43c4d4386260c344624bb38c3a2ecc3094d418b4a2a6269fc35b070a273463d83d507a6163c2c8826d0ebe)))) (q (q (q (ReplayFast.packedGroup 6 0xa84331495792ae3836183830b11291a46005807b18b106861a78691053e0682348c0110d220962701c3790d0a00642038587171a190409181631c1a380c0058e1d00ae132c70c837c9c3b0de400c8407171a19942c381230d56190434281631c1a380c005834b06b216bc20680591a7609fc444c2ab040636dc44488349c07316413f8e029c1b00440ea8e030d220aec0d082888d23387400543798032101c2c38b8d0d56190409181630d220de420a805918ae0d3c122827518b2002a1bcc1630d2e383400582bf03420d3c1bc8c569c3b316413a834e9c1b371c62c841b058a0162701c0591bd3106c3894d81848a0d3a62cc4ef0df11a4600c84070d56190470b4479857e07dc15541a1848a387200cc0190d121a4438481a08033037c7068e750032380c2628e72803339d40b180df1c1a388462c8641003237a434b84791b01316662c857f1c79360673984c51b0239c43e94d819ce615fc1ab824d04a601641b5814f0fa636046ee4e759c1a037c0b186ab098a34ba739c58706961ac2738c5e7025625fc6ee4e219bd2383406f8163130e27e43e94e1d86f2016270bc665118216bc2068db51cd5383632080191bd219947064ddf8e8238626e3c5af1b4f393448e4525947a1bfc32943e18b02161426280eb8246016200cc0190cf61a0c6ef40198cf6037c3418e1d172e2e343328de90d0a068463581631b8e1f4c2148057004637242e7806b0b5e132c20688351b4e36dc2e785df09ea13642d78b97171a31ac022840d1cde298456f85250a5a03841ac88bd003204341f08108803322a41cd8399117e03ac38e80190d6e1af42338849120e24d43ae80829b8f1a0c5cb8c6b081a19944b585e11b8e388470b4e6f89ea198a6e4cdc903fe0022734c22505552bc63a38af09ccb23ec1c488d29c7b09541ab4de98e2237a26d9c8d111f20e246d9488990a61c741c488f90d6e23f2075c853111220bc4428907113e03ac49148899216249c44488a301d702ec0754de99bd219040d086830c82037c73286651c7a39a2736ce6b10622462735cdaf0e5139a62068c6b0fde316441a85810b5e393271ec64102c6037c7328c6b0fde31644b58e3d0012093c56ec34f122a0d6456e4e67994225da647c9171132246464788c89b9337240044dad8ba236b2732c64106ed398610182f681bf037c3848e609cc7223c53688a8952f116c42b8a9700d236e26edcddb0a85398606f8e610d220682730c68901bd397e44c88c9154b07945524e5d8e3e396e6f888aa9cb303346724e578b9a160272aca831159394e05d87869ca327ec45740f585ee03d417f4e4f82760f62726c72912321b4448b4e4b800e1fba048c09100652d365a688ec9b43239c1c288fa92a336844a84e498ba6391e4b085849c8b306411783f293030b3418589809c8700cc01a8c329c83238c2da88e09c7f12a42e7858081bf190406f4e3d8bce058c39d4e3b800e048471cce0900b125be0a2896e9c6f0cbc0834e3588761e72719c1fd05fd38c63568e2d00b238be7048e149c5b014c090806304ad21ae589886a9acb35940e14e1b9c362322715c2cd11ad389e6618e219096201a046c08d0065386e1c088f09c2723944b388d09c1f239c41088d29c13091c3564dbf824e018223fce0f03ee0bdc17f83231b7d03ee46d83891185037e07d80de84e3065c62240df88fe037c13886ab09460ddc5cb8e030a4a1c4423c88ab1c5601224c0c393130137fe12886ac88ff03ec138847f1c061314355447f81be09c46ef847908fe2e341bb852d1b032e34251806712c216140bd85d3012638246d34961823a049c704805888ff1aac35684a909460ddc12887110a5a0dd45928063053e091c37c80590e9204842c2860902a911ae17f82f71b0200ca22dc58102ee161a06fc0df01f714a422d40df82c6258407d816304e2388423e846b1bfe11e4709869508fe1aac39d83770bce15fc388852d06ea0cbc70d8c6902aa037c6cd80931c4b2d0c3e94e1b865e069c08680b3117e33c449988ab11520bac1c088ac9c132d0c03040fb82c609c470d8e2108fa11e4709869512da285c39d87330bce206435683770afe1c44296837501f6366c5a1824717ea382207dc05302aa2d3c07d81a69c43377c1384e1b8d061ccc5cb88189c230be417b803303fa33926fec393119105de0bb8db884e337f43328e2104e2389423e84790d06103470888350b5e389c2108e1b1c571d1c622819d1bb1386e2068e1a9c4f103470885d30b9e20d454b842d0b0e01542d78e151c52386e70d8db69c4b37f471082711c22058c206842900aa015c71285af0cca389a714c2c11b9938962e78a970ba6389434b8587106e385400682bf03ee09741554e258b0e11a470a897384060bfa138ce211bfa058c332827108fa11ac23c86830d2a25cc20685af1c4d25ce70f845b085a0ddc2c3805500ae20dc2348177001a15142f8806b040e369c17e83191bd909c62d7840d0cca2e5c21481a1106a0154259897308d205dc70f868504e2177c70a8d791c49389e71288349c37386c4188e229c4b389439642719536119c39687291b5e18e431a801b04e220c442888e9124e251c49c8b55151a2c5a712c85307263892710cdfd1c42387434a8e290e8e38447134e299c3e338a713c47d08f2184a712ce2511c9214e42988d09c4b) (ReplayFast.packedGroup 6 0x1cac1488299042d13fe363801907b100be44c802f0d26371c34b886514fa084433287b90c3e00b44d3845f122616e42dd895b0eba1d7c3e4859509fe1c7c09c860294df0c6422484451ad220347084a6d8b7216ec4ad875f131716541b1871e90bf1c6c2c58d48805f371c34b86930c3e016c537802e8f73078c36e8c948f67315c6974727898218d2017c665005d084e109853310c1084e039807104260f5a299c5130e8e14cc36487d88a6701640ce8e1c87b31b1c251859b09ad084e039807106fe0e141ec885f06b20d3c5438351049a04ac6f48c73006100be1088ca114fa269c28985f50c3e16bc22f856d005e084c188831511e221fc5bc86e284272754432802d0a26084c48785c912b61d7c0998a99073a23c43a387d91bd23a921cec363190e1c7a109c9d510ca00b42fa85af0ada14c42a88e930b96262c4788157180e23241ea854106b20d6c4ec8449088a237c06b8033174a0ec4543402f90ca187c01689a70e4e05a464a8a6d1732193c2728ba90b96017c3dc843d12ba14cc3d9803f0e0a2db416a8213005e0e72108c6bf17ca349a017c86514fa269c5d6803f06c62db438f82111c9d00b6017802d0ca53a9602c8c798946135a158c2b118f13a4e3a385130aa23a4c30986c91bd11f36027875f0f9a256c27f8c070c0129be332840d14de037a751c75f09fe16540c385fe9d3709dc657405b9d36016c388891893170794329898b05dd3a6e6e386970cca3a6c450893f1d46207c426887118da20c45488a4d038212fc3d7c13f06cb1d543d78a410e521cb436b8be9162e0e341b24ea3927e2a6c332856d0d6e16bc40f884d10e231b44188a91149a09bc0df858b097e04fc3b2804f14821e843e38e9f132a1a9436c8be9048217242dd835b124a24dc47d85510a261d1c3094e9f89c22f7274dce9f1d353a8663688311522293452e8ca1182a09bc25f813f17593a7e3688adb0b5e31c274ec31905ed3a6e6e3805b1d331c4448a4e978e8e287e0cf8a1e9d2b144c2a8861280b7371c34b866500b622f2633c59918951ef63e68c6680b722ec22f856d0da222e46da8c6d134e2a445268995097e09bc09f83fd0f6e1ef43e0804f00b62f72749c7470a2615442e687d91bd2184a638ca9118e22652748c9ab0a26155c2cc8c4b105e1b940b58141003201e424281010a5d3a3e22280369d1b35a417c4e8b8a22016243ac311062621d2541c8df150623c272ace5511553a1e1808e8711213a2606480329d0f028c16d4bc18a9211c42a1455d828e1622173c43b05ce157225cc1210b09118e3ab87cd08c5059e0b384b88c5718ac5e04e859ad6152406c8dff00653a0e18a88769727078c5c944b982be03b2231c46308ca12e42804185830a25da740c8930616230a73fcd3b1ad939f669d85870d520d5213dc27b069d39ee69185849cf3048c1be45f78166243c29e85f7122d39de2bf8e758816018a2fbc5f7121d37766ee89869ce70b041554db3876e0ee4592496b9b6625aa736c5e50e6138de1ab82ab02520022321c12b0c86261a638c58b18e138860958987176a0d442c48d231bd2054c26385ac9c3b37a4240c6190902185a70cc15306a91f8e00387e29c2f0024703c00b1c95380e1268df79a9237a62cd8df69bcf154c3714dd399121522613c00b19ca309a0aec58b1a461c7c2fe826102b92f661d08bd89b8f1c340d14db3894a0192675c4a5001525e602b8cea8c8716242638c570a530d441aa82a704b111f6141837c82c7002c09485888033006429481630032134406f8683085d058e33d80df803213440b18641085a037c671859d06ee1624007842f08fa190c2c58979025a05ac30d87471a7925e600c84d102c619041bb80df19c6167402c8979081a19947034c8f991e36ca41dc83b1699367e0228e369a7b37ec46f4b8d827a290256ec89903ca2322444c0370066151a27dcd3b06a50de647189cd11ed05760ae84fa81bf0064268816301be1034332864106f210ba06fc95901bd058e294801881bf00640b180df09a2367c344c57b176a348a340c24906ad06862ef85e30015006600c84070d5606843408689081a1994384870b1b6a24520d0c019080e06842c0483585920c7c1f6482f9a7a185220fc33505f10ade18588c88343006420386ab0342003c2c3883700aa10343328641056e105c1bcc6831c0d0ade15b842e8697379c47242b78cca1034388834a83430064203858702461aac0d08b8d0bca002c320840502c60adc33182a515ba1034332841b069e315c1a5c8bd105e22e215bc641081a19947038641081a199420b841b0d2e016415b869118ae382a0d0c019080e1aac5c685870b5e058c206866503421bc41bc867b083e0d641a5888906ce20d2444c67b0de237a4203858706960d645c685af081a199469d88358e92173c444800a883f0de434286830cf61bc409184050022058c332841f069e380c02b825908cf0a94331441f8c9637a400881d50b5e103402c82610512091400584d90b9e374c41a84670e520a7445c882f1046242c49c86df0fbe020a1bcc40d0cca0de46e3883506f216bc2068665083e106c736441f8b5e107c701c711085d371e1bc8e168d2309147348288883f105c7264379883e371a0d0c019080e1aac2c38123171a10140b183790d0a380c0d08c5706da0d9c26586910df2)) (q (ReplayFast.packedGroup 6 0x244c46f878f8cc22de2373c435016200bc27f872d06fe1a9c55a88de8d4f0b24192874706e20fba27fc51109fd10d6058802f024e1cb41bf8e250f6502c605888bf0e2210d22bec5930d7e1c6a21ac0b11235049e3648dd88163371c0178695041e19942b68127153602c44378849127e36bc48389411072297460a829909ca2ea421a81690eda1e3c3cd87970d4e06c40f58393052a1af4132871c816315f4093802f0d2a199405846618d822c72058c0b10e2222f2058c5af0d6e31c43ee86d10dae21c442680b1121115f66e38915024e199448b891910ca203c75043d9930e015c1b681cf0512092412285850b0204a4675822f80ca12ba093cdc70d26049c54c86c90dce1b9435a885f0b5e00bc332822f1a4639ec2c08145028212a4388871d115637c40028e44845f04cc2d7822f0fba237c38e871b06ba244c2dc85bb0b26245c41f88651ccd08be6f4861902d705042c241278b5e371c0938d6302d60f64691822f1cf50f666e3816b122908be2c084a300b2047409084b90f6905ae093885f0b5e05ac6b18d231cf616042518059023a12e471686ac82d722c409385af005e0f64117816b0b0a16040908d4682d719946b185af12261fbc48b883f10ca203c25c8bad0b0a1604478817502d6128c1b889c489732b046ff422f805e1a5442f812707b2358c2d786650b1608bc38f871b04e61afc46f835f122616d42dc85bb0d56128c644857d00b2054404984b91b4621a440988431ccd12e6065856b0a8108be42f858b0e3e19940178695024e0f6438d88df06be1afc13983590b5e244c2dc85bb0972071c6cd8055028e054416d8589064a08bc6d244b98f9e009c01880151ccd0f6600c85af07b237a402c84b90b5e37a4639801907b201643f78ac118e600641ec8dff12c2198260dc7471361049e6e381270d27016c349471789562112093c5af10be049c2d7885f18361c5c13086650b161c4438f871b0d7e22dc2dc85bb11560d7c45d88590ffa20cc733471780a6015c2cc89ab18e6392438b812c9837217c2d78d3d12f2049e63980531686306c2c281270e2f382438b4d3d9a7a217c02985af1c22161471f81271c5d38462d78c7300a62d0c60dc061183534f62c58d3d1161378e195819f07ed34f6017885f039e0b143a68de30512091c5608d3d0015378e0e782c500a616bc3a682890496091c6f18e050b1212a40038d3d9a7a1d1c0cb89b09c0b049c5608e149bc7011c0308065003e00d44e68231064a331a42fc5af1bc61b2435a885e9bc700bc34a8e051bc616bc03c8b430b5e01e46ec82c5049a015c72787d3025631bc2c483691b49378e2d785991bc538162d78e051c2235242d78e4f1c3209541298e1d0b5a128c2c4812b0fdd38760a881230b1212a43f78d139c42344c0034e199c3238742d64e1982463862727c4ab15822f2c0b14e2580aa366a70fc15105b5369625480a91b49387625186b09b2b365402c4e1192f231cc7084e058b5e00bc70288b09c23261c5a187ee9c0b37646fb43d98a220f626ecc36d058a09346ccc1cf0511325663d88fe98cb246c417c711117d00be017882f117d2fee0958e2113920d5c2f18253000d20be388882e97231b6c21f864e807f2e4401f482f805e246a02dc711117100be6e3805b005e22e203ccd231a9100be388802e80b7371c34b805b005e2f9441780790d921b943738a991a46319438888bb1b8e1a5c38880491a4619944558bfb024639f2632c6b50aae18740a4852f0e22103469388ba80f300bc03c87cd8e2222ea03cc6651b8e1a5c02d802f105e01e45fd87cd0e220124449872d06fe31923e6c6651b8e1a5c02d802f105e01e4388804917ca2fec22f88590e5a0dfc64a87b90c3e00b44d387cc98cb2f946324c9591c6319669d8d2e8f9b29f410889f7151a1f325fdcbfb0e22223a5fdc61f08be1c4439486db0dba269c42c802d115a1cb41c6895b0eba1f241088a7d1d4622da572c58b1a461c7c1268ae480f300646e386970a26155c2cc80791c7e14bc2e685d318ca37fc3558485095615fc02180f31c092f9636384a30a1e10842cf84d6905f371c34b805b005e16bc03c882f0d92348c6a48e1e975b08446168ca114d920be6e3869700b600bc2d78079105e387a038c07100e60f5a417c05b005e16bc388882f18e6261c7128d48905f125c69140798aae16644d58c4b105e38fc63986e50e8e05040b580191d2201e46ff852f013a00da017c02f122d2e96003806c8427128c28784d6805f371c48a8899005e084c4358213005e371c34b845f0cca20fc407891304222a3453e87b913ee1f325bcc1c5162d2d1e59b8600852301546cc42139b8e016c34b851309fe084c1808311062a23c4458887f16f21d1c1b8819f188a0fdc1638de88427016c6e386970a2613fc30f802f0cca269c01687b904261734432829113ee1cb4478821114fa1d1c3018133162e1d7c46f895b02460e6c73f88c88c072a646ec453385820e8430383f285232cbc3dc861f005a269c48788df042229f45aa872d06fe0e344ad875f02662a6402c824d17f62ed2109cdc700b61a5c28984ff005e084c148853311e1084e28984ff04250a463328b2f0f72187c01689a70a2613fc46f821114fa27dc396837f071a256c3af8133153201645a18bb5049a04ac4ba87ee805f00bc48b4217968e) (ReplayFast.packedGroup 6 0x374a036c58b1551011e03680470dca054c01687a50e62179442e8b2485231ccc0164153808e1b24016829102a617446fb4153805a011c37282911532048c4bf806d092e1cc42f285e702a639c400580090fdd054e2f385e515f615e41a88997076e36c40a94497808e2a641488123005a1b2403685a100f225b42c385e71ce212ac59283b713f2018a148c0470d6a01b4109c8ab014337c438e4047808e1ecc01680470e821e94109806d014225b459281d58e822172050c02d0e820a443d284b90b321684301885f0a12200c3d28737075a37940a94047892e00b40368213008e028440185e70ba21794148801910d21a5459284b903aa0dd46b1806311aa25046cd48d586ea372c39948698d2e02a437c82bf164902860168731008f084c00c806d005a1cfc377849706ea23f434b88690bca179c2f0872f0972011c6b18c79164a018c46a80590242028429781550ad203f404948d58de224e41238e68808f179c2f2858b1a4615e4553804690d3125c3778019005a21a4639896d0b0a31e446a4047800e002c02348fd805a01b424b83750e7e084c00c869511fa17942f384b903aa200c6b18b2517ca018c49c805912830484050852f02aa156c0d34939848e353247ec21317ca125c016886918e625b42c288d592c212e4718486980da125c2c58e5c892f084c036802d092e348c6a48e711ac6179c25c87d290bf1cc42f280a88f67329c016421380da1c4a0a9c0070fa501b6388802d02a61b943748a990d921b1c10987a506e601b419289b107de05241d682db038e39b4703406d8f661e940368c9103a632bc35984a9001221461d68e7280db0dcc3d28a170e6639b4743837f075a001c03687d519922e0c3f547b3874a1eca109c02d02a61b9435a82130fdb237c2fbcc7b11e1084e36386c91532048c3d98d9512fe09541dc87311cda36c4725415390a200b40a985f70e821e9425c82130d2a0b2437c87ed00aa25b405447ed994e1fb23d2c3af0bce1cda109c02d10a217dc00c81530d2e084c1b888d510be010c65380531ac61e94356485f80a60c9c051819911f917de0a9802d10be24e402a8d630d5a21a434a897d0fde027c71687ef0b0a024c2d785e10bed21a601686ad10be24e46b1805502a60064428894112fa010c34b80530f4b1e944344941927200b4356885f1ac601540a9894112fb12e42f38e469283028c02982571c5a018c04980c9122e23c472f88de90d300b439d8733138620f437788689273217c0a9802d0fdb366c5a187ec91ab00b400c81530d2e084c02c8b4310be1fb656086ab1c1212ac3f78e05000e179c2c24047808e27343f6485f82a600b442f805500a6048c3d98d9512fe0ee435582551bba12ac3f7485f9b3609346cb415390a200b40a989790e82217c35686ab0af21cdc46a87a491fb1d044d882db07e2074c46ac3af0971217e1d287370af625a20a9c58b10a200b40a988f0909b0ee46e28e0682a7273446f885f00aa051c0a98d2f12fe2b0442683b91c0d21ce065803290d31594242485f92f2366a428cbef0059213612a8a2490930a0c13f82309087157c19480a303360faa411c7f700f11fa60f88d768f9f09540dd43438d6a3732124c2490396353208bc33d06860e0c08b402d805a1ebe46087178e222472373c1af19ed1b4612683548c0f0a7c37c44ff944a048c21ac2a706a10d961608606863723ac52488d68567002c3f4429595322a9a10cc00d0155068619281cf046102c63b88294805f0c7c655880d1c8500b63328dc7005e1a54058802d034236ac54d821910e2213440f8909128e294c03a8a910f5e293210cc21913ee0d9421d8769016607bc4d3806f14ba27a43968b95131a076c1bf88d505fa0c6c666413b82760aca1b2cadb124d086656d890a834300b4058802f0d2a371c7268e6b0cca371c27f8a9b034221c4426881f1212251c49b8a8d14a601d41b28a4c834319946e384ff15361ca439689f70da21b741bf887310a2208c485893900ea020c3ae81570736301c1c688d50c0223f418f880d09f228c465581db03ee00d44f48b3f19d606844c240758d8218dc137871c805b00b44178434805b371c0168843117100b610c8075016210d43e686650e2227dc30f802d134e21ac3968211116e1e3c455421980ea02c421a802f0e5a0dfc388815d0dce34420aec219115501d603a8843109210d405886650e2e22ec394872d06fe2b944fc829d0c3e269c1bf815d116604ac6358769176a128c059899f00b11c5e396837f15ca27e45fd87170f9e12ac6398bf303411c5e396837f17f61ca44fc829d0cca187c4d3815d805a21ac45b87d302ba12ac5dd871690871c4421a4075909210d40588dc7005e1c4403a44ff8b3217342a58e5701bf32242a040758d2a166406f84ff0e5a0dfc421854b0ab222ec394872d053a13fc2fa866513ee217a037c07500de21a421d846490df125c02c485f8c3e00b41bf820f10b222cc43b843b0ed227a455980b302ca076c454805f08c630cc3d380e701ca22b46978c2d06b20aca06fc0df172e2eec54c4849805e1a5421a8711115d210e2978d2f12fa34ec66e4435886a246a373c31f05921a5427f874707ea0fbc0ce8197033e0164301803d0506142c11881f7167d10d64588dc7122a245c21a80b10cca187c4fb86e70422269c016872d10d6))) (q (q (ReplayFast.packedGroup 6 0x174469c8d290e821cbc3888beb05420d5c1a781231702219c6a4c0a90ded351e4a686b7128534f63398675112d33be691859f0af6091415d80a919de0d4a680c5e51a0134e65508d289a271cec0ba8b8319ee1622688c3bb12e533ae6768ceb195e08ba4e3c5e50bce002a3e9c5e502a5007e003800b003d08ae0b5822b0fa62c9409585e5138d340622b865899ef102432c484b8022002422b884a99e7018c223865899df258437b4cdd946600225a1cb4306ad0a86150865a999f072c6ca486780aa219a657c4f114c132464ee865a98f30b0403e4c718252305a631c45112bd3126005800917e5310627886588cef093436486ac84ff38dc1a7835704fe39e2338c6770ce2241a11ec23d055530e64918907127e234471a889e8ce319c449f4c3580f609d413f834e9867360402c4c278d8a2f2a5fdcc0707a92fce01b80330a912f761d08cde857f0afc5dec1f7047110d621a835497770ec466f4bad81b233925d4c9190d6e24525cbc1d710d12e0e2c48cef0b090c0e181888e97030a1c1be4a0d81a228325bcc4d3085d2c1e5838e9a96b30b443a9416382d600246e281628457179c115452998ae016409185289697143c2434a93967e339454987ea96872ed412c4b41870e257258ec3b902c704a471e80670bce08ac2558162909b0edc4264b138e5a0dfc4fc4ae5895609540304ac19532373255acb7d12352a9e4428a6311a101f637d807d0de92a5e003800b00121f5a539c6c51b9d074616181d1128118462af85130c210b9e33682e684f305f413c436f86de318a527c2eb017e02f46ce4a318cd630d23c1cb130f0528960958d1280e701cc62449fb8b32160213cc06704f1269e0f28cf28c13199c65043658c120d9201fc5e5007d1ee633587b88a5714ac54b499f8c4e363a4c6c5e118810a5602982948a9f17742a741a1858606824c2cde518e5260e0be8db092ff080c5a5483b866e20ea25ac4b51d3d18fe035863e800b1c44002497d896a2f72203c407187125861438a7292830cac667438387062d020c1c5b7030617f249cc5b515b523f63628ac08ee71dcc48748718a36293a434c23b046e0afc1064863851a1cea0a1c91311e22dbc43f40ab91e221fc70d88c9121e0b341828982811f023c0a180aa8ce319c444f48619c262512075c00701d5208e0168709005a1c2e38588b08f7706d401a479f940a226a3c8c7910a851e4e6fe88de8f23150464486048e4f333446046e78b36126c2c046918a220dc2302c581177a1622146c0691bad05865ac816082b30f4c1ea828d02b21e7a25fc4bf0e4d157645c861f1175153e3a189ae89c7066c30a44819bfe38ec03143d982de05e40874297864a071c16d429185860fb2038c071129109261dd873a84570ee47108060805b00b40d1870d005905ae5e58a99024625fa01fc4a9007e15744b641538952208a058c36d049100fe54c8ac0805b00b401f891a80e32a9446b404786b631ec19e86b5170100fe417802d808e00b401f87411cda20442f38733075a385a037c2cd0e0a146428d898d12ca16dc3b440478e2200b401f87410e6217942f38b25075a0a4201fc0b1122a054c0168047007e01bc34b8d0102d501be0a9802d008e17d401f8e010cca15b434a8a9100de293435b8c6d10621f74038406f90e201bc4314071897e09bc09f8b6a808f00b443480b1008e2a6c332815300e224542d7886b0bce17942b68a91003a162c1db8db11b8a37743f741538162011c48c40b18e2202c2075c00900161ed2058c02d007e21a403885e70bca2a845924071805a1cc401fc869008e2a6c01686650ada1cfc03885af0e5e00fc388886b1232245400eca911062293435b8c6d003a12fc1ac813f04de0d3c520823d0f821a8427186a4807f22c401680710e5e17842f385e50b5e1b9437886ef0e7e21a402386650162117c45c88bd090222ec6da8a4d134e12fc09f8a4d18da09bc6da886b0ec222cc3dd803e81632a6c01686650d2e21ac0a988bd117602c440d8907124623444fd843b172a1da4369898d0ca502c63328019066e2a44058858b091e135c2c380eb0d2e29341ac86911649054e23f822b176a0d441ab8ce51a460df4152858700aa34e400784ae80e321a40238a9b02a60f643888919122a1a540168c010cca20c4548801d097e23247068a910b1629343328c6d04de04fc1ac86b7066e31c42c0848f0d4a08f40d7829704820d3c3d0837f0eca01c443043d990d2011c33288bd066e22e4240858b0b02123c54d8db51176293435b8c6d18e2007425f813f0d4a09bc36a88590dcd054e016886918021b9437880471536199434b860502a61c441ec854f123224545488903121e20c45268c6d1192294c00e813f04de245c432876108761e443c9865291ab194c17287048a9f26244e185850b020edc1a68c27093636520a9c713005a19944348605130e1cfc19b8047153616142c08129091e32240a988bd117202c654888bb115e21643fe88ad116e22cc5298a4d0d6e165421d83610d4a2904058865282a7054c2a08c010a9d1816023858b0c0a246454889148c0b162c0238711117a120654888b882d7144c2e884811b5a157c0b5860490d3011c301804710bf1c443f047a591561e9405047e184261ece45c87a58d6e22f2301c8df122a246435b85f6892f1f8439d41539782) (ReplayFast.packedGroup 6 0x178400c852b0cae20dc519814100ee107c0fe88a5128625243358da883fb314c70540778ab601dc0858c3b00820cba00cc0130ab6179c2f285e10e120edc22d8123049e2e041be8bc304fe006415d81fd03e21bdc197847b18d101f62f385e5164a1c340ea807d066201b220fc32300820afa198c68900fb075403e87e083ff19a420f407d8e1222fc38480130bca179c03e852f03fe00b42ad83b70b5e0cc421a8bb506b2219c40c84f9117a293449a8885148a23e2198c5e1002601f4297855b102a0edc2f385e50e120cc423f841e8663004c2f285e700fa14bc0ff83b70ada0cc4031824f04fe07c413d43318026156c38483310afe00b41db856d0022102c236847304f61bc45cb41ff88e2210420481fe80fb01f45c28c43086901f61db80a500fa2edc21a407d802615fc0ff8709117e0edc2b6807d04f722e462988591536007445e407d8e1200b42f08527076e179400980411772143c03e83590f661c720ffc27b143207fc03147d380822ee23daccf105da22a23d1c01917d61ab23a2c7d3163a001a390c069095233b2338c955117d19a61dd8d788b3f2c0c43b44719c4e201c2388a3289af22dc43b88a91166135c456456989e210245c144ff86561d1226bc189060a30c213dc447081504b6021848680fb13fc61940138e22004c24b40798cee01e200ac9210cd224d2009c0150ba21794096870900262a7c016827a8027005438485e10ba204b42f385e5005a1d0450b827b00fa1fac54b8cc900260b24336843b174a07944f4870d01d510ae14f86ac84271ad41094015802a17942e8812d0e12179c388842b005a084c35a8b250d561ab45b8829f0ded10ae0b58b2483230c7417c41838ab21e8a0a7c2c3032101be16281cf047500c627c86f6804f199c3368906802b34e42e885e500de167c0548d230b161c2409685e7005a00543f1827b0576053c47f86f711d60d6c3904015825a1c2401685d10bca01bc69180150e820b1c03e4015825a1c2401685d10bca01bc2cf80a91a4609842d0858b002a0aec0a786f70d962aa200ac5d10bce17942f085af138e33240098007152e00241598cc70cda10ec3ed8015004e00c40f780830da61b540c1875c829f17442f283b719dd01be384882f025a1c24016814f0bc217442f385e50b5e10ac13d89c71992004c0038a9700121f54159843b0cda1f6c00a80310c4e07bc32986d300de285c3f5442b8e1a217c0a7c709029e20ba13dc74118f1053e653814f1672215c635870d0e22048c206812d0e1200b42e885e70bca09ec05480590852271c15d86f70d6a22ec20dcd27117109ee206841b10ce116c3da87db0fae19cc418414f8e1a17442f087090e2204b401685e50856179c0a782dd1526135c054881900a60aec13d44d780ae219c26b414f8ba217843848711025a00b42f2842b0bce053c29785690ce202a440c805304f62f0c15d82c519ca367a40cc5e500b21b3c09186f70de6161c39784af06ae0a7c4e346718bce179402b8867164a135e2f285e708b60edc21a812b1031053e09685e10bca179c38485d10e2200b42b686710152053c02c84d704f60b14197414f8bca048c0a78587086a271c25744d7815216bc02c84d7008a0b1413dc07d0dee1cbc5c0827a8ce304b42d785e10e12174401685e50856179c2b6805500ae219c22d867109ae0cc404e804d10330d441a7857f1cea0962338c03d003e027473b843489af22a433880a900b2135c3788c5289af19c4054886b15361bc46d984d68de30b1411d82850ded19c64358a9b00ae219c22d8b971b6619c426bcc39003a251c493890b1c6a228a22dc009049e37141a742a18e2239720a9c5e100d611544318d6b19d504b60968dc1138504b6150812d0b3217444d5896d18e61cec0ba845713ba198a096c2a102a604b439d8731130a00fc22b86630cb2277415486850dca05d41de86ad1cf6092c102412d8542054c38485e50bce135c40181d5164204b4144c2890956115c33189dd054a1ccc37286ac85131acc40c82a70e65088616183ed04420a22150cd390e1a179c2f28153054234a422d858b0695116e2f385e5054234a40ea87090ba228540a9812d9a0201140078cf70cb2196c22d8587080a080c297812d1b221c4419785690282041a150c5e50bce212c0a982a10b160d2c4e389828697075455442a18bca179c6ea85e50bce0a8422b870902a61c4445f86851712198c678893303b6277415287330e820d2a150c7090bce054c00786570e220a8445f46578032215c5df812c85431c242e8800f0d0a17942f3884b02a61c44150885d19b21ccc03b82a90cc6102422d85870a5e04b42b481411b3d0a8634285e70e821bc43978b0905422e243318cf103b60a941a5caa90426360c38c82e9117a29341a542a1801e102432b8587055604b4029825c82a70a840b584d702a61cec1dc8cc289af17942f38cc285430a8469c446798c6002a150c2a10cf617942f3884b08ce162c691857909ae1a244c1c00701d62a443ed4689876e1a2226bc983138e1ccc12282bb0dca0aac00c86570815119e2f385e51096119c6618aa100c61d040958c6b086a12bc388886688cf0a844c189c70e661bc437286ef09ae15fc204846706ad135e00c840b0b0e135c32b812316020162150c2a11a73370439d4a8983262a22150c5e50bce)) (q (ReplayFast.packedGroup 6 0x1da0b0c0130ad61e4203bc01d00a2007c01f80770e762c740b0414b819e2f4a03bc051003e007401f89c302f205d403b89a4807f001c624401d80262ad401f801d00a2052c0d8c4a90e421624090884482c72d3c32d4159875e2b2a0a5c051003e00740a58013007e1cec4c28dc3077a392a0a5c013007e007434c801f0ada052c0ac83af1c2d05662b68013003a1a6401f81630297244c0a588df119223c470d835b02b106460dc8204807f007401f8190834731344a081b50419058e0288aca803b0074028881081071d84520875302c602f45d3401d822e007400981a30c05007600e805118010076009856d003a237c70d8082803b004c48781b10026014448988f11192068c00e41918026007c028884d18e2385a00ec0131232245c2b68915003a0cb45488667109a04fc0c841b18026007c02881b110c61cec1df86030cf6344a0d8c013121e014439d837f0026244c48c88f111922134183839d036224540c88a910cea19cc2c588991206261c4b581f51a5506c600981a2832313640098919107e2194407856d122a0cb435b8a910c4220941b0858b0b26261c4b5875f009e29040d587c710e225f404a89950f861a920b5c0cd0321058e3ae874b017a30f208bc0131235007e028811700260924220801f121e270c0b0c37f0026237c47888c9059a0d6c5a44083901e219446f891911e223241ad82cd060e0e7438e86bb0d7a0cfc0b082ea803f004c55a801f002601442b681170a62203c432883f1226245c46f8441049223c470d88c906b60c1c2fc814b0c4e020a0acc3070bf1045e0288c54812b16dc5eb401f802614c4033806b00a21cec62a83ad0552025433e86030e760aa4033806b003e28641444095801e198c2048cec80a301442f285e70026385a028c09500a100ae0158a94812b004c385405183aa0254016856d002616bc2f0805102d62ad40ac83bb0bce203c432883f1226243c478891711be0d6c0b18117087e10f454689cd18f6164c35a8d6309721fbc03f88b119c21c3c44c891506220e0c51841638cda199c3378903122a2264362841f1aa621fc27c8a44822f004c2f0890f077616bc29b86ff022d056634c814b921e23c446f88c906b6386c18382cd073a099c19e833f155a06c45b08158822f14f46128652812b004c48d805102d617942f0801311e2237c1ad871d0d6a1ab404a8d63054a286422b409591e2198c5c481db1192386c1838aac80a30754028408b87de0fd469d8371050e052c1bd405180261c2c2f08013121e0144009808b0b5e15b44078865107e244c48c8dbb11e2245c46f808386b62a3463d86bd0d76290404a87050a6e0b541698082812b1e04381851b10e208fc08b408b8026246c00980510ada022c38783b7003b219448c8dbb122e2454333801c8117004c4584083887a1d2a03ec027121219cc49f40638e1e2452028c0130346004c028806300da28cc6798603076e04ac4f98351053e315c28786f712c2132463540638026180c2f08063040632e40288d11063a148c5c44063876e178459080130b5e246c4078865107e244c4878919122a240c44c88c90c4234f435b871d0c6e2a341ac826f037e294c5ca835101062f3c089887116d202f4168808a80a3004c3894019855a08f2009c0130032174439f8c6680331c4400c401f80ce01ac648873a8033125c2f285e7003e0062023c2c70de9007e0ea8dd480331c4400c8047003e348c2bc8294808f179c2f28b24803f02541ba8013003e109420687090b5e01b400c8be500a23364678807d00c60294399837f05460a9c6e78cfb0df61acc35a84f90afe05540c0816311d6011c47f41639176349c300893480c700640098be50e1201b4028807d012a0dd400f84170bce069c0ff8063042612e203eca9900b20aec37a4051812a0dd4009801f082e179c2f2801917ca14b403e8051034e07fc0aa80630afe094435940518e1222fc00c801317ca01f402981f1003e14b404a8375082e109438485e70bca16bc036816309721bdc24086ad0f46018c0eb84f908f605546608051030202cc064823512aa1ed43008ce882c7084c04ac013003e105c2f2801902c608aa00fc0191006179c2f28b25002600645f2801f00fb2a6471c401f8bce00640fe81a7003e0dd42f0870903fe037403e837509ae02540aa857f04261aaa0ffc12116f507f6009855b0a5e029454c8e091b3507c6376842a803f179c2f285af0e12004c036801902d6058c3a289c70566331c00f8037090e122427c855b148a1f4200cc711003103ae1de873a80ef15a42c440198032125a036c6830059006638687110bca179c00c800703aa006403b85e50bce001c344806c80ef17942f38019000e075403b407d877607fa03bc5e50032179c00387e1001e004c0958c6b076e0d44257850f0992377c43340198e22179c2f280130e1201f4206842500322a7c41480eb0cca199c6948cc88033004c03e8417084a018c00c858b1a4615ec1a583b70d0100660ea807d10ae044c009841700c6109420687090bce178400c881500ee195c51981fd03e223ac6a38c9483fb0eec71941f199e222ec55488b90cce349c41888530e32263a03bc8570e12004c21285e70bca15b41db845b0246093c1ac847d04fe37240f8827b129a29344a1401980fa215c009841700c6109420687090bce) (ReplayFast.packedGroup 6 0x15c2159c729053a1cb2151c32b13810a5668d82388523236461f88ca85130ef411c4287954e248a141c06b078909fe2d98b2e84f700ec231425b8d8a1ab2128c9f70db6139432a42499372012205ec1e5061619bc328870105da0ba40b286290caa2e6417380bb017a25743a582b5172508f62bb84b70e3508e659287111c2d08de5a28b8b0bf908be2898d16845b0b245f0422185da0bbc16882cf1681087e2d788208197033c0658cdd0065084e29f865883ff19d463641d78b6a16c446c8013119906c66968ce4834724740098184834331844624185958e243a07dcb4d107603ea0b0caad1be60bba0a9c8c90ee60bba075c5110de503865da8cdb06a1032659482fb05f217642ea89dc814f3104257406187a60f541578184806f05ec07e403580820cac12882c91946250459f8193006a0a1413b828304420f64420846d0de100d6020800705920cac651894103ea00d451b825100b2075c01b87bb088e19fa01bc32b013203aa01ac05500ae143c0eb86cb0ded001e195804100c2029c003868704a233fc07080590592328c4a08037167e064c083809b006a111c3dd40378a1e08bc11f400b922a199c48b40078016156c2b0832b000e10c438782c9189a076c0ff891a800f001c04d80a70656010434a82c9047225040da8034800f029c01b800700d60184195804103fa2b8434a82c90a06002424389b907be054a053c0610656028c0cc8ae0806f0184020832b0326041c03386950592250400482d707522a22004c32b0345001e19580410012026c00381fd057a1a54287823680131a54020832b001200d6195804100de016419580410592143c6268487082a00d2005c0610656010408680c909fe026c0c98161034200240d88037042600dc0d0806109fe064c020832b021a029c343870f04a2002c66942138d2a2ee424484cb00de016201bc69500c213fc020832b021a026c06481610342064c00481b1006e111c005886d177221a40e7820d8a1e01620d8c547088a22220d0c06100820cac086809b0d2a0cac02082c90a1208e44a0848b036a110c01a41618082343403084ff03260104195810d0136288407e80091d1e010403084ff032628840b04009838e1fa400441618a8a03f2096c445088603f62f680130be103860e782c30d2a2502064c32b014606641f540c783420162030c69500c203f402080c700d2033c0c9870f195203240088cd4819303f419580c703260fac03080cd008205e443482d71389031e03080fd06560104063821301c23394224844302c20034064820d1335038607e821300c20cac02082bd128208e40e381f7025a032c222853f17e5031e03080fd06560104053809b014603c40d8808d018e1224221844519ca038415e8bbc836300440e3870f141e00240b0844919a5031e046841506e20164161822c80c303f419580410d0e09440308ce50896084c04d89e5136e0382030c6870656010467f80fd018e05e40c9806107d6111c051848b0912132c1b8829100b103f6195804103621a1c67f821f00d203f41b8823d0491087e020832b03621a1c12880f70aaa156c672844b04b60dc413d821f05b509ee343825119ca112c3878a3701c2003c2168aba84b706c43438041047a08fa128c1f9057a08e2124c0c700c2111c5a540fd81ee06c4343832b008233fc07e82db04563394063817900c20fb4223821f843e197a11fc44b0a06121a11ec4d3059211da11bc487045f134c37b41b181fa0cac02082c90d2a31344a081b5045a0dc402086950a1e06c424384d305921bda116c22b04720fb417a820c845701ac03382bd047227741f64213865601041f5848b0912066426581fd86e2361c02c41b1865601040d880cb089211140678033142233920d8c32b00820b2411c8941036a04b428a80c903ee33942218160825b083403580670259058601980e102b3071c0f9823682a7134c37e412d88b2045e00780e081ff05e41e340eb818e064c570403f8a86033c01f40db83b6197203bc2410d490196182888a80a31b2440586f4804b225418a887c80272fbc009401f875a0fba009c0510e7a004a00ec40908ad004e08b801d003e014403b80651386036c1d581b101d6208c07f8013134a26346b980d105ea126c27584a5045e058401281bb04b609d436686f6804b191c0e4812c802701444e183ab036203ac4118069003e004c22484f1089e13b467685810b1218144bc802502421b2c37b864900f608b410f82fa81ff0194028801d00ee270c06d83ab0362004c30140eb80d211540a9849b1319036e028801d00ee0194398874101d501960288c01003a01944e1870f0099019603b801d01b612a44e48c09132e048c095834d00ca2a644ba40db803a036c1d289c281b7007402881fd0a8226940098ce300ee01a400f871312be056400680db01fe03dc109849b0b02133427b421398ae0b6c5838cce83fb07f40098077003a007c028843109e2113c27689c30b0216241d2802d12f2048c1a681590b5a135437b807b0e26071c0dd81db03ff245c39c891483fb004c00e805119c601dc034801f159211547368467074a26942a08159001a198c0da80db0cb21c4c07f80f701620b6c1a487fe82b3007c028801300ca261c4bc82590c862bec63740eb851a270a03bc01d003e014401f80eb00a2007c00e803f02b2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16d415d415197d6341c37b4115911e2df445f8115117619bc45481e510ee22b418188590ffa20cc55288ab02ce22d400988c1077a1f4454582510c8633341ce82b105de27fc05b85af05ce054445c4167915a079442c87fd02ce22cc05d85170a7602e41104167915a059c2d782af13d5059e45f8167016619bc0f2821d05d21c044fa8652843b0dfc39d857e82cf22b40f282ef06fe15fc157873a822b21dc45488ad0606223c42c87fd1066059c10e88b3082623041de8d331a7e27fc645866913aa0e7415885af116e10cc05982eb05de1c0c16881e10ec6256c3c2875f0e9e04542c784910aed10ce4d688b0882722a4456830310ee059c10e88b3082622ac6738a59016626d44584413915a21dc0b388a90606087445982af086602cc209443398aa26245ce8238882722b410e88b3055e315439d898906fe08e417781db15e90abe2d785d7116e1634532421d8176145c29d8a7b14fe304421885af116e230410e837f181d087605d8a0905dd059e5be88a9115a0c0c44788b502ce22a443b80bb002623043e888ad077a21643fe8833186e34cc177870305a2076c14d89d1156214ec4ad84310e9e1974219806d115d059e44788a9115a0c0c45a801311820ef443b8859106622cc0268167055e22dc5a8821d115d0abe2e689d901662eac1758c1719e1087601d8189173e03b407783d516ca0abc05a80b7027a1d8c3bb4167911e2df445688b50026230445988a906061f441de864b10ee216441981670d322d44457803b043a06245cf80ed16ca0abc05b8a38843b22d44598013118222a442c8833116e152c2e68acd0d5a380c678815d157a2f8c27485ca82cf22cc45f88b50026230432588a90606223c42c87fd106622f436c86d716a222bc01d86790e5a08740b38be90eae172c3df8189082603bc1ea84fd17191f4639283bd0e551cd652488c68af315e439a40b98a2e170405c853882b301040ac85130abe1844246840501363a2408647c58baa35ea3e1c5d918e9193e329829b0c9d1eee1c68bfa8bbb0274086447f8aaa010420f8a6b03262ca452b8238810f16c42c6871f04e6021a0adc5e908fd021e28b85390bba17f45bf87050ae6056c0438a41067635f23dac7470592144c68c47b38fb225ea3d1c73f154217c21f1c3a307c51e765c482388f2717542ec82388f23178c2ef82388ee70b1c4bd47598e8e1d643b94781985626e23b9c23905821bd2316c2cf0c591cf6191873c8e8b2c8411c40cb88a61154065473d81a226fa390cba90e221eca389c55f18891c2e2e48c828e130e9c1d482388dfb35a415e46cd8e8e0dc41f883ef033a1a6e16380588d131a0c28486f282e71a240b9800c8d1302440b9812e8d03152c22a85408cff17ec2fe84bd148d19f64fb86db17ed197e2a9865e831f301c0c744398db610e2335c6850592317c37b87471a1519a62e28c968547067c3a382a28cbf0c840644213889a084a16bc74305ae17c20eac74103aa353c50e416582ca1cb232bc5af151d19560bc80dc8ca3067c19083f48c931a54509464789d20a4c3ae4427996e04ac0fb84268c871b742fc462b91561c4446f4629842218244bb4605871a2aba2fcc38b0e5517c625c87308bdb23ac38488de8a5b16ec60385fc834b0c8c2aa81a4852b0a5466c852c8bcf1e640f642138aa2084a2f2c03302330464049412b8aa62ca2030c30f00c1047e08f8c0c823304646064125824a303206bc0d71819026604c8c0c813b0274606409b81363032056c12b181901fe03f8c0c801f003c056412f801e04ba098c00f02610036006812e81bb003406e41c9839208c4119868f007916de19285b689ff1d0c27f43bd8afe22a214accd9077a0a520a1c14311bd17864068cab181904860908c0c817f154450540bd861602f44d3879d017e1bfc380862b16ae2af43b645dd827204fc2fe40c981a203222edc5930e3517461d283f08b6f0dcc1f6457f915a0e2446041d7919e075c465457b8a12122a2bcc3b90471082e154820a8ad316cc56d4567955608e22b0c8cb0a2e23322a7c793123914f649182870a2e24ba049c0931819034e5a988b88067034c01944e189c209043d087c500be171425a4537833e1d1c1fb44ff99b213fa296c4b90e6d14ae16083ad07e90f9e37b83e70de5149e1608d8c89ff288c2a784fe8a47067c2af861c89ff176c11c44e591662c342da84d780262302265c07b0ded027e04f8c0c8973176c2ee8238812f13d40bd8238810303b40778081012d0a0e0348282896f1ab435984c9095912be18f89e6890f0ec45fc448186fe2ae21dbc3b9076e08e223fc5eb047111f66398987181902be05780e088f709541aa415191fa1b1461386770d561ab411c8d9b15ca261c0a88a2488ef233c41088e288e718a45934471888e105c241446d88a6084e2a282130a81119e26486eb0cb1116e3ee881a88b30e8c11c443f911a0c3446c442b8a92150c226856a884b05f454e43d983ea071c1d5c68513510e0e36386f709861aaa075c6c701d50df669d83a307e50d2e30c86170a26159a1a4c4270a910cc6454888f065f079439c43058e821cc465384f31cde351435942e792b61d5c3af87e704221b7a16bc74310b90b0e47082cd11950af618e8b1e845f157c020822e8577240400988f4834b010459480d114d205c40d242b58d36) (ReplayFast.packedGroup 6 0x13cc73786b303c101b6078804b0aaa151404a80f1009600b403680b10e2215540038327019e17bc52b84ef01e6120c16d81850e1e074a0c2c32705b609f46aa409581e2025402540f1809600b405885550e860adc0038327086211342228449030a08240cc80590a8603c443981cb05b50826298832701c61c3c07c8543019e213411c4185864e17bc29f819302fa042c1f680a30d3502c619380b102b60eb4104819900b20ae40c2420982b60eb41938d6083a732940e940b18aaa15040a5824480db012c2aa806d0332064c02c80b104121504122c449107d08260cc8059064e056c15c83ad030b1d041f740b1832600b402585310e860adc003832701c61a0c34582c701620fbc0c285ef047202541d0843101f106162aa8449012a04b41428c5881630b1c34182b700961c44332802d032615543a18007064e038c37283df016202542d785ef09e604b413b86af030a0d3c62e418590422472096c18505b502c634586830a6210c422480f9047202c41228209055501b60258555064e01b4222844908ea06040878111019e028c11c80590572072c1f683f70dca372a036c04b0e2215542a083270b5e01b40ad83ad183101b65258c18805b0c9c016806d06e2012c2aa812d05c60cbc11c87110a8216bc16083ed06fe004c588432f8aaa177c2a042e3819e178c2a341e198a63174042891c825b004c02585310e860adc00380e30862113438780f907c604b2036c02d00d9060604d8873021501b602b804b0aaa0c9c38a806d0a1e06041b383e3109a04b43c8848309a20f820c0c04b16a2143c38a806d0026012c2aa85310e860adc003832701c6060408581e1090610c438780f883c3015423484c509a2161a0c0c50f0e2a01b400985550a62038c38780f90862122c079854481f31fac4198c53103a03e4166896710420e4c0428be709d2000458740f991ce23941978892810b1fac41982cd12ce20841c98787179a2f9c2748b0f00be022404287a10e0a2adc1a282650d3900b638a8013009615543a1800700da06040f08431089a00b4078870f18a620742a1821f0c5500b60c9804b089208e416084450e2a01b40cc8555064e00b41b8805905b631440e58873021a11bc37b402d80961134218871500da06040cc85550e86001c28782e30b5e150c07c802d098a13446ed42e380261c3c3158c53104220720f0c06d030215540f0850f091603e42a241e183321554388832706e216b402c81e105b6072c2a280f908d221cc42a848883c315540c2c0f10a8906060c9812d03021e4404a418186ce001c19383a1086a0d3c1228253049e14a43bb80ad0202362a096c367088a112411c83a1086a0d3c12780ac812b15542a0404b856e1d0c09687110026001c19380e307921b8c579812f07ce06041bf83ad075e08e446f88330fd613640c2845f155a076c6968ce9175e02540f0875d0f920b8c025813909b90b8e4198b8b08fa17f20f0c1e103d222820c0c01307ce0d643a08af307e2060439b85af0bfa244a097c74100260c9c1b389bd074a0b8c4b783ef03260b1c097800d01361dda23ec9110b62244a1f3caf30e3d0b8e1b385d0825b1c443f588330a1a0f9c3a182b701c60f2422f891d025a11f4487891915620b8c5e689130b6a296c2ca85930dae2fa42f942e3921e244c38185b513a60b8c29c447d8792148a096c3c9025a0d641b883670946148c2c588df059a0e4c410833f0b5e044c2c1412d8792168c48789130b6a281439688df06fe0f8c5898d2f06a211f4056812d082a1fea2f9cb8b168d168e2c58523921e244c3b585b5046d14361f387430e22247407183c9123e2bcc396839b122608de41982b3151a08da1f3c747064e215c42c850d0d1217cc29184d507ce216428685230b46067c2af861b0b5e131c26a868310bd1a2619387d510b214340cf855f0c3616bc29184c709aa168c1b383f1074608e4344885f8d56369a42cc55f06e21c4442b819f000e0c9c2898c450be616ac38780a310b1215e42b8e9690b30b6c0858e9b1b220d5242bc3270b9e174c3ea8238909b0e841a7829f07d91f562af819f0a261efc62247438e22232215bc711056e2132371c3270e86067c3ea8a1e8be7157c0cf8747188a1b8c3df83f110a612e46f5817d0be5214e28986e30f7e1e4a426c711000e2262389c19f0e25212e34389e48d031754340483f888208e2419c833107d20ee28a8d588e671ccc3988dcf02b520de1918a0c88cb13e423248338e2220ca417c2cf16b1128627288b68237095412681250236128402c48298e3a28fc39548198a1608e240ac5a31665047e08f8058901b175466b480793e21862401c4d50df11ffe34689ee8fdf1c8438d47eb90b21c4443244dd89ba17f2307c60f1b991fa619385368fcf1f9c2c8858f0ec91f9e38f871b06c61afc3b247e38aae31123f0c6b50de51f6e083810b0abe01123ebc03304711f5629584b88fa3187c49147bf85821d1c0cf853707ea25841344785996e2ffc58f477785b6175e38781d28aff00f40a7457791b20c2c453402d8aaa1214246844d005912463128c4e8867398472c82f8882704e409e80ee86fb0e244e743038a1a108c246411981aa04620a8c1510d5903b60c4830f01d90aee0cb837c8563163447a42af8e12398411c4221813e024a10ec6690eba2fa45ba41678b62)) (q (ReplayFast.packedGroup 6 0x341da8013049e01ac152829f180229e465c817306a20f6c3d1810901ae1c3c29f80d110ce0cd4258868d081610643228d4882e7004c1da800d049e300414f806b012205cc02a84b10f46042429f840b083219143208d48849f2d0c12c805302e500361da8013001a093c179400d9b260032179cc0100260ed41798cb9016616bc0bd815b01ba0c740098765161622ca006c34f001a0d5a08fc11f0d591d7604c809288f3094c1d88478829b010434a83230026144c2af84b9032a186c309848d029a13443ae85aa8d47004c3b2446784a62f2c23386b28c8f273c48745db832236141a943c389aa131c35742f38372177456f424195a622da033c06900ce191a092c7710f8209044be86a2820b0344594854908a635c458f82ff07860414179812512fd09de64e85da810b27541668085000209da3b2c76511690a6614c84dc8f2f0e644ef40b18e8202c442e815a81631d044d780b0828b1984262400d828a00323c8cbcd07c51e3e3888af287031c8463d433d887600a60e5802908810a0614086fa80330e04166835b154628b419e81db003117762ee83568c7f0c8421940f385921ffa05ac78717c602d407944598cde267c313867d1516305456d816909b9046e1a78a870d56046c1a8411f8d56046e129824d023608e424e863f023d0e861d084588f070b2419283ee8efb09bc135884e8edb1afc0a547658e222442383c70710691d8e30f867d09891d762ad86950eb91bfe3c9812a85d30b2429b41ad835a0b3c174452d939e22ca11bc52d046d039e073844087f319b41fc46a78c422dda15ac58d15a60ad4043464f8c3e2dda1c3c61f13d2193c077427d951a17ec38d871f04fa12f41ef41e98dfe302a012c875004905be0f4838705d1031e28585110e8e1a9c1b889b102de06744ee80c6889b1544226476183ca31fa2a2c31516791136226868314be11b406b85448ebf16cc532475d882e107c11c47578632144428587090d991bb61648de283bb32f40ee808487db0fb437683f0830f061c2fe47558a3603ca3a9c6690b86072a3a7c38911910eee2df861f075a1ee45c88c7d0ae210f41dd401d9882007237cc6ad1a0e1be20cac195019a043a3a5c2390a1617546f34579954227840ad85788e6f35fc2a4471586be0b8a0d4c14903511b8e09283508d3719a415981e089bf137c34d4191854a06420dac1b5040d17760a28172890b11cc2424015920a005449b457b889e2b42281c6950a1e1232225c1810f4d07363be81cc8843112c2bd441780820c8c21080591996105c68e81f31d121772210c4210a061232295ca57006e03f40b8810e89c313841eb41598d2a056215dcdcd0a16144415d823883d716542954189890604b2084c06b00ce03f2077c1cd0f2e07aa076c1951a120422062c189061e03b406280ee8d8716bc2c1891e892b035c62d43bb8776125235ec5e91af51a7603584ca8d37072c59b43bb8f360782179c2f301250a261dd82888d1328bc67e823882bb057446046478c8e08e233fcc570869195609f82b88c8f0ecc5a146298d7a1aec09645f3927624a44a885b1002624c22f7c933117d175e43985428a77235429d45d1849601622e5c8b30a2e22d22d1caed122d151e3e889248a57072c09643099a760fba177c0bb06120bba294c833105d148e3f587e68a1b1fac36144bb8fd612ea279c8330fd62fb2277c8330fd619fa10ec8330fd60872270c7eb1066191a26ec8330fd61ec2262c7eb106618a205ec8330fd602f2245c8330fd61382173c8330fd60b9a030c8330fd6018213dc8330fd609ea244c7eb1ac9020e41987eb010512163f58a4e80571fac0154483906621c223ec7eb10661e3a23ac7eb17a911be3f588330b95118e3f5883314d911063f5883308c50f8e3f588331a690e3e3f58833071d0f8641987eb17d10f7e3f58d30875f20cc59843ad8fd620cc5e34073906601ca1d2c8330fd62f3a1a2c7eb12b90cbe41987eb16b50b8e3f58833162d0ae63f58b6a856f20cc3f58b5e855720cc5c5427d90661e0a13bc8330fd62c3a122c8330e9d082e4198752841320cc3a541e190661fac4ad41cd90661fac3b641cb8fd620cc3ae41bb90661fac3ab41b790661fac3b1405f90661fac02f41ab8fd61d520c0c7eb0ec9013e3f5804e82cf1fac3b0414b8fd61d7a096c7eb148103e63f58b2281e71fac4b240f191ee059c47940959a7a2cb444f406d85f6195417b404b9c5623aa016ce0f1295007e193804b003e067c2aa88531889007e00f83590e2200b41f3401f805a012c2aa85310e860adc003832701c601b404a82db01e210c422684490e1e007c08080f30a8604b44d085eb01f104b611c85ef0e8214aa00fc055025a150c08781930bde08e43a082c1003d04b6218853101c6033c29f81730472110421a80f881e30c9c04a82db00da012c3888555000e04b42a085450b5e03cc07881810e1e334c332850f090a103426984c50d0630641bf820b03761aac153815b1b6d03c620a8d89090902560368057000e175c0e681b7036a03c416c806d00aa00b402585550e2214c43a182b7000e0c9c071814b012a21440ad414b8326033c08540f1836e07340368055005a012c2aa85310e860adc00380e30a82052c4b18431001a03c20c2c3a106a503c61aa80f901631d044f0883e812b06ac00683550bde) (ReplayFast.packedGroup 6 0x2292089c09102e6373a048cb7d012e003c0ad873b0122044c11c817902862f0434b4143812205cc01583c90026050c37580570986132a0a1c1730d55044e5be809702e600ac1e4800f089213c427686970d5e1bdc13a869c8123056c39d809104120edc0b9802b07921aac33b84eb0d3902465be815b0e760dfc398809702e6009c01583c9001e1bbc34b8091195a044c1448d7b178203440af88750285057e5be88a511160c3c0f4411382b61cec21283be81232df434b815b0e760f240098bc10a8210942aa854d034e08e457985a709ee129c06b8091011a0efc24e871f06b207c204bc173002608246568bcb012e26240ad8d5f02be30046238662812f08145be817304122f2c65686ab00560f240138013198a28643418841143a111c1db84070dd61b8c39d838310ce130c089809702e208a411387110a06159404d8ae0840b009c0b98209195a047c5e586ab00261d9400e86850c9a198c10289e306b21c7c579858d0e2222da00ec01d0cb1096600982590ec90826013802b0792004c3b2820904b3396c123c9a3116d0826009871115e6273431541e996fa24ec4758b6f111505ce35a802700261d9438d878f0481057e2338a2f047104c60ad872f15cd00ae5be800f00261d9401588ff1286285c058804b1252252428b861f194e096a015c02b01fb22b438888f08057329c01540ab95a6020e35f80868057003c01380130eca00ac50b80b10096020c49b88cf124224d40b088e2810700ac058800f00261d94041880511c223942d88ad3151a268c35f83de8107012c0588a17001e004c3b287250d32020c38185170a3e14742b08813124a248c3338ad3038a268c35f8273025a052c3b787df0412079c51d89e909ce0e3c37082f1155a017418680c28107012c01380b1142e003c00987650106075c2d882cd048d020e00987650b1a15cc0f489a306761c12025c0b10e82009c40883051a9e03f2015c8f1004e004c47b82b10541009e4e587a3004e0b5c39f8173051a00ac47d8b7d00261d94013873f19a20b5c0b9828d0056249428b88e711a60b344a4800f127e207c1bf835b060e012c11c81570e3a0e7436086bf0e0a188c31280828097009c39f82d702e60a3401588e706b62ff46e7402b80261cc40be84b913ba0a9c33186b3081212da013cb7d0e7e33440b9800f00261d945f883b70096003c0b9873f05ae0dfc5f883b7004e144c01586650cce1bec47288d111f20ab41838a2c8057003c0b9873f05ae0dfc5f883b7004e144c66880130eca00ac40288e11186236c4728517060e187c1ce8705059e0b44055871b0e461ad435f812d0de6082434a843d112623543b040ab86fe2fc41db82d700561cfc66888e1001e05cc013858b04b2237c2ab81308057003c0b9873f05ae0dfc5f883b7004e144c66880ab11960b0c0158df90b16243c44d8c4b0c9212e2055c00f02e61cfc16b837f17e20edc0138cd100261d9428b815f0b1609640988557015504c65be80130eca145c289873f0c3a184c5d981711aba16bc25c81490c9209a419986b50a7a04c463b82da84b3144c39f855f0c3a184c0cd84b9153209a20afc15f059a27344f688f883431a543e9415f83421c7a07cc6950082157c5dc402799a2009a015c9cd11e5009e5be80130eca1c9407c804b0056009c12c815f03461c442e542598c961c042a3861f10362674242415f82be039439a88dc82bf0b0c38240e5887614ea015cb7d01ca038c46888d7118a06842b088c3118e232c30f83d508762ddc12c8a810e72057c16a85bd051e00aa07ccb7d0ce21d0c009876501f20c1c46d88f911e60586166864e81f32df400987650097012c494864f12850396072806596fa350c46b806511fd03965be829502c20a1c46888d7100223140d088c310f2231c30f802707aa10ec12c8b771502057c0728739092216f416a838714a203e20b0c8cb02c2248a14ac7030a2e2384479835b0e3e15bc19f428782c2206c14388e5124616f4166848482c3187c382816105860b341728a8111b9096e5be831a84b31c1439a8a3d0585091e2a38704826333c44f688b8801f003c39f813114e617c2098c9cb001f1b1400781310d5507c60aa886e8263123c00987650e4a1c3438781a315e6125c2d78570801f1b14355825b0162003c0988135931232b4129823902b60962007c6c501621aac12d8013001e1cec5398135076a0ee41a683470472069c38684f1093a15242d3886f15fa055209ac0b10263004c386870f15e63972007c6c50e6602c4355825b00261d9434c85af0bd6056c2f481a704a607c412381350d161c3437b85a709861c3c256805906ea003c0988154826b123c09a887b10fa0bcc4e641358c5e0bcc38f871b0aea0de414a8273026a17ec40488ef09fa1432179c58d0e1e22da14aca6506f109e6355848f16fa004c3b289290a2e17cc53a857084b3129c278824f90e615220b9c73f0529003600680130f4605cc3888af30fdd05ce009800d0f4605cc3b2423d95361a8445e41738e420902089cca7186a1bda006c24f17620ed400682ff054a2b7c4f1811300261d94392870d0e1e1e8c12c8af303f605cc0d1823d1232245c48982411366189c043890e84b3081c58d867b180213d413c8d28849f1e8c1ac870d00260f9a0b9c15b180100361da8013001a17741a7400d96fa))) (q (q (ReplayFast.packedGroup 6 0x1ad4071820f079208dc38d871d0afa16541ac842b081e10b454c88bd18da09bc00d847502ce00043168a050ecd10b60cc804d07d910ae31a863d0c4a09bc00d42858cb2032c2a1423b80821a5464682850475109e2cf808282ab048c23d815501320a541984425823a0c921f5c0410d1e141c2af83eb14ae2bda211c6ab1179108615886aa883f00743fb83bf0199106e1df841985620bdc06644178aa611b211bc5b30b1a08da204c28f0199101e34a82c907f3142437b43e782460cc21edc3a106a10ee673083b8815b02b4192405380ae014c19a43bf85ca0bc402c43b9985e08e2079c74701e50ede09482f906490ed628582f70c310ebe1b885111bcd0eae2048b8e814f03bc19284c7014d016e164805b07550e9e2d9827c871f1cac36c837999320dd64ea81e086af1b5c2dc8728869f0414068897305fd0d361f0872a869704a41a842ff85fe0a9c11c4177819a05dc19842b5801e2e8445c82b50d461e94390871b0f46050a15ac6a305ae003c45e80b1116e1ff445984a105690d1e2cf82a302e10ad628b82b50d762b4a19fc2010cb507be0f78238855332dc15482bc8677066c178861482cb17240b28768830f16540c340bd887602f208fccad023d0cd62b685aa866715b425643318b0e1d92192c5850ec90c6e6df8764815b02b43b2412182421d92187c4a50ec90c162d08764823b04743b2412382461d92094c1290ec90bfe2f1876485f3174c3b242f78b9e1d92179c5cd0ec90bc62ce876485cb166c3b242d38b321d92158c4a90ec90a9e2ef87648543126c3b2429589561d92147c4a30ec90a362668802851315f423e428786ba1c5213fc55b082d09e6341883a84eb0c842b3425b8662020a12cc6790a89092618a8a26848f199c4cc4241863a1e120acc31d02b108d634a847e806b1a1c01a401b80361222114c3a71a05089e384863e84131a0c21041d58d060752102c3191d1907f641b842683a31a3c0e841fb864a07f2064c553019107be2a8880c839b003c3d741b19d0217b20a0c7f1104d03362c0876480f3160c3b24013961205cc18088ad062621dc0e688b3094205040668013115e010403c8687137e0afc0d84013839a22cc0a08012839b2c240b988ad062621dc0268cf8802722dc0b983010a6212840e688bb0a622c240b983010026327c29c4013961205cc18085cb00262304240872c839b14c43b480b305fa28f41bf85cb13a6135a0a0c53109422c240b981db03f622ec0a088af0cda10ec2924141961205cc0fd8141115903360b9831310ee03341808d7505fa05cc1d9815c82830c4c03c887681df16243b240c18cda10ec0f780c10db61b740e640af87660be203cc0790ab622c203cc0ef001e2304456817300f222ac0a0815d070a1d942d789cf04fe22cc09588b680f303bc00788c1115a2c24020869502e60c0405788b7034a22cc29584e513a622c41e685fd028601e43b240af81de003c460817316121a5420f8041060205340ca85130c2222cc59286f1088613d4057837f139e07c66fb8764828303bc009817316121a5420f8041060205742d78b29094206542898611164a123422184f10dce23f44fd842c815f05cc18089f91d12043404e80ae81df22b41898877161205cc0a080ef029b04ac3c981f703e105060a08765116e22f445d8173029a15a4460414d801a0962077c1410b9622cc3b288bb117a189c456831310ee2c24107817305ba081439386d50da60034455814d115e19b421d870505a6194c51e85c101dd081645988ad11762c240b98765062621dc61f88c1117a0fe4457814d8d2a107c39f814c828322f4456831310ee22ec58481730602004c4608727040a22cc104814107f222ba0a0c82300821844289855f177212342e784f1081a1bc46f485830c2a050402c84230e42106a104c8b3127222da102c0d118060694457866d15d229720f8c0d106460bea0f4c8730eb9069e17b8319063e01220b9cb7d0ce105c65be85ee82df2df42f9415f96fa10aa0adcb7d069504d65be8af082632df423540ab96fa158a04bcb7d0e9102465be856a81072df445f407196fa1a5a02dc235065600f2013c86d074e092200cc0d9140d003e0078027012e006402d80130eca203c489890f0b4602ac48a405b801e009c0b98097003209e402d87cd00261d9433389fd0e22090445c88b3116e1574041402b8c3e02aa00cc0910e2205cc1048579004e00ac00c89590af500ae0098af3076e01c439d4019804e00ac1e481730412024400c81270026169c2f4873b131232b435686ab023e0d1c24e813500b2069c04f8154812308240488579022600641078097004e00ac0078b7d079219c445488bb00261d94120824700261d94392869906b222e41b183610ffa157435f86670a46059c3f2815b059e14a409884890e76304c1db88af0d7a22c20adc6670e0a05bc1d781e714761ce427386e082272df463240918032300423c815a80e31d3409840198122044c66f802b004e01c400c89cd11c5006608980130eca003c013802b012e024439d85af003201c40af82bd14ca273443d415f87923972038c0130eca009c03881438b1a22da038c02700261e3a00ccb7d05160f240388a750b1a255c4718019119d01c603889cd0e36201447188e511ce224c46186c103ca1ce41c884e709dd01c65be88eb00e2) (ReplayFast.packedGroup 6 0x4e409e88ab049200fc43b418f87be049602681dc82371ad41e4888f11521ff4325858b028616342c88271115e0a744598681009a21dc0ee803f1155013601d818e800b22e400286751852223a002cc29086e22b446088b90c96046c02488b71bda04c4002871d06b20494026852d06a1049644788bd01c206fc0ff40e1985a15f43fe871b0b2a04b40a58c99117a34541ab838f07c20e2c09240059a4a1ad43908bcb0842047c00282391c7a03841cc82470bc904c645b8c99028616cc56289bb19261c7c159848107962d8a08dc437118222e43fe8d250bea046c38d871d06b2396c098853d01a6013466f86770696106c11c4131827e396c4568c2d0ffa192c2c78669029604b422688af097622cc2a586810f8608e41458203076208746b78131066622f225dc29d07c230fa226c44d1166145c2df89d10d35046e2fa88c1117210dc4568c2d0ffa349435a87210d6e1afc29d8421000a12ec15c871f1cba0d6408d44bb82660e741cc84ba8a7722b4460864b0cd20544457829d1166152c34087c304720a2c5e583e309770e1445541518a261a0c0a84437917230a444786750792230445c87fd111e10dc02488b71bda15f41cf84bb0e361c74569859506b211d41a881c1024614ac45e44bb8d6a1c840b8811f02862f6a21bc88f11721ff43258d250bea10dc38d871d0b1604fc13888af008a14ec29e853f10ee12ec31e884f082209ac15c453f8e8e0c840cf85590a4e0ed40ca8238897704fc137863109762cea29ec13f0c6e12fc13782b88a7722bc09f85f507921ff42c7845711660d0443b846580761df40c74457853a273c61f81c10dae0b8c23a42718d06155c38982710086082456182c1047110de3a3888f1172192c69286b50e421adc29c88af008a10dc298829d048e1084002845714c21e740cb803305f20c6c0bf4437915e22cc2a5868106821f0c3ce8877047210c401d84651c51063e0a581670f121dd40c78080853b145c4e78c3f0e1610dc14e84808a73144c34186f284771c1c6b64035847600d2195c747033e149c37f423b85920cac11d4387868a0e1a296c1230a572a6408f44f38aa2144c74a861d06ca1e4a0fbc74705920c7c28f823103ee20646e6433b915200042a885130a6223042fa82f31d2e0cec1de8a9909e62f9c1cc8cf082e71a1450a8a8502e514a617985428a4b19cc481421b85e6086a1f9c36b07e5082e0b38c130415147e0cb83a907e90fce1d083f28a3b0c7c39e803d1469141e193819901460442281c709077110ce384843289fb0bfc27544f58b160c92278c0b909b913be14a80ee89d7109c19281290471057e298882112ce0e4c2d7815e89cf322406644df9d06223a26bc821178a16bc32680cc81871dfc06144cb97ce13ca261c91311e2322c46444b9915a22dc2728d048383188435c81c10c6d12de26f860082bf1e1c04280b301c6057a258c917121e2bac48144ad916622ec3938e50895730a458444a98cd21e42253cd211171084e3418212894b1a1437c44a39232188448a449d8b7e208214cc30711b104ae179812a829b11f40a68b0882d305a414c449b85e615021ebc3d719360f5224bc4870471124e17c8238891f17d427944899132053443f448589ce120602f8b1488ff0a3c08f833083eb1a140fa865c82bb22cc2df815c88fb22b4189887688db0ef4296446b928a2364476892b129e0b3435343fd87fa1a920ebc5b10b6624aa036c1f300d905be39280fb0e5a05bc078830703ad119e0cf85591029110e1cf819f0ca215645958815058e16a473f443d8e261dcc328442d82d23202215c20100d9109e15880cc817702ec60843338022211c4cb80550665108e48a85a30c6d105e0ce83dd1581101e17283bf06e20b1c364860f07ed08ce35286a10dae124a118c23104661a5401e4347851e1ac216fc6e90dca0fba000c0010105091e14a86aa8457342c35541eb85921a140f5820d8cb20e0c58c86f683d71a144a9403f8aa62f2c01f41d18aa600fa0b9c5530f26105c2eb4171979632b435582b1052a0a3c1d082391a761b8a004c3470d5500060048173084e05c40f583590592000434281d10e8a013454441d195ae1bda01ac4070069002645d81eb06b20004213817102e60c0416482470cca19b433388af117201040e8800904561bdc0cc820c848f22a415a88c11176091c45e872705be36f2123cba302e222a415a88c103d60d64180842702e60b2429b88b70ffa000407183c9046e08443048cb30ed6072c211824685bf0b7c39542478e36091c2ca826f056d108e3fe86c1025a04cc1af88ab07331aac33b8347851e01620f5c8a90ffa0ad44608347174222e421588b7073222ec36e86db04221c7438f876b0d8207aa1cccba1117205c40b98427000222c41cc866b149a108a215c42b02e200044a9817288572e8445c834711521ff40b882b511821a1445d86db085a10ac45b442d8e3a1c7c3b586c10b2a131201fc793007d0e66020855b041200d21a3c39902e60ad4460872b06fe0d1a1ccc8a9056a230445b896711561ff4000871d0e3e1cac394876b0b16050c2ca83990b5e16e40e58629064a047c45e4031806217ea215c173009a0d1a000c42702e205cc18086b50592000445b8ad90a6d0006041817111520ad44608173084e1ff45d088b906020b2411d88af0ce6)) (q (ReplayFast.packedGroup 6 0x57637684671a7504563908005153617d406f86670e3627f44cc84bf0e3a09bc32a813f1182199c3b185c515b622f206fc005117502f616982f309ce02e62a5849a808f077c0028c531a4a1ff4460855d1176223c1088a7d0c12057445580b91166152c02388ad017a03ac16982f301be0332075c753184204b205ec8ad118219f4304888f14fa1ff434c80bd11520ef408a8e6313fe0e7419d85c505cd02f62a587c30f8a2eec11c40479a4a152c00288bb0e8e07b4023807104b610c40758d3b006a150205cc8ab118219f4304888f14fa1ff405c88ad0c0a13140998363073a2a6438f837f0b16164408f847f176a016205cc8ab0cfa223c3fe85f50e8e02e402288af017a10ec4548165088609ec43b40b991561ff40f189cf0a2e1c1405c88a904b62ac416882cf068902e61bf874707920b7421e84dd017221da0f1c74705a60edc62587e305ee0d9411c41bb89e2273a0aec8c1000a157462988bb0cfa18244478a7d04221ff40ef8699066e2604454815d008e22b472d8e55070a1eec1ce82e6808f349444787fd0bea00141e48747037601c402288af01d60d0443b804d02662a64023805883771d1c0f6415d866e001445d888f18a6230453e82110aba1ff40ef86990bea349445981bb115a397472d815d070a321c15c41bb911e2604454867d0c1217d40dd8b6d081a078c02288af08762bac0b282d304f614fc43b41e38e8e223c4c088a90ffa155c0fa88770086308c2188af9075a0b4c2d78c4a83772604454867d0c1229f42fa81bf037622bc21d873902ca085422041bb8e8e182410887fd03c61c140fa887718fa06ec262863306be1c720fac7471d2e182c21e41e38a2e146428d82d3048a312c19789f083771c0c16a870b068a06ec0f08af90f8e100c12241df8e42001446088bb117a223c66683910e5208f40f181df1a4e1fcc38e89950e560ce424541ed89e6350428987b309e5074674b8713087a25ec38486c9058e3162011c6830a2609c4011828112f5001615a800483671e4c2a0418f84561bca0b8c38b1669014635a87210d5a1aac02886831a16181c37c40518d5a014437a829f00f505560b886c7153234ec182819902a904c614a86b282471ad40b88720823705c454c830517ba13f2070c6130306185c2298511033a10a442d852e806316cc01840d38d6a0834390403195a6163435a80308167145c2df8c3f13a21c2c1598480815b145c25d842d139d0286334821d07c217e201ac7470a661e4a011c7470d0609c42898b6712f50016011820f000a22a446088b91a4a02cc01a83bd01a619cc45780e1014222b445489ff0cae12e2050c6850bea0b4c289855708e21c6c45687fd073a30b405089ff057222ac2d784b3015a033419281f50246211c1d540e19a4a1ad43908b5109721aac14784210d0a0b4c28986f71aa60b1411c805905f21092069c8ad115222e43fe839d185a27fc39589d50b5e063c38d81ad0142162c45583250246074425f801b0c6d00d6342820f115222e416480e10ce6046c38d88af006a21dc1e4864b045a22dc2c985950e3a1dac069869916a222cc2508ab314b60acc24240d391721ff445e80d302620f843db812d04de09941fe863a8263259c350826508e903861e488a911721ff4325811b0e361c742c5813f01c222dc2c9876b024a0984137866118da18dc45588bd0e020e0c5e6817100b20f8c09183e706fe1aa427d40e18e3a0d6438d88b90ffa192c2fa87470a7a1c04069862117ce2f341c183e300a201641bf8aee8167008c10780051172349407083bd115a22a446087fd0c9604c4616846d13fe1cac291854b0b5e1e642a180b318fe0bac14d81b303d903860118685041e001445488c111720b2407081ff0ce622bc38d822d028507fe1e487fd0c961c6c0a1858f0b221d1c38e812504c209bc3308c6d115622f41c186fb00b2142c0ce83f2824b052c23a8795059a0e4c65e8bcd035a07b2070c02305920f2434280051152230445c87fd0d6a1afc37b84f912a622dc0a185b30e3e20842ff813907bd008e45c888f0cea001445488c10ffa008c09288ad077a30b44ff8d330e5627541ce85af031e1c6c38e80a10b16396c192812303a212fc29e814b06f21394070828b09f9074629580d2831f349432586b50e421adc35f812d0fbe1b7c1458bcd19e20e6418284ea824b008c45c888f0cea001445488c10ffa192c1e4811b0e361c742c58359027e049402488b71156164c3b5847504de070410b88bd07c60dfc0b88a9902460f9c3548352824b22e438e83590cea1c6c3fe864b0bea1d1c29e870101a618845f38bcd07c60dfc1c988ab02e219dc1a58a99083608e40ce8bd8823722a445c864b0d6a1c8435b8171115633c404ec39317ce1e42011c8b9111e19d400288c10ffa192c6928023115a11b41de8115185a04c4334868113aa0e745a881d1115e0a2c1f181cb0c42294c09640239172223c33a8005115223043fe864b1a4a0f2408d871b0e3a2b4c2c581430b1e164413888af08ae22cc2a5812504c209bc33081c1196209ac011863d115622f40ed884f0f9e10346b78877013a14ba092c12508e9046e1e488b9111e001445488c10ffa349439086b70d821afc08d871f031e012445b83df03bb16cc546418f8d6a0f243fe864b0bea1d1c29c88af053a22cc340818f06be) (ReplayFast.packedGroup 6 0x16341d340a58e22000204cc6610405022e082834f07620bfa041c36914e1012617981f0808f011c129818480530e5c60e402395a6244a010c24d077d004e1db8419047100162e483970e59000604180050026000425580208027008400280011852223c0098e830105004e00280010042004c6148747060202640cf8d250a4e008c2ac8467008a04440ca80a50472016428582c70fb218744b08536802700140148013010500a604182b5000a00840008c29116e223c18a84df07920c0402488ab1182089c69b8d5104023a2422882791636025469288b9046e0554187812313223452010c2b50106030400280010602230445d802909be11f416487470042037c079868d117a046c60a837f07ea0fbc045819d06f61ed42bf4021800a0c04060802908fa1d1c00084df0592147c01088b310ee230445d87fd1a4a22e42ae84a700ea18245c880e50b5e16fc2e482d3098a312c09984ad153210643ac81f7044a0372072c5f5000a08b4457843b02ca039c3b440299182008445988bb018217d4002800105ba038c09c88ad16120c44072819b115e10ec3368165004e171c321802881cb001409c88ad06222c2407188c1004222cc45d80c10bea000416e8d251172129c07288af0876059401385c70c1200a2072c55901f21a5413f85a501c904e65d080c10e8e008445988c11a4a04e42d785bf05a6060a09cc8b91a4a22ec00280c101c6230401088b300020b7401388af0e2604e42c58cf482731d1c0e8411b873e0c22060c083004222ec4608ba30ffa04e205cc8e11c822374013c165018100860418027000a0004180811b0e8e0cac26f82c9118222ec010868d01be03cc1168727007a053c37a80590d6a0674414402191821ff4002830100020cac26f8d25004222e405c81f51155046e0a68000804f009c041407f805e15342a0822905fd009e0028013023604f426f868d0592009c4608031116d009e00283010002046c09e84df00260b240a1868d0e1a009c01e8091057e0bfc2a0854301b23742013c0050002004c26f807f06020b240a1802f004e036406b81e1061e08a411c414383e60722013c02705fe152203fc39f00fd00be22284490e1200ba09ec11b000a004c000830101a2301401388c1116e37b434682c9006220dc164868d01a20bfc2a48b1f0e12113c27686f70d9604840f4411b800a004c1e4811b0ffa230445b8143074d046e692800500260f2400082dd0ffa230445c855d094e22dc45d80751966080c455813d023622f2101c1c5093e1d8a013c0130002009c45541ff8b1a244a0f0c44515fd02666148747033e0c84293809900d2089a04cc67b0472196c58d850b040211443798e890d9602643ed41df852230fc4b388e083371a2c289855f01f2010419183030de201640cd83ea815f036405741dd832e1d1c28985d90aa2186a0e1c8e711c22bac46e40f98a2603e20d9c89908b2246206fc7470d1a0b2428f80de83430bcc20c80cd19120a5474241298cde19b444b40df8d8a1d62053c62901be04b2033c12900ce0044053418f8b1a16cc4d9827c82d316bc0ae407f80fe05a40178d3b061e113c20e840a82d30e7c602823a82bb14b407782b107b5001600288b0810f021c56940058e1a001209ecc1515b605a441c40e58a261a5402081a104fe295c27140e1876e14b420c8496817306cc1cf807f089e00ba010cd250172008206ec2c9063e1c24328823105fa0fbc28f80dd1a3d037e2c7871a81731d1c692854b05a60bcc10d849b01c214a2044cbcb0d56063c68584a480ff12bc1148bac808f35b42ed866315ea35bc6af83a10dc500160028082806b1b043b64005800a22e2010c2d30e8e152c05c82f30c2e184c0c18c4b033a142c22e82cb004214ba002c2b5000a22ec0238035000a199c4fe88c10cce187c45b88ad00ea32644c58762808f037c333861f006a01d400289fd0792230445b867d0c12011c38181390a6203940e2859511561fbc38f835903ba14b46b6847b11522f9c0f081b701121de45ae820f038618e41ff852100fe09f414a813b8b5e03ba044c8a90e06223c12d81e505da100404485208273199c30f867d042222dc03a84a111662a343b1804f180e05943de4047806a22dc46080df0cce00144fe83c9008e03940e2859511561fbc38f835917be04562968351086a0e8417f80e9856203ba072c8b71182199c30f80750ec616ec24f872911561c9c10888b70cce1d8c23a876b0e3e22a42c5814309fa14b42434047916e199c30f8075094222cc546870b0ec500d615a8047000a00d406f866713fa230410788ad017b199c65082110c3e01d401c8c07071a0e7422583d68073199c30f867d19421d8c02f83630f4e04ec38f40359182037c3338115008e0014692822d13fa00d405e86670c3e01d433e8ca1042208b416487470bea22bc459843b0e7205940ed81cb0ec611043e481330072140454c84611b9a103c288850b00b203a4454875501c903a618f870910920fba01ac6670c3e01d40fa86670c3e19f411688af11562bac0ae88b310ee077c01a81ff098900d62a585910e3e0d6409e8139006a2dcc07441ff85921d1c2e2872d05760e6c23c88a883eb078c0f6c35f183d078e33086670c3e19f410884c505c630720efc54b153216940ce836b006a098a0aec74702b906ce2a582290365)))) (q (q (q (ReplayFast.packedGroup 6 0xdc454c80a5000a012c1e480b10632036c3a3819d0d9a29541d486e90d110066002804b014a006434c809c8033000400280a500960f24058831901b61d1c3ab87d91c521aac3568257003232bc6ff40d580f616442c78903123a237c48a80d51131036e48e818f12250356330804c8163036c06a86b5016103560bf800501aa01ec35586ad0c9a058c002817f00f61aac326828f0d5a108406d80d5014a03c43ce862b023a0be40aa417f81b60294315817f0d6a17da0bfc005014a036c06a80f10c560bcc21086ab0d5a0a3c08e8155864a162c6fd411d848e047402c8e0904960c6c11c411d848e04746ff812081e31a8c04b80510fd9035606d80050d4601ec6148685039a0f0405280d501e220b42d7841e82071a1420f40d58d0a19645158b21150a357c17f80d50636150c0bf8093064a040c30681a881b71a8c34c807b000a036c05281550306052404ec91d000a192c464809d11bd052600086c706e21b2454c86b5008a1a8c18c80850156247438d85070b1610ac3bb80b502920fb20c1c0db00f600140aa86ab0d5a00cc32681638322198a0aac0db00f600140528c29039a07ac35a871b0b1601ec00288c909ae237a06dc00501b6001405286a30d32192c31588c9123a0276166809c825300041b8832705b6026c05185d081b7000405286a3063200cc35a86c70e360dc42c5891d016a0b7c51783b88067000418c8033084210ca019c0010632108438482051d3a39841dc8c2b040208e4019817b09dd02de1538b9a80f704a400080b7000a02940aa807b02a2036a0aac15502531ad4094415f8002144c2af870f06520104037848d09a61b3a0aac0010e1e05543908129816e02c2076c0010a261a0c2af8329008208bc67f8209088e04a404d80ec82ab01ec28980050d061bdc16281630d5904a66a98238816f01ec16b80010e1e0004002807b016e007c05281291366084c39087ef0e3a162c09f822d0086237c1ae815502ae05042c78919025a24741f081de82ab1a0c3ac8ac3177e0b0416380590472134c11f41418e8e065c17c815a8253084c3a380a50a721ad454c871b033a162c0ad891d11be087c46440b782ca001203dc00100f61a8c00780b700461c3c39040b7816e01ec00786a30e1a04a205bc07b03aa001203dc001000a1a0c05b807b014a050438780f18fda1ad40aa80fb012e180c37a81cd055a20b451480f082ab23b4720882c80f7000405b8097000a02943f686b501b61a0c6148cfd0dea202c03d414196a2001206dc70f0c0502de00080050d0602940b2801f136602dc06d81410e1e055448e8e53119102de00080a5000a059400f8005123a237c464878710fe02dc0af416580021a0c19f8659198a356422380330409055649589211246232c1618661093e15f40e28393179a052c1ba4141911a220c43c8a051101036e476887b1c82230c4708a63156610c406d8534826f162c3f740059b8e0012095c721016302943f64005814a001400780b10c0504a6390871b0b1a23dc1c088e28163001400780a5025213fc54d86a301622b8c382812b11bd02c6058800482570b344644129814a001400781058e42008c35140e591ca037e03a8474817f02fc4ee406980d20bdc6428078810b00043a3831900aa067417886cd076a1c22030c129121219e44504009805214c407188c9072602144b340059b8e1ebc0048005127e388c40d88e511f203946f78c7b182a09b4260850c800b0024002881f11ce23ec6d0835b07aa1c74072803500e60f4a002c00900c2187c33389fd00ea182405288df03ea080c06f80050ec623c4072c3850739037e479892106b60e143dd848e8013000474c87af0012018406f810501be029433389fd03ea237a06fc0a5122e029400480610c3e199c4fe80750cfa04ac2fa88df01ca0014262835f0e3e037c464412b8cce187c03a89fd01f303e446f410591ce234c24e892481cb0414465402d9b4600b2004c6930012029448b40098f5e199c4fe862b00c20294333861f00ea080c489821103ea04dc3908143058e07d433382110c3e01d410181370d6a19f44878005098a04cc00440b586fe1c2439685af084d0186030853101ca17d4095893f128a239440d88d1016a04161c982cd020a2082095c0a5123a02940958916820b2f344ea8104825703942fa8061014a14c433389fd0c1218ac0fa812a827b00043a382c9018e29da095c8c90a9e0b3426540e5814a2454052891d014a245c03080a50a62187c33381410c1201d433e88df01ca080c4678477059a04165f3846e80c3029448a80a5123a029448b813d020a029433389fd0c5607d4095861f0cce19f403a821111e221fc1ad8385017a1eec030413d814a2454052813d122d053e629807d045205360ee81ee827b029409e891c828700043ab8342827b199c4fe81050bea084431581f5024604da09cc0010aa21f0c537849a8247000439083190e8e048c20384f2826f199c30f80750e36195438e412380021d1c18c86b50e42101c0d0411b80020c6412384950d561ab415881b90e12069a082c105022302940054105814a24740528915014a237c4fe89170cc203e6101891281e70ac427b40b5805207d42e188d110c20b341c98cbd010a11cc05a40e78cc2080c44e8981119d03960fa89370b6600b206fc137156d03764a289350183) (ReplayFast.packedGroup 6 0x1c417980850eae1d1c38d858b0c321bec16082c707ba01fc02c8e9d054201a4103406193fa168c29e4015802200141808015005a00c6052802f91920c3443f402d8002154c0cf82a305d200b40be83c706e214443df8b32805b00041d782e8802b029448e800100220294164870f029e050c00a802b93fa1c6c2c888df122a078c48b4015800208a403f80a50592050c3a3871b0e3a162c1ac84190f060dfc6fa4011802200ac0178dc7000200142bb8891003e018401681b1002a27f418580e711a100be000802b0022083c3878031003e01f400a890d13fa252c476893d11b224ac4a2843b038a0b3430f86530e0a01d452981e703110056000801f00fa038c0178937126a233c23b8921120a00546508ab109d20cf2018c005023621ec18688c2805f00040168cb307920014071801f00fa27f401781c51a1e127c0e582ab0f5209dc18b82b7059a0e4c133402f800a390447080b911ba1cb41708768805700441e4802f0056371c018406d846e030418a87f88063314c4fe803103ae163456980c10bf6252c4958945097a187c0434031926a238c0f680d48057000401780110e1e00c44a5882b127a24ac01589448063000400882dd005e1c3c164820f079200c449b893511c6205c490861f0cce145c2df87050e5a2d5424882d5072e0e541c340318062030433289fc805f1ebc000870f005e001462989fd00da02dc05288df023a0c544508099113d01b60528913005e004462980a513fa001418088df01ee04840368295056200043848275040a2e1c744406d80020dc41e480f302ee02d406682db1d3a04240da402f805e0294489402f8f5e00043878011000a0c0401780a511be03dc090806d01610486147899280db0a541588001045201b43eb820481ef012c65989168163203c1e480b101e7162c2d68147027609f2058c001016a1e04198402f8002083c16e83c9000a038c003831700fa1ea43d587ad0f1a27f405288df093e07140c589db04ee072c0a58d0f0cc224fa008c3c9000a00bc058889101c615dc0788237002103c644e830b119d00466e38001016200bc0028891003e018431589fd002224dc49a80e71279004600080b1005e0014448801f00c20c04052862b123a24b42d785b90022012a03dc86100f61caa008c00101ba03c400882cb011a15042a4828f019e03dc1b88dff05b61ad40de842281630004017862b000a1c3c08d80f3014a24742a780b0823710fc08d88cf061a220a08dc1c5093e047418688d31002046c468411d893e071444387f5110a046e659814481e7029448980010e1e00bc052862b123a24b42dc804b014a2474000802f003e0294315892d0b5e03c4000801101ba0234165828f0a8215241b880f7052d03c604682951912093a046c0ef011a033206ec2a7056203bc213808d828e211203dc5b9051100be000862b07920014017808d0e1e000403d80a5057a0dfc48e80b19376244a03dcc5313fa037405b807b01820c54453408d800200bc31580050602023405b870f016103661538abe8163000462980a501621364153804b0562046c21380ef028e2a6205bc89d062a220a058c70900fe3a741528b8703b61254098804b123a094448b408d800200bc31580a5055232dc06886fd048202dc17f81db03721364030854908623224359870f016100be000862b07921c3c017807d13fa023406e81ed01aa03043d740d5926e078c49e408d80021c3c002862b005e01f4114807f05920c0417f80a5011a02442a08543089e178406b82f5038e08c2046c00104520bfc03f84d9196e034441b81db0a9210c4227809b012604840fd8057169e0234058ca9b009625c2046c3c3081100be114807f05921a5401780a512262b541fc407f80022eb4102402f800208d401786950e1e08a403f82ff0a92036411c8509000203cc16486f709ee2efc264830f03f60864046404b8e4207143f7871d123a24642c9835d093e203c025407b8fea221c4468883038a078a02ec05d053609640c6404b825a0b8c1a6400580021c3c0024019823a0352002c0a5000a00643014005814a0014351801905ae00a639080228013000418c82fb137215241d4897e800b006409580a507920064390807b000a192c05880950fde116c025871d06be0d7448e800901e2163c0148903121e12ec096412580021d1c19387e9033e0b0416383b507e208e40bc82f9020e04d40518e8a81ab000418c8757026a0be417b82ae801300641e4807b01620254025872108b602943f7800901e2163406a887e81e301ec00c80a501620f2404a804b01e21fba08ec00105e60c6408c83b90d9a0a8412141199ace1cda004c7ef012a011439080f100460d04004891c81e31c8438e835d06be116c48e89151232188429e84bf06ae127c0968287069902c60028685014a01ec4f280b101cb149448a40b1800a083c05283c900321c8403d864b00961c741af835d0e421c7422d89191192247448a8903104a1044092404b8e42116c3f7871d027e23a44728621097e039200cc00f014a24740588019014a237c2fb8699000a192c6fd802911e21c645418385165e0f4c27482930901006600c8005009602c434c807b0c96029404ec903123a0a744874019800a012c34c80a50032027204fc00115321a145908a2f150a28ac11c809f0231006600080190d8e)) (q (ReplayFast.packedGroup 6 0x5ba003c0010e1e00040038009000a0054448801f00321c440cf8747008a15dc180804300fd006600a8009000a06c400380a501e215dc464830b0f3d00560008011000a0c0434282c9002a1d1c00c822d007a031c37d401980021d1c164868505d2133c1b84015800a002401880111b8e00b405280050602002400380ab005e1c8448e801d0032132426a80150326012c0858d9102f6014a00ac01d0022371c01680a5000a0c040048007015600bc48e801909aa13241648685099e005408b804b00650056000801d0022371c01680a5000a0c040048007015600bc390891d0032135426482c90d0a133c00a809b00663644011833080670004085810d07d20b6c111865a8033007416480110d0a1bdc2668019005a19ac0028301002a002400380a5015600bc02b825d00aa371c39080330326012c0858d91006e014e011807880971c84011817680671a1411c81f917a219741bf8d57196a1b0c396401d800200446e38009000e00b40028301014a02ac01780150d0a0dc40198bbf0d9e07ec2d681cf00de016c08081f907da0f1c00e837f02fa05d403c890f139e11aa019c00106e20b2437b80a900d637ac12f89c50332366402c402f80020b2434281eb1532028c0cc85b70216285407f402d8002002400f80a5000a0024017402784420002003c0010012001418080071122007c02280270e8e067c2a98052804f00043878001000a002400380f11122007c0228011060215dc0d883c90c960294496806d0b5e16ec2dc880f009601ec34c80dd011a120414a828f051608e40c980cf020e028c16c8a9902521ab2003c0050012001c01840198a0a1bda003c01100120014180802d014a1a1400380cb0cb1001e0028301000e00561ec8000800f00046e382c9000e1a1406980150e8a28ac000809b0126008c18d40158d0a28ba004c001000a00240088c290e22009a004c0010e1e029448e80a5002200141808015001205940218c29003200cc09b40438022192c46f880f03da243c4818915013a02b433080a68013000428184550baa2984004811901ae126436640158f5e000438780a50022005461483c9000a010c05b808502ca237c036880f038a15f4330814b00c227540258033829200ca030c00106fe0cbc4dc84d9168a30ac01b84f4808702940088015079200141808279101e0184021872d000216bc6148279008a02ac28384330a2a018c6578c850d86023409b4063800216bc28385150866018c0868e8908d20c3c0774063800216bc04d8db908a20c3c24c85ad0d85010e0008005060210cc1bf8e9d137208040218e8880c30304489404388a21364187840b16f210bc01984b30c560a1c1964015814a24740088015000a02941e48301008602dc030809100da018c1bf8d67159e1cb2031c00107723a744dc80d90402035a030cb510021010e0008b1f0a2a32dc068837f0e5a16bc6ad40158d0a165c164851c8023004400a8005014a03f418388c880570a644804015802200540528005004f23c41888898802b00440528015000a21fc18988f0802b000401380a5041e005400880e302b2371c03e8917123a23c448a86430c3e19f4481890f0bea181419e4027802200540528005041e23c41898488802b000405280150e1e002a00ac0010022245c48e80630fda203c36080f88023000400280150086018400888910aee007c38884b0802300140218011010e01846e38c53014a27f443f83151142227c0fa88928023000416e8061002a038c3888011123a245c48789030b7e009a008c00100c200443888043123a000438887131b8e314c002802b06021ad4390808f098e1aaa047c0010e220dc419a80a30d5a3a6c16d40618002010c00a80110e8e00141808061112215dc00f819f008a01fe034853707ea0dc41bf828d0a22201a034c0010e220b04163807f077e0494348813480c3001402183010022026400a8dc7014a01a40308085913e0c54442406980020264042874705820b1c03f83bf00b2056c0a083e504720a8403c8069011e1dda030cc53014a17d40a1871b00c21c7204cc0010eae1d1c0cf852700fe186417283bf06e20b1c3f4407f85ee124a021c001002a0044002870f008601fc058843f013237841168667038627f40fa40b1800201fc021870f002a004438882a306fe191c4a588ed11b224ac0b0894480ff0b24008874700fe144c34a86fa8133221c18688d280ff0004008870f00fe02640028043087e0b2400a8747060201f401e80c70e3a0d6460d8783032e37ac4ee8231082e06f454d86371b55026635a87b5007a04f203fc001008600540088747000a0c0400f871105460ba41bf837306e20b9428881350b5e0be41e3826915321cb44a588ed11b2068c65f894e8087004402187af00021c3c16481430eae1d1c0528a670055010e008801500020b240a187570e8e0294116871b0e3a162c1ac81350f060bdc3844015800200443a38005060200540218891003e154c0cf804500a7043c067874b05820fdc1b8828d1665010e000801500221d1c00283010eae029432f808700fe371c629804300e21f8401540438002197c02180a50aa207745378c230132014c2688371066a074c70f4099800215440ee8a6f0cbe010c61187471d2a286c3c98709170e1b3420a8494810f229c18a888c80ff00046e381230272) (ReplayFast.packedGroup 6 0x1201fc313017900064b4800080670db4000402f86ce0002005cdc7001500ae629872115361c6c2c785910e0a226448a88c9122e246456e8c6d10620b444f483fb0749002e00580050f460004005800f0d461c440144023814a008a00ec74f11e1005e1df80128017371c052891d014a00740058017005e255c01585f5000a00cc027871f0e361fbc1ac86b5023e0d441bf8283139e00fc487404b922e19a4025404f803a038c2c888f10b1e203c48a88c9185a19a40d5812d071227fc3c5872b031a1382019c00500b202542fa80050b16004c027402f802e00ac005802f014a247400080a5063a00cc028864b122a2a44064809c80a30004052831d0192019a019c001003a029418e80050b2223c42c78057101e24543258c2d025a028404e8cb701a20aa4057820112fe0d22017c00b002e025401580a5123a17d40028051005e001200bc00b00aa00cc052891d003a117c00b8b5100c723c4464837d121d005e000801d12ae038c629805700ce1c6c298872113fa1a6400b88f9113e24fc4688d4b0cd21e5c2e18389179231fc0db82d10185005e00e89570e3e09cc07188f10cd20d8c01a87630eb6399445083e3002e1d44395403380aa00ac005800500660294031891d00cf314c00e8057101e1c7c32388f1122a245c1b0838d0095018e000831d196e2c7c06880af017d015e478858f101e226448a891714fa1ee407540558056002c0528055123a0074052805700c61c6c3f786b502a1018e2fa80050b16004c390871d007a1c8402d4057800a015c02cc71f0fde0d64010c52d0042004a02bc0050b16323c009c0130001015600280a50056002c019891d000a0154017c71f0fde0d642968487005d015662985f5000a01462c580e1009f1c8402d871c807b226433a8914802714b4009403380660002010c02106a900ae00e8005012e00ac01e80a500461ad43908055123900f6005802b012a007404b80a5123a00f400c8957006e01441968919122a010601c88c8807b002c0158095014a007448e8005066e010c01e8721003e1fbc196891908b60d8448a8903027e1884529808b122604b44878c9907c2296a015c7af001600ac02080a5003a130a025c3630ec501060008005014a0104019c6830065010600e80188057007404b800b014a00ac4ab801900a21a0c38e8031122a232448c80390cea226201cc6210e3604fc00283370fba209425f8075009e060423a87c70f420e244ff8a03096a06b436c80768033314c00c402b80020014015866518a600ce6ac83b302d500ae00280a500860cb41ac802b0d0635644d080668057029400e801993fa23c444c89151226245c64c87b914fa15f4019876280170004020802b0e22002c48e80010e2203940008711041e006401c80010d0a1c4400e88f111920e244ff89cf0b5e016448740458142029a00cc0010e2207f461484b08017000401587110082002c022891c8017000400c8711001501160008711003205641078039803a27f447889151192245c3348c2d060e00e2015c0010e2e00ac05280e50056010402280a5003a025c10780050046012c35a8055811200f2020c0550082000438880e50002001402b87210e2201862fa871d0fde016e22d8915094614f202cc5530509015e00081270a5a0efc009c33100260a3c33f404180020154388832900821a5400c855f0a2608bc037848d080a0efc1bb8057107a033202bc2f301990156107801d00560114052891d00a700dc072804b8e42001419b871d003e1fbc1b18361122a232448c8307071206b43108c6d097e006a01bc005004e00b6000852d006d009e002852d005a009a022c02b003a029448e8c290079010e002852d090e00b4017403d80fa27f447889151206244c2d18917185a15f421c8c9919421314019c463030d00ae000871100562472018c001000a14b401b80050a5a00c4013c355086a0d444eb83c501de05e414a86a9004e0e62015c02b006500de12a847b18ae1b1c1a3403380020074388820f11e2203c48a891311920c1c05e891714862804487402b80020074388845f041e0694425802a806300040028c570a1e1b1c379402f800a14b41a8837f07661cb411c85af01d100b6000800506b2315c38f832d0d8e162c23f402b91e2203c48e89151226243c48b85b5017a1cb410883cd071a0e2c25b401d80021c3c0008005002a04bc388832706ce007402280950056067c3a387e917b20fc41bf83a30e9601a4323891c80570f240028337003e004606d8010803f1c843f7832d08b62454481813f1232188403a8a5308e900760008005002a0c9c38883670792007c1cf836f04f2314c00e8083150e2a643bb8bf501e900764fe8005066e1c843f78a9b0e3a245425f813f01bd005600080050e2205b2008c001000a0d9c2968969123a0dfc0b4872c801300041b38114800b00043878009000a003c095400980020294002800f05ae1c3c0828004800f226418a887e800b00043878005000e002400880fb0056005400e895700ca029400c80430e5a16bc0818602803b00144ab817300c900660008685108603b454c815e802b001400480070056004404b816f00020054002895700ca1c3c002830100021a145158a85013600640ec84cf160a0b6a00cc68500321bec37982c5013e1b3a00cca2f0151005600289571486))) (q (q (ReplayFast.packedGroup 5 0x1c0048721014a1c7422d87ef027e00042c788f106c2247448c80a1025900060048721014a1c743f7804b000e002c006802500121c8400080a50e3a1fbc09f845b000a0cdc48c891d122a000c6368621104a21fc01c81c1037e12fc23a814b025a1dec3e08011121e181424183e113a225f434f40118a622d44481891300763264062400d80121c84052871d0fde083c001c13f0e42116c48c891d122a31b4310826f097e04b400d87c1000606bc1194009800e0004325800b0d320294004802513660034028887f0bea247448a889911e202cc6168669121e2d44481803b1842004438d871d0b1e052c0b387890eea02041e583d10e5601741f140118d7e00ec01a81670f961dd426d80810c6632ec1e78072801b02940028007005a247402180268013002c00080a50d32001c325820f1852073403289b30012245447888c9003a018c616839d09522d4438082cf05a2240c529801b041500260008c29006d001e00283370792029400387210fde1c7422d813f009e00242c789151232003444c4009814a001c027800b00021c8438e83c9000a0cdc00f8919123a24540b288910081001e00080a50c96001434c8677000e002400b891d0166243a004c0a507920042003c0150002002c05283c9000a00245a880db120617d4003891d101e21fc44c80130d6a2a6438e871b0266163c2324013805e047c6568046801b070423a400180021a8c01f8005001e1c84006871b014a07fc015873f0af22b8a000c0010e4200fc00c80a500260f2402b871a80270294000803f0025006605280490032000439080a500c1012e2fa805a809300fc00080a50792004e0028337123a06cc48b40018d3200fc00580a500920004571891d0026203c43f8915122e226448783c90422015c1dd40138016001419b887f123a24542d18917121e2e4465080bb03750006002852d0002004c03383be80030154002852d00160294024803f005e05746b680010b5e0dfc39688c9114e252c446892b03ca0bba024c0a5007e01344fe804900ae1c6c38f827311e22474025891480af015c48e4049800a14b402c804900cf00cc3684059809a01560528019923a029401f8018809b27f4002803f014a0f2400480db009a2f7438d871f0d6a09cc0a6803f014a0f2406d800b00e221fc3ac8007123a245448b88991206055c2e1803b08261312026c00500120f24005858b03fe16342c78591101e21fc003891d122a245c44c874709e6240c53e804c807f029401f800500aa1a8c014c7a300510156007803f802a0294107800b13fa21fc478891d122a00fc48b4051801621fc0ff88f112261d7c48e404f82da) (ReplayFast.packedGroup 2 0x3940018015000e0294107884b0012002c03280070c9621fc478891d1232243c00e88c902e2181461b815313aa017c16785e68013001c0008665136d000e00a80a5041e001c0008665000a07340018c2900a6025c01840079b8e0444000cdc70001000e00b80330041000605280010d46001400780288003)) (q (ReplayFast.packedGroup 1 0x3c39080228007029400a8003000e1c843f7871d11e216441b0880f123a011448c40078006005400380a500020734614806316a20392001c0a50002) (ReplayFast.packedGroup 0 0x44c6e380030002029401e40039b8e001400186a30f46))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438425 : (runProg 6 (evenMask 217) (s2438425,get4 s2438425 0) p2438425).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1315 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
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
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h42 h44 h58 h59 h61 h62 h64 h119 h120 h122 h126 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438425 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3909,(R u1 Z15 1),(R u1 Z15 1)⟩,Z939,(R u1 Z1655 1),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u1 Z370 1),Z4022,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1099 70),Z1842,(R u120 Z2678 120)⟩,⟨⟨Z564,Z4101,Z564,Z564⟩,Z1375,(R Z2035 u56 56),(R u57 Z2927 57)⟩,⟨Z739,Z1535,(R (R Z2323 u105 105) u125 125),Z3441⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3928,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z979,Z1730,(R u57 Z2493 57)⟩,⟨⟨Z454,Z4042,Z454,Z454⟩,(R u71 Z1142 71),Z1884,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z613,Z4124,Z613,Z613⟩,Z1407,(R Z2086 u42 42),(R (R (R u62 (R Z3182 u61 61) 62) u64 64) u190 190)⟩,⟨Z786,Z1562,Z2362,Z3524⟩⟩,⟨⟨⟨Z187,(R Z3958 u42 42),Z187,Z187⟩,(R Z1025 u5 5),Z1772,(R u122 Z2581 122)⟩,⟨⟨Z495,(R Z4062 u26 26),Z495,Z495⟩,(R u120 Z1198 120),(R u6 Z1925 6),(R u62 Z2771 62)⟩,⟨⟨(R u70 Z661 70),Z4148,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1452 u61 61) u157 157),(R (R Z2217 u105 105) u123 123),(R u120 Z3299 120)⟩,⟨Z858,Z1582,Z2395,Z3661⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3989,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1057,(R (R Z1820 u44 44) u164 164),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z526,Z4080,Z526,Z526⟩,Z1328,(R u7 Z1973 7),(R Z2830 u56 56)⟩,⟨(R u7 Z697 7),(R u62 Z1496 62),Z2269,Z3375⟩,⟨Z903,Z1625,Z2420,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3913,(R u65 Z26 65),(R u65 Z26 65)⟩,Z948,(R u65 Z1679 65),Z2471⟩,⟨⟨(R u1 Z383 1),Z4027,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1105,Z1849,(R u120 Z2684 120)⟩,⟨⟨Z575,Z4107,Z575,Z575⟩,Z1383,(R u120 Z2043 120),(R u122 (R u121 Z2975 121) 122)⟩,⟨Z758,Z1541,(R (R Z2328 u105 105) u125 125),Z3470⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3934,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z983,Z1742,(R u57 Z2502 57)⟩,⟨⟨Z468,(R Z4048 u26 26),Z468,Z468⟩,(R u71 Z1153 71),Z1892,Z2736⟩,⟨⟨Z622,Z4129,Z622,Z622⟩,Z1415,(R u122 Z2160 122),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z791,Z1566,(R Z2378 u126 126),Z3581⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3965,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1035,Z1777,(R Z2590 u113 113)⟩,⟨⟨Z503,(R Z4066 u42 42),Z503,Z503⟩,(R u120 Z1207 120),(R u70 Z1941 70),(R u120 Z2783 120)⟩,⟨⟨(R u70 Z670 70),Z4155,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1457,(R (R Z2222 u105 105) u123 123),(R Z3313 u126 126)⟩,⟨Z875,Z1587,Z2401,Z3689⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3995,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1069 6),Z1827,Z2650⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4085,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R (R Z1344 u59 59) u155 155),(R u7 Z1978 7),(R u120 Z2898 120)⟩,⟨(R u7 Z706 7),Z1509,Z2274,Z3382⟩,⟨Z916,Z1629,Z2425,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3918 u42 42),(R u65 Z33 65),(R u65 Z33 65)⟩,Z952,Z1705,Z2479⟩,⟨⟨(R u65 Z405 65),Z4033,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1118 7),Z1857,(R u120 Z2690 120)⟩,⟨⟨Z579,(R Z4114 u42 42),Z579,Z579⟩,Z1393,(R u120 Z2051 120),(R u122 (R u121 Z2982 121) 122)⟩,⟨Z768,Z1546,(R u62 Z2339 62),Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3946,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z998,Z1746,Z2551⟩,⟨⟨Z473,(R (R Z4052 u26 26) u42 42),Z473,Z473⟩,Z1174,(R Z1902 u69 69),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R Z632 u69 69),Z4137,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1424,Z2170,(R (R (R Z3258 u119 119) u123 123) u125 125)⟩,⟨(R u1 Z804 1),Z1571,Z2383,Z3610⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3969,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1043,Z1784,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z510,Z4070,Z510,Z510⟩,(R u57 Z1232 57),(R u70 Z1949 70),Z2817⟩,⟨⟨(R u70 Z677 70),Z4166,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1477 u89 89) u125 125),Z2254,Z3320⟩,⟨Z884,Z1601,Z2411,Z3703⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4003,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1076 6),Z1833,Z2657⟩,⟨⟨Z554,(R Z4091 u42 42),Z554,Z554⟩,(R (R Z1348 u59 59) u155 155),(R u71 Z1997 71),(R u120 Z2903 120)⟩,⟨(R u71 Z721 71),Z1518,(R (R Z2297 u61 61) u173 173),Z3388⟩,⟨Z925,Z1636,Z2433,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3924,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z975 u148 148),Z1722,Z2485⟩,⟨⟨Z448,(R Z4037 u42 42),Z448,Z448⟩,(R u7 Z1127 7),Z1879,Z2700⟩,⟨⟨Z607,(R Z4118 u42 42),Z607,Z607⟩,Z1402,(R u57 Z2078 57),(R u62 Z3178 62)⟩,⟨Z777,Z1552,Z2356,Z3505⟩⟩,⟨⟨⟨Z141,Z3952,Z141,Z141⟩,Z1002,Z1752,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z481,(R Z4056 u26 26),Z481,Z481⟩,Z1191,(R u6 Z1918 6),Z2760⟩,⟨⟨(R u6 Z647 6),Z4142,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1430,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3262 u119 119) u123 123)⟩,⟨(R u65 Z830 65),Z1576,Z2390,Z3633⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3983 u26 26),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1053 u69 69),Z1795,(R (R (R Z2641 u113 113) u119 119) u123 123)⟩,⟨⟨Z519,Z4076,Z519,Z519⟩,(R u122 Z1315 122),Z1958,Z2821⟩,⟨(R u7 Z688 7),Z1481,Z2262,Z3351⟩,⟨Z897,(R (R Z1613 u64 64) u160 160),Z2415,Z3757⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4017,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u70 Z1091 70),Z1837,Z2667⟩,⟨⟨Z558,Z4095,Z558,Z558⟩,(R (R Z1371 u89 89) u123 123),Z2011,(R u120 (R Z2909 u119 119) 120)⟩,⟨(R u71 Z729 71),(R Z1531 u126 126),Z2304,Z3422⟩,⟨Z931,Z1640,Z2439,Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3910,(R u1 Z17 1),(R u1 Z17 1)⟩,Z942,(R Z1661 u161 161),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u1 Z377 1),Z4024,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1100 70),Z1846,(R u120 Z2679 120)⟩,⟨⟨Z566,(R Z4102 u42 42),Z566,Z566⟩,Z1380,Z2038,(R u57 Z2928 57)⟩,⟨Z749,Z1537,(R Z2324 u105 105),Z3443⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3929,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z980,Z1731,(R u57 Z2496 57)⟩,⟨⟨Z459,Z4043,Z459,Z459⟩,(R u71 Z1144 71),Z1886,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z616,Z4125,Z616,Z616⟩,Z1409,(R u122 Z2155 122),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z787,Z1563,Z2366,Z3545⟩⟩,⟨⟨⟨Z188,Z3959,Z188,Z188⟩,(R Z1027 u5 5),Z1773,Z2583⟩,⟨⟨Z496,Z4063,Z496,Z496⟩,Z1200,(R u70 Z1935 70),(R Z2776 u56 56)⟩,⟨⟨(R u70 Z664 70),Z4150,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1453 u61 61) u157 157),(R (R Z2219 u105 105) u123 123),Z3300⟩,⟨(R Z866 u26 26),Z1583,Z2396,Z3663⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3991,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u6 Z1063 6),(R (R Z1823 u44 44) u164 164),(R (R (R Z2646 u113 113) u119 119) u123 123)⟩,⟨⟨Z527,Z4082,Z527,Z527⟩,Z1334,(R u7 Z1974 7),(R Z2831 u56 56)⟩,⟨(R u7 Z701 7),(R u62 Z1497 62),Z2270,Z3376⟩,⟨Z905,Z1626,Z2421,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3914,(R u65 Z27 65),(R u65 Z27 65)⟩,Z949,(R (R Z1687 u105 105) u113 113),Z2473⟩,⟨⟨(R Z391 u137 137),Z4029,(R Z391 u137 137),(R Z391 u137 137)⟩,Z1110,Z1850,(R u120 Z2685 120)⟩,⟨⟨Z576,Z4108,Z576,Z576⟩,Z1384,(R u120 Z2045 120),(R u122 (R u121 Z2976 121) 122)⟩,⟨Z760,Z1543,Z2329,Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3937,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z986,Z1743,(R u57 Z2503 57)⟩,⟨⟨Z469,(R Z4049 u26 26),Z469,Z469⟩,(R Z1158 u119 119),Z1895,(R (R (R Z2747 u113 113) u119 119) u125 125)⟩,⟨⟨Z625,Z4131,Z625,Z625⟩,Z1418,Z2161,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z792,Z1567,(R Z2380 u126 126),Z3582⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3966,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1037,Z1778,Z2594⟩,⟨⟨Z504,Z4067,Z504,Z504⟩,Z1210,(R u70 Z1944 70),(R u120 Z2791 120)⟩,⟨⟨(R u70 Z673 70),Z4157,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1462,Z2250,Z3317⟩,⟨Z876,Z1590,Z2404,Z3690⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3999,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1071 6),Z1828,Z2651⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z4087,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R (R Z1345 u59 59) u155 155),(R u71 Z1988 71),(R u120 Z2899 120)⟩,⟨(R u71 Z714 71),Z1510,Z2275,Z3384⟩,⟨Z919,Z1633,Z2427,Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3919,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z953,(R Z1715 u42 42),Z2482⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z4034,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1120 7),(R Z1874 u5 5),(R u120 Z2691 120)⟩,⟨⟨Z580,(R Z4115 u42 42),Z580,Z580⟩,Z1394,(R u120 Z2054 120),(R (R u122 Z2998 122) u126 126)⟩,⟨Z771,Z1547,(R u62 Z2343 62),Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3947 u26 26),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z999,Z1748,Z2560⟩,⟨⟨Z474,(R Z4053 u26 26),Z474,Z474⟩,(R Z1186 u56 56),Z1905,(R (R (R Z2752 u113 113) u119 119) u125 125)⟩,⟨⟨Z633,Z4139,Z633,Z633⟩,Z1426,Z2181,(R (R (R Z3259 u119 119) u123 123) u125 125)⟩,⟨(R u1 Z806 1),Z1572,Z2385,Z3611⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3970,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1045,Z1786,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z512,Z4071,Z512,Z512⟩,(R u57 Z1234 57),(R u70 Z1950 70),Z2818⟩,⟨(R u70 Z679 70),(R Z1478 u125 125),Z2256,Z3321⟩,⟨Z894,(R (R Z1609 u64 64) u160 160),Z2412,Z3743⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4005,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1077 6),Z1834,Z2661⟩,⟨⟨Z555,Z4092,Z555,Z555⟩,Z1356,(R u71 Z1999 71),(R u120 (R Z2906 u119 119) 120)⟩,⟨(R u71 Z723 71),Z1519,(R (R Z2299 u61 61) u173 173),Z3390⟩,⟨Z926,Z1637,Z2434,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3925,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R Z976 u148 148),Z1724,Z2486⟩,⟨⟨Z450,Z4038,Z450,Z450⟩,(R u7 Z1129 7),Z1880,Z2706⟩,⟨⟨Z609,(R Z4120 u42 42),Z609,Z609⟩,Z1403,(R u57 Z2080 57),(R (R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z778,Z1553,Z2357,Z3517⟩⟩,⟨⟨⟨Z161,Z3954,Z161,Z161⟩,Z1003,Z1754,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨Z484,(R Z4057 u26 26),Z484,Z484⟩,(R u120 Z1193 120),(R u6 Z1920 6),(R u62 Z2761 62)⟩,⟨⟨(R u6 Z648 6),Z4144,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1434,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3263 u119 119) u123 123) u125 125)⟩,⟨(R (R Z840 u89 89) u113 113),Z1578,Z2392,Z3635⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z3984 u26 26),(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1054 u69 69),Z1797,(R (R (R Z2642 u113 113) u119 119) u123 123)⟩,⟨⟨Z521,Z4077,Z521,Z521⟩,(R Z1316 u89 89),(R u7 Z1965 7),Z2823⟩,⟨(R u7 Z691 7),(R u62 Z1485 62),Z2264,Z3352⟩,⟨Z898,Z1617,Z2416,Z3811⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4018,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u70 Z1093 70),Z1838,(R u120 Z2674 120)⟩,⟨⟨Z559,Z4096,Z559,Z559⟩,(R (R Z1372 u89 89) u123 123),Z2016,(R u120 (R Z2910 u119 119) 120)⟩,⟨(R u71 Z730 71),(R Z1532 u126 126),Z2306,Z3424⟩,⟨Z933,(R u1 Z1644 1),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3911,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z945,(R u65 Z1670 65),Z2468⟩,⟨⟨(R u1 Z379 1),Z4025,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1102 70),Z1847,(R u120 Z2680 120)⟩,⟨⟨Z569,Z4105,Z569,Z569⟩,Z1381,(R u120 Z2040 120),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z751,Z1538,(R (R Z2325 u105 105) u125 125),Z3446⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3930,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z981,Z1733,(R u57 Z2497 57)⟩,⟨⟨Z460,Z4045,Z460,Z460⟩,(R u71 Z1148 71),Z1889,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z618,Z4126,Z618,Z618⟩,Z1412,(R u122 Z2157 122),Z3211⟩,⟨Z789,Z1564,Z2368,Z3546⟩⟩,⟨⟨⟨Z189,Z3960,Z189,Z189⟩,Z1032,Z1774,(R u122 Z2584 122)⟩,⟨⟨Z500,Z4064,Z500,Z500⟩,(R u120 Z1202 120),(R u70 Z1938 70),(R u120 Z2780 120)⟩,⟨⟨(R u70 Z667 70),Z4152,(R u70 Z667 70),(R u70 Z667 70)⟩,(R (R Z1454 u61 61) u157 157),(R (R Z2220 u105 105) u123 123),(R u120 Z3308 120)⟩,⟨(R Z870 u26 26),Z1585,Z2398,Z3668⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z3993 u42 42),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u6 Z1065 6),(R (R Z1824 u44 44) u164 164),Z2647⟩,⟨⟨Z532,Z4083,Z532,Z532⟩,Z1336,(R u7 Z1976 7),(R u120 Z2896 120)⟩,⟨(R u7 Z703 7),(R Z1502 u26 26),Z2272,Z3378⟩,⟨Z907,Z1627,Z2422,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3916,(R u65 Z31 65),(R u65 Z31 65)⟩,Z950,Z1693,Z2474⟩,⟨⟨(R u65 Z396 65),Z4031,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1113 7),Z1851,(R u120 Z2686 120)⟩,⟨⟨Z577,Z4112,Z577,Z577⟩,Z1385,Z2048,(R u122 (R u121 Z2980 121) 122)⟩,⟨Z761,Z1544,(R u62 Z2332 62),Z3473⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3941,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z988,Z1744,(R u57 Z2506 57)⟩,⟨⟨Z471,(R Z4050 u26 26),Z471,Z471⟩,Z1163,(R Z1900 u69 69),(R (R (R Z2748 u113 113) u119 119) u125 125)⟩,⟨⟨(R Z627 u69 69),Z4132,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1419,(R u122 Z2163 122),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R u1 Z795 1),Z1569,(R Z2381 u126 126),Z3586⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3967,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1039,Z1780,Z2613⟩,⟨⟨Z506,Z4068,Z506,Z506⟩,(R u57 Z1229 57),(R u70 Z1946 70),(R u120 Z2792 120)⟩,⟨⟨(R u70 Z674 70),Z4159,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1468,Z2251,Z3318⟩,⟨Z880,Z1593,Z2409,Z3696⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4000,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u6 Z1073 6),Z1830,Z2655⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4089,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R (R Z1346 u59 59) u155 155),(R u71 Z1991 71),(R u120 Z2900 120)⟩,⟨(R u71 Z717 71),Z1512,Z2276,Z3385⟩,⟨Z921,Z1634,Z2430,Z3868⟩⟩⟩,⟨⟨⟨⟨Z35,Z3920,Z35,Z35⟩,Z954,Z1720,Z2483⟩,⟨⟨Z421,Z4035,Z421,Z421⟩,(R u7 Z1122 7),(R Z1875 u5 5),(R u120 Z2692 120)⟩,⟨⟨(R Z601 u5 5),(R Z4116 u42 42),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1395,Z2059,Z3052⟩,⟨Z772,Z1549,(R u62 Z2345 62),Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3948 u26 26),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1000,Z1749,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z477,(R Z4054 u26 26),Z477,Z477⟩,(R Z1187 u56 56),(R u6 Z1912 6),Z2753⟩,⟨⟨(R u6 Z641 6),Z4140,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1427,Z2185,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u65 Z821 65),Z1573,Z2388,Z3613⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3974,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1048,Z1789,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z513,Z4072,Z513,Z513⟩,(R u57 Z1235 57),(R u70 Z1951 70),Z2819⟩,⟨Z682,(R (R Z1479 u89 89) u125 125),Z2258,Z3325⟩,⟨Z895,(R (R Z1610 u64 64) u160 160),Z2413,Z3746⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4015,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u70 Z1086 70),Z1835,Z2662⟩,⟨⟨Z556,Z4093,Z556,Z556⟩,Z1365,(R u71 Z2002 71),(R u120 (R Z2907 u119 119) 120)⟩,⟨(R u71 Z726 71),(R Z1529 u126 126),(R (R Z2300 u61 61) u173 173),Z3415⟩,⟨Z928,Z1638,Z2435,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3926,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R Z977 u148 148),Z1725,Z2487⟩,⟨⟨Z451,Z4040,Z451,Z451⟩,(R u7 Z1130 7),Z1881,Z2713⟩,⟨⟨Z610,(R Z4122 u42 42),Z610,Z610⟩,Z1404,(R u57 Z2081 57),(R (R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z781,Z1555,Z2359,Z3519⟩⟩,⟨⟨⟨Z162,Z3956,Z162,Z162⟩,Z1004,Z1760,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z490,(R Z4058 u26 26),Z490,Z490⟩,Z1194,(R u6 Z1921 6),(R u62 Z2762 62)⟩,⟨⟨(R u6 Z650 6),Z4146,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1450 u61 61) u157 157),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u120 Z3295 120)⟩,⟨Z845,Z1579,Z2393,Z3641⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3986,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1055 u69 69),Z1798,(R (R Z2643 u113 113) u119 119)⟩,⟨⟨Z522,Z4078,Z522,Z522⟩,Z1322,(R u7 Z1967 7),Z2824⟩,⟨(R u7 Z694 7),(R u62 Z1490 62),Z2266,Z3372⟩,⟨Z900,Z1621,Z2418,Z3817⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4019,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1095 70),Z1839,Z2676⟩,⟨⟨Z560,Z4097,Z560,Z560⟩,(R Z1373 u123 123),Z2022,(R u120 Z2911 120)⟩,⟨(R u71 Z732 71),(R Z1533 u126 126),Z2311,Z3425⟩,⟨Z935,(R u1 Z1647 1),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3907 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3912,(R u65 Z25 65),(R u65 Z25 65)⟩,Z947,(R u65 Z1673 65),Z2470⟩,⟨⟨(R u1 Z382 1),Z4026,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1103 70),Z1848,Z2683⟩,⟨⟨Z574,Z4106,Z574,Z574⟩,Z1382,Z2042,(R u122 (R u121 Z2974 121) 122)⟩,⟨Z755,Z1539,(R (R Z2327 u105 105) u125 125),Z3469⟩⟩,⟨⟨⟨Z88,Z3933,Z88,Z88⟩,Z982,Z1741,(R u57 Z2499 57)⟩,⟨⟨Z463,Z4047,Z463,Z463⟩,(R u71 Z1150 71),Z1890,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z619,Z4127,Z619,Z619⟩,Z1413,(R u122 Z2159 122),Z3231⟩,⟨Z790,Z1565,(R Z2376 u126 126),Z3550⟩⟩,⟨⟨⟨Z190,Z3964,Z190,Z190⟩,Z1034,Z1775,(R u122 Z2587 122)⟩,⟨⟨Z501,Z4065,Z501,Z501⟩,(R u120 Z1204 120),(R u70 Z1940 70),(R u120 Z2782 120)⟩,⟨⟨(R u70 Z668 70),Z4153,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1456,(R Z2221 u123 123),(R u120 Z3310 120)⟩,⟨Z873,Z1586,Z2399,Z3670⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3994 u42 42),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1067 6),(R (R Z1825 u44 44) u164 164),Z2649⟩,⟨⟨Z535,Z4084,Z535,Z535⟩,Z1339,(R u7 Z1977 7),(R u120 Z2897 120)⟩,⟨(R u7 Z704 7),Z1508,Z2273,Z3380⟩,⟨Z913,Z1628,Z2424,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3917 u42 42),(R u65 Z32 65),(R u65 Z32 65)⟩,Z951,Z1696,Z2476⟩,⟨⟨(R u65 Z399 65),(R Z4032 u26 26),(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1116 7),Z1852,Z2689⟩,⟨⟨Z578,(R Z4113 u42 42),Z578,Z578⟩,Z1392,(R u120 Z2049 120),(R u122 (R u121 Z2981 121) 122)⟩,⟨Z763,Z1545,(R u62 Z2337 62),Z3489⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3944,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z995,Z1745,Z2541⟩,⟨⟨Z472,(R Z4051 u26 26),Z472,Z472⟩,Z1168,(R Z1901 u69 69),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R Z628 u69 69),Z4133,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1423,(R Z2165 u105 105),Z3247⟩,⟨(R u1 Z798 1),Z1570,Z2382,Z3602⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3968,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1041,Z1783,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z507,Z4069,Z507,Z507⟩,(R u57 Z1231 57),(R u70 Z1947 70),(R Z2804 u126 126)⟩,⟨⟨(R u70 Z676 70),Z4161,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1476 u89 89) u125 125),Z2253,Z3319⟩,⟨Z882,Z1595,Z2410,Z3701⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4001,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u6 Z1074 6),Z1832,Z2656⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4090,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R Z1347 u59 59) u155 155),(R u71 Z1993 71),(R u120 Z2902 120)⟩,⟨(R u71 Z720 71),Z1513,Z2283,Z3386⟩,⟨Z924,Z1635,Z2432,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3923,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z973 u148 148),Z1721,Z2484⟩,⟨⟨(R (R Z446 u26 26) u42 42),Z4036,(R (R Z446 u26 26) u42 42),(R (R Z446 u26 26) u42 42)⟩,(R u7 Z1126 7),(R Z1876 u5 5),Z2697⟩,⟨⟨(R Z602 u5 5),(R Z4117 u42 42),(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1396 u26 26),(R u57 Z2076 57),(R Z3103 u123 123)⟩,⟨Z775,Z1550,(R Z2351 u42 42),Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3950,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1001,Z1751,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z480,(R Z4055 u26 26),Z480,Z480⟩,Z1190,(R u6 Z1915 6),(R u62 Z2758 62)⟩,⟨⟨(R u6 Z642 6),Z4141,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1428,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3261 u119 119) u125 125)⟩,⟨(R u65 Z824 65),Z1575,Z2389,Z3632⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3980,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1051 u69 69),Z1794,Z2630⟩,⟨⟨Z516,Z4074,Z516,Z516⟩,Z1312,Z1952,Z2820⟩,⟨Z686,(R (R Z1480 u89 89) u125 125),Z2260,Z3328⟩,⟨Z896,(R (R Z1612 u64 64) u160 160),Z2414,Z3756⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),(R Z4016 u26 26),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u70 Z1089 70),Z1836,Z2663⟩,⟨⟨Z557,Z4094,Z557,Z557⟩,(R (R Z1370 u89 89) u123 123),(R Z2005 u119 119),(R u120 (R Z2908 u119 119) 120)⟩,⟨(R u71 Z727 71),(R Z1530 u126 126),(R (R Z2301 u61 61) u173 173),Z3417⟩,⟨Z929,Z1639,Z2437,Z3904⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3927,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z978,Z1727,(R u57 Z2490 57)⟩,⟨⟨Z453,Z4041,Z453,Z453⟩,(R u71 Z1139 71),Z1883,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z612,Z4123,Z612,Z612⟩,Z1406,(R u57 Z2083 57),(R (R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64) u190 190)⟩,⟨Z784,Z1561,Z2360,Z3522⟩⟩,⟨⟨⟨Z163,(R Z3957 u42 42),Z163,Z163⟩,Z1022,Z1763,(R u122 Z2578 122)⟩,⟨⟨Z493,(R Z4060 u26 26),Z493,Z493⟩,(R u120 Z1196 120),(R u6 Z1923 6),(R u62 Z2770 62)⟩,⟨⟨(R u6 Z653 6),Z4147,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1451 u61 61) u157 157),Z2214,(R u120 Z3298 120)⟩,⟨Z849,Z1581,Z2394,Z3651⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3987,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1056 u69 69),Z1799,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z525,(R Z4079 u42 42),Z525,Z525⟩,Z1327,(R u7 Z1968 7),(R Z2829 u56 56)⟩,⟨(R u7 Z695 7),(R u62 Z1491 62),Z2267,Z3373⟩,⟨Z902,Z1623,Z2419,Z3818⟩⟩,⟨⟨⟨Z368,(R Z4021 u42 42),Z368,Z368⟩,(R u70 Z1097 70),Z1841,Z2677⟩,⟨⟨Z563,Z4099,Z563,Z563⟩,(R (R Z1374 u89 89) u123 123),(R Z2034 u56 56),(R u57 Z2926 57)⟩,⟨Z735,Z1534,Z2317,Z3427⟩,⟨Z937,(R u1 Z1649 1),(R (R Z2459 u64 64) u176 176),(R Z3908 u26 26)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438425 ok2438425)
