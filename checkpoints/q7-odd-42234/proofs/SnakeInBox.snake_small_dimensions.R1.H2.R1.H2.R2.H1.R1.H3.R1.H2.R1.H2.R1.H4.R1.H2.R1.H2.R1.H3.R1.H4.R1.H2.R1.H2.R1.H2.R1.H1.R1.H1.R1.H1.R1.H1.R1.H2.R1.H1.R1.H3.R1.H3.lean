import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2174530 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3391803) (lf 286725) (lf 286725)) (lf 4228243499) (lf 5436448843) (lf 132506789159081)) (node (node (lf 139273) (lf 3424615) (lf 139273) (lf 139273)) (lf 846777897163456660) (lf 8855378520966094717072) (lf 132507192090799)) (node (node (lf 14832607389) (lf 16107044869) (lf 14832607389) (lf 14832607389)) (lf 1548461) (lf 999919527894007962) (lf 2039929)) (node (node (lf 1384489) (lf 139650057355316) (lf 1384489) (lf 1384489)) (lf 5167947843) (lf 141302345490641) (lf 3252619))) (node (node (node (lf 303109) (lf 3227975) (lf 303109) (lf 303109)) (lf 1450033) (lf 14832738501) (lf 131407546245291)) (node (node (lf 5704491029) (lf 3359091) (lf 5704491029) (lf 5704491029)) (lf 12416622761) (lf 46734814781461) (lf 9372026984762365821102)) (node (node (lf 3422855203) (lf 15704580202) (lf 3422855203) (lf 3422855203)) (lf 17114325151) (lf 14832853197) (lf 17248919773)) (node (node (lf 8560081976655523119240) (lf 136352864600136) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 5302198343) (lf 811043) (lf 3244301))) (node (node (node (lf 237573) (lf 3342673) (lf 237573) (lf 237573)) (lf 1466419) (lf 14027448523) (lf 7584194637)) (node (node (lf 155035032059931) (lf 3416479) (lf 155035032059931) (lf 155035032059931)) (lf 34638576115739) (lf 990909030104334484) (lf 132507192107185)) (node (node (lf 29139809902627) (lf 15033171985) (lf 29139809902627) (lf 29139809902627)) (lf 12685025441) (lf 6376087631) (lf 141304358953183)) (node (node (lf 102816082649251) (lf 128657893703776) (lf 102816082649251) (lf 102816082649251)) (lf 1477224663142154308) (lf 195720318304292) (lf 3195163))) (node (node (node (lf 918828892453732484) (lf 3342685) (lf 918828892453732484) (lf 918828892453732484)) (lf 31339638464533) (lf 62127843418185) (lf 69826572574823)) (node (node (lf 4093878299) (lf 12080021509) (lf 4093878299) (lf 4093878299)) (lf 846779546229620890) (lf 1794139) (lf 811059)) (node (node (lf 1368103) (lf 119858042454056) (lf 1368103) (lf 1368103)) (lf 5033746499) (lf 1843297) (lf 17249067233)) (node (lf 11879686315) (lf 58829979639883) (lf 135805324288199) (lf 3195179)))) (node (node (node (node (lf 1335429) (lf 3309885) (lf 1335429) (lf 1335429)) (lf 91277957943850287122169894) (lf 5436448837) (lf 1080992019110232232)) (node (node (lf 1187977) (lf 3441003) (lf 1187977) (lf 1187977)) (lf 104465954128038) (lf 6107603027) (lf 140203907735759)) (node (node (lf 12819095707) (lf 17046683653) (lf 12819095707) (lf 12819095707)) (lf 1564735) (lf 53332555816989) (lf 25233924152)) (node (node (lf 10920688686960707141640) (lf 123157785346106) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 5704884293) (lf 123709890961569) (lf 3350935))) (node (node (node (lf 1351813) (lf 3424585) (lf 1351813) (lf 1351813)) (lf 11215841098488869093392) (lf 1695823) (lf 129207851638955)) (node (node (lf 117110136283283) (lf 3506547) (lf 117110136283283) (lf 117110136283283)) (lf 16711622825) (lf 1531270608053633044) (lf 62129856946257)) (node (node (lf 3422904355) (lf 11274616849) (lf 3422904355) (lf 3422904355)) (lf 140200551866543) (lf 15101305037) (lf 17181802684)) (node (node (lf 1400875) (lf 126458065109076) (lf 1400875) (lf 1400875)) (lf 6912860231) (lf 7181459523) (lf 3162383))) (node (node (node (lf 630813) (lf 3473749) (lf 630813) (lf 630813)) (lf 1482931) (lf 14966972619) (lf 132507057873101)) (node (node (lf 102814874558611) (lf 3441023) (lf 102814874558611) (lf 102814874558611)) (lf 11584834534455804051482) (lf 680007) (lf 132507057856689)) (node (node (lf 3020234789) (lf 15704342545) (lf 3020234789) (lf 3020234789)) (lf 17248493729) (lf 123710025195727) (lf 1153061708850118846)) (node (node (lf 837765199746654370) (lf 128658296356966) (lf 837765199746654370) (lf 837765199746654370)) (lf 128106595147973) (lf 1892455) (lf 3457315))) (node (node (node (lf 148439304618000) (lf 3440993) (lf 148439304618000) (lf 148439304618000)) (lf 11363446580124630417428) (lf 101553901283135817486237712) (lf 69826572574767)) (node (node (lf 4093878293) (lf 13422362629) (lf 4093878293) (lf 4093878293)) (lf 33539064504349) (lf 12765570287405265141786) (lf 2023635)) (node (node (lf 56628003266595) (lf 131952670539816) (lf 56628003266595) (lf 56628003266595)) (lf 13624713411) (lf 1585320401457348688) (lf 17248952545)) (node (lf 11879686309) (lf 12175328519691929477186) (lf 8781695141208057757862) (lf 3178801)))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 1597575) (lf 1597575)) (lf 16040468655) (lf 7315628109) (lf 61030211084331)) (node (node (lf 10403094675) (lf 3285391) (lf 10403094675) (lf 10403094675)) (lf 135252682408102) (lf 6107586627) (lf 131407411994799)) (node (node (lf 6509830173) (lf 11275395112) (lf 6509830173) (lf 6509830173)) (lf 1564859) (lf 53332555767837) (lf 141303956185305)) (node (node (lf 97318121824421) (lf 136351925076026) (lf 97318121824421) (lf 97318121824421)) (lf 117111747322053) (lf 9445746397716005191840) (lf 3514795))) (node (node (node (lf 1630343) (lf 3195211) (lf 1630343) (lf 1630343)) (lf 11879702701) (lf 7449747535) (lf 1062978719843958954)) (node (node (lf 954862087519248516) (lf 3408249) (lf 954862087519248516) (lf 954862087519248516)) (lf 16711622825) (lf 119311307530389) (lf 1657386792662171728)) (node (node (lf 15235063971) (lf 12482723857) (lf 15235063971) (lf 15235063971)) (lf 12819341489) (lf 8265136760400524181660) (lf 140753327849660)) (node (node (lf 58827831861283) (lf 139652204838996) (lf 58827831861283) (lf 58827831861283)) (lf 1035937878814244998) (lf 15504007331) (lf 3293455))) (node (node (node (lf 1417361) (lf 3408215) (lf 1417361) (lf 1417361)) (lf 1532083) (lf 16040845519) (lf 16175177933)) (node (node (lf 120409073901723) (lf 1105925) (lf 120409073901723) (lf 120409073901723)) (lf 103916399648923) (lf 136904298930389) (lf 132506789224625)) (node (node (lf 95119098552483) (lf 16643981329) (lf 95119098552483) (lf 95119098552483)) (lf 1153025970829394080) (lf 140202833862815) (lf 17249067257)) (node (node (lf 3288703019) (lf 131957099724906) (lf 3288703019) (lf 3288703019)) (lf 8560262142083443769540) (lf 1612349146651181126) (lf 3227943))) (node (node (node (lf 1302663) (lf 3375461) (lf 1302663) (lf 1302663)) (lf 101716973740197) (lf 123709085573321) (lf 69826438324303)) (node (node (lf 10537361557) (lf 14630469637) (lf 10537361557) (lf 10537361557)) (lf 1548475) (lf 121510733439179) (lf 1728691)) (node (node (lf 11745435815) (lf 109963242962996) (lf 11745435815) (lf 11745435815)) (lf 14161600707) (lf 1585320401457250336) (lf 17249018097)) (node (lf 15906349229) (lf 129207314784459) (lf 136905372803303) (lf 3326257)))) (node (node (node (node (lf 873787397950718084) (lf 3293509) (lf 873787397950718084) (lf 873787397950718084)) (lf 12819226791) (lf 15906480331) (lf 13355929156955920744490)) (node (node (lf 14161240211) (lf 3441009) (lf 14161240211) (lf 14161240211)) (lf 66524279119913) (lf 14698569923) (lf 140203773452463)) (node (node (lf 1008894837821505680) (lf 14228185172) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1564847) (lf 15101305051) (lf 1153058410315186360)) (node (node (lf 128104984289445) (lf 123158724870216) (lf 128104984289445) (lf 128104984289445)) (lf 954875284611965060) (lf 1859683) (lf 3227913))) (node (node (node (lf 900799099506311300) (lf 3342667) (lf 900799099506311300) (lf 900799099506311300)) (lf 11879686313) (lf 6375989319) (lf 62129722712141)) (node (node (lf 466977) (lf 3506553) (lf 466977) (lf 466977)) (lf 34638710399003) (lf 990910679573217476) (lf 1657386792661942320)) (node (node (lf 12013887651) (lf 14227767313) (lf 12013887651) (lf 12013887651)) (lf 17248542897) (lf 69825498701915) (lf 210015244632126)) (node (node (lf 129204361732267) (lf 131956025983066) (lf 129204361732267) (lf 129204361732267)) (lf 44535120453701) (lf 7315677253) (lf 3424537))) (node (node (node (lf 1679493) (lf 3359067) (lf 1679493) (lf 1679493)) (lf 12550824083) (lf 53331750412361) (lf 62129856929895)) (node (node (lf 981886983818403986) (lf 1089553) (lf 981886983818403986) (lf 981886983818403986)) (lf 102816351084699) (lf 136354476007636) (lf 9445818464107209818288)) (node (node (lf 774711505958748292) (lf 98967321215016) (lf 774711505958748292) (lf 774711505958748292)) (lf 4765294659) (lf 1008928926708908190) (lf 141304358969585)) (node (node (lf 7315267629) (lf 139654083887216) (lf 7315267629) (lf 7315267629)) (lf 8560262142083443769480) (lf 128108608643271) (lf 3424553))) (node (node (node (lf 1695903) (lf 3506533) (lf 1695903) (lf 1695903)) (lf 846777897163571364) (lf 132505178579145) (lf 110620845065368920025317422)) (node (node (lf 12684894365) (lf 15435874309) (lf 12684894365) (lf 12684894365)) (lf 12685107373) (lf 8191345281055680184474) (lf 2040055)) (node (node (lf 127005338427555) (lf 126455917625396) (lf 127005338427555) (lf 127005338427555)) (lf 8338874188302428700867) (lf 141302345490653) (lf 3187075)) (node (lf 3288719399) (lf 129207314768067) (lf 136904835915945) (lf 3473717))))) (node (node (node (node (node (lf 548869) (lf 3440955) (lf 548869) (lf 548869)) (lf 4228243495) (lf 5167996997) (lf 136904835670185)) (node (node (lf 270353) (lf 3457383) (lf 270353) (lf 270353)) (lf 12819308723) (lf 8855446076609906966672) (lf 140203907735783)) (node (node (lf 10805829787) (lf 16107217008) (lf 10805829787) (lf 10805829787)) (lf 1548445) (lf 1810525) (lf 3080313)) (node (node (lf 26940786663461) (lf 109963645616186) (lf 26940786663461) (lf 26940786663461)) (lf 5704818755) (lf 123710025113761) (lf 3285391))) (node (node (node (lf 565253) (lf 3342663) (lf 565253) (lf 565253)) (lf 26941189365801) (lf 15906480325) (lf 130307900334283)) (node (node (lf 5704687637) (lf 3391859) (lf 5704687637) (lf 5704687637)) (lf 16711622837) (lf 51132995510293) (lf 9372026984762097385646)) (node (node (lf 2886000675) (lf 16107233392) (lf 2886000675) (lf 2886000675)) (lf 12819325103) (lf 14832853149) (lf 17248788669)) (node (node (lf 8560118005452542083208) (lf 139651399532616) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 56630151028807) (lf 7181492323) (lf 3260685))) (node (node (node (lf 368645) (lf 3375445) (lf 368645) (lf 368645)) (lf 3959857203) (lf 14966989007) (lf 7584194605)) (node (node (lf 155037179543579) (lf 3359103) (lf 155037179543579) (lf 155037179543579)) (lf 34638576050203) (lf 990910679573102740) (lf 141303419363561)) (node (node (lf 2751766563) (lf 15033573472) (lf 2751766563) (lf 2751766563)) (lf 17248526513) (lf 8523604059) (lf 141304358887647)) (node (node (lf 129204361715875) (lf 131956428636256) (lf 129204361715875) (lf 129204361715875)) (lf 1477220814650114056) (lf 195719646969892) (lf 3244315))) (node (node (node (lf 385041) (lf 3318163) (lf 385041) (lf 385041)) (lf 93089501971846011145191444) (lf 62128917192781) (lf 62129856897103)) (node (node (lf 2214830101) (lf 12080685108) (lf 2214830101) (lf 2214830101)) (lf 855786745484361882) (lf 12765570287955625001034) (lf 679987)) (node (node (lf 25841275035683) (lf 123156577386536) (lf 25841275035683) (lf 25841275035683)) (lf 6644359235) (lf 53332690051153) (lf 17249018097)) (node (lf 11611234469) (lf 58829979607107) (lf 128108608413863) (lf 3244331)))) (node (node (node (node (lf 1597573) (lf 3277119) (lf 1597573) (lf 1597573)) (lf 11879702699) (lf 6241787981) (lf 1117024664621220008)) (node (node (lf 1319057) (lf 3457387) (lf 1319057) (lf 1319057)) (lf 1107989974287270054) (lf 5704933443) (lf 140203907735727)) (node (node (lf 14966579355) (lf 17046741118) (lf 14966579355) (lf 14966579355)) (lf 69823216705583) (lf 51133398294605) (lf 25233924152)) (node (node (lf 10920724715757726105608) (lf 126456320278586) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 97926090784102505085681668) (lf 123709890896033) (lf 3416479))) (node (node (node (lf 1613957) (lf 3457353) (lf 1613957) (lf 1613957)) (lf 11216124826914795126800) (lf 5436465227) (lf 1071986469458690250)) (node (node (lf 117110136348821) (lf 3539315) (lf 117110136348821) (lf 117110136348821)) (lf 12416622761) (lf 12544200348022960848916) (lf 62129856946225)) (node (node (lf 87650737709102135901454371) (lf 11275477032) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 140200551866527) (lf 15101304989) (lf 17181671612)) (node (node (lf 32438613270563) (lf 128657088397396) (lf 32438613270563) (lf 32438613270563)) (lf 12027736546106405347394) (lf 7181459491) (lf 3211535))) (node (node (node (lf 630829) (lf 3490133) (lf 630829) (lf 630829)) (lf 12550840499) (lf 16040714443) (lf 132507057873069)) (node (node (lf 120407060603027) (lf 3473791) (lf 120407060603027) (lf 120407060603027)) (lf 11584825526706189451290) (lf 778311) (lf 141303419347153)) (node (node (lf 3557105701) (lf 15704662122) (lf 3557105701) (lf 3557105701)) (lf 855787295642878112) (lf 140202833862875) (lf 1153061708849987774)) (node (node (lf 1053937981860438178) (lf 131956831289446) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 128107668906183) (lf 61029808365639) (lf 3227941))) (node (node (node (lf 1302673) (lf 3473761) (lf 1302673) (lf 1302673)) (lf 11363464594523139899412) (lf 101553901350691461298487312) (lf 69826438324327)) (node (node (lf 6241361941) (lf 13422862408) (lf 6241361941) (lf 6241361941)) (lf 1423171021246398492) (lf 122610379350227) (lf 2023603)) (node (node (lf 1324083581899038754) (lf 136350717116456) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 14161584323) (lf 12986944728738600452128) (lf 2105585)) (node (lf 15906250925) (lf 129206509478091) (lf 9076843046387410583718) (lf 3211569)))) (node (node (node (node (lf 1335443) (lf 3178821) (lf 1335443) (lf 1335443)) (lf 11745452199) (lf 14027432139) (lf 61030076801099)) (node (node (lf 12013707411) (lf 3309935) (lf 12013707411) (lf 12013707411)) (lf 135252682358950) (lf 14698586323) (lf 140203773485263)) (node (node (lf 1297089471455658000) (lf 12080701492) (lf 1297089471455658000) (lf 1297089471455658000)) (lf 12819325103) (lf 12839366271999406604316) (lf 141303956054201)) (node (node (lf 128104447402149) (lf 139650460008506) (lf 128104447402149) (lf 128104447402149)) (lf 918844288368394372) (lf 9445746397716005126304) (lf 3547567))) (node (node (node (lf 4899282953) (lf 3244363) (lf 4899282953) (lf 4899282953)) (lf 132503030849709) (lf 5302214727) (lf 1071985919098699946)) (node (node (lf 270357) (lf 3424633) (lf 270357) (lf 270357)) (lf 1531963) (lf 117112149942421) (lf 1657386792662171696)) (node (node (lf 11476983971) (lf 12483436602) (lf 11476983971) (lf 11476983971)) (lf 12819341473) (lf 1826911) (lf 2089087)) (node (node (lf 10994520702001000833058) (lf 123159932829786) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1035941177416278150) (lf 15772442819) (lf 3326223))) (node (node (node (lf 1679505) (lf 3424599) (lf 1679505) (lf 1679505)) (lf 1466531) (lf 8781650092566125297862) (lf 16175177901)) (node (node (lf 120409073868947) (lf 1106053) (lf 120409073868947) (lf 120409073868947)) (lf 103916399583387) (lf 136903762026697) (lf 9445818464107210014928)) (node (node (lf 99517145063587) (lf 16644186232) (lf 99517145063587) (lf 99517145063587)) (lf 1153025970560958624) (lf 140202699612367) (lf 17249067249)) (node (node (lf 3020251173) (lf 136355146301546) (lf 3020251173) (lf 3020251173)) (lf 7969930299079227113608) (lf 1612349146651181094) (lf 3309863))) (node (node (node (lf 1433735) (lf 3391845) (lf 1433735) (lf 1433735)) (lf 103915996995733) (lf 132505178595529) (lf 69826438324271)) (node (node (lf 12684861595) (lf 14630821978) (lf 12684861595) (lf 12684861595)) (lf 103916399665325) (lf 121510733373595) (lf 135255098540210)) (node (node (lf 127005338443943) (lf 116560312827956) (lf 127005338443943) (lf 127005338443943)) (lf 15235342531) (lf 1585320401323032608) (lf 17249018081)) (node (lf 8707709976289488486564) (lf 120410416439491) (lf 132506789404873) (lf 3375413)))) (node (node (node (node (lf 1089541) (lf 3342661) (lf 1089541) (lf 1089541)) (lf 16040452263) (lf 14027432133) (lf 13355938164155175485482)) (node (node (lf 945853788618653843) (lf 3457393) (lf 945853788618653843) (lf 945853788618653843)) (lf 8120639541) (lf 14698569875) (lf 9372026984762366017742)) (node (node (lf 1335331) (lf 14630838362) (lf 1335331) (lf 1335331)) (lf 1564831) (lf 121510733455565) (lf 1153058410315055288)) (node (node (lf 128105521160357) (lf 126457259802696) (lf 128105521160357) (lf 128105521160357)) (lf 1630279) (lf 843875) (lf 3326217))) (node (node (node (lf 237585) (lf 3359055) (lf 237585) (lf 237585)) (lf 16174686381) (lf 7449731143) (lf 62129722712109)) (node (node (lf 1261038684136964104) (lf 3539321) (lf 1261038684136964104) (lf 1261038684136964104)) (lf 33539064487963) (lf 8117540287063797563540) (lf 1657386792527724592)) (node (node (lf 15235113123) (lf 14228267092) (lf 15235113123) (lf 15235113123)) (lf 17248542881) (lf 6510338127) (lf 210015244501054)) (node (node (lf 102815948431523) (lf 136354072559706) (lf 102815948431523) (lf 102815948431523)) (lf 40136939708425) (lf 6644342821) (lf 3473689))) (node (node (node (lf 1417373) (lf 3391835) (lf 1417373) (lf 1417373)) (lf 1482805) (lf 62127843434569) (lf 69826572574827)) (node (node (lf 1286173) (lf 1187973) (lf 1286173) (lf 1286173)) (lf 855787295844221098) (lf 136354006204616) (lf 9445818464106941382832)) (node (node (lf 810740302977712260) (lf 102265856147496) (lf 810740302977712260) (lf 810740302977712260)) (lf 5033730115) (lf 1144037465621479582) (lf 141304358969569)) (node (node (lf 4094009381) (lf 139654620758136) (lf 4094009381) (lf 4094009381)) (lf 8560262142083443753096) (lf 128108608643239) (lf 3457321))) (node (node (node (lf 1695919) (lf 3539301) (lf 1695919) (lf 1695919)) (lf 846777897163571348) (lf 132506252353741) (lf 132507192090855)) (node (node (lf 14832378013) (lf 15436128358) (lf 14832378013) (lf 14832378013)) (lf 12685107357) (lf 999920078253867162) (lf 17114783975)) (node (node (lf 15503515811) (lf 128654940913716) (lf 15503515811) (lf 15503515811)) (lf 1613893) (lf 123710025212065) (lf 3195139)) (node (lf 4228259887) (lf 981897982156300482) (lf 128108608430249) (lf 3506485))))) (node (node (node (node (node (lf 141841429446660) (lf 3522875) (lf 141841429446660) (lf 141841429446660)) (lf 7449468967) (lf 6241755211) (lf 1117024664621465800)) (node (node (lf 401425) (lf 3359083) (lf 401425) (lf 401425)) (lf 12416606375) (lf 1728595) (lf 132507192058063)) (node (node (lf 12819112095) (lf 16643981317) (lf 12819112095) (lf 12819112095)) (lf 12685058221) (lf 53332555817045) (lf 25233924152)) (node (node (lf 89462576903014139050622984) (lf 116560715481146) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 5167980613) (lf 141302345490593) (lf 3293443))) (node (node (node (lf 1122437) (lf 3375433) (lf 1122437) (lf 1122437)) (lf 62125695688745) (lf 15906611405) (lf 130307900137643)) (node (node (lf 46732801187861) (lf 3424627) (lf 46732801187861) (lf 46732801187861)) (lf 1515689) (lf 1531274456545771588) (lf 9372022478413690945710)) (node (node (lf 3422871587) (lf 16644104312) (lf 3422871587) (lf 3422871587)) (lf 12819325087) (lf 123709890928845) (lf 15906611389)) (node (node (lf 8560118009301034123400) (lf 119860995244116) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 6912811079) (lf 6913024067) (lf 3293453))) (node (node (node (lf 630789) (lf 3391829) (lf 630789) (lf 630789)) (lf 3557187619) (lf 16040730831) (lf 13429734148749316948012)) (node (node (lf 102815008792731) (lf 3383707) (lf 102815008792731) (lf 102815008792731)) (lf 32439015923739) (lf 6376022087) (lf 141303419347177)) (node (node (lf 3557072931) (lf 15435874321) (lf 3557072931) (lf 3557072931)) (lf 17248526497) (lf 69825364451407) (lf 140203773386943)) (node (node (lf 129205167055019) (lf 136354475212896) (lf 129205167055019) (lf 129205167055019)) (lf 1477224663142154248) (lf 1603340847549022244) (lf 3277083))) (node (node (node (lf 647185) (lf 3375457) (lf 647185) (lf 647185)) (lf 11363464596172608782372) (lf 62128917192777) (lf 62129856897071)) (node (node (lf 4093911069) (lf 12482723845) (lf 4093911069) (lf 4093911069)) (lf 1548349) (lf 12765570287955625000986) (lf 203416228479026)) (node (node (lf 56627600613411) (lf 126455112319016) (lf 56627600613411) (lf 56627600613411)) (lf 6644392003) (lf 53332689952801) (lf 17249018081)) (node (lf 12684992683) (lf 12175256455500821782594) (lf 9076870068535266394310) (lf 3260715)))) (node (node (node (node (lf 1204359) (lf 3309887) (lf 1204359) (lf 1204359)) (lf 11879702695) (lf 6241755205) (lf 1925227)) (node (node (lf 1450129) (lf 3195245) (lf 1450129) (lf 1450129)) (lf 135252682408114) (lf 745555) (lf 140203773485287)) (node (node (lf 14966841503) (lf 1105937) (lf 14966841503) (lf 14966841503)) (lf 174826577149998) (lf 51133398294557) (lf 25233924152)) (node (node (lf 10920724719606218145800) (lf 128655343566906) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 117111478853827) (lf 9445746397716005191888) (lf 3449251))) (node (node (node (lf 1122439) (lf 3490121) (lf 1122439) (lf 1122439)) (lf 11216124826914660876304) (lf 5436465223) (lf 1071986469458690218)) (node (node (lf 810733704834072708) (lf 3252619) (lf 810733704834072708) (lf 810733704834072708)) (lf 16711622837) (lf 1531274456545656852) (lf 62129856716849)) (node (node (lf 11208532131) (lf 12080021521) (lf 11208532131) (lf 11208532131)) (lf 17114325167) (lf 14832804045) (lf 140753327849660)) (node (node (lf 58827831877675) (lf 131955623329876) (lf 58827831877675) (lf 58827831877675)) (lf 127007083520195) (lf 15772475619) (lf 3244303))) (node (node (node (lf 9887797121271134814212) (lf 3539285) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12148170915) (lf 14966972615) (lf 15906726093)) (node (node (lf 120409073885339) (lf 3506559) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559979) (lf 188022797254726) (lf 132507057660081)) (node (node (lf 3557138469) (lf 16107044881) (lf 3557138469) (lf 3557138469)) (lf 1153025970829459632) (lf 123710025195679) (lf 1153061708313116862)) (node (node (lf 1053944579064422562) (lf 136354877866086) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 128107132035269) (lf 56631493189671) (lf 3162407))) (node (node (node (lf 1433745) (lf 3490145) (lf 1433745) (lf 1433745)) (lf 11363464596172608667668) (lf 114912858317001) (lf 61030076833871)) (node (node (lf 6241624093) (lf 14227767301) (lf 6241624093) (lf 6241624093)) (lf 12685107381) (lf 122610379350219) (lf 1859795)) (node (node (lf 1324114368627269666) (lf 139649252048936) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 15235326147) (lf 1585320401457348640) (lf 2105569)) (node (lf 12684992677) (lf 120410282221763) (lf 9076870068535266164902) (lf 3244337)))) (node (node (node (node (lf 1597587) (lf 3195205) (lf 1597587) (lf 1597587)) (lf 12819226795) (lf 13758980293) (lf 13355938164705535475786)) (node (node (lf 14161191059) (lf 3375473) (lf 14161191059) (lf 14161191059)) (lf 1515577) (lf 14295916739) (lf 140203773485231)) (node (node (lf 15100813471) (lf 12483354682) (lf 15100813471) (lf 15100813471)) (lf 12819325087) (lf 12839352759550854397980) (lf 136904835801273)) (node (node (lf 128104984289447) (lf 116561655005256) (lf 128104984289447) (lf 128104984289447)) (lf 954873085387358340) (lf 9445746397715736690848) (lf 3383707))) (node (node (node (lf 9740205152083120300036) (lf 3260747) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 11879702697) (lf 6375989323) (lf 1941613)) (node (node (lf 172041) (lf 3449251) (lf 172041) (lf 172041)) (lf 34638710399027) (lf 121510599237781) (lf 13577312605488510795824)) (node (node (lf 12013854883) (lf 13422362641) (lf 12013854883) (lf 12013854883)) (lf 17248542909) (lf 6510338139) (lf 69826438225983)) (node (node (lf 10994736874783114616866) (lf 126458467762266) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1035941177349128326) (lf 15772442787) (lf 3375385))) (node (node (node (lf 1286277) (lf 3473751) (lf 1286277) (lf 1286277)) (lf 1466515) (lf 1712209) (lf 1080994218401956012)) (node (node (lf 837756402579759250) (lf 139269) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015911276715) (lf 136904298930377) (lf 9445818464107210014896)) (node (node (lf 99517413499043) (lf 17046683665) (lf 99517413499043) (lf 99517413499043)) (lf 1153024871049330848) (lf 140202699612319) (lf 17249067233)) (node (node (lf 3288703013) (lf 139653681234026) (lf 3288703013) (lf 3288703013)) (lf 8560226109437932765320) (lf 13208364209366475784230) (lf 3375401))) (node (node (node (lf 1695879) (lf 3424613) (lf 1695879) (lf 1695879)) (lf 103916265447573) (lf 132506252353743) (lf 69826438291535)) (node (node (lf 14832345243) (lf 15033171973) (lf 14832345243) (lf 14832345243)) (lf 103916399665309) (lf 122610245001371) (lf 17114800375)) (node (node (lf 15503532199) (lf 119858847760436) (lf 15503532199) (lf 15503532199)) (lf 14161633475) (lf 123710025212121) (lf 17248952545)) (node (lf 1433647) (lf 129206509461699) (lf 132506789404841) (lf 3391797)))) (node (node (node (node (lf 73733) (lf 3162439) (lf 73733) (lf 73733)) (lf 16040583343) (lf 14832771277) (lf 131407546245347)) (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (lf 8120639529) (lf 981901281160872082) (lf 9372026984762366017710)) (node (node (lf 2617548835) (lf 15033491552) (lf 2617548835) (lf 2617548835)) (lf 2089151) (lf 14832853205) (lf 1121531562716496056)) (node (node (lf 6789194545579406164104) (lf 128656283091016) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 4899528771) (lf 876643) (lf 3178765))) (node (node (node (lf 368657) (lf 3440975) (lf 368657) (lf 368657)) (lf 16174686377) (lf 7449862223) (lf 7315742797)) (node (node (lf 1269787) (lf 3187075) (lf 1269787) (lf 1269787)) (lf 33539064422427) (lf 990910679573217428) (lf 132507192107241)) (node (node (lf 8338730055520019054755) (lf 14630469649) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12685090977) (lf 8523620447) (lf 1720444884026638398)) (node (node (lf 129204227498147) (lf 139652607492186) (lf 129204227498147) (lf 129204227498147)) (lf 44535120453641) (lf 7315431461) (lf 3490073))) (node (node (node (lf 1679517) (lf 3440987) (lf 1679517) (lf 1679517)) (lf 31339638579221) (lf 62128917192783) (lf 62129856929871)) (node (node (lf 2214830107) (lf 11274616837) (lf 2214830107) (lf 2214830107)) (lf 855787295844221082) (lf 136354476007624) (lf 9445818463007429755056)) (node (node (lf 810742502000967812) (lf 109962437656616) (lf 810742502000967812) (lf 810742502000967812)) (lf 5570601027) (lf 1144037465621381278) (lf 17249067257)) (node (lf 7315234853) (lf 1663051) (lf 131407277777095) (lf 3506473))) (node (node (node (lf 927837191354318982) (lf 3359079) (lf 927837191354318982) (lf 927837191354318982)) (lf 828761849185206420) (lf 132506252353737) (lf 140203907735787)) (node (node (lf 12684861589) (lf 15704342533) (lf 12684861589) (lf 12684861589)) (lf 12685058205) (lf 999920078253801626) (lf 2089207)) (node (node (lf 15503581351) (lf 131953475846196) (lf 15503581351) (lf 15503581351)) (lf 4899512387) (lf 141302345490649) (lf 3219847)) (node (lf 7449485359) (lf 1053955576194228418) (lf 136905372803273) (lf 3522869))))) (node (node (node (node (node (lf 1204357) (lf 3277117) (lf 1204357) (lf 1204357)) (lf 7449600047) (lf 7315497035) (lf 1117024664621465768)) (node (node (lf 663569) (lf 3391851) (lf 663569) (lf 663569)) (lf 12819308711) (lf 696403) (lf 132507192058031)) (node (node (lf 14966595743) (lf 16644087928) (lf 14966595743) (lf 14966595743)) (lf 12685058205) (lf 53332555817037) (lf 25233924152)) (node (node (lf 10920724719606218145828) (lf 119859250413626) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 5704851525) (lf 141302345474265) (lf 3326211))) (node (node (node (lf 1220741) (lf 3408201) (lf 1220741) (lf 1220741)) (lf 62125695672361) (lf 8707854109071898132676) (lf 131407411962059)) (node (node (lf 99516339626131) (lf 3473779) (lf 99516339626131) (lf 99516339626131)) (lf 2039993) (lf 1531274456545771540) (lf 1974385)) (node (node (lf 6644097059) (lf 17046757502) (lf 6644097059) (lf 6644097059)) (lf 17114325179) (lf 15101305045) (lf 17181802716)) (node (node (lf 8560118009301034107016) (lf 123159530176596) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6912794691) (lf 6913024035) (lf 3326221))) (node (node (node (lf 368669) (lf 3424597) (lf 368669) (lf 368669)) (lf 3959840803) (lf 13893198023) (lf 16175177963)) (node (node (lf 120407194837147) (lf 3408255) (lf 120407194837147) (lf 120407194837147)) (lf 11584834534455804051498) (lf 778323) (lf 132507057856721)) (node (node (lf 29140078370853) (lf 15436226662) (lf 29140078370853) (lf 29140078370853)) (lf 17248493745) (lf 8523604047) (lf 1153061708850118878)) (node (node (lf 129205167022243) (lf 139653010145376) (lf 129205167022243) (lf 129205167022243)) (lf 1477224663142137864) (lf 195720318058532) (lf 3178785))) (node (node (node (lf 647215) (lf 3408225) (lf 647215) (lf 647215)) (lf 11363464596172608782356) (lf 101553310987325458780586000) (lf 69826572574799)) (node (node (lf 6241394717) (lf 12483338298) (lf 6241394717) (lf 6241394717)) (lf 33539064504365) (lf 12765561280206010400794) (lf 2023651)) (node (node (lf 56628003282983) (lf 128654135607336) (lf 56628003282983) (lf 56628003282983)) (lf 13356277955) (lf 53332555735073) (lf 2105593)) (node (lf 15906218155) (lf 12175328513094859710530) (lf 9076870068535266394278) (lf 3457327)))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 1335431) (lf 1335431)) (lf 12819243183) (lf 7315497029) (lf 61030211084363)) (node (node (lf 1712273) (lf 3244397) (lf 1712273) (lf 1712273)) (lf 135252279705766) (lf 680003) (lf 131407411994831)) (node (node (lf 1318945) (lf 1187975) (lf 1318945) (lf 1318945)) (lf 1432213954964701230) (lf 53332555767885) (lf 136905775456473)) (node (node (lf 10920724719606218129416) (lf 131953878499386) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 117111747289283) (lf 8302034753247350751392) (lf 3482023))) (node (node (node (lf 1368199) (lf 3162443) (lf 1368199) (lf 1368199)) (lf 97318524526761) (lf 6376005711) (lf 1071986469458493610)) (node (node (lf 954848892909928580) (lf 3375481) (lf 954848892909928580) (lf 954848892909928580)) (lf 136901614280873) (lf 121510599237843) (lf 62129722499121)) (node (node (lf 11476967587) (lf 12080783412) (lf 11476967587) (lf 11476967587)) (lf 17114325151) (lf 14832803997) (lf 15839494332)) (node (node (lf 58827831894059) (lf 136353669906516) (lf 58827831894059) (lf 58827831894059)) (lf 927851487757353094) (lf 15504007363) (lf 3260687))) (node (node (node (lf 1286289) (lf 3359063) (lf 1286289) (lf 1286289)) (lf 12148170899) (lf 16040714439) (lf 15906726061)) (node (node (lf 102815008776339) (lf 3539327) (lf 102815008776339) (lf 102815008776339)) (lf 103916399648939) (lf 123709622493385) (lf 141303419314353)) (node (node (lf 88253503491431971867082756) (lf 16107315312) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1153025970829459616) (lf 140202833862863) (lf 1148553160883421374)) (node (node (lf 1417261) (lf 139653412798566) (lf 1417261) (lf 1417261)) (lf 128107668906181) (lf 61029808136231) (lf 3211559))) (node (node (node (lf 1695889) (lf 3514795) (lf 1695889) (lf 1695889)) (lf 103916265447603) (lf 123709085573325) (lf 61030076833839)) (node (node (lf 10805813403) (lf 14228168788) (lf 10805813403) (lf 10805813403)) (lf 12685107373) (lf 122610379350171) (lf 1859763)) (node (node (lf 11342766243) (lf 102266661453876) (lf 11342766243) (lf 11342766243)) (lf 13624729795) (lf 12986944728738600452128) (lf 141303956250849)) (node (lf 15906218149) (lf 129206375243971) (lf 9076870067985174806694) (lf 3309873)))) (node (node (node (node (lf 1597603) (lf 3227973) (lf 1597603) (lf 1597603)) (lf 16040452267) (lf 14832738507) (lf 13355938164705535475754)) (node (node (lf 12013756563) (lf 3408241) (lf 12013756563) (lf 12013756563)) (lf 3825639465) (lf 14295916691) (lf 140203773452495)) (node (node (lf 15100813469) (lf 13422878792) (lf 15100813469) (lf 15100813469)) (lf 17114325179) (lf 123709890978005) (lf 1153058410315186392)) (node (node (lf 128105521160359) (lf 119860189937736) (lf 128105521160359) (lf 128105521160359)) (lf 954875284410613892) (lf 9445746396616225063072) (lf 3211529))) (node (node (node (lf 756683911430455428) (lf 3293515) (lf 756683911430455428) (lf 756683911430455428)) (lf 16174686383) (lf 7449731147) (lf 7584194667)) (node (node (lf 270345) (lf 3473785) (lf 270345) (lf 270345)) (lf 34638710399019) (lf 121510330671253) (lf 13577312605488510795824)) (node (node (lf 15235080355) (lf 13422960712) (lf 15235080355) (lf 15235080355)) (lf 17248542905) (lf 53332690034767) (lf 210015244632158)) (node (node (lf 102816082665643) (lf 128657491050586) (lf 102816082665643) (lf 102816082665643)) (lf 1646665) (lf 1053968771877191842) (lf 3408153))) (node (node (node (lf 1417349) (lf 3490135) (lf 1417349) (lf 1417349)) (lf 12550824099) (lf 53331750412365) (lf 1957999)) (node (node (lf 981871590655615122) (lf 1187845) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911276699) (lf 123159866671304) (lf 8892402629997261095088)) (node (node (lf 99517413531813) (lf 17046839422) (lf 99517413531813) (lf 99517413531813)) (lf 1597507) (lf 1144037465621479630) (lf 2105599)) (node (node (lf 4094042157) (lf 136355548954736) (lf 4094042157) (lf 4094042157)) (lf 8560262138234951729288) (lf 1612345298024710182) (lf 3408169))) (node (node (node (lf 1433759) (lf 3457381) (lf 1433759) (lf 1433759)) (lf 101716973625493) (lf 123709085556937) (lf 69826438291503)) (node (node (lf 10805813397) (lf 15033475168) (lf 10805813397) (lf 10805813397)) (lf 12685107381) (lf 999920078253867210) (lf 16712130791)) (node (node (lf 11745419427) (lf 123157382692916) (lf 11745419427) (lf 11745419427)) (lf 15235375299) (lf 123710025212113) (lf 3162371)) (node (lf 3288719403) (lf 129207314800843) (lf 136904835915977) (lf 3424565)))) (node (node (node (node (lf 172037) (lf 3211591) (lf 172037) (lf 172037)) (lf 8781505959783715651750) (lf 15906513101) (lf 131407546245323)) (node (node (lf 3557007381) (lf 3506545) (lf 3557007381) (lf 3557007381)) (lf 1515701) (lf 1744981) (lf 8855513644349823500462)) (node (node (lf 2885984291) (lf 15436144742) (lf 2885984291) (lf 2885984291)) (lf 17114325167) (lf 121510733455517) (lf 1153058409375531192)) (node (node (lf 8560118009301034123428) (lf 131954818023496) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 56629748359235) (lf 811075) (lf 3195149))) (node (node (node (lf 630801) (lf 3178833) (lf 630801) (lf 630801)) (lf 8855234388183685070992) (lf 100949364644900102929465414) (lf 7315742765)) (node (node (lf 50031738724379) (lf 3219847) (lf 50031738724379) (lf 50031738724379)) (lf 34638576115755) (lf 972894631594852500) (lf 132507192107217)) (node (node (lf 1351717) (lf 14630920282) (lf 1351717) (lf 1351717)) (lf 17248526521) (lf 69825498701903) (lf 1720444884026638398)) (node (node (lf 129205167038635) (lf 126458870415456) (lf 129205167038635) (lf 129205167038635)) (lf 44535120437257) (lf 195720318304324) (lf 3162395))) (node (node (node (lf 1679533) (lf 3490139) (lf 1679533) (lf 1679533)) (lf 29140480991253) (lf 53331750395977) (lf 62129856929839)) (node (node (lf 1946378261) (lf 11275378728) (lf 1946378261) (lf 1946378261)) (lf 855787295844155546) (lf 1117015867454554312) (lf 811091)) (node (node (lf 810742502202318980) (lf 116559507521576) (lf 810742502202318980) (lf 810742502202318980)) (lf 6644342851) (lf 1144036915530023070) (lf 17249067249)) (node (lf 7315365933) (lf 58829979623499) (lf 131407277777063) (lf 3522857))) (node (node (node (lf 1187857) (lf 3408231) (lf 1187857) (lf 1187857)) (lf 846776247694688404) (lf 8265082710607389065360) (lf 132507192090831)) (node (node (lf 14832345237) (lf 15704563818) (lf 14832345237) (lf 14832345237)) (lf 1548469) (lf 990912328639266970) (lf 2023655)) (node (node (lf 8486285992611741450374) (lf 136351522422836) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 46734412128323) (lf 123710025179297) (lf 3227907)) (node (lf 3154468903) (lf 1679437) (lf 136905372803241) (lf 3359035))))))
set_option maxRecDepth 524288 in
private def p2174530 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8c00f8ad895b70f0c46e83a502ea23e256bc6f90046007c3fd879110962b5c46e82a90e3613444768ad9890e12a256bc7f50f161f5c010801d03152b5637c824905460a32569c78f0fb52b4637287f3118a2282567c5f9159b0ac438c4acb8d061d22564c52d0e4d29e6011801f14f12b1e1568718958b14e439d4ac384920a7c1464a95804200742e6c5cd0315299653287da8007235438388af0f2a230c39d8739087a2b12000c0b9000600024f0c493158d1f463c5878191621c1a000c8dd02c2043c010801f152a241415486f914de0a3c14888e10482094418488e50f0209b43fa878b104e1f4400088f88fa32784011801d0bf2278c1cd83ad078623a23c0c8d700360b943b3871b0e321ca439583550c06109411c80610a5614bc26b400180822354010801f000209b43f987950ffe213c16381ff02d61f3c3e8877d0f021f043d680c314e201a254ac8dd02c22b0c3708a94958f145c27d4ac58cee01a2561c021003e2a6447c86ff15762af447047fd8f261ff2560c30100c12afe010801f157b1c2445888c10fea09a255dc24905420a3a55cc4a9156f1e444254ab58ece1c6a559c4a9156321dc44e8848955f12a4556c2691557212c554c86f0ff52a9e4138aa591822112551c2af0e392a8651587f8953f19843868739153b22bc54dc8c511852a662cd8a94952f29844574a95804600842e18a93947a1c22548c8b3116a2262547c3a30ba12a1e2cd85c294cb227445b47838f06230a4f0c8d1003620ee12a82530031150645687d0857b1d9c131c2a70e31000e15e81610172010446a8021003a000c48286f904c6063c3ea87d70f2a1e2c46187f51076239406082510a821f0414984290efa0c2419387ab121201a41028738907729bc47087cd8042007c2e7c24304d1098e0b087cd03f229bc470804111aa173c03487ab0efa1f040608243150a098c16388358f2a1ffa3e6c6f9150d150612885410525173e21486f911ae2344153829106360c6403e40038172008400e8003031e17363ed878f1501150646b88d1064a0c8c03e400383f202e402088d50002000c03487a90f561eb43bc877d0f021f1c3e087d10e1a030c0b688af0f2a213c45088c3091a058402088d5022614d426685cf0b9a1cdc48486fd063a0a4c12086e48007150400187838f2a0fa64578708808b092414f828e800707e4022804300822354001883b109e21f453880c30f7e1f043e287790efa1e0c3e387e90f9e20d4089822b14ca198c1f489e08a8307e4020800102da1f343e787790efa1fa43e0870d018622bc459848d0a821e543c6884f10b2230c44c84cd085a10ec219873709c62424281804311aa08ac3588a8d8c6a2a2e3ab872695130a9c38d4a8786120a9c1484a858442043c17282a70ece0d52541c3c314fe1f72540c8b70e1129fe3c8882c94fb0ea4266843d0ba1299e42988b51191298e15687710e311f963d682c3915a208215ec1ff14c60af416282c302c202e4021804111aa00043f280c3091a299c1318795109e228453880690f561df43f081b50b461b9253dc8e9074a0f0a538c48d0a820ea426642638042007c3f988af04c629c44704a75853e29a2533c48d03fe058446a8021003e000447c816d0dfe1f443c087ad00d210a42a08a75120a29bc47082630fe61fd43ca878b109e22844138a670bee13341cd85eb0b321b9253ac8d711a229d4470870d049222bc149879511861cec53d4a6794ce23a253dc909065e0cb403e4a79891212a253bc6830db529d6010801f04c629ce3848a3b94761fd2533c023003a299a534c2ff06a91f960ff81610172010c46a80010f821f143be87830f561f3c3f28069036a29a44708a6510fa1e544578a7194de1c344824a6f84921be4151828e94db1d5c535c2ff0e5129a605c8021003e098c3f9879510fa2992533c3c3085a0f1a532c00102da0ea42d1866d0ba1298e0218041000203040d987c511221f92530c8c510f9297e210806094bb0e1c2e14a5b8b36170252cc4890dc9291620b8a4494af07dc0d94a55905e22f44094a4d889e2932529c1c70c6529462ce86370c2d293e37b86f2910b23144424a4d843a01f2525c5b1003129262ce861a948f058409e4a4588321c9a521c6f105a213ea520c1b705bd28fe34487530e8d28f64398a3b918222c251cc0a312ed28de44e888293d327a40024a35942e1402519c09d094d28c616e810d09f528be06984fa945b0c5416e4a2b8f1e21da514c3870949287650e884e940705145014a278dfa1bca512c3270e9d188631087430e51288e37d8a218b5a1bca3bdc77b0009287e2528a1d8f2a210a50dc0a304cd28662e981610525280e002814d1405285e24d849900312856290806094270bec4f84a1184ae096400c4a0f8c5a18cc0f8841900c128363d58a0b809a1e7e3be879e941319642e947778ef21ddc0024a078b660fe43184a05800a280e0268777117a1e72500c005107e22f43bb49f793ee1ea24ffc1e704a20b6a4fec6f513f71d443a449f9915e1c0a4fbc8bd107d27d63ca83a513e721f42e849f18c9e193403049ef87ee154c27b49ed84960bb416e49e38dde1bac4f149eb870e26624f4c0690ef622fc3d549e78f5601a24f2c8a1118a22ba4f1c1750bd527861d4853b08ba10fa4efc0d5000e01824eec027012203c406a806b00c1) (ReplayFast.packedGroup 6 0x8f41a64ae3947a1c0a56fc8c915bb2a8c381482b913a20aa56dcaa511612aee2d685e4955f05841474a7b8f2a299e42784cc91ab0c74146480b8f2a230c58747f594ce13323e3c8b510a51ef6462884e8f2329844384003946a23e2000c001120a000c14e829b11ba23845948abb02ea2c9a0c2c069061a044e3d788911015000e00080030dfe23e454c890480070004482800312121c2418e8ac311c2008400f801d116222dc3c5878f0fea1f6c1348241051a0a4c152816115bd000e010801f003a1c1c45888b90f161e443fa87bd0176000c47082690f9a09044728ae106220a9453d829280071c1c45b878f0fb622bc3ca88c300822354010801d04922b0c14f8309051e1cec39c8b0f02c2151c08987c70ef21ea4001806911f207f40ba8184952b168c542c3a50ba129ee0b08a94905b147439747bb885e2be2001c24900060c24149828d02c22b8a3d9c24b05da09e23c4c0690f121eca000c6f900020a543b387bb11c20a5c46e802300421c645888acf104e23e43c5859b10e6170a3ddc001052a1d9c58b87950f76230c41688f509aa23a426888ed15aa0c7448483090046007456e88450f16209c599482d95aa0c7448487ff86122c3a3ddc6f90e351ede23285708b9f0aec39b4001803a007c0008767054e1be457088e50b9e02ec3db87bb11c11f562438aae8f770a9c37c8ae111ca090c010801f003a09a43f987f50ff61e543c587910ffe1f5c413884b15de2c540b088dd0522063c1848a8505911ede3b38b0b054e1be438c801d00422b0c537824916260c2418e831902c21e54484887d163a23740c587dd0f2220b453d88f90bee1f5447445cf8042007c3db87bb0f161e3c3fa87db10562b6c2e788e0966b123429a84e48fab008c00e87d50fba1e543c888c3105a2cce39d84cb07852cc61848ad4965f21144608866965b1b8c2544b2b8cea1cda58cc0d305c51f7e17f872a8f271e4c3ef47d9916a1f6215dca9b10e106465598a5c8003000415d890503220c2458c829b11c22b0c594c6ff164f23e438188b10f1621cc51ac02300422a1a0c8c0bd16320a7414d88dd11c228d437f86fd11f2242402088d513f21e5446187390e7619dc33a8543032128d646b88d115862aec18c831d063605bc0ba890900fa28d447c4b258ca21b7251ac8d100361c0c457879511861ce439d866b0a66150c47e88f107ee28d2591c31105b92c863288ae6963f1bf418e8ac29633007c00e8b0581762a0e3de879111721c2215dc0010df20aec1848ad511c20a9c570829111ca1d9c15c8719160a0a5c58b88dd0f2a21f458c42bb8df2000415d8295150624243ae831d162e2b54148879511c221f414b871916322372541c00105760a5437c8767162e1e5443e88c31506238414b88dd163b1c6456786030bfe23e44748901074a2c6e3308b0d8b361742541c6f9049229bc56a8af502c20c6438c8b1911ba2c6c47c85f711d2008c010801d0e762c342658a8303112c6e46e81610042007453d882d0f221f745868188963305840ba860311f223a41d2859b0bad2c5e14a86f9104a2c4c470829711ba2c565888718962721c441287d50df2008c010801d049229bc56a8af502c20c6438c8b1111ba062453d88f90bee17c44748901078e1abc2e34a7b91a2008c00e801b0b9205fc009812d04f209f417e80af09a629ea588c023003a2b3c3018a7b11f11ed62cd86610ba50aee00e801f01761eec3c787db10561ed43ca88c316222b6c4708b050f6e1e2c3fa86f900420a9c57088e5057609a2570c31115c12bde0ba85e695b71be40118021003a29bc15181610e322bdc0c58adb11d12c463b9875d11ea2424587c53d0e752c3602088d50e761ce42a3854303fa0642585c6f915112c2657887d6960f1cdc54d8864960b008400f801d017609b457987b69607086403e4b018f1a21a257fc5f10e2d2bf60b08a6e95f714fc2b88af988621cda57bc021003a180c56f4af5855a1c6a579c8c10fe92bc6460887295cf194c0304abd90de1ef2292c525072212e2551c78d11651efe3018aa2832301a406187ab017322fc3e04001817200040c842b584a21efa0c8c10f032223d415a8309063a0c4448488e50a7a2af4573890495df008c010801d15ba1c6c47684d3031623a446e83c3074a2b3c47c4ae78042007c57788e1048609a457387f295df1be415387670e32006c17f824914de09e41aa812d032607a40ac4abd8a7a2bb215ac2b5120a1be4153828d0522094c55e4ad787f213fa55ec8d711a21d9c1a783530e320c041068195047e17c40bf42b591ea02f415a8ae511c22afc120824311ca1efe17882dc856b010446a8021003e1d5c3b587071212240445788b10a7a1e543c588c30fea1cec39b82070cc2199c47c80690dfe1eac561877d11c21f04134826d056a03020c8c10f008223542b081130f8e1de43df80c101862af418e89090a862bbc48287730df2008400f819111c2090c56b826895df0c74484830915db1c1c54e873a83231db400d82ff04920a7c1aa8279051e07a4096819102b12af6010801f157a2414153877315aa0d3c47082e515ae09b2575c4cd08761cda574c6670e6d2b9e3ca88c30e752af6010801f0eda2af4572c2ff053e0d3a55ec8e104862af2571c2a1152b2a5446e4185830a2372570c25105192b7e0c588dc95bb)) (q (ReplayFast.packedGroup 6 0x2fa60298051009e236c37a87510e521cac32a84b5016202bc0098015012a093c3798b9b0b6d2f562f88bd5128d2f960bd8a6e97bb252c2ea8bdd17ca167413a8beb17de2fa43954bf182f617ba5f4c053009e2fa25f7c94b0b3a175413a8bdd17ca2fac037806b00a6013c46d872b096a02bc00a809501220ff42ae850097d72fac49f8bed8a321caa5f5c08f011601bc03584e117d612d42af859297d7138404e808f011601bc035893b0912157c2c98503094e21243c788770b812fa625a853097cf1c1c458878b10e617025f2cbe50ece254a5f2cae317ba2f8e2ea894b17c316742e04bdd84ea252c31a8637129e2f743b187690e5e12d426c4bdf87fa14025eec2750c6a252c31b894f17b6023c046806f00da2d7436c87310d4a12d42f985f109b52f6e3a9872897b3121c2534b998ea61c9a13ac27512a60b9404e85d505fe24bc14d8a7304d917165b48387156509d64a5808f011a013c46d82750c6a18dc4a787630dba2e6438785f1096a02c405782730026005404a85b70de509d604e85d51296167413a85c5128509d62ea894b0b3a09d45e78bd791861e545e8c8710b8109d62b082e5013a17544a5859d00a6014413a870f0b8221c443b87950f1e213c43e87f917a224dc26b84b517ae251c2f886550e4d2f5e1d285d70ba2058432b866b12ae1d1c29984cd0dc609ac537892e97a31c3c38a806d121e013c46d84d30c0617dc05880af04e6004c0bf828e84eb023c044806f121e014c02788db17a224dc26980b1015e09d400a8719072e1bdc1da83d497a317544a5859d0b8221c443b87950f1e21f43fc8bd10e321bdc37a894712ae2f561d28bd38cd617425e8c2e5013a0a5413a826d125d2f3e3b18751179b253c5e4895697971e3443a85c08b8b135426889371276121c1c38ab30b892f16151892e8bab2d5c4a985d505620ab4495814b125d17564a585d50f162d5c4a988c7178a2f1c3b9875d1286255c5e48771129d2f2632d8b7a978f1be438c4bc5929604fc2ce85d50f1621fc5ab8953178a24ac0a5892f011a022c3888a68978b0234044819d034e05842ff85f9129e28244a34bb385462eca5e1c943178311943584b81811a02245c04b5796ae17525dfc08d011205d40ce4bbd8cd6174a5ddc29f06a92ee614e870c97430a5438445d58baa24ac0a5892f053e2e825dbc37d073a0f0a5dac53309ed2e862ea892b029624bc09f8ba11767092413c4ba18baa24ac0a58b8e973b2e945d084a707062e725d8c7690e4d2ebe1bd84c0975b18d43974bab895214445d4c48b14092e9e126824f00312e962ce863d071216fa5d1c04f11b609e4140824f015d2e862ce85bf095a129431e848b17392e7e124827c96bb023c04686350c6e2d725cec8d700fe02845024b9b8be229da5ccc7630e4d2e5e2ce8b958c6e16fa2eac5d5128e04fc046808902ea2e46152819c8efb1974506477b8efa0e0c3bd4a0d941a01a22eac94b0b3a17544a786370cb22e425c9c7470e4e14742ac4b9190e604fc2df8b9312a61c0c457879510fa174c08e8b9097272e4c49b8387127613444a189f3874a11943588895118a27ca5c9c08d0112180c5c04b9191ae1c0c45788b30f2a1e3443e88990ba6174435886b306b210b45c281f900fe279a2eac13f129616742ea8b910e26254c38188af0f2a21f44618b93125e05143af89570cd6235c046808900fe174c2e881610342180449b839f07461ce410189e88c37186c30b840707c92e4e4a582a1172316740468089033a069c0b087110c02254c49b8b8b8e0622bc3ca887d171117562e4894b011e0234037806d0baa18d436c86dd0cae1a942ff860117162e325c7c2ff125d2e36046808b16b12e2e4a989370b3a0a544fa8708970f027c1334b8381462b622eac873027e252c2ce808d011216fc2ea8295033a05845c185d311021e344648295011a022c1a98309063a1ce44ab4b839296195c33589570dfa2dda2eac94b0b3a04fc1bd85d5126e2e0c4a98709115e1e5443e837d150a2e1c5c4c3a50bad2e1e337811d0302235c0b587cf170b1df43bd4b83811a02242ff8b818552069a2eac08f011a022430086db03420f540d3865702c20e6c14a85d510fa1e5445787090552254a5bfc32705252df6121893296f714f439b4a77811e02343a98a7696f305d4149479d8f3a01325bbc31d0e912dd618e895696e7167431b894f0d0617444a34b718f1a211c5b7c48716db028c2534b6b8bf60a744954b69870e16fa5b3c29b0e0d2d9655985be96c71334254839b06f60f525b0c3a509992d7e5ab884496b72d6c45c4b5d8dba253a5adcab7094d2d6618e835293eb27d44574b578f162d56458870296a70f5449b4b51870e2cee2df8ab109490dd63798375167613c43934b4f835a06c427284e3017e0f8c1ef8a04969b028c0a5829704d120be45e882e96970da420a83969693124c27d4ac98ed62d1c560865115912d1e39587290a5e2c825a2c59b0b3a273433d89d296870a945a0c17503492b061818ac0967f0a941454b3d822e14ac2c84b3b948a0fea526c7470e960c845264b39884a2cde2958060966710841cb4b29963a194c3288a1500c22c9e181872a963b1c9c394830114292c5e14b8033017528562918a14962b0c743a54b1385fe09ea588c24905192be62f985e695cf03ec2128ae695df) (q (ReplayFast.packedGroup 6 0xdcc1b683d4980f023c044806f121e014c46d83b5072e0f52602c0a3125d2ffe38084d89497243c46d85af149515e62ba857912762ffc4a985030e061e2e046808b11621e2c4228bd9014629d44974c038af224ec5ff89530a0601bc035855d16b21c24458878b108a2f640518b1f125d2d66046808b052a2d62600c72506a115e6037806b0af21d5c2ae4b01960222ca5ffc06f00d62c2c2bc87510ab91f6e0a5826c89d7052c54343758df22bd2143c50300de01ac029804f09d6157c29887550aea0dd4143478f8f7a22ba143c93b0dd21bc45ff829518022f6404e80a3125e09fc09f8287180622dc3c787db016a0a4c1508161031624aa143c6e90a661d14143884f0f2a22bc6014c0197fe3004046808b06a130064218795109e14cc3a282878dda1ba449d8487011e022402988db099a0e6c14385ef128e0e9449b83d306d60e5a5ffc08d01160d525fdcbd90fa31f444224b9d813a028c13d892e86eb13ac6008053009e14c42ba806b00de157c3aa8bfb127e1bc437686e9127614cc2818725063a0a343a4865700de0dd45ff884f0f2a210c5ce8b6f125d2e76428878b10b6121c46b807f00da014417b8933039218c44a58b4f10a21e2c4518887109e1e5443888430b3a296430b82470c7e2e725ffc2950e9201bc1ba82e5090e023c044806d121e01445ff892f05ee0724318894b099a0e6c57a82930542254c0bf86830bbe253c1ec89370e0e167431b88b714562da2601c29515ea1c244a94bff890e028c5ec8aab17fd3006035804f0132035a5ffc08f011201b44878051052a099c12184cd12660e6c14982e303961a344a3817f074a065c5fec3d9126d2fee00b801309d612721bbc06f00da014437a87490e8e1ca43938377059a072409c813b06ea18aa1bbc06f00a618bc31684ed06ee0fea5fbc08f011a19f432386d896e7252c2ce85d505a22dcc2e088710f2a21f459886f50f1a023c046808900a6236c3ac8a770db6251c32b85d107360e9449b84d307aa24ec1cb836b01460db45f9c92f04921bca5b9c63717e6253a598c2d10f1a17544a5859d011e022c4ab8b731286135426889371276028c243838714ba24bc43888770f2a1e3c4618849094a140c5fb894f0cb62cc429987650b252fde047808d01161dbc36d85930cae14cc598cb310e7d2dce4ab894b05a217542ce808f011a14f42e7894f17e61704438879511861d8c36d865716f52d76172826485a317544a5859d05a2255c5ae89430a7a173c4a785fd17ee24dc2e0879117a92d7616889570e2217544a5859d00a6014426a84d1126e24ec243838714ba21c443b87950f1e21f44248bd5094a19545ae48738a96164a168c7110baa252c2ce88730b8218d431b8727129e17f449b8a5d12762dcc25782d1091a24fa439c8710f2a21cc2fe85f1126e251c5fa8485090e123449d82d1127d21ce43b878f10921c4402980510caa1c9c281887312861354268893712760e1c5c9c487094921ce388805100a619543938503129e21cc3c588670ac22e4c49d84d30a3a24dc49f846517df14d42b44b938a0621dc3c788490e2a1c3c388827500de01b40298051009e236c24f8487094a14c41c389370bee180c5b7869f125e1d1c124827d09d6056409886f28f1b17544a5859d00a601445c984d312761e3438885fd129e195431b85c110ee1e3c4248bd916bb140c393478d8f1a1d443c68b9309a624ec24385d512961674047808d0112014c0288b5d0b8221c443b87950f1e21f44248bd90952140c1bd83d507361c9c32a8a770db6251c32b85d0979b023404482a916811e365c984d51286134c49d894b12ae14f43c68bcd129e2f3e32d8736979b2e4c269893b12ae13544a1853d0f1a023c0468bcc96c7195c39b478d890e023c04488c311921e543c6884310a62d8a5c9c937129617545f7893b09a2250c2ce808f011a2e4c4ab853d0b9e253c5fb85c110e21e5443e88c317aa2f3639b86570ec61b6a2e7c59d0c6e196c2e785c0972724dc5e6848d127e12144a585d517de24ec2ce82d1129e18dc5eb8b9285a31bd413a806b00a6013c46d87590a3a1304395839306d20db400a84ff0de60b4406a4b938dea252c2ea8bef127613444a1859d00a60144353863708ca19542e088730f16225c5c94bcd929617545f7893b09a2250c2ce805300a22dcc4a786550c6e11942e0887110e61e543c588c3112e2f3437a8b93929618dc268894300de01ac3588bcf0cae2e4a5b9c4d1128617544a5859d17ba2dcc4ab853d17ee17044388795109e228446184cd0dca0e9412089470dee0a345fcc3090e752fde4a5808f011a01bc036863517e61c442f886a50db12dce268894317ba17544a5808f011a1bd43ac87190be2251c1d28bf50f2a21c452d86350db2195c5cc8b730a3a220c49f878f0a6a21542664bf5874a1d6437a894b0b3a213c43e84cd0ba214cc32b874697bb17544a5859d011e0234389871516ba1b6c2e0865710e21e5443e88c316f6255c53b8bdc97e71d8c5ae4bef8b3a121c1c3819097d71e3c43b8a5c97d30abc38c47798ef21ea40344bdd950a251a513cae30b81137e0468089052a2d0213acbdd0eae09d45ee8be900a6014402788db0e521cac32a84b5016202bc0098015012a093c26f8a2693cb1b944f2870889bf1b9c2db8a770d0617cc3a3857509bd) (ReplayFast.packedGroup 6 0x121c5a84b9d89960f12168c6f712960b44389c4af011e022428185190a3a250c49d8717090e1d443b18957129e196c29e87371192230c45a88c510a621942668c0907362ff2168c6f7095e315437782d10a3a24ec3c68c45095e147449d87230e262e7243ac8b510e931561688c5518cf29dc5984c55895e147449d82d1090e14644a1894b0dee01b4037894f18aa1d444ab86a10a7a196c2f2873707361fd262ac6f7095e147449d82d1188b1c643c68c05854630123dcc8b50f711eb63d6883b06de140260cc75d0e3520a645a8828981f198432d89470b5a252a425c06b009e15e241dc8db121e20ea3d6c06b009e09442bcc25501a912be04d808f0116013c0298503127e12bc3d685310b2a212c62a87230e42255c2bc89528f5b24fc04d85030a4e250c63389531832253c5ab85390f5a251c410c661183d1eb62e4848d0a72303c03f8c1f0e0619a433388b1115e2304462885b109e01a43d688ad104213342718361075530760a582689833319c4a985271286026c60c886d12ae24fc29a8c1d0be624dc38188b3116a3112436c7530d0621b260ecc6712a6149c4a1893f0a6a306460e8a770cae307c4ab4c4d811e0224487806f07b20f6c1c683b4983330646264c6b953a1cda60ccc6712a624fc28187230e421d4c60c4c4d98ce254c4a38527128624fc6268539183e31a6047808d0cae19ac36c864712952e36047808d00da01bc60e8b8d0db9319e2578a8898cb02340458309186d2bfe37b8afe9837023c04686570db2306c32389470cd6252a631cc030e6d3186019818a98bf0c241454c5d8dfe179260cc9570af31c0c2a1848d116222cc45788c1116a231442d88c90af11e3e3c7870c8af315e4272873b048202f418482c11831316e29c8c0e98b3196c6198bce95131be43b38a8898af227444d4c558eca1652554c465078121f63818adb094921de37d8c4290971d542ca46138a72307a2c3c84b1552099a257c4af0b0e24fc04d805111b6140c246861312a6134426a893b126e0e1c25288431092231444e884f10b221f4461887718aa255c2a184cd09c628741cd83dd128e1be45b18b310b5a17942f787150bf205ec49581590c5618d439285c702962e8c4974c558dea1d1c32b8c49128e314e1d28b0c98931a0c346894f12961754609c63717c12f7633083a517ab1fd439b4a69811a022c1568a68893b004c00b849c8c2724fc04d86130a862d5e62589568f83252c31b8b5717c11eae3d680688f171bf43a54613895e24fc246807f0a061e2c4ab8bd50e1222c445988af118222d4462884510b6228c464884f09c6139439b873b099a081c21d836100d21eac45f87c11062184c293893a8c272f6425280df080603041f382c10c261b925eac4af0b0e0a1e14d8287125d1e2e257858716b21e2a508c2950e891e2e25785870a061c24293878b127512be49f804f00a612bc298486d8df61d1a257c943095e140c624895309a624dc2468535187221b45ea86f714212f563b18957011e02344a383a5099a215442b889d10de220c4668bdd183a1b64323894b0b362f525eecb6312ad28463b18c1b0be219ec5ee871890db255c29a848d00da014446d890f129e11942b4886910ce21b445a88c110de214c42d88cd099a138c39b8bcf074a0f7432b894b0df2251c2d68c170de618cc5088c1298a30e94627c4cd10aa227444185d098933124626c9570136312e37e8c429893140c6244c45811e0234045850310d2232460487370e76253c32b83090ed63112624c9430e0213741db8c4b116a21a44648c48989722cc3814c49961e14e439b8207091a01fc2b487bb00d21eac3d488bf117a20c441f8c49116222bc46088c510b6213c27184cd08020d842348bcf07cd3126046808b161e2d9c184892f05fe311e14f834a988b300436c44df853a137c4954c438eae2c52620c86f10d930fe1e98936987b18dc2e042d98de20fe450382d90a0130ee4a98c398eba0234045831d186f0a9c1a9409b813601bc035851d0a4e156261ac6610e6d30ce3588c319186231444a4c2f8d4618aa616c311126530ae32c85a30ba130a632b8748984f302c3794c258296296a611c37b07a53086323808f011a307432b86dd0ec6254c60fcadf0e6d3076047808d0db61c8436b4c1b811e02343b185f10db5306616e8932982f01b402880170b6618cc3798c1584a20722609c2530391304631a85be8fcb1f940344c0f98122c043814c0d814609a2604c4650ad1300e4648881916a22025ffc14b04ca2a8452e4b8d8c8e1a9253ac0a30f2b2d6c384457990b2228446184e30dca1cdc1ee85990c26195c315894a85ab16b43154287811a022c53a409b80de01ac04d85790ab9026e2bc8c0301361bd426c409b80d601bc2bc855909da300c14385330136136449d82a704a61d4438c86ef0a06243c46d82d105aa1a344a38a1d126e0f2c1e7837904aa006216ac6ef00da01443a4863305aa07221bbc3a508ca1334427879510ca15a204dc2870de601ac03785790ab213bc601809b06ed1d163ab8b8c86ef251c3ab893b0af2300c2998503011a022c50e893718122ffc4a982d10e2a0d4c1aa87450e4a0dda5ffc57917fe300a605c013002a16da04dc09b0de5292e42888c11145026e5118a4b04ea026a50ec487074a0e1c2668a1d094930260478089180e)))) (q (q (ReplayFast.packedGroup 6 0x62017c02f003100b60168018901f234400c407580ea0062026c80f0099001640780048fe3203c3f8479b901e1e6a034c86300d11e164318784906f218c41b47a391221e8a3c3c8910f0d1dfe456877e8f9722b43e54799915a1e6242dc8bf111920c645f88308fc322fc3f047b1916a1ec242cc8c11145215e460885a9003230440047af918a1eba408c8c510b120164088804907b21bc42f47e790de215a104c89d041104ae44e812a8dcb22ac37247c991521b923d8c8a50dc91ebe45086e48f4f229c372443f907a10fa104c7e7041104ae3e4812a80d31ec403447a38f5e01a2026c7a700991e863d0804c8f0f1e8c02640058f0e00123c2c78500091dfe3bf800494a716d45294cc18b3a2962089c66102252e362cd8b8c997f1c1c4e2464b8116192a04cc097013129d614d8a74949b00c45264b298ed62ca263ec59b18f92a5632c8a9495971bec565485384a6214a646c6ff197d2cf637f8c8c959f1db459e446b8dee2b3a115c085045508b6042822c84530214114414f8042053a1c5c0230715119e043846688d3021c2354035810e11a200ec01d006932560f18c9497ef1d9c64d4a698ece29a25e6c75317ed2cce2fc8bcc94af00ac59943b580620ed21d7c031075d0ec601883b0876700c41d9439580560e5223fc08f08fd120e04784828903023c24040ad804e02b2057c027015d08fe046823e806f00b401b4039805a00e20e8c1d114ad046604581188163009c058415f8052057a0bfc02f02fd0e5e0158396872700ac1c9439980560e620aec02902b90566014815882b700a40ad48838116220a621c41518852d2e0158b4a997f09446464cbd85e22fb21a2c311068932ee26d858c9973191c3944cb788a2110c36d4cb58daa111436e4cb387ee16b4347862a911722744454cb181f614c2657c62509fd1fde45a87f6910f230444340ef81de0d3a573c6fb0e91192e3948ae70e551926324864b00c132b631a86b2995706fc16d4c31844230c23d2c04d10c61e92654c543194f12342664ca58dbe16fa619c46518662dea44dc89b113a21aa651c10706a5328608b83509033218c40c4c9f84521e7e026879f0fd5205e4568816993b0b9404e8266902b22fc40a4c9b85e21ca264cc63713553256097815c9863043c1a54b8b98621aca187c68d0e9d044e331866500d2044c1874a0f8cd61cda4fbc46913ee01a2459c1c705b5220e08180ef02310d16152828902c2325437c89af0dfe26a42cd8345171626521a2cc950dfe26a42cd82a50512058437c89af0dfa26c43738251127623bc38188b71166227445a888310d21ed42e989ad0cae19ac11e8601192226ac4d388bd0a7a06fc507810f0ae2115436d86d7068a192416e80ef00c1325e54b8702992b0a945704c93891a2692648c77508fa1b6a613c1610511283e3b58352917b0b8c16d80f3141d026604c8c268f5308a403487a90fd1207645e881c991f17042e3859f071532360ba828a9917017402d86549913124c28e872b1692321e27b81f101e6291403042918a6a25d2144c2910dd60a2257bc6ff15ed3216297852d00c12cde2948b36990714ec2b88c81885a133263fc33f066a0a2a63ec705152e175a63dc27d04f203f40574b518b362d4259dc4891675228e45186e4960700bc5814c79864e0b6263bc68b06521d2263ac027005612fa639c9851306261c514c489145129661c38a590b7e28ac4534aa182962a846124c71924a01f2637c59b0b3a272262ac0f309fd1ea645e87a895432a841324c4386d20ff25fac9bb09a6265a5c6c5d10f2216fa525c02701fa2c82427c6e5149613323d6c027005613022f0c7ad01360b444a984af0a32250c4a3851d1276121c04780890a061c0c43e88af06f60e1c26c88c5126e0f4c1ed884f07361784266853d1886255a3d6c4af0a3a0b4428c894312a6026c28184d90f592ac6121826494cf129455885c28f5b24ec53389570b361724243808f011201ac027890f00de1c0c43e88b706f60e1c44e8b53126e220c1e985d7076a058400a849906de14043d686fd16fe0352533c4870a7a1c0c43e88af06f623145a98a6685a330e41684b71870e0f0455384a4908f190c2e0471396e22322168c2d1128e12bc28e893b12ae1c4c28c89430a7a253c3308503108d287e25388c3816615b2423c7371192230c45a88c5108e21942b680b317b121163a888448e271d8c50f8bf716e61c4a50fc4af0a3a24ec3b1851912860b444a3850312ae2e3429e85fd143a24da389c94b095e147449d848705a2251c28186f50e2617f449b8387143e2fd261fc6f50eb21c5a610c1610bad2d4e047808907360e9461f4a1780660f12425cc3912ad211637a874685b3094414942d185a21bdc04d8c5505a212bc16c86f111b6243c50b851d00a612641cb8c6d128624ec24388450dee140c4ab853d1842253c425873b0612214e0bd82929097023c04488c9118622d4462885310ca1334604839b16a50b66257884505a216b437b809b0de620ec1fc850110960b643908262974f236c4878ba698db14642574c45916a211a5fec6f70eb63112422c5f7126e17c416886f7095e026c28185190a3a250c49d8487070e129442288c110ce2ff462ac751188b1a343a34bfd929e255c29e8c0885a312bc281894b05a217c42fb894f126e167431b851d1276) (ReplayFast.packedGroup 6 0x219c46384cd0ad215b439d8737085a081c3c487a3104621043e280dd09ca21746228c73094a32c41db83890cc200d206ec0dd018132c64c28987091226242828c73094a0edc1c183aa877b33bc1de898112e625644bb88e1125a25d4282848919622a9442b84a509ca138c1c38389070602fc45f84cd0fce233439d873706160b0421b89e710b216845c248bf95e210cc68b8859048e1dfc68488330f420f9c31f88be9a2f166c2d08d08996325cc68b8976877b090c67783bd1362257c0a589a5091a24e447688ef127632c4578885710b2166c2cf85a10b3a26ac68c850309c62e143bf8833080e13343f388cd0e761cdc185843713cd101e2198d0907ce0e1420385c69a331c9c3958d13860627c2658c9a5091a23bc49d8cb0877b090c67783bd0912344c4b1892911ba141468c8aa510b212942cd83870b7625944ae8cfb0dee17dc14a87189a33258c68bc50510ce15b408786f9054e0d4c38c871b05120a3426b820d0bee3456129817e9a27052c2448cef1a1623dc4a18cf119632144266839b0df20a9c14686ef0de2094c12a89191a222b043958cb1069d34465228379084610843934cf1928223d41218af1154a2bcc42c859b0b3e16844df86f719e20a5438c85f713320e1c25285c71a1f140c686c6350e4d33c612182691562029417282e70efe1cac3d0850319e1342e24485051a16214443384cd0ad2000414b8087085a052c2448d0d0b3e168467f8843109a20443fe84e509c62ac405f84011a0533fe2d0859f0b3612941c38cfe9a1b122412187c9156e2dba685c505154a2dba684c43319ff0eac0028822877b33bc4de89b312c20a5c243814b127e23cc49e88f119f61f5c4288867118e133439d8737061610ec1538789051221040b08187031608841a9834d021e2b042b883ff0d5a0ef401a4cfb84862a94579885904d22ac42cf85a1014a0b9c3bb879d19e7143c678c38909491e2e3bf88328e271e2c3894a1f934e14d44d2471399de341450f89af138a25ac4dd897f0a0a1c4c4c882430a0a052c4a88953120e33c414a80a304d22aac5ec4a1f9a0a33bc50f8989130a24c44b789870a0a12243818613116222bc45c8aa510ae2a6c6208bd909ca138c39d8569014a33fa50fcd0519de33cc14a8707116222bc45c8aa515e61ef454d8c410e760c2c50f82430f9a34244b1895f125225842468cfa9a131cdc5798d071272269424684cd10b210ec67bc59f19ed341e0518c1c9a0b33bc4ed89c7121225544b68993136226f44c0814b091a1c0c2828299048622c443e8aa515e6215c42c83890706129c13284e50b42037c681c2e7140933ce67989af120e254c4e2896b12a226ec4c8897f0a0a122467888c9188a2db2678c4890a0a052c14b8cf09a03129c622885c99e31cec680886910ce1fdc42b8cf11561340639d830b048615a42b687bb021e279c1a7883105ca2b0455883ff0fe620443d784e30b3e16741f34cf399e626244c28931130e141424487030c2622c445788b9154a215c54d8c41094e1394271873b0ad215b40718cff818210ac1038cfd8172279a679ccf319f2258c4af895912c2090c2468adf11ba24a439d830b0e0633ee28288b11172215c42c8c4109c6167c2d08569085627a267cc2990e0622c445c8aa51882287a679c707116222bc45c8aa515e6215c3de8a9b18821cec39b830b143e090c3e68cf312c6257c4948961091a133428284e310b210ec252835b19ef16844f44a1f92e625dc4ba85050912287a67ac9e710620f9a679c70711622bcc12188b715a6052c13282e5069a309e1108c27030d33c615c84e499df33bc29e8543136533be4e38535137933b60dc862e99d7110c22683d899d3071c45e4ce7920a27144a889d70ada15a40888ce588c611745064ce38156338617e827a99bf0a74019818e99bb041c08c4cdb842e086c09e4cd982f217ba66bc07b0892335631988c10391334e03880750ab1334622683b4977b168c5de4ccf93aa27644e78ccd8cb21852665c10b01a93326037806b0ab9331e2ce85be942f119450b4cc588a21a8c03b855c998700a4013827c8ab716d412686f28aaf156c03c8556992b01d4038855c924f1b0c362862a924b12542d986f2924716bc2f2492184f60a041268158897f12fc07f84b8923f093c24b86f2923b01bc0358558921f026c28d890e9237179c2f783cb0c1524660178288922f017406a4915806200bc2f7491391be24ac24984bf12220dec2cc85be9223124c25f84bd0842243e276851f11820182486c27d04f6234e0f6815891a30e4c25c48c589a617dc38e48c18c56079c31948bf8292296a44dc56f11361aea00cc903003122b647788ac915723dc45548a9920e22a2453c90b114d229647f88a4914723ac45148a191c6228244ec8fb1139224646f8890911b239c446486f91e621ba429c6ff10a50ad618882b480fb236c03e486391b6218a42fc8d910bd00b6012802c901f006c40748b58052325201bc025006d00e60128038803b020400e407d91a601f2008c01100f9003e007807c801b003403e401992460062456c919003122ae48e80189153249400c48a7924e0062452c9210031228e48b80189143244c00c489d923e0062448c9110031223648a801890df246c00c4863921e006242fc90d003101ce039801880e301c400c40318062)) (q (ReplayFast.packedGroup 6 0x113c1d74d25933a23ac49b8cfc9a47196c3094005800a1ddc41183ab181214242838d29028e1e7268ec2251419346e4648d1395462d9a5aacb5d138904ae14c87cd0e760c2c39b86df0e1222bc45c87bd188213346848363087604aa41ec48d080321645aa42c1844a1ae2095c7ab1a4605043bf40358aae0acc01a812b05810b1e2e089e70c7a282a160ccef058e26044bb88e1125a25fc4ba848d1a4a1c0c30988b1115e215c42c87bd1536091c266873b08760c2c16087ab09d20d843bf42c799de090c1638401107a26f4478893d11e6258449f89bb02960a645ae88b1115e33f45788af3153626dc2e082650e761cdc338863d0c7e34161748cff8616283241ec243091a1ebc457883d13b62d744b6483d848612343d788af107a1c0c4b5483d848612343d788af02962d744828243091a2164463873b0f9220f43d787f310ca348c4274b5d85321c12200c2c719de167468f840111e624fc401ccfd136d10062ce84011256237c401480b901622ba200c59d080e0a643828a9d0801101e483895319fa274a200c73b0612052c2ce86df0486101c67f8af310ae100467e808b011a254c1a8829916b9100639d801b120e0a6438288af080222e267fc73b0e6e16742cf859b0dbe214443388b1099a342421d8d1d0a061c0c3958727120e254c68944078e76274c47e82990e0a22c445788b915e6215c200c7bd1882348c26642c7848623dc4a189631366271424682990e0a33f445889c10447167442c412b99de04ac4de88f312c224fc4ba8cfd136e088c46488750fb21fdc2ce814b127a23c438086f9054e1c6c5fa82970066173c2e08ab10316063c31e863f05d207e43cf822a84471cdc5e7866b13721be415389b50be21c62104c6f71a3504ae2468cff058e0c24246812b130225645878d251192231c46588cd0f8e1ec442b8c41099a0904123822309c615a42728401017e0822111c5090a0e082637c892d125e23844718cfd054e25ec38d828f09a605844b8839d07421dfc3d587a1044619cc0d7820882570c242468243080e1ebc3e488590f4e213c43888650fe620f44638d090e760004485895712da052c68f8d050a06321427184e5169e073c1f0836107be02fc50587a10efe279c0b1812a9a0b052c14b8ab105ca1cc4681c6350b81101e682859d1a3e052c2d0859f06122c3c46488cd080e1fdc62085090a0e34240008d02858f123416389811a4a24bc47186f9054e33f438c897b1a5623243d88241051934ae39b8bcf0cd625f42f889789a4b24bc471859d19fa25ea163c48d04860b1c4b6892b11be341442c88c719fa259c5648bcf12d1341646f892b0b3a200e67e8966858f34146928243091a34ac3d787c910b21ec4432883d118e200c684856d0e76043c0008d1f169e0b1c1728d2d854e0d3a695c14b0b3a101c39d8d1e880f16742d0859f0b36123446488c710ea1f1c42b84cd09c600043c584069a4b090c2468d250f5e21c46954d258a063492681c2971a062ac2692c59d1a3e052c58788c90fee3492682c243091a34143d787c910e221943f9883d1a56052c121848d09ca15b415c80b304d534ae0a585031a1a1702691cd0906161cdc21d87791a4634a628485070f3a0b9c6904d27821e0d4a682c14b091a341457988571a4e348e69184e49a4f140c0a58d258e560b946904d238572348614b8ab09a0b16742cf859b091a214443388c7099a34246828569085a347468fc90b12ae33f44ea4d1d86161cdc68580691812224c33c4d05891a214468284cc9a3717dc38b4d0b86161cdc21d87e50755342604380830ae13416281839b118e1674682890b12ae34644ea4d058b36166439b86571a0a23ec4a38cfd18dd341642986f918ca0a9c14686f104aa1eb439589151a222b0267fc9c711ee250c4bb824319fa27042ce8859109e231c5e789c30df20a9c38d871909a626641d285f1137d33f668c852f0a5a33e64f883bd95821ca201ac3bd06120c7401a4cbf82ce05944f44c738b3616744c5868d131929e649f8011001a003c43748bf8f5e22bc5b34713800a206a06ec83307cd00d667780350e26341439d88c9118e233462287c71546310406e8cbf091a133445f895f18e626ba45fc85714f2141425384e3094a15a42b680e306c2100c1c38087117e345c4ac8cf18486216265fc961137631ce67c870481bb258c4e28cf9197d00d66778989130a264c472896f130e141439d80350912232455288570f8e31cc5c98bd909ca138c1db8383014a0372389ccef0e2624ec4d888ef12be23b44d289730e76052c24682431192231c43a87c70f62215c2cd859f0b4216744d58d190a06138c3bf8833080e1332389ccef090e1c4c4de89b311e224f44b089750e76052c463829719f51c4e2438713130225644bb88e1125a1cec28288c9118e233462287c710ae31042528bd9099a138c2b6838707120e0c07188be8e271c4c39d89c71a1625b2389c243090e23244638c450f8e1ec442b8a79099a1c4c28284e3086633fa389c963029633c21dec713077a32c637a874a8f8720444428b4f0c2d0ef667783bd131226144c988e5126225bc4c38505091200d4552885718e612945ec84e509c60edc1c180a501ba1f9c466873b0e6e10dc1038cfd018103762668d1710b20304122877f0f8500d64c28989130e1224282893110a2) (q (ReplayFast.packedGroup 6 0x90c5b38d7d11622a9457987cd04d205041bf4dd38ed6240a6bec2991af9374618589e688ff104c23f4dcf925e0034008800f11413736677873a9b9726a433089ac9b931be4379445988b20e841e24dc794e6099a6e2c00f1121370e00788a89b8336e416440b7816e063a6dfc3c7126936f65588d45028228126ddc12702d936e66a287870f8a030a6beca731aad35be14c8d7084d702941354d5f9afe030a575ca370f4d233e2a38aea8feb151c3fa8b2a901714fc6be4035856600d4467898111c624bc40589731a4f1474393872b0926357a405c97712b2202c4bf8d270a7a1cec46488751102232c62b8d6e9b6f33942b44db58f3a0e0c3bb4db38dee17ba6d8c59d12f535be49788e3163a2ca467c8d6f0c6a25f44bd859d0cb616fc3598387030625c43da8d9112f136be4be866112f136b64bd865b12f9349e496892f11c2238c4bb895906120a9c58e8b2919f218d44be897b0cb636b439b85cf119623340a48c571882361c35985110442349c2b64dad8a7a25da405c9771b5a202c3814dad86161c0c45888af15e2221c54d8dac86ff1de44f38d5906fe36743ca437f81421e741bf8b849b5b24bc471892d09c22c745948cf90c6a25f44bd859d0cb62e5c5d28615179e0e0c21a83e51062279a6d5c43b09991dee6d387af0b86091c3bd4da78b42167c5c24d6f925e238c58e8cf90c6a2f844bd48cf806a0acc46789c711ee250c4b18da7134e124c28e8c55190e271429982990f0635ba6d3cda712c536a633589c09b4f250c47b824302962c7467c8635138216742e088711b4b121c3d74da39386196c4e04da19ab22db46cec48b17092c5e29e8c348acf1fec55e8ab70ff220ac51580a300660e1c6cc8b170ace0f1a613c1330391233e4678035184e25b414b896d0486121c05189571216362c58e89f102962754568c2690b3a2b42644c7af17a1309e6138c891b3a0a6c4b54d9d852e32226c0c3870951322661382431b02052c6448d9b8e0e22c45798c0c99f70204042818e9913366c1858953120e33ec29e87371912199c59489d69913052c4a8890504861eac6ce87f3090e1ebc2d08c889b3f1ebc2ce85a10b3605b433c8227030d36761218c0c9b3733ec5874d99870e129436f8a5c99f725444828cfb118d36561af88589b03090c4b5870711622bcc60688dd125205340a28d811b29365e3bc89e70f3a35641c484ac9b2b1c1c4588af31afe22bc54d8aa50e6e1ce429f830b0ef21eac4f3879d1ab20dfc3bf4cfb95e62bc4121814b1aaa33ea1bfc48b06fe12926c9c2e50e5535f63dd8568984f35f414b8c269b2317dc6994c279afa052c29e8c2705a23194395873b05ca23243fb8ab0984f35f461386350486364439582e515622a843fc8a2b1b26346447d8d330bee363c4754d939a6617042e3859d18de0e1c2fb899c9b2335f41218503090e354a613c7290e4e0b942818ab10ff21fcc3fd8ad31536310439d8309054e15b40878c2706a5363e1c385c69b1b0e1c2564d8b8a462c9a6c4c8c90fee090c6834d878d661ac41128ce49afb14f46be8d8191be24ac59489690cb636026bec73711921fdc1218d7d05ce0534051826a9afb1cdc4648c451afa361628880a517b1360e24387b09afb237c4958d7d165225a42e78d8199f2259a6becd7d0e6d35fe12182e9014a099a6bec8cb18ae232412188df11ba24ac4948b2912d205146b4879d0f4235443d88c898b3e1dfa467c035119e32226bdc10706a135e6008800d005d35de06182ca9aeb1f844f34d7380660f1a644cc8912da26c44ed851d0532358e39582e51ae132266448d629ad3190423186b09a9f052c2cd8c250cee353a163c59d0ce60b1a6b3c59f0b42199c4f44c89892614743d68d6719120a644a98407190e2ca429989d70296173a644cd670a3a1cac39382e509261eb46b48d6f0a6632246b889529adf359c28e872b05ca35bc6b8c14b14e62ac26b7c4930a3a1eb44a9840716522f3c4eb4d6d8c6a0dec2e34d6b8296171a6b4c51d0e560b9446487f702962ac26b3c51d0e561c9c24987ad056624ac6afcc8706062b04522842309fe357c26048cf919e00d228ac04d10c21452467c2b3119e255c62a89b0919f233c6b1c95f0a7a358a643c72b0e4e321c27d4d6597c226aa6b1c8ef1276052c59489ad0b9e26ac67ccd190a42148c67c4d6193e21ca2467c2430566233c62a4cc98892310a467c51d0e560b946648b4918ca02f458788cf0591315628e872b0e4e07c424987ad1912315407e8061148a13fc6afc091199531560f884930a3a1eb425e84c109a6108c1c9806106d231522d5c5ab170a279c18586730e71357633d85e4919f20144674d5b937e19844e14d598a22143c5054d57853235161218d449aab09a4250c6df0942170a426c5050912090c14b80a316da210c42688110ffa139415c82669aa70a5c556c0a3155a2db26a8c48b0eed353e2e189e7081e282a62cc63708ca31626a6c4650cb61ac26a5c945141935262d4849110b1351e3bc881298d731ac382445f8a0e117c2b44d4585ce051c132481d903a204a6a1c01f004209a2597cb2f094929ee53d88ae9a8326ac5e789ac9a7f141453a4d3d8cc22c1e5838c089a7704042984d39814614142534d378b46314269ac6f90e2d34ce37c82629a63168c3358d2f90b234ae46387369a53) (ReplayFast.packedGroup 6 0x147425e4d77902e0e2a68dcda70b81286e14b8a1a99cf124c6774c83891e13325aac08719c92bee3de882495af123442c49138736231624384cc906b119433086b08a2b1bdc46242c7852e2e1c6a28a0a82c7117c5064005806a1d9c0024147858e13da04bcb851ba1001604b88c9154600145aa8962800b025c68d896b052e025c0028d1b12d636244d740b78936095437940058a7a025c05b8515000902ce284814680cf16744e94005937625ac46487f7048600d414b8b871a8a1dac4eb8005139a19844eb8951120a232c62b88c7091a21642d385a501661ddc112879d08c61ae2002c96b137617244eb88c90fee0a5c6a28b8712a224144668c410f8e1f644638243091a216426683630166019c11280050282058c0c340b393ae0a5c4a88905119a310446487f719ce339428385710f3a02cc6ee87768f9b02cc64180048a2b346c04b40b988ca30240738570816f00d404b8d1b09c225ac14b876b11921fdc5c384930a3a1eb44668c411196315c463880110ea02dc05c89cc816f275c6a2895112a624141218661016e361c31a872f05ca2b0416483ff1b7102e64eb84e112d623243fb8d4512a2254c48284930a3a1eb44668c4110ea02dc05c861f13a6196c3e640b993ae2544482896b0a3a138415980b90a2a274c3e6c8c90fee35144658c57118e20041218d870c6a18e439782e51b81145637f8953092614743d685ad0f9a1bcc347825504a61574454810b15ad02e64eb8953092614743d686570cb61f344e940b792a2241424f830b19ce20d428a40978172025c4b18afb016d213623086390d61187e28e849309ee244c1f8861f10992bee2998afb19dd354e12985b50de52bee4e284930a3a13ec6af84c106f62d9c4588af115770a646b88d6b05ca2eb205bc9c512c60a644a080350e761cdc18586570ed6270c5e786670cc21c144e08dd10f5622c445b88af05862b4c3de80b6828f02fc272412789ca101427440b792c626fc4a188f704860acc48889131366271414c88f5091a133442c836315760eac0a0812718c1025e05c853d012e0acc39b80350ed6275c33089cd179e274c4a9890712d6195c488891313760a5c4eb8951048612346bb8afb028e089c6a287f91aa62b4c05b4d77848604446a98b8695f7123439d89510e6e275c3338dd10cc224141858ce51416141c673886910ce20a43e387b110ae133427183631a16100c6b949138dfe16b4249851d0de613dc12a825307f22452488c76b0aae1f3637f85ad09261474379825504a624541fc8633118213fc0e48d5f02fa246c488412b80660f0a04bc53d017204ac04b42c7821613fa04bc0350ed625a45e789670e6e19844b285ad0dfe195c12182b316ce22c457882c7012e258446e892911621cec39b86671ba212346d38858812f124c28e84f716921bcc1fc809704a62242163c76b0aae16b437f84930a3a1bcc12a825311220fe431584ff0c66230431a8d5f0392244c0be891a825702e429e812b0f9a0b1a449c40d0ad11f3614c8b6711622bcc3e688b9188222bc3de8d7d0e6e1cec333855715e234245798b871ba2090c57d809d11252bee579826902822aee5c2848f10b20d8c26648938926147444984c0825714f405c8abb006a2bec095876b137104ae5b388b110ae2bcc121848d025621622e5c5cb1a152bee14c8b6711622bcc5c387cd117231045788d7d0e6e1cec3338d09061633946e88d770ad12aee14c87370e76124c28e8b4916ce35f445888b915e22bcc62087cd170e357c26082c70cce224e1bd8d09061633946e88569141610446b546798dfe2aea163c73b16ce22e46208d09053222c45798b870f9a2bc46be830b0e6e090c1638afb01663072163c0691126052c6a782c70cf1357e078809101592136560872e8357124c28e87ad097212f45a484f7013a03c404880d506d21054133807900d60b941fe89f10e5d02e612180b912c627144d382990187028c6ec40b9806a02e40d580c312c225ac4af84891a7d030e39d830b0e6e0a5c06188ed127226bc4d28b670ed635f445888b9135a2bcc6208667170e37445058ce50a0e15a2061c73b109a030a0d5c53912c22694061cddb137502e601a84e1018614f439d8737061606ac49488dd12d6257c3b589690cce279c05c8d5905362d9c51d82e704861c1c5588d5f1162074c40082ca83571cec1858737052e06ac4768939135e2d9c6be876b116226b45788af30cce2e1c4f38d77941620d6208840d1ad506ae14b873b06161cdc27082430a22376c48289510ed6275c33389e70f5601a405c8d590a82224c17381471a8a1fe43f98ad3106a35dc48281ab1b3a367a6a9c7370cc21cec3f987fb0f7a1ebc62084cd0ae20d8c2328d0a8187138412180350a7a1cec18580c3125223744b5895f05362d9c051876b116222e44b48af3188235fc133856905ce3392061c73b06160a5c06188ed127226bc5b38d7d0ed622c445c89ad15e631045c38db681870a5c39d830b0e6e090c0518dd71baa24143b589d70cce374405c8ddf05ce051c6a28d530fe6367441a81ab0596011c0614ddf920a0a5c0518dd719ce21a462287f71b4237760a082689bab0a5c0518dd716ce375445c8c4110152e1e12182e9170d376e0518297048637665b388b115e630726ebc087010602042b980bb0f7221a26eac0a3052e))))) (q (q (q (ReplayFast.packedGroup 6 0x2c2c0a584d10faa35025cec26b0ee6090c67b88c90fee346c5ce8d049a371fdc121814b1a16134447782971819342e3b98b0a99ef1dcc121873b18ca3414475814b1616134447787d5852e028c1c387d495572aac2544b9d85a2026c268893b1b26286a489c737179e19844e448dd8ee6240c4a78d0513a209ac4cf8243056636dc0a5859d1a621ebc4e588710dee297415389ad09a21c6a135c77309aa2c2a0a0c14112d225ac2d3876d04d623744b589690eda237c4958703115e1ef454d8737179e195c330896712ca33f45ce891312bd09ae0a085a70eda25a44b5826b11bb237c46e892b1252090c15985470a862584693895f090e1c0c45888af10b22a6c2e78cf684d725a413585a69a0b34642958dc0909b2e5c163c2bb179d09ae1db892904860acc135895f090e1c0c45888af10b21ef454d859b0b3e1334685873a84d71db446f892b1a4e33f44b08967091a2f3c46481ab8b3a1ec20a0c1411a36169c0d582430b4e0acc13582c7109932ee51587a6909b254c48385330a8626ec28c8d27135e121c65d84551a32274c32d859d0c6e1e9c62b86b09007021c04286b88b9f0c2c2d5c6690e710b1e14c870511622bcc6ab82431a8622bc54d88b715a6315c29985470a8616545dc82c70b56173c32d8739109a200a49fc387172d200e14c8d051ae10b1e14c8705116e2b4c5dc88b115e6090c6a188af153620ac62b82c68b9f0a6438285330a8616544588af1056616ac2e78803136e26ac6b883870a320b9449f8d6a9773052c67d48038a66150c2ca82990e0a22c45528af11006052c6b883871b320b946b58503127f18d4396480399f226922e7cd27100516ae2a182990e0a22c457982430566265c693814b181a2652163c2c711d51656045808f127e14642c9426b8296173c5dc89a1029625444828243080e274c4d78487070e165446488750fee1ec41af8d6b04d6167c2d08643140916562438951120a090c39d87370616195c330866713ce27345ce839b1b4e213a04dc09b0b290d8e013802b11de149c261409b8116023c04d85968357275c1b189d705321c144578a9b0f7a22c412187370cae267c4a68901056636dc266885907360e741d2843b13962e742d589d08283346c12185a7056605046ee81ab12a6241c2a189bb1a4e26bc0a58487052e028c13487f30f5e167467c89d2835706ac2d34dc19a3235841808b368b2b022c04785949b77149c39541ab8532090c38288b115e6350c45b8ad315e214cc2a181ab090e21640a5835f0b3e168467d8dba9ac7196c39c41ab85321c144588af304860acc0d589a50a32358a0d5c4cf0a4e06ac2c688f3127e11dc6e04ddd86c6275a6edc18f031607e411543638532240c4a7894d1202090c15985431b6e26e428c8d27135a35c45ae82e511621cb45788af310b218d42cf85a11ad60e246dd41419a3605041b14dd788ce3756026884084d7090c174826a9b7735146bf8a0486bf0e243208d6a8283090c159829717720d7c0a0873a86bf2ee414b8243056636ec39b81419192231c62287f71a8a2e1c4a88905052e37544d780a316de121c13484a910b205041af840d140937564a98907080e349c4dd848d04453706560872a9b77254448282970486196c33384071ba226bc051814b04d21fe43f98a2b090e1dea5dcc2970e0a22c445b88af15e22bcc5698a9b0e761cdc3338297170e090c6a18d45029633ec5dc436393ae0d8c6dcc73b1192172e5518b5c86c70d8c4588b5c86c70edc4a6824305662d7445787bd15361cdc6db84cd10b20d8c2e54db79206253c243848d135a349c4dc4b9d8dfe16b430585e4858f2e1c0198d450a8e36dc39c866913ce0b1c2308b9c9b6f1cd467f84610d62103c6b94d1b8eda169a0d5c4cf0355323e05184a89773374467f814b0c82346a488c3a50cf3174436f84cc8c3f089c35d45a7806a1d9c061897f12b20a74061897f12ee187c4b98981006a1dac4be853d0cf105962d381650ba519e64ac8707117231044578a9b116e2b4c4588aa515e224b4470873b0e6e0c2c330866713ce1eac2a0867906fe35640a185a10ad21aa42e04679844e190c0a481871b76170230fc0c312fe256430f8703115e2a6c45b882b076e00d43b5897d0c1625dc2328981006635cc1e2837b073619e4299853919ce36da33cc737179e195c330897b0cf225e220ac369082a0e4a30fc0c312fe25645dc80c3006a25643b5897d093e24b447089771302187c29e88b9188222bc54d880b11622bc439d87370ad215b46e884630d52044440a8c8f1415187e0618977130214f44578a9b11622bc4061803512b21dac4be849f130224b449788e111c625dc159873b0e6e2f3c18586570cc2199c4bd89e712f22054488861f12ea14242838a0b0c86323e0a48c8e9b6f25d428e84fb1b3f357c26040c3806a1d9c0614afb874a0f023e6cafb0781030e002896d0486276c14c87cd018626c26c4c463081e1ac23e6c0350ed61f3255dc39d19051f36002896d13b61f346738d8915752ebe04e84c08f9b00144b689db0532276438288b115e622e46208af1115e255448489c70486052c134809d175e1f344de4abb85321c144588af30486052c134809d15e22aea3e6c7bd0486123426687af0b3e16842cd87cc975f124c5d74d898a3a33ba5d7c51d15772ebc55d4d7d8926) (ReplayFast.packedGroup 6 0x2d8426688fb07363342700c8ef090e0a54281824100160024003824911422ab4154814b112137fe24382410f922adc5b7824911c537f6243800b0012001c50e838711f612942f88aa50032219c60449df870e052c53348db9bde002c46d87510dd61bc402a8059063a1d2422889df0d3201f42aa853118ea134c1d78cd10e32177c1444cd18dd61bbc14287150bd5277e003800900161d44375831d0e92195c6f788db11ee0b5c378805500b222744ef855510de14c42468c7509a623ac1d2859b189d277e0058007001222746f788db19a21d44375831d0e92114447b82d7048200ac012805900fa156434586950436147424188ff11de168c243884f074a228c1ea83d30e2a0a2246dc7510dd621143a5821d11b61a5c4ef48db84a21bac3a8874b108a087447b82d70a061bc402a800b00120164003889d11b621bc298848d18ea134c4758b610f8e21a460489030d12277e197807c85af1bac378800b0012001c299853d0a6a242c4378751108a1d2c10e88db06560b5c6fe807c91b7211437587510e96087437888db00ae015402c832f00fa277c6fec44b0a0137ee18b875d0e9537e619687489bef195c3a3890a9beb180c38e4df3829a05140528db5871236d26f7c6f10f5a0024003800b0492228412888e71bde242c3b38d331616135c30180049be3112427f4def8de21eb437587510e4e312c18e8d3316161d2435e82a700ae015466e84d705120d4c301821b047d37b60a68be09bd70e9c1d489e89bd30c14183806094bf1ca43938305060e297a6f3c2f905f6321403084230e4d379662a851d0e561c9c17c82fb084601822c3c4870146161c2544de385ba07941714de18d622a443824ddf8b321bb43e785be9bbb2bc444b4cbb8b3a32ec6094dc18b8236fe37082648903149c393872b03e21204030841f067a165a240c0f901fa12026dbc4030715369665d85be9b33250c007800d11552abe55785d698bf1ed439c816118bd35762d68d5c9b03168412288589acb0a8c1454d4394162e7266ac5af0b6222925cec43913cd2b3e0ba82a9034528262d18a0891771bbc66a477b8eea0a5c121847d0ef6028c0a582690fe61fec3fe8a9b156e22ec39d85330b1a140c5ae84a7091214644dd477b88fa1dd404d8297173a26bc477814b0e0a22c44578af115362b3c39d87390a66195c2c6877b0db12e7623e8775052e350c5ce8d809a871fcc54d873b0a66149c2c64d2d8a8a2caa632c67b0bcd2d1624687ae86c706ac2d3836302d91f5614b8bfe8e631344585436384861cc41b182e50ede31943ea8d331436121c2f887f30f5e166c47d47d586060c043b78b3716421c9a257c2a705190d8e398876f048612bc68584d1127623bc5948d331a320d8a3e7c37b09711cc61218b451a8613543b7830918ca1cc4475814b0fa91cc63b78d2d0f9e1cc2696c76f1642045c6964d438ede2c2a5a2c76f1a16134449d88ef165234cc6828363934a17c44d58543091a34c44d4416d8356169c1b1816d05ca090c3b48abf120e254c560847b0ca2350c4d78a1b01461fcc3fd8ab7090e1ebc254859b168a0e1c4e686d30be626823fbc7af0fed350e4a989071591322604380811b7d2afe1728d6e895f149c2948519095e23bc56044a18a8e2caa0b6c243056605b455f84a1135d2b462ce8da4957f254c48387690a4e101c69387311376123431a814b0b3a32220b6c16d157d1f3e2c487ce959f18d43238d64957f1da41848cf70a4e162428c84af11de1f3e1a8877b84762cda1b1c1ab0486169c1b1816d09431da4051829712a6241c5948d051376274c244814b15a105b614c824317aa0c2c35382e70532090c0a58705116222dc4578af115e62b4c6a1826909421dec42c87cf0fd616842cd816c880b1224272436383560d8c4838953159226ba1b1c1ab0b4e0a64202853306c624ec4778acf164235c43b488ed12720a6417282e905ce052c38288b115e21cb428c89a50a8a374467f8da70b82103c2e14405835610142e5c8d900fe2b2449c4405853206ac2d384051ae10d8e3b4836301362b22202c243157e172c2024abf85322afa202cb5d11921cdc42e82b905ce0ba445787bd1b32123426684e909ca10ec2028cfe82db05b411581869b330b946c0893b11de2ca44d24d818a4e33de3b4872a97ab028c6e34a3b9476099a53dc66707422f52263c4c70f5d1fde3f98a1a8b2b121c53d41ab8486169c0a085951256237c3b281ab1a16134426a895f12ba028c243854312c2146468c8967070e16742548591956e1f220d5c1ab12d112063b28527098612f42cb85910dd2110c20d8717079a12020d5c76511be24ac1218d0512ce2f3c4648d0b09a2257c24381aa8b2b05042d385950fed23ce1e483670725237624985170979165646e8d0b09aa13443b985330a86165414b88f319ee1fe45158c1299ef33dc4648d4190ea304a67bc65b0e72052c6098ab110e20adc4428a5091e723cc3fd8ab71a8234144778cf711d535064d58d1b933a33de24380a31b0123ce4798b9d82962d361728ab091e723cc5f689b691e73414395851911e523763b98243129e240c68289d11a16134426a89ad133e0a5c2a189b90a321cac172859d17fd1fde0a085a711ba090c1358b9d19ee232443a87f71a1613446098b4d1355304e0a58c1299ef1dcc1218bcf133a)) (q (ReplayFast.packedGroup 6 0xc743ab87ad116e315c128826f00321bbc02b82a5069e0d4c3928221046a1acc0e486370c622292555c7ad1c1a23dc63a88af15362dec48547ad800e002c004824911420a0c454829b0cae076c2818e0d11ee31d445c8c4100160024003824904a2239c13780190dde382448585a70f5a198445688fb15562bdc60485fb11453826375875716ed1eb6003800b001209444738c75115e2a6c13780190b9e092445088b115e62bc470441db8de21eb44778c7511622bcc0058009000e0a0c45482491142094447382410536028c5c3826904ce0b940ed872f0e561d5c48580070016002412888e704de006470688f718ea22bc54d85cf0c6a22c45798af1050622a412488a100362d546f08e098cce3822706c00b0012001c14188a9049222841208e0f11de38343b6872b05ca384614d8bd498eb002c0048007050622a463a870c9c1b383c477800b0012001c14188a90492228414d80a30e1a2b6c7064e0f8de200ac0138527098138360058009000e140c28c886f1c1712242534e0991b2279c3bc800b0012001c13780190482236400d8e091b4e190c32087af0f3a3674052814504d13826120801b1b4e1ebc2e081451b390b3e16781c880b3002c02c844909da0fea703c7570e51381611a821e9c070a6c4504e018d3201f26fbc76d0e5531d60048007001609246fb88a0982b05c418c828884df1dac1378c1512152d162dd84a8960f128c134426f84de002c0048007050622a458387df0e4e228431a864711fe0a946fe889095a309a42de84ac84df002c0048007050622a4583829518ea22bc5a288ef04822b4439482e504de2f544504ad1852a31d445782410c8e2b4447f4dff822215ca63ac00b0012001c141870711512d160058009000e2c1c120851d0a4e21bc63a864711fe16745a24c758e661ca464d826f11ce0a9401a4b078012002c0038249160e22b460a890b050622a401580270de213042818aab0a4e23dc38188af11722a6c620873b0ada0c240878353069e08f4178803511cd305618e80070016002414188a90492228437582410e921d2c341868b0d1219f444e807d11fe168c2aa886f091a22fa583c6eb182a242c583831d0e921d2c34586890d82328c03e4b07982a242c24f86eb00aa01643938c75063a312c3a48b070d1614c42aa807c9bfb0a640a58d078b3a2f9a60ac00b0012001c14188a9049222843778057004a00a46fe88b1116e2bc451b8d070532237c11e8c1514f5341e0048007001609244508dfd116e28dc4588af10dde015c01280291bfe341c11e8c158c0217d40ce88eb113a05841c3859b177a174c2df88a50cae18d431682131829341e0048007001609244508dfd1162224457982411a0d37fe0048007001609244508dfd11622bcc1208a7b1a0e224253dc025005229ea6fec00b0012001c14188a90e0a002c00480071bef0a0c14d88a89bdf052c5f34cd1821a042c16f4c7580aa016451f8bfd0aa614c25fec54f147d2c1e37587490e961a2c344855100f92aae378802b004e002c004800709821474293886f0a7223da53dc23d034d0d7e3b98af4850b052c46c801b06be0a1452e48db8b3e16843bb45678296159c13446af9896242a2bac38714ba09a436f8aaa8763002c00480070be217fc44e84eb11210a162cf85a114090a0e14286eb04821bc40058009000e1d9414187ad0e4e1cac477863505ca121c153871b09aa23ac12488a101460b5c14b88df08d622741c3859b16c90b5e1c3858685070a143b2800b0012001c281852711de0a0c45184d5041231d444e4283850a149c4778765000e002c004851910de0ec424385030dd60e1c25288430f7a0b5c38b85750506380a16bc2850a4e23bc28186af0a660b5a357c3b10a060a1429388ef090e1d94003800b0012146443783870dd61abc47d85f91122236c2ce88a517fa242c2a182d691b712944248a2b0b7e299c31a814b0e5209bc47146af890e0e1c252884314c2166c1d28a1d0ba2150c6fb42838a86242c141874a87630a1429388ef000e002c004851910de140c3b286eb0e3613542ba88eb0dd61c6416b8543162a242a16bc487070e1294424882b15a628ac0058009000e287447d85f90be209244488019114200cc6b98297029635ac357818e850b1bac1428ab5050a236c48588f7000e002400582d71bde140c1d888ef090e29ec00c8cd111f637fc4758c0910d21f1c266839b1bfa2c1a6ffc6eb0bee33d63b3871899a323bc63ac59b1bfd0dde243837694f723bc16b86eb0ec61c642fe8dfd11d50ec614288db121623dc003800900160b5c6f785030a3a134c43788eb091a0ec453d889d16c221443e3885710d2232427183dd0dde002c004800718121cdc48186570cd622945dbc6470c5529ee24682d711b2002c0048007160e17c42fc8019112211946048a7b006621a443388651052215c54d8d73176e138c5878737179e0e141038cf4960f0b5c37586ef0016002400387190bca1d8c32b8b0700310ec6003800b001237bc28e886f091a236c4858241004a00a41d783b100f6111c227824904a2228447388bb11fe31d4567800498eb002c00480070be217e400c8cbb11210a1647b80070012002c16b8def0dd6090437886ef1c02147463a84d310de1c54475848d1c06214442c859b0b3a23ec4528cd1075e1a3c14285e69c07) (q (ReplayFast.packedGroup 6 0x1c0c45b8a3711622bcc57880571986228462f802911be009472580188053052c61286351c6e1ca2012c025005201f411e88eb033a0e9472c407d8c0229ea013c02718be002c004800704de228471e890b00fa33d44548707116222dc5798a3715c2239c1218195112206ac2d3814b02da1dec13484cf1c650656012800b0012001c01481a314f605d40b080190f6a227203ece3d12160024003800b04de2284013807d120e17f430181ab1cb901f671e890b0012001c005826f004e317c03e8e3f06120c4447385a70c0217ec00c8a9f113901f63b68c5f0e1a22bc54d88b10012001c005826f1142015c03e831b022a0a2c1a7835305ca0bc40ca88e71ae2224203ec00b000e00245798aa504de22840138c5f00fa133c477848701462b8425488e704863824134407d804e015c142828d0eda0024003800b04de228418c807d08e2163429385191c350a162998bf91c7d0836106835281bb00ac4564027850a23bc47583870016002400380dd1152317c38688b1154a121c2548057004e00a40518e46850b002c004800701ba22a462f870d115e2a6c02b828d06120c744858e49005621ba06ec0dd11d6317c02b800b0012001c72888a105ae0a1445683b115c20a34473831d01850ec60058009000e3934557889c850b0024003800b1ca222841c383bf1122052c243828510f221ec55b87fd094a140c3b38e370e550a161c3800b0012001c1d883bb1ad60064052864305090efe1c388f70012001c0058e4d1c42227400c859b0ece11941df85bf0c6a1c9c2818487074a2dc21dfc38710f229fc57d42d78012001c0058e51114223ac3b9873111de0e1c05182d710f22adc56c42d78016001c0048e5111421dcc39888ef01460e1c1dd88df1c9a22742cd85bf0c6a2fdc38d88e704861ca417282d68777052c2ba86e114b9037606e8cf5120d03764758c5f004a002c00480070052037446f81a302ea058444e83a518f9037602b80270052391c47580dd18be1c344578a9b116e20ac56988b115e2002c004800702960efc1dd8a5b0b8223ec2ce8c6111490eee0a5825b030223ac02b86350cfe23fc3b583bb11f60a3412d831106320c6c18e88e700fa1a1472a80348777015c1dd816105160c2418e890b1abb19ac39c467f800e002c00488eb0302015c630889d0cfe0a2c0b083bb98fa0eec0c5467f86220c6418d831d11ce01f42d3867f0eea3952630c8eb0cf616b42f3816118c10efe0a5800b0012001c6b585c3150e18d42cc859d11f6229433d8d5d0bce0e6c0b083c1030e115411086d681bb060462f870d1162215c5798af10016002400380191cb622b472888a10296304c1df86350c82190c01580dd01c30df42cf85c281bb001c005800910de228400d8e5f013e09a413686e3048a038407684e509ce1dfc21a80dc9cbf001c004800b11421c0446c801b0f3a1e1c4038e5f0282099272fc01b048a1dda0a0c2e505d61ca43ab8140877f002c00480070032317c38688b115e23944450814b116e2b4c62b8af311b2006c2e385c106fa0e14370826504d203a472f879d03ae063c1df86ba9cbf052c57885c10b42006c3bb4e5d95c2223272dcc5f0e1a22c45528af1070e396c6b5826f11c5396e1c3800b0012001c321826f1142052c52e86df095202941424e5982c231f272bc50316dd395623a86d29ca70c241464e4f89a21d6c38d4e498a861cea701c7530e95317e0058009000e317c4568e4911520a547288e029c930a540058009000e3944450829711be393444e87670e622abe2cd8009000e002c37c805711ee2a2426988eb074a00ac437848d0a6a133442a8a37155d317e14a8057001600240038e49120e1be472888a11c9e21fc4638e5312160a5c46f8e4d1c42227400c866118bd394e14a8e49120e1be471ec05711a938060048e011c79393e72489070012001c00582951ca2228437c87670e32393c14b88909ca3015c6614e4f8016001c0048e4d113a166c5528af1052a015c46c801b0bfe180c00c88eb070e29742df81dd0c6a190466188a1028a098425684a90a063544393879d0eca144447b4e4d804a00a4567c5f9159d392e02b8289051a058437e87b51215392614a8057004e00a414d8e4784fa238a722c4f71c8711443154e418e9e1b0c3a54219843205fa71fc057051938f610d817e9c770a8c13e4e398ebe2dda71bc2e505e22ac44734e3595ba2262719c0a311dd11a621684689c630e1c5b486df095138be17b827e9c5b119435c4e2b838a0b8a714c4390ba1380634b8e009c4f151c1d084cc9c4b166c44e4e238bf21c722b3c0a30acd15d60a585749c4317fc53d4e1f8ce21de270ec38508160f0270dc8ef000e002c004886f091238662818a74805700ac0138e178a3a385624984c09c2714e439d84e5061202f416e4e0f8146236400d8a75095203b42068e0d85d61e1c4034e098b762162577c76b15dd05060058009000e22840a0890a85af135416b88ea98eb0d6c1f24abf8dd21d1a555c31705070bc416d426f80ae009c01481db85fe09fa02cc2950339015e0ed85031c1a23dc63a88b91882002c0048007050622a412488a104a2239c137805715561d5c625831d1c1214cc2b6810f00b222443d68abf06a11eb6108823e80b3383447b8c75117231040ed8503000e002c0048aab189614cc2b6810f00b2) (ReplayFast.packedGroup 6 0x229247fc41907f9066e120819b114a23ee2ce84008337001c37586f10062237c1de86350dde00bc0cd88a111f612e41bd8b6711622bc42df8d6b0b36224444e85fb0bd523ee0038863077a27c406d819b1142193437880310d4e237c31a8241005a01d442f880f099e1c0c4558483116222dc457829b15e22bcc62b87bd11de13041ea809d01e209bc13484fb0296053443788910a6a17ec266889d074e37ac3bb86651ad21e72477c0070dd61bbc017803106f60f3c2df85eb1c49238e00386a711be0ef4431872b19fa09ce0f886f10caa322c1c882730981237e00383bd0482218c39087250a3a14bc6b0886f114a167424688df080222a246fc007077a1c844318725168e006428e86eb11be228c437848d0a5e3584452824109a61c5c3018891197615d445048df800e0ef443187210e4a2d1c00c85271156147443785030c6a123429a800708ca1bac377802f006215a4434886b0f8e315c5b088df0d610ef600383bd1152238c00c88ef0a4e22ac38188b9188222bc54d851d10de218c64281cf0a06217c407853519a615b42b4811119ca0944625888d0b9e229a1dec8ef10c614b40038767077923be39388ef0e5d0b3e0f282ce91ef03f4139c273015923be0038335067e2462475c0f301a9239e56f873a91c7001c4318ac891bf227432b85ee8d57149c5d84575800e00bc35587670eae1db445488a70aea22aa42dc1e303911abe00386ae8d57216c35582ff0fbe1ca40cd81eb11b3109432a485b85fe1cac003885b05fe01c414f8355049209ec08c8527015d216e17f8bbb10130bfc07d872a8f0b03ec08c46ab853e218c3b582ff0d5608f411d8729000e2c8449080ff0e551aae003876b05fe192c1aa467f885e279a0cdc00710c627c4183867f000e092435588a910c627c418380ff04f60a5438680070492218c4f883070c9a193c3238031005a01d44588aa50f0a140c2978b37142a03fc4568397090621bc13d827f091205640cd84a507aa0e1c4514785800e218c4f883070cff19fc395477b8b5a1bfc2f7467f8eae19fa398c5ad0df617ba357c6570cc2245444e46ab800e00bc537467f800e229c017867f14de22a233fc00710c60eec455802f0aeb1c0c4578a9b053e1ffc14443bb800e0eea263c53d0ad112863aa872688e30e241c18a02877f1474249872f193a13021ddc76d1a090b5e0a4814314090ae6152831119190a16003802f0482090c44686fd16fd09be0a2824504d1015e18e8055854a0a22015c4d50411009e56d84a8804b028c137401b8bfe1c7a005c7730e61001e0128007053e238a004c68d0e91001e0058009000e0a14456801b029a009c47d86ff004a317c0058009000e0a9c15288a911221c3445888b715e62b4c6ab888d0622015c02a800700560bc415a80d702060a4c0b081870442089c6e983508283150c5e740298bea2bda00dc007001600240128c5f054e0a94454889102961c3445888af15e22a9457988571536006c1328ab10dc21b8c44685c10c6a0bc4014401b98be002c0048007004a0a9c45482a511221c3445b8ad311622bcc578814b050a22b401388fb0dfe015c46c801b05ae09a404f8141090a1b7c2e085c3081e0d7450587a10fd6205c1c5803319be062c0fc822b18262884452414198be002c0048007004a0a9c45482a511221c344578a9b1162215c578825b057218d442c82e5003616842cf8785101205041d8c76b0e510ae6003800b001200ac437814b11b2006c6b585c10b42167c3c2877f10121e84175840d0806139c27182b90a66392435742d785ca317c0058009000e009415388a9054a224438688af153622c442b8af3154a2bc40a586e10dc6090c2e0888d0c6a00a6004800b000e015c014872910de1cbc3ab876d0a06242c70988f6850b009462f800b0012001c05182a7054a22a4448814b0e1a22c45788aa515e609a413686e10dc6090c2e081df1c1d09be1c38ab3077506560fd89e682db0e94095c48d0a6a133206ec3a5070e04aa03ec243154100a601588ef014609a413686e30486383a013c00b0012001c01282a71152166c14f88a118be0a944488def02961c0c45888af0f7a22dc51b8ad3004e242c03e802910dd01f603e8555189501f618e86fd0016002400388910b36015c14981611c02174c0c387490d561d7c4814029863a1bf42468d8100520c7437e85330a6a1d2c3b088f68053172402b88d90012006c2668deb052607d40bf4027801600240038025054e22a438188af0f7a2a6c458829f1142236400d80290e761cdc103802710de12346c08deb0999009e0058009000e009415388a90e0622bc54d829f054a317c45884a115e222dc51b8af3004d00a60058009000e009415388a90e0622bc54d88b7146e22c45798af1053e317c15285470a8621bc013c00b0012001c454859b114222446f7814b11b2009c03e80290ba61ce40b3818480531984014407d8016002400381df04da028c06e402991b219dc4f3885b0cd6052c543840f0c89009e399800b0012001c45488911142236400d8363170e355c6a78738804b015c0058009000e009c37e86f90dfe330c48588a9113a2284381859b115e2a6c01283090622239c12184c70e7500960128dd30016001c00480270dfe227437c88a90e0622dc51b8e4a804b002c0038009004e1bfc44e86f91152)))) (q (q (ReplayFast.packedGroup 6 0x16b42d7894b0bc20e4c4ee84b90e6e2f3c49d8657129e30745b440b5830e24dc3e7894709be1c1c4578a9b0f7a22dc4158ad311622a9403785e113ba02d449d87370cae31741d7849506ce12e205ac07f11ae121c1c384cd094a12a41cd839d01d602d41e386ff081617ac0b0817512560b5c0c54c1d8c6a1b5a2f6c6e70bd92fe614c8c1c96a71bfc37941878f9e251c5a98703115e1ef454d88b715a622c457885fb12560a744a385f3129e17ec49585e113ba0edc047808900a61bfc5fc83d306f635e46b58397099a0d5c4a38bcf129616b403f88d70e6e1cec32b86670bde05840c34bf98dfe178c1d6883b17f20a4a6bcc5f3129e2f3c4a585fb12560dec1c683c90e6e1bfc2d6807f11ae195c33486670bde279c0bd8da710c6170c0a5891f125d35ae03f88d70dbe123c39b85c30cd2199c0a189e896a71f3c2f089dd128e023c046808900fe235c1ec83db07360d9c1bd84df0e0e22c44578af115361ef426686df091e1cdc39d86570612081c37f883b052605d449585bf0b8618d40a186d7170a253c33389e693bb023c04585330a7a163c4a147cf8bc227744a1853d0f9e27763b6809a8f9f1c0c45787bd11622a94399806b00de250c2ae8b531ad635e43e7870311622bc42cd806d00d601bc2df85c30c6a048453c805100a61cbc5a489dd05ee357a090c703115e1ef454d88b10b3601fc46b848d1c92184c42c84cd040e04846f54b5380da01ac03780531276121c2668b5306f60e5c5a584a506d6141427b8a789af312f46b5c703115e1ef454d807f00da01ac46b806f092e124c24a8b7f10c629e408d8e490c26081c6f54d618b861b8413447d380d21f4c0b54d4f8e0a31f445b83a5146e24dc3da8601129d34de11e86d49a4f0c0c4394d198df217fc566482385ee092c16d40098df600223c4c6370c29061e1d5881f10462e143c4814303f6061a682c28f04320a3267ec015015d0bd60e3863084fb09f413c80fd19f90bce17982f500c133f60f88060887714f439b84cd08760eaa2d5c1fb0b55040637582dd05c604040f280608cf329843de86788f8b00dc1ea47a38c6e2da2248c4250202018221bc4910efd030642b84e3080a1cec21b80df040e1e8c3d589e70f8a1dfc6d380c1048e21624fbc5390e0622bc45c861310fa2a6c6208389070e1cec4058569040e27da67ccce90a56288448582f90e5133a6395872705f6242a672c48913c9334e43983070e55330e190874a993b1d5c34c8df8992b1d742354c8d8ed608f436e4c87804600842e34c858e0a28f45cb4c83892637c45a44bc38de21ba4147470f82c217e44a38603126e17fc4a787150e1e2f0c388870f16ed2f0e31a859b0cae2f0c2e94c7b84fa025450a4bc390fe220457888990b7e0e1c49d8e4f17853186046808903421c540ce45818eaa160262fc35919052dfe036806b00de121424984cd14bf14d453c4007800e297a5acc0071bc92d1e0038de69673001c6f44b37800e3582594c00719f9120600384809643001c6434b1d800e33e257dc00716392b6e0038d7895b3001c6934ac9800e3462560c00719d101ce00380729567001c669490f800e243a038c00700e12466003891880eb001c03a402f800e00ba018c0070061245600389148c97001c3254aa1800e3212510c007166d22f600388bc8c93001c3244a15800e31ea509c007168d27c60038b389217001c59048f7800e2b22477c0071581238e0038b2891bf001c50a4061800e0182439c00713e11b2e0038a12877b22c4552806d00d601bc5b785030b020ef453c4581811e022c439457d8fa212a21dec0a3091a2d643848a75116214345528af30952364c03f88d708e209b21a3c10101ea0b7a139c0ad0981088e6f98bd88337001c3788031005a218c1de863511be242c139819b09a622a411180190e0622c457888ef09820f5452586cb0e55088e003803104e6242c0cd84d311520ef431a802d11c61c0c4588af111de0f5420f85808337237c47b872b1442001c46f88f70e561bc41de8aaf098200bc01886eb0dde09cc2f5889d0c6a00b438188b115e2296c09f819b01562284612889103420d1c0d1419b800e00bc01886eb0dde09cc2f5889d1216237c47b872b0e0622dc62b88a3077a18d44318b2113e20064452819b0cb215f411186b091ef1bc446f8ab3077909ce48588df077a1bc413984d30e222abc47b872a84e7001c48588df077a1bc44318aa10e562b641e784c1149603f44f8827295b3237c550872b077a1bc4559caaf11ef23dc2604aaf88460e4a550c007121622a41de86c50032066c2be875719292a1e12480ac9217001c46f83bd0de2218c25c837b08460e4c4858b2113e2006413988a50e561d9c4548ae3172d29ee45b87029217001c1de86f111be12e4211839306f612f431a8031005a02ac07e88a10e5616041ec890b145622dc3818a218ece22a2485c5bf1ad6166c44885fb1139160600383bd00ea1b2c00c84830eca16040cd88a8920f196469b48ab8ece1caa111c4651155066e00386f111be0ef431a807510c6066c246886f09f613dc20c83fd13e203c426084bd07262b8c477419b800e1bc446f83bd10c6066c38188b1044627c43268393098212e437586f10e0622bc54d870111be1bbc07e80f10e56137427d875510de229c35789038a861cda111c2410446) (q (ReplayFast.packedGroup 6 0x2c44a985c90dde1b9c0368161026e05fc0cb8d4f16ea0a3202cc0b112a6178437786ed0dce1664047808900da01ac0378053077e0dec1b68c1d024212f404e80590b6a218c0548dcf05361c144588af115e616fc2e1863502961cbc49582e504ce090c499813107b202d44ab83270b6f0a4c0cb828c826301bc036806b0dda178409084bd077e0db402c85b510c602a46e785990162254c2d6894706f60a6c38288b115e2170c0a5892b00a205740298c1d011a02241cd83c918fa05840d04059929604841df836d06f602c44a985e10b3202d44ab8627123a16dc098813700b22e6431a879080b302c44a9808d0112253c30380591909247631380b112a6014c1df8c1d06f61c0c2f988b1129e2bc45cb46278162254c09080b512ae014c1df8c1d06f6313453b84df190a253a090c3bf06f602c44a9859902421754311c703147a170a090c0b112a6014c1df8c1d099e250c1e7837b0bc21bb42cc808f011a01b4035806f0b5a251c38188b1115e2bc454d85bf0b8618d431189570aba14f46b58121129e29e431386d68c4717840588953077e0dec2cc870311622bc454685be877f1784376808f011201bc26084b904ea16b42d98623077e0ed41ea43bf877e17843768aff09710efe035806d00de0efc53c80b112a61bb42f084b9098209d42d689470e0622bc3de88b7146e1bbc3738599099e24dc1d2848d0bae13340b0854316ea0a4a311c5e10dda130425c82750b5a02c431184cf0c0a191c5d8462380d601b403783bf14f2178437684c1097209d42da85b310c602a46e780b112a60a6c04e85ad128e1c0c4588af304de22bc3de88b7146e01fc46b89430c46123429a84cd1bd624745e68c070cee255a48ec0b112a61c0c4578a9b129e35ac5ab4623923a0efe2f086ed098212e413a85b50b66218c058895300de01b403580a91b9e0a6c38188b115e6024427f8623077e1cbc1218c9785e224ca633cc97152930f63818952981f034c1704c078b3201fc46b85d10ba60e9453883a7126e180465f892a97031bbc37382a50519183e271860f0e6d2dce26e84b895ff02c426e479195c616fa3b7c7670e4d187629984f714bd037657f86b081631e4416886ef0dce166402980b1129e303c4a380dd09a613446e98937128609d41d285b50ede187438a85ff1a091dbe037806d00d6037402982d10f22374c13a85b50b66218c0548dcf0122303c4a384d3126e0e942688943183a1bb43118b8109fe21c453c87bd02551876047808d0dae195c33e85d118c2255a06ecc0f0162253c047808900a624ec6bc80dd126e17f460340dd8162253c30e85ff12561e443888387181e251c2cc808f011a1dbc36c86350b7e21e453f80dc8edf02c44a7861d0f221c4416886bd0e4d187660789470162253c3c88599011e02345b98487074a30f432b867d0c3a313c4ab86dd0a7a1dbc4a14c3d811e023432386d6981f02c44a787910b5a17c46334c07980e0dcc1ea46278c4e13da058c0b10f1b29a449740b18f2216640588c0f0b5a1e32607c94b0baa30f23c6c9470162014c2d9878d126e30741d28b8105a21c9c3b287511286255c6078b1b18c314f46314b81928e0e942da805104b605743c882d10dde1bb4373859900da01ac03786350c4616fc6128387125624ec63084c102c2357c2eb8b8105520a3427f8a370e1e0c2453c88cb1c92255a3c6c9470f220b442698c070c061c444958d0d184902c63c882d100fe235c029887910f62adc3fe80b11ba624ec6ee893709aa250c2438b6f01461444254878d0b5a16cc60386030e2211c4495872b052e0b941364ddd80a60b443c880b11ba624ec1c38879156e2e0a6e9c6ed09a6307426040b190f229fc4388a6104b61e442cc8051009e09d42d685b5128e05746e98937016213444a183a508ca175c1e281610066318449540b1809e096c0584dd389a602c26bcc36d072d35ae60787368f231d9c3c84c3981a613fa57fc89911022a523c8c6e70e360a5438b82d10dda01b4035805100de014c57f872b0e4e0b9431a86550b660a8c6e78791127612e425e8ddf0726027443d86030ffa1f6c495479180de01b403586e70e2e1c6c57f894f05a21c9c31a8c3912ae303c02880530caa16b41518dcf128e16cc04d89430b32023c044849f072e317449b860307a624ac1cd8c250f222c6a62ec465070e1ac46ee85be95ff1b9c38b82d10dda014c2fe8937183a12e449d838715fd306e54d8b7a95ff30e44ab8aff128e1b9c38b85fd126e0b443938c1b0c6a2e361d28b8c983b0db41c949dd89a2135449d8937090e0e944ee4bf9890e31424eec387099a16fc57888508f9f0db455744c98cae2dda218c2431859102e18882da830f2a6c57440b598ba132424786e30dbe12143e78947016a1c0c4578a9b0bc227740c388b115e224dc55288b71056307449d873b0e6e081c579806d00d601bc2058dcf1ad610c433383c1129e0dec2fa84bb125602745fc4d6b80fe235c4f38b85028a170c14d837b04de027425d4c5d8e0622bc54d85e113ba061c45889370f7a1cec39b820700fe01b403588d700de389c26687ab073a102c6e78d810efd102e3e789470e0622bc54d85e113ba102a60ec387170624bc205c6ff0e760b5e1848ac2816b061c49b87cf128e023c046805309be1c1c45888af15e22a6c05a85990dda) (ReplayFast.packedGroup 6 0x2542cd878d0de512c617f85e10e5d10c609f8a26816b0bfc2f0872f016a01644a1826312a60bfc168849f0bc21ccc01a805100a60dcc4a786550e0622c445b88af15e2315c51b8a9b09f2157c4a387d5123e10c4258886302a604b42ad891b19ce2d8a3eac0591286098c4a9849f0e0622c457888b718ae28dc3c6855f8b36198452d8b1b0ba61acc3588d6906b207e40ea8183045211941c588190fdd13e613189530bc20dcc38188b115e201440298655016a0bfc16885bf0b8e166c09f89470dfe12c601a891f0862218c5d3855b096209fa218c249124902d613180b512a50b462f08bac84c71f54131893b05a2013c02984310dee13e4468855f0ece2bfa2afc4c3097a12541c944f994d21d9c21887331662157c047808d0be219ec36d44318faa098c49d82d10e6600d402989470b361d9c5448b310df210c400a84970726130404986f28863251c02c89430a7a24dc1d2806d00d601bc02984f91b9e10c42428493092a2dfc627886307f61f9c32b87c914a62df227cc0591286023404582ad06a60c2458788c914de2204610443180d6251c02c89430a7a24dc1d286f90e6601bc2ae82d1011a022c036804f00a6373c05684c107260da41538ae106a6035421884f9109e123453c4aff95ea02b2468c015092e234248ec01501591f56131893b0947134c54442638faa251c37b8767094617c413144a38faa251c3b3846b00de01b40358a691b9e1ccc046808b09451f5615387d5129e1ccc02c894300de01b40358a691b9e1d9c48e859b05a20234045835505e224cc5e381ab0c0624dc6868c5c8fab01bc036806b14d2373c3b3859b011a022c153835306aa10c41728bc71a3217f449587d5126d29de3818c1b115d297e2cd85d2945f09246b2443d887a05624eec6430f392476330894f0ec631a20d3c1a7034a04b40ae48cf8c8e1c9a3c7cb6b09bd1e3637f89468e8b12342a18b608c4f2ebc13345d986121ce22ebc48710f9161e1468d150511160637e8b148abf01bc036806b1b9e1ccc046808b1666128e15381ab185a0d4a21ec12d14dd0efe1528b3c877b10f46d542878f7a2a6c46741dd893628ba090c42f087a1ac202cc76d00b102c65a28c0c81370fe427b40598162254c1438c6d0e562e3c0588953011e022c636859302421cac172895700b218d4299809b07d2077449d84cf126e1c244588af115e637043de8abb153601fc46b85d5028a191c5c2894f030e1cdc33489e683bb02c44a987090242255c047808b18da164c299809b0e560b9402c863511622bc41de838716d2171c0ee85d50c8e253a1dec8b9157a22c45798aa5090e01fc46b80a316de12a4136826f070611c40a58b8501ce1e5c00e80ba83bb2a6c03f88d70e6e19a46b341218162254c02c863501360484143870911622bc40988be2824302c44a9894700d601b40378c6d0b0229e4246808f0116164c299809b0242133c49b82870f1e2d82090c93b128e166c058895300d601b40378c6d0b0229e4246808f0116164c02c86350a66026c01a808909b60a1c38488b1115e0ef457887bd125e16fc52d84cd06f604fc2ea839b179a1bf412483d50c0e1bcc1508c7a8163016431a808f011631b42c985330136134426a81210b02077405889dd128d02c649b83bf0dea24ec2438635006a0e1c2df887901622adc599824909521bcc04e849d12190efe49d8487126e18d4036806b00de373c05185c483bb16742cd894b128e04c618e80088243026c268893b09aa24dc02c8635011e022c6368593011a0224035806f0abe2fb41728387024207742df85c70b3604c409f8947125617e40d341dd890e21e455b84a901461e32098c2e500da01ac03786e114d2373c14b858682430a5405885bf0dc2161c5e240b1890e21e455b8c05095101666368726806b016449d8121128e16b44a581dd077e128c49b8387006a026c3b48755129e21344ab403580b224ec2518937070e02c44a985e10b3204c44a780350e1a22c457885bf0c6a1dac39340358262253c14a8121128e16c42f0808d01160144508876b06e60d4c0ae8311177e00d449941318162254c02c893b094624dc1c383bf0242251c2d6894b0b3218dc5b48a2b116e1c3442682950261128e0ee8121128e014c02c8d79011e02241ed85d907a50efe0ee805300de04844a385ad0b5e0ff42f086ed011e022c036806b0a66163c27b8a5f128507760ee8121128e16b42ea80b112a616645138121128e16b44a585e10c6a18dc5d8894e840b0e1c31141dd80b202c426c419785362f540518b2c824302c44a980591276166403f88d7090e1c0c45888b7115e2bc4552882b146e1ef453e8121126e29745b48387074a07745c984a90ba2175c70e80eb040a2832090c06f0b92065c02c80531af2023c04483d502420f4a1b9c76b0fbd065e1b983b4824302c44a98703116e28dc2e486ef0dce048414a828f051a058409b82190c02253c3da81318e8a255a090c5e1024204c431a872f171e178431a872f05ca02c44a9870311622bcc0cb8ab1192d065e058895300b224ec38188b1154a121c2de8c8e826302c44a9870311622bcc5528af10b921bbc37385990b7e296c14985d5027e02c42f08131125e065c303864704471c9c19a872e832f023404482a1033904c602c893b00fe235c1118471094603b421882668243))) (q (ReplayFast.packedGroup 6 0x16fc1bd8275090a124c53c85590a6a2afc32b8c50811317840458957179a20643a987270c6a251c2cd808f011201bc52d85bf0baa0dec1da83d2816b178401a894f0116255c02789470b362f340478089026224dc05a8a5b0b7e17541bd83db0c0224ac6128051125d02d604580b512ad04c649d8035129e022c4ab804f128e166c5b480b58c6a2e62046c6630f521aea01ac08b12ae178401a89530ea21c9c05a8635009e251c045895700da01ac0378dcf184a296c495813f05521bd404680890e321c6c387819c816b022c4ab85e10ea21c9c353808b12ae1bd4027824905460dd438c8a6f0e1e182468284d300ff004c26f40358116255c508808b12ae178401a80518eae1f7a01ac08b12ae1784546806f00da01ac6e780510cae00d402789470e0622c4579859b0b7e0dec04589570bc21d5c39582e505e20c74499874904861ba43134051806a127c02c8943009e251c38188b7146e315c2cd88d714be17446b480510b7e1ac43ea835908ca014e389838a80a3022c4ab85e1151900d601a86570116255c2f08a8d009e251c02c8703116e28dc2cd85d1073624ec380808f01122da42df8131126d00d649d8059009e251c380859b011e0224029807f125e02d413187010bc21a9c0278035011e022403680510c6a18dc397894b05ee18b431581c91696004c126812f07aa28541508606816b01644a1804f128e1c0c45b882b0e021784353859b006a0234044806d00a224dc30287a316d229742328387129618d409f8d730c5a1cbc49582f7184e068203fc93b00b2250c02789470e0622c45798aa50b3601fc46b80a304de02d449b8b69070e36343208643175502d602c804f128e014c380859b011e022405a82638b7e04c61bd87c0816b01643808035011e022431a8637129618ac5a587c080a724ec0278703115e1ef42f08487073601644a1806d00d601bc1da84cd06e20dbc30e404f826224dc02782d112a6098c2fd85f312560a7438388b115e202d4258808b12ae1bec02987f8896304c449b82630bc612c23fcc059011e02243e0c4d907a51e36009813509bf04b450a436b994a1292029c94f00a60dec1cb8b4b172e0dac60b894a816b177c2ee80b484c70b444a9804f026224dc04589570df6023c04484df0f1a1a0c346894f12961c1c4588af10f82098c5cb478d80b200d4047808900a617941d684d9072e0f6a027c131126e178404589570df601b4035806f0ff2254c027894b09621e340bd81751256207c6e78a93029616740458957011e023460985c1129e18d434185f30dad207e01a8819123e218a40cc495071a09d2027c08b12ae04c449b85e10df6013c40c8015092a0e344928a870981206604589570d1a04c449b803500de014c41d8a230926125c1fd88630c6604cc25847f9826224dc04589570df617dc26987510e2d09d625c8275098104c609884f985a2254a098c059128613e44a784650116255c37d8a110eae1c3445b8c570262132435841318116255c3ab8637026113e627c808b0ebe255a27cc08b12ae2e6c4a986830df600d4047808d0db617d4495829d09f217bc549808d011e022c4ab86830db617d449586d90c6a01640bd87f90b8216fc5b4814b06f624ec49782491032124c24b849515662afa3fcc08b12ae1674098c131129513e6019829d09f20e6c3fc83c310562a023fcc39b070e1fe449d48198bc2022c4ab881909711fe604589570df600d438488b7115e2b4c3de818b0ff2052c5f94819944617523fcc05916fe250a3eac5a1023a170227cc08b12ae30ec27c893702c2178404589570df601644a1803500da01ac027806f0f1a1f5440f86f10482092441d825104aa373c49980ad0ace206449d87f9097a13045158c4906ce17ba40fc08b12ae0c740b086fb052520660a5808b12ae2ac417287570e551f560b0808d0112014449587d50492094c0ae8b908fab24ac0b0808b12ae1bec3c7c31d167d1e3614a829d053624ac497831d04922cf227cc16109630b444a9878f0116255c16889530df61c1c4588af1016a0eb441d831d052502d601a808b12ae02d44a786fb011e02242f7868d12961f046118b9685a3022c425426386f60f6a061c59d0c6e289a05ac6fb0d062be2045c4b111622bcc037806d00d602d46e7826312a60a6c045892b0296030c36f86e31bde099417282d0818713e42f0826312a601bc036806b016a373c02c89430e66022c06189331256052c14d84b1115e1ef454d88b115e62bc446b82f10f1a09a4606809d12760b443978def1ada130c2cf8da7103e13741db843a8f1b098c4a9806f00da01ac05a8dcf00b21ccc04580c312660bc4495829b0dc20b446f744f980de01b403580b51b9e0164399808b018624cc49584b111622bc461286350bc20386178872e811712c44578a9b01c20a94046808b09f21cec39b83090cc20d4c3b5894e89f3016429e894281c3251c25888af153613e43c680b511622bc4046808900fe014446b82a516862efc2fd85f5027e057449b894f01c2046c2e789e88f1b01644a1808d011214fc5958737128e199c5a185f5129d13e627c89328abf203418644f985e213e22adc45d0cce378227cc08d01160a94188834a8963098c61e40b5811a022c17f8c4704c6254c05a82ff0bc200d40278249096218d43ef8337174609ec09f80af144e) (q (ReplayFast.packedGroup 6 0x1cba6f4cc6f172b2b8c39d88c910ea2a8c38189d3172a275a571c9db15c6379e4ea8b9713b1359e0488d669bcb126424d80729bbf01ec2ae43cd879a106c1cc4ddd87920d9c1ca4dd3875e17826e2c1c10279370e194832b001d370639d873919b219846734db7843a08543164dab8eea1b626b6c10d021213f26b5c32f065a003a0aac2531a4e02ac0aa80609acf03c406a4d4f92f225dc4c0897d12ae353a5c4c9cf1712268a6b2c3cf0979353e4bc897b152a25c2013c0270e05352e24389ac9a5323bc3974d279672345e14f82789a2b121c4c24cf991921cea674c7031399339e29e89be99b3276429e89c299af16c45274cd593960e944cf42bb85762f22669c53d138932ae4e8896913ae37f44be4c338cb630ca4a1c59d0c452276609895e85f70bec03046af8d5e198432d84b111390bce1798942994b18dc2ce8da487830e9424383c114fe1f2254bca5f152e1c1204dc499013519be0b3866f0ba530fe0078c3e9033168c40c4235846a0c641a94c97860a194c3944c8f849638ba63ec4931906310c27f4c71898202746e340bf817e2812636c213052531a60b8829298c70cb4197801098ab17ec1d689e2989b05d41528aa8989323bc3964c4781ee046261fc00d0022229a022c31b06e201123e5c7cb0f412cf612482a1167930f612482a1182930ee1ab83e6985b140c5d64469878611a41e34c2780b605622e6c29d00661732611c1e9047d30864c289a90572257a1a3c487109d082e212876704160d4407d806103ce0b7c16d88830206096428c80d6841710940f5806101ea0d1c16e820b04ae08fc32381ca983b0ac41a6834f047203ec030413b8c5e18ac09d81c8983719cc70f4c198bea323260bc3210e9130560ba8aa88d9f1b3c36281f2980b301427d4c0789262d24602c4f7019a0fc40304bf385f232aa38ec60309a60aa438e4be3978605bc0174bbf94262efc5f14bef89a617f461f4be38e521c9c2968b38965f14141c38b2f17dd2f5637f832d1295236617f86eb04f21ca43ef81ef11b12f4e3358c6317792f363b38b28978f054c13c4bc58e561c9c5dfc65116712ec62f38d290bd52eae31a8bc0974f00dc1e941c38386003a5d1c5a313c92e6e34c874897230b8408480d6971f1cbc5bfc2fb16fb0be40304b7587be28325abc76916ad2dbe2a18c5096d7035c030810905f206ec16d4035806a349a248c0350921040601a810084fb00d413e4b59806a334a5abc03519f12d1e01a8ce8877700d41dd4007806a001a5a2c03516b12d0e01a8b46967300d459c4b37806a2cda594c0351651120601a8480964300d45904b3f806a315258ec03516392bee01a8afa95b300d456c4ac9806a2b22560c0351581003e01a800e801b00d40064011806a0042510c035144122f601a88bc949700d45254a13806a284a4f8c03513e1242e01a890a91ef00d447b4a4d806a2932477c03511dd238e01a88e291bf00d446f4037806a00da01cc0350071018601a806090e700d443946cb806a1b2a599c48713c92cc60a68a5b03be0992596c03506d60034008800f006217a258bc6470c5d147e01a851f0a36018258ac1ed02b92c0e01a80111b852bfe01a85530aaa31c257cc74904360a4a550c03515412ba63c18e4885e700d41794adb83e207bc14047c5806a17dc3e24abf806a21cc3164ab3806a00446e24aa98dfe0a3a549c73d1806297a546c51b09fd2a1e318862b042e0722540c035001e0034008888c94d318ac31785b5042a0722529c0350a42148c59c8b36944700d46698726942300d43b38b1c93ef1bdc7114957946e232c58b49538dea306200dc2b10ee2006a4a7c44706de0fea1fac01707ea072a4a5c6990e9d251e3098505091219844fb4943819a0b8249dc48910b124de30086dc926716744f2492f86420c7c6e746d584760d5223fc0350daa1b4c11d847b144223bc3964441888211fa324c0350b06045c32486d8925719ac5bd492590b2231c39f491f825a38140af491b854e0a2a46bc387171923460fc8dea9177121c4b948638296256a42dc50109ee03d406a484b870e2aa241dc59b0b7d207e09f81610442067a40ccaeb18551fe655b8b6c8f830cb43e047cd8d261d1a3e0c6950e911ea624383a5070e11943e68b608f47087434f478982962ab210dc21b06d700d41b5436384b60d8a0d5c1810355159e14b85668d3b1ccc3c4400584b600122f6c63f1bd917a62f685e88d371a6c03d869c86c706041b141ab8e6606aa238c02108e11e2612d81aa800b1ccc0024731853237ba389c8f91a951c3e2ce878886cb0d9468b467f88a2335a313c5a317a51876043867e8bc316c466c42f58b6a0bd22eac6f51c9d1696346873089f30a9460a44df86b636da167c213184d04e609c82ce825f04bc42d44b18b5a33521edc035001e0034008889c87ab00d40068011001e24521bac96b02ea27321b8c03516050dae0078ada85a30bc439542758b4a0e9c2e842638a7a0e941e086791049068617f83b081bb119432c80dc8263092450a80131a0902d629f8ae8811f14fc595408b855609e2044c6f90e3901be1b788ba80db04bc0ac406b813a0a0202ccaa515e20daa027caf115e6370201ac035145622dc38184f8806b02d401a894f009e251c2cd808b12ae01644a1806d00d601bc2f08bcd0ea61c9c31a8089126e) (ReplayFast.packedGroup 6 0x2e562fb8398950f2dfc16f412f825e29063b38afa8f972b7c733412f828e3824471812f0a060dec730436d85f22902097cdeb06da005c0a384ed0842281c3e58e8f199600442aa8e091cde2a1c09781e51cee1dbc1cc85fb172939de49387289cdf06fc46f4e098a3a051a6f5ce6f028d28be37c8a2e999715242a6801086d308dc1a840ef81de332a0a3ce0906d2126400a80e109fe051c6f54b9b8df62e6a5bec9730296257a163c9d313ae18dc163438f8e5e0e3c5be4e738c1605ce37d81729cab1b3c72a82da858f274c4eb82c7198d39b62438b609c4b06dc71281f2846312640a382311d1e0042459c25711650b4e16986309cd3121c6984e679cc61cda732c68b0ebe39b2722c2590de537162d68e5c97e316c45f84b8b979e196c5c5417984ae16c46e28179001d390e45488a1112239944524e258326087a70fc01918ce2292704c0e1038537166e2800e8edf18ac74786a28387070c737876e998b13dc27f8147198a332c2ae80131d1a02626fcc17d0515379670f89b09bbf124c73d8c7d1886349e03c8d66985f3a3c1188c2e92a70a9c4a945798de213fc0a38578972b140c1bd8d2708422e526eeccdd0b0135f627e80d5093613da6b2c36b051105de24d817699d3263c34e897c9967263434e897a98db169c4c44919905635ca48bccd313b5245624389b08207153427e81030b2508c61fb8e44837306e411881f28f970fdc72142cb8a7a2622045c249011505de37886e905260dac0bb802e83b31ae40ec86b0836b0b2c1648201036916de152891881df03cc077458f93522d844ca43cf8de2336c6f243c98146009a1cacd091281070e73783c90dda1ba4378849309361c9c3978b4b038601c41ca8631026631fa0a7c7cb029d0e5673783c90936124c1e68b4b072e01741ca83cf0386163c03886e911c60dec2db8727122a1cba2dbc07700f2088c2aa874f10a61a7a0e1c3c909260e5c02f805d1696126c3768e6f0b6e18ac31881c3150d16de73787270eda0f24737849b0e4e1cbc471837b0b6e245619f8be31af916de1e48493169639bc24d839700ba035427e87271bba1bc437486ed11c6088c2a98743122a16dc303491587aa178448a43c99cde0f2403c814718860fc469443c9922e0eec48b8e6f11c6088c1e4860518da0e446944c6d9cde0e5c5a5805d00be13dc27f857901aa377c00985531c4a2a1c34a86e718d90f2648b8e6f11c6088c6598e831d0e182c6b283c91d0a157248bce6f122e2b8e3b68726922f39bc739853311c6088c1bd89170c0a181c1e78e77072e2d2c02e84ff1bf231bc57180551cc61cdc0b088c911022a8c2e98ce89bf303547338726922f39bc4718223122e1cbc7348c7d01e60f3c2bc83bf0c15245e48b8e6f11c60dec1ca85fb1afb1cbc57182ff1c11245e7378e730aa6310c27f8e7b122e37e46be49178df6327448b458f8a9a163a0e1c0d50386114427e4e8f8c56085c3184ddf94ae0e5c5a5805d00be13fc0a38ccb002633146ef4e8d8c5e01ec0e44a778cc229da745c54102d53a2603b86a29d0f17ec65985ad1d0610541c98e710c562a3402e8691021639aa742ce85061f1bec1874e858b5a32cc00485550e86169437d862d04260f52741c5ad1966295c1cb8b4b00be18c40a381c3150d163e27e858f020603520b9c69902e617ba740c15704f139fe2438da49cd339a463e8e75097939f62258c429c13169c7044ddf8c5e377c0e44e7b89ee39d427f4e798cfa38e637e8e3898db2d2c7128c6d0c5d39de63e8d7d1ceb042c6b34e7389ee39a45a54e71882a0e4c21084f682ef1bc43748177052539be28e8a569cdb08dc36c4e6b801a0352734c4f71aca01e46214e678e820262732c14b1285398e73186610cb62722731c9cb0cd6274272ac24b1ca9398671e8e61135a2e5c4d54e619c7a175c4e98b9713ad397e1948553002139761288b529cb706fc3184e5988a6004272ac25702b5088e18882229ca3028c256426388ca098a727c5a7150139362818e4c849f09e4140824f015d38be24c801507f238ba726cb951a4d392e15181309c6f26bc4c889d3139a25fc2438b930b46090c2c84d279c4233b62d389851a2a21f25cac2491a4d1f464c289b10d3a25ca33fc7d11725088e5ca82231c6e13b4676810d0a3a108452b8d79002e19fc0084e378446147471b4b95844614745ca4e3f82ea17ba719c5990bde31ba717ce2f0a012e56111842106f62d2c1e68a570732005424c83cf1c5e14045448e33021a14cc291851911be005471f801108a223bc7238b9504920a7c057827a9c8f08ec6f64e3f821a14646ef4e3d90f228ac55b88b70e062e4c4d74e379696295c00a8e2f09321402719c55318c538be07a810901a9359624984f709f610546b38d649be31dcc6f84a3b932626043828243147538965a58917002213fc1cb86ed00be2a1a676c21d19da29a2711c00d089230e624d8c389b5b36b44c04e219322276c34e897e9c3f27544d189d9139e0e9424385a30cb2313a70ec5a71325386e335873e9c1f218c4b74e09931a26244c7853d1099380626e84bc9bfb0f241b383ae9bf30f3c26e4df3931a2644642898e9bd3003400c4b9586122e542fd8de8994b09245894b9586122e542d386df0dc22634652898e922f00440068917072d37c619985969bdb1dac36c4deb91d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdfe45b8a370f6a315c4588af1146a22bc54d8af3154a27044d5829b09e2028c1378e631006244c36780b50ac6080c0ec837e8f97398c14d8cd918d5157e731855f135910e64be897b0c6e289c381813f116222dc5ca8887146e1bb43788499093629443da88a10352291a140c8e308da31bc0538605076e181c281851d0a42237c28c87cb1cc606041408caf087213c44d389391356261414d8637048632145d18a9f1bc2156c1ae8dd1081235e221cc92d0e0622c445b88af146e2a6c58d84390f690a067318b7f05020d142af84f196ce22dc4578a37153613c458d455f929a24044e8829b16ce22dc6358a370abd13c653a84c512250a064be897b0e06030c458813f110e08e4140446d825e029c4718605076e181c0c084f112f20a6c38288b111722a945798abd0f2e2e3c694805d00be0fc42364b8f95e62a9423b822f13522e0c2438b8f1316090c67885bb18191e5e14d88f9128a140c28e88df0a3226a40e789bf014629d413784ad1b3a35441c487970f3a007408880ba89e304bc471860509e2307c02e805f07e211dc236cc1108da1dbc37386ed01c2331260fc4f11a5110e621c8c1e995f2534480897d138626b44c78b670536028c12188b113ca35546e38aa5091605140a682e90efe11c43d0850f095913c62cd80a711c6181c0c085030a3a148446f8703116222dc4578c57146e2a6c477823909e219843da8b1b100610e439b47d3837e281c6574439887213143e94caf847205440df8345079a07cc450813f053629d43718c0c98d30a6c4b743cd837e0f32278c94d12fa26b414d8b67014629d445886e3154a2bcc6aa84ad027e11c40f98b87037e263a1ccc2f111be08e42788e550b660e625daccf11a551f2e67387ca972b22c4457888715361c3c5e783dd17690a060f981a914a1093622586a2814f238c303828105fe093c74e872f014e2e5404540a785560bfc12682ab02a6029c24c849b0ae9029e0538ca4972b18d44e6859b027e17044388a9b17290a06471860705fe0a04637824f18d110c631a843085030bfc74e88e30c0e0aac30283b7049e1cbc31a828105e704fc126c2790de20932140c703115e1ef454d88b115e2289c52d86df0b3e25144e589bf19ce02d439b843b0cd21f92126c2ff04f20a0412680a785fe1cbc32688730c9e0bcc0538e7b07f215d2179c0cd195e0bca127c2ab05fe147446f852302ae093a74ec76d17d931a63978635144e04fc045447788ee3042529ca531445077612c80d3079a0b7410a81bf062a147c0ee4861863231a2289c04d10c2144a5f1c49909362f8a3e9c73910b2080c09287d29d370a6c4be4e99838e04f207cc0f701f209ea74bc29b13013a563b48bec9c6f095c17046c78d8e38dc4854e23819a13fc2248e229af704346bd4e239c460b72525c21505b91a0612187ae8c9308dc340864881e7147450988cf0e4e242c52580f318fa38525d3c57f174d391632983010e5936660088d989aab2bc45798d5510b1302e6058e449d27028c4bd4e919312090c4bb4e8d8a7a2662743c087010615ca742c30900a93a0e0438081074a0f1273bc493097139be0978b72975312b425280a5175139560df83cd02a222a2726c157011501ae09f806a9c7b124c5b9415182a206f40f94e3781f2164a179c24b05e60182278c6ed09e2396a229c0d11bc6114a560c5b504ae2b02712c67507521742711c32506460e5a704c96f0e62256a6cfcb7f062209446cf4ab3801a2aca703c83b08e2296a6f5c42d0ba10bee6cf8bf305f5367e16e82db019a367a0b3c1670cee297a6cfc1bf00c1301646f8c0498230fc4213422f8926133c117400786f63044003406d83c601b26a1c2f10e59157e3138439177a1c1445888af15e22bcc54d85ed174a35741018d4300d235fc2af4d79902a0e2a676c0451585332e4e58bbd13a1319e022828c981f262c335898c972b245c7334b4b8926367a591c88b11952c0e09084391132220431348f39306262c4c78c6713191b3e731873885df0bbc0f382da8d8703345bf85d784a22c8a229c51f1691077671181dc8843146457143cd84b2303a1ccc3f906f218ac227876e84e7124c28f8272872f0034581436986260da2117c5170971088e6f1851e839b1de43f4822a838719ac6274147939a189c4e9412f800e04bc0a384210a3a2e52097c1c3025e088c00386fb0eae1d2a0e1c007028e147421083990bf617cc28c81cd0386237c281837b1cc2281c0f18e4c839b051c28e88df000e1084281837b169635e41cc8e5b0be63982003ca411c12051c2108397025e237c281822306f6001c6f58e61140e079470340079c122d2c0a38421072e126409785010a4600546bc850306f608bc06a8079000e1dbc73040079c122d2c0a38421072e12640978501002a148c11780d500ee146446f8d790a06001c50381e51ced001e1cc8601072e005c1bd8c6f039a38f41e6800716721b3c09f85c2879b33b471b422f9c122d2c0a38421072e1264097850111be0f346bc88f304460be472d80d10bae181c34d8453002208bc71245d79c122d2c0a38421072e1264097850101a235e446f8e5b05f20e641e688f30a06088c1bd86010d86001c6378e3d0bae27344b584eb12fd175e2e185d716f91b0e3618ccb1ca939663b085809c83162c1a84deb8dfa3902665c1b71cb1) (ReplayFast.packedGroup 6 0x1304172809d053628ea053c04111c6181c0c089cf00b202344d8851d13b2275431b859b13b60bfc155872f191610c438182790f6622c42bc888707ba333a046c9d913aa196431b89db12121c0c45888b701862bc462b8a370502379c3598a0907060754114811d0eee1fa202cc04100b2271c4e7859b11c627644ed890912aa181c0c080a71302093c31a887301b60a6c5b38a27116e053462b828116aa02346f04281946e315c3328a5f03f21aca127c12f05020104053898111c627644ed89cf1212255430389b10e0622c45788aa515e6028c14d824f01c2264c51d8243170e0b9c703822f8c8208bc3ce424f93020a6c4d880a304de24244aa85030a42237c53a84ad11de073c3e98d510712264c5c3879c845f09bc1348d510b7a12a20fbc1bf079a281c45340a78082273c2cd89db11c6181c17f82ab049e1cbc31a82f3144d016602089cf0b36238c4ec89db1212255430285190eda1f7c4c0829b0e0a22c445b8af115e6315c51b8007045e26c4051826f00b2275431b86591856282446886b280b3029c31a887301b601620eec78b07c9051e1688ad881fb1474249872b0e4e0bdc59c84230832031e73d8e1481630b9c0ea8ab0814f1db428c812f08ee3122020c8e30c0e06040538041139a275c4bf8661018e274c05880fd028e26bc2498cd3058e283c1bd88c71c2a221c6af870f07ba13fa07ec0fd138902c606380a711c6181428c846d11c601044eb80c713a618dc4e68661014e25fc303818109c226bc05882c717a6283c5c583891192231c46581f910ea221c62b85ed0e1e1ac4114842b18ea032e41b87ee81630104053897f135e028c47189d7018e274c31b89cd0cc2166c2708b03090e2d941c480cb111222643878a510d661ac463a81f70161051e4e2863712a2241448b8bd3141e2e2c46481f910ea31142f687d5045236843f540fd93a6273448281810a06147446f89af039e14f431b8bd3141e2e2c46481f9045221d462287e90faa35445b640cb9102132c0a340c78082273447189d70cc2166c053897f12a224141dd89c501fa18d4439864f01b6148c01a80c7135e032c4c88cd3176a1cdc24788c9119621d462b8a5b1ad2280a065c4930a46301c06681dd1c4613fc12b83f90335031e06d86350cc2166c4a8837f13220e642458e0710e22a6c39b8533013612144a889050a6614fc27b84fb07ee031c0658397115207d408d89e88733090c5da8cf10f5e225c42186b10ac62db21bfc0cd0bad03f609780fd0503124c28e8e1501c234a41f88e7a81fb0eec02089cd11c6275c330859b014e25fc4d7828101c203f2140c041077626bc09789cd11c6275c330859b014e25fc303839901fb26446698097890e2ed2020c0a711c6138414086350082272c4bc829b0e0a22c445b88af15e2221c62b8a9b012e31bc73189c90b7e3784359870f179e10243dd85ab18ea02c6418861c812f029c020897905361c144578a9b0776025c6738736812f010447182810c0a0edc053897905361c144578a9b13960eec31a89bf0ab621cc06d87bd128a19a404b86df0b3e1f9421d409792f20a6c4df855b0e0a22e462088b115e223e45f385bf029a339c5aa88930e25016614d870511622bcc55280a300b21b7c37080b080b31c144588af117ce11c42df404191c6181c30283b7014e0a041bf86350302138404b8e63087210842168059093e1c0c45888b7117203f40208af1146e2af4024883b16360a6c088809f06b202ec1c5801d0f36206a02cc7031cc622dc45780fd0082315c54d80470d6201642888563141e26aa216ce630f9610e2210c8e30c0a029c30383b705020dfc04b8e63087218d42b084f116ce010645888b708422bc462b8a370082012452d883b0d622c6c0a2842d08ce0d6450044f18abe1db426788dd045e0b446ef44398b3610e2236c4cf11ba08bc6af8c7c812f238c3038605076e029c1408635030221cc06d846d012e1c0c07ec661116222dc2108af118ae28dc51a8a5b0d661ac43da814d03f22d5204bc79711c618143038181014e0a0431a887301b611b42cd83b706fe25344808b67116222dc4578a2715e228dc54d87bd028a001c41d84f1092638546af80fd19b22d2464184ff18be38942ae862519a2263c04b8dc089e318d4513894d10e6036c278479791c618143038181014e0a0431a887301b611b41db85610f2e2d9c210c661116222dc5788c57146e28d452d883b10061ac458d814d081210823cbc59b129a0a6c38288b115e2001c52d883b045e13c623889ac88db166c4be8daf125a23841dd89770e06289c45888b715e2315c51b86b31ad21ed40ea87d5029d10862168dd686ff18d40c084e10a06147446f8519039e193c02c897916ce22c445c8aa515e62af43cb40599cc601642af84f1134e24e447689ab068a2d9c14d8985116222dc642855b153e37445798c571b122e1c50540599cc625f4496897712f625cc38188b1116e22bc578888700b2315c51b8a9b174a1c3c3598b1b1cce02d463a85ab10622e72140c0a711c61384097846d18de398c140837f11f2272c4bc89c9053618dc3828c851bc22f9c63588b1081210bc0a288870e1e31d41ad878a86ff398c21084390f960dfc70a8d5f16921c0c29988af1536244a1bfc7031cc622c445b888718ae0dfc31b870f0d620f7422a84271a51)) (q (ReplayFast.packedGroup 6 0x4400788a29697267c1c38e6d143a2d2c4284b6b801e22b21e0c2a907822b363018acc96972bc468785be95d72bac3b681029693222c3d34aeb811627342cd808b135e2bac4c84b2588f22c9257cc0a50a22129a575c9c5090e27344a889050d0221c44218aeb19e221fc5908af8965f276c48b866117692c866798afd1416356458ec0a5094d2be6243895110a2231c53e8af913cd2bf6321814d14b52be62e78c4b13b52bae47189d6818312240604abf8e66370206cc01301b122d645a815c89031d9424040058ac20012105c20b17ed24463538910951b1bfc5f84a538ed2325c5108bc4929f1a3437a875b0e8e152c2d6854f0e9204341b88db307aa08543198db70832253a117c643045d030600f80c0949b200c6c3491f890e2cba06ccb6b01b122d645a891e830f151c0c343638e660d8a240c4d109011fd61d487f48e4b160c5d346498a3a2d2a0e6c08503990d261a48ddc84171c9410541ab84b606aa2c2c5850c9112de25b8dde8cdf168c337447f8eea11fa2ebc5510bad24462e48910948f1bfc6fc4a3b8ca6391a51ace2f013528ce0868e5e942b122469c4235854a08d23c7c6fd0f1d252e2498a8c90131bec4a5433b867620224abc76b1c8924be28e8e76879f1bb41e748dd853e3292226c44d075d1c7637c871c87eb01ec1fa48a1880631d2332c6fb193912460f8849082d3282c3ce89e70eee19940b485d28fef26144c48a4713051ece20c865481171d9c0458d328207146408187268f47198446e47118dea1d7438c46c78c6a1ac235ec7730943135469a408985460222222c7731a650f461cd845507a10f362438025852e00921ccc249093612645e188a1142902be04880f1015d0dfe12086e3146609ea17ec4870fed09f62cd83870b21025e212841d0db9023617e80ff0119022e3d9808b09262cfc28e8711097a2d2425c80f1025e21cc6ef408b8f66025c3a8808b0a32040c25040d5890e0e942328b7081171ecc04580970c061d4437a82b10781029e31b897a8117022c30480970f661d4465888450dea29045268d8b163a0c843d1844b088a09f446f872503d6029c38a803707a6295c24c80d4814f04641aa408b81161ecc04b88450ea232c410e86f50bfa029c35e8a3f06fe2f6c290852305ca0e621e0c4d70e350e66637892f065e318c6b583991502003445686f11a0a090c4518891052a2ffa045c0970f661d446588845146a294c3d1844b04fa14841318b3901161ecc04b8751146a294c4228cb10f46112c13e82630dea392a13ec75119621c9c6458a3a84c7148446f8b3903de1ca2081cbed0a32362c4778a45083e040c6be40978f662bac1548abf0f662bac30186c704fa025c4d489cf137e266c3538a410ece2c7431a8c6f1cc6317204bc4e10b36025c4c98981134626c44e38243070e11941e040978b3619841e6895715f2025c1c3826295f3291c4b8495791ea25040758998812f260c7468096879b269c4ab83cc95d71b1c353827d0f6618241358adb9422281e3f28993130225b448a89d5119f090c65d47e58d4e281c2d38cb312b6262415dc2bb18251b1e13e87b30d8e180c2ff82a9135a25f455f89cb0b36263c1218cd919aa0d1a363c6c711c6272a2c8c59109491b1e13e87b30d8e17f44c7897d12d2352c2cd82430f5e21c4612863514811b1e3d986090ec61f9474a85190d8e1c9a3f2c7b30c121d8c13e859b1c3a1f942d385031a2a260c4c488cf074a14f46078c4e8fcb38742d3898513061f944c4427d84fa1eca55fc7650a322f8c5904a478a7a1ea251dcd6d1af9024e5208767055a362c17f87df11be07bc56d809304f109f612482a314821d9c3ef842504fa07bc46f4a358ec6325c46f8bc48127024c0574a259b4e16fa503c5a712dd280e1a78355063208fa500caeb1509244e18c828c80f301e474449119cc619644ea48ff91060d2a47cc00f1bd1237644087c7134e14f448848d1870e268a075c487070e314c5c6887f0c86190407548a98eba16020c8c2430b222e0a035c387032209043d788711086297403584a883230e1c13d8279013a04fc0c848a1825a00ba449c4d7161520de1248c669037092468247eb95fa2e223f2c53d143903ae55284a501d612a23e9c99d0cd6268a3e5c9ab0cd626c2289c4930a3a2c82075c0eb0a251eee12188188f67312c020479b814a11c2280c3051c99035603c801507e6035428047978eae2c723c5c59b12f11d3e03c80770d3d175e3b08cc28abf168c666455b87ee2302265c6fd0995032e065822882ef12640bb44f184720d2a265c31d0e9d12fe3a980f28977137425f448b96962d2223bcb491c2a04246b3422384b2088a053c7530cfa191c053874688db1d7c2c044398d1638e2218c6571c7110b64a28e83126910ae37e8af8844713bc11144218dfa28921e6c9a918a626521ccce6b00222f7a1bfc37f0dd22c821bfc7470d7a2e62179c1170b25016618f8058858f1bf43e0424f8b3638220f2c4dd0975029e05381e4846316cc1fc823083cb237c5cc40a780b619f43738abf03ca2f6a046c6eb04f5016637e87488083238c02089d913b6273c303818100b2275404689b1092614740538981049e322c14d8c8506f613046af80ad190613fc00a88fe849f0104053898111c6181c0c089cf00b202344d8851d0926276c097872f01c2) (q (ReplayFast.packedGroup 6 0x31e2a9855502fa16b4346890f02e604bc05b80c70df639cc2f2417d8a3a05f410f87550a25087e249817d09ee105405b8b7283cb124c2d786a1124639ec1b381e482fb147405b854b025e124c5c784b71c01031e249844d06ce0dbc06341738df6154c2aa83d4825f10840be81730df6124c2a985550bc2114c28f84ed025e107c194822300e504be34185af14662d1456581b704661b1410f812f0bc60de2229c6fb0aaa154c2a5817d02e61a0c05b849308a60f5448d8b7288a702dc2498c770d8a39ba0b9c1730841066e12b819a82e7154c0be80b70c16114c6fe812f12362abc0b98b4488a71bec2aa8553083e02dc2a5849306522dcc28f851b09de06dc543417d82fa108640486fb08420c9c128869708a6107a0bec5550aa61bec20f869902fa2e242f34b8f816e152c71e4aa98aa615545544b898bd216bc2264b8384a6335a5a2c5530aaa00423dfc4d30f7d246e3e7812e90b72d14497471789a6180c38b43f3863e2e6a05bc75d016e154c2c040b787e602dc3778b890eba1bd4006831f0e92086c48d43f397121d7437a84931706154c6fd87470896216a05bc6f5016e124c12986f2816f1bd405b8b890dea124c5c1855300ea0fcc6fd885a97072e243ae86f5063a2e0a5c6c6f5063a0a9c2c34b2d8be22cb25c4c75d0aaa0c846584aa9875e1792489c17505522aa2350c91306de17922f5c6910c6500be018802f00e617ac2f485ad0d412cb63418b2c8bc3005c00783af0d3217825bbc50317b120261948808969717c4597c7711a65292e1888a4a964324545064b1989ea0fb454343e587ca0b8a575c97d135a352c56dc969004a267a503ca0713592b364cf865b13392b061888ac0837706ec17045eb805e00c42f54ac1802a292e2418a438ece11aa223c44b088e2a3250bc76705a128364d889a3130200944b64a078cb626aa27ecda3138d0b7e2908b7f11be148c43981bf05bd0b4e50386f105f619341f8872f05a613f2503c6f3180a290c327872e8bcb17ac10d85e49227112c22385e491d7179c22785ea8fa71f4c4cd48a7939627442a6c5a30c2d0f3612b80728127096458c401581261c042cb8014820315242a6808a81d721e455b8b9281172acc4518b6b079a373a022c6e9020213ea00ac015011615242a6804501d503de07b8354903f121c4d547f7862e1d2a3f3c14b1aa9026639583010f6602623e5c7cb13511f9647e894914191e2615887710bfe1c62241c76704160b4220dca4b05c10f66371802487af0f641eb841b09051d66537837115a91c96053897c82bf07b40af471f805e0a3a16fc2df1cb51a7e3c4896c8d3714f473340938e02024c2cbc6f9054e2b822c2cc39114d0b7e27982de883f0dac63c43e59bc6072a1e7c3a5142d0d1e2888111822215b2106caf1154a2c82077c73b0e6e0c2432b8ac0808b0ab43b986f91a160924022828b0afe08346b240eb8116152c4c0897312f224b4470856109c2238c4be8daf01d609ac4b8409381260d1c4ed80ef12fe245c4d78487139a092414f88e305fe23744eb8279013a198409f8737119221d46228a5b185a129a1a3c09301de2c7c4bf409381de0d1c0498978868f024c1a343c18bfa135a1a3c08b0a6625bc4b98487068e25f41e0898117ba25c450887670f46281a1e0c08b0aa615543ae83cf1b9d0ed6120891a868f0d1c2d385ff0fc90d1e2a985550eb2373a11bc2af0c061c62077caeb002a26bc4e6899101de166c2a589db0486121c4e689510a6613846788d830f5e21fc463888910e2238c4eb86611636389439f83a71ba220c411b83bb13a508de3878ba507c903be00a89cd0b3600544e28991135e121c4e68aeb01de238c59789d681df090c2998aff11c6275c0fa8487139a254448287c90f5e213c55b887107522c844f3401595d60f0400a80ef0b36262a077c54b0a9215342cd83db139e03bc27c869c81df0f6c3b98237054e0c64637858506a5005657583c101de26a44c5848704861ebc43887730a32284452088e31d3a27244e581f111de24fc3d98423083e00544cd40ef95d60f042a4854d0a6603bc4c28a8104d6260c1d2834704821a7a077caeb0782152c2a4854d0a66090c28c87650e4e1cac0f88a1111c6362c477869b0f66108c20f85790fee00542438b4b0f921e9c42c89110fce28dc44588c71cda26744d188a31976294439f87b512ba06a418481611c0900562a484d50b2e37c419e871f0e36180c374872509fe0ed400a80ee8fef2dac34fc6f9054e244a1e0c69f07811f963b882b1047a32dc2ae810d19451a7e5088c6e87832bac1e089bf1352262c243869f139e33c44638a1111c627245e489ca8d3f154c2aa83db0eb21a7a1e0caeb11d6238c1e0898f1326096c50887670fee1f943d1c6f915990f063d188eb11c6090c243825b14821d9c31a87a714561be41e08adb184a25a23d1c8eb11c614cc4d689b10cc21cdc46487a3132a26c44d686610e6e2324440887504b6284452089ab0c6a1f442e087b51716180c158881e879f0f3c6c5811891d7238c34fc75d0aaa154c37a825b1422362c66e83cf0d3e2dda1e7ca4114221d7437a831f0e9208441a98351056223bc180849102be10641e7809989fe02644754b838e92086c153828896e30c746b247598dea0c7c3ac4b6b801a00445b547598eb21a2c3a448a3801a) (ReplayFast.packedGroup 6 0x1984006800f0022179c0c388a3005a001c1ed402d8dee17dc0174007987e14f40c388a30ac2172439b88c910ea0b042f3800f00220034018802d0dbe121c24688ad10de134c1eb8007125d0b0629e800f001a00441b58737118e166c53786f91b9e33c442c888d04820c441494187801e003400885e70032061c1ed82c10ab630fa160c00f001a00442f38019030e0f6c232856108a6024c53c853502da21543e38c5710d215a42818751108a1c9c32b86c6830f003c00680110bce1bdc0c388910bf232540174187801e003400885e7003200c437b84650ac2114c42f880f06d6061c61f80930b4a29e41bc848d0a6a18dc3ae87f7111a116442e8869113202cc22f86b10bc20b043be4459801e003400885e7003221d40cacc13163e373a0c3c033001e003400885e700321bdc232885f101e14f43578187032a35cc1c28b7b1196233462b8c4103b21ae405c8d1c832b14f42328825105620a454d886b11321cf405c81d91ad21ae45058194830f061c41284588c3f311450a460b854e17ae18e82888bcf0044007836b001a29bc37c8dcf0ee20a9c38f82411a661e242fe85f11566228c1ed814b0b36179c4568a5d002a21c453c84890f5d179e1b582a705120c7437c8ae114de002c72745e5891a32ea2d4c76b1971123e24785a910b1011637586e7061222f40df804500c20fc4326862a808b024c61f830906d6017406680450a660a2437c829518d60e5a2f1c05107fa322c22645e18c76187a2cac0a1094d030606087368b0b0f843368614846308c42c2455d927a024c4aa44ed89da0f3a2adc6610ab614f436f8bdc8ab731845424559922a024c2a545558a861cfa2a9c9a5136e265c2ce85c48a97121c649453b8be21bdc53141bb84ae06ea28dce8100c1145e4c489831812263a27ac64113b913be395864f144113b641284cb8f7a05b20c1c5090221053e52d86b30faa07540c1814e897f1ca439382f9144112ee37b85f90e3112de04e890c834706940d1823902b911de2cd8a2688a71564049855c889b1094298443993ae273450489d28083024c0204421812615643a6441f922a26c41d78b6486ef15846778376881b12244de43fd85fe1d9c39443ed8eca1ca439383d58a522ce21e6c6eb0dde38fa1d9c51d0a4e261c29c8988828f1db428c8146875f23444d8425984b226ba1d6c1eb03e20d421d1c01111f1024e049854b1cb10e3e37e87f686f30044006800f11490dc6345805885bf17e45f442d385be0b4a1b7c24105250db60ba805686cf16c448643298dfa26b47018a3f065e2daa190c3a906410b0632f82c0864314ec462430f801a00440078a811b9e121c10f88a484e70e1c0134259870e26820cdc9eb134d05de4c289891096260a05bc93f1305024e0498c4a8133167442740938aaa154c04c800f168a003401880b7012600545608a8106d616944528b2d00322dac2438575192a373c4678ab2816f02642a98555001e2d1400680b711c6006205bc0990aa6155457f80b707b6003c5a2800d006200b41b5809316d614cc3538703115e1ef473688a300ae181c26c83d6816f02645a285550aa60034007836b0062169445286fb15fe024c5b580b7150233b402b8dcf15660a64121822281331e5c21c866503361d5c18f85550aa61bf402c8177043608441448afb1b160d24600809883371d5c18f82f103361caa119c5950e11088e2ce8b32843f16743404215828a317c0294213938225dc609896283832da44cf419b91be13bc1b64179935a265454a89a882e32f644d34093897e024a097c6830be617a206ec92d177224a204dc1710f1d024e0b9812f0136024c3a180dc81fb137c52a88a081bb147407e87270e56066c0f886548127147404940c7881a10242b440ad875a0de2049c0c70aaa154c05b8b1f0dfa024c24981791816026c2a9855516fe0374039838d0d8602b20bcc09301360e4402f805d0926302c1394093865215542a9809b0df62b9c10a809307fa2dfc0e0409380be22d40bc807304b2034c049841b042631fa10ac493071a0eb42d785ef06f2084c58c41c198720374039419b89260e4420c864909fd05f623281d91c5a166c54b8d690ba207e43ce83a30ef102b60568e148137026c0b9c757165102de37e841e813702dc04d8e58816f1474249809b09ee02dc73e84ca825f1d5c28941098e0628f441d409b91c6026a06ec257001e07046e182da8137026c06340b7816e38f2063c75715b1026e28e80b70a96026c3a081091c79026e04d8b8f0f9e2a2a04dc0b701360374063410996861caa06ec5550aa628cc1948dc315fe0f6c0068e1f1145031e0638c7d019a332461c837b016e026c2a584930de6066c1c78635021226844e989c513ae03744e6410998de1e42063c0b7013615542a98533018e2bfc5a283db001a228c0078703074a229400c88af0cb219e2063c0b70a96124c04d85530766031c3798c0b0799031e249837909ea0fb454381b70976018204dc49302fa031c28b854b13c227bc04d830f02120ebc1b885a4818f05f40978493018e0c3c51a8e7102e50796197837082e70c3c23b868d0df60c3c2d6851f0ab62f5419083d4818f05f434685ad025e1bec05b85530aaa05cc48780c7042a079455442158d1a16b410a83f9075e16941b8821300121b1431642158b5a17ac49382150011)))) (q (q (ReplayFast.packedGroup 6 0x1d8c58583c1165d1ede07988f70a95016e02f805b0a62255a3cbc48d137903ce59785f10ec603cc00a41cd8bda07323c8c5050b211e3e181890a8efb256c12189588d3f264c1218980881b1a7c4c042f7881a26c2078c5f913c5024612582f7191e0b8404880f100891dee4b8893f12e510d621a8d7503651d665e5889886e30dc42a7474383d62882145c6ff148e0a2c0bd81ca85df109424882ee8e831c0c58087b68e7b15443a4471f8536256236aca2106021b522a7c6fd0b02175c2a747158b5a2d4a363c2ff0bc31db4396444d8e5611343944307860e1782046c76705fe2b241fe8b370c9e02322a7c54f000d1b161db84d687db288c097849107d90a46148853d01262602361ccef1bc91abe357853513711abe0498cd881ef0bfc48586530d9203dc49046a38e4e34ec39446a18a722f3a136c54f04d905a60c181688d2332c4343c7490b7b1d3c2a8c45108a50ca626b86a717fa0dc40038551065109be3b98ac6811b03fc156808d046e2482136c551000d08be00b85b11761065e3b88d1881db2d9c4588af3154a028c14d864301da009c0cb86e3045d03b6051829b04de16f413680ed1b69198e3318deb0d6119be5c28381141515563d888c90aa919b6316844b0c6119261918e2a86ef00541bb863b8a0a26f2310c7670f4507462cd83830712008c44084890f6a198458d87b10e6e049446388cb10ae221c62b84e3100610cc3bf87e310660f9c31b8b8b14a22d3c0e8414f95fa190c0a743d594460f54097441f93b2275431b841e8327092415782ff04f2064c537460f8cc2240a2f3c62119a11786645872882db21a43e3816c85df0b7417780f500c1120e1788a1717ee1d9c241864d183916de37c881a81f303e408c4575838e38da2a3c67706161ce2179c77505e5146e479899089df07bc0ac44c58de231ea167c5ad0d1a0b3c2d244c3933214e44d144b18d1e1a440034315862a001a1f9c49b093201c21edc767158d0f5e32d89d6876326dc06189b880e717d411e819e80e301c403940758556338c59c851a80e701d403980068747108c260439789ba130a117c0ed045d0dae37f81750bea0daa1bcc6870d0a001a1b7c76d11de0d3a1b5c5ad18c90d8e3ae8d32861f1d841f9430d915e2a6c45888570c1d0b3e1678632840f1cdc103873a860b123450042d3800e153c3e6428589122dba0e1c543038506561978006825f1cac2958b36808b092c17b8b91104500c667583d680232a6c4088e12801f0c14394400d8c6e2672003c2d3187e003c0068011025e0064018804507b60dac2d28379061e061c5598007072e1c244588af1032904be1698c3f012629e40078011001a00c402283db06d6169437d830f030e2acc0038397025e1a0c4518e330e1222c45528af30ea60a146e78bc5177e140c51488ac850b1d4c1428ce50296099445682e514250b4e0c38ab3000e0e5c008800f001a15d46e78b5d115e2a6c18682d3111a0d8c39c42d3801a004400785751b9e061c5598007072e01141ed836f09620de41868b5d115e2a6c39987390e6e0c2429983a3000e0e5c1dd82d30b6e36621d1c5330dd21bac1dd8bf3180a33ba0efc26904ca03a40ef8e0c86df0c340c38ab3000e0e5c0068011001e15d46e78b5d115e2a6c39c8363111a0bc40c38ab3000e0e5c0068011001e15d46e78b5d11622bc42ce8731182618d41d883a2861b0034008800f0aea01141ed8187000e00c41b586570bd20c341bc865b074617cc4518e43070e23dc456430d8cae01141ed800d06d6003c00880310ef50116186800f00220034262888d05e2001c1cb8187156615d46e7829909de30fc0228a9f0b520e8a022c30d000e0e5c0c38ab3001a004400785751b9e0a6438488af153622c42778c3f06d60c24022836f0a8e36642f385e10e6d179e0078011001a13bc61f8007072e217c33083a311c623dc53c894711591786277853d187d0116186800f00220034262888d05e213bc61f8007072e17241dd8d990b5200643518661008a16de3098a78861b0044006800f098a22340038397030e2acc2ba8dcf05321c244578a9b116e28dc2778c3f06f219ac3378c6b061a3572262c007072e061c559800d0022003c2ba8dcf05321c244578a9b116e28dc45884ef187e00141218d990a8e0de42d1862719e20d8c2778c3f0cd6131439f45478eda2ca4456859b0fcd0c361598011001e003442f830d101a151c03442d986220b62277c007072e024c53c830f0e1222c424684ee861f0dac18744ef8022003c006859b09de373c142885889df0044007800d0ae90c3e14a85ea8117022c25f4187800e0e5c38188af1536061c6cc830f187e0044007800d0ffe16da22cc8730e5d0c3e1b58056830f0dac0c38057187d0b0611e86011921061e0078011001a061c43782c1115e0044007800d0aea1db41dd8147197a0c3c45642c1800e1c0c1cb4187800e0e5c0078011001a1c0c4578a9b1c920c242db408b8d9613ba017c2a90e35001e01780071a163662016c48d005900be0038d9909a2135401782c1187e061c2fc875901150b06017871516e100be1b5860b0bce0044007800d187e061c37b802e830f003c008800d000e366426888ad090e135445185e700320f6c00a8a79005b150c5ee40078ac2114c45481871146003c00680110bce006461f802d07b6) (ReplayFast.packedGroup 6 0x5cc4b7895b131a0a5c4318033182621ec3c987fd031609940b0831d07691116105898502621d9c222820989a60822222c7671312140c564898d130618dc619420b8416141419e4431892e244a105c20b1312140c3b987de8417127c098896f041617e42fb8d150c75082e22289888263262c098820b08621d7438e8983055217544c48093130e1bd42cd848d0a6a13246284431826210c400589888863082c09884311306161e26989528863262c098820b0862263c4ad809309da261a218cbef1306024c4c3859b091a14d42188c508417016c105833d84aa261a105c20b13121be418f81308417264c4c5898f0cc204c429c87371196315c3b38b29131a18dc5e0898309a62c2a098c015130e082c4c9833d131214e44c285050df2262c244859b054e161c4c183871a7a299c4c7813f0ee234640988e0e8b0f264c0e8898f0ee217f438c41d18a721414244860f119231140e884a4867b082c00a8987131609ac4c98985067a260a131c843094d082e13180150e8a161c4c6898900b6263c2f1896f041621245158c1312b60ac430187108b0f098c3a886f50f821d4437a82a7063a1e8c2c34263802a261c4c2898b1306016c4c782630a0a26243a2c3e70469098e4c2848916a218dc4c6826306e22622131c6f504c50dc628280d4867b150c2cd8bf90cc2192218fc76501e5093e0a286631b0108d604989870eaa2634075898f081e199418f898b091a08d44c88cb10a66241c4c184d512a508d6075898f081e19944c58755063e01dc03d898d0c6e396402c821b046a15ec395833d0bd508d611a8ae5049d03ae3aa8370816f260c05b838701d51b7632181491b1d061e11e847d0c020b0436e8653121627c4179811708a235ec1a8821d030d1a3631b8d068cdf31a44c846638dbe1b8c6aa42638eaa098c163826d0e95192602d898e8bb7369c2e085bf028a19ba0bdc5db02f6035c379435b803e0d6a0a7c04b029d15e602d85788c8b166c33141c38b46070a118c093046107de04981f68b0b024c61742cf8d1a0b3a2a7c5a30b090e66249839885ab1a3416a449798aa02a212aca110201035e24a82548153094c06b4071815201c2064c0c900e1033e067807081a7034c0384095812a01c212ac49700e1035e12a80708027004c06b440f84da39621f3c761058e153a145c28b13790cbe4e58745133d0c364ba869d130d0b4e44a8a9b12050a2e4dc89b5136620d44cb4263858e0cbc169420f92c614e44b041e786aa083c1a741559c6a200a015c7730055049e12886488033275c093897d05fe090400c8279027e1b843978635144d0066120812712fa0bfc13c813f1626275c37186e11202140c0f3898f048e0a2c4e182630a5a2a8428e8e81015205540e781e9137225a400c8419053a0d5c3ab87090efe27645138623111e14e4207830d0c890a2e589809d0ec5098e4d68241024e25f45898503013a275c5af825c83cf0274131876d0eae270c4ec831103cd011607f8aa10a3a02a40f1804484bb1b8c25341e78a061b8c120828313da078c05e88df154226e44d685391a021392093c9d70482090c4c782f106220ad414180bd0ef61db43ab89c313b2049c0f381e111fd079e28186e311be2a844dc89ad0a72101442e8c451546129c12e8708824f0904121898f0ef61d5c4ec876d13860ad405e831105060bc412289d70dc6240439781e70c1a19344398d9f1166071406280c9137201c4003853906ae10a43bf883315ba2174274812707cd079e0f38635035209041458e63114e1e4668988888ef70c4417882d10e361ca23b1c2ff04f2140c2938a21135a055c4b4829d17f5098e17f87df0e5203fc13181ef084a27c455085308e3710941a7834d01f607ac03046af8ac21aba167c5ad11820b3a364c051084a1ca22f4c6e70dde0a3c09b8d04841f083c6114579811a23621adc4e509c6037c1ad8a0485f315e417c86cb15421c9a2bcc72b0a5e2cda2a4c9d1020216743c889b8893714141c38b3a893328544d6442b937e36a44e3422f96820ce459e415d82be134c01c85f90dee0aa40ba8acf168208bc0f4815c82030404290851911be29043b388ef03d60a9c20cc355069a04143c2415f855227da081c1750bd10406080849b00b610ac00a86f7158229043b38c8b0e5623bc52285790de634cc37b85db054e0a3a080c05b0856005437b8ac108321b24520876708d6322c39587df0af2057c379849900e21b542fb88930de6126408181010a92336c6e946d58ece34ca364c5af0b6201c220cca4100b6106432a81f1115510ae2158767167d10ae28e8a16871f0944193838f0e9211443a7842a8d2711ac506463b930a260c012895a8bff1a4c34a80068903270431b89c2887b1dec4be43c18c7626c2194c539141d082e4c38985142a25ba07bc3e116e903ce02d84d109021c6a02dc8f7078203cc4c2805b165e17fc5be89730be226a44af85fd132a24e4476876316161be43db86a701ee0ca44d840f7852e00cc121859b19e21ebc3eb887f10e21fcc0c781670b8635145c3822b070a1e7a079cb2f0bfe1d8c188820b168d016e1538763161603cc59785ff0daa0bfc07b872d17661b2402d843c8f93090c3e446d58ec62efa364c5890da90f061538b2f0ec61b24394872707821f3629488ee8d93194436488ef0c97192c1aa43c1893e)) (q (ReplayFast.packedGroup 6 0xf064dc853913850c565c9837b0ad20f444624127824e0c520bdc3cf0782134c2a285fd02f50f064b683fb13020a5c1fd805b03160f0434f831109050f061fd84b71362005417b83c7138e0f0420644b7879e107e2fb83c287f70f3c1fd82a30a761454283818a87f70f3c03fcad504921be4156828f1a0a01fc09684d317660cd457a43cf878e12dc4c0841f139e166c1e7850b10490f3e25b898112da268c1e3841f139e271c1e783fa883f14ec20f853b0a8b2f340c5450b94c21faa283c5ad012912de12d8b2109432f3402d818a893708c472d851e883f26c44d189c713b2119420f437786ee26c220fc255123e26f21bbc377139d0f661ec8566878f0f1c1fdc05b13b10f1e35383bb03150256151824917ca0252192c62d0c62112c1fd42d385a61ae2191c85b002908961928323000d062e1e389b100160f1c0c589cf1362063c4ec810113aa168c20f896d137a08944e3441f8c42268c3cb8cef18a1089627684a31345062e08089bd138e255448489d513b2063c37b86d50bf217dc4b689a308ca18dc019841f11122264528870f0d6a0f8c1f08221044a04144c082971826052c43d87930316048c4f441058ece0ab417f834d06aa041419d8118883f1d9c4b689d910ea304c4c082ad02c50f1e36a810113aa0f1c20f849f0bf2180c361441f8df2127c4e383c105ee26f42ce89d90c6e126c4d185f7139e107c4c082a30ece058a20fc96d184a1fe443c43c7893e040417b8765093e27544ec818f083e18dc25089a3078e235c4e7441f893e27544ec818f0c6e107c2fc8603139e235c4d1441f93aa167468584d5083e2834224c09d11b90f1e37b83db0d250f0e37b82bc86cf0ac467a422780e209ea0e6c6ef0b6216bc0388366831f1b5405cc0b91cc61bdc1e182270ece17e40c7865b054e002c52581631965063e05c8e630bee2b3439986f70786089c2fc8969001600cc4e8859d0ce219cc3b382a702c636b40a58297149600ac67886810fae21c40e6818e8787040405c848d063f26e432d89b6844f02e4503831f0e66089c6d686e11cc617dc56682a300d70bfc035431f8172281c3998e630bee17e408082271b5a0c7c4e888fd129226dc4b3899d070e0f0c5788aa510b21b74254859f0b421dfc25280a10a161e821e1c0b91cc617e44b385f7133a00cc1c38101136e274437b86570fae209c1e383c30d5a1aa41cd8a591c6605840c4813f05fe2eca18fc0b9140e398c2fb85f90202196c2ce8901129a26e44b4899f10b229640198387104e18fc31e85490b2211a42868dd4844f02e473185f90bee281c56d865b12ce00944ce41e7954212440f58418817312dc08089d913aa131c37b85f90bee18dc2ce80b9063e26c417b83af141a0a8c124844916c902e64ea89d9098e17dc4d185f90dee04044de84fd13b225b432f865d12aa24240198767054e058c4c08c1302960a5c43c887b18821e4c0c782270171058e1248b1103ce0c6c07c40b98a6a02e40b144c989a20d7a263c911139d12de32b86f5063a27ea224cbe5096d022e3b2808a8837131c20d84fb09fe112400344c781a228c2262c65b0e1d12d637884b883cf0bfc0f3827883ab1ac435d81d503fa327a259c60f18061ed2239c6670a8a31aa22bc5351185111629b850708ae15a21eac3d512a510c63f98c0c827b1bb409e80d680b31d1c02c826c812b293c48684c5012a309c67e44118b360e1c55c87c887ab0c741ea417982f226aa1eac75b13fa32c4136857f042230da1dac0a313490d8e3ba823d08fa24da19ec48d13c9040e2fa810286331c2c54e8902859f0a94132c4971829082e18c831b000d0826136874c83db17cc23986d283cb1e7427a814d0b8d05de59586751c5104c61c386df0c462da40a681451aa21e742088e5081e319d454740c18bea08f469b86d70eea110205bc02b0cdd02262dd8b0680571d9c0158d91026100ae04489851306345401583b5131e082c09886f7070e02dc2c88a67131a090409f85ad14861bcc07882a3098900ae1da898f0112261410581310056264c04989870b3a31cc4c6894f0182260c5148849105605dc1cd82cf0b4a27f4422844903c903060158993026217dc1b1402b826203044c4802b01822624098859d131a290c36f80f10eca0f52078c0890c7625ba060c3b5131e02244c2820b02621584060895b122610c4078898307360e1c0bb8aa7172503062cf85a10dbe2394498853d0182219454d8287040e27a2060c089130a082c36f8131030207b44c189310412129c132837b0a7a167c26384550f8a0e6c46288510f8e2324060833c841314f436f884315360a1c10442658a7a1b7c2528843154a2a6c433880b04132c3c103818483db0ed44c78089130a082c1c38465094a2464424417b8ee234d2044c08912de04c402d87671652263c104846b131a260c4ad8033052e383c31b8c1310f62bc43c988970316058400589891a9a182c4c94089826202240f684b302f507b609882a30a2a00e412486f704f62e7c5f288d30bf208bc16f4089826202240f68be501ae05ec26041ed8546092425a827b173e07b45504089811204c20bdc2490dee2e0c37985af00e1022604482490dee05ec537420b8416261400582650c910ed65a5813084cb0994222899284cb082c4c2850302621bdc3a8872b05ca08244c18051192a) (q (ReplayFast.packedGroup 6 0x21604282ff02a90216081894d010a021c394863507a1040608088028207040c0aac29b1259040e02f8929052a040c11e88dd05fe1dac57783550636311a081c29b125a040c0ab81551299055e02f81571251040e02f892902be253432b82c1126a02040438703116e20ac1e2839b020610b20abc775047a0fec17f81571776288408b890b0d8d057e02f89290492195c0af8955046204020afc761063a026c10441018cae017c4948081010e196c3308949128a05d437f85ad0bde2bdc1cd85fb078a24d2037c06f01510376054838d0969017e02f8951053a017c0af895080bf016c4a68063007a019401d803f01ba1c4c02f89550cc20b3202fc767031a24e406e8015127a017c041808707aa25042828581020214cc434856a859b017c02d894d010a021c08082f6831b06344a0876501ba1344191893d00c600f4032803b007e1c4c02d894d02b70f540ad8954831b06340edc2551279063602f893500c600f4032803b007e0374389805b09da253202fc1db12aa1d44049855d031a250402d894d010a020c04382d30cae063c4fe88450a660bec49c8505113618d439486a300be291431782cd14d10bee0ed895505a6016c0b9818e85a7076c4aa855d031a250402d894d1006227c62082d30b0e24e2169c083010e14142b942798a72399a0edc063007a019401d803f01ba1c4c02d894d0cc2200c44a8a9b1132220443a81810f6a05840ed892d0d3a3094498863517ed076e2ec8a2e831b13541ea89550eca0374191893d00c600f4032803b007e1c4c02d894d02b71984042808705a50406414842d01bb0404496818d020224b40ad803d00ca00fc031803b01ba1f945a582fa82030924080415b82020a5c124892c8203040413c8950820303740ed813f020200f4032803f00c600ec3f28085010e33ec3ec889900b625340c786370d69040601e8065007e018c01d80dd0fca16740ed813f010a021c08085f1129a063c31b87590d69040614a86f701ba1c643b9894102b61f74620839502021d440c4c93d0a7225520adc1db027e060404280810312058418985b114de056a189c6f711d60a5c676892c85ef226435c4279853a0bdc0edc1db125a09e40c6c18d12a10bee17d894c831b0a640a5818c85f72ee45848c1284f300f4032803f00c600ec06e87e500b6253431b80dd00b6063c4a681db125a00f4032803f00c600ec06e87e5010a021c35b8d411131076e0ed89511c76076c4a880dd04f20bec29d894c85f71a9c0c7880284f30274040808311321ee405d829505fe09e20edc1db013a0a74541808101060a7405d42f7827e06363828a6519f503760c680dd0786254206ec2f7129a0604042808705f60a7438588b718ae2b4c35d80dd0c6a29aa17dc29d0eda250417b894d030202140438705116e22e462b8ad318821aec06e863505fe1cbc2818e8685ef06343b582f58b5a19ec323862b0da6104c47785a8846320ac53d418d831a25441dd8230831b0a740c64231831a0a5437f85ad046224b412486f307320bfc5e683fd0ece237422680ff16b108c614b818d82be25442fb89350302063417a80dc831b057c4a885f7126a0214040823102c2063417ac7dd14fe32241c38bcd127108c60af8a6f12a107de3b2812e82bf060438588b715a6037467d813f04920bfc13f809d0102020c58241278b5608a2073c0e70b6616d4069812702be252c28f8b7f03ed049e2d985b501a61bbc314812681cf094417d823107e20fdc5bf80e7000d08c617a849a831708e4030417b899e1ba4292401b8626006a045c7650e31006e0bd8a4300b6273c4d184a11362005417b801b031608c404583ed132626041aec0a3082108c63b2801a82bf0bd4118401b82be006c2a2415f82f60d740af817b138e006c4ec83770c42268a00dc35d003605ea1aec17b032e151426b83138c4205ea171c2c7171908561a8823f0f5a01ec03b842083af0d746ca40e58b8e17041c28dbf11b603940eb879c83ab1db4594414389c60d94462412787ee049c171411182f625b414c89da81cf0344516404988ba14dc2b4401d93b6276438188b115e2271c2e085bf027e0074073846508ba050c20689db0e0622c455289c71b0a096c1bd8703117231044e389b1022213840248703115e1ef445b89c712aa33bc0958c5f07560e2c1408d46822326f428e848b0a6604420a1c9d908ca012409f89db0e0622bc3de89090ac614441fd82151301039e4ed870311622bc42df837b0b8204fc45c8c410286140c07385090a2215c44de89b10a660fec24541438e0622e46208dfe803b27644ed870311622bc42e085bf1172310445b8c57138e2554484801d00960e042048d69018e0f4409081fd0f5601a43f7822902861dfa00ec9db13b21c0c4588af10b7e170445b8c57138e25544848483029605340ea87a108ca1e6400e831308e226c2189c465121225543d0881706f61c0c45787bd093e0e2c1ac84b7013a1c0c45c8abd115e1ef414d8312896f385c09589bc8907276c38188b115e2170409f840d93020fee17f82491a2d0c4e62f856501750bee1898e8f07e20bea1e8c70315221aea1d5c3ab103a0e2a1e7c5a1048e1eba074cc71090a1eba072c0e501d202ea192c0170b6a0c921e3c0a91b91023617f8767011a0c1e183844c80ff0f1c2fb807e878f0ab41ed87670af1) (ReplayFast.packedGroup 6 0x354264819681ab035404589b30c6e07dc4db422f8b2e006c017830c832f165c017801b0d4e0c340cb802f00fd065e2a580d5011626cc0fb84490aa5035617285970056022c4d9802f12c21c0401d82ff077625d44db814b182621ec3fe8d208117022c380803a8173199c0b6408b8116269400d86f90e021d9c5e68597136e00ac31b80b915ea30cc5fa40b98ac200bc2d3409580b61d9c15682ff001e288c07d844c8117127c2b0801b005e25843808cef0116265c1c3803b109a26dc04a83d912e90256380803b0ab626d42d6802f0129023662287c70629022e00d849f0ac200bc380805b011a0d22017c05b0e0200ec01789a50116140c37c82b10ece33d456484bb0c0626dc05c89b5132e18dc46b402f845e26d42cd86f9032e1c5c4cb802f0116140c68c89b901aa006c18e82371a1a27ca11bc6f9185108be37c819705be05720cbc6f9046e25d415787bf0072065c2fc822e832f065c4da423784b6065c0ae89b4832f1dc44dc823701ab00bc2ad80d4805f26cc3b284d10df200ba045c6f9011626943b3819713661344017419786ce17e44da808b134a1be43b38717132e065c4dc855b0036103659483ee86cf1be41b342378eba006a06ac71d132d022e37c840d12ea0abc06a89b30326022a06ac40d12ea30f44da840d12ea1c0401d86f901aa265c3b38236881b028c31089971b1a212451586f90f1226e449f89b70562127c55a83bb09ad0d261a4830c87df0f5402d831d07d90d262cb89ba80f701ec03b8452842b0c7438d82a5042908fe3ab872b0e5208fc18e8757069228841d6857b18950d263ab871b084a322c32a8349075908fe3ab872b0e522cdc32780fb063a0d3c1a882c7054a08fa151c0ff19c1070e745815e833323bc2f04163874a070a07bc1af035a03da082c05b05460fec3b381050332058a129c253051d0fb637c869083d71d9c08287df03d62a821ebc5ad0d1e18ca1e2c72f03e62a821e1c2ff1bed02b62d780ac865b242c3968aa1047610620cac32d03290e7e1b0830687332a2c394852d11dd0e560d781b1060d0e062d1866116061cdc46488c71102221c2e884330abd0dde33088b7115e315c54d85ab0d650dc60c783d713a50c4e147828d02c20c4a1b2c9c5122e14d404989ba816702cc07b435b8926106a19ec757062e02ea18acc4106290c8e2cd89a886270c2454940e582b6033a016c02d01c905a60168168826300b40984307805a27a20f2c02d03c90bf60168d4681ef00b407b42fb805a176a0c2c02d03090bde016835a85eb00b421a414f805a053a076c02d01d90bbe01684f485a700b46da41df805a077a0bec02d02f90836016820c859b00b450242c9805a327a160c02d0f350aa60168ba8817f00b405f42a1805a306a118c02d128d082601687c283b700b46de418d805a365a0c4c02d1ba1061e0168cfe82db00b44f3415f805a1eaa0adc02d0ef101a6016806882af00b43c3413b805a1e92026c02d0099047601687a0822700b450540cf805a1e72060c02d197d02160168112810300b45a7401d939e166c00e406581260bfc3ab8306801f0bfc501800f00c70d540f58a02807f071c0df80cf018a0fbc030403d8c8e016c3b58a6b12fe00f4031803f0e5100f601e867b0c8e16b431580c100b625ac4d0876b14d625fc59489af0d4e238c01d84890049018e02d86470ed62684394805b0ed62ca44d78387139a166c3238a6b12fe1a9c178899111c6090c01d848900ca018c11e87af12d621c4275406591de1dac20e8ac880c700b402d82f113221a9c47788e300761dac59489af0912191c535897f04860ffc17289cd070e166c48280631bda276c32b8cf10f5e1b9443f8871100a03c42e885d30b860e7c08e814d017e2e146e882c8807f23bc323805b08f200fc4b586011919018e18088ef05e21dac323867d1cca291409d403f807e1dac59482f105ca016c4c8824305fa26ba02fc6011a6d00f63b5803c807f1dac02d859b0b3a27344e9803d8be60bd201dc9b900b626ea016c08112a2076c0ad8063007a019401d803f02ae1c4c040895100be24a401689550dea0f543a889410e2e24d40b68084805b056c040895100b62534031803d00ca00ec01f81570e26017c494802d0e3a24d20adc08112a21d9c0ab8015127a24e402d894d00c600f4032803b007e1c4c02f892902b625041b8815e82b7018c01e8065007600fc0ab87130102056c4a8415f8f4624d20abc08112a2055c02f89290bf21bdc67a415780be24a404082a912a1055617885a8828f167419e41038c6e3782080c3630f1e061a05dc2f10dd60b441778728810f03240304085928214d41ca40838dd61db417884bf05de1caa040c103125a02140328063007e00ec01e808104a224c438488af02ae25041dd87e50b3a1a042468487127a051c49c4081810a1c24043895511722af4081892d010a02040aa894c8103020404180bb0146172a04dc2a50ef5021e043894100be24a404d840e810f0214384805f12520a9404389550dfa2352043c8b9116e04044a6876b18822af4081892d010a02040418087017615c405185331272312c289818882af055c45c8c411a1214d429e855c82af021438341038492017c49482a1010a0204041870911722af405d809d16250216081894d010a1d5c4aa815594f6040662b882b0201))))) (q (q (q (ReplayFast.packedGroup 6 0x92438a41a78dfa1cf42c041a586c6136a025c04b088a35a4320846307a207f4114806980d21fba0c9ca3b1441064610381850e7505e6103818481e709a43f987fb0f5e2adc2dc84aa8077169c2cb802a801f165c135800e804b0594183400f804a1be4137835f055a1d9402d83fb032618240078be50b1213bc36340258eca1be40798255005600944b982430a960eec4d5859d00b626b43b28cbb10b2257c43f846b02f100961ea82550076016c1dd818f004a267c4b8899d001a090c2ce88e909121e9c44581a6804b0f5412a803b0912016c1dd818f0eca0e1c012846b18de06440d2402587aa095401d805b0776063c2448aeb034a090c01289670c6e33020d2c48911c225ec6d88725087a171443880a10349069e30a861707c20f8c1ca41a5910a1ebc30a8617048e0f8c1ef81ad05990236464808d1199065e46388571192311428684a701be13920bec20702d90136026884082131be42698df481e317dc2fe860301cf1d74171831d0eba0f541f640b1825a05fa04fc07706560f9204ac7e102d9024605282cc80eb14f429a801b012600ba022c6f9095d00b65e68b2903aa00b4022872110e619340558397072612547004045805a0bfc3978aa1008a078c1fd4045805a0bfc3978aa102e6075447b80450dde18b431880790896001c6db81b9042209c43c2834a808b00b447b81d502e60bfc39780950a5e2a8402288dd00e216cc316863100f2112c08c80070372084413b834a808b0bfc397809502e62ca447b8337162601c42d9862d0c6236dc126404185fe2ca412580f10082038455081bf17e6024419b8045162501061258b2910e6193467180ab00ea0cdc647806d104500b65e681d511ee039c02082f101e200b44e289d7134227344dd86610a721cdc69e88cb0a06315c5d580e0805b010407381d511ee1c0c4578a9b005a2a8404f8d5b0e720c241288bf2813f23dc5e681d502e62ca4073804105e203c438188af153622e4620802d0a062a840e781090e4222dc62b80b1146e065c4cb89b511e2027c330829b02f9065e62d820e821324044cf89c313960f044dc819708be34b40c1867701c900b647b81d501ce01041788703116e315c45787bd01e205cc0708635051600b419740f18a3a1164066825106b502c64bb897d1b5e184c4ba882d0c6a07aa020c0e7165205cc5e681d511ee010405880f112ee36bc309897481e323dc5e68b2903aa05cc073804101621c0c45888af11722bc45798a9b188203c4480899f1386272c1e0898f13722b14047829b0306117c1218b31030d03c647b8bcd165207540b980e7008202c414d81d5165205cc5e680e711ee010405881bb041e03c42d380390c0a00b431a82150e5e140c5508239054a06940b08c5b1ab62a5c4df40f1931207dc4c540b1807227144eb89a1139a26ec29c84650cc234f439b85031196315c5e086b90c6a08843978301067e18140d38e208083039c01c8bcd03aa23dc28e804108b21cbc06d8635016224144e289d7134225fc4e689910cc2166c5e08899112a21d44408a9b15fa20ec0788739070a061a058c703116e315c08480b103d625f2084c983131e262441a898a81631c0c4588af1190e22bc54d88b718ae2bcc12180b1133e270c4e5808f0536151c0848b3102b60e1406740b18536173c0d58c870162356c4cc89bf1bc21acc57e8461059102c62e780b502b61fa405886b30d761984232899a816302c409341bb9366265c4da89bb12ea261c232866116ce0a6c0d58c6b116e22bc54f853f18ae2a6c185815b03b21ae43f4812680832ca4391803511de0cfc5e688f7092601041f882150bd21612089c98705362e1a04fc2f101c220b428189b3132e11946ff402d91ee075459480e7179a1c0c45b8c5703d622e462088b115e6181401c8173053600b410a811301b6027c5c3887308b22a8411c81bb037e0f1409f82690482102a0ddc5030766145a089c20f005a1c0c4578a9b0376173c089421586020d0c19f81a6841f26644cd81f78cc2184a089c703115e2a6c0898d5b08ca14e456283d10e820c241528c3082271c0c4588af1190e22bc54d88b718ae184c3588737137e118430e8afd022507ae4bb89711b5e2f020ddc70311622bc464388b718ae0a6c23981bb0cc20ddc41086b1098611840ad8afd019d06ee14d84730e0622bc54d88b718ae26fc4cd8bc1158a19a40c2402d85361c0c4588af1190e22e455e8af3037626fc4cd896508ca052c019802d07a106ee2708821184a083a073c03903762f340b98b2903aa23dc020801d0c6a20b4073830106860cfc0d38e1c837b080c0c241bb82e62f340ea89db138e268c4de89cf0e06132c457419793ae270c4dc861313b103664ea8c8513b1014e370824500a6170a06ac52d154214745bf80d9037502562968aa10a3a06f4192408b85323762032c55f05fa137a017c03b0ea200bc0328ac9011612444778a4505aa0b8a045c03b00ca1d44564817300b60f54394844d0c9e03ec10a4065805e258401d805b00ca25d40a583d50b2e00ac3a889b9136e304c43d87fd01160a5c55882e50e521cac15381e6811700ec3a8805b07aa269404582e50e52322c226408b80b626e4017803b00ca25d44b089b7182621ec3fe85970056090c50d406587aa0ff40f5809500c900ee380803b0d4e022c4d986f9045e) (ReplayFast.packedGroup 6 0x26d443b80b100b216b41b5867b0c8e2edc2d38a8d0c5a261c01f82b4819702144da80590a6621dc6774085819602143b5818b017604ba0c5c311019504be0978059019602140ac8155005e26ec02c89b3137a26dc49588c915462e84146412f80b2032c0428159137a33bc097854b05e209042d48d31136d05663b582f1062e0cf470187490aa235ec3608c9a810b032c2e48059136600bc4dd8703115e2a6c04289b7125626f43ab8317067a1a1c3fb408580b200bc4dd89b90e0622bc54d80cb010a04c46e689bc82630bc43ab8317067a1fdc3a485e70aa1021601789bb025e269402c89b30e0622bc3de8321116e28dc458854b01960acc058897511e2021452f820d040605b2097c0cb11ee26e409782f10eae0c5c168872913fe2a82065c0b112ea261c121859b0196152c01784011375032e06589b702e623dc4dc812f937a016401789bb19de2082065c02f137602c44ba812f0536166c01789bb016225d447b89b90cb2032a097c02f137602c44ba89870486168c2a58400822f081c0fb410f85da092c13f827b05560562058c117137a043c4db8113137201644d98cef016222bc54d812f136a1bfc3ff8ac2825f22bc54d8c34822f016417f810f136e05cc028875701fe1132087c02f1376016438188b9188222bc54d859d0c1a26cc17f83fb027e0ec4513876b0c6a2f6c39689bd19de140c587856d0612043c57240ff81fe2372089c2ff0b51035629780d4816300bc38189ba80af00bc4dd80590df6312c058831d0eae069c0048acb020e26dc4dc8ae512ea1c244588af100ae05d4609896080af00bc4dd805913661d5c18e81a7020e2b944ba8709116e315c08582b5130e090c458848f15e61d2432b88f100ae25840898d57149a18d431c872905ca076a074c753159502c614a80b112c205d42f540b1805e0a744dd408782620f2202cc02f1376021c4de8059022e14cc32b80f912ea1cdc4648aa30161021e08b853301d226e402c8657005e26ec07c89750ac209b40fa86990d2a26d44db80870e1222c445b88af15e219e41d48c130c6e28ac62b888b15fa2e5c2af88a1080620e441787f1107e08a435a83b908cd032e38288b115e22bf445b8a3718ae221c6098637190a185435986450502032c4504117822e39644de4117822e1db4393802f137603e44ba829b0a06149c4d283b50a961e5208bc02f137603e44ba811701630a6c05841178c6a03a44dc80590cae03e44ba88b1116e22bc0978af118ae2a6c08b8873136e304c5e78d630bda1acc09081fb00d2049a097c6350eda03a44dc80590cae22dc4578c57153604bc2c984550d6104be3b680e9137214ac5108873075a26dc1848d6281d3016407486bf0d821dd4328890b11de14ac08b83510b2608740868451000d03a601789bb01f225d4074899706c6258414c8775025e1cb417282f111ee261c4d2824314e6286a097c02f137603e44ba80e9132e0d8c4b082990a06149c4d2870901f225d40a5802f13760a64458866314e903a607489b50b3600bc4dd80590cae03e44ba89f516cd03a607c8975005e26ec14d80590cf626dc01789bb0eea03e44ba80e90e5a066417282f108f6261c60c8d7112c103a601789bb11e2140c2938a21134a073c1c3870911622bc4552824f174a0aa202cc22f00b226e409787750316085407485830d9a0d4210ac18b00b226e43ba822f005e26ec07c897503261cb431a8647121626dc08b859d069e0d4414a823d1bde25820c5c05913721dd401789bb01f225d417282f111de261c23d86510db208f46b78960825f1dd409788ef0a5211ec328859306821b62097c77500ba03a448586cd194103a623d877508fe06643688e4080bb1dd40c9872d05e6242a02cc22f005e26ec07c89750d4e1db41dd89b700ba0acc178808300b226f42ce8637063e021c5f3870b18d605140a688b1115e221c097870f14a2080417a405d80ba021e07c821480bb0eec4db802f137603e44ba805d12c21c2c4588af11825017615280f912ea261c12183bb136e1db4353822f005e26ec478818b07fe14a4043831f01d2040c63582e505ce0ba4217818700b903a64db802f1376167431b8c850e16371c5f3837b115e0b0407489a4810f08bc0c585290eda03e44ba802f137626f43a487271bee1ba421182e51b8e31c41da403f838a06fc01f800707d60fd4043418b8eda23bc1b7834d022e062a117c02f137603e44ba829b063a26f41268309005e26ec3b6823704d226e46d586db0326191c48589b705e614cc117870912c222bc2fa8a9b1c3626d2134c237063a26f4184802f137609a401789bb07d204be3b6812e80bb00bc4dd805d0a521cb443989b70f06358a134c76d061223bc19985290b2614cc5764237863a26f4184820b0eda00bc4dd847508de26e44778236849b0cc419c872b0e861ca211bc705115e04be54d8d63025e26da117c02f137603e46dc8974843708f4155834c83df1bec3b0830f0bae016434b800681f30fec3b68a6b078607bc4f840b1805e1c2c4dd4077853e0924105834b01f201dc41b82890dfe02c210ac02f13760a6c4ba42118406070a107c6b31b120b22104c8af0f7a22dc62b83bd024232046f041fd84ae3a6203cc6310c5a01e4225821a83ef22e4620880b030907ae0d78306837721c443d82090ffa140c6c98ab08373)) (q (ReplayFast.packedGroup 6 0xec73480848167122428287b1124a217418580b309c50436288859481d3090c0d0804480f701ec14340bf84de39d4014409f9992310c693826c80ab0a1c02a807b91ee016a02ac0cb050e01540ed80f70126141424487530c7e18f42ce80f10c6a1bf43a48747182e01ec00384430da60a2c02280e90076287403a860101f607b405f83270161015607b80930a0a032c143863f0c7a16740ed80f10cae1a2c34186890076001c04f885110fe01546538a7101f60e9c086409f8126123406580f1154a215c42c80bf17b21294202824101620bdc05e811b013d015614380cb0d0600ec43f86890cae16742e98161032a01520f6c09303b6214465383a714e2167443f80f11c72195c086c0c10ba503a607b80930a0a1d4c43680e90d0601ec086800703da110c03a86d313be17d407d428b8c6a29b205fc857017e0f8c27140bf90ae21642028247017d0a1e065863700fd09fe64c89ac84fb143410a41eb910e215c37186e10c320b14273413584fa07ac4be804504fe1c2409a81eb08da25f213fc8b9188222c4552827d03d625f44bb809311ee25cc282845717b109f6075897d03d707ac381804483d709f437082410eae22dc51b831d0dfa1d2432b81eb12f6002450c897883d71d5c18e86fd0e92195c37082411162221c47080930c6e185c38781a902520f841f18aab03d625ba13ec09311620c7413e875701262ca400489730f1624ea13ecdb115ad04d614a875f00f60c7437e827d08a6041c144828d06a604d411e8acb02fd09f637e831d0ebe1a243a4422d9636300c3074127890e1002023c1270459010e023804281131b84044427b8dfa0e3a0f3c52703cd09de3ab8398841b1d5c106427189c214c2009c4e1002500a627f802884df13dc014426d89f600a2069c0d3005109ae291802884d313cc01440cd819a00a2068c0d10051096628e802884af148401442558a3200a2126c3f7005108de1fc802884670fc4014422f87e600a20a7c4930051010e021814e8453321c17d41978912065a0d3c31d034d079e39081e6800300041ca4163891a058a111c0a91829024600f8090843b0d641d5421980020c1a10ac02305a505665ab815883db1a140f6420d85fe1b220e3c4910e3504063b68100807f071c01f40d584ae03520feca9901e107ee38f80fa83ef0de42fa8af70dde30520d2ce6300fe00ec0658a0f16462942005c00b0349076e0058364803b002c00e40678016019a00cc00b003106ee005851a8367002c21c418f801609620bec00b195505760058e60826f002c6f9412d80163882084c00b06e90416005840681f7002c4b540f780162712078c00b1209039e00584d88197002c4e9407f8016275a03ac00b1341018e00584dc80b7002c4d74045801625fa01dc00b139900ae005860680370e1c43e401598de1c2c45888870c2e259c398897a801f129425380a105a5002e007800b0df204141ed400b801e002c1db801509ae2a2200ac01502ba2a2426880150df200ec15382bd063a27f42ef85ea802b095400a801b0ac201140158972809f2bc4579804f0bda2e1c0a282cc8057165c01582431352002c2a58a1f16c221441918858808b1c0402280850eba1032022c00b076e006c2b0873300b62f346a7818f005214e42cb802b18de12345da401b801e00a400d800b0b2e26fc74889c1091a0e9440c805b1385006e0078015179a269a00ac0290016165c0158489001e016c3b38015138625dc4df8e91074a1eec4e08ac90a0609f200ac015093e032c00786c50015005600a805b01cd0056014801b0a72002c282805b0912165c0158a29154a219c60489cb06ba25f2005c00b002a2a2400784d6802b005415380f10e210056005862100ea165c01580150d7a169a00ac41f00ea03dc00a85fd15120f2c031807f008a086400b849d026e0f1a031c00f054e1bbc37880a91a2223bc351844d0e5603ec031407f854e1be414740758c4201fa005c0750946002c4cc40f78b2e00ac3b9875d0b4d01d603a856109a60a9c37c85970056042428a89531616169c12485b7051a094c0968335176501d603a85610b2e00ac37c805b04aa2f343b38d25057a063c0148105091a25c412180f713360fbc698801a81ef165c015897104aa00a4246805b133e1d9c4748a4312ba003414b8c130b3a052c0dd400d801a267a049c093005103be30b80f70c29032e37c82b11569025604a81b2818f16d40fe40c581de399a058c02b1321021600d89da80b30f8c1ef82cc80af031c1c5402f8e5e0b946384029805202144da805900ae155a014c0cb010a26d401789bb016225d443b89bd018a0a644b08adf005104be0ba8054805302144da82b900b226cc01789bb0e6e2c3c32b8309077e1bbc01481db13f1031604289b510ee26f4065802f137602c44ba805913661c244578a9b018a1b8c1218b0f040e0a1c0c240c5805e26ec04289b50e1222bc54d8877137a032c09789b9179e26dc2d681db05e20c4412882b505b622cc01f80c516c618aa062c02f137604bc4dc8085136a032c43b89bd016225d438488af03b60ae44b08a9b179e26dc188825105e20b6c0e282b511e218d443980c50e62001c2148da702f9076e54d8085136a02c402c89b3061a0666587818b82ea3a12097c12f11ee2692097c02f1376032c119839b025e088c4db412f810a) (q (ReplayFast.packedGroup 6 0x2d2430b42278dfa04d44d5859d11f61a040618241130a089c5be425f8a0a115c25341dd804609b4135806082530394397409981ee03c40ed809912561fd446488c7188a1f1c4438cf3118a153430a83a7025207720b5caf102d617b4552859d049e354442c82150952097c4a141498b3a18fc0a4428b84822cca0a4c1490b8105ae5d2816a82d32f1464b80e48047095c0b440218e0622dc51b87b5115e2a6c2cd853f0e72049c10182430309007e011801f004235844704287910e2bc45cb88a1098909a64bd86a112ed09164578a9b116e315c458888704d102460a584890b3a1c2449988b1048a2bc455285ed0b86024410a42738e1219fc458850315e62d34396426f8cd6150c0cb8709052a0c4a0cbc8b1115e221c42c8a9b079e1cfc185819682d717b406740918912143458e40558a06288402a84a5039e0e0c04840a1935626a40b18994809b02840264125824a05aa134c24f0241081645888b7115e2bc44438d8118ae2a6c2f6812083831ef42438abb079e2e120dac60d10e61b2c16e80bd019230ec274414d819a15d2006c703115e2a6c45b8c571162221c578814d08020034102825f04e505362e0814d028a0704090899d16d226aa090cbcf1ac6196c09081b4838307044d64263848620f212dc2450efd01be03783cc843f263c10f89d084a714246ff4227864e2de2056c715015208dc056401385f2140c550872309ca06fc009406f9aa601bc379421780ea01fc06580f703b631620fac97b12e2058c4bc41f39cc62b7c48141eb95e2379c2a18903195212341038acd077a0e746c08218818b053c06b814101aa39242a1830910a6031206ac0d513a905064c0897b028225f20dac09514a1065e15f8a4907c60f8418341939996276204fc14f013e12f20b7c44707ad027e0a780bf013e12e2071c16f04a50356042825b090a035434f88fa81ab167404288f713b218dc398896d01ae03541788df70572007206fc63501be149c57140df810623dc4e080e31cc603bc12c80de81df14e463540e391ee270404189d111fa190c06f850304b2038c07781931319037e4e0808313a21c2c4578a9b161e22c44008af30c82190c47e86350e5e0384172898d156202d41218193031205140c387e101be06d20c9c2430e16371c45782e915360bbc2e780b502b503be15c80059382020c4e8825b0c6a001465980e10e16096423988af0a722a6c0bc8b0e81c7270429c89d101061904385847318d622e433486a9188215bc07187e4810303ac4ea407d9d260a6c2be405d938232144e1405980b61224306808301e21e9c3d8888b10ba185c077850d0101009601d802500ea19ac306808311ee235c02d402580760094306808300b2242c1818cf680b3040407d87690d8e1cb4059805d008a0b9403e80b0804b00ec080803701f611f43b4866b0e66183404185a301e2140c12a852714421f340c981cf0476194c02c8589004a1a940fa821703e604fc52d887114c2221431381650c2a153c1cf40258cd6183404180f10852113c1e9837b14ae331c1ab887114c2059c012405980b61224306808301e20d4418483110a8602c439f8925048e231c0cb805903d5067e07b8329010902b61c680ac833b06740cf8601007101c61248bc700e1080637785b50b66089a0f6c1ed0cda07820f6c6ef0b66034c17041e1837e396c1128269150d055e288850f05d6055c40340b98cd202e2034c5ad0d1e01a20ecc59b0cc234ba0dbc4890e0614145ad417f8e062a445e04069849a18aa023c53f0e6a1ae40ec85ab00d2011a0b4c23304dd00a60668028823714d40b4411584b60a640fd40f5898e2762079c54307c20e8422d8e270f8e10fa041c00b050d017614b86c7008901562818e0b04a9004e05e82e080170154005805b0c6a1aaa005c00b0c6a01543ba872d001603d402a87750196140c12a8a210a56122411d811b022a162c02e837903c20d3414a82a5053e03ec02280a3029603cc120824301620ad41418083002606dc0bf82d883c304541bc803b0b4603ac32b808506120c4405881e114a601120f0c4890486155208dc055144208ec12a84890a06002c3ba80cb06a22eec188820b008a02c408d803b0146168c34082628237015423a86850325002e033811b090e002a08dc05b0c6a1aac02a400b80160bfc022400b80160bc4058400b81ea015431a82430d021fcc24f82e50eea23bc23d85290b1a002c50d80fa81eb01543ba863501ea23bc294872681eb1dd43968a210af615dc0c9823b08a2082c1a840998b46360c4648098812b080404a40e584d6046a04cc1db141d01ee1ee826e80ab03dc31a828700aa021403d80990162039412086e30ed629ac17880b3008a140c15a8311017a03d416d888316da0d4442181e11022018412b85390809046e12b806081d305b4418859d1492186c1b0862681cb0264058807b01960a1c2ce8635090e1ebc421876b14d602cc72b804481671dac6a1409983b618d4065828700aa01ec074859d02361bfc04c8045010a121c16b87b119f10266042863f0c7a167407b80f1013219c433984870f922adc57c80e4813302cc31f863d010a167407b80f1090e02643d887c9124a222455b8a4915f210cc0c340b3810a18fc2ce80f701e218d4308876b01660656394872704ae23ba08dc0cb00aa01ec31a828701d2) (ReplayFast.packedGroup 6 0x2bcc39b873b1b5e372c05c81890486028c1278d9d16da009c044840080bb0bc4128813d00220d12027c18b0e75011e0c08703115e2a6c45b8a37116223d44bb89a70536093c07a8265137e356c2cd8a9f152e05dc1084015856a357c0644005801a001400a804703e632cc2d38e0f0d19011e0068005002a011c027815b001a001400a80e1008d013e0068005002a011c38588af15361a6c0068005002a011c06f870a808f23d44e084fd090226244bb819b1d220a6c385805d020622c445781d708122a6c02782b71ac5005600a804703e603840adc29b12f20a4441040e18e06037e4578a9b0331011e00a8005001a1c2c4578a9b008e169c02bc0b5001a2c3c1658178808f0054006870b115e2a6c5878309000a127c097802d076e060438588af153622dc51b80b90e1622bc54d85cf016a056c0c488b115e22bcc00f88b9188222dc62b805718d60a440238ce7170e2bf45aa4057902a2bc4579801f0e6a36bc1218b8705de037c0eb805681bf2bc451240bf829e09641c68237017e130206eca9b0b9e02d40ad8539030501be37885ad0dfe01ba05cc0b50316262c0de87b4802b001400688f5131225dc74885a7053606ac38588b115e62e1c0538015137d029e38588af1536173c45b8a3711622bc457e859b153e1ed40bb8187038619043ea4015854a099403180dd05361c2c45888f506322b5c6d380b8800b003415a8d5f1106032400281f31c6a0382002c00d0622094414181a9056a357c064819b11061c2c45b8c5701c21c2c4578a9b1162221c1888251050606a406280051cc6005452880df014d0016006849f02f61c2c4578a9b056a39742cc85b10b5e034c1348d23000a1cc2070c31105e20a9415c84f10696398c5508221195a03820cdc9c109fa25dc3c88a508193094415a831105e222cc5f980d71542371422c84c1005a0e3406441219afe05aa08fc9c109fa12044bb85ed14a22f8408f812080d321cc2d680e100d2095c0f0806083071ef40c1848d05de0f3c10c8c5f144900462448505002105ee38588af153622c4443896312ce2f3c32d84c5190a18dc05a853902fe03f20aec25d0dc205460768730821f092c4f68bf3015e043a014c259005105360928126828322c457886370bda0912010c98f12de262c3308020827b04f4014c2f1005211640a6822e827b0bc4135825710e601840df823902a207b2014c2f10e5e1164014824d0c4a0944112828281eb1c0c4588aa515e2270c4cc819b12ee28e425680ed1c61037612c809b829e12e425e8415017d025646d81e480f726ac4b98345113900361dd800d01ba1db4637807b0ab2273c07a89d5012a26045b389d9116222bc57886811826264c04d896c812b03744d889d90c6e1db417f80a511ba0fec14f809d027e1dec5b28a5b132621c443c83cf110a1ebc55b8a5106fe06b413e407b801a037473180f9027a1c0c45888b7115e221c62b8a37153601ec4bd872512f222ec06188fb1ac62944322809480f731bc4578a9b1162221c731876d02821214481825500f5050645b8a37116233c40e989c9131a1ed4188825102c202ec149413d9a9625f414d813c814b09541e1400d81ba03e40068559077627644c089d516ce01562ce88b1115e2bc43408c1313260ae44b6400d8776037407c80a51d361db414a877b02821234102800d0e06140c458817b02ba2a946c0838900a902961dd80a48377150c7248207061206141df869c814b050406e848d01f204f40f581bb0e12140c51088b102f61e540ae81cf014904f64d6897d13a2386409e4141877605020f9c29d03f505063b68141052a1dec12a80f901ba3a6c38188b1115e221c54d820503e6003638188b1154a00340bd42058e0622bc54d88b1110e25ec6d688bb12de23ec6b182bf14a105061dd80dd01f2050438488af153622c4443825503d607ce242807b903e2f3c262853300f507ae07c80dd0e1222c4552876d02f606ec006c1eb001a23ec16789671d26022a0f5c6e10486074c4c682f105721cb44b386350e61074e31b8204801b003447d8d1a801b1b84121800c83771c244578a9b1162221c4bd8dad0e4a030c47d8d6314a2082404ac11f057e074c04a417b915e26ac13f89730b3a1a04102414184aa352c4be813d0776274209ec76d0b3a24cc00c8243054a263c384896905e222c40a5872d15e2340a052c0a5049e085206ec1f103aa1db429382d1054e0504637817b0376133c06e81f31a3e1a7c4e780f5091a18dc3d38da504da28ac51b837b03522f8450484b9027e058409e41bb98de06ec34f89cf01ea0c144d141bb98de07d413181ba82f707540a08c6f03e21db429382d113b224044e8898f13960a3c24684cf01ba09bc0bd88ef1b75050615381f103aa1db429382d1055207ac167814112da347c34f85e5130105061558703153a05020f5c2a705623a5c0f5870285630a9c0f8876d0a4e0b4438481eb1a3e0abe34f814683d722bc54d82a9054e07c43b6852705a207540a082ab055e1cb418181ea855f322c0f5c2a5115e2a6c0a087bd11621bfc0f5837b01c6035c26082ad923a02a462642ab8d3a32cc43180c285530a9c0f8897d091a1db429382d1131e090c0ea89d10b3a22fa153c52707850a3e4ec89d1133e058c4e541f18eda149c16881d5029e06546dd81f10f6623bc05f83a284db)))) (q (q (ReplayFast.packedGroup 6 0x3104246825f0a66133408582b510a6041c32b827701ae18d41d6817f04123784550865508c61cac211821d05ca31c41218136803b000c00cc00d09f2103a006cc4b0dfa1d5c18e874906da16f43ab82a5063a312c37e8749058e17fc5648107038e0a345c0834f027218c420b88ee800b2bcc42c8267090a2eba001c00505fe003400189c713b223741fd809d027e00bc4d88703036e030c45889d5154a0064023801d0c6a2ddc397401985fe39340728018805f0fec09f829f11ba0bfc05580c313aa08044398459154214040f181e90cda01da00ccc3d0e5e18d400e40058006260400689d916ce00bc00289d50c6e00742ac8054800b003400189c713022d9c4588aa5005e26c450a8af30536276448480211326387434f8b87054a00640028265003900be0068003138e26045b388b9188222dc62b88b115e20a6c4ec8909093e012c4ea80d901aa18dc60985ed01860dec00e896d028a0154371803504b200bc2608c8b0559012e0018981053600344e389d9002a387434f804b04b2053c02b80ad003a18d4397802f072223ba02bc25900c6026a025c98116ce22e462088af0f7a22dc51b8c5711622bcc578829b12120604025848d02560e6c02089cf0b362cc453e83a70235010662683cd025e0c6c25840359a92012c47d84370eee0474409825308ca0e2a00cc0a301da2b42002c9b111622a945788909075e021c4d14003800600344e1800504920a7c00c803512d21c0c14e88af153601044e88933090a1abc6a58e67039a2d4a020c003000a0fec01a829f0032237417f800d008e272c2cd8401091a01746a54035800a0fec17f8e4d00060a7c00c813f187a272c381859b08ee22bc3d786350e5e2a846a54005801a000c4e1890112fa2d9c14d88b1115e2a945798857153600144b48ce90b4e052c15a80bd1abe00d44e8817d128618f41bd81df0dc601044d680c50982140c59a825880832d9c4588aa5053604340b540358042032424c4005801a000c4e1897d16ce22bc54d8181054a006400289d10b3a1ebc01a82b90d5e352c39d848d04b20c2404f83bf092e018a01ac9d1115e2a6c45b8a371162221c73189cb032609e4367808f040603a409181c2800b000c152801912fa00144e5859b0802352c24684850006272c00689c316ce22dc51b859b1c4a22c45798af105362cc44578a9b005a2c3c020825911de00d41c8802e808312340108259131e1cbc5c381890c6a08a2002c00d000603844e14003800600141fd813f001a0104006800507f604fc0018249053e1bfc06189c10a7a394c47340418186270453b89c8804f2a8422c4003800a0a7c1fd88dd05fe00340138041008e015c38188b1115e22e45788a9b1882000c2e780b5157e05b418480dd00ba01843c6828880c301b427785e900f20a2202ec2ff0156096422c405787f604fc46e809d05fe00344df8d5b12c6166c14e8be70e1618d445888af0e5e2a9454d850302e2240c12c4047853e0924023820b00ee291c61140478b5a01b4336816f09dd010601382b3000a237404e829f07f60bfc7268153187a010438188b1115e22e45788aa515361ef462080030b9e02d40af816d058603741178047015e077429988211352121c0e088c509520d6421d404785fe00b405f8070808323741fd8153187a0bfc726813f001a26fc23b88210c6a14cc2a1872f045e077412c80ae804f001400680270e0622bc54d800504920fec036803f001a015c4c4403f86220a0a013c3fb027e0bfc7268153187a009c4c4898b0cc2184c23b86350251009e1888041021d00861788311056a09444598bf30506071401f8088800b0034002870311622bc45528af3110e009c023802103e6169c00f80690622094403d8283035201746d68a5112f501764588af315e207cc00f8aa502823a4c4b3808b0fb6052c370825d108e055a010c00d000a009c0238703115e2a6c45b8c5711620174731827900c202d43678021016e0624418829b01a5008600680050e0622bc54d8027008e017445b8c571cc609e40308e670d9e02d445880210312029c41880d280c30a941788311056a220c066834b09e201841108257175a1aca02ec1810e0622bc54d88b10b920ae405a805d0b9e05b441880d30536029e38188af153602d42e7816d106222c45798aa515e2007c05380b881a725ec1348286817326ac50380ef050d017605b898d184205044b740478e0622bc54d88b718ae22c44438af315e223d44e08977134e047c14d8120804f0034002870311622bcc5528af1115e009c0f985a7003e011c03482f106220ad412888b317e60a0c02e81c5007e02240088dcb0c25022606880cd01a608bc003887300c216cc3158451004501a60f98e0f0fa2256c4b78c0d0146057202ec2b500d214e402e4069819a01a202ec8af153602d40c8404795e62bc40f9801f12ee269c4b180a30296022c33186e102a229d2013c00d000a1c0c45782a5008e017454d8199030222dc51b80b5004e02dc2e7815f0a82022414d89790f16049c09287b481130a6c4b94027801a001415280470e0622bc54d80b500ba22c45788aa50332000c0c08af3004e00842e7815f0a8202240538daf12f21e2c0a68a96814f090c6bf80a31c220b9c0c6408992e626a45c380a6804300844c240278e0622bc54d80b511622a940cc88b7146e) (q (ReplayFast.packedGroup 6 0x1d5c625802d008a052c006808300ce17044388093091a069c340810b056a02c2006c0930e6603dc00080fb02e6156402d81310a0a02c414b82431559001e00180f700fe021400383fb027e003404180cb00ce2f5c5e4400d80060214003800107f60bfc03f8047007619842cd80f7000203ec29e8737119222040b3816504ea389410c40078006011404280f7000203ec03f80070576032a003c003000204b40108085056a02f412882f1008a03dc03f80070076005402d850500222cd443288570092231c0dd40078042074400a805a800300040068007002e03ac1dd8c6f0046294c00e401998de2792006c007000208f4152801b002e00343b5848d003231bc00e82ff177623dc10d833b1362082c485806b196a18044d1401d8002007424680850d3e22fc4c0401b8ed611b418e8ca3034d006601e88f7022639e44d889811a7e271a009c5430a0a1c245748783022d00360118000800f003400082a5000e007400c801718de004c0808023091a0284012898b133601ac00d4025800e003400c8001002e004c08080230142123463782a50e66009433587d300d600aa012c007001a006400080170026040401180a118de007415282851306294c00dc0a1047a07d412180308027000400b8007054a003411e876b0046123400989bf1352339c282801b1336180459288ef15de0c2456280e70119004e000800d000e006401180170e66004c21582310f95005e152823d0bea0092009c00d003200040118013004e058c00b402780020a9411e80258ed600944778651012e1c9a012c76b0c95008e3b5802e8033000400e876b0c8e008c32b80190329008e1dd8647003a08f43b586d900be11045db8b170dce1bbc2da85a910c20c040e4401d854a0bc41888aee8033003400083bb06d6044c0038019076e184c01a89a68033003400083bb0c8e0dac0898007054a08f43b58017196a3234105834d11de11e401a8994802f180430989988027184c4e0400d800e016c000803d00ce08f43b58181054a003401d810900e630f411181f7002e0c6c58a834c801b0a942438001007a032c005823d0ed6172433588d7004a01d40ed8601164a23bc577835506120c441058925016232d4121890b06760112003c8f70003000c00080190109000600180070196020c006849f054a000401d859b0302004c246801d0eda1dec0588023054e0112011c0cb010601fc01d8661008100762a180cb010601fc01d873301ee067c2ad8bd3034a21341c088c703fe221c0324013893e000c03f81f101ee076c2ad8bc9109a0e0446380fd0039001e006800300fe000401d86610e6603c40c0800703aa03dc0ed80130e6e232446588751102315c52f8161004618d4439828101b6166c021820f0b7d008e01480bf0152053c12c8b290e5e23bc63f823300460e4421386e708861dba009c003001a075407b8001000e0edc03f803b0cc2166c246860f096608b446488c7119605841d483a710ea215c62b8d6910b212340ea81db054a0904009804505fe393467180268027090424f80f10486014c12d80b1027e20cc1788311018e004c0da872e801b000c03f8001007619842cd805b090e00dc04180cb001a000c02d807f000200ec33080370106032c24382a50b3606043b6877b016200e405280450083090c67887bb04da21fc1d481b1035e070c0d940398a86016412180f9008900de001805b090e01fc000803b0cc2166c07883bb01ee076c0e88c4f027a0e9c058873703b2232446588cd048e21d4622888118ae31043bf8cf314be010c1a3811c805b0bfc11f400d81ee074404c4007800600ec03f8075005a016c1dd80f703b61ea2000c003000200340428007059e085a003c007054a09940ba86ff0072038c06b87150372068c15c84f900821774037400780020a941328003001a021415c80b103b603dc078807f00b6063c2438037154a12a404e88dd008a090c0034037918e013a000c2cf000601d461e80450eda0a943bd80b1048607bc042807f0776020c065806706e200dc0f8848d1b4a03cc136837d000100de02d818f1cfd00d6309848912ee26fc4cc8e911312166c2088ce50f4e09845f5402b92f600ac4ce4031891231bc42c87af10fe22c4438870900620a6c4b8897914ba2ef409f8161033900c614d897a804b0094065402f832a194c48580e5164d00ae1c3807c803b221c262400795e22a9442c8cf315f20252001c00501f2000c002820d00a2024c00380ff04e1001e0018005053e29b40f38050800b000c09a87570e66007408a8007005631bc13d802f046a090c002855913c90016001813500561d5c003827b005e08d4121801d18de045413b8dbb0a4e0b944778423000a1e02017c02b00061d5c00386fd063a1d243a78551189500ae00e80070006312c37e8757063a1d2432b8135022a024c39983e702e6156438488b7115e28dc3de800901ce00dc0158533022a166c5868a5f0736058401882930516163a004c9bf1a7e26a2003c00318961bf43ab831d0e92114409a801d022a024c3328009000e042c38482b5115e00bc246821e805f000c09a801d022a07bc38488b9188222bc4588aa515e21d5c18e80090126084c246825f044e000c62586fd0eae0c743a484510cca001c0f785c9003a002409a81150e1222c45788213115e1ef455280931172) (ReplayFast.packedGroup 4 0x7cc38688b1116e2bc45528af31056052400f800912e625c42448ba5070e00cc234804d0951002638688b115e2052445b8ad315e616740a580910012170c4ca8b87070a002a004c70d11622bc40a488b715a62bcc2ce80910296170c4ca85c10b9a337c1c2837d03f208ac0ef825b0fd9001e003800904920a7c006876b02d20dcc0d082a3084a09c2006c2ff0ed6338c196400b827600cc3f78dda8013001c3b5801100120bc418882b504a200fc05d888305260da41a881330476072a004c00d0022002c003876b0002004c18e88f71c7204d4565848d0cae04546378709001222c445b88af03fa216451b87bd0efa09d452f8a7d0181004e0008015002627544c08111055d00564b189c112ee3a4414c81468027000429a85a712de263408a831911ce19cc33881848023002c003876b11ee39e4323800d02aa123400080111212271c4c08111136225b44c9869f0a6a052c282870d04e622c4457838710ae35543de81428023000463680010b4e25bc4c281150025003601180068017001c01e804500ce003400380f7001602c415a88f7017a016c2828b350c3e2172006c007001a002c058400d8ed60bc418882b5019a0344485811901660d4411d80e48017001c47b805b090e000407d814b007a002c3408bd0800f000c00080fb000e))) (q (ReplayFast.packedGroup 3 0x2c2004c0070776000400480fb008a016c0338297000e2d5c058800101f6121c0a582430d0210c2004c023000e0004004800b022a00344b6895f02b207bc244877d00310036004800100160454003800f001a0202007c0eb13610036048800b826a2602004c007000207cc004896712be167424489e516ae1df2004c00103e6001c5ab8009135625ec4c6814b0486366a004c00716ae00040f986a7000e158400483b70e1a22c44578af1154a2bcc0a4801f001625cc4b78489174a0f3c007850d019e16742a182a1032d002e38688b115e20524579859d029602442e185c1130a18f41218b871a9235dc08e40098002) (q (ReplayFast.packedGroup 2 0x1c3b680010006149c168800501f6011408280b1048623dc03f85e503e1001600188f70009000e00383bb0012000c02d8045000203ec03f80070eda032c0338c1310e2002c04281ef0ab21a0413d80b08017000c03f800101f6032c6098871110a0dc452881a9090e000407d8c1310e232ec3408241007e) (ReplayFast.packedGroup 0 0x701f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2174530 : (runProg 6 (evenMask 217) (s2174530,get4 s2174530 0) p2174530).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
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
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h11 h12 h32 h43 h44 h50 h52 h58 h59 h61 h64 h91 h96 h114 h122 h125 h126
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u75 := (R u11 Z474 11)
  have u9 := (R u43 (R u12 (R u11 Z478 11) 12) 43)
  have u15 := (R u43 (R u12 (R u11 Z481 11) 12) 43)
  have u27 := (R u43 (R u12 (R u11 Z484 11) 12) 43)
  have u76 := (R u12 Z527 12)
  have u107 := (R u43 Z2170 43)
  have u57 := Z2912
  have u121 := Z2913
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have good : Claims4 f s2174530 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3591,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z1124 7),(R u6 Z1909 6),Z2692⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3787,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1321 u122 122),Z2060,Z2836⟩,⟨⟨(R u70 Z679 70),Z3931,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u126 (R u96 Z1522 96) 126),(R Z2328 u125 125),Z3052⟩,⟨⟨Z951,Z4062,Z951,Z951⟩,(R u50 Z1699 50),Z2469,Z3322⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3645,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1163,(R u70 Z1949 70),Z2730⟩,⟨⟨(R u12 Z434 12),Z3833,(R u12 Z434 12),(R u12 Z434 12)⟩,(R u91 Z1403 91),Z2126,Z2856⟩,⟨⟨(R u1 Z800 1),Z3970,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u96 Z1570 96),(R u126 Z2363 126),(R u126 Z3198 126)⟩,⟨⟨Z1000,Z4110,Z1000,Z1000⟩,(R u43 Z1751 43),(R u57 (R u50 Z2497 50) 57),Z3375⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3696,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1216,(R u71 Z1988 71),(R u50 Z2765 50)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3875,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,Z1440,(R Z2168 u122 122),Z2889⟩,⟨⟨Z847,Z3999,Z847,Z847⟩,(R u96 Z1627 96),(R u43 Z2393 43),Z3243⟩,⟨⟨Z1041,Z4142,Z1041,Z1041⟩,(R (R Z1820 u44 44) u52 52),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3443⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3749,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1283,Z2023,Z2811⟩,⟨⟨(R u6 Z641 6),Z3907,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1479 u125 125),Z2276,(R u57 Z2927 57)⟩,⟨⟨Z898,Z4039,Z898,Z898⟩,(R u1 Z1653 1),Z2435,(R u96 Z3300 96)⟩,⟨(R u70 Z1086 70),Z1866,Z2628,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3603,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1132,(R u6 Z1918 6),(R Z2696 u114 114)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3805,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u91 (R Z1369 u75 75) 91),(R u57 Z2070 57),Z2840⟩,⟨⟨(R u71 Z726 71),Z3937,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1534,Z2333,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R Z974 u52 52),Z4082,(R Z974 u52 52),(R Z974 u52 52)⟩,(R u50 Z1710 50),Z2474,Z3328⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3654,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1184 u32 32),Z1958,Z2745⟩,⟨⟨Z457,Z3840,Z457,Z457⟩,(R u91 Z1410 91),(R (R Z2141 u44 44) u58 58),Z2862⟩,⟨⟨(R u1 Z809 1),Z3981,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1575,(R u126 Z2369 126),(R u126 (R (R Z3206 u122 122) u125 125) 126)⟩,⟨⟨Z1004,Z4117,Z1004,Z1004⟩,(R u43 Z1763 43),(R u57 Z2505 57),Z3382⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3712,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u121 (R u91 Z1246 91) 121),(R u71 Z1999 71),Z2782⟩,⟨⟨Z612,Z3883,Z612,Z612⟩,(R Z1451 u61 61),(R u43 (R u11 Z2185 11) 43),Z2898⟩,⟨⟨(R u50 Z858 50),Z4005,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u96 Z1632 96),Z2410,(R Z3259 u125 125)⟩,⟨⟨(R Z1051 u69 69),Z4153,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1828,Z2594,Z3483⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),Z3760,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15)⟩,(R Z1293 u58 58),Z2034,Z2815⟩,⟨⟨(R u6 Z650 6),Z3915,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1487,(R Z2302 u61 61),(R u121 Z2937 121)⟩,⟨⟨Z911,Z4044,Z911,Z911⟩,(R u65 Z1673 65),(R (R Z2456 u44 44) u64 64),(R u126 Z3304 126)⟩,⟨(R u70 Z1095 70),(R Z1877 u5 5),Z2643,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u71 Z1146 71),(R u6 Z1925 6),Z2704⟩,⟨⟨(R u65 Z399 65),Z3823,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u91 (R Z1373 u75 75) 91),(R u57 Z2081 57),Z2845⟩,⟨⟨(R u12 Z752 12),Z3946,(R u12 Z752 12),(R u12 Z752 12)⟩,(R u96 (R u91 Z1561 91) 96),Z2342,Z3095⟩,⟨⟨Z978,Z4087,Z978,Z978⟩,Z1730,Z2484,Z3337⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3663,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u96 Z1191 96),(R u7 Z1968 7),(R Z2751 u125 125)⟩,⟨⟨(R Z473 u76 76),Z3859,(R Z473 u76 76),(R Z473 u76 76)⟩,(R u96 Z1419 96),Z2147,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u65 Z828 65),Z3987,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u96 Z1615 96),Z2377,(R u126 (R Z3210 u122 122) 126)⟩,⟨⟨Z1022,Z4122,Z1022,Z1022⟩,(R Z1796 u107 107),(R u121 Z2529 121),Z3388⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3718,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u121 (R u91 Z1255 91) 121),(R u71 Z2004 71),(R u126 Z2793 126)⟩,⟨⟨Z622,Z3896,Z622,Z622⟩,Z1460,Z2261,Z2904⟩,⟨⟨Z872,Z4009,Z872,Z872⟩,(R u96 Z1637 96),Z2418,(R u126 Z3291 126)⟩,⟨⟨(R u6 Z1060 6),Z4158,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1846,(R (R Z2615 u52 52) u59 59),Z3501⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3775,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1297,Z2042,Z2820⟩,⟨⟨(R u70 Z664 70),Z3921,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u126 (R u96 Z1511 96) 126),Z2307,(R u121 Z2944 121)⟩,⟨⟨(R u91 Z929 91),Z4051,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u65 Z1681 65),(R (R Z2460 u44 44) u64 64),(R u96 Z3308 96)⟩,⟨(R u70 Z1103 70),Z1886,Z2678,Z3551⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3639,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1153 71),(R u70 Z1941 70),(R Z2725 u61 61)⟩,⟨⟨(R u65 Z412 65),Z3828,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1390,(R u121 Z2107 121),Z2850⟩,⟨⟨(R Z787 u76 76),Z3958,(R Z787 u76 76),(R Z787 u76 76)⟩,(R u96 (R u91 Z1565 91) 96),(R u126 Z2358 126),(R Z3100 u122 122)⟩,⟨⟨Z990,Z4105,Z990,Z990⟩,(R Z1745 u114 114),Z2488,Z3353⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3670,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u96 Z1200 96),(R u7 Z1976 7),Z2756⟩,⟨⟨(R u12 (R u11 Z533 11) 12),Z3863,(R u12 (R u11 Z533 11) 12),(R u12 (R u11 Z533 11) 12)⟩,Z1431,(R Z2164 u122 122),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u65 Z835 65),Z3993,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1622 96),Z2385,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z1034,Z4136,Z1034,Z1034⟩,Z1800,(R u50 Z2547 50),Z3434⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3733,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u121 Z1261 121),Z2016,Z2807⟩,⟨⟨(R Z631 u69 69),Z3901,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1471,(R (R Z2272 u76 76) u107 107),Z2909⟩,⟨⟨(R Z894 u114 114),Z4032,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u1 Z1644 1),(R Z2430 u107 107),Z3295⟩,⟨⟨(R u6 Z1073 6),Z4164,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1850,Z2623,Z3510⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3782,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1317 u122 122),Z2049,Z2829⟩,⟨⟨(R u70 Z673 70),Z3927,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u126 Z1516 126),Z2324,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z937,Z4057,Z937,Z937⟩,Z1687,Z2464,Z3318⟩,⟨(R u7 Z1116 7),Z1895,Z2682,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3593,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u7 Z1127 7),(R u6 Z1912 6),Z2693⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3789,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u91 Z1349 91),Z2061,Z2837⟩,⟨⟨(R u71 Z714 71),Z3932,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u126 (R u96 Z1523 96) 126),Z2329,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z952,Z4078,Z952,Z952⟩,(R u50 Z1701 50),Z2470,Z3324⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3651,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1164,(R u70 Z1950 70),Z2732⟩,⟨⟨(R u12 Z437 12),Z3835,(R u12 Z437 12),(R u12 Z437 12)⟩,(R u91 Z1405 91),Z2135,Z2857⟩,⟨⟨(R u1 Z804 1),Z3972,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u91 Z1571 91),(R u126 Z2365 126),(R u126 Z3200 126)⟩,⟨⟨Z1001,Z4112,Z1001,Z1001⟩,Z1752,(R u57 Z2499 57),Z3376⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3707,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u57 Z1223 57),(R u71 Z1993 71),(R u50 Z2766 50)⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3880,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,Z1442,(R Z2169 u122 122),Z2890⟩,⟨⟨(R u50 Z849 50),Z4000,(R u50 Z849 50),(R u50 Z849 50)⟩,(R u96 Z1628 96),(R u43 Z2394 43),Z3245⟩,⟨⟨Z1043,Z4143,Z1043,Z1043⟩,(R (R Z1823 u44 44) u52 52),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3445⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3756,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1290,Z2025,Z2812⟩,⟨⟨(R u6 Z644 6),Z3908,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1480 u125 125),(R Z2297 u61 61),(R u57 Z2928 57)⟩,⟨⟨Z899,Z4040,Z899,Z899⟩,(R u1 Z1656 1),Z2437,(R u126 Z3301 126)⟩,⟨(R u70 Z1089 70),Z1869,Z2630,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3610,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1139 71),(R u6 Z1920 6),(R Z2699 u114 114)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3806,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u91 Z1370 91),(R u57 Z2072 57),Z2841⟩,⟨⟨(R u71 Z727 71),Z3938,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1549,Z2334,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R Z975 u52 52),Z4084,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1715,Z2476,Z3331⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3656,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1187 u32 32),(R u7 Z1962 7),(R Z2747 u125 125)⟩,⟨⟨Z466,Z3841,Z466,Z466⟩,(R u96 Z1412 96),(R Z2142 u58 58),Z2863⟩,⟨⟨Z814,Z3982,Z814,Z814⟩,Z1576,(R u126 Z2371 126),(R u126 (R (R Z3207 u122 122) u125 125) 126)⟩,⟨⟨Z1009,Z4118,Z1009,Z1009⟩,(R Z1769 u3 3),(R u57 Z2506 57),Z3384⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3713,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u121 Z1249 121),(R u71 Z2000 71),Z2783⟩,⟨⟨Z613,Z3884,Z613,Z613⟩,(R Z1453 u61 61),(R u43 (R u11 Z2188 11) 43),Z2899⟩,⟨⟨(R u50 Z860 50),Z4006,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u96 Z1634 96),Z2411,(R Z3260 u125 125)⟩,⟨⟨(R Z1053 u69 69),Z4154,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1833,Z2606,Z3491⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3761,(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1294 u58 58),Z2035,Z2817⟩,⟨⟨(R u6 Z651 6),Z3916,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1505 u32 32) u62 62),Z2303,(R u121 Z2938 121)⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4045,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R u65 Z1675 65),(R Z2457 u44 44),(R u126 (R u96 Z3305 96) 126)⟩,⟨(R u70 Z1099 70),Z1881,Z2644,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3632,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1148 71),(R u70 Z1935 70),Z2712⟩,⟨⟨(R u65 Z402 65),Z3824,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u91 (R Z1374 u75 75) 91),(R u121 Z2096 121),Z2846⟩,⟨⟨(R (R Z763 u15 15) u32 32),Z3948,(R (R Z763 u15 15) u32 32),(R (R Z763 u15 15) u32 32)⟩,(R u96 Z1562 96),(R Z2353 u62 62),Z3097⟩,⟨⟨Z981,Z4089,Z981,Z981⟩,(R Z1742 u114 114),Z2485,Z3339⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3665,(R u12 Z161 12),(R u12 Z161 12)⟩,Z1193,(R u7 Z1971 7),(R Z2752 u125 125)⟩,⟨⟨(R u12 (R u11 Z528 11) 12),Z3860,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,Z1428,Z2152,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u65 Z830 65),Z3988,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u96 Z1616 96),Z2382,Z3211⟩,⟨⟨(R Z1025 u5 5),Z4132,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1797 u107 107),(R u121 Z2531 121),Z3390⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3719,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u121 (R u91 Z1257 91) 121),Z2005,(R u126 Z2794 126)⟩,⟨⟨Z625,Z3898,Z625,Z625⟩,Z1462,Z2263,Z2906⟩,⟨⟨Z873,Z4010,Z873,Z873⟩,(R u96 Z1638 96),Z2422,(R u126 Z3292 126)⟩,⟨⟨(R u6 Z1063 6),Z4159,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1847,(R (R Z2616 u52 52) u59 59),Z3505⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3776,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1301,Z2043,Z2821⟩,⟨⟨(R u70 Z667 70),Z3922,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1512,Z2311,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z931,Z4052,Z931,Z931⟩,(R u65 Z1682 65),(R (R Z2461 u44 44) u64 64),(R u96 Z3309 96)⟩,⟨Z1105,Z1889,Z2679,Z3563⟩⟩⟩,⟨⟨⟨⟨Z35,Z3641,Z35,Z35⟩,(R u71 Z1155 71),(R u70 Z1944 70),(R Z2726 u61 61)⟩,⟨⟨(R Z417 u75 75),Z3829,(R Z417 u75 75),(R Z417 u75 75)⟩,(R u12 Z1391 12),(R u121 Z2109 121),Z2853⟩,⟨⟨Z792,Z3962,Z792,Z792⟩,(R u96 (R u91 Z1566 91) 96),Z2360,(R Z3101 u122 122)⟩,⟨⟨Z992,Z4107,Z992,Z992⟩,Z1746,(R u57 (R u50 Z2490 50) 57),Z3359⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3680,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u96 Z1204 96),(R u7 Z1977 7),Z2757⟩,⟨⟨(R (R u12 Z553 12) u44 44),Z3864,(R (R u12 Z553 12) u44 44),(R (R u12 Z553 12) u44 44)⟩,Z1434,Z2165,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u65 Z837 65),Z3994,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1623 96),(R u43 Z2387 43),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z1035,Z4137,Z1035,Z1035⟩,Z1803,(R u50 Z2551 50),Z3436⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3735,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1269,Z2017,Z2808⟩,⟨⟨Z633,Z3902,Z633,Z633⟩,(R Z1476 u125 125),(R (R Z2273 u76 76) u107 107),Z2910⟩,⟨⟨(R Z895 u114 114),Z4034,(R Z895 u114 114),(R Z895 u114 114)⟩,(R u1 Z1647 1),(R Z2431 u107 107),Z3296⟩,⟨⟨(R u6 Z1074 6),Z4166,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1851,Z2624,Z3512⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3783,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1318 u122 122),Z2051,Z2833⟩,⟨⟨(R u70 Z674 70),Z3928,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u126 Z1517 126),(R Z2325 u125 125),(R u121 Z3036 121)⟩,⟨⟨(R u91 Z939 91),Z4058,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1693,Z2465,Z3319⟩,⟨(R u7 Z1118 7),(R Z1900 u69 69),Z2683,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z3596,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,(R u7 Z1129 7),(R u6 Z1914 6),(R Z2694 u114 114)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3801,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u91 Z1350 91),Z2064,Z2838⟩,⟨⟨(R u71 Z720 71),Z3933,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u126 Z1525 126),Z2330,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z972,Z4079,Z972,Z972⟩,(R u50 Z1705 50),Z2471,Z3325⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3652,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1170,(R u70 Z1951 70),Z2736⟩,⟨⟨Z440,Z3837,Z440,Z440⟩,(R u96 (R u91 Z1406 91) 96),(R (R Z2138 u44 44) u58 58),Z2858⟩,⟨⟨(R u1 Z806 1),Z3974,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u91 Z1572 91),Z2366,(R u126 Z3204 126)⟩,⟨⟨Z1002,Z4114,Z1002,Z1002⟩,(R u43 Z1754 43),(R u57 Z2502 57),Z3378⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3708,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u57 Z1225 57),(R u71 Z1994 71),(R Z2777 u62 62)⟩,⟨⟨Z609,Z3881,Z609,Z609⟩,Z1445,(R u43 Z2181 43),Z2896⟩,⟨⟨(R u50 Z854 50),Z4003,(R u50 Z854 50),(R u50 Z854 50)⟩,(R u96 Z1629 96),Z2396,Z3257⟩,⟨⟨Z1045,Z4144,Z1045,Z1045⟩,(R (R Z1824 u44 44) u52 52),(R (R u50 Z2566 50) u58 58),Z3446⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3758,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1291 u58 58),Z2028,Z2813⟩,⟨⟨(R u6 Z647 6),Z3911,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1481,(R Z2299 u61 61),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z902,Z4042,Z902,Z902⟩,(R u1 Z1659 1),Z2444,(R u126 Z3302 126)⟩,⟨(R u70 Z1091 70),(R Z1874 u5 5),Z2641,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3611,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1142 71),(R u6 Z1923 6),Z2700⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3811,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u91 (R Z1371 u75 75) 91),(R u57 (R u43 Z2076 43) 57),Z2843⟩,⟨⟨(R u71 Z732 71),Z3941,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R (R Z1555 u15 15) u27 27) u32 32),Z2336,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z976 u52 52),Z4085,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1721,Z2482,Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3658,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1189 u32 32),(R u7 Z1965 7),(R Z2748 u125 125)⟩,⟨⟨(R Z468 u76 76),Z3854,(R Z468 u76 76),(R Z468 u76 76)⟩,(R u96 Z1414 96),(R (R Z2143 u44 44) u58 58),Z2869⟩,⟨⟨(R u65 Z821 65),Z3983,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u91 Z1578 91),(R u126 Z2372 126),(R u126 (R Z3208 u125 125) 126)⟩,⟨⟨Z1013,Z4119,Z1013,Z1013⟩,Z1775,(R u121 Z2525 121),Z3385⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3715,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u121 Z1251 121),(R u71 Z2002 71),(R u126 Z2787 126)⟩,⟨⟨Z616,Z3885,Z616,Z616⟩,Z1456,(R (R (R u43 Z2191 43) u44 44) u59 59),Z2901⟩,⟨⟨(R u50 Z863 50),Z4007,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u96 Z1635 96),Z2412,(R Z3261 u125 125)⟩,⟨⟨(R Z1056 u69 69),Z4155,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1837,Z2610,Z3498⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3762,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1295 u58 58),Z2038,Z2818⟩,⟨⟨(R u6 Z653 6),Z3917,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u96 Z1508 96),Z2304,(R u121 Z2942 121)⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4047,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,(R u65 Z1676 65),(R (R Z2458 u44 44) u64 64),(R u126 (R u96 Z3306 96) 126)⟩,⟨(R u70 Z1100 70),Z1883,Z2645,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3633,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1150 71),(R u70 Z1938 70),(R Z2721 u61 61)⟩,⟨⟨(R u65 Z403 65),Z3826,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1375,(R u121 Z2098 121),Z2847⟩,⟨⟨(R u96 Z775 96),Z3952,(R u96 Z775 96),(R u96 Z775 96)⟩,(R u96 Z1563 96),(R Z2354 u62 62),Z3098⟩,⟨⟨Z984,Z4102,Z984,Z984⟩,(R Z1743 u114 114),Z2486,Z3341⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3666,(R Z164 u3 3),(R Z164 u3 3)⟩,(R u96 Z1194 96),(R u7 Z1973 7),Z2753⟩,⟨⟨(R u12 (R u11 Z529 11) 12),Z3861,(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,Z1429,Z2156,(R Z2882 u52 52)⟩,⟨⟨(R u65 Z832 65),Z3991,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u96 Z1617 96),(R u43 Z2383 43),Z3231⟩,⟨⟨(R Z1027 u5 5),Z4134,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1798 u107 107),(R u121 Z2532 121),Z3432⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3721,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u121 (R u91 Z1258 91) 121),Z2011,(R Z2802 u114 114)⟩,⟨⟨(R Z627 u69 69),Z3899,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1465,Z2266,Z2907⟩,⟨⟨Z876,Z4013,Z876,Z876⟩,(R u96 Z1639 96),Z2424,(R u126 Z3293 126)⟩,⟨⟨(R u6 Z1069 6),Z4161,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1848,(R Z2617 u52 52),Z3508⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3778,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1307,Z2045,Z2823⟩,⟨⟨(R u70 Z668 70),Z3923,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1513,Z2317,(R u121 Z3026 121)⟩,⟨⟨(R u91 Z933 91),Z4054,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u65 Z1684 65),Z2462,(R u96 Z3310 96)⟩,⟨Z1110,Z1890,Z2680,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3642,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1156 71),(R u70 Z1946 70),Z2727⟩,⟨⟨Z421,Z3830,Z421,Z421⟩,(R u12 Z1395 12),(R Z2112 u107 107),Z2854⟩,⟨⟨(R u1 Z795 1),Z3964,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u96 (R u91 Z1567 91) 96),(R u126 Z2361 126),(R Z3102 u122 122)⟩,⟨⟨Z998,Z4108,Z998,Z998⟩,(R u43 Z1748 43),(R u57 (R u50 Z2493 50) 57),Z3372⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3683,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u96 Z1207 96),(R u7 Z1978 7),(R u50 Z2759 50)⟩,⟨⟨Z580,Z3866,Z580,Z580⟩,Z1436,(R Z2166 u122 122),Z2886⟩,⟨⟨Z840,Z3997,Z840,Z840⟩,(R u96 Z1625 96),(R u43 Z2388 43),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z1037,Z4139,Z1037,Z1037⟩,Z1806,(R u50 Z2560 50),Z3437⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3737,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1272,Z2019,Z2809⟩,⟨⟨(R u6 Z635 6),Z3905,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1477 u125 125),(R (R Z2274 u76 76) u107 107),Z2911⟩,⟨⟨(R Z896 u114 114),Z4036,(R Z896 u114 114),(R Z896 u114 114)⟩,(R u1 Z1649 1),(R Z2433 u107 107),(R u96 Z3297 96)⟩,⟨(R u6 Z1076 6),Z1852,Z2626,Z3514⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3784,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1319 u122 122),Z2054,Z2834⟩,⟨⟨(R u70 Z676 70),Z3929,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u96 Z1519 96),(R Z2326 u125 125),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u91 Z942 91),Z4059,(R u91 Z942 91),(R u91 Z942 91)⟩,(R u50 Z1696 50),Z2467,Z3320⟩,⟨(R u7 Z1120 7),(R Z1901 u69 69),Z2690,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3602,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1130 7),(R u6 Z1915 6),(R Z2695 u114 114)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3803,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u91 Z1353 91),(R u57 (R u43 Z2067 43) 57),Z2839⟩,⟨⟨(R u71 Z721 71),Z3934,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u126 Z1526 126),Z2331,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z973 u52 52),Z4081,(R Z973 u52 52),(R Z973 u52 52)⟩,(R u50 Z1707 50),Z2473,Z3327⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3653,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1176,Z1952,Z2738⟩,⟨⟨Z453,Z3839,Z453,Z453⟩,(R u96 (R u91 Z1408 91) 96),(R (R Z2140 u44 44) u58 58),Z2859⟩,⟨⟨(R u1 Z808 1),Z3978,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u91 Z1573 91),(R u126 Z2367 126),(R u126 (R (R Z3205 u122 122) u125 125) 126)⟩,⟨⟨Z1003,Z4115,Z1003,Z1003⟩,(R u43 Z1760 43),(R u57 Z2503 57),Z3380⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3710,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u57 Z1234 57),(R u71 Z1997 71),(R u126 Z2781 126)⟩,⟨⟨Z610,Z3882,Z610,Z610⟩,(R Z1450 u61 61),(R u43 (R u11 Z2183 11) 43),Z2897⟩,⟨⟨Z856,Z4004,Z856,Z856⟩,(R u96 Z1631 96),(R u43 Z2399 43),(R Z3258 u125 125)⟩,⟨⟨Z1048,Z4146,Z1048,Z1048⟩,(R (R Z1825 u44 44) u52 52),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3469⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3759,(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1292 u58 58),Z2033,Z2814⟩,⟨⟨(R u6 Z648 6),Z3912,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1486,(R Z2301 u61 61),(R u121 Z2936 121)⟩,⟨⟨Z905,Z4043,Z905,Z905⟩,(R u65 Z1670 65),Z2450,(R u126 (R u96 Z3303 96) 126)⟩,⟨(R u70 Z1093 70),(R Z1875 u5 5),Z2642,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3613,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1144 71),(R u6 Z1924 6),Z2703⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3813,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u91 (R Z1372 u75 75) 91),(R u57 (R u43 Z2078 43) 57),Z2844⟩,⟨⟨Z739,Z3942,Z739,Z739⟩,(R (R Z1558 u15 15) u32 32),Z2340,Z3086⟩,⟨⟨(R Z977 u52 52),Z4086,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1724,Z2483,Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3661,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1190,(R u7 Z1967 7),(R Z2750 u125 125)⟩,⟨⟨(R Z469 u76 76),Z3858,(R Z469 u76 76),(R Z469 u76 76)⟩,Z1416,Z2144,Z2875⟩,⟨⟨(R u65 Z824 65),Z3984,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u91 Z1579 91),(R u126 Z2374 126),(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩,⟨⟨Z1019,Z4120,Z1019,Z1019⟩,(R Z1794 u107 107),(R u121 Z2528 121),Z3386⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3716,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u121 Z1252 121),(R u71 Z2003 71),(R u126 Z2788 126)⟩,⟨⟨Z618,Z3886,Z618,Z618⟩,Z1459,Z2260,Z2903⟩,⟨⟨Z866,Z4008,Z866,Z866⟩,(R u96 Z1636 96),Z2416,(R Z3263 u125 125)⟩,⟨⟨Z1057,Z4157,Z1057,Z1057⟩,Z1839,Z2613,Z3500⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3763,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1296,Z2039,Z2819⟩,⟨⟨(R u70 Z661 70),Z3918,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u96 Z1509 96),Z2306,(R u121 Z2943 121)⟩,⟨⟨(R u91 Z926 91),Z4049,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u65 Z1679 65),(R Z2459 u64 64),Z3307⟩,⟨(R u70 Z1102 70),Z1884,Z2646,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3635,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1152 71),(R u70 Z1940 70),(R Z2722 u61 61)⟩,⟨⟨(R u65 Z411 65),Z3827,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u12 Z1389 12),(R u121 Z2100 121),Z2849⟩,⟨⟨(R u96 Z781 96),Z3956,(R u96 Z781 96),(R u96 Z781 96)⟩,(R u96 Z1564 96),Z2356,(R Z3099 u122 122)⟩,⟨⟨Z986,Z4104,Z986,Z986⟩,(R Z1744 u114 114),Z2487,Z3352⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3668,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u96 Z1198 96),(R u7 Z1974 7),(R u50 Z2754 50)⟩,⟨⟨(R u12 (R u11 Z532 11) 12),Z3862,(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,Z1430,Z2161,(R Z2883 u64 64)⟩,⟨⟨(R u65 Z834 65),Z3992,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u96 Z1620 96),Z2384,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z1032,Z4135,Z1032,Z1032⟩,Z1799,(R Z2537 u114 114),Z3433⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3722,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u121 Z1260 121),Z2013,Z2806⟩,⟨⟨(R Z628 u69 69),Z3900,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1466,(R (R Z2271 u76 76) u107 107),Z2908⟩,⟨⟨Z882,Z4014,Z882,Z882⟩,Z1640,(R Z2429 u107 107),(R u126 (R u96 Z3294 96) 126)⟩,⟨⟨(R u6 Z1071 6),Z4162,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1849,(R (R Z2618 u52 52) u59 59),Z3509⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3780,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1309,Z2048,Z2824⟩,⟨⟨(R u70 Z670 70),Z3924,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u126 Z1514 126),(R Z2323 u125 125),(R u121 Z3027 121)⟩,⟨⟨(R u91 Z935 91),Z4055,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u65 Z1685 65),Z2463,Z3317⟩,⟨(R u7 Z1113 7),Z1892,Z2681,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3644,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1158,(R u70 Z1947 70),Z2729⟩,⟨⟨(R u12 Z433 12),Z3831,(R u12 Z433 12),(R u12 Z433 12)⟩,(R u96 (R u91 Z1402 91) 96),Z2117,Z2855⟩,⟨⟨(R u1 Z798 1),Z3968,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u96 Z1569 96),Z2362,(R Z3104 u122 122)⟩,⟨⟨Z999,Z4109,Z999,Z999⟩,Z1749,(R u57 (R u50 Z2496 50) 57),Z3373⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3689,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1212,Z1979,(R u50 Z2760 50)⟩,⟨⟨Z590,Z3868,Z590,Z590⟩,Z1439,(R Z2167 u122 122),Z2888⟩,⟨⟨Z845,Z3998,Z845,Z845⟩,(R u96 Z1626 96),Z2390,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z1039,Z4141,Z1039,Z1039⟩,Z1812,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3441⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3739,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1277,Z2022,Z2810⟩,⟨⟨(R u6 Z638 6),Z3906,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1478 u125 125),(R Z2275 u76 76),(R u57 Z2926 57)⟩,⟨⟨(R Z897 u114 114),Z4037,(R Z897 u114 114),(R Z897 u114 114)⟩,(R u1 Z1650 1),(R Z2434 u107 107),(R u96 Z3299 96)⟩,⟨(R u6 Z1077 6),Z1860,Z2627,Z3515⟩⟩,⟨⟨⟨Z315,Z3786,Z315,Z315⟩,(R Z1320 u122 122),Z2059,Z2835⟩,⟨⟨(R u70 Z677 70),Z3930,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u126 (R u96 Z1520 96) 126),(R Z2327 u125 125),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z947,Z4060,Z947,Z947⟩,Z1698,Z2468,Z3321⟩,⟨(R u7 Z1122 7),Z1905,Z2691,Z3589⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2174530 ok2174530)
