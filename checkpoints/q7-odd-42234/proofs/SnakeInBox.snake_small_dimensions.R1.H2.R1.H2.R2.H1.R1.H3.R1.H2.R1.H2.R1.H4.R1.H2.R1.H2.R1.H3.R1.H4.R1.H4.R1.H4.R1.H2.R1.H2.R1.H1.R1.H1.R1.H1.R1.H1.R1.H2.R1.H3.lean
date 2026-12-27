import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2437587 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1153061708313116862) (lf 286739) (lf 286739)) (lf 8560118009301034107016) (lf 1630403) (lf 69825498701915)) (node (node (lf 954848893111279762) (lf 3244331) (lf 954848893111279762) (lf 954848893111279762)) (lf 11216124826914795126824) (lf 8560262142083443769480) (lf 15906676933)) (node (node (lf 1319069) (lf 131951596797976) (lf 1319069) (lf 1319069)) (lf 35737953443865) (lf 53331750412361) (lf 16040943787)) (node (node (lf 29139809902627) (lf 131954281152576) (lf 29139809902627) (lf 29139809902627)) (lf 69823350956087) (lf 1794139) (lf 140203907735783))) (node (node (node (lf 13423149193) (lf 3162371) (lf 13423149193) (lf 13423149193)) (lf 1053944578930204834) (lf 117111747289283) (lf 1144037465621479582)) (node (node (lf 18143619751945) (lf 3178821) (lf 18143619751945) (lf 18143619751945)) (lf 3959857203) (lf 981897982156300482) (lf 16040911015)) (node (node (lf 10805829787) (lf 138549740404776) (lf 10805829787) (lf 10805829787)) (lf 864792845495992472) (lf 132506252353741) (lf 68727060930637)) (node (node (lf 125905692598437) (lf 126458065109076) (lf 125905692598437) (lf 125905692598437)) (lf 140200686117051) (lf 122610245001371) (lf 1974385))) (node (node (node (lf 1204243) (lf 3293453) (lf 1204243) (lf 1204243)) (lf 15906218149) (lf 113812943986883) (lf 123710025179345)) (node (node (lf 7969822190145161576596) (lf 3342673) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12416622741) (lf 14027432133) (lf 62129454227497)) (node (node (lf 35736342732825) (lf 105565330604086) (lf 35736342732825) (lf 35736342732825)) (lf 12550758555) (lf 414379549934633028) (lf 139104396091597)) (node (node (lf 96218610196643) (lf 138553095848026) (lf 96218610196643) (lf 96218610196643)) (lf 9371810785588751483038) (lf 53332555767885) (lf 132507057660081))) (node (node (node (lf 46732801122323) (lf 3162395) (lf 46732801122323) (lf 46732801122323)) (lf 16040468655) (lf 110514274869385) (lf 1876163)) (node (node (lf 120409073868947) (lf 3252619) (lf 120409073868947) (lf 120409073868947)) (lf 855785096552431766) (lf 7449731143) (lf 1080992019110461640)) (node (node (lf 1008911880453079196) (lf 119859250413626) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 16980123805) (lf 6510288981) (lf 62129856897103)) (node (node (lf 2066251531580122365960) (lf 139653412798566) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 17248559289) (lf 139103053766861) (lf 17249050861)))) (node (node (node (node (lf 1335443) (lf 141304359002305) (lf 1335443) (lf 1335443)) (lf 58827831861283) (lf 55530236715075) (lf 69825364451407)) (node (node (lf 30238650343447) (lf 3211569) (lf 30238650343447) (lf 30238650343447)) (lf 132503030849709) (lf 58829979639883) (lf 128108474179749)) (node (node (lf 1810589) (lf 100066832859176) (lf 1810589) (lf 1810589)) (lf 94298575369917379513745432) (lf 62127843418185) (lf 62129722712165)) (node (node (lf 29140078370853) (lf 1638472) (lf 29140078370853) (lf 29140078370853)) (lf 34638576148511) (lf 51133398278219) (lf 140203907735727))) (node (node (node (lf 147339658756124) (lf 3227907) (lf 147339658756124) (lf 147339658756124)) (lf 7315234859) (lf 125908377215173) (lf 53332690051153)) (node (node (lf 84122774184073) (lf 3162439) (lf 84122774184073) (lf 84122774184073)) (lf 3691405347) (lf 5167996997) (lf 62129454243941)) (node (node (lf 10671579287) (lf 105565196386356) (lf 10671579287) (lf 10671579287)) (lf 1531963) (lf 1080987069898670280) (lf 110016382146554406048989228)) (node (node (lf 1026915284316102818) (lf 139652204838996) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 140200686117039) (lf 120960977551514) (lf 508967238281003088))) (node (node (node (lf 5570207763) (lf 3244303) (lf 5570207763) (lf 5570207763)) (lf 3288719399) (lf 126457260597442) (lf 141302345490593)) (node (node (lf 1269787) (lf 3211615) (lf 1269787) (lf 1269787)) (lf 34638307680295) (lf 15906480325) (lf 7584161865)) (node (node (lf 10625612834976808796184) (lf 119858981978166) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 12953542829) (lf 121510599237829) (lf 9298240007368016167116)) (node (node (lf 127005338443943) (lf 128657893703776) (lf 127005338443943) (lf 127005338443943)) (lf 35738289111088) (lf 68725987057693) (lf 9445818464107210014896))) (node (node (node (lf 46732801187861) (lf 3178785) (lf 46732801187861) (lf 46732801187861)) (lf 12819226791) (lf 128107668906183) (lf 1892515)) (node (node (lf 1286173) (lf 98966247473176) (lf 1286173) (lf 1286173)) (lf 3825655861) (lf 14966989007) (lf 1080992018976014504)) (node (node (lf 2885984291) (lf 128655343566906) (lf 2885984291) (lf 2885984291)) (lf 1135012671697354924) (lf 6510288969) (lf 69826438324327)) (node (node (lf 3837174995301750308872) (lf 138554572243056) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 141300197630113) (lf 123709890928797) (lf 69826438225983)))) (node (node (node (node (lf 1122313) (lf 141304224686305) (lf 1122313) (lf 1122313)) (lf 102816082665643) (lf 55530505183301) (lf 140202833862875)) (node (node (lf 100615582834835) (lf 3227955) (lf 100615582834835) (lf 100615582834835)) (lf 106114751766697) (lf 120410416455883) (lf 60480119693382)) (node (node (lf 4228128799) (lf 116559507521576) (lf 4228128799) (lf 4228128799)) (lf 106115288719529) (lf 12396716465226540220488) (lf 68726792478821)) (node (node (lf 10773132750418941878306) (lf 128656283091016) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 69823216672815) (lf 423388948615282762) (lf 140203773485231))) (node (node (node (lf 13691617436) (lf 3178761) (lf 13691617436) (lf 13691617436)) (lf 11879686315) (lf 1026937276696404162) (lf 53332555735073)) (node (node (lf 119309428007063) (lf 3162443) (lf 119309428007063) (lf 119309428007063)) (lf 92484965266054652776169490) (lf 7315529805) (lf 7584161895)) (node (node (lf 14966579351) (lf 123157382692916) (lf 14966579351) (lf 14966579351)) (lf 279255615845777434) (lf 5704933395) (lf 132507057873069)) (node (node (lf 56627600613411) (lf 1884262) (lf 56627600613411) (lf 56627600613411)) (lf 140200551866551) (lf 53332555817037) (lf 132507192107241))) (node (node (node (lf 10134659219) (lf 3178773) (lf 10134659219) (lf 10134659219)) (lf 4228243499) (lf 44535120453641) (lf 9445746397716005191888)) (node (node (lf 10404224882845128286226) (lf 3178861) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 252231819058266134) (lf 5436465227) (lf 132506789404901)) (node (node (lf 123705863954585) (lf 128655075131446) (lf 123705863954585) (lf 123705863954585)) (lf 12550840477) (lf 120960776315076) (lf 9298226494919463764140)) (node (node (lf 127005875364007) (lf 126459138850916) (lf 127005875364007) (lf 127005875364007)) (lf 12953575609) (lf 105181121517887267174711324) (lf 9445818463007429755056))) (node (node (node (lf 117108257235091) (lf 3178789) (lf 117108257235091) (lf 117108257235091)) (lf 1450033) (lf 119310502109321) (lf 1876069)) (node (node (lf 2214830101) (lf 109961363914776) (lf 2214830101) (lf 2214830101)) (lf 3825655849) (lf 16040714443) (lf 60480388161610)) (node (node (lf 225203073663139875) (lf 109964048269376) (lf 225203073663139875) (lf 225203073663139875)) (lf 1135012671294636188) (lf 123709622493385) (lf 69826438324271)) (node (lf 101716705222823) (lf 5033730115) (lf 139103053717661) (lf 69826371108926)))) (node (node (node (node (lf 145140367032329) (lf 1157564759124345024) (lf 145140367032329) (lf 145140367032329)) (lf 129205167055019) (lf 11953940561512800755778) (lf 140202699612367)) (node (node (lf 100066162573463) (lf 3211583) (lf 100066162573463) (lf 100066162573463)) (lf 864788446912544936) (lf 129207314784459) (lf 60480052314150)) (node (node (lf 6375596059) (lf 125355600674856) (lf 6375596059) (lf 6375596059)) (lf 106115288703129) (lf 132505178595529) (lf 68726792478765)) (node (node (lf 125905424130211) (lf 1736788) (lf 125905424130211) (lf 125905424130211)) (lf 96114251522628260181950494) (lf 423388398255423514) (lf 9372026984762366017710))) (node (node (node (lf 1433759) (lf 3178765) (lf 1433759) (lf 1433759)) (lf 11879686309) (lf 56629748359235) (lf 436900846807679008)) (node (node (lf 119307280490633) (lf 3342667) (lf 119307280490633) (lf 119307280490633)) (lf 30789882757140) (lf 14027432139) (lf 7047274537)) (node (node (lf 35736342749213) (lf 131953475846196) (lf 35736342749213) (lf 35736342749213)) (lf 32438948806682) (lf 1744981) (lf 139104127639725)) (node (node (lf 56628540137507) (lf 2080894) (lf 56628540137507) (lf 56628540137507)) (lf 140200551833759) (lf 68725718605909) (lf 132507192074449))) (node (node (node (lf 1220629) (lf 3326229) (lf 1220629) (lf 1220629)) (lf 7449600047) (lf 3837319128084159954952) (lf 9445746397715736690848)) (node (node (lf 120409073885339) (lf 3342701) (lf 120409073885339) (lf 120409073885339)) (lf 105015642742935) (lf 5302214727) (lf 132506789388489)) (node (node (lf 123708011454621) (lf 105565599039546) (lf 123708011454621) (lf 123708011454621)) (lf 12953493677) (lf 120960574849172) (lf 69826572574827)) (node (node (lf 1035927981531652258) (lf 139653278580836) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 106115691389105) (lf 123709890977949) (lf 8389492828))) (node (node (node (lf 117108525703317) (lf 3227943) (lf 117108525703317) (lf 117108525703317)) (lf 62125695672361) (lf 8560262142083443769540) (lf 57181383196708)) (node (node (lf 10537361557) (lf 123155503644696) (lf 10537361557) (lf 10537361557)) (lf 4362543157) (lf 8781650092566125297862) (lf 60480320782378)) (node (node (lf 11476983971) (lf 123158187999296) (lf 11476983971) (lf 11476983971)) (lf 35738356244511) (lf 123159866671304) (lf 132507192090855)) (node (lf 8560118009301034123428) (lf 13356277955) (lf 9298167940976811278492) (lf 140203773386943))))) (node (node (node (node (node (lf 548883) (lf 140203706269886) (lf 548883) (lf 548883)) (lf 1400875) (lf 1663171) (lf 53332690034719)) (node (node (lf 954862087519248530) (lf 3260715) (lf 954862087519248530) (lf 954862087519248530)) (lf 11216124835161333678124) (lf 8560262142083443753096) (lf 15906676901)) (node (node (lf 14832378013) (lf 138548666662936) (lf 14832378013) (lf 14832378013)) (lf 4362543145) (lf 62127843434569) (lf 15772246187)) (node (node (lf 55528088969251) (lf 138551351017536) (lf 55528088969251) (lf 55528088969251)) (lf 69823350956079) (lf 52233044189267) (lf 132507192058063))) (node (node (node (lf 368669) (lf 3187075) (lf 368669) (lf 368669)) (lf 1417261) (lf 125908377182403) (lf 1144037465621381278)) (node (node (lf 3246879176145877778452) (lf 3195205) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 3557187619) (lf 1053955576194228418) (lf 15503777959)) (node (node (lf 10805829783) (lf 139649252048936) (lf 10805829783) (lf 10805829783)) (lf 833265998702641304) (lf 132506252353737) (lf 68727060930605)) (node (node (lf 125906229469349) (lf 128657088397396) (lf 125906229469349) (lf 125906229469349)) (lf 106115691372719) (lf 122060556427466) (lf 62129856946257))) (node (node (node (lf 1543675923) (lf 3326221) (lf 1543675923) (lf 1543675923)) (lf 1941677) (lf 127007083520195) (lf 141302345490649)) (node (node (lf 7969822186296669536392) (lf 3277139) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12148056213) (lf 14832771277) (lf 7047258185)) (node (node (lf 53328528777241) (lf 109963377180726) (lf 53328528777241) (lf 53328528777241)) (lf 105015911211163) (lf 414379549934632980) (lf 139104396091565)) (node (node (lf 100616656707747) (lf 139652607492186) (lf 100616656707747) (lf 100616656707747)) (lf 9371806279240076607646) (lf 68725987057749) (lf 141303419314385))) (node (node (node (lf 29139004497941) (lf 3195163) (lf 29139004497941) (lf 29139004497941)) (lf 11745452199) (lf 119311039013063) (lf 1876131)) (node (node (lf 837756402579759250) (lf 3187075) (lf 837756402579759250) (lf 837756402579759250)) (lf 104465886920854) (lf 7449862223) (lf 1080992019110461608)) (node (node (lf 1008911880453062808) (lf 123157785346106) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 16980025517) (lf 53332287332377) (lf 62129856897071)) (node (node (lf 3837174995301750325284) (lf 131957099724906) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 12953460897) (lf 139103053766813) (lf 17249050845)))) (node (node (node (node (lf 1597587) (lf 141304358904033) (lf 1597587) (lf 1597587)) (lf 10994520702001000833058) (lf 46734412128323) (lf 69825364451359)) (node (node (lf 1252017190694215698) (lf 3244337) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 106114751783081) (lf 58829979607107) (lf 1062977070777794724)) (node (node (lf 1302559) (lf 102265856147496) (lf 1302559) (lf 1302559)) (lf 106115288719541) (lf 62128917192781) (lf 68727060930667)) (node (node (lf 55528357437477) (lf 123158724870216) (lf 55528357437477) (lf 55528357437477)) (lf 69823216705591) (lf 51133398278171) (lf 140203773485287))) (node (node (node (lf 1417373) (lf 3260675) (lf 1417373) (lf 1417373)) (lf 3288703013) (lf 125908377247941) (lf 53332690051105)) (node (node (lf 101715094462613) (lf 3211591) (lf 101715094462613) (lf 101715094462613)) (lf 3691405331) (lf 7315497035) (lf 7047274597)) (node (node (lf 12819095707) (lf 109963242962996) (lf 12819095707) (lf 12819095707)) (lf 34638576115755) (lf 1080987069898653896) (lf 110016824881924623630434348)) (node (node (lf 1026919682631049378) (lf 1785946) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 140200686117023) (lf 122060489179290) (lf 508967238281003056))) (node (node (node (lf 1812127763) (lf 3260687) (lf 1812127763) (lf 1812127763)) (lf 4228259887) (lf 126457663250626) (lf 141302345441489)) (node (node (lf 50031738724379) (lf 3277151) (lf 50031738724379) (lf 50031738724379)) (lf 34638307581975) (lf 15906611405) (lf 7584161833)) (node (node (lf 10625756950164884652056) (lf 123157516910646) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 12953542813) (lf 121510599237781) (lf 9298240007368016167084)) (node (node (lf 127005875314855) (lf 131956428636256) (lf 127005875314855) (lf 127005875314855)) (lf 35738289111072) (lf 68725718556749) (lf 8892402629997261095088))) (node (node (node (lf 10182836931263069331474) (lf 3211553) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 16040452263) (lf 119311039013061) (lf 1925315)) (node (node (lf 2214830107) (lf 100065759117336) (lf 2214830107) (lf 2214830107)) (lf 35737953558569) (lf 16040730831) (lf 1925227)) (node (node (lf 3422855203) (lf 131953878499386) (lf 3422855203) (lf 3422855203)) (lf 1135012671697354908) (lf 53332287234073) (lf 61030076833871)) (node (node (lf 97318121824421) (lf 139654083887216) (lf 97318121824421) (lf 97318121824421)) (lf 9445602264933327044768) (lf 139103322218701) (lf 8523726942)))) (node (node (node (node (lf 40134926082057) (lf 141304224686273) (lf 40134926082057) (lf 40134926082057)) (lf 129204361732267) (lf 55531042054213) (lf 123710025195679)) (node (node (lf 100615985504407) (lf 3178809) (lf 100615985504407) (lf 100615985504407)) (lf 132503030833321) (lf 129206509478091) (lf 60480119693350)) (node (node (lf 6375612447) (lf 1376296) (lf 6375612447) (lf 6375612447)) (lf 106115288719513) (lf 12396716473473078771788) (lf 59930565189709)) (node (node (lf 10773348923201055662114) (lf 131954818023496) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 69823216672799) (lf 423388948615282714) (lf 140203773452495))) (node (node (node (lf 385055) (lf 3211529) (lf 385055) (lf 385055)) (lf 11611234469) (lf 1026937276964839618) (lf 436900847076180048)) (node (node (lf 88520954912905) (lf 3195211) (lf 88520954912905) (lf 88520954912905)) (lf 1482805) (lf 6241755205) (lf 62129454243913)) (node (node (lf 14966841503) (lf 125356405981236) (lf 14966841503) (lf 14966841503)) (lf 34088820293674) (lf 6107586627) (lf 139104127639781)) (node (node (lf 56628003282983) (lf 1917034) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866543) (lf 68725987057755) (lf 141303419363565))) (node (node (node (lf 10403094675) (lf 3195157) (lf 10403094675) (lf 10403094675)) (lf 7449468971) (lf 3837319128084159971396) (lf 8302034753247350751392)) (node (node (lf 10404368998033204142098) (lf 3195245) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015777091751) (lf 5436465223) (lf 132506789404873)) (node (node (lf 123708011454623) (lf 131953610063926) (lf 123708011454623) (lf 123708011454623)) (lf 16980074677) (lf 990910679573102740) (lf 9298240007367613317292)) (node (node (lf 819750800968704162) (lf 128658162139236) (lf 819750800968704162) (lf 819750800968704162)) (lf 12953575601) (lf 123709890978005) (lf 679987))) (node (node (node (lf 117108525670547) (lf 3227941) (lf 117108525670547) (lf 117108525670547)) (lf 35737416622121) (lf 128106595131529) (lf 59930162274341)) (node (node (lf 6241394717) (lf 116558433779736) (lf 6241394717) (lf 6241394717)) (lf 3825655833) (lf 14966972615) (lf 60480388161578)) (node (node (lf 11208532131) (lf 116561118134336) (lf 11208532131) (lf 11208532131)) (lf 1564735) (lf 123709622493337) (lf 69826438291535)) (node (lf 128104984289447) (lf 5570601027) (lf 9298167940976811344076) (lf 141304358887647)))) (node (node (node (node (lf 110512261243017) (lf 1157564759124213952) (lf 110512261243017) (lf 110512261243017)) (lf 129205167022243) (lf 11953940565911115702338) (lf 140202699612319)) (node (node (lf 100066162565266) (lf 3277119) (lf 100066162565266) (lf 100066162565266)) (lf 1080961229026328744) (lf 120410416439491) (lf 16040927463)) (node (node (lf 4228112407) (lf 126455112319016) (lf 4228112407) (lf 4228112407)) (lf 101716973658265) (lf 132506252353743) (lf 68727060930661)) (node (node (lf 99517413499043) (lf 119860995244116) (lf 99517413499043) (lf 99517413499043)) (lf 106115691405495) (lf 122610379350219) (lf 8855513644349823500462))) (node (node (node (lf 1695903) (lf 3195149) (lf 1695903) (lf 1695903)) (lf 1450157) (lf 56630151028807) (lf 436899747296051232)) (node (node (lf 119309428007061) (lf 3178833) (lf 119309428007061) (lf 119309428007061)) (lf 252230719546621972) (lf 13758980293) (lf 57731273269289)) (node (node (lf 35736342749209) (lf 138550545711156) (lf 35736342749209) (lf 35736342749209)) (lf 279255615845777434) (lf 51132995624981) (lf 139104396091621)) (node (node (lf 56628540203047) (lf 123159932829786) (lf 56628540203047) (lf 56628540203047)) (lf 7084410014100092207262) (lf 51133398294557) (lf 132507192074417))) (node (node (node (lf 29138736029715) (lf 3211543) (lf 29138736029715) (lf 29138736029715)) (lf 11879702699) (lf 114912455614661) (lf 9445746396616225063072)) (node (node (lf 102815008776339) (lf 3162479) (lf 102815008776339) (lf 102815008776339)) (lf 104465954168998) (lf 6375989323) (lf 132506789388457)) (node (node (lf 123708011454617) (lf 109963645616186) (lf 123708011454617) (lf 123708011454617)) (lf 12953493661) (lf 990910679573102740) (lf 62129856929871)) (node (node (lf 1384489) (lf 128658296356966) (lf 1384489) (lf 1384489)) (lf 106115691389089) (lf 121510733455565) (lf 1024108))) (node (node (node (lf 117110136316053) (lf 3309863) (lf 117110136316053) (lf 117110136316053)) (lf 62126769446957) (lf 7969930299079227113608) (lf 59380406452260)) (node (node (lf 1286299) (lf 125354526933016) (lf 1286299) (lf 1286299)) (lf 31339638497305) (lf 1712209) (lf 131407546245323)) (node (node (lf 1368227) (lf 125357211287616) (lf 1368227) (lf 1368227)) (lf 69823350956091) (lf 123159866671256) (lf 140203907735787)) (node (lf 8560081976655523119240) (lf 13624713411) (lf 9298167940976408625308) (lf 140754603065566))))) (node (node (node (node (node (lf 548899) (lf 141304359002353) (lf 548899) (lf 548899)) (lf 58827831877675) (lf 1613893) (lf 69825498701903)) (node (node (lf 1237015) (lf 3309867) (lf 1237015) (lf 1237015)) (lf 11216124835161333661736) (lf 1663051) (lf 15369543845)) (node (node (lf 1286293) (lf 139648178307096) (lf 1286293) (lf 1286293)) (lf 4362543129) (lf 62128917192783) (lf 1071986469458493610)) (node (node (lf 29140078338083) (lf 139650862661696) (lf 29140078338083) (lf 29140078338083)) (lf 69823350956063) (lf 52233044189259) (lf 132507192058031))) (node (node (node (lf 630813) (lf 3195139) (lf 630813) (lf 630813)) (lf 3288703019) (lf 117111747322053) (lf 1144036915530023070)) (node (node (lf 3246879176145877778440) (lf 3227973) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 3557187603) (lf 1053962173398212802) (lf 1071984270166769830)) (node (node (lf 12819112095) (lf 100067638165556) (lf 12819112095) (lf 12819112095)) (lf 864792845495894168) (lf 1008921229322191048) (lf 68726792429645)) (node (node (lf 125906229502117) (lf 131955623329876) (lf 125906229502117) (lf 125906229502117)) (lf 106115691372703) (lf 122060556427418) (lf 62129856946225))) (node (node (node (lf 1812111379) (lf 3162383) (lf 1812111379) (lf 1812111379)) (lf 1433647) (lf 127007486189767) (lf 123710025179297)) (node (node (lf 7969822190145161576584) (lf 3277149) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101167217803412) (lf 15906513101) (lf 7047258153)) (node (node (lf 53330676293661) (lf 116560447045686) (lf 53330676293661) (lf 53330676293661)) (lf 104466155389082) (lf 396363501956268052) (lf 139104127590605)) (node (node (lf 127004935774371) (lf 125359358771296) (lf 127004935774371) (lf 127004935774371)) (lf 1581121) (lf 53332555767837) (lf 141303419314353))) (node (node (node (lf 46731190542357) (lf 3244315) (lf 46731190542357) (lf 46731190542357)) (lf 12819226795) (lf 128107132035271) (lf 1925351)) (node (node (lf 981871590655615122) (lf 3219847) (lf 981871590655615122) (lf 981871590655615122)) (lf 1515577) (lf 14027448523) (lf 1049465172316979368)) (node (node (lf 1335331) (lf 125356808634426) (lf 1335331) (lf 1335331)) (lf 16980025501) (lf 5973385289) (lf 69826572574799)) (node (node (lf 3837174991453258285064) (lf 138554169589866) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 17248559281) (lf 123709890928845) (lf 140754468831452)))) (node (node (node (node (lf 1597603) (lf 141304358904001) (lf 1597603) (lf 1597603)) (lf 10994736874783114616866) (lf 55530505150531) (lf 12913153249393756454942)) (node (node (lf 1252030385236402194) (lf 3309873) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 132503030849705) (lf 12175256455500821782594) (lf 1892455)) (node (node (lf 2214846491) (lf 105564391079976) (lf 2214846491) (lf 2214846491)) (lf 101717107974313) (lf 62128917192777) (lf 62129722712141)) (node (node (lf 55528894308389) (lf 125357748158536) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705583) (lf 52232909905995) (lf 131407411994831))) (node (node (node (lf 1679517) (lf 3326211) (lf 1679517) (lf 1679517)) (lf 7315267629) (lf 954875284611965122) (lf 53332690018385)) (node (node (lf 119307280507029) (lf 3227975) (lf 119307280507029) (lf 119307280507029)) (lf 3959840803) (lf 5436448837) (lf 57731273498697)) (node (node (lf 14966579355) (lf 116560312827956) (lf 14966579355) (lf 14966579355)) (lf 34638576115739) (lf 6107603027) (lf 139104396091627)) (node (node (lf 1368103) (lf 1835104) (lf 1368103) (lf 1368103)) (lf 105015911309487) (lf 1810525) (lf 508967238012370992))) (node (node (node (lf 3422740499) (lf 3293455) (lf 3422740499) (lf 3422740499)) (lf 7449485359) (lf 1646665) (lf 123709622460577)) (node (node (lf 50031738740763) (lf 3318163) (lf 50031738740763) (lf 50031738740763)) (lf 279253966913945638) (lf 8707854109071898132676) (lf 62129453998121)) (node (node (lf 88521357631641) (lf 125356540198966) (lf 88521357631641) (lf 88521357631641)) (lf 16980123835) (lf 119311307415701) (lf 8855504637150434525356)) (node (node (lf 100617059360931) (lf 138553498501216) (lf 100617059360931) (lf 100617059360931)) (lf 292768064398032928) (lf 68725718556701) (lf 9445818464107209818288))) (node (node (node (lf 10182981046451145187346) (lf 3277089) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 16040583343) (lf 128107132035269) (lf 1925283)) (node (node (lf 1946378261) (lf 102264782405656) (lf 1946378261) (lf 1946378261)) (lf 35737953558553) (lf 13893198023) (lf 61030211084363)) (node (node (lf 2886000675) (lf 138550948364346) (lf 2886000675) (lf 2886000675)) (lf 1135012671697289372) (lf 6510288921) (lf 61030076833839)) (node (node (lf 92919941079177) (lf 139654889193596) (lf 92919941079177) (lf 92919941079177)) (lf 1597507) (lf 139103322218653) (lf 8523726910)))) (node (node (node (node (lf 145138219417609) (lf 141304224555201) (lf 145138219417609) (lf 145138219417609)) (lf 129205167038635) (lf 55531042086981) (lf 140202833862863)) (node (node (lf 100615985488019) (lf 3211577) (lf 100615985488019) (lf 100615985488019)) (lf 132504104607917) (lf 120410282221763) (lf 57181517430822)) (node (node (lf 2080595991) (lf 119858042454056) (lf 2080595991) (lf 2080595991)) (lf 101717107875993) (lf 114912858317001) (lf 59930565189677)) (node (node (lf 95119098552483) (lf 138551887888456) (lf 95119098552483) (lf 95119098552483)) (lf 96111964126363120197550110) (lf 423388948615217178) (lf 140203773452463))) (node (node (node (lf 647215) (lf 3227913) (lf 647215) (lf 647215)) (lf 1417387) (lf 1026937276964864197) (lf 436900847076180000)) (node (node (lf 119307817394325) (lf 3244363) (lf 119307817394325) (lf 119307817394325)) (lf 29140480991253) (lf 7315497029) (lf 62129454243881)) (node (node (lf 8191210140627843104918) (lf 126455917625396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34088820293658) (lf 6107586579) (lf 130307900350669)) (node (node (lf 56628540153895) (lf 1966192) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866527) (lf 53332555816989) (lf 132507192107217))) (node (node (node (lf 10403111059) (lf 3227925) (lf 10403111059) (lf 10403111059)) (lf 4228243495) (lf 3837319124235667931144) (lf 9445746397716005191840)) (node (node (lf 120407194837147) (lf 3244397) (lf 120407194837147) (lf 120407194837147)) (lf 105015777091735) (lf 6376005711) (lf 132506789404841)) (node (node (lf 106113677893785) (lf 138550679928886) (lf 106113677893785) (lf 106113677893785)) (lf 16980074669) (lf 120960776315028) (lf 1957999)) (node (node (lf 1035923583082487970) (lf 131956697071716) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 12953575585) (lf 123709890977997) (lf 671794))) (node (node (node (lf 117110136283283) (lf 3309861) (lf 117110136283283) (lf 117110136283283)) (lf 62126769446959) (lf 128107668971721) (lf 59380608049220)) (node (node (lf 6241361941) (lf 1245208) (lf 6241361941) (lf 6241361941)) (lf 35737953542185) (lf 16040714439) (lf 495455339819909162)) (node (node (lf 11476967587) (lf 1572928) (lf 11476967587) (lf 11476967587)) (lf 35738356244535) (lf 119311307448473) (lf 69826438291503)) (node (lf 128105521160359) (lf 5033746499) (lf 8265136760400524181660) (lf 141304358887615)))) (node (node (node (node (lf 11275534473) (lf 1157564758318907584) (lf 11275534473) (lf 11275534473)) (lf 837765199746654370) (lf 112713432342723) (lf 1144037465621479630)) (node (node (lf 1253401) (lf 3309887) (lf 1253401) (lf 1253401)) (lf 1080969475564880044) (lf 129207314800843) (lf 15638257831)) (node (node (lf 6375596055) (lf 128654135607336) (lf 6375596055) (lf 6375596055)) (lf 106115288604825) (lf 123709085556937) (lf 62129722662989)) (node (node (lf 125906229436579) (lf 123159530176596) (lf 125906229436579) (lf 125906229436579)) (lf 106115691405487) (lf 122610379350171) (lf 9372026984762097385646))) (node (node (node (lf 1695919) (lf 3244301) (lf 1695919) (lf 1695919)) (lf 15906250925) (lf 56630151012419) (lf 123710025212113)) (node (node (lf 6789122479188201341064) (lf 3211601) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 29140413874196) (lf 14832738507) (lf 7584161893)) (node (node (lf 53328528793625) (lf 139650057355316) (lf 53328528793625) (lf 53328528793625)) (lf 12819325099) (lf 46734814781461) (lf 132507057823949)) (node (node (lf 10846928735012546469922) (lf 128657491050586) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 9371810785588751548590) (lf 68725718605901) (lf 141303419347177))) (node (node (node (lf 46730922074131) (lf 3227927) (lf 46730922074131) (lf 46730922074131)) (lf 11879702695) (lf 119310502125765) (lf 1892581)) (node (node (lf 120407194820755) (lf 3285391) (lf 120407194820755) (lf 120407194820755)) (lf 104465954168982) (lf 7449731147) (lf 128108474212521)) (node (node (lf 864779649745649816) (lf 116560715481146) (lf 864779649745649816) (lf 864779649745649816)) (lf 16980123829) (lf 1777753) (lf 62129856929839)) (node (node (lf 26940786663461) (lf 131956831289446) (lf 26940786663461) (lf 26940786663461)) (lf 141300197744825) (lf 139103053766869) (lf 1024092))) (node (node (node (lf 117110136348821) (lf 3162411) (lf 117110136348821) (lf 117110136348821)) (lf 62126769446953) (lf 8560226109437932765320) (lf 486445941139210276)) (node (node (lf 14832345243) (lf 126454038577176) (lf 14832345243) (lf 14832345243)) (lf 3825639465) (lf 53331750412365) (lf 15906726091)) (node (node (lf 1400995) (lf 126456722931776) (lf 1400995) (lf 1400995)) (lf 35738356211759) (lf 119311240331416) (lf 132507192090831)) (node (lf 8560118005452542083208) (lf 1614019) (lf 1826911) (lf 140754603065534))))) (node (node (node (node (node (lf 141841429446674) (lf 141304359002337) (lf 141841429446674) (lf 141841429446674)) (lf 58827831894059) (lf 46734143692867) (lf 69825498701855)) (node (node (lf 30238247673875) (lf 3178801) (lf 30238247673875) (lf 30238247673875)) (lf 97318524526761) (lf 58829979623499) (lf 130307766132933)) (node (node (lf 14832345237) (lf 98967321215016) (lf 14832345237) (lf 14832345237)) (lf 3825541145) (lf 53331750395977) (lf 1941613)) (node (node (lf 55528894275619) (lf 116561655005256) (lf 55528894275619) (lf 55528894275619)) (lf 34638576148527) (lf 52233044189211) (lf 140203907735759))) (node (node (node (lf 630829) (lf 3219847) (lf 630829) (lf 630829)) (lf 3020251173) (lf 125907840344261) (lf 1843297)) (node (node (lf 3246879176145877762056) (lf 3342661) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 3959873587) (lf 1679437) (lf 1908841)) (node (node (lf 14966595743) (lf 102266661453876) (lf 14966595743) (lf 14966595743)) (lf 864792845361676440) (lf 1080987069898670284) (lf 68726792429613)) (node (node (lf 810742502202319010) (lf 138552693194836) (lf 810742502202319010) (lf 810742502202319010)) (lf 140200686117047) (lf 999920078253801626) (lf 62129722499121))) (node (node (node (lf 3422724115) (lf 3211535) (lf 3422724115) (lf 3422724115)) (lf 3288719403) (lf 113263121064130) (lf 123710025113761)) (node (node (lf 7969822190145161560200) (lf 3342685) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1499191) (lf 14832738501) (lf 57731139051561)) (node (node (lf 53330676293657) (lf 1490998) (lf 53330676293657) (lf 53330676293657)) (lf 12953542837) (lf 414379549934518292) (lf 139104127590573)) (node (node (lf 100617059377319) (lf 126458870415456) (lf 100617059377319) (lf 100617059377319)) (lf 35738356162593) (lf 68725987057741) (lf 9445818464107210014928))) (node (node (node (lf 46732801155093) (lf 3277083) (lf 46732801155093) (lf 46732801155093)) (lf 16040452267) (lf 114912455614601) (lf 1892547)) (node (node (lf 981886983952629915) (lf 92369177608216) (lf 981886983952629915) (lf 981886983952629915)) (lf 35737953558581) (lf 14027448519) (lf 1080992019110232232)) (node (node (lf 2617548835) (lf 126456320278586) (lf 2617548835) (lf 2617548835)) (lf 864793395117523100) (lf 5973385241) (lf 69826572574767)) (node (node (lf 3837174995301750325256) (lf 139653681234026) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 17248559265) (lf 139103322218709) (lf 2089087)))) (node (node (node (node (lf 13020446866) (lf 141304358772929) (lf 13020446866) (lf 13020446866)) (lf 10994736881380318609451) (lf 55531042021443) (lf 123710025195727)) (node (node (lf 87421443301523) (lf 3195187) (lf 87421443301523) (lf 87421443301523)) (lf 132504104607919) (lf 12175328513094859710530) (lf 61029808136231)) (node (node (lf 2214846487) (lf 109962437656616) (lf 2214846487) (lf 2214846487)) (lf 101717107974297) (lf 12396644407632502292552) (lf 62129722712109)) (node (node (lf 55528894341157) (lf 126457259802696) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705567) (lf 52232909905947) (lf 140203773485263))) (node (node (node (lf 1679533) (lf 3350935) (lf 1679533) (lf 1679533)) (lf 7315234853) (lf 1026932878649893058) (lf 53332689952801)) (node (node (lf 101715094462601) (lf 3342663) (lf 101715094462601) (lf 101715094462601)) (lf 3959840787) (lf 6241787981) (lf 57731273498665)) (node (node (lf 12819095703) (lf 1474612) (lf 12819095703) (lf 12819095703)) (lf 32439015923739) (lf 5704933443) (lf 132507057873101)) (node (node (lf 30239321546787) (lf 1867876) (lf 30239321546787) (lf 30239321546787)) (lf 105015911309471) (lf 53332555817045) (lf 508966138500743216))) (node (node (node (lf 5570256915) (lf 3326223) (lf 5570256915) (lf 5570256915)) (lf 3154468903) (lf 44535120453701) (lf 141302345441441)) (node (node (lf 50031738707987) (lf 3342687) (lf 50031738707987) (lf 50031738707987)) (lf 279253966913945622) (lf 1695823) (lf 7047028777)) (node (node (lf 106113677910169) (lf 126456051843126) (lf 106113677910169) (lf 106113677910169)) (lf 12550840493) (lf 121510330671253) (lf 9298240007368015970476)) (node (node (lf 127005875298467) (lf 139653010145376) (lf 127005875298467) (lf 127005875298467)) (lf 35737886392352) (lf 105180088500219139439820828) (lf 9445818464106941382832))) (node (node (node (lf 99516071190675) (lf 3293473) (lf 99516071190675) (lf 99516071190675)) (lf 8781505959783715651750) (lf 128107668906181) (lf 1053968771944300706)) (node (node (lf 6241361947) (lf 105563317338136) (lf 6241361947) (lf 6241361947)) (lf 4362543159) (lf 14966972619) (lf 61030211084331)) (node (node (lf 3422871587) (lf 139650460008506) (lf 3422871587) (lf 3422871587)) (lf 1135009372759752860) (lf 5973286937) (lf 69826438324303)) (node (lf 128104447402149) (lf 4765294659) (lf 139103053717709) (lf 8523595838)))) (node (node (node (node (lf 145140366901257) (lf 141303419248833) (lf 145140366901257) (lf 145140366901257)) (lf 102816082649251) (lf 11953868503918762827842) (lf 140202833862815)) (node (node (lf 86871620378770) (lf 3309881) (lf 86871620378770) (lf 86871620378770)) (lf 132504104607913) (lf 129206375243971) (lf 495453140528185382)) (node (node (lf 4228112411) (lf 123156577386536) (lf 4228112411) (lf 4228112411)) (lf 106115288703145) (lf 123709085573321) (lf 68726792478797)) (node (node (lf 99517145063587) (lf 139651399532616) (lf 99517145063587) (lf 99517145063587)) (lf 96114251527134608856825886) (lf 414381199000682522) (lf 9372026984762366017742))) (node (node (node (lf 148439304618014) (lf 3326217) (lf 148439304618014) (lf 148439304618014)) (lf 15906218155) (lf 1630279) (lf 436900847076114464)) (node (node (lf 101715094446217) (lf 3293515) (lf 101715094446217) (lf 101715094446217)) (lf 30789882757156) (lf 7315628109) (lf 7047274569)) (node (node (lf 1318945) (lf 128654940913716) (lf 1318945) (lf 1318945)) (lf 34088820228122) (lf 12470404363979179180050) (lf 139104127639757)) (node (node (lf 56628003266595) (lf 2064508) (lf 56628003266595) (lf 56628003266595)) (lf 140200551833775) (lf 51133398294605) (lf 141303419363561))) (node (node (node (lf 84672462880915) (lf 3277077) (lf 84672462880915) (lf 84672462880915)) (lf 7449468967) (lf 3837319128084159971336) (lf 9445746397716005126304)) (node (node (lf 120407060603027) (lf 3309933) (lf 120407060603027) (lf 120407060603027)) (lf 101717107859607) (lf 7449747535) (lf 128108608430249)) (node (node (lf 123705863938201) (lf 139650191573046) (lf 123705863938201) (lf 123705863938201)) (lf 16980074653) (lf 118761551593620) (lf 62129856929895)) (node (node (lf 1035927981128999074) (lf 138553766936676) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 17248559295) (lf 139103322218715) (lf 2072701))) (node (node (node (lf 99516339658901) (lf 3211559) (lf 99516339658901) (lf 99516339658901)) (lf 35737416605737) (lf 128107668906121) (lf 59380608049188)) (node (node (lf 10805813403) (lf 119856968712216) (lf 10805813403) (lf 10805813403)) (lf 35737953542169) (lf 16040845519) (lf 59380809154602)) (node (node (lf 1351843) (lf 119859653066816) (lf 1351843) (lf 1351843)) (lf 35738356244527) (lf 123709622395033) (lf 110620845065368920025317422)) (node (lf 6789194545579406164104) (lf 5570617411) (lf 9298167940976811344028) (lf 141304358756543)))) (node (node (node (node (lf 13423018121) (lf 1157563658807279808) (lf 13423018121) (lf 13423018121)) (lf 1053937981860438178) (lf 117111478853827) (lf 1008928926708908190)) (node (node (lf 18143619768341) (lf 3350935) (lf 18143619768341) (lf 18143619768341)) (lf 3691421747) (lf 129207314768067) (lf 16040911047)) (node (node (lf 6375858207) (lf 131952670539816) (lf 6375858207) (lf 6375858207)) (lf 864792845495992488) (lf 132505178579145) (lf 62129722662957)) (node (node (lf 99517413531813) (lf 125358553464916) (lf 99517413531813) (lf 99517413531813)) (lf 106115691405471) (lf 121510733373595) (lf 9372022478413690945710))) (node (node (node (lf 13825851550) (lf 3260685) (lf 13825851550) (lf 13825851550)) (lf 1417381) (lf 1468216364308684866) (lf 141302345490653)) (node (node (lf 7969714099905612644488) (lf 3244369) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 30789882642452) (lf 15906480331) (lf 62129454227529)) (node (node (lf 53330676293663) (lf 102266795671606) (lf 53330676293663) (lf 53330676293663)) (lf 12819325083) (lf 51132995510293) (lf 132507057823917)) (node (node (lf 10847144907794660253730) (lf 131956025983066) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 9371810785588751548574) (lf 68725718605853) (lf 132507057856721))) (node (node (node (lf 46731190509587) (lf 3277079) (lf 46731190509587) (lf 46731190509587)) (lf 12819243183) (lf 128106595147973) (lf 1925349)) (node (node (lf 120409073901723) (lf 3309935) (lf 120409073901723) (lf 120409073901723)) (lf 101167352037526) (lf 6375989319) (lf 132506789159081)) (node (node (lf 1008894837821505688) (lf 1523770) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 16980123821) (lf 53332287332425) (lf 69826572574823)) (node (node (lf 57727649128487) (lf 138553901154406) (lf 57727649128487) (lf 57727649128487)) (lf 106115691323553) (lf 121510733455517) (lf 141304224653533))) (node (node (node (lf 810733705035423890) (lf 3195179) (lf 810733705035423890) (lf 810733705035423890)) (lf 11215908654132681343016) (lf 8560262138234951729288) (lf 15638241477)) (node (node (lf 10805813397) (lf 128653061865496) (lf 10805813397) (lf 10805813397)) (lf 3825639449) (lf 62127843434573) (lf 16040943819)) (node (node (lf 1351717) (lf 128655746220096) (lf 1351717) (lf 1351717)) (lf 35738356211743) (lf 123159866572952) (lf 132507192090799)) (node (lf 8560118009301034123400) (lf 13624729795) (lf 53332690034767) (lf 140754602934462))))))
set_option maxRecDepth 524288 in
private def p2437587 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x229647088a497fb092c12482cc97f7016415c48a391ca228a5fcc70913452fde0ba81aa97eb006c05e478b8f16200a5f9c1b90d25226e3b08763006e226c1cb4bf18c022dfa5f7c5111433286401b4bed89ee00fa5f5c4050cf12fa613881ad03ed2f9e2d98b6c97cb1eac0bf827103ed2f8e2d987d8955b205c29187ce8e971cfc55647498e9200bc3a54be1806e211444348a991c622a25efc75f0d252f760e582da97b71b045a04bd9854e0e2c19a4bd794221fb45eac37b12812f4e016802b0e992f462ee8bcf8b4a168c12183bf81f628fc01843bd877e00e41de4bcd8b921f725e5c5f10bde00c22f6c5eb0bda00c25e4c60116c52f1e1f083d705b52f16016802f06cd2f0e09983c0978314343ab86b30e161ea25dfc6ab0d292ef6162810501012eee1d2809305b92ee62628524976f0a9c5dac37505992ece3c48bb187661ff25d7c28d0f121f3a5d6c55f0a5a2cfa5d5c3b90ffd2ea611d8366974f0a8414f893e908b238c4224ba587f6128a5d1c105151d2e8640187fb0742207a46dc8e311b52e7e13e87ae973b1aa433a4b9b8d5e2d725ccc76916a52e5e14f82e9059d2cbe0058055165d2e5638183449727104c2294b9186e61fb25c7c18d05752e3640287810ff52e2e2868452971318043f54b8786f61fb25c2c2a105712e0e36c87d09093212401b4b818eaa1f325bfc7690fd52df61c587ee96f720245644b79801603845974b778b5a1f625bac71b0ce92dce2d687dc96e305fc33b4b6f80f6031a5b6c71b0fb12dae3ab869096d314342b4863296cf0a7c15b4b6586e61ff25b0c05916c12d8e2b68b4496c310142ab4b5f831a19da5aec18d0cf12d6e55f87cc96b31c041a24b578e0e19d252ec43f14ba00da5aac75f0fd52d4e0da869296a3063415b4b4f8ace2bb25a6c0bb0162015a5a5c29f0fa92d26004800b0cdd2d1e20083fd08f92d160a386349687063415f4b4184fa1eaa59fc4130a812cf63aa87ca96771d643f54b398e1219da59bc6c314a92cd609e8638966716bc2a14b31828e2ad2597c4a30b552cb640287e496571da43484b29854e0b3a593c50d0f512c9628687ae96471da43494b218b5a156258fc4110ce92c762fe85a296370abc3ea4b19836a1a5258bc5c5162b14bc2988a1e96270dd41674b118e26105433a4b0f8e121af433a4b0d8282018c0514b0b800e21dc412c8e510492c260a383ce960f0514513ca27006d2c1614f82ce89571be437984ab09192c0e38887da96031da455e4aff827e0dfc1e64afd80c60ae257dc1470c712be60d6869295ef0be452b4af58e122bc241cc83900512bce2e187d895e31b0c5724823854a2086411882095df1c443ec4aed80ce150a575c3a707d52ba603382b895cf1c2c3ec4ae5882619d2571c0370eee213446688de9163238c458436b87f612ec219436986d600ac1b442d782e60b5c1624a73902629a43a08a72954b14845524a6986c229a2570c31105b52b7e56f85eb0e8a1f9256fca790fca17b45344add947e128256dc4c708592b6626384328f0b1e143e74ad395a21d1e3a2874715a52b5e5688ad58e861d04569c36100612b463f28acf86be28ae2f18a2a959b13c427287ce95971e1c28c87ce95930e9c3ff4ac7863a056c0624ac58aee1962524c78514912b0e14687ce95831d543f64abf8eaa1faa55ec3810fd92aee1c087ee957300dc1ca889b9096237444d4ab786f61fba548c4d51521213e18b8a7e905f00dc417884e956b143431c4ab381c216aa558c7d30a892abe0708344955b1cf40184aab8ee61faa554c6050fe12a9e38387da954b1cf43e84a8f8e822a3a551c3a714d92a863af8690953f0e6c16e4a9d89ea1f3a54dc7930ff52a663ba87ec952f09a401f4a95886e1a42549c6050c722a4626b87ea951f1d0c01846998ed21a62546c4250aa12a2e15382cc90c3238c4304a898bfa1fba543c7ef09c61fb2542c03701a6211c431c8e510c52a0e1f082dc95030dcc3f74a7f852e0faa53ec42b006129ee210855094f31d1c0184a778bfa1faa53ac7810ff929ce2f787e494e30a7c15d4a6f8c021fba536c30b05b929ae2e985a494d30d7c0184a67861a0b7a532c75f0fd9298e2d987dc94c310ec348487991c221e252fc8090fc9297642488ad91c222b252dc7690fd9296640887e49107219c46e888294af0a8415b4a55882619e2529c42b14a30d6c1ac8030947f12f451f4a4f848e082a526c8b111c62282522c4f51489292e38486f294931e0c01f4a478e221bc2522c26d007d290e248803e9483085c1a24a3f897e1f9251ec787100a1fea51dc7090ce928e63ab87a8946f01642a14a3581c21692519c1b5059928c630d8a2f8c3200fa516c0610a852876003818f143928ae2f0803094530d5c50b4a27908e28960148827904e20ea511c7570d2520864108006944301a450fc007143b00a441088e31071286e35e86769433211447188ba942f1ce439b8030942b1274509c6190b4528461c587ec941f1c6c3ed4a0d837206ec505c007006e209447288469413211c01b4a0780b2015a502c2a70fa9280e18a80c4940301ec2ab49ff926a1ac449c49fd92820c0c48449fb93421ac44d249f9935a15a44c449f793ee250417c892493ef0ba4177892893eb27d44e886b113a927d635586bd13b927ce4cc89f18ac226b24f7c0f90061) (ReplayFast.packedGroup 6 0x219441a80169a3303242d24d17849a095c0f14d0b8ac2342a68ac5610fde181430387ed19f606041508d1503120a8466f8a0904a60cca68aca2d1a2a14bc3ea4d15905620a4433884901a6094c19d4d139a0a1692688c845141220e466f84150a8d343e2b08cfb0fd61fb43038605071a342e4228849141220e466f840b145a20a2681cd0312e928b62988a2c881714bc20585409a0b032419a4d039a0a342c303860506f6340c3f64d0d859e304c63e808a9a070dec15085811a05342e15087ef071e0e341bd856119f6336c6378d0915d20522684c86910d6211466f8d07952218ca682c2a10b0224341bd87ed0fde181c3028d0399f60ae419a833300c233ca680c759136533fe3af897c9107034c441820c99fb04fc1e54cfb854233e603482b897a331fc5e889b699d7214c5044bd186522f4449189a90bba0bf43f28bcf0486238c4ec8ad30e6633ac1b34bd197a2266267bc71d19eb142c3d44cc78e261bca64bc18d16be1dd466340eb85420dec0754bd1992e0bf42ee87e519ea17f45e84cf5992e0ca43f7837b19ea238c5698c9315ae274c59d89d499eb17743f282430e0e0d9c5e780fb020a16a42ac84ef080a2e94399872d12f6317433ec18d0cf9339e1b08a69147e13242d48ce70ab1325e2ee8bcf0bfa1fbc1bd890d19262b5c64b891c99e7094c54240eb85720cd41e48c3707960114075827300da33c642a8848979f2f3c3f24cef956e25ca676cacf190533ae07d81050b521564674c4ef1749339e0298c4299cb1dc43f64ce38eb22842670c9c70ebe272a66fc5c50b82289266ec2fd19b70a846574cd9857614f433c4cd78b62289266ac75f1421334e0c081891629334629785311041333e2e08cb2999b14342b5863295db158c5764ccb956e24a2664c5351051331e33c8a09096a2892662c72b00522362661c28303d13306367898c96c319e45b082ba997f14cc3ea4cbd829218ea65dc1b30362282a65cc1450c6932de5bf89c6996b16c4659c5070c6532c613e83c8995f062415b4cad84fa2332647c9e30a1a264263fcc8f137227cc6328999135624bc4d6852d0b5e150c2c987ef00ce033463f4cab93462cec4d24c73969e31ca654c38b1465329e13e82f5079132961c582ce9943324c4c84c8f991e26dc65089b899471b2c13e8b24994331943f787eb06f625d464989b30ed219744d84c9f8e1e20e264ec38f071a289a64dc70716bd32660678a1e992f2cec48f4c9590aa20f2649cc83192317bc5344c8f935e244c4978c8d85fa238a645c4191913001c4534c8785421f52638cc7101a13216414886499071f94640c361142d31fe1c6837b18e531f642e884898f70524416886c98f3170463bc4150a8131d6434814898e714b42d786330c6a2a4441f886d029203ac2c94c7190c62822637c635152617045134c6d98da0c0c17c890698db243417e892898d71fbc634c37b12e9319e63382f105fa2492633c90705d22422632c9b9135a18044d54c6384261c12630c4e909e6120262fc3750791317648686c11301316e2858505144d31664b4897f18af0dd419a4c5588d611bc3e54c5398a6242418388ea98a70bcc17888e698a32544388894c9387273c2d989c2989f049c0af4c4d82620262294c4e90a51312e279844a987b2f5461e4c4986f60e2c4a04bd58fde2df45ea4c419882311e4f3871113b131163ab86f0988704b40714c418cea276261fc7110ce930f64ac8abb127d2b9657289e30e22275258cc92313c22c644ab479d89ee1e74310c0390c451876310803b0c3930e6098809696a304c404d41af835e0b42572c70b0e36274a472c8e513592b7e3358aa18cda003a472c56d11e9238600488e091c7063452b48e180ea06a6162823f0351237624f84990b3610bc2a848d385420bd45a842eb86ea0bac1e448cd828e0c041e748c3854e0dd41758a32916f062c33b48b3902a2b7a44fc6a91541224612d8c388053227c0144007913e001a41bc89f106d216644f8858806f233401b488f919a22da437c8cd10dd20fe46e883e905b2374416482b91ba20aa421c8e1108520a6470882890e72384439485d91c2217242ac8e110a920d6470883485632394158487f91ca234a43ec8e51165214e472887e909b2394429484b91c621f229bc8c30a6d0ac644782b0908722441584037909a00da41fc84b006d00a64218028907b20f4014482d907e00a2003c82d000d20ae4158006905320a4003489b8ebe226a356c6ad15c92b5e4098ad6961b0bdc5864a8387622a0a5efc6a917bd30ee1898bba96bf1abc5af4bf784662fda527c225149d2e9625d8ba4987308c414e4c37828e0bdc1e54c35821217ec619c02f06e130c600d80c4985f1d643f64c2d8cae19440ad857c985713dc27487ce98531f2427587d0984f006c2404c25893a13e2604cc091349308e1c887ec9843006c0634c1f83420802423cbcd0ede20ee01b884711ca20ec3ed87190e2e00a260ec4270d15306e3bf877d007d306639787310061305e11582b6982b03d43ee4845908a00da20dc45708b20fbc20d4c1384b2095c1664c118726303e30387ee981b1f74605c0f50571210601488cd1081036e06d800e9813268c603c70b0fb530162d9899a98071f2426287ce9803180459d4825904a001a5ffc3f70fa922262d98ae6904f09fc01488271111)) (q (ReplayFast.packedGroup 6 0xbf46348ab71301366654884df08ad31a66348cb112e92e3e0338b8e9b2f15c42e98d4a9b2b364c5e68839199b171c39087d8827b14342b58ccd196618e42e4813c9b271c8c3ed4d918e321f6a6c7c301028e0f326c6c1b10d25362e1fd84bb085d36262d28d8798de15626b6cd6d125d361641a883c9b070ddc1bc8a0a9b03051c0364d7f8c66044c31d4d7d8a1612d43d44d7b828a03d431a4d798086022a669cc6f19a615626bbc24b03cd35d62ee85549adb03ac4dc4d43908222141508a571a8635b213cc2790e461eaa6b9c767041a35be42088849adb0ce40c0820c9ad306b45ef4d5b8fbe168a09ec13d144d353662185a8995732ac2d14d4990aa01b2075c0eb1a9a245c17e8d491ab634dc4ce4d5b8a720bf42c08d5a9a9b35346b1c2fd122535364898d4d01d533ce425820c997b16d465e4cd786f630da075c0eb13591426284870d0f51334e214857e997b032c2c940eb81d626da655c12d0b5131fe0a4883f10d92a1631c84af0c69231636780131ac503ae07587ef118a2a143f5875f167626cc63ac665136131ce0e682da98df03e4029807e981706d45454a8586f62a120f0c5dd1a7d03ae07581e0950b26d44098974922b0a8460540eb98ca26dc2fe85dd0b46244c17e86050c0e14e4075897505420ae402c8559097629a20f0c1e11359232e15082b9066a0ccc030811919e509ce41f88cb0c190786462827303c21fbc1c7838d06f62a1448a89110a5a16bc2b08c72950b1fbc1bd838d071e1fac54282fb18de269c4cd89730ada204c66e89a50eca34546b28a2518b616c43194c6f99a631fa542c7ef06f61fac54289a7133625cc17e8813134a1d946b28cdd18de16d466b4c6f93e61fbc1c6838f06f60a8463a82b883c318043038605122a27044cd8561195633746b481e1071a0dec6b2883f12ee337c4368813029226fc62d863a84e723141398cbd12261fbc1bd838d071e1fac63782fb19a6269c4b98cdd102626943b28d15141228942538a6899a717142e0806705f60a8415d8cd30fa931be3f7837b071a0e3c3f582a118de269c4b982fd102626943b2883f10da27cc66e8c0b0292340e62d863898df17143f7837b071a0e3c66e8c6e997b244c65e8d029a5f12dc5124d03933218142c08cdd19be35940f0c2fd1a060782139c2a1118a09cc6b78d6d0fde0dec1c6838f05f631fc4d389730ada337440989a51a2a34ba63fc7ef071a0e3c63f4d7183020aea63fc5631a0e31fa6b7c2a1197a35b64888d6b85fe2ba265eccbd133134561508afc997b1604655ccab00ce0bec1508d15057532ae1c686050c0e31fe03382fb0542337415d8181081509ce48988c504e61fbc3f5837b150a269c4b98813134a32ac3af866513412a163f7837b071a0e3c66e8d6918dd09ce4cc88c50ac232f46b486050c0e0a8463f82f507920cd41398581145a2a1263fc58103c30bf463f81e0997b32f46b4c2fd19f532f666e837b071a181430389b713e225d44098845136a316c4348cbc9acf1f6c11483329acb0e3c1c68a089ac72a4427084569aaf1c9c45b4ca5854e3292462c8c5125d2f462ba8d4a9387051c1e548c597a223146ab89c30fb9355e4628bd11ac60bf46ab4c058b8630126abc8c517a2355c6b1c91714c624526abc8c517a2355c6a44d4f866a161c3f74d4985420ae44dd87db0fba12dc2df8d4f197e35226b0c5b90fb9355e5e88d4d9a9a298c6ab4c759a0e18d442280f118e935365318d4c9a73040c0634bff93421d7c4d248c5918a248c17e8d39118a248c4e78bff17a1357e08d81110149357635786789a87045c6a14bff8fba2f342d685c71352238c4ec82a119b60ae441e805910aa15542ac855d080a10a44cb86cf1a9e01b46a4801317fe11526a7c0490fa9231669c858117a2353c48b82fd1ab5173e2e7882d1189356e15087dd0fb6302c6acc4b70b9e231c66d80289a9f2f446a789130b020bf46abc2a10fba2f3419a87ef0b8e181c6a14d4f9a9e244a659c5c71965354e5128d531411353e5e882fd1a9d355628086389aa718146838a910b8e31ec31c4d5188521a2a6a7c5811a9b1f742e38bcd071a0e3c1508a5719b6350c0c08a2510820ce450488850c0a083442387ea9a9710a42a84d4994ae336c6a3c181143d351621185509a870a8466d82b9105a01146a0c86701a534fe5fd85549a7b000400285369a7734c44e74d259a4a1fb269ccbd11a6e34c448b4d3785fa0a843ee82b91a6b14ec3ea4d33841a0ce2698c5c30fb9341e3028d0697a32f444974ce78bba1f946738bce9a5f316c3194d2d92721d7c49a4d2b80ca029a694c14711d1017e2b088451412337c68e85430a821054207883900be2092205c561108a282466f840b1a3a150a205c06500ba20e420588249a4f21f45044bd197a226b2692c65d0cbe271c691c769139134864e5875913912f465e889b69a3f337c5768d1d8a5e14c44124d1b80960232687c1790439340e68a8af698ff336c67d81811a2a343c1c7838d0fd231ba5e8cbd118fe340c4dc4d09930a0dd44ab4d0392260bf4681891311c62b4c4d74c6f8ac234240a48c6e83c30a842b082bb00ce018466d8cfb0fda1fbc30386051a36342c4228a09106221a4443883910c6337c0a480d30c760cec283850b02da005c14181e09a370934129825703c20cec0f180d30d9e) (q (ReplayFast.packedGroup 6 0x366e1258d9a9d93132c0848030999314cc6644ec7855a1f52762cec11d870d542f64c718b32164408b80ef18e13b063f28357151d3afe1b28a169d7b148c2b88650963f1c9458f4ebb87561ffa75cc8091d6f1e541d487fc9d6b1984759c663001d3ac63f68a871cc209345044eaf8a46205c32d4ead805223643944def9bde1692755c29f05ce0b32754c1451d4f171431a4ea5820a01fa751c907126a249449488c3124d3a864d88c0b12bd3a7e13d8a269a3f019c0a38e811cf6029c68f883300313a76264842e9d3715d403f4e998aea02fa74bc4bb09410a7611d829c9d2b0c144e14e9381f6038a748c5e714b108ce119821c9d1f0a440fb4e8d85d22d9a6acc4d51ab106fe0b681be9d17201c3f24a1d882a103c50e4e8997f61562742c2551c4d078e7438e851a2e078a742c677116e3a120f1ccbb1412078c1168a249a2f06cc68b8692990720546414e8783163a160c18a1e9d070c441cd8bdc9d03061c15182ba9cff0c441704e7d900a1ff2738c7b50cad1b1e3638e709cf7063c15f4e798b7e1f7273bc60b0fdd39d60a983ea9ce716e42a04e71831a2952737c4090cf139b621b8bbe9cd709d462d4e6987621ff2733c385144d399640287fe9cbf072c5ee8e5f03ed398e3c786191005398608881130fdd397e12f829c9cbb200c3db87fe9cb70ec44014e5984d2075272bc129012d39560d682e29ca70a943ea4e4f84aa393a728c16f02ce0ada727c2490791393615783790669392e15585310fa9392626985129c8f18ec26a85108f4f1e9c1e74e45881e1502721c52d0b72150a720c50d0f5938fe15b8e3d84560f220b8c18702e138ee0a283ca9c73180455d4e37853e38d61738b129c6708641a24d859b0a0052718c873032538be26f86909c5b08641d983449a8f06246a34e2b85ce0dd41e54e298fde2a1c1394e27904a3662712c38114c9388e68e8a089c431dbc4224a919522143a70fc393059e04743f7467d8e4a19f470ec4b30fb1386e02280d09c33098c10f4e1781120b3a70ac5cb0fb10f461e882c49c270fc42464da58c36168a360c6c11b493846130829a99fb0de467e4c0f871e303a554c7651551383e40387fa9c1b01a42a14e0b8eca18143f54e09830e3472703c27518261eaa702c1c707460b82701c18f056d38061c88c130fd937fe1c082cc9bfb15e40614dfb8c2a28f26fcccd110e206426fbc75f0f550bae13e82ea9beb031c061812302c137ce09585aa9be310542078a1e9bdf13bc2d44ded82c6057432281250ffd37ae0c786769bd300b401587509bcf0d8c1b280309bcb0d541ab8bcb006213243f24de381b216a26f0c3f90895377e291865a9bbb08d41a24ddb8242194a6ecc24f02da082a6ebc27d0d961eb26eacdc10ce9374e093815c9ba30c3c4724dcf8952105a50ec1871439373639387da9b930a8c3ea4dc58d521d7c348875f0fd6137c6e487ed1b8a047c354871b105e22bc33a84df07de10fa6e5ca251b3137263af86a90e361ea422786749b8b09545ef4dbb8cce367e334800e9b33137c6acc11f141134de167825505a129f602d82a50571238e2aa8557021229f2462c6dd003611fa129c8e31ae635b446282531a6e367c6ac425386521f5c1b4881704a634dc6acc8f50ae62662129c55d0fb61c1c1508cdd05fa189c57482530a461b643e387551ab21faa462cc8d1b3235cc6b6832911c61f5c1b4881707160dcc4a68dc51b7623126e2cd9f1b33238c69b8dc51ae635b419488e30fae0da440b838b06e636640108dc906d22514479831302b60fac063823b020a0dba6e4c7dd0b5a0bf41508d3e9b330ca43eb8d9906d1371615082fb15d237126e3c609155537166b6832911c61f5c1b486271b8a094c2b7c56f1311371604e801d1ae635b43ee87db0b5a1c1c6e24d999ada35cc40b85230fba1f6c2d687070cb6056c00e8dc4918b323447d425385f60e341c78cdd0fba1f6c68a84b70cba094c00986cf118a1fac6cc87dd0fb612dc66e8c9c918b23145134253931e32741298aaa9b3f0bec6cf45e98bd217940184dc5902e148c36c84810cb61f443e384f502a6370e147803e9b8310142a848e39ae635b44db82fd11c626bc1bd89750e7620441af85ed0fc936fe30487ea9b7b063436286769b77056c18983eb04760dbc08481050cb6031c29180209b73148432d4db78a5a164a6dac05100fd36ce14a87cc9ae706044894d43866634ce0b482270419336e35e89188b0f019c05142538b9e182464e418184a635b466d8db305420bf43ee87db1b260adc6ce89150e421c2c0c08587066635cc3f64587922a0a8441c8d431096161c6994db38542189c17e88e319ba1f743ed8915096e210446b87291ab21bbe19986ef0fd935663ee87db096e0bf448a8c9d0c1234dc6ac4cdb84a626d43f782fd0fd61d9466d87dd0fb624543908c9c9b6316f42df8c9c9b5f056c32a4dad85ee2ba26d5c24306cd36a622f83f9085d369e2e985549b4b063459c4da38fd62cec3af89da84a7094c4894da19176143a129c253136e35b445982fd1b3f238c4d74d9d871a366e3b387ec94f31d1453c4c8399060d7c2f64c698a1e00a446048b386c222ca129c2fd1b3631a412945b78b6e1502129c2fd054226041bd8af705720cd41998a870fda060408c804501da094c41f8a09104a219c65f80d29b37) (ReplayFast.packedGroup 6 0x41f61868bdca0f70c3482e5079980e26d283bc35b02bd39263ee83350b5a346222ac4551c92116283ac30d1ef941ce018842b0aa141c660287dca0df199c007506d89ce111a835c5730bd21552834c795007d419e40f87fa9bfb00846fe4b338ac22cca832c97312ba25144d08e831221418e3bf9061851a1f2a82fc70502fa0872710c7711c4141760e582dea0b716942d180d91d6312640184d2f87920f2c3ed87dd045a3ac40798d2ea0b30c347655057a0ae23bc17788eaa0af0c141798940a0ab23fc182897e9ba7196c6e98650a0a7410c828c7e5209f17bc6f3504d82a20ee40498134a09726d4824c75f1361411e38489b29b1f09f46c750458fca410e3a08de69e3726ac6d8cf1b1b6241063b28dbe9b63364c6d887dc9e3736746c987ef150e182c5048f1b0fb940fe3c3803e99e70dd4679503d94c626b281dc5e71d1540e64d68c01136540de1bd8a6ea06b29bc4d6503386ea25d2818c7950ff940be6588912a05b0dec19941cf839e070c373502b8c2e00fa814c7c30ca9409e3b489b0a04b0d2c1a48030a0472d2c4a350218856407e1ab9000a03b1f9480dc35714f140662438a26a02f1f6c4db5015a016404e1aa8bcaa023283c4da500f960626da806c615007d402e4028ec0a0130d4c4975007960626ca762c8111d8940164899003860625d2571c7ed150e2b8a800c35500613ffe3fe87ff04ce2fb27fec0711e953fee7fd89190d7227427fdc6ab0d8a246a7fcc52f0a6228327fbc0d900613fd636987831fe711143524ff18d5619d27f7c72d0e093fb62ef85db00613fae0cb800e9fbb0c3c03d8fdc9fd308fc0d54fe785ee29f27f2c7fd171e0b8a7f1c4c9099615627f0c9eb070226027efc94b036a271a679c2ef19e53f761628a511fb708fc084836c9fb319840074fd7806228ac24a85a29ce31ecc7384fd581fa3e227e9c5550ab215c42174fd18bb616a23f8c3810fe13f367e687049f9f1dec38287fd1f9b19b4132821c9f9717846f34ebf9d7e1f927e4c00b012d3f1e3ca88029f1304a47c44fc581fe05727dec1331f792e4e2b286c317253f0e53289389f831da449b4d738dbe35ca7dfc2f312493ef609585a49f7721c47dcc8a9087d3ede3c9803e9f6b0ee47d9c3b7007d3ec60da81b903213ebe13d83c89f5b056c32c4d6f9ade3762679c2a70fba1f6c6c98a8b066a0ccc25b80ef0e1620e4727816d19e53eae00d857a9c37165c2c881191c353ea603980569f4f1e1c3fd4fa58dbe1f427d1c3ab1ed93e8609780569f3f023c0074f9d8c8e056460c87cc95c3071c5704f9b838a07f27ccc4f3152d3ca63b48f289f2f1fbc3f5859104b213745714f95897a128a7c9c965031a242a7c8c12f07753e3e2d585a301fa038a7c6c02b0bf53e2e4b5871b12c93e2602a80e285db0bb45c5c37513851afe35f84130abe2e2a7c3c6910d5e1aa448f4c05980a26742dc89ba9f0b14bc0c38a209f07130c2fd4f8189ca12e42934f7f86d616ac2d180fd098e17ea7bec1c705b53dee08283709ef30edc7ba4f778f1e1fea7bac7910ff93dce136879a9ee3112c7b7c47f090213042194f6d875200fa7b5c01b040135ce00d81fe971f09ac01f42538566094a0c0c1db03010bee17d8b8e8f331f9c6b940eb856603aa3cbc7151bd517de3cb803d0f3117ce2f9802d0bed094e0ed82529ed31afc5934ab18ace2ac20c0c7e703013b7635c8b529ae70acc6b940eb8fce03aa574c2a115d132be17a8cae999f157c66748b78d5e22da6abc6af1aad38161888e049b9f0fc46e74d1b822a346a687c2631a1d08ce3408edc82eb05d41194f6788fe139c2414e5780aa395a7b2c5c50a853d8e21485589ec30c2c1d382da9ebf0e2c5454b6785ce2d9a7aec87f14113d6e0da8eaa960f04fc583405b80b60aea790cd9b1e413d661d882da9eaf002403f4f558afe15527a9c60515553d4603d8f4f86360b127a6c3811d552a5654a847a887b10f43484f4b8aea15527a4c1c305b53d1e1ba8b289e8b0c6c2ba807b18413d0e1e583cf04960a027a0c77b101a3cfe1d087fc9e7b0a7c1684f3b8e121ea2585cb0b03793ce61d38ae096731af459c4f378eea1fb479ac2550d253cce005807e9e6312dc258863a9aab18146aa4f2f8c0e3cb61c287ee8b0f051c18285869e571c7c41c4f298d5e2d4a793c81b0f993c9639687e49e47059c33b4f218ece1eb278fc0f3079516162c286f096df15cc5b74f1d853e0ae278dc5bf0b7a289278cc5cd0fb93c5e3ed8f15845a0f3a74fc2751d3d3c4e3918f1184f61eaa787c1790689308e3b38c229e1b3ac41e54f0b86222f7254cc38315313c260b787d489ab135427187a89e0f1d645c34f05893e168a781c27d079d3c063ac8abc9dff1b2c5a047a78f4e18e25dec2c500a22ef2558c2ff15d2019c5584efd80aa169277dc40108953be611683c89def1e941e44ef585c607d416e4ef38e4a1f62778c5bd0fb1305660a82be9ddf1c4433b4eed86220b72775c5910dda1faa774c0710afd3b9e2dc87d89dcb170c5734ee387fa10ca770c0e10b513b7e1fe842e9dbb0ff474e4d71854635c276dc0c7018a014404d4ed980f615526f0c4811bc2120a76bc03710f606f276ac2970f913b4e38486f0967f159459f4ed185be396416e4ecf80160202765c2c5020a3b2a766c34f06a200c2765c2430061)))) (q (q (ReplayFast.packedGroup 6 0xf4c771c4c71dc5353656c836b17db002c1edc3db0b5528ee3e6881995ca1f6451d43db81fa04ac07143d38cfe440c7de83db230a20648bd83d31a9a461c7de8d8b17da0d0a40cd1850bfa440c7de83db07a635341b98405007a09b41ce83b323120d0c24c8d8b08de11b47fe8ecd0aaa01cc018862306aa374c35388190dbe44128c2cd4d07a60f6c51a9184a207440c1ed43438e0a0d0c2d4518987fa003a1edc67f07b54616782800ea2ff168c893c49d007d0f6e1ed83d3224e3ef48c09185001600fc6f784f7228e44748bf51859a9a0f4c8938fbd230a461e20f800ea30b362c2d480e3005a3b7a8bfcd8b22fe10ba8c0c5a30b4a362c8a3911c87b735341e991271f7a101401e917d07fa362c3328499001e11bc239846d0aaa451c2d285fd2302188c2aa805100ea0164134837307b629a41de82df05ca45be3f790ff92de2e1449e43db84be09a413683730d4e45bc1de912907b61b8c87f81f6a307253417988faa2df0e8c8b7518187521fdc3f2916ea24f0dac893917d007e168c27b8ee322ff00bc7e6517d84da318c7e6517b807e13bc77043dd946a0f742d1517987ae36ca8bbd16b136945b68b689b8a2eb12ec1fd842ca2e7259c3af896aa2e31fb44f38c0713d52e9e5d3892e9d43251c7508912a2df01d41b4516d92be1e64497516b8e1626ca8b4cbbd05bd34ee69d89a8a2cf02fc16a80c6a2cb35b44b75163854235aa8b0c97f14b625f289cc03d07750f4e33f913907a5457e40d87cd0dc10f761fd800e87a70f4c7de83dd21761f948a383d71aea11bc6c585a30fee190c1e0915d807a188a8adcf93124d3f067e08934a2970ba415c5135861606a21eed14b07a60dcc20283dd2269456632086430f99455e02a8096a2ab27948a9c76913bd3c9e8a68f26a29742ec095914b0c321fe43fb8611229a00fc12f87cd22a3101486d514f92d22594587896aa29b11b42608524a2970f4c89ad0bb0256451c2d184bb07f644d28a4c80d06d144be2d4911f81c2003a2afc55f13590f4e88183d2a1d317f489743dd8bfa447a1e9c36b224e10d420290e9229645241e0803f0b4617f427b83dd07a6450a8a4c36b224e45228a5c36b224e0dcc20286a72296444c2d1514b86d64526509803ea287204c3e650e980720dac87485a3228617f412f826d007a10d41b98405225e1f344088622a2871fdc3f250e986d6168c8a190e90bfa10141eec373225d0f6e1ee83daa28f014c89150e98c221014874514595e627128a1c25f04da10d420287cd0d4e0dcc3fb911287b70f6c32d4a3b93ae279451d89e8a283412c620513f92da24ec4c188d3124110d623684c1086944f6016802f06d944ee22f83f9086135363368d4d22730cfc85d50dd8fde27b26a6d0dd1f7a00fc3318d4ca26f09f44bd513182b200c2572cae52262275a6a6c66d0072353400680092176038c891802d226b44742174d4d8cc63532899c3b3076a00fa6a6d1031a9944c64f2870913d144be3f7912d93b2279c58789ea9a9b0034004867f08660dac0168d4d0b45412e82587eca25703ec2d45129902e1f32893c1330256169a887c0eb12da242c4b2910f12d144968908d6d12de25944b38dc512d5448e07c80e2a24335b44b6511f8d4e444286ed0dd007600247498deea23b11bc2aa511b85420cd288ccd3113593f7e7ef8916a22f0e9c83351159ada257a875d0eb133d444e2fe91118fde3102887c7111b79443652d89b0988331044f6510b8fda44264e9876913a1441e4058650a1ef43dc4d8510386d6440a882c7ef21fb43f449e50f9a1f227b2881c33f0b5143fe0bf87ef21fd440633c89d6a1ff19e44ec50fd92462d744ec50fb85323c9a87cc92313b2311c6de893c9737275c4ef8921173624ea87bcb2313653b9677289b6a1eb101487350f3923e27546de8938a1e31f941a6881ca1df27a44f28b3913ad43a686b86a721d143ae2e189c4a1d343a487550ed8cee26ba875c99f13462c3c4d250e995ca43a45ba89aea1d32bcc4e550e7935e26d4872cb0f1365438e47f8b0f11f543864d689990ac623d2772c9ad133226d477289b2a1bf0a7c51950dd867e37ba86dd0d721b32b943ed50d793d2279458789d6a1ab24e449b8b0f1265434e1ab8030a1a304bc0948344a19f04a402a809aa19b00b4017836ea1971aac3494387870e0e2450450c98366431e3b686929b73205c6dc50c58982131c32d50c3851643061d183eaa17f0a5c36a81fea17b104c5888f8594aa28b42a38f850a8142ee6f78ba50b5142e62ee87e50e6629e407d8105216f37bc2d48ba50ab142d629689aa9f37065c7cd4ac58a462b126c2c145028e3612859c83300290e6644e83988dd31a9432e86e89933032c64c4cb1860632c2858c36b08f9414e4029052a15f024419350ad8772185c40150ab935a26242868dd6a15304b4853c345046a087a852c0df007d1d1e3a38a5e9cfb1e2473e50a3911a3d0a850c1c705c5427e0c38820a13b0ee401f509b8ab202b42a850978c86425a84cc3152119425e31f8550a12b1b5c7f94e0f8c2a383a849c28b03ed2ba657488fca123159c2c3508f877202541714ff38f263fca846c3b92117024c1705089828e273a843c8ad10794216188905c95db16bc576508384be1f32695c1411a5542061d283a3007d08f63e787c7047a0a6283fc8731079) (ReplayFast.packedGroup 6 0xc4144826e96331014219836b005a168c2d48c430bfa010461e8b18a3cb10148ec861323c247766b691dca29307bc8d3846f02ea45242aa91e106d1478e8e98030a3c301d455051df8b463bbc2d451a78cca1b928a4c43306d600b401785a30b5204b47c48c1b0e0a343c1714da983de45242638da9085e11b4612877b15b23fb48d381751cb9469e30d859b18c600fa8a4c1ef0ef605d450a91a708da452440688010f9a186c6e151dd92ca242c8ad8d5d12cd47662d28053154145260ba81ef0ef61ff48d3846f0cda45248ec91dba3a215528ecd13d0865475601684330aaa474e039800ea3a301d400751cd86d600fc38285a904c63e2417151a783de362c217802f1f9e203489e4ac185b6003c0e6803e83df2b048db8a5903dd315e1c5894483df2b048db91c503de11bc36991a70dbe1a9c62b4b1993b225bc4f0892312ae26a415381b505e21f5433c852f16321a4c1668183104a471e270838698af46dc8888c571371444685d8d751ddf04b48a34c578bfa46dc202843306d6129c2d4812d0c4627cc26787ef0fd62b5c8dd91c30ed219e44d0891b12ce271c4be818b1d5232720f7cac1236e47142fe91a702ea362c21784310b5200b453980c918863e245e2805303de30f44b78957130a0a9c62b41efa3b21b941868fad03de0b82560d1a70d4e2b0477791c708da1b4c20286130c1e31042fe9111102e2d6e6e18b5aa22347548885153a2a61faa8e3d1a715823bbc8d98175080a10bc016802f238e17f435391cca38f183c5d286130bfa471c37285a9188600fc004828d038e088413787550fd626e255fcabf04dd471e2d48f89007e443e0e882e29ddf2b042fe91a702ea101435391d108de11b436986df238e17f420291db084a477488791df1dde3f7476c510fa21e474a8efceef11c2003c61c82e102e60b142a7807d188642ea8e9d1110fd644247e0830b23a646ea8eec4051881476e56c843306d616a4016802f18863e2409680090c4600f427b81d521f60b841858eeea3a317f420286a71b1610bc2188c41005a3f447c491db0daa47428edc6a7239a1b948ecc69d05c5471e8e38c40a3af26bc8e789b6a3ab1fac8dd91c323a71da461f89dea38f472c8e387eea3a31fac8849155239f30fc4d951cd988244448e391c992da0e2c4aa51c7a38e0e2c8e44ac1a34e2b048e086df239e205c8d991cca39f47047bf84250d4e294477751cd88de11b432851cb92da277c4f289550ed228428e4d1c912c9471e8e3894ca39330fc4b451c798a219d2560cac1236647162d191b106d5470e4b2837b12f52b068e08f7f08da469c40d84050d4e31048d885ad158147066c5842f237f131c2d14ac19fda2b043ee91bd92da0dec4c151bb92d20dec4bf51b9831a24ea8dbc5dd15b146d614787cca367174c56c4c0b92da24844aa898305e20dd460551b18b46460401d8ba4a35f1e2401f51a782ea469c72e861b0c3219bc0be803f02f61e243fe87c504dd46b61508338a35730fc4d751a9934634c44e451a78da61e046c5842f08621ff4401802d005e3f443e2861b0c32038c004803f04421a7413751a586ea25ea8d1d1a30ebe1d644ed51a393ba1da44f151a18c1e13e2559cab3001d467e58789a2945f0ecc5174b7593b227ac5ba89eca33b1b6c36f842e9a0326d468087eca30f04cc8c350df93b6247486f895087a744344d9417587a645e40ba5127807e309630c878f18490b56893870482eb0f4c0ba82d50bae459a16ac4c7232e0b528cdc4c71d9946663ab8b40a32f0d5451541758cfe05d28caca510775464e1d5803e94670bc451943db8016127c1ed51918bb200c25e0c989135a26cc4d88bc11369463e6f39114a31325744d48799125944964928fc114213eb618682c49a9b159c47a4a3b89f200fa1e1c80915a50f064078fac85b30c3c16242d5821217ea0bac3fd14760f4c6a6859b22fa04cc7718fed0cda17742a785d30b3a131c202842f08e611b48c4918f0c460f0c1e0800f0cca13dc382805702ea08c416a82d914a207dc892518f826628ba8c4c1330cda1a9c36f918907860f0489a8d6d12ca456c33c518982661fdc3fc86191b663ed41dd4d4d87a635348bcc5dd22cf16b48a0c7dd136d444e4e68983127630dc481510380ae003a86bc78f007d302e4b6895513be302c490508395ca1f6486b4a3b8d4e10141b9916707a6440c2ee911314752fb61369082947728ec1e984c72206459c2ee85d306e610143538bed22f245048a786d71ada29448c383c0a2f3440c5f6846d22ce0f4c35384050bba174c7f686df22f23bbc8c2c4c714a145e6620837310362b025f6c3d3098e362c5f6842e95832b048a6c23b0f993bbe6b6896912ca25b48ad8eee94770f4c88185d3007a45348b38fed0bba16b4202826d0d4e28ec1de86a722f2206251dc25f04da0e8c40d8a3aa2cf0f4c88185dd0ba616b420286a722ce18648a686190ff21fdc099803f04be28ea8b3c3d322ce002c1fd83daa2cf440c8c383d31fda17742a4854f0bbe174c2638405085e11cc236918522ce46228c6cb4901c5459e2d686a722ce206440687871b65459e2d68373077605848b3918b8fba27344c18e951205462601f9187807604ac5d285aaa30b0f4c88185dd0bbe174c01e803904da0ea45d285ab01c61fec5a486d3103d441614a9142a207)) (q (ReplayFast.packedGroup 6 0x274448d897d11a624d22afc9890abe266289bd137136d2dd65ba89dea4ab1d7c5c3503f8f1240fa929c95f06f64432928cab719fe1faa927c799249b2e1c494524b8716251a813c9b3204e488a055c2db01560b8a2b7c56f11e949264ad837b12e1491e12a8272a48b15cc76c524381e60f3a920c7eb204e26ca91fd1a913c948f63f589b30fde1da4916523b980e254a91cca11128d48de4b58799127148d64b48799126d48ce02a800e9a1334244b7523192da258c2e1895ca45f46ec591922d92ce0dec4be522ba346251c508895ea45304c409485a6a44f2f644a25225936a26cc3ac922392ea2e1c4af52218c2642bc2d2521f96fa2492898c975170e44c43f64ca9854e0bc465451f5a3ea1faa90ec93d05f2261267fccff1301486e17c8d2ea43308ec1b75217922a173a90ac49d0c1e168a909c97524230dec4af41d78cfe075a907c5a50b5218645d2520d8666045c069520b808610ec21c8a0ca413007c19081f6a40f258c6438930a29b258c4bc914d129548163d6822d0f5135366a68998a4070ce419a82510419480648989b51e0625d262cc9b7128e1f6c900870b12d20a9c62c520192d60a9c6ed83349a8320b46a051ff863e02f28fec95f128e25d41ba8ea0a3ef257c8198946a2ef45dc3ed51d99392288c4e351b7936e45be3ee9137935a170c4cc507f974a0b5430c88009eff19e433a871f1e4f41fc0c84ddb93020dd44a94bd58a8a03d42a0445fa26e24620f7c30d1581075e22f91b703ae07bc01d8cab174a12646c58a6908de11b43f28bd5103a184c6ed85a497ab117c8db81ef19560dac6c5846f1aea00ec5d2861b23b107be22f91b703ae05d40f78f271efe2f543f291811906190c2fe8da700b2477c24c8d8b1bce47dc371866d239a3bd40078ffd20ae47f48b790ff189245ca8fec7eb21fd47e677a866d23992f560f78f271efe117c8db81d702ea0dac33285a30b521b8c2fe860f190647544af8bd513713c9e0f7845f236e075c0ba91f70dc21b8c2378f27084a35d45348de700b219b48e68ef5174e003c7fe9057057224ba8e6c051001d3c9e8db843306d600b42d185a91e4e032430c803f0f221c148e6820323f2257a8fdc1470f4d47e619c91e5854e251a8cfd19f133d46ce4a68951161e254a5bac5c3138d117e22f91b316ea184c8e085a508de11b46ed4b7583ae07bc22f8f7f236605d420286a723ca17f430791f70dc21b8c01f846f0cda003c8fc84250aaa477c03986ff0e0600c4143826f038e2dd28fcc5fd080a0dac2d4915716e947de33281eea3cb117c8d985a323020daa475c2e905fe23aa7bfd1b30c2247042d185a508de11b41b586530242460222fc1ef03ae05d420286a723ca19947bf85fd08be47dc0988ef516e93e2e7c587daa3ef075c0f786651efe117c3ce8623007a47b624e821d8e0a19b411a821c96eb47b45ba91f5a3e61d7c4a98b7d12d547ce4b38b7d129d47c60ca81f6a3db1fac5ba4f2795b210cc1b5802d005e16a46558c4300121e747934fff8e0a00f410e4b8b8f2200fa22fc1d703de479433286e10d4e05d47bf845f08da30947ff861b17163fb48f5c59b007e37563c88c6297171a9c0eb81ef23ca1994370846f08be11b46128f7f0c3605d47ff84251716155402c91eb006205d4353803f0f220a1c109826f038e2e9c8f691ef1baa25548a5893aa3df25348a589329bab1c6c6ea51ed92a6452c49c51eb80e62a825c5d1eb0b5a153c5c58feca3d747842aa51018e363fc27ffc61b080a2b641b585a923be032401f87910e0a080c7ff91d5103e44045d389b70fba43ac33a83391f15440618b82c502fe19e488091e9a1d61f725c5c19f1f5a2e2a8f3ce9901860c740b04f7fa2ce3dfa5c5c19f058a2944172831b0fba25b44c189cd12aa2e2c48151dd81ba003a7bfc1ef0cca075c370846f23ba3dfa8f2c1ef03ae199437151dda3b215528eac03f22af071c16d82e3062a455a8d8c80305aa168a8d3cdc51301463e2fe912d22bb468c3f54da9a36242ec777855485ab13c45d241efa1ea075e0f781d7236e2cb46d4919d0dbe00bc25d84312382477c6558d751e4a306c32182d4a29b0a9c1ba83309b5307bc8d381d7236e2cb479287b7102236a4212918ea2932564898c381127d36a68db843306d600bc2d18cab05ab457482f41d7880a36a40eb82d5098e46cc217919d0da6452216ac1d71b5207bc20282d5195612646c5919d08de1b4c898914994a24772898c1531d5d0b560eb8da903de0b548ce86df052e00b401784bb086247042d491df188615540048c1b22b23c9e382915d04390b560f78c1b03de469c236846f03ae36a416a8425230215548ef849d0c46205c7578db322610b56219836b005e168c382866d043a00f414791290c45075e6d481ef03ae131c56c854f1fda46cc217846d05aa3c9c37f866d001e03742d5813100ad3c9e40d914c85ab206c60d87cd04620a2416a41d79b5207bc0eb919d0dbe00b401784bb086247042d491df1956310c0048c1b0e0a08742aa803d051a456479350af81ba2a8258cc2e305b642bc00741d783de075c58c86ff19552c660eb81ef234e1b4c236846f1b522c648f28554963300e4219836b005e168c30990fa83af07bc60d81ef234e1b4c6d4914908de05d43538b19084a15548ef849d0cda1c0c8ea803f03ae) (q (ReplayFast.packedGroup 6 0x186c95186611d6a03846ee8371005a0424952c4a31dc14a8e4069160a50b261c2e1898aa2f745ec51a527da4fa284a8b0cbb3007d38663ee8f5a972b18647d345f78f0e1f321cfc65f13722e542fb839f232e43c21cfcb950bee175c8d18eb514ee28d21cec39f073a00fa5cac9b90bee0d4c33186610bee2b5c36d8083254617f48b091970fca1f0c1ab8355006213342d08b95250a0d1470c8b18972b31b45ca926321bd458601d803d001e45ec0709160a547198c330800f01c228d48b0ca2b22c23772942c3af2509437e86f8936a5433fb42ac529f8b4a168c06c849500614a764f28b6b13d14a6e2d69299890a168a94bc0e1146a37742d58fed2322042425e85faa52b468c5c852939fda3a6e2ac8e9b0aa14a468c8928f8cae11d432a45f78cbe17da946d05b232317548c8526f98de0d122fbc9b90bee49ba945c5d30aa14a2693c87eaa50f24841838902a50b0eb401f52838aa2156403d857ea4eb038493a8a34a503176c7664283908a221c141527f96ea1f7293ec49b001d49ee24d803e9f1b00bc7c652798ed226ca93bd1370fb943e663690f8a4eb16ac25e8ecca4e7148481252719b6600c2937d167146a3ad28b0c37307a543e68b090f914b634bc4ef50f99a5e27927adc9df1242260c4aa8f5b12753b8e01f80df0b5519fe3ee89e4810743e433f8ee3010549b64a3895f12ea0dd4935d11b125d31266248d08a3ff00848ff5269922626c45a98946a4c326742868986a37324440da8944a36b112451d51b3932215a44e451ab936e46960f987d8a33f26cc4da89af122626c4497870916bd46764ad890f131e250c4618970a31f2e544d950fd8fba27344c18b63120543e68bc80828b3b16746ee8fec9e533ca44e450d59322247449b86c7134540a68148652a0030bc44a24ae7936e44dc5734feba34a25927aecae50fb5310e2109000972b1fac3f787691fd5020e1fe80829583071c13749fd93fa0bbc178890c842f13a427b87cc83af25fc55d895082eb1c244da40838106075c0ba82170cda44bc3e2c5a117291ede30d80e11c5a45ea10bc08303ae07be51a8aa081571dec4014083842e1e848dc808324c219fc0eb81ef02ea101435380ab0bfa33a42d48cab18861f5c56081db0dbe467421884a714e637941a08ec50f6e1f1486a803f099e26e43f789af0cf219d411787eb1f82096487c876912fe1cac1c28f5ca1f3271c4be82f9070a21145138887028a3d0a86ac1c104dd2b0605585fd2372020c33f81ef080a1a9c87e87eb15823f0433c818d12361da448e4c438cfe10146214ff7936e2e6e3ed81f3935e1c444d940ab842e46e404181d724c219fc0f78175080a1a9c8e085a30b4a3fdc237846d0dbe0dac16a80df01b20d5411d834921f21f3440d865302ba07cc2aa817b015507ce0f98b9b187e48fa10bd1b90cfe020c0eb8405231e46ca041d2610cfe075c0ba920f01be020c86a86df1b16284c01f8789042e0704146826ea1ab020c0eb92610cfe46e40f781750d4e1b9423690d5165a483c06c840514621e2410b90e306e20a2413781cd173646ac91f50e38f1220348da50d582ea46c2041c1d7241e036406f9261001219fc8dc81ef02ea101437186e108de11cc8d986190c2245441aa834d00620584212808323aa433c86a80bf136a467c55890e2a36710148d98ff6a4cf0a7c6b55265a48226e27fbc5a30b4a12ec7fb526392a20e044bf526183ae0f74674912ea37319948dc523f93a624dc48e895123af063474651b983ae42ec0708d9ea3670d5486d51a1853e254c3608908a33746e4490510b93ae24846de893aa1d334bc4c04fe19fc2254a7ffc81718593fae4be8381129d3c0e1e98c5192ea0e044a34c4193c625fc781891c957f086c1a241ef83ae466c0f741f3929a25ec1c0910a83df075c0f781f308de15348748d8b1dc22afc6cf86e51fd61b947a7857e957f07bc0f9846f03ae43a46c58ee11b3e05d40f781d703e611bc8748d8b1dc2470430785fd19560d4c20286a70dc21b947ff800f0cda00fc0bd817d18820a3455f4c438d4e475a0f9c1ef0aaa49840f7855500ea003c0eb81ef0d4e10140ba83531db2155403a923f21d23b3425d85a30bfa109400f86e5195613048d091b30cda284c27b8c41188626dc37283470582457c0f982e10fd61f6c884871118a22aec4bf523f83ae07bc91f855524c301d46cf523f8aaa43a403a8ed9234244ec6c586e5003e4704655860f001e46ce0cb803f03820a3416081f6a34343a4370913b884a3b32874c42b1d9907be0eb919b03de11bc33f84309fff184472e4f298b86268a0f7c67f086207bc369866521e92b0688487ea8bef17f492041ef8cfe075c7ff83531dc207bc007866d0b4f26bc21ad00f247d07be33f81d706a610d421881751ffe3b8420286a70b4e07bc36f910715be19bc2d1817b135e310430785f715820b8c1878c428bef26c448989b31e52251a0f7c1d702ea3ffc2d3867f06a644ec21a8ee1080a1a9c3719261001e19b457285f7234200fc10b81c104de0d1c0f785a304e2310487491a323661eac7f045a781be184c2d352618c22168a92fc97513662aec59d8952a20f1844883525da2ee26da7ffc4bb1d99310e91480968c4300f4310479d8b4616a4655879d1886188c0048fff1691496e8ef90bb174a496601d9146a4af) (ReplayFast.packedGroup 6 0x4b0696292c0a5b70dec1a98962a007400c4d84db38a464b6440b8db30efa1dfc01f815316e6195a96cc72f01063c7a801c91320062b140e786e5136e26646ab92c18d4e11344d692d10c0a181c78492c110914b5e302860725ab2824969cbcd1449400e0e786e5158a000c5ab9002a5a306cc3ba8692a59f3b348de5291896e19d2801c5231e3e1a9c79b86270bfa160496687ed150e1d541398e611b66400c2fe8db3079625d26d9c523102e4a443988db2a52300c40ac92909e3f1cbc24c85d50999394e78f87dc9c3b1c9470e8ff099bb331c6ab818d1e3219e45128839107a103c4558cdd19a2394c41452cd9e6e1fa408f8e359c6a1a42965c355258d4b26095803ea58f28ac82d52c58bae204479252c389321332960c8ad19b93bce2e38ef2a57f00a451288c1141214447308638a51715c49454b578d4e10145ab8082a55f289428885c9028a18da94dcf191ccd000e00189b2a49b3be445b50f98606181c30287e9070636347848849116e062c116883503d2233400b4f098c0e017a66ec005036210fc34a4cc7882a1c9433a4003800626c2195c1450c750ac656b83532459000e15881cf0dca11343538769158a000c3f5832b15ae243465dc76921962cac52d8b0109be0e0c08f8037109221ec45681bd07ee3c22195cb031241000e5bf82b3089a16045918b2b14b6047c26f81b1036a06cc3b48d9910920cac42988ad170e0fdc00187d48657047c26f81b5036600dc424889d115a0e541fb832b0fa9000e00180270416331a1fbc4df07ee10fa195c2af065632ec1fa86f8800721f44298002958b073c4d74823902e056c56242b1839e1e8435390f90fae0ac44e989db126e24746de818d05fa1c1c0418679247612d44d1840f1a2e25fc4118cdd1ae30d344b4482385fa1cac46888d7108201a46b888230575345e0c682fd0cf2103c6de84b51a2e49343b992af070a4a6a957c2fd108a234439580231c060a940f1529b9df21cac4688845249f39841e5524d831a0bf433c840f1a2e363434886930fd61fb426f811f1b3232ec68e8e5285630ac44d8523b8bba48de2ac922f80b20afa8e5c12101ee0572158d0f915ae0ac25a5c7eb1656137c59187971622296c08f82551b9600dc5048cfb00d2227474083951a3a2d2a158c76921f2073c37286a70fd617f415885dd179e16943de808322a715442ac857518dd0ac65918a5b04aa1da43f58b2b09be31b42c089af22a6241c494892d1b322e646c6837b1622214c43e8d1d0faa000e1588003091a1bc437c87151bb1454e12a811f09be1e5c8a9890d1222211401b8381162220e443d80691d0206f28a9c79704aa137c1298dbd031a472a87cc1cf0d4e43e41e2922f13be275c4f2892122aa24ec3f590cb036606d48a98b2aa45f073c5cd516d8ba63af28a9ca5b09be047c1298ab8992f1dcc64b50f9839e1a9c2c090f922da277c4eb89e5237a260c490915322aa24ec5918b2b23360ca41c187971b7a137c8e5cd990cf21c4c429887d07de376424686f8a2db26cc0e790270ed21fac2fe89af15de4a6c52350598a7e0afa813cb0313a13ef684082dc9cff0c1c47f4a9792b615944ae4a67a27a4162257c303060a239a1cfc0750ab1073e4dc865f23960e7c25781cf06ba39fc18681a3058a379c2f086610cc6477c8e684911dea299c7de8a969cff073c2578e7f06ca29e273fc39f22da4ab48dd923d0dce073c8d184af0d0e379c2f087e5103a189c28e84cd090a39fa7ebcb8712e539fe91686a7023e160437c8b2b04a238d626f8272839f472c8b6839f095e38d481392ad22ba0dcc2fe81ce95a7278c4e48c8f0f51073e36e8ad306c20d7c7eb8e7f039e48ec0074e7f9cfe3e242d24ad38fc62b4a915d24d124d409e1cf90269c6b45b41cf84af0d4e1b9c2268e3515a6205488a4e35a34631b491b87eb255a493c08f922f245a095448589590d2209f46eb84df0f560f3c25888450c5e368208ac2a7223638d408a804b141924264a98909196225028e5d16d24560e7e257901b073d45b632f916ca2e312646f3516d895e1cec1cf8ad7204d45ae39d85d714b112be25789b8940317342e58838919f15d450044afa2e245b48e588cf095e197c0d18fad23464ab45c3837312ea198433191cd1dd912be8b888cf095e1b9a548c091001d12be32f84ae94331fa482544afa55a26dc8ae838f071a468c22686a7136a45ac3ec87a909aa12bc3148a191521472e95788cf0cbe48aa8b6c65f22d945c6957895ea2db4abc467916d0d4e1b748b891cb23461fb41b9837b136e45744ba87dd0bfa16b42d28eb500aa3bb291dcefd1dd9472e4b6896b180e25a28b8c58122e2468c8e58a112476254295ec92d05d225128b8d1a312da256c4b58969127e1c2c3d487eb22e214342818393072209ca950c07d2541233e32f88cea5770a8419952b985fa0c1c4744d77836635da467c9b9136e4abc36d89130d4e26c44af89b30b021da45958a5b21921fac26f87dd0fb612dc38c838f105e327446785c90c194ade48582f1127d1a1e3438082a56b16b4959c7d9136d4ac64ca89e9164e2732957d2ab073d4ab68d187eca5571c1c80b52a99fda1692953c7db13d94a8e72e86d91c3218448b39283236d4a1694289949c33198c33086db25460dcc1d883a1226618640078a350b5a3862951ce5d0c32))))) (q (q (q (ReplayFast.packedGroup 6 0xdcc1a241078bfa19ac82c821b0432041c2fd84991565041e08380d90b5612740078fa1a52e3e8401f50598bfa04242fd84990e0a1df43bf8ee2a0533e342a94db3810617f400186df0d4e36cc9468b750bfa19ac81281ef0b5a1f7411181db132a269c4c1893b0aca2cdc20982f9030e15043e98cd10cea33e46b5883110723c7e00a84b108b136ce0418bef9d9a2dd62908f1e966b037c6ee92a895e734bc460c383253514460148a25118228242888b3480bb0754170404d9fda416a001cac5039e1b94001804d056201742ee872d1e4a020c6f38559102204140188355222901760e786e50006013415887a100ba2bcc38387310f7a1efc60c8fed17de2dd43ed89de96eb073c3728cc31ada1c1c3538db3204a2d5c5ba4db3924e36f44854cc39fda4a8403e911c97df15c432d80ff1b4d2bce02e81cf0dca000c02682b101062bcc48d89df17de24d40c682fd16e648da5f7c7ef1d9a29449164af38d4e073c3d086e500060134158805d01062bcc5ba8bef1242245c6618d6d20b2242a661c44d119e239c2b68bcd1c3a3cdc55592bf04464a840184bef8d4e073c3d086e500060134158805d01062bcc6d98d6d0f420ac45ba83c5089a40a482c915b124e448417e92d11c3a355c5f78bcd013a2104661883ca0b30ac48125029a04a258a6d9c6a7010629445ba4bef9aae387455592e711da15b45e692be96eb11345f78921122e24345ba88e7119e31b43f587730eea34bc70e83851b9a4b525f7c539089a2fbc63687eb0ee61dd46d989791252260c0c68bcd0cfa373495f8841107a15b4661c88d106a005c6614db38fde1bac1c28a09108a213443f88bb1b66273449d919b1b7a357487d84b5054a1cac01182771cf623340364db39c3a355c51292af12621f7464bc18d01ea0afa5f7c44d119e2aac3f792cf1d9a38746ab8bef12f233744ac4bef956e258c4768b7596c615b43f585c90b8e1dcc3ba8dcd257d2bce04181cf25161b9202ec1cf0dca000c02682b100ba26c2158c72f0932147c21285db09990176001804d0bfa01743988fed255227bc5ab855880bb244c04181cf0dca000c02685fd05621a9c2c092d100ba0f148128af30fd21a445a989b71aae387426f811f006e22741ca8cdd04e52bce3f68af31ada448449389631aae2f343038c9695e717f48b38b5a80bb1a9c96881cf0dca000c02685fd056201744c189791aae387496b405d8106073c3728003009a17f415887a10d4e2bcc02e87e924450176181924d00ba34bc890405d8bfa14e4375844d119e2d6c2d6805c96b71694782839f0ab242bc891405d86061f744e6890303c60172579c0030bfa459c2a9ca3515bd0ac62b885d314d63af48148f050f7a205c07b812101060574336855300bf01c4007404d8006073c372804d00be246c4e88af30e5a020c68b92c50fde0ac46b6901f12cd2bce4d0844d0f42277c5ad84a70e5e126428f8083099a4b642d689c70ac22f3457987eb0fde341c6d94b5b93be268422687a10d4e2fbc4be8b5b138e2dd42b08bcd15e61fac3f78d070e4a36ce3938259257d2d6e55388170a4636cc309860f16b52fbe1818ab712ce3b343ee8935031a416433c405f809a073c00186e517de1cb40418d1700be1fbc56b901f2385017e39680831a2e11343d086a7258a017c48889170ac2245c3f58aab0eea060c2e085c51bce4afc6b6822321a6242a02fd2c50e5a020c353805ea1f70c0c15b418b89a61a4202fcd1700be062c56b897283172adc80f895c80bf345c226805f0fd61dd40c5405f8fd61dd402f4d178e5a126428f85e10999062e55587a125ba15840c185c10b8a379c95f818b1aba14fc5348c6d057e24a20c1c6350c66398442288bb0a221054258867480bf1fbc555872d0fae1bac22687a1156e0e1468b92db00be060c24c851f0999060e6f3901f124d017e2b0884510620c0c2d68a2b0c6a2d8c11183c7002e017c0c181e897df073c4d7891325be01340e786e517de43ec4d352e79c3a355c5e692c1955632743f750fb889a1e844ce87eb0ee638746ab8775179a27cc95f4cdd979a32725f7d0fb25be01340e780030dca11343d087eb0ee61dd45ab92c119ba129c39784990a3e13342d687dd139a158431a86331cc22fba66ec44d0d4e26dc66e8d3114a224c2972c96325c33c6464e52c1930634c44bc50fba5be01340e780030dca11343d086a725a243ec4d3899d1b9a387455587ef070a282442288bb255d43ee1e2881b0f421fac9608755005e1cbc24c851f21f61f3412d8704a5bf000c0e786e50a464b64026844d0d4e4b7c3f58aab0fde4b843aa89a712e638746ab881725c603a464e902512b94b8e60c9270a5c32aac4ba89b719ba294449752df8f422664960c3c50dd61fbc96f8d5725814b7e1e292d10dd62aac3f7900325834b3c68b893aa007387494d404d839e000c3728ac5200601344d850f9a59648b2026c913009a0c0c56b8974809b01344cc422d86f64b2c4ae41e3828e15b4798863b095a3fc202ec60725a21814504887f11461cac5128ff10cee051420b83ef0d221a543f481dd0799013635392d1258a11343d092c10046009c45b818b045a35740f4840f21f24b7430286070ac2078c42285311062005c02e85430c561f5402680a2a5bb2b5c4bc50f9916e1f5c3758d171df243e496dd2db1261) (ReplayFast.packedGroup 6 0x19e425a872a820f041c0c1924083df03cc7a14183839e26bc26b81830dd6041c00186df03de459c4d88b57250626dc55587ef1c3a235466e895e91ab258c46d893083df135c08387ef06e61fac3aa818300062b1446a91bd03de4722562c37323e607bc91648d5962a189c3f783730fd61d5429c86eb03b61e842c08aab16ae22f446a81ef158a236c4af4ac5a43e249a46ace1d15561fac3f7825911a2236c6e68eb112b123466658926917b174c2a8855900fa30640188b5b0526456226bc8bd09ae060c083866b0fd61fbc3aa83730cda003c07092971bba18847f6917b11a204c47d4837091a3409439784991fa20d0438244d78306000c36f81cf069e3fb426b9282917b060c08381cf00062c5476689b70dbe174c26b8b150aa215cc81289b10fd61fbc12c8aab1c3a24bc6e683730ba6485458a86270a72076c3d08581117a1f742e780e9006219ac6ee922123a922f64758ea712e9135e0418d8b1bc630620f7c311052e1b7c58a881707d605640a9815b00624b8c00f823f0a3607dc0e3803e83071bac08381cf00061b7c0ed87a10d4e22f426b8183135e1bac26b88d1132a269c0f7896d12762cdc117905891a31bac4688aab11aa257449688db854238743ee8dcd0fde359464e885301ea03bc15e818724052356555856508262cdc70e8af10fde1c9c5f792e1124d23464ad89871c3a373478c92c089af263c4e889a113be373478c87eb0fde096458f883911b61ddc27084d71725060e4d786eb0dbe076c3d086a7030626544d381ef127615942098b37031e061c46a84b70e56234446b8cd11f19060e36f87a10d4e2b142af8f371556060c4cc8e1d08262cdc578822f17de34c449841838306261a562c6df0d4e2c5479b8aab0fde2b1467789989d630be4753c7dd070a173c01b80f3214533be70e856508262cdc578822f20062fbc812892897df3c640c3883919a21f545bac2b50a892b164c38dcd200640944b848bd8dd6041c0e780030dbe1e8445e8ac513be275c4ca89a703de25b45558b37045e1fbc8de8d6516ea21fc4e68ccf0e552b1645e8107039e2fbc56289a10fde48b45ba927e97df267c3f791c316ea34c44e24b75962a2942562c8bd020e2b145558b751c3a1fbc5f7899d12ba33766e68cdc97df1fbc70e8af10e4e34c49724b75958a22f40838b1517de00c40748aab0fd61fbc3ba8a5116ea33bc4ae4b759c3a2bc43938c9d16e92fbe1118aab0fd61fbc3ba835916ea2adc4b98e1d25c12dd64ae900312b12b1645e810700061b7c4ad8ac5162a2adc5288970962b148496c4ac5930e34c44c548bd839e000c36f88bd132a269c2b289d703de277c59b822f0dd6041c3d08aab0fd62c543ba89cd199e1cac46888d7108a21047308ea6917b073c4d789b1020e22f45628998962b2d5c5f74ac58d4e2aac5ab8af11e6e1fbc39390031d9a34c45ba834712f122f600181070dbe261c3d086a716ae3cdc5558ecd16ea157c0c1d2850306262a3dfc4131f090cee2a3854100d22c52083c1cf00061b7c0ed86a70b02041c19d89d1221226344e989d716462cac52d825509be366421c811f1092214c43e8879095605b40de838b1b22376219dc10700061b7c0ed86a70b020cec4ef89e5132a455422acb231656296c12a84df1b3210e408f884910a621f443c84ab02da06f41c58dd90e2a089c33b433b820e401a0faca25106622f400a8454820f17f400186df039e041c38387bd0f7e1cc460c833b158a275c4cf81f522890cee0838c190e621c1c2fe81cf00061b7c19d8ac59fda4aa42d180f91b16156219dc7db03dd07d68c88f1e820f2b140fa8083020e1bac2fe80030dbe076c3d086a720523ac44ca89a712da2cdc0f7822f06760acc82cc2a1030e23543ea8cd1096e2344395433b934e26544ef8b370aca07bc117841312da1bac3d0833b139a416463c8bd5198941663e98df902ce05a434987e906650cee4d38995166e08bc37587a10b02189c5ba833b006212dc0748cc4a05319ac7f692a90b4612640188fa181ae2a82758c1f50cd617f43ee85ad154216942d180d71d613e365ea88409e3f194432b81570af907d60e789af136e17f408381f501062dcc2d28f1f00a6156278fc5a51e0a00ac85780e295673a942ac41f5820e17f40fa89b7039e000c36f8f8d1e0a0a4c015802f0cda003c2d285a301923e2406e849d183645fc292915f1c0a257c88c922683eb2acc083800303ea189c01585fd0d4e160478f85a5242a03247c480dd007e0da47028ba712be2f6419a92cd129d3c7e2fe83bd9e0a2a820fac1f5005e29420fac5fd1e0a2a840cf82930b4a485402980dd007e306c10982c51f5a07d41de826e9567088c37580030dbe076c3d086a70b5a2acc5b988d5932a269c49d856508262cdc2a081870a6214bc4148cd10cea235441885470e56019c78f4db3802a1162559c5810d4e000c0ed86df020e088c31382b30fba0cee4ef8995134e25b42b28413166e15043e98df902ce05a434987e909c61dd419d811904e5041e2fe81cf00061b7c08387070e62013455386ad93ae07be4ef89950d5a269a083c1cf135e000c36f810703de19b42fe804d069e0a4c017866b001e038494b85ab069208fc24e881b0a4a1f345f68c1b1f420ebc03881d9241107be2fe866b0ba607ba083c5fd1b6640a4083905a8437)) (q (ReplayFast.packedGroup 6 0x23b20abc1571361232e7698b3b090a2c720abc8cb16e2073c00186e30dc2055c18e801b0d4e2f7c0d690470ebe2f9433b48cb839e000c37186e1162a055c465834d14d20d7c1b08c810bc212643ce4b71800626d2465c31d0036175c40a815b0aee4a3c30786131db6430c01f47f18aea15420abc9b112ea073c00186e303b61b840ab844d0d4e38244d941579d622c540e780030dc216043f88f9d02ae1c1c50b8a29020a3d2c46581cf00061b8437186a716e21d7c00d86a70f562f7c5eb8be882af000c0ab881d0fe21f9458a4d69847e08ec0fb4bd78ebe3ea20abcf9d1d622c540e780030dc216042bb81570e0e285c5148d691e12232a0abc1cf00061b842bb8f9d0fe21b8c00d8eb1162a16040418ea7203e4a2c465875f20060d9c0ab8105018e02fc18a808517ae25644938f0d127d232e4be8935134248b44b382f905420ae40348b870fde2a1c46550038ebe08ec11f8bdf035a07dc7d4c31522613e763f88eb1162a073c00186e10d4e24e45ab8f9d103a1f9450b8a29020a15645544f9d8aee34643f08a171452055c4b586550bfa494268cc9811d4e407c4b5837b0542494419a85fd1a313e361f78f859f7220e2786c381172d3c260e780030dc215dc371801b152935a603c8da6952b1d7c35387a909f61a9c3af8b5715291fc67588b15039e000c37086e30d4e177451585d704463c241aa823b155235a418a8f0d0fe135a600d81f715523c346b4897d170e259a786caa919fe1d7c3b387651a5a0be44e389a112ce0a848168c0f03061f540b48e229553260449c89a512d60be41bd82a103061f540c38d1d1e1a14da3f8cbd712ce258c4ac895d127e1a4c1c08bf30fe206ec5544f09962a08fc5154aa995523c22758cb1506ba2c540018eb1103a399c8d1835324453ac658a85d7039e000c370844d0dc6076c3538eb1234632ec1a987ed247a46ec2fe8f1fa5323b4a758c1cf00061b8458a8eb1005a379a758ca170106175c75f8de70fc23a9e28e92c29977468c4ee898113c632ec3f54e679f963afa704ccbb16fd2c5658a89b89bc720f40b58873032133be4e3856d11f90ad615a867899bb37144e54cd98382424a665c7ed0faa09540b78ed69637171c3ec48db9362236c4d74b15962a26c258bc8ed11de49544804b15839e26bc00188da958b26946e289a691b726d46e289b6820f29540c7810690ff2e8c3f247bf8a6201aa3bfc5751db106c60d88d8d0d2a138421f462199a22c6c4104553854a20a2001c0031371141e147877f1f3912d62ee8f250fca2a3c5d180fb216d11560c682fd056d10260bf82be845b30643bf8c62830733643ea4003839e000c4d741078542061c3df8b170fa9000e4d8810725121a9c00186df020e076c2c0898907a61fa422a89b2820f060c0838003039e08b44d786df0d4e154c25a8cdd081112d635386df0aa61cb404184b514e61f942ac87c3020a19ac961803106aa1fbc61e837323f112d636f8cef0d4e154c3968083162a236c25a895d156e141a25ac72d1bce1fac3aa86eb0c4247b425a484d846a1c1225ac55f0fd61dd43aa8aab0fde1f5c3d08ccb0a4a042c504884d10fe12d45629249052e450a58ac6df19de2c545348c6b98d6257a677c6a70aa633763968083203e236e24c84cd0f861f922a9ca2b0bba0d543f78ad711b648b2116c183020e000c0e789af045a4b2c204c967156e2b5c4be422d8d4e1b7c20492c519de1fbc2a98f050e5a1bac2d285a3093212746f390af045a332e292855f0fde1fac3ba875515561f5c3d08cdd156e3594426887f096a2b145348970896b262c49884b50826332a66ec55f12b600fc5788b37051a08bc8a18cdc99df1cb42d68a2b0bae157c67789c70c661fac3f784fb0eaa441487c4cefa596236e2eb855f1456088c2d686eb0fae1e843f587ef15561dd456b924919ba2adc6b2897912e6213443f88da99bb258c4ae8959199e3aa47334ccb8faa382433c4183839e041c0018183135d2fbe064911a8a6f0be41e441838bfa102436f85370305102639680830bba16942d18f050ab212644f790af06aa451a0c1c9b1258a1a9c36f8409030523564af82a1125d12d64b182a11261060e2fe86eb0fae1e842d184b5030612643f686910d26379c1168255125e26b459b8d99031e213443f88d488134b1436f86a708112e4e32b8b5b824200fa29bd2c513f112d62fe85a30932379c2d280c903064b2c37587d70f421fa427187750a6e181c25a8b3715e208bc41f882f1412337c42b88d911b512d64ae84b512592b1659b8af1045e235666f88da8a6f258c88d89308813060c2fe92cb0b5a178433584090fda1a44349811f04aa137c1168413166e15040b38e22845b08b4283ca6912e510262d686eb0b021fa427187750cda23543038a2b044616b43eb87a10b0220fc4178a0910ae236446d895d001e01047e5892d05421f5429b8409087219d422985070e55236e2098b3715e215042a3872b0a62347401285071e62061c22c80a100d523564b1899d04e6104c08c85410fa60cd20c1c5fd25961bac4c5898712b6181430381830b4612646f3892b05421f5425a87e9071a1a4426bc82f115e0fda25ac2a11a25060e4ad85e11456060c3f68a692491060e11186070c0a1f5c3d08775105e282445788d91bce24ac15087d507ee347434a81671e46) (q (ReplayFast.packedGroup 6 0x2a5447080ab17c9041e0018a9511c212d435389f30dca2fa42fe86190c3646bc467895f18d2262408389ae98d3410c5964107933226b44978ccf020d233e5158743119d2fa60018a9511c212d435389f301561ec42d68a2b04460d8c4d78999136624bc85e898897cb1ec45ca87fb1cba1e242f0803f025616ac5b8c40309451ec63fd87b116592d3e93d84a2906f148c308928f220e15dc41b8dec96970a9c19a4b29876e1ff254ac003100a23864db80ab173523463ee90eb0fb61c448d448bd930625b449d87c385f21cc61508e8888eb056432b4343863a0faa055c0ab0e5a4aaa192cf79007d02ae055873100061dec055880d162a0d0c04187c3064a28544658611117a00fc87184750aa122f6001880d0ef61b9445e82970f99232e2d291470ab10c96001880d0f861dec58a85d30bbe3fb497188bd0a3247ac58a8f6d100102ae1a188cb096a0c940558368919702ac001880506d20c961a18003064a3fb482d87b715bd22f639c86190a491f0e016802f11951ce63bd87fa86870d0c36f80030ef61f0c39c88bd172a2cb4467ca2b0bc20a4c29287cc917b175c7924739a36e000c3bd87390f87000c40287c28f8b465c596434380060d0c3bd880d162a2d2a398cf4100050d0e05580030e620d0c5158b2c86870d0c001877b0f8a2e543fd87fd0c36184401f83b715291f1600187c3901646da3cec7dd18150d0e37280830686345c80f434381561cc4001877b0f8a0d0c06c879d0c321f0c001879d0c3618643fb8345043200fa3e2d19118691f0e89987fc8f3b000c72e9133093a16aa398c0030ef60c943988805172a1fec3fe861b0f3a166c596479da2fa00fa398c369064b000c3bd82150e0a127489987c51cb902ae3ce80ab18321cc42ef81cf1986362c89540ab80061e740418325039e02ac40683591fda0d0c46541cf80564a82055c6df0106000c055802f0932176c1a181ce81571dec018834f117a4a0c0cf834f0ef619b446885ad046a19ac382800f0b36167c03a805701563d3c7d6808506e6415c3ee8955165225b2192c79d0dca0ac43e18a5106491f0e6618030864b000c3ce86e501060ac43bd8ecd0f860c943fd8b95119d1f0e2ac839f23be127c55043258f86000c3368083064a398c72e88cf8c3647aa192c6e5119e000c3fb8e5907b6003c4708075064a155c84783b708d2449a5a5c7fd172a3db258bcb951f69232e4658030962b0eac30d88008f3b1e7400188d1236d2b4687589d6952b49dc605434381061dec018849925860d0c3e187fc91a3201473348cb89323f3a447c06f001d1e763ce8002906f03dc2d2479d90161dec39cc6110ff515b603c8f4a89af1d8c34982490f5511ce3b187a31afe2822205c06114390cee38e833a8007000c4dc41cfa3be1562001c1cf000626ba127c88f1119055e3e98cf8814f19dc031ca1d0ce9000e4d886a7039e000c37186e1089a2c547588157049e135c38381db0b0211cc8d18be911a226d420585390f3a1ce4465802511fe3fc444f82ff0286018c2b683ef014e105c00c8837114d102e8d1879d0e721ea420585c50c522dfc4d148d18d4e000c0e786e1162a3ac40ab86e3089a093c26b847323462fa438381db0c4e234439cc739004a3fc43d4889f09a6143c1f78fb9117523462268cbb169615c46d3928b069a496a239c6a7039e000c37186e1089a2c54758824f0e0e076c50b80e908e62dc43cec75f0e7219dc7f887a91afa227c0c785051f191ce63af86771fe21ea444f818f095a1ce2239c6a7127234b423989310cee1eac67b8bdf04563c8c7934473889a1a9c313879d125a15c4945847315291e7633b8ff10f561ea444f841504561ce62698c6889af1c1c0ed85810b5a177451585d70e72102c3ce89348817468c0ed8b17234624e44988937125a19d45888ed30f56227c8ae8a5b1c16384c6cd887d1b31093e0ab8eb1162a073c00186e303b61b84353808309ae468c5f2824f13ba232c4ed424fa34611345688be9136a093c2ac8c6f0b4a17f46d1424f91a2468c12787091da61ea424284fb099a29a2127cbdf234623fc4e489a305fe093c0338e812346368c9568e0b0c52181c12a920508152b468d1844d25162fa4468881515a123465a5889f17be234417f8e5114fa2d3c558840f1b463a149564b4ba34632ec4d283c516952fa649c88cb126d2f9600184d7039e055c7588b150dc2113437186a70b5a17742eb89b12346076c4978b1797ca0f144cc8b4b049f227c5ef8b1711f223fc2b08709161e292c5bf8a5b145a3c8c207824f1c4d2d2e48089e305fe2d2a5f2ccbb113e234458b8b4f92e638244d14b1785fe019c5a78e811a3a368c45583f691a323bc70488fe89af135c4d8479d91fa0bfc2d685dd1456175c4d08223138e33bc0338b4f1d02151c68e8cd1082a20cc41c80190286029a26bc083162a073c00186e109ae2344016802f09323a9c878879c91a3073c00186e1162a3ac40ab808309ae29a44688ea7155123464688aa9903a1f92468d28b203e2c5c554875f2456257c15088d09553346449c44d782ae3ac458a81cf00061b8422686e303b61a9c2f08a690bae17748cb8aa9162e1d7c5ef889f17ca135a468cd6b1fad135e26b88d097cb26b44ba8cd712bd135e26f8931124e181c6ce8a1109ae332a5ebc9310ada23a258ec92705fe) (ReplayFast.packedGroup 6 0x3a8c401914706e63ac4784c1a31f593ac6935895e9d4f19842514e858bba232a585c95f190e24ba567c21d00062c2c4048acf179d2c2e05586ff1d622c2c05586ff043a177451583631e1a257a585c0ab0dfe3a1470486e3161616942d184f11ee6455c3cd4b0b858e3a143aa80ab0dc6076c37f821d0d4e16b42ee8a2b0446439c1b18b0b136626d47848933126a24b4349840f16721c240b38ea70c4221c2784c2a1190e25d417c8f090571161e4e589a5130224e42c389009d0b02ac37f8e851d633ac42d14f6d92fe0bbc4a84f5d9d2a24027a0c9b10eae26d2742ce851f960872758c4851366344e4da89af1a2626c2742c0ab0dfe1b8410e80030d4e34a48e28bcf0b4a202406491531e8227dc5d38e8512ba249c8a78eb10a7e0ae2742cba71d093c365d38f0c9e833a8c794cb491d253c3687389f71e193c7e01d91389e1b24bc15c8c871e1314f44cc4ebb876e200a758c96512d6258c4ae8969124e1c242b08a2d19f2029a751c3b91005126e01d800b0936038c2d54d29843a3a8c0014d138eae3b4a1e6c537079a34a44984b0b92ca259c4b5896312ba25a449387570ac21c2459c84d70cea061c8658a2d081e2c2a441c5d7100e2f3a37fc21d000633b468988830dfe168a742d1f70669220e10e8a2b06c6087451582230006344c3c786eb0b023a147588ba713ee257c8fb8335066624bc15b82b902d201140768975048f0f241e58247021a220a758cfb50ffd3a163f1821c9a2708740018d1319db20246764e5989664a42689c21d1cb2000c10e8e85174e257c8fb8ea31a253a9e49981910ced3a8e3f187fa9d0b000c10e87fb10061f8c50a8fb49ccf25d417c892e9cb339648b885a29cb31f8c7334e27861e025a70cc6610cc62c6210ec21d136d382601d80390f350876055821d22ed37ce4078ac89b4b174c3564d17901e3aea612c96b121632c44ac4b77a15e16aa597c055165e16ac25e85a4843b197c10e452b8a5611246124819a22e200a236c7ff04da427210ec9b7000602ac10e87ff0ff609b4236803f02562dcc2d2446d8f1e13c45728b770b4508764db80ab0df63d74001846d101e08740558d17103135fe01f80931de9345e68b87910eaa1a9c34981ad0cd600fc8478aa09a2f4044677c9d512ca25ec679894c9033000c236880f043a02ac40c4a4d824a04bc0624819900640444ea896512f633cc4a690ad1f65093e127827e8f8b1f644d784778e3626d2236c9b7015611b44da89af226e2db2236c0ab0dc211b43a48083251602ac23686e108ee27a44ef89d713ca1d5c78f89cd13ca275c4f48ae50a72113435385810b5a206437887a919ee13446e78a4d1c2511de05590d908db02ac37084770ae229ac2e987c50242194c236928a8f8b174c66b4477936e000c05586e30dc2087440f87c508ee1bee4ee8a0f13a111de35388030eaa1e4401f8b730b4a369406a84990df600c404183e115f235a423b855099af460446547c59f46207a10ec9b701563d7424e80ab043a1f143a9c2430ea51f1626585a2843b1274001878f007a08723dcc78907522002055c0ab00061ee43e28cd70006186c30c865f19de345a68cc0790afd345e8b0800299df000c3e286870fee4a8a3e2c73b0f89335e05587b90cbe000c33086631c3249d40074ccb876a4a5c00747b981561b6400187b90c32186c3088ccb0e7620145968a2b0bc208ec68b4ccb80061ee430880ab0db21b6c3438cd7236e26dc308861b0c32332c6779283039e3fb42ed874b052a345e292903f0f9933be7b687dd0b5a15642a8857f017602d403c83eb052a0dba665c6110c32345c6778fb51995335e00187b90c2226dc8db80ab00061a1c36d86d90f7220343088cd719de345e5b9928299df31b43ee8ba70b5a3a247514cd780061ee430880ab0db21a1c3fb8ccb8fba16b42ac85510afe426c05d82dc99873a2449747b981561b6400187b90e7645ac4028435165a28f451585e1047614943e686610f12397401f84a31be51ee600187b91cb92e4e5c985a4962f170c4d047b9800602ac3dc83730db62c5c54a4cbb897a16aa5a7c95d23722a2c4a24a959d422386489883785e2251a3dcc003101646dc4db80ab0d0e2dcc356c5a50ab204ac8a3445584ca3fbc2cd8f24886b201439c41078afe155a055c9af0006041c21a861115ae02ac1d08e5c8157000c083843511c202ac4d984550a461b7c40686111cba26dc1b9861115922bbc2d686510aee314c75044558c22203422a85ad1ffe1ee4290851b162a20042d183a9169d10d60838ad711c202ac21a467f8742037c2d3d03f1001041e4d7867f020e169c1a9900e8cff02ac4d945a780062a5408380ab0cfe1ab42d388370b5a46aa2d3c1070d5a238405585a68d5b3204001467f8006041c055867f13661ab42eb900a8cff000c083867f1903465c805467f8d4e23844fc80ab0cfd238654a84b511c12b4614f8e88916f1c5445b48cf8016128a33fc67f0f62403c56847b19e522792356d00f135d19fe3d8867f15de269c4ca86ad12761c5485e47b18fba275a22acaef136d041e0018a9511c2041c30885d70f61041e00188e1020e1b7c46786190c3632046348454990328ac1b1845592be495c6408455135d32064838929007e230c73e83b712492fa6469891088ab0a8422a891297cb234c48e48cf8006)))) (q (q (ReplayFast.packedGroup 6 0x49ec6cf52af919a24627bec6190c361fdc7be803ea553186424e92a58b5619ac88f51a7807e2e3c8d3428784260a1c13752a380e2155a950d1df0aa9216642c88c6a22725b44aa837522250bb6480895313960bb44b5529f9b1608cc382529b8cd60e7c00747f987761fe409585ab08063e527d1c55923be01fc2018fa2a4af495c4b352998466020a948d20f0ab14a3e30c8a9a893716ac2d180fd09354a360808160a5130ecc7e352859d921f2a61acc33186a4a9293fc039214d49e624a9024a4ef260c1c08954a4eb26a44f589e713b22bd44cb5255a05226d265dd255134931764bd8c5d0ce92de60708b79146930ce0168c3296f332ec5bc526d8eb23b4a935c03d007649ec2d1525b92660a7c4a652558eb2268a690cd21139d493690a8902a46f1ad45a0522b892a13328c8c51b0c1e1f3c14a83df2322195a913c20304dd435686a89d2a44308ec14c521f848206aa90ac8fd1202371447d5153a2a625f28abc0390076455a0afc28f0746057a70cce19134147e6265874ea3ef0a348f6c1c703fd09863e887c704c20a628f5c5e3151d0bee4a088ef121a25ec494829f05f5479e4d3893b13ae24843638994a3bb1c4449b4dad929a23ec6d68932a39306b40bf81fa9b5b0a7c6d64527890211fc2608526a38b21c40c94fcf8cee19e438384051f9d347e68f897ea37b27144e5898b15ea2722823c709149619dc1028df90fa91b3682389dd12361b344c74f958b563e542d251b986e6296a68fc9c91ee6323c31c45638ac6347a7b7c47f07fa3dba8d7c3ad1ef9400e266901e960b400c49c42e785ce2c128d5c94d12a21c244a951a9892a407a8d3c26103fd4666121837082bf0fac080815e988325fc7b98c40a3031ad48cc517b946a4a7c00742ab855620a2562cac5134139063598e408c6318c43d351758a1a3a7c3d651718c3645ae1da87fe96972d2c80f4cf58e4233d20a1c1430c690cae1958a24a2c309d43d55159807e0ed48ac515fa2664564716c03f15bf2b7c0708e2ca2b3037c55f80390c36332c8abc49f1dc52d9e4a9826d16cd45561c082e71a5d2b1656289a8a2a7469c4bd5145840207f412e81d8a28719ac7b84c69a0ea0b74639866b1f8128ae1b18a2b18d144e60a3814500d544ae0d18bbc891b3b4c588848c88ab115473e512792f636b447d4bb98f9e2ee43e44f7587523dd2891ce5122453da63ab8f68984f15dc2918c26a24720e441e882110e6018415c82bd05ea064a88cc37922353d960348f649bd71c7c6f548478ee2211a6bfc01b22312cc683a8d7e8ad715ac59851098bba4422890c62701d542a609990a89f971e847e5511d90220d8c2f690449a3f0bdc68f43cda5720f326d4cda90aa144662ba91e6a22f19ac5bb42538fce094a888c5dd22a5135e35484d6a213444474b50a9807242a2324c6ab1e6d060615981808a0f192428351058d5e4b4287dc54f24b515b62ef856c845b00ac1164d178c2e345a7e5c68d1f951ede3db8a3487b70f6c7824a2f826628ba826c6172099430e18890c298930ca462447b9901a1ee2441c61111053a5e2ee85509c2713cc22344a98952384a1fdc3fb1d2d3b261218ec8a1f3289441c8a09036e20827b5c31d1ed510666be8418a1a72bdc17c8cfd05421ac415c806900c242dc21e89af0cbe26cc6438b6b144614bc29d8e51104a22ac50483f70a0a18ca21ec6b11c06029c0c3871d1a1620e43b0843d104142f609f8634836f1d8c0db8692a16f1d8c7278692a15b1d84504476d8eda06ec34950a3808a480a765c9d1138e27744ed8f69131d1d162d191750d161d1476550938fc230746f3508f81f60d9a82dc4bf0e993da63848f68a0b308ec3e88c290a49411e82386bb0d66247a823c9930d6a243a821c663034608040fe828b03b140b678f880299bb27344e289c719ba273a562cac5133d020602980f9010140a64d7892f201f244c36089b2a00724cc38489369faf002c61285aa9fab2d2c6f34fcfa586379a08ac37502293f2e8d1875713cd3f068e681a89f6705fc02c82c49f53244c4ba88d3125d3e760b9800e98af315c4ae4f8da4f226e2786cfc1127938664d187691351291e4e889db148e277a6d2c5dd179d2d2e3a285e10fc92c566d28800959f3ffc484c52114a11fd67048b148dff168c7ea85aa88173c148ee85a484db01a4205421d843a000c05586ff12121d547048b4b04da2f3c2d285a30fea13c45c786a701f63e24171926884db2d2c48487550d4e49a410e8a2b06c62d2c001821d01561bfc4418acf12120f0c2f08661184a16ac064895f1e1a09b41358e189e1b244c33181d51c320dcc4da8cb1066a0a8449443cd84fa0f325a5c003043a02ac37f8883159e242470483c316962f3c2d285a30fea032427891d523ee3e32694c95f06ea251a5a5c0030156087437f8883159e242470483c3145617842f181a10cc230942d580c9228e2d2c1b1926c96973eb45a54c2589e2128a5a5c0c91f123ac41b98ef49213087400180ab11062b3c6948f0d1f3a169406483c310060dcc6128b4b12113e76786821d1a52169406480030156220c56785a307863a8c75d880306e600fc2488de71f393e8e01684a29f3b30944da83350542241c65889289e1b000c694821d0b4a220c5678f0d100603241b98f8d92be479419a4f739392051c47f4f0d8192) (q (ReplayFast.packedGroup 6 0x290c40f8ce718b20b5483f918710320eea62cc1070846339c52185a50192168c242910918b227d47ee881899cf290c40f807f0846168c2d280df007e13c419f88009487108c2d280c90b46290c673910905aa12ec40183731bce3ac28d3c6b124f5339e6c58ce69487108c03f85a50b46037c521901e80ff108c2d1803d174a00e403f88ca9fbb1d5494c407f884600f45bc8eb5084601fc3dc87bd1b4b20246d2407f80fe041c05584b50846168c01e8ba50072169494188cb0f1200f406c919906e230cc14492e280ff01fc40f84230b4600f45d2803911962bbe1d987fe81f33f744a3407f807a108c2d18ba50072169408392db1d2e232c02c80f900a60d4c03f80bb01723ad401c803d0dc22bbc8d3925495df396c5775017827e3a7a211c423202e16b495fc4b522814ac6958803ea02f108c08380ab096a184480b9109217610ac30d8619007e184430c852525561e243e582890062035c75a51ef92f624cc4b282a105f20ae28eec9f723de0ae48ee52b18f1220341478bb8a04f409c4ed51098cc615642a8857f00e23f6280bc423201712d47fb4ee98526080412087ca884718442fe900b08453ace3ab89b2945f25f467989de8847108c92e46cda4320faa211c611145e3ba4884857f202e10ac6f38611145e3ba4884857f202e108c7598611145e3ba41e191090afe405c85d80c9085642e43f987f70c36186408380d7007e00c411a823b04de26d44af86cd136549ee364898e8d9b06b4497897505420cd41ba8947038e1b3451189b0a02f39742ac4ee9945e3ba467484231dc23aca7eec9f715a224ba774ca2f0ab218442a8857f1cbb01c475a4a2f8c2217f477490f5145d36ae5e98daa945f1ef451786111762339e941895f125e1f0c4ba4bb19012339a517c6110bfa3ba487a8a2f0c224a0c2ac85510afe426c05d82dd128e24bc14f82e91d112bbe4a389f71e3a24ba3decae5202d1a6e3ed910a820f199432e8bb115de041c2e992e90b4612146c586ad0ffe200c40592ec820f2ec496287bd0bba16b408387810eaa1a6c3ee8e5c8d372b9495842698d922632083c7bd0bba176c2d6869b17622bbc3fd880325be203495f81071b523f7413483b724f509a633382689fbb002c7ee826990060eec8168269088e1a92083cbb10d364afc57792f5020d4afe01d92bea5eb200c97a83b7039600fc27686a4820f2ec4401869b15de1bfc2d5812b228e4bd482e8315020d4bd61dd902d19954b7e40187fb07ae207a3decbb115de168c6c586ad10061e045778bb10b46362c94187bd15ca121496f875525321f6c72ec9e90d7a275a3dec5a31b1616946d288091d0a423c01d802f0cce128a34dc65d17622bbc34d8781096a39743fd880b0f7a020c8b392f49fbb3f7403a8106a57300ec95c52f586e612d42d2928301924bce4978b35223625945818968a5631f64958469b8d364ace2ee85ad15ca4aca978c7951f8e4bbe3fd83a9103d4bb63aa90d925d727a44f28ed313ad4ba64038da4a5bf1ab4401529995ca1bc4569469b9762168c6c58aef0d5a1a6c4014bb18cba4a6425a916717614b7648c82f112992ec694c861b0c321e045d8803f0c2219a433384470d4a097496e842f1d3a13043e54bb1a53212d48b38bb0a27f203475b4da98fba44fc4eb4bb18cce2ec474e8082976319a4333800f0c222bbc5d88da8896b201425a52998c2217f432e92991dd316b42ee8ee899971e540e48ccb0d494a66334929922a24b7a94cc61115de44242bf86670cd2003c03890f525b50bae4b8894305d6243a897c94b176e25e2805c5ad0bba367e3ee8d9e9dd32b943ec8d9f93d227345b4899497633ba42ac4b35a23625b2577c6651762367c36886d520162cd472e8b8d225e16b42ed8ecd15dd4a463ee895513ae24ec8cd8e8c95df26bc57789b6a25f0cfc2d2500b8c32186c805803f214b0ecc2ce500b8c36186433486111762367c333803f20162ecc007880d0f7a3b8404184a3250630ca6cfd12f1b3e174c51a8dba9b3f44bc94486671b3e17745d08793214a3e526cfd12f146a367a897cbb12532186c30c803f0cd218441d99031225e199c00780e125224b967748550a25f176c2ee9025103d2ec65d8865d225e4b1633391c0a25f2ec467486690cce1974962912e97632ec49448b3525ca1e0440183b5007e199c9748a3525cd4ba601f8fed247f19a49744aef95de48fa974c00f01c216ac27284ed0d4a074c14982430f954b965d892e925c92cd69448e5b07621e4c59a803ea5d34a242e992e914d54b965d8928925ca17742d292e9946a037c01f92e78cd249f2972cbb1250a2e843c9928925b242942d2528597421e4c944881f22e200fa5d8c6190c3618443348bb10f0200fc94292dca5c714943e552e18d861b1448752859fda176c144852525092ec65d892d90cd24b7e30892dd8ab2154496a857ea5b3176c8124bb197624b6474b52db8bba156296cc6110afe2ec42ee86690ab24b56038906ea5a324c46de8916a0d3142c5834bb18c32186c308881f20d22ec2966d2cd12c94b3e4698912a59b456c33d5113a226260a965c6ff09463e540168f88a58b176c76f52c383921a925d8cbb1007d4b060a388faa57f200c95cc12b0cce3e52816c7932059332e333844685db0bb44c0454b801603846658099146a152c02b527b9f1e) (ReplayFast.packedGroup 6 0x41c109877b015602e432f8264817300ec41985df1fda176c60c852501710f6e24e884c84cb126c03f826516e62852132c21304ca041c055803f00fe1dec09e83db1005140678291c111950f6e1ed825f23821ab42ef85db18324b8a24dc07f027a084c21a89b684cb01fc09e877b04ca44cc40143a1827a01fc026c04d15be09941aa915884cb19b495442498a1a481472090cb19ee1a44124883908762112109c3a1042601fc132849b136e14043aa8a2e959b1c6c4d74a2f96b626b44da850d0f5214ae38d865f135d126e083807f0742084c56642658742126c517813d04ca00fc1d58802893704f403f8107142a127424d85db0a552b364ee89df0fb61c6c32f89d0945f04f41d08213103e28bc56687dd0b5a169409587fe959b0e8410989b6945f099403f90d70742084c40f8265027a206440083bb025623768b385a4842704f403f85dd042620ce336840a8743099403f813d009a0d541d0878f22b10e8603f813d009a0d545d04325908a3652132c265027a01fc3c883a91005099609e807f15be1e4401c9067042717747428f050cbe470209ec2650c22041c30d8619027a02ac95841659012324a09ec61b0c3200fc4c485fd0c2227e41328325048a01fc56f8bb1136e1e441d0810712be04f494185ad1fda166c3ec82130e0e1c1209ecb5b136e1bac20283fd135a26d46598bcd0a1a364c6ca863908a61164512884b026e10ec0088833141204f4088810d11ea005419b807b0632076c10680bd152a05945484423880a4a0a1d0c32516b6186c30c803f00fe09941d08bb1136e108c280c9930fb61c6c32f898c884717f430889f904ca0c9403f83a1176209144db842316e628ba211c9b712be10144d689b5125e32cc5e6850d1b2618e42298a2508762824088810d22350c9608389b084cb186430d803f12ea184403f8619020e099425a83250a022b343bd80ab08460e84336800f00ea15542bf88dd12260c0c8fe83b70122231a566c66b00fd19fe7f887db13ad1406192840500fe18643088265020e12d44fc861b0bfa0e844d889b7007e26244ba86b70fb609144d68cb312be24bc5e68af705f208bc67e8a251412140421d8452864b01fc30c861104ca1dec08380ab064a108e2ef8fed0bb6166c60c852504631c1411887ca864b19ac336800f25ca1562132c6110bfa19fc2118611064a4a0c33f826491bb01ec7a7913d034610ba132c6190c36184440f803f00fe1e441fe87fd0cbe09946c58e9d0e090c96308867f0bfa0c9451784238b5a367a192c67f0c2227e4083807f0c32186c40f83a111ba2b342028325084528be3088a2f0afe1542566c993132a25c44ad803f19e63de44a14a2f80fe19ac342855891bb27744b3803f145e3de44a7467f8bba184429489f9020e186c30c85fd00fe0e8433f9283080a197c4fa8d8b1362477c950857f11ba26347e7817f05b23d3c8ce48dd935a25d401f89b5135e2da4122850d173a3f3c72c84530c7208bc21d8b06918f0c3c16e467f80fe0e84308861b0c3217f4083867f118e15fc32f88dc918f01fc08385fd0c32186c30883a10cfe127c463865f1b15231e96d868580e22a8233fc5dd13f24a842bf89890a7217748ef92db080a02744d887d70b021adc4d68975007e26d44af892f048a14345b482f908a6116448a8cfd087620bc42488c7106a174400a84b71945108e35b89f7174e251c4d68975136a257c4978e370a1a33f41ba84531d56482c15c43a195be28c203fc07f159a203c21185d30b4629ac08383a101561ee433f8b150f0e0b545c9803f0a4203541d5803106b21a1258ac80f0ba6168c58a880123222e9259ec5731b5d19fe407867e874301fc2118acd1be6203c2e985a325d2189c08385390b021fd41d08b3d119612ec5284b3d936e257c4a38b3d13c624dc1748e8d0fb608bc39092170fb92cf659e89b696b71ac435b8992967b257c3ee892f05d23a343ed8915045e1c5c2e743a1901e174c2d18a6b0742038483f85510ab215cc1a38ea4959b108c03f85d30b464ba492e8acd0a42146c5b84acd901629ac2e991070cae15cc8e54a438522307a366c293033e08021eec4fb16790f660708b791fae16ac27280b984761f2a03fd179020e290c055807f084616942d180b907ba203456490cf0d9a43ec5d2907f159a15541ec829707be15fc01080bc8d9b108c2d292830d0a04ac4654685901a12d42d288010f0e2d6c01f85590aa2035463780bb0d990f7605c84230b460f7487d8d8b174a15542bf8c5923623c7c34282d898b302e41ee84230b46362c5d284e509760b5452181070156169406491b106e6198c93e823301ae1f2c0188271052631b459aca47079224a2523d11b079225622d3cb3512750f7652184b50172108c2d280c9250644241ee837325e50f7652184b52506041c05c91090846168c24285a5119615642a8805918de02ec45e91ef0b4e2e9c1ee45a7a11a200c0d687552196291a1eed1dd0fb502e652184230b4a168c06f83dd017220341d085a687bb362c33183dc8173108c51a8eb5148612d494184230b4601fc2d280df01b228d408380ab207e396c62c8373007e124493e803119ce0a4c0ca80b89eb71aac35b898c817315642a88c6f02f602e40fd4ce793ee26bc7ad8b0321bd316621188029487108c5218da524b9290e03f84230b46))) (q (ReplayFast.packedGroup 6 0x1fc2ee81651ffa19940868ba70852239420289f70a961c1c0418549109a11c40f0410d87a2186430d803f076e02cc028866500fe10a44fa85dd1ffa23940b28adf048a17f4004841f080a1bac226833118da0c9c58c82dd035a021492b86930e06117c7f88679021a21340c68d1511cd117e4ea89c511f6246422f88cd12f504366368ff10cf221340c682a111ce043448f470392d64b343d28818866301fc028842901660f4430c861b007e1e4433289f50bba3ff44728f79076e0b1c0b28adf048a17f40208425080a1bac226853903b60f348ea8f7d038e02142d482e5050e1c0c018826f01d209c43f888190662271447d8b0912f50cc67f88679045e21340c383310d2606f443b8a250e3a26d2426c939126223a48fd8928866308bc15082b9109a04344e58b0913010436117871d0ec220e441e884b108a20d46998019014a357c0868330909b2404036871d192920664b188ed161225623f8c9c711fa2c244be4549864227dc7f4914523f9145e238855487a301fc0598051083e2a82132c575254501468bc8050820f4bbc401405180a202cc782810700a2074e280807e80a301442cd8fed016628c405ccec91ba9014605c80b300a20e7c2ac91df093e2a8405940e3838e3de479c881e80a3186c30c803f0166197c05980e3017215648ef884d1f02127c03f85510aea0994550805103a60f361db90a083a72e9c661815d91d63efc4744107873e2a82071c665016502e630d86191c5a02ce03f80b90ba618442b88a6b1b2e4ba42d1874901c62e94041803b0a2e13b432886530902203c07b815d0166369a071c0b9251601fa05cc07f079a10a405c810701c6074c2128de7080a2c544fa8ae50b46121433a89d313aa31144e841d380fe10946f387f100fe10a42128de725e21d2404190fb08ba152440c8f810b3e0b545d28669117a200c8168ff309020f440f681d2903316ac4f7803f14a240b222ed1b1230e46521e6c0e3020e02e422e83cc8fe3206497887930cce1a847ca92cb25920b8a22ec65d043a117437dcfed034a1bea22ec5a50256232a1e6c45d15ca0f3495a845d15ca02e42d1848521b227944f48c4513bd0f3622e80b925e20f342d692df0eaa1e4c01f8ab3090a1fc2559c5ab13df03746dd43cd879a038a22ec0e3020e02e42ee85a51d0a04ac2ee83cd873e36ea071c9ef00fe038c214915081c701fc4f78429020e02e42ee85a51b4a168c5d2908f007600ac0718b4913de02e42ee85a3174a0b5403f810721f635d4237845d0b4a03247a58da50852101435291b1205a0dcc0e5914f079a446c58243cd98ba43cc88d83cd120d27be05c807f22f2140245ec4ed07fe3e523f8cae50fb24baa095ce090256200a3e1c31d186114063f88d88820f041c280913b00fd152e4d88ff1135d140608392810a0202e4083834f0b4a168c2ac89ef092244cc1a3881f0ffd14061a98107817201fc08384290a0217743e180b9020e01fc214854b0aae22f475a80e100e216ac7c084ed08f211ec36e801c917b041c05c8b791d69152e05c810700fe10a428085dd1d6a01fc2ba80090a951f0e1d88663252e3f6237dcec90d1514062d28a3501b23a6a083c50113ea041c2ee8ae50b5a01fc22685390fb22b944f289e9139a275c4ef87570f522c3c282850b253a0fbc20b8fb91141140605c81070bba176c8129284820f02e403f8a350b4a036487a8e9a817345e405c810700fe10a41d0c39f1d69041e05c807f0852156402c8d4b0aea186463785a91f02140432e884d14620e843e188bd00a2041c49b896911fe0a8417f8e88820f0ea40838e0505c61bec00e81ad08fa1a9c55989390e6225aa559ca23180e277a541c70b136d22f62148d4b0aea3e8a3e1c8bd1742301c3e143a1817201fc21485591a9615d4518850100b2186c30c83b307422acc0288a83020f041c49b8b9312a12a0e5418fe4820f041c49c8953172723ac5684107820e301c4758f1d12a90e8640f807f08520ecc1d082670ff9140605c807f085215646a5857518de16a430c8b930a023a9a3e1c93712d21f0c4bf4ba1927226043e1896a972726cc03f80b921721fdc21483a1040615646a5857518de16a432e848516e33d0437c4ab39a9615d42148ab287432abc1d04b158b5a420a26cc4d9095128be1db90750ffa44d440f40b9a56602e21f9c7d9221502e630d8619007e0fcc05c90f5073d02e605c861b00fe28bc20f90bb001e19a47944a2f817215648ef8485136636ec689484d87fe312a259c4b3095a18ca37dc2e518da319c1d482dc8d5b18cc4e6449b8df6277a1f9c0b9093643d403f80410016002430c855923be014425184a70a0219bc572844d0d5a0ea48878539174e436c3ea83f3082e228486c90ef13ae427c49d46ad8fb622f2280cbb11789126e05c861b09363a4c85d449b80fe0e862ac81051d350996371801d08f902e630d8619007e02e47fb4107926e24e4603893a8173041c1d9807f14be0d4c80f835506ae109494980b925b600245a48ffd155e01648e681ab1122098c1719057064226cc4d78213125e468415c42138dae07e2083c74906a6041a09ec75714461eac1158fb0820f01fc80f8425097e44442d440b98016107c1aa929280ff02e432f807e817301fc05c85d3027a3c1453590af027a02e42e983a10a0201fa05cc13d00fe) (q (ReplayFast.packedGroup 6 0x1dec03f81cd039e177c7f68c19009a20340e9404d80a201cc3bd866d0cd601f4026822d001e42bc03a8057025e200a026c1cf00a201cc3bd866d0cd616b404c807d00fe12d4026822d001e200c1b9812507723e448c5857500e20302116c07300fe01440e68099039e1dec7f685df183200fc28c849d0461073e0398a15013201f4419803e813301f403f805100e61dec25a803915be1ee475d8665039e16b42ef8fed02c219ac116866d0b3e003c1b4807500ae02647a2879c839f01fc0e7805100fa16940398f050ef62b7c01c9147056215547d08288839f01cc56f8039119601f603f8051039a01cc30c861b00fa073c01f41d3852a1f220e7c051101a01fc158877b051e0b4c3e785df020a1564235855480fb186c30c807d007d035e13883ce80fb01cc02882ed00e62b7c0e9807f00a20734158877b096a035c7bc82d300fa073c2aa846b0f8e2ebc38386650fb6302a06bc1d300fe1dfc0398051039a0ac43bd84b50a7216043fb866d073e1014214841f001e01d4332855508d60a2407480d70b52015c37e8c4d20c63154634827105ca3fec3f8867f077a1f741ec89c511f64abc4bd43d98cf208bc39285cf12ea0f3c1e8c14711e90ef64e68983120623344904289983200c41448c54873f19b494d42ed9fda166c11642d3983200c414487c883a7014425a83690c361864716807281bb1aac57c81fa81731094528407380a212d48b380b900e601fc02881cd0b46169406e8429174a00ec0e98f2921f6169403f877f0b462e9472b803d084a10a422e866920f63fcc8d882d30351074e05c807f2276037605c8051096a0e7c75a8ff6817301cc03f8051039a12d406e8429084a02e40e991670b45074e40682d5174a146456587c7052a1d4205cc0dd00e602e416a81d30b45065600d8e988173074c06e80b921f6014425a807f083e10a42028073039a168c2d28ba5019200ec01e8519032a395c17691b106e6169c1de902707a200ac6f480d70f96003c138829903860b7c1728a47126e24cc3558c3e87a310a48c643bd83c2155463687db0e0e31541388b3485db01cc06e85a3174a02e478f91b0832b01fc06e80b921f63d2a05cc0dd00e6014405c82d50f121e1c77140b980fe0374212841f0852101402884b500e6073472d83bd0bbe3fb42a781a707a202e40ca83b305da396c028923f007d065672d832100fe069c7f685ad083e10a402881cd096a4a5c6ee859f032a00fc28c84f908c23ba494841958642003c0ca929087a3396c02884b5013646641ec43bd80e601fc06e8429080a014425a85a3146a2e9497382ed935e26dc81386ab239d074e2d681d283c3072c7f941d3a57e01420d3c3b51005037602884b522ce037205cc1610aea02e206ec1d300e701fc02881cd0c32186c0f0803f0f1201cc67482ed1fda069c14480dc834f01fc02881e10c32186c01f80730f1233a417685ad0bfa12d40d390fc85db109485d8ee12542035c0188289048631520d3c1a700a212d403f91670efd069e02886190c3600fc3c4807f039a069c7f6828901ba01440d385ad0bfa12d487e81a700a212d40f080090c32186c01f800b214a3fb403985ad00fe10a43c481cd05da19ba198c1c1135d0bb66d4828903920a1c352824108b61f2a143c1c904cb006c0fd41cd8da602aa0d3c0510c32186c0f0803f00fe01cc21290bb01ae00c41448287096a10a46748789254211ac2378c550f9e1c1c11b87f704de2d240e4869a80e70784028807f039a1b6403986fb073d01ce03f81e1039a099447280510db2186430d803f0f1217f425a80730b5a177c7f6874b05121f2c27d87dd0d5901ce028807f0db21e240058009050e156403991df0e96128c345802f0a3e41840d342878016014425a807f1dc2128c28f84bf21c630ca0f0ceb5039b402c02841c18d5626c20cac2890dbe07040ca81f8820f0edc0e682e28183030474c801b063d03764068ec90f9102e66bf831f018102ce1468ac080a30144308807f14d615c405980531b4d02ce05980510c22174c1de4051816601fc0288429084a02e40f083d11bce1d4c08380dd007e45fc3c783db1fd9041e03f8051084a02e405981e11bce041a0f0c0b900fe014421284290166186430d83d1001201d401f87911bce28bc0f08ffd189a015c2d080d70062090c63141e19fda166c7648c6281730a1c0f080b901660bb48b3917e85db02e41e880dd81ba2372143c1e1017202cc083c791020d078605c83d1001201fc0288429016617742d28da508161edc7fe8cd700a645fc3328d750f2211c475d8548821b006c6f040e38d8a247a05cc0b30c32186c01f807f00a210a4202810d0cca27d424d80b901c626bc7f886790662466c0c6871b127102e6028840500fe10a4059861907a2186c01f8adf021a02e4472866513ea126c2fe8791001207841d489af1fe20a1c3838fed0b363752143c4050852078424d85811fe22d5c14388eb12721c6c49d4287880a10a47f88679045e05fc1768245089a14e4497818d06620a2c14381ad228226dc3498695096e24542e7871b09c214444804287884a107c14381fb23c6145a198c9210e36247a176c96b12da44044b241e185da152c4d7871b222502e603f8051016618641e8861b007e10942b68ffd0062166c05c410d816618641e8861b007e2b7c2fe800900a2) (ReplayFast.packedGroup 6 0x7740288ced00c508b669889b683bb01348db8051045a25d4028804d13e60774144865f13ea19b4335800f049e0edc2fe8adf0082091430c89b1135a257c4da89af1d520c7c497907518d21b8c187857b11ea00742b5914313110c7e15082f915ee33f421e424f92ea17f40288adf12be010418f89b1135a26d44a389af1d520bbc1ba82a711862ed40dc868f02ea33dc8698f7f049e0fbc38f8a1e863f17f40288adf12be26d44a389b1135a26bc1778375054e230c5da86911d521afc0dc90d31dee093e33b8b9d1c7a12cc793422d8f22201422a41dd8cca014202bccb11225014602b805103ba2b5c3c4880d051e02ac4db8227954e1f220eec04d133226cc4d68057136201441e282450b0226d47a086b115ce288c1e189af21ce1c2459c8f3b081e1eac37981dd044e1414127848c839b0fac8128a51048604041b74057809a014489f8eb91dc90146028804d00ae02ac11681cd236e01344cc895f12ea26c43c4880514562ca44978947174e0dd46b58a3311ea244c00d8af71d560a348e442fb92b2321c49442d3938e1adc4c542879eb6263c36189d0845b01348db805100ae02ac3c48619100a2ee412f8e7c839b01340288c81236d015e32e805100ae28ac031c04d236d015e028861900ae0734334906f045a018c4af8fa9135d09065f2893681674b3c49740638cd21e2414681c903a6090414381fb04260c8423383b70166018c3e542418f122fdc0d5826f04821fdc3e4422d801601341d98e7d1869015e02680510c361864334822d00ae0b4c1db8e7d226e36a2169c04d05a60bec5d3831f06d23ea44998d6b11f50da6010804d0af2186c30c8edb02c203dc07f802d020637f42d488cf16a10bee4b282ed92b6456c59b42d392e625744cf8be91259015e1d98e7d00ae07443338b1880af015c18f82d321aa479c1768dad05f50bb638892d10b860fca169c0210af24a3476d422d8daa332a02bc9a3133e2c0c4d3405180ae014402689f30bfa08b44d88999135a26cc4da8f4112ea1ac45118b6b035a05d45738fd50fee0ac483a82db12260b941878b411bae23d43188b62856326244d886b124d2068c36e909282eb3aa42868ccf1c8210ec0ba42378a6214bc6688d1d105222ac11b843f0a0a18cc90285c1107908de2868ccf240a20e2116c057009a27cc2fe89f5136226644d689b3136a3d044ba89af21ce3da47548b6b1e7633dc384840f0a0a1eac21f827b210d015e02b89b50d7a19744d74057936626d40288057009a27cc2fe8289135a257c4ba8ea90cba0acc4d790e70e122ce4588840f045a251c1db907d122636ec0208e86845b0bbc15383751c961f541668e3d1d0e3c8c6fc4175a02e18e2070d12f12c5015e3ca83b30ffa0d4c40f4051936a0134028844d02ea27cc02b8999136226b44af892f21a625d202bc17500ae1ac44d84057925e26cc02685fd13e60ecc028844d02ea08b43388245051226c44d68f4112ea288c5b582f91d52301c0d689b7232e2d2c3f98663046e015c84888f505620384176850505a618ca158c43707da0ac400780550122483c4a39269118a3a3436e801b169a05fc8a242ed887e22ac45788a3105e106409f85410c72337c3188f1080af0be42fe8ea9046e198c042805705630fb41f782b080af02140d680e100ad08de0d682370e1a1c3c41c8e5119a1038615282a3046e20843868c9e80af3ad40708bfb00ad0b4e90285c122450ac6007854501c2281a144c04d133108de3d586f3046309c4913422d93e627d44da892f136626644d78221961e1e5c588840f136226b47a0897516d63cec75485051f0905d60ba804d0cba2664497895f12ea0a8464382f921ce14f415c41758cba05d20e7c6bd135d05d64da8175135a073c4d941d38dae4b0a0e7c04d13321714334906f0082073c8734175809a17f44f983b30f2a1ff440f91970cd241bc5578ee1040612144d6863302ea26ca0e7c92f135e287459c41758dee1e8c37c40c19392271449886c1122d014602685fd00a2257c4da8975125e26b417c82a11332262415c8b69013314ec643408393262bc44ea4075a4c22692039cdab0fc9018e11b822080a309142fe804d00a21d543f9879500c60ca44f985811696407c4fa8ecb094e01d44ba892f13661a4c4d7869105f2266472887971d5220e442588b1041605d437a84d90ce9018e5e089b680a30ecc3fe881f232e01440318aaf1dc2080c242807280ff2d6c03ec98f0d922772031c3b30ffa207c8cb83b30ffa207c294804d1d6a407c3f08063200648ac2d08a41001d018e1fe843080a301441d986191b76002c557844704c61a92028c04d236e014433486630dc101461d987d70d4e14a402686190bfa16040288083203e00bc25384cd245612142d08447001e0d14101889104c6018c039cb71136501c678e894680c7197437481ab13e601d403191af05c60c540428d1f0b0e01c44c48af5135d01c64b988f324c22bea031c075008248244fb809d00e6018c038853f21cd01c607a806d10b21742031c07d0b8a01c4031892b15e224ca031c2b9057e018c92d407d925a3c744a24075a37a2672039c9f713e6439c03989ad0c66323c37b86f9160a1e8c4d2898116ce2752039c9ad0c66323c37b8071960a3c748d5405187661f843fe404d80fe01440268611101645b2026c05100e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d635e86bf082610ec3478ff917aa092209ec49f222d047684e878a8167001c02880b322be127433692a48167001c0088051016600fc1da811c81671e3c05987fa823b398c401803f22ae037c55f800f0e022aba059c49d14264b1c3ef82150e0902c67b5817303b102be4a382e9125d029e33481a880af068c3454007809a46dc003805715ae26d202bc0b3009a0144003834d07862dec40480110f421fd401f84cf1332251c4d989b1135e439c4af811d16720ba467d8e4b1439001e053801100a2001c4da8e65147a4272003c0a7058e02cc02689f3002201442c087a1015e08744cc89ad12ea26cc7a089b112be08dc358892f144605d426780070162200c1b980571faa1f8c09e40078d6226cc0e787a1135e439c3848b39081e48dc7918df9000d05d63cd8ea3007d04f67ea830d0279001e3ea82af055a360c003413d834604f43a24007855e0ab4412800710ee22e4255820702e902c67ea87e3016105d665881bc827b068c84940b189e2168a057c7a1014e02cc0088051009a396c1d887550f3613d42758353125e26644d6897513621ac434981ad1eb20b8c042909111ea0c5405780b12052244c85584810d0e11ea053c0a7002201444da8c81147a201473287f90ff5029e4d987a1016601344f98051014e08744cc89ad12be251c4ba8f41136208dc153837505de1ac44978a3324d21f542978bf316d6288c8238d1d035a26bc45581a303f609c472087ad0a0a10fa053c7a1016601344f9801100a2251c4d886b116d6288c0d681bb02ea133c0539008823b1ac45b587a1135e439c3848b3915ea103c7dd813c814f25d43d08f4113621ac44d6804d1332073c5f98edd12260bbc0088051053e33e40538d0b023a26ba0bac79b034e00fa08ec04d13320bbc085813f06fe2bfc01f8b9704e2022408e88f502ea18d44c485ad0dba099451a819924f9073e13d870f0f5502ce00880510166202408ac7ff1536464a059c051171a26d44ba865d039e004402880b3060a0be418182210772045449b8269123904560268b8d022a092c134803f12324a3c5878af51bce1f8c3f08405121e124428a84cc84d30fcc01f424b98da00fc49983bb15ea24aa110c2e510061e4c01f822120fa0b7404988e6844331b412588e8822b267c4968911167205fc13440b3809a073c08a805100221604059803f0772200c3aa895f1332088420589c913a60ff449b907d123a363c47f84198126231a205c10b135a102c35e8b0f1e763b4c52585050952081c693440b8772102c499907d205d102e1508ca7224e092c48c42218772042c11089b287fb234c8b1891d11fe092e0e590988443200c3aa89ad049641f411089af12261c245a0424b935e24bc35e82a119f2092a059c04d039e045402880110f26200c1b9895f133202cc81783f3a51e2e34026907b0fc609a493581971dfa003a059c9b3135e2bd405989890777072c84a4269a0f6072c7d6830d177a02a414e81f6839f19740288b8d136a04544d9897500220144816803f0216073c159858107761d544d786bd0e122ce45878f3b135a1eac5ed8505045609d4424882f10e622e40c884a902d21bd20e7c04d00a240b4008899907761d5401f810b125e25d44fb8ba719f209a471f89b3135a073c4d787091e7639ac3d5426984d20ef435e824b07b725a41ba8950877b3fac4a6424b8e123cec3cb87ab0496316a1ddc01100a2200c95c83ba848b1b24365890e822b04541da80111f6e0912158c715051338f433b424580a21fec6dd87e31469038e11080e313a908863658cda83bb104c873411580a2200c3c987ff002200fc06f87e30b4902ae12289d50d86264a031c95d0ac2258a008c06300a2088405581150f220134144821d0cbe27d44f98999135a26d44af8ced12ea3aec4a389af13620bbc1ba82a7059a077451989130562097c3fd83bd22fa0f644c4850d0d7e104c22c8b370d1e00440bf80dc87b30dac7c083691f5611e21dec6fd1ab50ac63c8880283bb00e401e81dd08950a2602880ab0cca0452055cb8d0155077600581dc84d3258c4a5837512f1091635e8268822b088401c803d00a201344f98999135a26cc4da895f048a08744d88f410d62288c0d68115076e2dec4ba823707e624ba11bc6b116d6434c15082f919fa33e421d83d8822b26c44d989b50d6201344cc8a23035a2dac7a08581128e49a41538bf31c961f542978829116a0a241e1897505de04544978fd5034607ec1388e41056107ee68e88ab03f207ec18d8011003e23d42268d2b07ee08da08ac2a70faa14bc869843b02290a264da89b10d623d044d78d131e761344246424592be00f47e38373076e251c33382a71a0a3e52110c04d236e0ecc028928915be00e401e834d01560ff41108e5b0eaa2e3c13383451eb20b944d68245007200f44d98975136a47549008913028a04fc1ed9236844301441a9834d13ee0a2494480ab07fa26b41d98adf136624bc4da89471e820a7c67c83bd04ce2abc0538eb5135d029e35885610e122bd479d80a7044218a451643fd80a24a244d8431f938e1ac44e540ab8f1202ac18f43f387e62cbc17143f385b6389c17143db9bae1c3c62d43d98a1245d21dec3b310050c7e402831f04be1f248f58bce86d33e04858431f8f122014400424f9d3e0f220eec3ff1f1d014630d8619007e) (ReplayFast.packedGroup 6 0x10c205ac0b503b2000c01f808f00360c7405e828b043b0b0c7b541d9813615d42bb855d03b21b7436f83e883b3006c18e81d9013615d42bb855d011e05cc1f490431c0a00fa0b9c31d00361b340b98030816b006c18e81d9013615d42bb855d016a1174528821d07d21b7c0b9421d8aee02b42ba801b000605cc1b4800f083a168c261847c82e7006c28f847d083a003a04dc08f063a006c0618ac7013601ec1ae8173043a0f7c116800306d50f7e0b9808f0f86053c00d831d0dae11bc01f422d845a0dae6f0847f0a4e13043668030843b023c00d831d018601bc10e87c3029e05cc0ec835d00f6026c563800f08860ffc1b5822d011e1f0c00d831d018601bc563809b00f60d7410e8173029e0764007844307fe0dac01f8e051bc24514821819f0062147c230436b8006168c7c18de082e70f7c10e801b01360dac0018173052200c428a8491237e120a0b9c3df011e006c18e80c300f6000c03781ff1ed605cc00781a308823dba1efc09b00361b5c22284810a2a00c41e0c19f05223daa1b5c35d011e006c18e80c300de01ec563822d06d63ad4230436b863a006c14b851903fe3dac24081730882003a116c6dd0dbe118210ec35d011e1f0c09b801b063a030c03d8059158e17f410e8c610dba1b7c36b800313e608b41ef8635180a269a10ec08f0f86053c00d8ac7015907660cb8cd9007d02b630f80070c45026e18e807702aa3082047c35d043a023c28e8a50811f02b404d81d906ba087436f86dd011e10c41e083a70c2a2cc210ec21d00b2102c047809b00061b7c36e836a843b102c047809b00061b7c36e80ad063a0874610440b815a0ff20ecc0ad03b20ff603d8557230a1dfa0ecc08f0136000c36f86dd015a0c7400d81d91db608760ad835d08c1000e003800283b3026c36e86df011e02b418e801b007600e40a7813118420164528802f03b2119422583ff07fa08742f683c1086108764cc821d1dc60d4c2f9421d93e616b410e90b50a850ff6098865307f9076652880590dbe1b740ec91cd083a11ec28e84c309720ff6914835d06d727cc1f441d994a204c436e86df001a0d740ec89f306d611ec7c084c324520fa6116899907bf42d422a854286d70034202836b15b248a44cc89f3216a1512116c9cb139a27146028b6c83b3147423d8ad90ca5026e04780ad063a006c04d803b0126053c8218f4503b200347b841d9815a0c7404d814f1842023c049801b0586451204dc08f015a0c7400d809b184210f422e822d007e318422084f508160024048835d03b207fc14b83e907be0f664008430845b02b421e808f063a006c1458f6b03fe065c0e383d8813702b418e801b00de0ff48e6822d08fe110401f809b086b0a2c8f6422da39a1074528408f815a0c7400d86d708de023c01f84450879023e36b831d00363e6c056808f001e110c21a40ad815a11b400d831d015a1b5c237803f14a202b436b801b045a11aa237c1c9051607fa236c08f1b7511ae222851508f908b6056865d0dae0c7400d8f9b0aea15dc20e84c7001e01541ae836b0b5208b2230c9b708bf30143e240ad815a001c2ba857708b70d74116d071136d02b600d831d015a11742ba857708b60d74116445d9e121b74821422d958a08b466e445b815a0c7400d82970dbe35cc7b58173034629441ad851f168e003c33783bb1832306c3e54455980a16bc4e0443d803610d6240847f098229421ecc1d9007a00e41ec443191b626e2205c00f07fb026c1f9c197038607f21ecc44b0016026a1e1cc05136d0eee047814f17e9016e17f82a500b509a60bf8678846f13ac27b8658844317ac6f342158bba179c4b0860112c5043e088810f059d07ee26886f082eb26e4003c1fb000e18441108f7703f608840ba80070c221ce44da417583f608842c0800704d208dc1e18175042a3dd41dd43c3846e09a41e28581042a05d67bc817484d308dc8af4221800e202c4da81fb044214ac3ed42478f223aea10ac6eb136e251c4ba821505de257c1ba8d93176a2c4c7298333066a05b40258246842b0a9c4af41fb936608540fd8269172a41e21a1c8ed24ce249a0fdc1fb0686001c1ddc03f1a2e25d21a1c269068608540fd83bb02eb05d401f43bb92be251c1538375000e18447244343936607ec1348215180e45c401f8b95136909c638b87191079092e1d887fe8493243418388ee844f1c8470a4221800e201c4db41fb800e184410a824b000e184410a82690442092410e827103f61ee44da41fb8fae07ec3c4880104be089a138c215000e184413487d704421e840fd83a90ffd09a611b89b6849700f42368eba84931e543fd42379106001a110c215000e18445774215800e201c405925c83f7257c4da8975136e33cc4a341a7829e0d0a0bac61b175504f63c48b28823b037c7ca40b38e7e1f2a028c9a7134a2db44cf404d81a605a419c40119b2628043ee4007809a46dc028800700221e3c3fd87e314290046003865f009a26640038051086a26d4008813d023a26c43588b7b007e0ee44018755016608744ba89ad0d261a440d6843705c60b6c04280930dfe15ec47a8f8106d6424423c892f21560c34489413d800e197c4d78051000e02cc4d68011007e251c02689f3086a26d433289b1043a257c153810b133233b44ba82ef06ea2ed4750813d089605d44c483d916ed)) (q (ReplayFast.packedGroup 6 0x3afa0c1c18703063722465c15b06260faa2f5c4471536345c01f4403800e1cb43bd8f250bda17ac20148c79cb231da462c5dd14d22aa2427c1cb05c5048e40683a71546213c091907691871b0c33a48bd9c3a192451348b18e3e063c50d48a78ece0e0c3f648a38c0e398431a4891854a018415d41838fa6060a441c6551b7921fe403887787723de422387fe881b19dc33a818708190fa60a98656870f0a9c414882510920e1c1f448598ae615546a2805e80ab001c02a412b825a04aa426c6bd1e751aa62b48ab481cb036c93f40538d5237aa007c053001d0106020800e8017002c07240098012039204bc009012d20ce47988f71ac2240a116c22d12ed07de48088ef194e239a0ccc19903ee07e436e801e903316bc85e4247807a00e405682468d5b203c7bc86ac8ff3006c50147f78fd649448b9479da4ee27b235ac79d124914464d886b512250ee67bc83b90a210bae175895a8817102c4e7432596aa18146ce83248feb1fac6ac87ec89a7134c34b440988121a2a12ec2db04ba1ab23f9c2df02f63b423f8c07b05b11f7e45088a7109621144108029149e180c29a8cbc8f8b01ec6fa47b9938e348c4e747b7828a18e23cec929070224f2161c105047e0b0c1b3479ba026407202ac3b104961ff427b8e090f363f94133834506ae01540724791a2a6260a3c7d24d12091e363918df68f071e3c5c54775938a272438489ca8dd324e437489328ea7122480c474585ba0b6c61c800903a91ce65dd803e8e1f315c4d44403846a08ec20147038bce21fc21e4701807600e43cf46fd9bf61bf409e909c8dff2924561803e8dfb39f42238e64868724fc1a1895c8df71ff409987fa8deb25bc150893c812b025400746e992562bd4496415f8072057a366c13d0d590f963e583e50f8d1b1e48e871112311b0610987fc8d7f0a3c86046ad9592345c806469b82b615dc32d407780ee34e2347c13301591a1e1b1836514f217b474544478c2a40aa109c4f7015906ae223906d153902460e586d517ba41740978a491b7619a43528091042641b400f8ee9035607f2109c1cb0daa1a947fa803f051a47dc1098467243e1f2a33fc31521150bd617a8b428cab2ac403382ff0ce60afa0c5c6a90ec2062c3d444719e3211c2206c825081a2892328c311153d18c61d68e328c5301e40848554864b181c19246238eea0e343f64475902e11d230fc5e920e5186e2f686511d7e1f94262874c8c3326642b289888c23241417989568be71fbc925895e8ba3254c17989008b8b0d7495545a7a10241f22d0c9b71372257c78d89b48b3f13242ac40d581aa16a22bec6570caa148c2be459b800e26aa2c3c9131312266436389ae8af30fac07d92188ad7203c75b454f933e1af44d2454ba3ca257a281c2a70f521eac2818bfd070e385c504454992fa1ae4486445f8aee006c22f453f80f614f62b9843c8a573fb43bf4529830e0ada0f0c3b70772078401f45278fd609643f74517863a29fa288c03f0c2a3dda26cd01b016912863d283ce88071c143e684030a361282268cf1f0ffa13dc3ff44b998c2149a25ac98d0e12264224dcbf9133d123638b87d888e3089c512446f89661502236c1b508d72aac3b984df0d2d11a61108e8a88cb061c231ccc90fa9118670f827288bf148c36f848088bb0a5c36f8aac88ab00bc130444b8bce3c92221c5e704863a2a21ec5e70aa910e639d8b2c883b15c42f38d4a881726a42e189ec87ff12243b586f087d3081c19943e79ee625fa1efc9ad136e16cc4d543d9935a16b44db85b322f626aa1eac9b90783001c85a899887773424624914886d7311c4f6436991ea26b45a28974845b260c2dc8972843b071c79c41eb9bba3dea0ecc101024205820b9c71d1e55055621c843b1415050e2da8142816b3b0c3f240b19d92414204dcfb30a89023e09880ac80df0c7400d808f02aa02c436b846f1f3602d4018809b052e42fc7b581d9007e053c05e806f02e6110c7ce41d98a3e11ac3c184c90f95026e04d857506ba055405a8031011e02c400d831d0dae11bc2bb81d900de0eec01f865d17ea0874222846b06d205fc26483e303fe0d1c687822d0e0a07aa116c01b01621b5c18e846f03b201bc1dd803f043a05fc32e835d0f1a07ae86c90ee83b302c418e801b0dae3e6c0078667016102d605886d7078102c61ae809b0aea15dc18e801b016a016422e81eb03b20a5c0588d7283b326dc00d831d016a016422e81d900360c7405a805908ba026c2bb857508bd07ae36f800308c102c605a8059043a07ac047831d17ea053c528801b08ba026c2bb83d507ce29b4058803d04d602b460183d8843b023c18e8bf507c63daa05ac09b0aea15dc2ae831d003602d421b821d08ba08b414b8d73035a26c45df89ae843b026c05a846308d2006c037821d058615d42bb855d06d63daa10ec663168e003a05ac0b500de3ad404d821d016b05541f480b5007a026c2ba85770aba023c18e801b08ba2fd41ef836b01620f545364155811e0c7403b815517e90fa6047831d00360fa436e9043074a3bb21f4c08f00360c740a780bd013608762ba85770aba0f7c10e836b852e08b2058c31d003602c40ff40b5813615d42bb855d063a006c05a806f007e1174528828b06d60f7e36f800307d10dae0ff8b8f045a147c3e584c908f908b61f481d9800e) (q (ReplayFast.packedGroup 6 0x12dc3eb82a110660bfc6b58afd13361b4664e8d4e80071b4400187cf8cca07ca3c4c51b102e03d40bf87db0fba1c1c2d68c290f8e0a543be84f703e611d43c4868b0062109c61647898a36205c3c48c290d160a5421585e908ea00c23c4c73f0e9617a423a46478b16173a2bcc29721020fac5188153148200fc00f91f688cb146c61487cf18563b2473843fb85fa244c17483fa81eb0a8407a87d487f7252c4a085eb11d50af640b88ca8453025401f40f585420af43ee80f50fb6295c29d804908ca08a46b38339022e162c069886510aa0fea232c0490a7603d425b882d10ae0fee17f806c813326d4008c2a10fb61f746038d93096e004429c80990b7e119452b82bd105a210442b888507f5119604c8c071b261f743ed84b70b7e210444285790b16321a04cc0110a7208b43ee87db096e364c159809903b60bf46b689150c4e173a04cc6470fb61c6c3ee8d93180e0262008c465045a1e843ed871b1b26301c3ee8647002226a40c08099813203bc8d6857902d238c444040998fb61c6c3ee84b71b26301c150882d1082219c43a88850faa064c2bc804f0f11004632387db0e361f7425b8d93180e0a8478c80111082218442588750af2026415c82fd032600043c4c1692419026604c87dc8c8f1f743ed84b71b26301c1508a57057a0bfc07a882d1082215c4428d35155911963ee87db096e364c60382a11ac216fc4168841107a215c442828b14ae0af41fdc2ff15590a2e5a587dc845b1f5c150800707f60a2c3ed87dd096e0ea452b82b9122a08bc416884110ce2214232822d0bee301c2bc80450c8e034c394cd611331191e01983790c7b34cc95d45f7937e13ae6b089a488cb2d241fd828b07521f7448a87db096e295c117802911b220f431385390b9e13ac4c085f708ca1ca2275c28b0fba0ea448a87db096e295c1178841110a301c275857985420cd48d682511a6513ae14587db16920ea452b822f0fba245415084b70a72189c2e7858b0fa90ea617c897486df203c7ba84ea85172d241fd836f05160ea44da44eb901e18f468b90d68753001c4d58d930fba245415087db096e20f43238a568517203c17282fd05fe244c3ee84eb088e0ea414583eb02b623fc7bc88ea89d716b4174880f000e0acc56488eb12922cf46b092bc86df2d2440783fb0fae0acc1948c070f120b9417e82e905fe247c4a98901074e056c465857921860a44826836f088e00fc503810909d6195a3c4c00707f6301c4df8a570bef1f6c3ee85bf16990fee5a4800705421f6c3ee8707168e0fec37581f30bee295c15c891504e21e241508b4b1a6a266a3c4cb490fb61c1c5a383fb0dd607cc5a885f790160b9417e8913052e1b6c2fb87c90f1200fc1d58e7496a31f6c29c87190fba12dc3138a57122a173c5a6c27116970a843234b47990e25d43ee87db096e2d2431382a105f22bdc15c8915045e14ec2e78b4b107928c686681cc8fa3202c366464796961f52320c80b0ef618f63fe83a914610fee5a4880b07f60eac1d4803f088e3e9a1fdcb4910161ffc5a4880b0fce0a8430a84470f12438c147863d0c82191c1f582e5057201641fd855b16110fee00382a107f62d1c4d945258db60a5c3458c290fa210ac21485249697162c664816923592d263eb83df800e0f7c3ee4b478e0a080c5b2833288cb0a842328af6968b1b5476a4b1996321f725a0c81519252cd6147881702b60fac7648bec965f255c17889228da31b440014b2d8daa000a594c5050bfe18ca58cc5ad0ab52c561568c989627413c03d85589033180c40c4b0987aa1f52582c5050eb6213257fc5570cd610ba19dc33b0ce92be68098af895f7210441e888510520fc476986f70eba082a57cca290fc90356084810501aa127c8814aef80be155a523c717148d26f64de85b913452bae28e842709052b9e2aa855100f2310a557c07b155d2b7e288926895af00f401c80ad25112b2e0f0907c958f0e1409d83ca8137026c33c4ac59f962782561c98f0eae264214dc3a7119608ec14d8e1116512b061c18ce4956b25844228e211b7d2ace63781ea955f0b140d288e2955b01b400090a29557413c46e85590856379a554c71f143513f62ff85b109fa18ca550c44722d600fa54fc68b06961d2a54ec76321592a6e3fe87fb0766111a53fc7fb1652111a37dce0f0df62ca401f4a6d9322301c4c947c586361f121f9c01b07e6148c2bb8c2709060fe44478a91018529ae27a879e84af1a5412b8690949f0e149274a4980be030a520c817052e2902523c71916fe296c6e58b2a9483148c7d245f78a3617da51ac80b176628c622387fa945f349c2474a2b8a5a104c73944678daa072c35241d383963fd43698bdd20ba04bc01f8a4904be47dc0e984670f9517de40685f6942b1f24614879e94270aa43ea471183e626da363d2870d8e0c1c47f871111f5281e2238800940720343c08f3e8253280c0948008940748cc094800a9403203c57549ef8c6618d42588b0686571d843d1832b08e527960248d808a8f2aac3b98e2e87730ee43fe444b9022112a033c6d70005005620986c30aca19e4578818d031e061c6688831107212dc258854708b2019c00a49c185d20a7c70f49778ee629824b0c60b1e5917ae0ad88170a2d15ae407856b0bd5243e097809691df3c2446ec663119f19848e840b18162) (ReplayFast.packedGroup 6 0x23944fc801b062a27cc2ae80f700ce053c11c800d007e024c3fc423980360c5412f80311ece107c0ff81c3152229220ffc1fd047207fa12fc4250a2a120a0a7c1c703fe097c16d400d93f2019c2ae89f311ca03dc00d8315001a00fc21a8160801b15744fc88e50036001c4dc89f301ee00340a7895f12ea1f142b6837b125e486c4db414d98c2023c0568127018903de2ef80790af203dc0a685a51bde02b22b6c01b062a35d474b856d084a107c01887c300bd15e618a8c2087e71b7c1f9423d8da61e042bc823c91cf2a746eb48d9a4e644a2465ce3b18b5221601e8039015908861108ebe910304cc7cc44e7885211fc24184e71df520de2f78bcb0fc64162323c6dd0be229e432347f38cc22a443f9480180f60c6c0d182c481ab10ac06a46bb93121aec4d847c3838635a23ddc8451b411e2636c8d508ef3324452f455b8aea156a38bc6610cc6223a339c65d2345047608e803e8b3b068c3398ecc81ab1cf4345409983123a32006c0d5001a17748d48caa801b003433580d4801b035400680df0072026408ec3af214d02660038717023a037c2ce85fd136e02642d2459d97361e7486e411d81aa4b6493c8caa81ab037c06a91790b49035608e81330262167406a8caa823b00ec08e813301be0d140be80e48e2f1c5c330877881ab037c6ee8499157e035401847798cc6197c0724717826600ec32f866102391c0647582b68ddf20341d388008da31c6438b88388d9716642ca8cc90b6a20f2115c145027e35020f2c1e503ce08ac141469f99c626ca34dc41314aa19d41178f268cb3246c48c8dc5123d16869708cc1123114ae16f890f05b50ee63bd83b889c747cc4f0445b8d7227721f2c2a714222df41c58ca51c3e138c686804b17b106be1ae81af08f2001c4db8359933235844d541af88b606bc1ac852a835f0f944a386d100de02744dc835d226e27cc4cc81af054e0d1c3ee896c835f26b47008e1f1a0e2124504885d12261f542988d1d011606ba22dc3e508b611e62ba83fc87cb1bbc1ae83e5102e11e2265c9130d9626d21f2c35d0dde0f9423cc3470b410f963778a510a3a1a6c265857702b6431432c878907ca11e411b86250d3e1de477d469f8d3e1c023c4c34706321e24528851d0d36056c2bb86590bfa12f4265802f0da6499482f8c1b0f7604cc1f546ef8f86056c2bb86ef14a120ce1c58e1f1c511f0e2fe894713722df41a3895e8f1315dc0ad8523166a3aba3c2c52d16651bbe28e85d50ca51b4641b806f12251b363648b268c5315cc40384430bce14fc2a886291bca0d9a14dc80f0d9a0a6a18bc3170db6068c14b82010cc6294439e868b0cc20b14213888f003d19ce39e8c1c8c8f35440d08bca8c7b198c3308aee85570aa415545798da61e1412f8a748a772664292c5af1359145e0a78f9f0f850fee38d89c4857b1ac451c42918bca36e2145c80b146a2ecc3c38aa084d30a5c18e8d7284a72a2432b422d89962e043f641f98db62a920c0c07b1ea2067c83540f58522070c8f840eb8c024572069c41f0aa102662d691a4809f366c13f404d8ab2101413440499c8e18d2019c96f000224f2008c0310bd22a32000c22d000226e2001c5711d5d000600080030fba0acc636853b01d5000600187dd03b600041d4891480031f6c3ee84b701ea08bc150882d10ce0002001c003078a0a843ee809900221724077891504a60cd44898373052e0fec15e89ac80231f6c3ee84b701ea08bc150882d10ce004407581db00031f543688033000205a41998339071e034a019c0f50fb608bc3ee84b71082221441e8873105a219c15081931606480c02780d30066045c31e401181ea1f6c3ee84b7045e20e404c80030542189c40b815b04a61f54489851706e64aec88d81690b1633442e7400381ea00441508003120206043ed87dd0da20bfc6b58afd14fa08bc25b882d107a01342e740038006012436887d70fba0f0c29c80eb03b61f6c25b80f5045e0a8447b89bb05fe2bf453e882d107a0136145886710e62c0c0264049800603ac14b87dd0fb61c1c07a817f0b022cb402486710d1610142bc81f90a4a354400f83e1040107e607581db0fb61f7425b80f5045e0a844ce88f303f22f3417f8a7d04e220b44398867009b064c607804c8093160400187dd0fb603d40f986eb009243ac33981f90af3170c55888f883f323cc17f8a7d051501263ed81f30dd616043ee84b701ea08bc150853903f223ac15c8915105a210442b88850faa2ab4024828a83f314e400187db03e619ac37580eb165a160414b80f502fe0c440fc81c3008223d4145c7db0fba12dc07a822f00220a8417f8afd105a21042e78ead10ce22140c39203181e034a001c28b0006189c3eb83290fba094c2bc853b922a14ea2bcc81705660b944758579122514ee15080f50fba1f6c25b87d5045e189c15c853b0da2173a129c0f50fb608bc3ee84b70542094c17e911b05722454643853b0c8d0a2e31380f500220a843ed87dd096e08bc1458c8d04a60bf448a86ef1d590a2e14588e70da22cb447b46d181ea1f6c11787dd096e2202145c0f50fb608bc3ee84b705420bfc6b58afd0516173a001c6270f12133c07a87db0fba12dc1178003106614e436888f7110316fc145c28b10791b4607a87db045e1f7425b82a105fe2bf436885ce906703d43ed822f0fba)))) (q (q (ReplayFast.packedGroup 6 0x95455c49a78a4e1ba24cdc57501a511ce3b084728acb373445e400981f600222a2c80514e9101e2b282f9004633e403482bf0fa60a8c15285450a86104c20380f310420f3c438827d032525b63af82a3054a229c0aa86908837334415ac7d5054a37c415a8544881b1adc20d409f85ce0a7c1e582b90af2027c021814b081a21aa382ce552195034e0698704929347344a48ed087c31b741f0494980be474419349159ca23b5a118c375046103d681d857101ea10f2487cae700bd08c61538bb718be0ccc0d6823091ef05841a241f9852e07e2475c29f1c01234e29186d90f8d231635c90c90a8e2e6452d8b7f023e2ae2447c8d902b23062427ca7b23b50a460ad8573052229423fcc54711791fce03780778aea01dc3bf47df84aa3b5a270c1a309c11f16223881e85533c8c15482cc8f2b201c43f8a9b00aa1ffc3ca84468f8735ec68147a59cca28f47da463d87621e1c109808f025a18f23c6c40f05561f52280c5fd18ca3fb428047058aa2155421291e28dd3228c6838ab8873300dc1cc419b8faa0abc0cd46d3a062111a1ffc5b316d10bd620a840f05ea014c093425f988a0ffc245825e80cf15d403346c188562c4a33fc6c115910ed67da83b3842e28f219ec3b5076600fc3c3872d147a13bc19e87048c7b42a478782e28bf3218c02244af971a1e0453a846709e63ed2124c4af049106ee0dd837d059915e61bf810f079515b63d28a9d0a2f0f2408883ce82cf3c4c349883d02ce38c228ac9ab0b722662270c71705891236177829f057238fc5cb8c37107a010c6a4447f99921662222c29f1a6d10262ac8059081110d636c84290ae2148c1fe8483034200721fec5710bd2352a144c6ab1df20a221f6cf530ede276a1d5cab30aaa0eac2ab43e1834235421d5c4c7021217e217ec5c709190b3e4b08dc71089029e3348667111e029a10dc27b0f19054602182ce818b086410d409382a2024c06242658dd224da068c86301a108e650789ae83ff123c70d4045808a03b406841c9928638e44b841a79e663a7207fc0ff02c5066e3ea86f10de60ab42458487040a287a0cac9610a4e28220c5c9a7139a0f0c5d641759e123b420b0c0fb0251053e4108870824f01845104125908a1b42090c3ab034d040e4c082ef12a503de0b28a73136a26e44d88989168226b43af8c9302ca2d045398b89135617743668707118a43c41b083d707c212647e8895f1f120b7491c40f58bce041412180310992154205fc31515220b7a054c00112bd003647289f313f2157400680a9125e3b6403d85570b5a10946f3914080ef006c18d80770f8902a64a38067135e02a48eb8912815302a407a40b7936e26bc4da88db17ce05d44d540a9928e019c4d780b7020626d435e8405003602740548555017e26c47f88679024a1c6c0bf81ad136e2f2c07b831d1d1d040e36f8405128e019c4d7809d024226c4355867902fe02a42aa85ad024a06b413282930205049617486ab053e1a5486582cd1e7a304c270811b18fa35e2090c555017f16b405f81039796450205fc6d70036251c01580bf03fe0c7407bc975128e040c0ca8085219e0b9c71b837301ed040e4ba802b026e058409281211c5603de6ee895e817f006c20f8405053e0ba403389af035a071405f89b5161e040c4d940bf8392071436b801b01ee00fc7cf80bf0242440a081c2cd1e7a0dcc0428d7f017e145c09389750f1637fc4dc40f7888a146424040f58aae02de02c80a9928e0a7c8a54067885218f2006c9f311ca27e42ae800d01ea24bc03380f70852197436c855709ce198c05b80a91da103de48989af01ee29cc4ba88d312be40544d7818d02062be433289b11aba10143f18550820726e44d7818d0d8a0bf44d98dbd0cf22d8420287d30aa248ec2d689ab18ca3baa07bc9af031a1b1417e89b701870afc02c8679080a2c62033c00d1226030c4ba89f311ca157407b855700ce39744d740f7801a244c4fc89f311ca03d449784cb080a10a45ae89ae81eb157476c8dd1155e01ec16c81a90aae04240cd84250061030e4f988e513f2157406183fd125d030e06189af001a132c4f9855d12260bf40c68beb245e155a061c8e50626003432e86630fe501e632f89b280cf0c0c47289f300b201ec5a1892e801b27e422688e513e6157418a801b00ce1b7c36b86dd136a26c44d7800d02162934049867f018606b40e1805f07da432c5df87610ec62972006c0f713e615742ab80f713f2019c36e89af135a1b7c4da86d713621a9c03c800d135627cc47289f10aba01ec497810301ea2f9c4db40f580360c542a88bcb029e03d4577414f936a26ac22683ed04720d3446a866b13661f545ce8677188a14d40c38c891b9d040e02c89af135a26d44d5801b089a25d40b082f90ff2014c5f38e81136e15445e5810315220fb411c8b9d09ae062c0a7825f8eae31143798cf70f561f7c6e74239936a1c240a7c66b1365040e18a87c281ef27e403386df136a1b744d7807911ca006c4f9855d080a109420f803101ee017c33690e481ef0c540618df501ea2a42033c07913e623944fc855d00ce03da03cc8e513f227cc2ae80790af2040c2aa40f780360c5411c803f038e07fc01884250906130c2a8406791ca27e400d831513e615745268093109e19fc06189b109ce06b40e189af00be107c736847e801b) (ReplayFast.packedGroup 6 0x14343d68275240a375c2b4845708a635f46c286a90c76180c2ff85b5144d0eb62868639196a1b2a16fcf9f007d0b6e1d3880d0f0e1ff20e9c2b305fe2c740008902814f1974053412f8cd20b7c16d8ff5025e1974333803f1f820eb40e985e30e8244f2258c7ab09621eb22f1c30d0cca19740e9824300620d943a843b98ae60ee22f0c49902f50a16359896c809f013c14241b18d5e06c212ec30b04b9177e15185288bbb447430d45dba0aa31022e4c5c919710da64728368895f201425741758cc205d2160c3b1058116062c086248bb316042fa44a58b021292073c58101cd175e2c0861c8b5316a44d545a58b4a26aa2ead11f1355174e2ed89aa8b57177c4d545a38bc626aa06cc0d91355037e06f89aa8b3b17744d54495892a26aa28ac5e11355139e30989aa8987183c4d544bd8bb226aa24fc5d7135512762ea89aa8933174c4d54491893a26aa201c4911355100624f89aa87e712644d5422d898608b20d8c00503610ba617488ea876720141d9418b8b02062a1efc3a70cfd0f3619491f485ef0bdc56343c386261ce21dcc8110e050eae7da8fe4802315c400843a38cba139a1b8c6d90b390d6618783f282471f44091433d87462b82160cec50f29098e36b8aca84972034564423586163ef20f0c6d703c108c618d84e0843f201c37d4211900a1bf20bdc5a3135505e62d589aa8123119c32e8401012104ae3588692801f2f8c4d64007801e1dec19e88050e5a3c94003835f025629a2003c8051e4a05e4396833d0ef6001c0848367047608d41d9866b15ba3fba0bcc72d100a0cf43bd83631d7e379c095c7fd097a3f32060c29f128d003e1ef864112ea1dec060828b0256003c4a3412b9016281c177823112bd0306007880b06e6030489984030255043636f810c82c3212c4108d331cdd04ae003812b135505364a382ef12e904ae08387d3136e257c3ee858b0669041e2a587d481831dec40586150ff500ee00d814c801f202c1dc400b888e37ca004c02b0762001c0048039001e0b8c083826303a2002c1a2400f801200ac00383b111ee099c72d888505161ef2004c00707620024007817d1499003e0b090a6801300ac1d8800705c600240e581c3214e003c095800b8cde03ec005400f876200ac16e830d0ca20b8c0e180c103e23bd4145800f215218f401d80ac818337a48cc400f87620b8c0e5802b1cb62e6c4eb870513bd00261d882e30056001c0078749018205e40048345025a396c3d9824a818300ac0078749051637a41d882dd05c6001c4d587e7214e075406487811406396c8cc85fd05823b347f183d50786164a007c3b105c600ac00389ab02f6429c0ea869d0cce1a84072800f1cb600fc22384e904222b943e2913521e6442c5f180c08423280c91087ca8253147423e403b89d21f2a015c3b100560b8c01d817904c60d04853403b8cba001c1d88129068a04ac00480fb0016003c01d82430e9e13248fc89b70ab20d6201dc12907620d1407d802b05ba0b8c0d689b700760f340e5830d0ca20dc43e2875504220f8453689b5180e1b2434989da8423001c3ee85f7180e26f201dc12907620d1407d802b05c626dc003803b0cba04ac004800b171e3f940078e5b015a18fc321855506b100ee1d88007007600f4004821082530ec41a2802b136e04a414583b105c6198c108826b110a396a108c65d03a904a607d874b05160ec416e8007061a0c54328837101fa0f842bf83aa81fb001c838402b8762001c47b86630762001c01582671cb603f451a888481fb001c1d886630056099c734826301fa2f1c7ac8e5b042226dc40f863f0c8604a483a81eb11c60d62094c00702522a446a28358825300e40038fc9064e476c1ac40fd800e0ec4331802b04ce396c4428663000e04a407e923301920ec401582671cd2396c2fe89b713561f9c3218d4507aa14542c9402ba14e087c0158128949b434400443df87be26da004c0090689036e336866b01b62d62382c7550e091f163fe87c51005292618289048acf1e0423340658ace15042a180651be129062ba84e6947b403c4d744b5896a264a51cd2c112f51b2e0a290168b2b1b2c2d8859494631634689420b99d6082a35dc6bb122528864b985af12f1287e0848370823b00ec01c811c8ee7371c0ca44878916121c50f406d8f42063c0c3818d14421f542968cc90a6614d444588251056215c3b989851e860ae40a3814500d91dce3008a6f0fd648b43b981951aca2562510c6651372180453785270fd646ec3b787d519922124607895e81a72f2c069490f921e155246bc2f91c051cae662872b1c76051446b83850706355401b48e78eba458238cc27d0d6242dc1e78517028a316c47345c78a1a0af222cc2f90fba1f6c2e485c70e3234bc5128f2f070611624f8c1bd02da0014255408d811a2c324dfd091011b3f9c04648479e2e21144238bcd150a20e2423d2d70e2f3cc458d4151808e05421bac42b074105d6331865d0e2e2a44187817484570a9c1ba8f4706660cd41e583c9044a012c115409b81363b1c2078620841b083419944178966105a32ac3b1100a399431e87fc867b1dec402833d0ff9116622c86051411116642387ea837f06fc199411590123ae408a433b882615a4355850d166e3fc40c6818f030e0cec22c865519be42ca13fd20504fd1d1e64887469377)) (q (ReplayFast.packedGroup 6 0x12e47880b1089620743d086eb06a60eec0088201009623dc4e7404b877629bc61e8a8701c225e44a589630c16393c65282a717b22b8c0258cbf1419080622588f1016220746f38353077617bc1f9817b0b5217f409680c90402080c8a687ef11ed112e478844b06a60eec4da89b914ca31d24d5cde70bde0d4c1f9861b0e3d23c61a983bb002223c44d6897512db270c47a48f7930a3a5448246138c261552478d11d06a61ef238fc5ef0ab21c7c264905091d725f44ee89c7123632b447e48e38fd622ae30089ac903f16a467485a48ff7484c81a47f58e7226e23e2cb01138d1ef691289b88f6f4ab44dc46138c36184c2a847b38fde273a3d1ca0d177d1e5630089b88ef740d44dc476b8846439a3b3c9631a422e1a360c9b3136a3c1c4af455b936626d44d8918112250b0e4dc89b3128e3c044da417780f605da14ec3f30c3504c616e8fc91c1204c4401420198363fba008c011017d06a61828974817f25d4016c30511e900466f385ef0022053417287f100f600b40cb855908422a4488181d9017a07b405f4177884a156a016cde70d8205343f8807b05ca05dc0d440118a7e0d4c88e85e71bce00bc0168249002208040bf82c303461d9c2ac80ab060a101433c897a8403379c016802f05ca05341248011003e447472f8aab003e1b8410081fd038e0a723b3d11d1202379c016802f0492004447886c906a6179c0bf82c3034615645f588fa8403007c37082008a57070c2954761892a47423a8c59d0a7e1dfc40e928320a213246f3436b86d64a9a3a7c76114c105060a08e9e89771c7c63785a90b4a12ec84b471f8aaa156432184bb02f5044638381110bce20543f2411194e61f9c38389c90222468c5c4859d21e21d44534896913a610ac398411194e6278c32e89d30e3e1d442d6859d0e9e04445c289688ea327244f187390e3a1c7c3f3870721e225a452b8e0b05422e146b28187193a214c076920282230f140888e831e3a2542088c9c913c60acc3f38707224248d448e90f10b5a16745e590410c02088c3f5873922ba149c3d1865d0c6e274c088874f031a29c455c474f939218044f1871d20821fac3b387a30e7218dc0788111144d1cae4c8897f0fce272440e91b30f421caa3a4c7071d210be617c8e3b09191cfe80987e4865b1f4c1968592874717bc2b9881502b60e8c26287e48e7329bc2ce870514d21fbc2fe817b07e63402382c59d0fce207454483bf8fca090c0bd83bf0b49015e36d80568e07127452846fd8cd619b42ea46d398461fd2306c0350c1917b61f9902489f7198433186a084ff143413f8e4087bb1fac1ee863289bf1244261817a86930d241a5861e809f181c30287e90f5a48146cd8be1009d136e1f9817a89af1d7c35886910faa2d54297853109be181c0db425f96723fc40c3818f09ae097a1d1c8150bda196a128c2b30cba0f141eb82511ada26cc4dc91a30fda45744d889b5023e1ac4511854704aa2ae41638ade84a3094445983b684a30f5c00e83c50cba10a4128857107461a9c4d989b109b61a4421b847b09f61ea44f5891f0f322312128c9b31362094426dc7690da509461598d6d13722dfc95686f30de21bf44da811f04a2136c111812b157206e410546dd8df624ba1ebd25d0c8e3d8c37b86630cc22aac8e991cd14f21f9436e82e502ba399c1eb82dc8dbb497432386631ec619848e98a790dba10a4345817f1556016415f892e8dfb14048ae46fb85fe23d237bc6dd0cba006c52046d3958a27aa367c3450cc61752359c15b1a991a662878829117d0c0624f817a83bf00d426f84db16561a6437c8dd902da0dec0de830103be0f22146c6db051a1f22357c1eb22051a862ea85a48d3b1ffc53f87871f6919fe763862089eb149c55a44bd893a12f40184481890213d46f04651803e290c01844f1902e146c278847524e107e640b81f884d70a3c13587cc84cf0a3c13387cc8c83146c26186568b47148c5c144e58db6205c14b8aa52049128e161855882f3198c0bc86610ba905e636d85a502f2168c28a86610946309401884e5052602ca31fd01d0a2a407a31ec5d32049082e128820a8c73129c80f46259182296a255c48502f50fd67978a8714110016504887d0df212ac00283f516561a643578ed68c3b1f9428a8a6881cf04b4073461b82f63bbc2d4461399d22e9492c85a485ab33a425d8d8b05aa16946f38c5501f62ea2307c66925a917de2ba8a8c8beb429c44285a48bc7178c24585908a7707cc2cd87e7001a26cc4db89af0e261c5482987a507aa266429d85fd06a615044af840f0bc71f5458a8db6876f0edc4da4245848a247c3678992876f2a0c4d9432f925e199419785e3074e3ed438383b70bea19742cb45f5895e0ecc1b18298844b201c11245e3865e199432e85450b2f26d424dc9b30e1226ba243c49b13490eb63ee85b918110de63348667061e2a4482e80a6865f199432e8710844b1b4c3ff413f8fa61bdc1978596827314342b486a9075a1edc09f8138836f10fc45588af104a06dc4174139908a05cc592411386f2033419b833507920f2c11282090fa60abc09c8113090e166222bce4f218d10d63b58a6087fb019c21a83fd0e7e1e22229c6dd0d1510ee28685691bae1ea43d6827508a610ec1d68603109220d422b86cb028e35f46d944578c763cc42da8e9e88a7) (q (ReplayFast.packedGroup 6 0x24bc04f87ef2492470c36187490ce9027e4ba895f06f6321c2c78eb0811b3b142f380110b523a4407d874306cd021600f85e70ab22e8c748401f803e02142f385710aa2107c21e808d00be19b400f8571087a00440428059244a0472046c43d00b204ea042c5e70ae21544212901e803f02144dc801f0cbe4892042c01f0bce02142b9809e810b009c00f865d058e179c00880bd011a1ccc1aa901f06ae10ac30f80850ab102362b7892f1372468c8ae86090c1626244ba89b5136623d436488a7156a20fc42f8639039e023441c401f803e15cc2f380110aa2032c5e28ede8197179c00f85730aa2101429e90e715ce1a1200fc01f0022179c5e280cb02833b7c2ac40cb8022007c5e281051e6610bc065413b8022037208ed21d21fd037646a892f0df60ae2065c0110bce007c46a892f0df63a2205ac10501f615646c585a8803f004405a80bd004e179c332892f0196407c1ab89b920960dcc00f80591b6a02142a884c1023a3f1432985fd0fd60b7467f82e512c20ae406e8988823b0dcc08582dd05ca0ae44c4897501bb26d414289b0810b2be42f3864f0c96190c07a401f8022009c05a80bd0cca179c80f84a713720d5c2ac8c430cda0104055892f0dc215bc8258373003e18c48818085012a00fc4c48975136a26bc47a89b1099e25844588b0d050a32fc87c401f8cda3fa400f8e5706824a7c3aa82dd135e0b8c19389b103e2037207ac357203e31bc2a68db50c62400c249803f075e04d2065ca29016b179c05a8dc121cd02d63de80110bce03d405a864b017a24bc87384050ab20ea480f84a706ae0044637854d1e663d5c80184a5007a133c8538373019503d65e980270bce004405e87e1203e379425384c50ab231bc7ab811d1f8a195c2c0803d099e429c1b988f50352032e4da88f5028204ec4c240278bce009c745880701962a3c08080f50ae2377a07ac0270196179c7458ba304661562065c02701ea179c0138e8b0e0e032c3328a170e6604144d889af1fe210142ac40cb804e18a40088027125e179c7458707100e166c0578321040640745d3895f136a0ae44a3903313660b340a88335019632fc72880cd03ee0e1c353875b09fe1ea20fbc2cd035a0ae40a8870102fe007c0fb81fd048907de4da801f13660b3419a8cbf035a394406681fd104a0e1c0fb82eb0eb6140a101c027002224bc2f38e8b088602bc3a684c915a2251a0d3c5f7203d025e008892e804f025c01380110ae6179c49785551d8a00445d380af17f5025e0138011015e025c49e8957053e15cc2f38d3e812f00440578097004e02740d3894707ca257a0d3c5e70ae619b4487409fa0421542013c5e7004e15c404f881101a7148c6e981010cb5027e013841d137200440138571015e179c3138087077626d44d7913111ea1af44978975128e257c4588ef71a2a027a043c555020a0d547ab80d2804f179c01388111d8a0eec0088ba7015e26e43f78a870bfa0efc47a860b125e25d44a382e9172e3d3465f8849010e39444144027812e197c0088627137202ac05781a7077626bc4da8141125e25d44a38027004a1c7404f41a7a03e129c628814191ea26d4543814082c32f4c0d34131820a03ec40f8558819f169440f9096817b179c80f84bb147e37946c385a8812f0b0c4ba404b8416292a008cde70bde2aac025807b02ee025c82980ab00221fc40bf89af17d61562008c97506a634a400883531bce17bc555804b012e414c0bb853f017a1bac055859b094e0f241e58989135e26b44a389b512be152c0a28a8b17fa09ec19a83331072033c0b040bd82ee02f41de820107b6108c58740bd894e0f241e589b3135e26b44da8b050d9502c64b18a051295025e4ba8de706c60d4c04b80bd016220741018130817b025c1a980bd04071dec0708795137207b655b895e81c3273c1bd8962817b012c070830f0fe2025c6f385ef02ee01ec555836506a61d4414e85590e820b5440f817b03b23e244428bc3017a0b840f6802081c3379c04b836306a60eec07080b1103a1dec098c7370bde0fcc0bd85a9110a04b460d905e81c30d4c1dd80970ef6379c2f7804b012e01ec55584a706a600443a8829d0ab21d0416a817b0bfa0eec3d98c3d12ae08ac4b740978a7e012e4ba8de70bde0eac212839f0096080c04b89ad07a20044555820320a6012c1d580e106e6480418682631e9204c4337416d81c6098c4fa40e19bce17bc555820320a6012c04b816d075610942538011073e03844d643ab8096080c04b90531bce17bc555857f109e19b43b540979bce17bc1b2880708d213242628dd31bda195c30a861707563f2404b91cd0ab1080e1f3820306a6112a1f3c2031bce1c7c21285ef06a600442ac861b07e612548e8866912ea08141e583e7221a4224482471f8406379c1a9857f053a112e3fd89b8853b17bc309829d0aa9080e88e820306a625d4102d2111371080e6f384a70022080c4da88f5040a05064ba813b87920f2c09d8140840b41044dc42039bce17bc1a9871f1356186c24a91d10cd21eda025c3530022012c4ba8d2912da26b20b6cf5d139505860b681608403376c4b540e187920f2c13d827507ce28e45828b068097012c829859b1bce129c1a9880708d202c4383895f128e26d481980cb854e0ccc19a89b3040a081c06680cb0ea620e4422875b0de1) (ReplayFast.packedGroup 6 0x4400f8e6700e601b44d6895f125e3234150859b0a721f5446b8af7057214d42998187199220ac42b80f51116016467e8f4307960ddc42485050bfe18dc3e185ad0aba155207ac14513c903765d387d4808715e417c8a13197e13f415c82e700860e1a06dc80514ea2e34268868e8147097c4c7407381ea1134036901506520044497859b003e14e4733800d01b626b44ba89af01ba19944d89015136a1af4458844d0b3614e408e866d06aa2f2c4cd88f5028601cc41e885d114a028c3ea8cbf02723322051c1470a721f4c09d84051b9e15642cc80591a36028a09dc6bd0f4e19d208ec6bd11620a7c0dd87d5197e04742d885b50b12162c41e8595114a04e60c384170cf1047631a8633165241a206ec9b5135e1af445889b321ce126c59c8b050966239c07c8187160e0a9406e8afa81f326d44d789b321ce1f5459c8cbf082e14d40c38c8881b7007c0088e6701ea01b480a892f0b3617f44ba89b5135a180c2ff89af089a166c29c80f9136204744a383b11cb604d406d8782826b26bc35e89b30936097a08ec6bd053e32fc3ea8535036e1e8a07cc9af0d7a22c4194859b0fce19944d9849b01f2239c4a383991196047207cc29f135e1af44d9849b0faa2ce465f8e070a6a061c50540f592ea26bc008801f00da405405580f5135a27e4497859b01f226244da89b1196a1aa4458874f08761d8c58340f98022007c036901515ae03e433283b10cd2199c853923305c6072c92a40f9803e01b400890151cce02ac07a89ad13f20ca4497859b01f226244da8947196a2da428686a911620a7c1bf837d0bbe16d41e38139107220f415c87ad09ba218466480450b3103e62cd85391312251c65a82f881eb0044733806d202a02ac194892f0b3617f44da80d30c0617fc4c489af116203d44d8843b0eaa2a747a087631cb6214c4248947041e0a7c65f87d50a6a3324506817081eb26d44c4850d135e17f4055811d128e03d41b9878b01f2200a07ace3b01e904763328e5b01f326cc3aa884c81eb26bc45883290b360a7c33289af1366439c24d87d508220aa429a8afa81a7007c4d6406d80da26e2043c58f223501b600f806d0ff60044036859d18d601c62fe892f12ea257c2d2837b17dd01b64dc80f90022007c733806d0bae40d447180d300e22be4809881d034e021c396901f06ae109428f816301ea1562038c2590fd20ca44978975136626bc7c689610ede26c450488490cce19a402080710fa614a466440719b9201c463840f9803e01b407c8a8101fe1674008901f06ae10942fb855918de3d5c2fa40ff8b3a02f480f40fb8baa221485340f980220d5480f84250a0103762da863480e716c40f1407189162092036c011003e01cc03880dd01f224f490e86f512de27644e7806d14ad03e603980dd00e2007c0088e67125e40d48e180e111aa01b415b40e181c225e2072c91301230c5404840dd81ca03744dc40e58b3a01c400f8011178a3b7c2ac85510c3615fc200868481bb007c038859d00e6004406e8559080a362c40f817b025a17f40568213247a30f43f784f308ce470c6b6915b0b4219e206ec0111cce1674309854d0b3a24bc398895e80e3404c00f801100e2407c1ab80bd0bae26e405e903511c60dcc3aa866d0cd603742aa85590afe362c260929f0cca08641a08449220613e416f40dd8cda017c2bf80ff18de3ccc6da8551026a362c260929f0cca08648da40bd87e61bf42d440719372004400f80731d821f5c05e85d711c640d43aa87e906e601c42aa85590afe10146c580d3203e129c21084c101ba19a40728a9105c607443518a3a81a7007c065d03511c61fa405dc9751576251a038c01f002202f481a88e30fd201cc76087d701a6407c2538071080a03e2038c0591cce40d41b988e30fd2154484d80bb00e2183c06540d380b2007c0088e67017a40d41b988e30fd209643aa80731d820ca43eb857f18de154420280d3068a407c1ab87e1094e10842608f571b6a429c020825b0f96443c35389ad135e24bc1f686790cea063c39582b90dda1f4c63840d39cce27e481a88e30fd2096449789af12ea26b40eb8e7b09ea072465a876f118620e42da89ee817b004400f8073010a2a3c80f80d30aaa15642bf8d8b103e310c260817b03b20cfc06f85d51c2617f44428213017a19a407d92210dca1f2a07dc3151e9102f686791ff231e1b5405e40d3803e407c25380731d8200443eb808d01a610146c5817b0bfa03e630780dd850e399c4d786790cea08bc39580d996fe26c2069c08d0aa2426c05d80f90c1e0f4c1b980cb85c206b414390f6817b071435240718fde01c435a408d8afe31bc40f8550810b036440f85591a321542039c01f13720214039859d244a238c81a87e90cca1fda039c085003e207400880730fca2f1450b8105028101ce0088072810b007c40e873f1d92007c40e8de50ab22be404289b9011a238c30791a2811b007c40e8de50ab22be404285510176426c4dc83bf0e0a17f41b982dd24bd021600f80110afe02142f7808d0f7a2bfc02c80dc811b404c042c01f0afe207400885550aa21f94013c161020a285a00fc0110bce009c00f82110582110c745887f178a00c43a681050d02156200fc01f0772007c04680850e763a42046c8110bce15c40694085803e02142028d8b011a26e4008801f1d8a))))) (q (q (q (ReplayFast.packedGroup 6 0x382c0c18a091a1634747b240698652010440e89b9001a03c4093852d00da40741a985ad0a86238c497903512ea34843f48a2d00d20e14683819501a236da093c041103a18fc036404b8faa2dd433d4041937225d4020804b024e3b1488e86eb0f4205844b081391532371c504885312be0dec497816f8542350c57b4139a45a24d457187ed049a14da093c6650097012c4dc40c9831a14b43ea82a3054a1e5c33c81451be1012e064804100963b14408873b027200444b9852d024d0326020804b0cba3b140644139893e1f92093d11d05f5032692989b28097012c4ba409f828220f2025c041223a399c09c83310192004409c8041223a2664296809f058e24bc4d789b31362049c7c681db0095058e0a280d302a31e5c41c41458a5a16ec70640c992ea051409c8041093e447491e85fd0b4a257c064837b170e446c78641398082027c09c81511d8a03c42968b0a82a325d488e8ec502a231b4313895f06f624bc5c38537079609347308e2882a3072c36a849f10221f940a885230f6a1f0435286670355049e48986c5031a36f438a8713030619e42078127057d0586396849f14b10546408849f0fca2a3c08086410cae139c37f40df81be139c2d2409f937204e40a28041187a027c2fe881102a1027e04f892e82a3127c1df41459d8a010209cd11d008101ce1f781b680971fac304860b0faa0a8c5918a991dad01064dc80730cbe25d43608975028a01cc020844d0c4e03c44da815113661d6402581db0eb214b41638961114e1fac304884910f219744d886b10faa04e4349404b8996012c4894151808201cc32e849f09b2457495685fd06e61f8480f851d084e133424a86a102fa1b3a09dc51d084e04ea0a2c9b912ea05144da89471c4a26c20a2c65d00e5050e08f89ba81ff052c78a4073937203fc039922281ff25d44d7835301e201cc4da80ff125e0ea435e87ed114e060c1c283810cca26c486585471dae063417a8d5c82770fcc266413982de06f2039c9b500e603fe036801101fe48941ea86f50fa903fe0368041089a189c00882b301fe26144f389a913d627641ea896f0e121af459c87d5055a44b4588840f0c4221c445d811d0a1e1d6c0fd411d8f5e2e7c13d819081ff01b491240f58306010a036c3530b2e0ca403640879b921e5c021406d937226cc4da89af125e1af40364071957a2512020c9b912ea010432f8087136a0104055838306f60e1403980f112be00444c48619135e104c07a87eb0bfa01c207ac52d01a61fac5ea8609108a3a7c0b987aa81e300444cc40e989ce00fa043c0870fd9039e3138e2881b714b4069824f079616ec078854281a714b420a85b6810f01044da80738ebe31d2038c30107e6407a020c9b3137201044da8975040a30ba036ca1b031e061c021404b84fa41043f5860b0962375c45387ba808326e402089b50d922622020c01106a601044cc892f12ea468c4da8989136626c428489770095010632e804080972cec617811f0eb2012a020c32900220d4c93a89af00820992025c8a7080e073c5134041808212d40ee8486808302ac33b818f030e0104021899115e2268a021cb3b185e1d6426a811f0095010604189a4803f151406d81e11f6a146411e401192ea01b432f806d0022007c73380410b3624bc0388043010e26d44d683d70cba10a4338895f05422bdc15c80590aae15d42ed8cbf11d61d5c3588a230faa073c728853500e5021e21c873b179608fc3c4404380da197c020801f027626b402191a7131226c403ec59b1d6610ea021c01f008201c409d859b00da010c4da880508721cec3d28bcb0be220dc11d866101ce085c05686db0cc6252404a910280870044020892f003e399c038813b135a166c0368539174e010c21c873b106e1b6c8fe404392d6278c4c9820112a615a402182f9010e32d2038c06d0cbe01b4020901500e20f5c3cd87e300da19742148011125e399c7448d4b0ab20d5c14f8575128e3d5c799894880e301b432f89890276010480a80710d6e01f2038c06d0022399c020892f0276034c03880e91796088c2d690150b3615a404b89b1136a26cc386832b087503a680a901f085615647448409053e1b9c4a386610cc60ec48e68ef480e3405419480e90e0e263c4c9899116b62b0c15e850b039e01c451140e98e0e405404bc9b1136a171c4d940718e0e29e437980e91add01064ba806d003e004409c873b01fe010421480670f12128c2d6864722ca35b410a896316c623b2020c0ff012e01b409c87a10276004400f8e670a7201c40a189cf132e25bc8b286f513c21adc0ed8663057219840208cbf15ee047432f89e70faa115c21a8849006e2154414888d01ea061414083ce8287007c3fd407181fe025c036813b0022007c73386710b3a2f140a18071132e25bc8b286f513c21adc57b8cfd03b63a2432f8131103e279c01880c908ae10d41118339109205a47184071802203fc2ce807103d9050e07f806d003e273c0708d2481ff03fc09d806d01a6197c4d889b317e226e20a0c2a30aa503fe04b806d02721cec008801f1cce167407f901f0856156402c82bf02fe1984331878900be023209dc65d00d904e600f806d1372207432f879b02720dec3fa87668273258c4b4896b0eb22e243f5859d0bfa0efa08ec0cd223101ce41288210e324712036c9af12ea) (ReplayFast.packedGroup 6 0x1bcc3ae89b480c3166c2968ec70566165c57880d313962c3c032840f0eb60182023c96b12c61af450d8b050f0a020c0b5804710850126002859b00220d4c0248965133e06244a6404980da0d4c01180050b36201482285ad056603c42968049128228144ac4049800a166c3d080490b3614b48f287d4809314b459f8963127e01242a1406d935e004401180050b360acc03680f10a5a02441948ec7016216bc59480d912fe3db41ed881901b5036635e852d0b5e15042078b290e121f5415382af128220a4041409181220d4c4b44091802200142cd8023056601b435e80f10a5a1c245878353016224fc582878d12b2020e4738819109101b64e58981134a254c29685af0f0a2cfc024ca131c961f54069854101b2103c45f882b0092215c89c4023800a201c1108022804b11ec30a8a451661008e00284690e0e4474313859b00220d4c4af8045043e1d5401189d5133e274c296806913ea27440cd87d50de21ea45b5802517aa0abc156848b089e322a034c21f044a1e4c7da40238eaa0acc2cd80690a5a3b1c06980230d7a1ea4032897f0faa2bd45878ed3055e103c244869880cb1af43d5859b01a614b41598eff04f6019448e8a1b02fe3c9c7d685bb146d019659c87d5161e0644157840f029d008e2cd852d1d8e278c0cd87d50106008c2dd82af02da150c032867700b224040bf82d880d31d542cd89a3134a25cc2a78b39109a2c3c76986f31dfe073c47384ad091612241048191193221c44228e4d10410116002859b008a0d4c296810680c31af47638b390cfe21c445d850f0239011600287e7002225141a9895f054e2c22020ca2d00d10016020801113e60384020806d000a0044022865f1352273c49e852d0b5e15043c28061130a20644ec826d15ee04bc034c52d0a82103c6e48c85012101160028011008201a403686eb0f4226b409c89731442011209cd0370f421bac0b0899881c326e40368069000a1bac3d08041002203844b98979144204e4022c6010a5a228c7cb80450a8216442938dc707e228ba0b0c5af0c0214b4451816081c3010400889f300da01a400286eb0f4200444b089990a5a05bc036804106a6038481a416f8c0216bc7cb9037034d05860d38f9680db001432f897513720014036837b030a257a036c005030a1bac0788161032a01b473381ab156e303c3118e3b150e0fd4429816f079624cc3158289035106ae4b28927051238ec3558183150e3cbc54c8d0a80db00140c2895f00da2ada0d4c84510a215843558d111072231c0f187be832b31d40024185a03e145405e41798d563d4c0c18e230fa901b62fe806d1bcd03663e98e45055501162e0846e800b010400889f302f203640028041002201140c289851352279c4e785af0a5a25bc2a1881900b219744f087d5190e1bd41578f0912461ae4864879516c6164465e806b091233c20c2c04501b201043fd4045808a036400889a90082273c2d7852d13ce261419487d510320d4c49e879502a314b42c88091091605044324045865203640c28151032a01144bf89db034f16bc300877312c2218c048c52d012101162d7860117e21fac293897d0ede2584504878510c601120cac15101b201043dc804111c5061606c8041002226740a88e19171105e606c8041002205e40c289a912ae25bc0c4c52d140906161dd903482f30364020817913ce25fc4e48e3912a105e606c8011030a26a44ab852d0faa0a7c1a9893c81b3010400889f301b101c64b98e1900e103664d989b901e2001403480410cba0654733897524a603642fe892f136205e43b48a5b1532047c31c89ad122618140ab86b9141221245128b2b1b1a20d40c4419592ea001432e835324a506160a88184831332bc0c48277054a07a44668155002d06164ba8947160226c20bec9790f8a252a0a8c65d000904be3ca89ce8097012c3cb818308350396298852f10723a1c4548cd114aa06c2002c005137102462a18045808a36da002c0050122490205dccb7139102464ba89af000a058407880bb000a26cc2b08ea9156e01a43f585271e5e1d543b78e21107e217c048812f125e012c36280e4825f0b1c49789bf11e902461a9895e800b0104455800480972c440a8400582c2181c3028975136626bc02589b10ed21aac55e86910d26296c54c8b871b3200dc002885310fa21ec6ec88b713e1012e0088999135e01044ba800d0c0e1814034812f1cce24bc0ab8091170e1fb44af83831092211431c883911ae1c543e98141081e012a048c9751cce24bc00686070c0a1d543b887e9107e217c0be86c30d8a158c48983cb11ea18ac516808b05ce02444a3412f802226644d7897500d20d4c4af8b8712ea04bc182814d06f223d2097c6050ee225d41bd817d0d861b144c489130796051c47a83e50636251c0e5812e82fb2c441588b07079501b628a84da80d301a432f806c82e70cec5ef81718c0e18143f684d7059209541508ab882af055c7b2406d92ea05cc0b080f1136a26bc0348041103a26e45c481711cce01b20b9c16101e226d40348041103a26e43b281731cce1d940b9806d135d05ce75f81710b5a3cbc81b86010f0a36dc2fc819480db1584036892e82e33afc28a8de682c301044d6413992e615844bc4127824e2c3a034c0690f79049e254926c81a324dc600893080db1af445888a71e5e)) (q (ReplayFast.packedGroup 6 0x44029800501c2004402980d90086008c002808b01d6007c70592ad00962c746b2887d01a2049c17f88fe8097004402990e101b2001401180430116007c8ae92ad1c16021c6b2804b10fa0342045c1db21c21af416383c50d1a3a0c705808b1b3a303c504884510fa034402580db05fe23fc0b1812680971af46078e0b1b3a282443e809f19f6458c02588fe81a324dc0688126813f268c65d8b89024d022e58e896920ca022c4934043a1c21af44e488f91262267402182ff013d03660088053000a0364070cd6d069a462448588ed1106249a06dc8f305fe24b206cc0110046014c002801f01b1021e043895c81b3036406d80e10c0e257c49789b1133223d446a8d9d05fe05e2070c0db0fd62d540708d2d05fe23f2070c0db0fd62d546968bff15d2257a06dce83125e257c4cc916311e903660ed86bd058e23e4498899d05fe060c33289c719c229948658b550a8e095408f8ed680a726bc36e801f0022445405880110e720dcc00f8023000a01140ed83c512be23d46ce8c0f0d7a41243f5892f009e26c468a805318b503368248b88808b3c2c0024023936a26bc0118044813f33ec02540458022007c05786bd135a011404f893f124a251467d8d9d181e382c0c18d0b031e295a04fc011003e027c6b6915b1d1a249a04fc011003e02bc5d389ad008a076c35e8e0b1846387c504884910f2027c49380cd12b9034e286804e80871af44e48d210eea24c43cb8a4b143605a402140cd853e060c68e87d4816300444d6409f99aa3d7c153838b037d022e384879701e9021e00283c512ca25ac49389670ebe05ca041c95f247228641e640458106007c0088023015e2e9c045894712be021c0224083803e00440414091818203e2045c953139625ac043c38b0e71020e47190350fd217ca008c00511660042039d1a313f6268c4d0892d16aa0a84304860b0faa16345118d9d0df2082476b406d92d6249c4b4896712ba1ac45aa852d0faa182430582a314461f7c95640119372001464189af0022008c4da8073008e01b203ecc83000901ce00280731906275424f8005102a274c59d85fd14d21f9425f830080e7001464189b5093e26cc59d926d0bfa12aa036c92f0faa1af400282a11ae21c2404340478a5a2662022cd9d106501064a3801f0d3e257a00fc34d0009004600288b3002200145a0834d0046007c4dc892f2346257c15087d50fd628c44d9401f937226d4011801f000a179c1a68b41125e0104534835f06c20e8c87384050ab236d484240418f3248d44b28f931671007e002834d168226d44d9801f12bd008e1ae8004803f26e467189468023001440a85e7069a2d0430e88b30486416c534861b0b3d00160088023000a01144974011808200444f9801f000a201c26c40418082011c00f80050872042400380230b36004410885d90caa2f12030c6b7130d01064ba80050b3603c429687d50046001449783a900c201b42cd87e7053e0a8415180f102ae16bc40c807d01062ca402082751c9e0f2412c80728107007c32f89e280fb0014011892f00c2166c1d4806d01e220642d7815705460a8414f87e702a217fc4da80410eba393c039c12b1361018603089ac80db197400f4069904a01a4035c603021e18d2034c85b1412022c22240419a160e647d7401f80c200444f98047004601847338005125e166c00880f10a5a051400f8979144225ec63c8a2d0a8201a450e840f13022aa404f82b6803f26bc07880610046399c00f8047000a24bc2cd804100d30014011859b0a5a001c32a8b0a8083051429689f500d216bc3c28819145a150450e8af700da010446b806a808314b42d78541081e034c0a281410082219445a85ff03fd01b60a2804a80d314b403689ca803f26bc0788011000a011c01180611cce24bc2cd8069100a001c3c084af1cd2007c2d08145009625fc2d082ed00960902034ce67125e1994034406d916201ae0a28dc9056901a61e0859b136a1af403485af0f0a15041368b39136501a60a2804b139101962c1858b0b12177c2ca4061800a008c4978047058201164af82a10089011e0118005125e1f9c00883d5204501163f380111611009630a84471f6a41d2011c04500461574002801113e625d430c8d4d223a1a1c02380690b2e156c0238069223a087c704868708d2201c00d8de7005e131426485dd004a1202023c8070441008e011865f12ea0044002859b008a01843f383d501e2011c4d880230b5e150c02c8f090a820d4c343881912be244c3ea86b9055e01944da88050f4a04f439d83630bfa0a641b483b3076a106401f4065936600142cd8b6b00fa2ca403940618cba008a024cf4115bd011e00280230d0e26b2011c9af004603c4002859b0092011c00383530cca27d44da895f12ea14b47638b290a82103c59f881913621f541578825141206dc12b4023804626b2024c0f1000a008c292859a808f26bc4d9802300920d4c0088005008e03c44ba8005100a41142d680110fce0f543d285fd0566166c4af87d51d8e034c2a085430b26164419682af0bc6103c07680cd0912209441587150336282442b824d00d60c141e44047935e165c2cd8999008e278c4e4878500b201840bf8a1a80c30b647d685da808f26644ba859b0a5a1f541598597058e011c76382af00c216bc40c813f091612244128a09040e) (q (ReplayFast.packedGroup 6 0x1bf4042c5ed0b5101268038010803f009c4d84003937200140138011003e24bc21880271ff6005400189b11b9a244c0c680490ae630543fc897505ee23d2024c18d0185000e4898ffb1362205c0008b5f0e0e257c00186e51312012424c8084800706346ae8e1d1b9a000429c844d000639e43fc8839107a182c45488a50fde06c46e7811708fd021606f86fd183616943e484c31b85000e001895e80fb0b3c73c88388007205c24c80df1d7a000c2618507007d01d60038b9a80e71e044068b4480db1b4c3d640698e423bc2032c66521b101564bc894b070234ba029c7cf0fb5012e5f185b30e0e0f72024c67d1b9a39e441e818d1cde050415b4045902e0c4c0ad85730d7e1904049803e802b00544d740438a8e230200ac0152022004201dc0050861005600291b713320054008801b8b3616e400391a4802b26bc013892f0036186400882871e32010c6e480151311006e4978045009215dc2918027002200ec3538ffb0d56006c22f810d0906120463084410866117456c84c912fa194c3e5813701ad01261d48d631046117c13488810bd500ee4dc85770a46373401d89b11c3a151c57989751226205c0ad845d046e0432022c92f004e353400881c10df6060c021cdcd1e32331c20d8838808319e47f8822f1bc500ee362818d0306373478c88911be219e2013c665003f2e6c008c005136d002e359865a800b009c00580050022011c00f895f190e0d744974011800a204c0084027800a29cc005402382a60e941f5401195aa1872005c00506ba004400580230076009c4da403b800a22cc40483a707be1ff432f8e08804f008c013803b009226ca01dc65f0015009e008800b000a22cc02080430e8e1f9c58440238cba002e0088005125e20243f3803b0046011402a895f05422c24008892f008a0014404802300760154025895f0542002c6b180268097011400280111012008c01d83a70ffa38241098b7a808b002c0118005002200ec5bd8809074e1ff427b8755125e166c3f386ad02ca3de41ea83c3008a27144cf8aed11f50116022857b003a1b8c7c384370972161a022c9c713422bb447e403b800a004401d856b00fa002c8cf403b802224bc00580e30b36008c01d804513aa247c4e589e300a6012c4d240538ac20322025c9dd000a326c3bc4045807624bc0058a3c807700141a68ba70075008e497800b0cca28f44da400b800a00440118041043a002a020c00510120c441d38b7b0ffa13dc04782dc804f009c3bc403b802200143f381651611008e4da8023002200143f383d5069a0372011c0af002200144978779069a2e9c01180278bce29a42648e88804700440028165004614e4497859b135a009c22681351361009e008859b000a05944fa87790e0e24bc40480970a7200144c680a31941008e008800503b615ac08a800d0bfa26b4013809d063a008c36b85750075008e0578011125e00143bc87071012166c0558041131a32840118942808302bc00283c50a1a2da43668cb50f5e16d4126834d104e2e9c60b4027802224bc002856b001a166c0b289ad022a17f429c8027089a0242013c011000a15ac4d681150bfa1de42bf898916d216b47aa80270aa1008e58287091436061c35e8797053e32fc3ea853500ca01a2008c9b9000a0d744da80230022007c22680b1008a19744cc89b111aa135a008c0110096011400880b10082008c00283c503b6197c339801f0fd61fb4029807f00e501064da808b008101164da8045004602342ce8bd10022197c03a91150046197c0088005078a076c1eb806d0ce626b439c87eb01a6262203ac59d21e2021453c406d8cbe0f5c32e807e808b26d4002835d00220114025cd6d009501160458011013e021c1638023000a0f140ed867300da01d4226865d003e033402289ff125a24d44938b5509ae181c30282ad0d26367476b4045808a0a840688d6b09ae23f2068c2a1134227ec95687d516aa0e3c1c68605107e1a4c69e8ed6808b25744b386b1008a1a4a066c31f138e258c5aa8a65071e0e3471a407580da008c045867303b6004404f8005078a197403f80cd003e4ab46d18073809e143403a892b12b6263c15084d680db008c043808b03b6004404f82c70cba007c03680730a5a03ac903409f80462aac0458023002202342ce801f0c26027c8d18a770b3a334c2d240cd9392262c4e38a650fd6047c8ec8435248d023604686010116008c33987ea811b022c0088d2111c5021e4da800506ba023404380111ada007c1a1408d80462aac011800501160234128892e811b022c008857f207216740468554810f00141ae8087128e24bc47a92671331021e0458011015e076c0118005078a0f5c4c486c9013e468c1e98087135a034c59d409f8cba008a045c65f0045021e002893702222b4a021c01f174d008e4da800506ba26bc058804300460b1c0088005009635b40ed805323462e246ce8c0f1c16212441789b110f222e44d989f117bd014e68083731e15010e4d78011000a02c4021804b1ada19940ed83c500a626c449782a10676135a029c92d1c1636746078849115a211444386bd17fe26843f5889f04fe0fdc64340458ebe05c43f540438022008c02180b1003e001439c8373009635b402280f70aea033414e8a688097007c4af404380a6010c47d8933133e458c00f89648087) (ReplayFast.packedGroup 6 0x34c4d64005806624bc1d48015000a00cc3e880ae802b00cc7338033000a24bc6b18033015e0b9440683a7000e002414b83eb01ae04040768015189e1ffa00ac297101a092c090821701590016497801f0066358c1d48015008a07e48128004808b00cc17f8d630752005405788fb05fe031417288171ac60a5c011800516061f6c47f87071836236200ac817052e00cc05785eb02b64204232851b0db600542b982370cb63b24894401f925e00cc17f88f5003e00cc6b18e67015e04dc022401f8066399c0578015137200445cd8001001a0f14163895f003e01544d640ff83860662033cbcd181e1fe2019c01100ce00cc14580ba81f7358407aca631339037e3a58c1d00610286394859a80cf00445a480338006197401940379ac22572019c033006e189c00186710f42019c06f8011125e03d430c89750fba16e44d880a1135103d64dc89b112ea14e431386710f42028407d856e81431f743ed80f50b7a16fc6e38a99059e228445d88390a2608bc78a8989057e028420640fb813a03d673c87dd0fb6258454c82cf0b7a21a407f8838819f03d416380ce81eb25c4486894112fe1adc5cc406780ce26e206fc011006600dc0018d6107fa2662047c74b0db6197c50a4049948e0122019c0030cba26e44978033006e019c04789b10022189c3d0899912ea3c643ed87dd1532293c8aa84b713661da46c88b7f148e09c43688625108220b435c88791096223443681df02963d0a067c971019e25fa047c65f0005019e4d88003006e023c32f84e50652019a067c6b70a8e04ba019c9b9006600dc001808f125e197c1fe80cf0932037c35d8975136226244d9891311ea3e3454c8a4f16563f9c6c6815481bf198c42c40cf8932197c06781310e95033e24c80df09f6198c33085fd098617543f5803f019e1d54146404581520042019c011006e000c01980bb07fa008440b849901be03d401f828f06960e743a580450cc6216419183eb0692409432686450856133424a86a0808b03d424c80df007e0d2c022839b102e1d2c81285210856099c937855881eb126428d84c308ea05ec3a5840309e100ce01b800301ea197c27280330152449449340f5852e1b6c0fc849907fa0c4407a815b02b2194207ac8170c8242041f540bb815224ba01bc0030cba00da033c3c500cd00de4d68037133234c4008408f92be24bc0008010806f26e401b8003135a197c4ba8011136611644974037937200dc6b68003078a197c4d88067922623144d940558c0216cc4d38a6e806f24bc01b800300aa028c4e780010fba25bc2d685b309f6198c33085d50b5213bc056808f026603d488140558022019c01b80030002257c05d80550cbe0f4c4ba845924c502ee0ed82c70cbe0f4c05d83730fba16b42d984fb0cc6198407d4067806e000c00880010fb6257c383806708520f8428087ef06e6045408e8f628177271c3dc80bb05a627244c589790fda1a4c08f843508ae245201bc037125d017e6c882fd144900de0088003015204d409c800301520a5c36d865f137200dc02f857f0c7a154202fc6db0cbe02a414b80370cc61984812805f0ba61562035cbe30b6601ac092413d8b56174c01841399372000c05486db08520a5c54f81a10d0614043f587550f96147c8124037801a00dc3dc88e2826f0e6c331866115223bb209ac42b204904be52d8b7f02862c8a002c00503a5049e00283b680130014004402b800a00aa08ec005143d045e002818a822b001455940b7800a02da088c0050e21043e00286c6821b00147ed410b800a102a084c0050f1d03e6002879c81ef00143c840f5800a07aa078c00507b103b600281cc80a3001402840eb800a236a071c00519b9038600287b081bb001453340db800a48c206cc0052279035e00290cc81a3001440d40cd800a2552064c005130503160028902818700144f440b1800a277a051c00513d9027e0028994812f00142fd4093800a0db2048c00513ad021e0028920809717b42f040498fd616143ec4003800626ba01bc6010095007e04290248007001401b801f0006273401380b6803f000c01b801f0092283c4e540498b362f9c4da4037800a000c00f859b000e26dc0f98be31606272200fc003004e007c00280b719b9007e01389b1000a007c00180150a7200dc4f6893d139e26140008bcd1de61f741b5896f0b5a16cc37e85a90b4a10042488049007e023c0998abf0d5d012600289ed000225bc318821912ae0d141b9848c806f00143558037127624c44948dcd1e5e2f343fc4037800a26dc35587a11b9a00dc3fc89ad1e5e25d201bcbcd12f21f7464b8036803f004400f892f13721aac0008dcd000619244d68bcd0ff2181c6088048810b174c05e404996fe1fbc1e2800d0dd216cc4d9894712be1bf402440178ad2005a024c3c5058e1ba42d680848007004480880030022001c8034003804e00ec0088003002a012400f89b90f42076c0438499006e24a40008b0312b225fc06f86fd0b4a17f426187ef018a00fa01bcdcd149e1aac2a38f370ff200dc44681ef0fb9021e3558f371c3a373403e8974809326e400f80490006004400a8091093224bc000808712bd02463558dcd0a8e02344978e79117a042c30589c118361fbc1b98297102e257c4a38311111e0faa046ce790117373435585471c3a22f464e8e76810f)))) (q (q (ReplayFast.packedGroup 6 0x2c00c89b1247237343558769004e019c4e4400b935e26c400589b8809b00041858a510002174c1f9861b009a0b12005c95f00c600ec00086ab1b9a019c4d6808d0fb60c2c011881712120a5c381899900163c6448980010d5638746e6883901ca026a005c55d0015018e355808d1b9a019c3ed89ad007600040f9849909be008c528828f07e600fc27385e080b70e2c1538b7d1c022a1c23040558002205c14b89090e060fa402740238002242440b830b0046013e38381f318361f32025c7db12c6036c4ac806325ae27ba021c9c7162e1f72019c0db0fb900a66e68067122e32a44a540278dd6009c4e889c5129a188c7a98c0f054e3d7c1c58a090372359c429820c804f1bac29c8dcd0fba1f6c25b871b004e2f34033884109c6253c46f8605054e38043bb8a10804f252c2e780ef17b100664b3893f12de258c4b286ab1b9a151c6088bcd117900264be897b12b226144bc86ab000b373403340038566000600880050fb600043328126800300444d88055000224bc0358009003227dc00186710b361ac403487dd0b6616fc6c987db144a026443580c1197e0adc0b3827d1a8e0f3c28b8fe7029500660088001001224bc1d48003003202ea000c0050012010c4fb80030ce20004051893d13c227ac4c289570d620a7c2bc87dd1d1a30346c987db03761c8404c883d144a2fcc4398a09032606d42698dd68003010c025862700b600cc054804f0002013c021803300b6012c31380a50ebe1ac410d8a6501121fac3ee83830b9617346e58690800300244be894112e6000401380288153010c019805b0096189c29c804f00d60224052d155129d022600489f70d62086c53287dd0702022439087da809f010c00489f7009e00ca021c04313710266250856d01e62892021c0110012399c04c82c70086015402586271362364c358806b0fba1f6c25b80890a8e2bca021c005001227fc49a8929127224b410d8a65044e010a04cc011125e14e4163804b0c4e00241d4806b00aa364c3ee87db096e26c4044ca4f114e1d7c358807d0112173c13e9242811301f42e78c0d054604ac2a38ed680d700244ba40338012001407c803280b7002400289350d6a3f0a027c009000a3f84874404b9372004400289b50012364c4d68975179a229c7978114808b0e9c785402b893a1cd409d4027a082011461189c11411005e5f180168013002400fc65d004d005e773899c80130044497801f015e005c054802b13721ab4004402b80aa00ac603807880570014075401f925e26c405d8055002e00ac00f804b1b261ac40348e79107a251c14f8bf308c5012e015801700aa012c3ab89b906de26ca00fc0030096007c4dc404b9cf201a46c9875f14ca41043f5811f144a282412a812a8057166c4dc805501760ca400b8627078a301c3af87eb0bfa00ac01489988057012c4d9402994ca1ac43af87eb023e364c1138f1900560e44139846d005100ae01580459b2611c2015c11f11322324306839480531ac43af8c230089007e356802a8033197c00440178022005c00283c50132057400c801f1262271c4e5831f1296245c7ef88f9053e000451982d10112226c5a9401f925e0f1400b8099003201b402a815d137235b408e801f0d621d7c5aa8a65053e181c3028391181a28246c98cf51449006600b809902ba000c338800503b600642cd892f0052271c4e5831f129623e4034829f197e30346c98841107a289443a804f0326016c414404f83722fcc1688089153900a600c892f0b36076c00b809902ba000c33885b300aa23940008bcd1b262f8c4448b290e422104014882d107a289443a88b910ce26c44a386b108e60a7c5f98cbf1992064c2478e1b057500d63b6843500d500660ed80170132057400283c5137200d469689ff126224d44928bd711d224e43f58a6507260e4430288451062034c02780190d2618bc16580a4806b26e40ed83c5135a00045e680551b2626c4358875f14ca00d467a8391008902664d6806d013224ba00fc6b10ebe29943f586070c0a007a04cc9b900aa26b4002904b078a000416389b1006b382c358875f16aa181c00fcf351571005e008801f013a00141e280d718ce005c3f3859b125e04044e389cb063e252c48b8fdf00d2026414f8a330002303465f884100520b4444e88af0236226c1cb8697006a2ff46bb843f08a21eb2080c3c5003e035c04e806d002f319c0028d6d1372005c4988ce1138e272c18f894b122e3f7c3f58a65053e026408f8391181a1a5c2358dcb00d209ca00bc005002e34b44ff8935124a24e448387eb14ca181c3028391141209e467a92d2802f319c00b8101023b253c48d829f1846303404c8c11022b382c6668a2682031ac43af8a650fd6181c5e68d9319ea040479a8d5282031814303875f0c5a3c840278b531571005e633800513ba254c48f86b9053e06d45198099181a0e4c1c8846b109231fc5048283106a28940f380170e2d035e00f80d701760c4c0048f5901db091c33681d481af26b44dc800d179a02741e2801f00aa364c4d886b10ebe2d5467a86071226354c0d98692803f00444d6801f00db298c2cd4055800a26d2022ca25104e01b2019c0b114ca030a00fc9ad002200cc00289b903b60f1400f807f002a197c8d1401f8dee007a019c0050075007e6988998802b412c3f589b51312) (q (ReplayFast.packedGroup 6 0x13c005803d0046001405280e900b626c2019c001000a022c011c001009e001440b800b05ca008c6298b2f035e056c01983eb14a20dcc116852104a500ce0008291051e0a5402a84bd159d008e000804f000a002c17289090066022401e809b0d76013405c80230e962944894849d0eaa29dc7ff404d80160b9404480a501d202941728089009a043c3ed409b80160b9400280af013602e401140e992320c1c47d40b98112205c147829500aa12f41f1857c8137000424c857101721542044c0011212205c0ad86bf00aa1c0c32b4055898603a2027c00100160c5c044804f0136184402a805b2305026e000804f000a022e148872880ab23f4179894e809f000400283170fb6000414b881712120154273804e811300140008317052e008e01187da807b248c18389048053251417988f2800b40f400280890052002c62982e522de000403d82c5034a04f404d40298002002c5978c53035e1aec4d892b7007a0bc4014894c8113000400281db062e02244dc803d807a26b2044c00b020223b4179893e807b000c4d88f53001a0f14005809d12be2f343118c0f108a31fc44987170612354c153838b1acd00be4e289631cf2022a002d03d000a26e200cc30712250016044811b00163fec00c80f912be041c183891b000a246200cc00b05ca2e6c00c83f30e5e00bc61d8c1b0cd6417c01e800121020f0c11a8c731521046e4d689b900020c5c00582e5022e2e6c00c802f0e5e0fcc19e811b0efa417a08dc66b00020cf429582290469045e00181db058e00341e2800b013a0c244498895112e21bc4af8c0f179a05245498717108a28943118dcd13a1044e48b82f112950406308810112960bcc47c4101979a303c08382f3129e04044a64107981e2f3447e88fb02033d4c2b240f9922e0c1c47c408b938e022c4e7400b8016004204dc09b000101ce00085c500e503d6507899e81e72a5c4ad895d14562592077c5b3179103b676f9282801f003c2cd400b80161974029400b80160042075c59b0fba16e44cf8a0f1349036e5028944816f00040ad8319101e0e9c12e8a008017002c06d80b70fb5036e11c80da81cb491400040c7800215cc03d831902b6031c0c0802081b7002c4da40d7901e21dc86c40d38152166a05bc65f024d028605b80a0818318ec3018c7a81673d840598aa2817700042cd81af1ec22a8c059801701da07ca059c00100f60b5c89a40a98fba16cc050c9cb141e271204bc3fb139500e605b89ac806f1fcc07d40358b7203d2013c117013d002e008800b004e26c435b8988802700040d188ef1e120c345de80d9020a0b740188fb505261e1c28c80b28017004c00580070b36009c4d8895f136626244ba84350fba115c6c885bd0b7e044c5134027806a009c1fe80a1001500d65a4800a8027004c01a86b9136100d60008027062e244a009c9b10002009c18b83c50016001c3d08035006e1f4401c89b312be262421a88f5128e1db454a8913071206d400981e48073002c01b87d1004e166c1fe8096806f000401a8027062e002c003803712be26b45e689b3152a244c4a381b5007100de000880d062e0c2c1d38f6102be06b43a286ef0eaa1a4a01ac001006a0a44054403580020c64013800b000e166c04681af006e2abc2ae89471366257c15389ad006a262201bc00b000e166c01b855f1ac2268c4a2899d130e0a9c01acbcd00690096012880b0d3902a600587d10b36025e023810680cf001c015c1f3002e166a013c075001700444dc89b10056002c338802680bf00040d18f090462037434580d9020a020404b881e804f257c4ba837b004d00ae01580108073017c34a91c70d2500ae4dc802b0072257c6d889b480bb109c553806a80570004005895f007201740338a51094e00ac32f809980fe26d44cc915d255a364c78c8095993a049c26a402b805645da035c0010346114a033c00109320dd4528405d8072257c005865f136226d46038325139101660358000807300040058317013240f405480391ac2019a01cc033000240f4057861912120c2c40b874b14a200e42638fff0bfa1fac3aa87c70d120b1402c8e43133100e60008a510e9640f40578909062e198c01c8b73008e3ffc26685fd090a1fac2c885b91c3100e65b9800112120c2c7ff84cd092e13bc84085810072025402e40af80020d6c0008317011a007436c8909102e1d2c52888d30b46109c147847d0cbe29aa054c00b014b000452880a3885617941d0409b94a6156204cc0990016257c91c89b10ed201e204cc0010016026440b8909013600cc3a58a51014612747ff85fd0986139c3f59081007e1d54147826b04ce09ba051c001062e023400e865f0db2242440b874b14a2168c469849d084e0a3c09484cd09da1e7a04dc00112120d6c24c874b14a210ac33184cd0ec2156204cc00b011302248b7408d82ea0002044c00114a201ae21585d3074101a622d891e80cf26843878b4e80670d6c000401994a20002005c0111372002c00c89d112f625948e1802794ca1f7401387db14b63be425b8eac803326c400586ab0c9237344af808d00ce0062013c37b1ca500664ba89ad06f6293c073400b802226bc4dc89b100b626c400c800b0066189c01340338d563734019806380ce26b200cc9b10032016e046895e80330064313800b004f257c02d89468033) (ReplayFast.packedGroup 6 0x3bcc4bb8f2f1e6e22f4005d2d70b91002600080031d9a1f7446880078b5a02f2002c001068e000e000800b05ca00142cd8003000e092482b8009001e3c240828093047603fc32f9055002a004c60384ea8027000478481051d9e03640d180dd0db6015c009842c802b233c000400f8012002c0018007000a166c021800f002a283c27540158002000c004800f0016001c02180050b362c0c05487dd20aa16b433591e101b23f4a004c0070006002c06483050189001e0058003200a000401a8003000a166c00580090046001c6b08014800f000400480070016000c4fe80230fe2043407280d30009001e0058009000a001c08880030fb6008a004c00b0006002401980170206283c67740178016000c0048033001f01d40024009800200240c0800f002203ac002400f800200240128004801300142cd8009001e005c0548026802f000400480030fe2036408680ec801f0024002859b000e003c5cd8026801f000400280070012000c3f8817f01b20434941842f07f2159c143853b21d90026002859b001202a400840098022000400280070fe60082001c00b0012000c00c88f48007000c004800b011a2382001c011001200142cd800b001e000c14d80650b72005c02e8b6d25b9005e0058009001e0014001829b00360192001c00f001200142cd800b000635840324003800600142cd800f013a00241e28029005a005c19780ba80530014033800f80020024002800f035e031c0048005001e002c2cd8a630225003e0598000801300142cd800b0012003c015804f1ac200a2015c001005600d600582e509c100ae0158010805b00142cd855f006a13ac00b805116da1c843918097131a14341ff8f19018100ae000806f001e0024002859b01e6011c6b080da804300ac002400f80020024005800f1002018a007c005001e01cc00882391369003e004805b001e020c01c400f801200140058007001e2e6c027400f8022001400381f30106003a004c001000a002c1728aa3001200b48958020805b00044778021802200140048001008a048c06b80a0801300142cd8009016e008407d80108043000405b8045100200e2004c21d18760b6c01f4005801600240029004802b00b44b940058002002c004801520ae008401d82e503462ef401880050cbe0b743398b90807700040058009002a415c47780218016002400a8031000a00843329224804300c407b8305021100560048041003e00040ba805480130014005801500b20134010804b0cca301c00440218016001400a8059009a144402c802100160054044807700760014026804b007a364c78c82270cbe4ab404a915c8113244418388f280ef002c47683071215016600a800b00b22382032d001122101764a982f1123d01660008175007501364808307123d00ee0028015001626e401d804b00ca013201dc0010016001400a82e5014e00ea010c00100ba294401080a300010086000805d0016005401080f914a2012c531805880bb005400580210096001480880e8809b012c90a83070cb1008600582e5002a01740108077009a19740008005002a002c172805d004201dc02689b92096257c1c58175128d01de000815b16dd01360088001000a005400589b900f6015402692b702262f3460789b51b3a364c08a404d809a000202ec47900010056002800b00ba01dc00a865d01150056000808900ba005431381db078a0274037865d002200140058f8b1372000c30c808f1b2636746d880f5044e3c64420889706120e2c5be8e2902322f62047c0ab132627544d28413163e373478c81f48117013c8c18a0f0ba102260058077002a020c02780050ba2017432e8a0f230501de00889b90002017400280150cba3e2c2d389b51b6201dc86c405d80ba26e44d8800512be26d466a894681070604000405d80220004041805514a2017425380050cbe26e404c895e81070004477805480ef000438184de802b005432e80111736199400a405b80c6002a00ac00b002a016c031c94705e623d202fc8ef0001016e0008015000a26e400582e500aa23bc0d18bbd0cbe4a5416e4055800a00ea00ac0051372020c000800500de01fc4dc81db078a01544008011002a33846988bfe80ab00144dc80e3022e0042027c0cd05e60312013c02701210016002865d0022014c002404d8cd244d2025c087060e0312004ce7f12390016002800900830534005403381920bbc0664009800a002c0049004805b0c0c48840098022001401680010066076c004800506b2023414389b10e5226e402589af00062a6470e895f06f62adc4c4899901ce3c64209811900820cd2025c971000625644bd897314aa2c7c6e68f1912ee1fe434d8c9d02d21fbc08c8336808723ec182897a806700140048001030200b2018ca49130900be47e830512f900b605f800a804703241818086801300140049005001500260088001000a034400582e5001200b401881a31e1205d401191688013000400488ef14c600ba011c105038e024c149808e801300040028009005a1a9c01881a30cc2036406e868b004610b2018c0430d5647a2016c005008634ec911802d0ed201e48f4402d8fb61c9c3928f370a8e018c02540238cbe1b7c02f40098002001400588ef004600b40044023800201dc3f880d9021a067c05a8030800b004401187290066))) (q (ReplayFast.packedGroup 5 0xc00d80290cc600e4001865f004e1cf400086610baa207a016c00d00570064011c0070d4e000c012802301bd006e005800300561984040801a8053003432f87dd000a005c02380e10216170c0be401f9ac2004a00bc00d000e005400b807f07ae00d200bc005001a001c005800300821aec2a4842907fa003c01680170b661e545b188f4802b197c006c331000f0044003859b001a00ec1d68007001a000c14580fd000d003600a8003004e10ac3ee802d1641001e00880150cba0034003800b000a00c4017801505ca002c12480190052415c32f82dd2372415200dc0230e96197c00d400d800e001400a800b0492017c82b4007803e001c01d9176800f001c0068005137225d44d989b115823c6452d8547070a20ea003c00d1ac2000c01380070fb9006e019800115b6207a006c99900060054020803b000a26e4006801b07fa010c73c89b113661da401f401b801625d4471803d01de1ee2006c003002a010401d8005001a189c1fe801b008500364ba89b1006e003402289ac808f01c44d4404595323d4c0a38f2f108d010e0018329019e25f2020c0190db60354013403f9532012201ec8fd11fe2fc447c403b8cbe005201bc00b11e9005e00b8558802b0044004cb9b0cca1f6c4d7847700ea2e6c01b8729000600540044039804a12f2004c009006f1f740018005006e26c44ba85bd13722a6403e8dcd135d00de0428026801700443ed803700161c2c03c4037959a002a01ac51100d1002e4da80110016000c14589ad00da002a000c057000100ce1b88000805b2374000402b9e120002014cbbd0001009e7668000804b0d3c000402386a20002010c19d000100660d18000801726e4005865d0031006e00d87ed1f1a26c200dc9b1070a0e0c4c48f8d13661fac21a82728033002c00280190cbe3c0a00cc08d0015004e48886b91341003e48b86b9138d002e008800b0e52004a005c00b00060394000834f0bd1002e81e80090006003c0058005002e014c00c4017802e000200cc0010dca01ec06892831b1605ec2d48edf1fc604b405684e908a9002e4dc800f0032002c00280ca8017000400d8379000a3fec0068d610015006e00080031d9a2dcc0bb401980060064004400b92e624444cf899d13423cbc8828d571de6002c3fc401980021dfc00bc5d31d99003e0088017001e00040c08728801f005c0078a63139d003e00c8017003600145cd8d610cca003a00dc00100063d441a785d7032e000c07887dc8033000401b80178022004e009800317360056000834f0dfa12f42d483f31d99004e004800100063b340428b9a801f0a1c2af8973133e261c4ce89a11b9a) (q (ReplayFast.packedGroup 3 0x42cd80070006007c0018007000200d435d859b001a0ff4531800e800700042cd8007000600146b089fa800b001c03f800d002a0f5a001c0010b363584001800d00820064011801a800300340038003000202c435886b90d6e030c0438033013d00060038017000227ec6b08001001a001c01a807f0006001401c8003004e000c213866300d619842ea84bf0b5100160038001002e27ec698831e8003005c0038001002635840028001002e1f7400380130d7600342d685c3001e148c005801d000e1a9c0018027004a008c39e8aeb0042198413086430d4100060008017005a358400dc00700c22682000c00d002e) (ReplayFast.packedGroup 0 0x880090cba001c006800101621ac435c86b70186021c015809e8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2437587 : (runProg 6 (evenMask 217) (s2437587,get4 s2437587 0) p2437587).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h43 h58 h59 h60 h61 h64 h94 h107 h113 h122 h125 h188
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u30 := (R u94 Z1481 94)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u124 := (R u60 Z3052 60)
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
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2437587 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3261 u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1003,(R u113 (R u65 Z1682 65) 113),Z2385⟩,⟨⟨(R Z469 u66 66),Z3521,(R Z469 u66 66),(R Z469 u66 66)⟩,(R Z1186 u8 8),Z1850,(R u113 Z2573 113)⟩,⟨⟨(R u94 (R u70 Z673 70) 94),Z4028,(R u94 (R u70 Z673 70) 94),(R u94 (R u70 Z673 70) 94)⟩,Z1392,Z2016,(R u113 Z2739 113)⟩,⟨⟨Z847,Z4098,Z847,Z847⟩,Z1541,Z2276,Z2837⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3317,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R Z1055 u69 69),Z1724,(R Z2431 u107 107)⟩,⟨⟨Z538,Z3632,Z538,Z538⟩,(R u57 Z1223 57),(R Z1900 u69 69),(R u113 Z2633 113)⟩,⟨⟨(R u71 Z714 71),Z4046,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1424 u124 124),Z2051,Z2767⟩,⟨⟨Z884,Z4117,Z884,Z884⟩,Z1564,Z2317,Z2859⟩⟩,⟨⟨⟨Z368,Z3378,Z368,Z368⟩,(R u70 Z1102 70),Z1773,Z2466⟩,⟨⟨Z576,Z3696,Z576,Z576⟩,(R u94 Z1307 94),(R u70 Z1944 70),Z2660⟩,⟨⟨Z751,Z4064,Z751,Z751⟩,(R u94 Z1462 94),(R (R Z2138 u58 58) u170 170),Z2793⟩,⟨⟨Z925,Z4138,Z925,Z925⟩,Z1584,Z2340,Z2901⟩⟩,⟨⟨⟨Z431,Z3441,Z431,Z431⟩,(R u71 Z1146 71),Z1829,(R u121 (R u113 Z2522 113) 121)⟩,⟨⟨Z625,Z3854,Z625,Z625⟩,(R Z1373 u123 123),(R u7 Z1977 7),(R Z2694 u124 124)⟩,⟨⟨(R Z789 u72 72),Z4081,(R Z789 u72 72),(R Z789 u72 72)⟩,(R u94 Z1523 94),(R u60 Z2235 60),Z2812⟩,⟨⟨(R Z972 u148 148),Z4157,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u94 Z1626 94),Z2363,(R u94 Z3199 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3294,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1022,Z1696,Z2396⟩,⟨⟨Z480,Z3546,Z480,Z480⟩,Z1193,Z1866,Z2583⟩,⟨⟨(R u94 (R u70 Z679 70) 94),Z4033,(R u94 (R u70 Z679 70) 94),(R u94 (R u70 Z679 70) 94)⟩,Z1396,Z2023,Z2754⟩,⟨⟨Z856,(R (R Z4103 u43 43) u107 107),Z856,Z856⟩,Z1546,Z2281,Z2841⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3321,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1067 6),Z1733,Z2437⟩,⟨⟨Z555,Z3642,Z555,Z555⟩,(R u57 Z1231 57),(R u6 Z1912 6),Z2648⟩,⟨⟨(R u71 Z723 71),Z4050,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1428,(R Z2062 u72 72),Z2776⟩,⟨⟨(R Z894 u66 66),Z4122,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1569,(R (R Z2327 u105 105) u125 125),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3385,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1116 7),(R (R Z1796 u67 67) u107 107),Z2471⟩,⟨⟨Z580,Z3752,Z580,Z580⟩,Z1333,(R u70 Z1950 70),(R u60 Z2664 60)⟩,⟨⟨(R Z760 u8 8),Z4068,(R Z760 u8 8),(R Z760 u8 8)⟩,(R u94 Z1509 94),Z2154,Z2800⟩,⟨⟨Z931,Z4142,Z931,Z931⟩,(R (R (R Z1609 u30 30) u64 64) u160 160),Z2345,Z2907⟩⟩,⟨⟨⟨Z440,Z3469,Z440,Z440⟩,(R u71 Z1153 71),Z1833,(R u121 (R u113 Z2529 113) 121)⟩,⟨⟨Z633,Z4016,Z633,Z633⟩,(R u60 Z1379 60),(R u71 Z1993 71),(R Z2699 u124 124)⟩,⟨⟨(R u1 Z798 1),Z4085,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u94 Z1529 94),(R u60 Z2240 60),Z2817⟩,⟨⟨(R Z977 u148 148),Z4163,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1633,Z2368,Z3231⟩⟩⟩,⟨⟨⟨⟨Z141,Z3304,Z141,Z141⟩,Z1032,Z1705,Z2411⟩,⟨⟨Z503,Z3557,Z503,Z503⟩,Z1200,Z1880,(R (R (R Z2615 u49 49) u59 59) u179 179)⟩,⟨⟨(R u7 Z694 7),Z4037,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1406,(R Z2034 u8 8),Z2758⟩,⟨⟨(R Z866 u2 2),Z4108,(R Z866 u2 2),(R Z866 u2 2)⟩,Z1552,(R (R Z2297 u61 61) u173 173),Z2847⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3351,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1086 70),(R Z1743 u66 66),Z2450⟩,⟨⟨Z563,Z3661,Z563,Z563⟩,Z1237,(R u6 Z1921 6),(R u60 Z2652 60)⟩,⟨⟨(R u71 Z730 71),Z4055,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1449 u30 30) u157 157),(R u57 Z2074 57),Z2783⟩,⟨⟨Z902,(R (R Z4126 u43 43) u107 107),Z902,Z902⟩,Z1573,Z2331,Z2886⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3412,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1124 7),Z1806,Z2482⟩,⟨⟨(R Z601 u5 5),Z3810,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1346 u59 59) u155 155),(R u7 Z1962 7),Z2674⟩,⟨⟨Z772,Z4072,Z772,Z772⟩,(R u94 Z1513 94),(R (R Z2164 u105 105) u122 122),Z2804⟩,⟨⟨Z942,Z4147,Z942,Z942⟩,(R u94 Z1614 94),Z2354,Z2911⟩⟩,⟨⟨⟨Z451,Z3488,Z451,Z451⟩,Z1163,Z1840,Z2541⟩,⟨⟨(R u6 Z644 6),Z4020,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u60 Z1384 60),(R u71 Z2000 71),(R (R (R Z2721 u49 49) u61 61) u181 181)⟩,⟨⟨(R (R Z814 u49 49) u145 145),Z4090,(R (R Z814 u49 49) u145 145),(R (R Z814 u49 49) u145 145)⟩,(R u94 Z1533 94),Z2260,Z2821⟩,⟨Z982,(R u1 Z1647 1),Z2374,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),(R Z3312 u124 124),(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1045,(R Z1716 u2 2),Z2422⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z3608,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,(R Z1210 u72 72),Z1886,(R (R (R Z2620 u49 49) u59 59) u179 179)⟩,⟨⟨(R u7 Z701 7),Z4041,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1413,Z2043,Z2762⟩,⟨⟨Z875,(R (R Z4113 u43 43) u107 107),Z875,Z875⟩,Z1560,(R (R Z2302 u61 61) u173 173),Z2854⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3372,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1095 70),Z1749,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨Z568,Z3670,Z568,Z568⟩,(R (R (R Z1292 u30 30) u58 58) u154 154),(R u70 Z1935 70),(R u60 Z2656 60)⟩,⟨⟨Z742,Z4059,Z742,Z742⟩,(R (R (R Z1453 u30 30) u61 61) u157 157),Z2117,Z2788⟩,⟨⟨Z913,(R (R Z4131 u43 43) u107 107),Z913,Z913⟩,Z1579,Z2335,Z2891⟩⟩,⟨⟨⟨Z421,Z3420,Z421,Z421⟩,(R u7 Z1130 7),(R Z1825 u164 164),Z2486⟩,⟨⟨Z616,Z3817,Z616,Z616⟩,Z1365,(R u7 Z1971 7),Z2685⟩,⟨⟨Z781,Z4077,Z781,Z781⟩,(R u94 Z1518 94),(R (R Z2168 u105 105) u122 122),Z2808⟩,⟨⟨(R Z950 u67 67),Z4152,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1618,Z2359,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨Z460,Z3501,Z460,Z460⟩,Z1176,Z1846,(R (R (R Z2565 u49 49) u58 58) u178 178)⟩,⟨⟨(R u70 Z664 70),Z4024,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u60 Z1388 60),Z2005,(R (R (R Z2726 u49 49) u61 61) u181 181)⟩,⟨⟨(R u65 Z830 65),Z4094,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1537,(R (R Z2270 u107 107) u124 124),Z2833⟩,⟨Z999,(R u65 Z1670 65),Z2379,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3263 u123 123) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,Z1004,(R u113 (R u65 Z1685 65) 113),Z2386⟩,⟨⟨(R Z472 u66 66),Z3522,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1187 u8 8),Z1851,(R u113 Z2574 113)⟩,⟨⟨(R u70 Z674 70),Z4030,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u60 Z1393 60),Z2017,(R u113 Z2745 113)⟩,⟨⟨Z849,Z4100,Z849,Z849⟩,Z1543,Z2277,Z2838⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3318,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1057,Z1727,(R Z2433 u107 107)⟩,⟨⟨(R Z550 u140 140),Z3633,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u57 Z1225 57),(R Z1901 u69 69),(R u113 Z2636 113)⟩,⟨⟨(R u71 Z717 71),Z4047,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1425 u124 124),Z2054,Z2768⟩,⟨⟨Z886,Z4118,Z886,Z886⟩,Z1565,(R (R Z2323 u105 105) u125 125),Z2862⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3380,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u94 (R u70 Z1103 70) 94),Z1775,Z2467⟩,⟨⟨Z577,Z3703,Z577,Z577⟩,(R u94 Z1312 94),(R u70 Z1946 70),(R u60 Z2661 60)⟩,⟨⟨Z752,Z4065,Z752,Z752⟩,Z1468,(R (R Z2140 u58 58) u170 170),Z2794⟩,⟨⟨Z926,Z4139,Z926,Z926⟩,Z1586,Z2341,Z2902⟩⟩,⟨⟨⟨Z433,Z3443,Z433,Z433⟩,(R u71 Z1148 71),Z1830,(R u121 (R u113 Z2523 113) 121)⟩,⟨⟨(R Z627 u69 69),Z3866,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1374 u89 89) u123 123),(R u7 Z1978 7),(R Z2695 u124 124)⟩,⟨⟨(R Z791 u72 72),Z4082,(R Z791 u72 72),(R Z791 u72 72)⟩,(R u94 Z1525 94),Z2236,Z2813⟩,⟨⟨(R Z973 u148 148),Z4158,(R Z973 u148 148),(R Z973 u148 148)⟩,(R u94 Z1627 94),Z2365,(R u94 Z3200 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3298,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1025 u5 5),Z1698,Z2398⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z3547,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,Z1194,Z1869,(R Z2593 u122 122)⟩,⟨⟨Z686,Z4034,Z686,Z686⟩,Z1402,Z2025,Z2755⟩,⟨⟨Z858,Z4105,Z858,Z858⟩,Z1547,Z2283,Z2843⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3323,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1069 6),Z1736,Z2439⟩,⟨⟨Z556,Z3644,Z556,Z556⟩,(R u57 Z1232 57),(R u6 Z1915 6),(R u60 Z2649 60)⟩,⟨⟨(R u71 Z726 71),Z4051,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1439,(R Z2063 u72 72),Z2777⟩,⟨⟨(R Z896 u66 66),(R (R Z4123 u43 43) u107 107),(R Z896 u66 66),(R Z896 u66 66)⟩,Z1570,(R (R Z2328 u105 105) u125 125),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3386,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1118 7),(R (R Z1798 u67 67) u107 107),Z2478⟩,⟨⟨Z590,Z3754,Z590,Z590⟩,Z1339,(R u70 Z1951 70),(R u60 Z2665 60)⟩,⟨⟨(R Z761 u8 8),Z4069,(R Z761 u8 8),(R Z761 u8 8)⟩,(R u94 Z1510 94),Z2156,Z2801⟩,⟨⟨Z933,Z4143,Z933,Z933⟩,(R (R (R Z1610 u30 30) u64 64) u160 160),Z2346,Z2908⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3470,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u71 Z1155 71),Z1836,(R u121 (R u113 Z2531 113) 121)⟩,⟨⟨(R u6 Z635 6),Z4017,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1380,(R u71 Z1994 71),Z2700⟩,⟨⟨(R u1 Z800 1),Z4086,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u94 Z1530 94),Z2241,Z2818⟩,⟨⟨Z978,Z4164,Z978,Z978⟩,Z1638,Z2369,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨Z161,Z3305,Z161,Z161⟩,Z1034,Z1707,Z2412⟩,⟨⟨Z506,Z3581,Z506,Z506⟩,Z1202,Z1881,(R (R (R Z2616 u49 49) u59 59) u179 179)⟩,⟨⟨(R u7 Z695 7),(R (R Z4038 u43 43) u107 107),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1407,(R Z2035 u8 8),Z2759⟩,⟨⟨(R Z868 u2 2),Z4109,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1553,(R (R Z2299 u61 61) u173 173),Z2849⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3352,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1089 70),(R Z1744 u66 66),(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z564,Z3663,Z564,Z564⟩,Z1269,(R u6 Z1923 6),Z2653⟩,⟨⟨(R u71 Z732 71),Z4056,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R (R Z1450 u30 30) u61 61) u157 157),(R u57 Z2081 57),Z2784⟩,⟨⟨Z905,(R (R Z4127 u43 43) u107 107),Z905,Z905⟩,Z1575,Z2332,Z2887⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3413,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1126 7),(R Z1820 u164 164),Z2483⟩,⟨⟨(R Z602 u5 5),Z3811,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1353,(R u7 Z1965 7),Z2679⟩,⟨⟨Z775,Z4073,Z775,Z775⟩,(R u94 Z1514 94),(R Z2165 u105 105),Z2805⟩,⟨⟨(R Z945 u67 67),Z4148,(R Z945 u67 67),(R Z945 u67 67)⟩,(R u94 Z1615 94),Z2356,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z454,Z3491,Z454,Z454⟩,Z1168,Z1841,Z2560⟩,⟨⟨(R u6 Z648 6),Z4021,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u60 Z1385 60),(R u71 Z2002 71),(R (R (R Z2722 u49 49) u61 61) u181 181)⟩,⟨⟨(R u65 Z821 65),Z4091,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1534,Z2262,Z2823⟩,⟨Z984,(R u1 Z1649 1),Z2376,Z3245⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z3313 u124 124),Z187,Z187⟩,Z1048,(R Z1718 u2 2),Z2424⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z3610,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,(R Z1212 u72 72),Z1889,(R u113 Z2621 113)⟩,⟨⟨(R u7 Z703 7),Z4042,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1415,Z2045,Z2764⟩,⟨⟨Z876,Z4114,Z876,Z876⟩,Z1561,Z2304,Z2855⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3373,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u94 (R u70 Z1097 70) 94),Z1752,(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z569,Z3689,Z569,Z569⟩,(R (R Z1293 u58 58) u154 154),(R u70 Z1938 70),Z2657⟩,⟨⟨Z745,Z4061,Z745,Z745⟩,(R (R Z1454 u61 61) u157 157),Z2124,Z2790⟩,⟨⟨Z916,Z4132,Z916,Z916⟩,Z1581,Z2336,Z2892⟩⟩,⟨⟨⟨Z424,Z3424,Z424,Z424⟩,(R u71 Z1139 71),Z1826,Z2487⟩,⟨⟨Z618,Z3818,Z618,Z618⟩,(R (R Z1370 u89 89) u123 123),(R u7 Z1973 7),Z2686⟩,⟨⟨Z784,Z4078,Z784,Z784⟩,(R u94 Z1519 94),(R Z2169 u122 122),Z2809⟩,⟨⟨Z951,Z4153,Z951,Z951⟩,Z1619,Z2360,(R (R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨Z463,Z3505,Z463,Z463⟩,Z1178,Z1847,(R (R (R Z2566 u49 49) u58 58) u178 178)⟩,⟨⟨(R u94 (R u70 Z667 70) 94),Z4025,(R u94 (R u70 Z667 70) 94),(R u94 (R u70 Z667 70) 94)⟩,Z1389,Z2011,Z2729⟩,⟨⟨(R u113 (R u65 Z834 65) 113),Z4095,(R u113 (R u65 Z834 65) 113),(R u113 (R u65 Z834 65) 113)⟩,Z1538,(R (R Z2272 u107 107) u124 124),Z2834⟩,⟨Z1000,(R u65 Z1673 65),Z2381,(R (R Z3258 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3292,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1013,Z1693,Z2390⟩,⟨⟨Z474,Z3524,Z474,Z474⟩,(R Z1189 u8 8),Z1852,(R u113 Z2577 113)⟩,⟨⟨(R u94 (R u70 Z676 70) 94),Z4031,(R u94 (R u70 Z676 70) 94),(R u94 (R u70 Z676 70) 94)⟩,(R u60 Z1394 60),Z2019,(R Z2750 u125 125)⟩,⟨⟨Z850,Z4101,Z850,Z850⟩,Z1544,Z2278,Z2839⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3319,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1060 6),Z1730,(R Z2434 u107 107)⟩,⟨⟨(R Z552 u140 140),Z3635,(R Z552 u140 140),(R Z552 u140 140)⟩,(R u57 Z1226 57),(R Z1904 u69 69),(R Z2645 u123 123)⟩,⟨⟨(R u71 Z720 71),Z4048,(R u71 Z720 71),(R u71 Z720 71)⟩,(R Z1426 u124 124),(R Z2059 u72 72),Z2770⟩,⟨⟨Z889,Z4119,Z889,Z889⟩,Z1566,(R (R Z2325 u105 105) u125 125),Z2863⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3382,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1110,Z1778,Z2468⟩,⟨⟨Z578,Z3746,Z578,Z578⟩,(R (R Z1319 u89 89) u122 122),(R u70 Z1947 70),(R u60 Z2662 60)⟩,⟨⟨Z755,Z4066,Z755,Z755⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2141 u58 58) u170 170),Z2796⟩,⟨⟨Z928,Z4140,Z928,Z928⟩,Z1587,Z2342,Z2903⟩⟩,⟨⟨⟨Z434,Z3445,Z434,Z434⟩,(R u71 Z1150 71),Z1831,(R u121 (R u113 Z2525 113) 121)⟩,⟨⟨(R Z628 u69 69),Z3868,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1375,(R u71 Z1988 71),(R Z2697 u124 124)⟩,⟨⟨Z792,Z4083,Z792,Z792⟩,(R u94 Z1526 94),(R u60 Z2237 60),Z2814⟩,⟨⟨(R Z975 u148 148),Z4160,(R Z975 u148 148),(R Z975 u148 148)⟩,(R u94 Z1628 94),Z2366,(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3299,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1027 u5 5),Z1699,(R Z2404 u43 43)⟩,⟨⟨(R (R Z500 u3 3) u43 43),Z3550,(R (R Z500 u3 3) u43 43),(R (R Z500 u3 3) u43 43)⟩,Z1196,(R Z1874 u5 5),Z2594⟩,⟨⟨(R u7 Z688 7),Z4035,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1403,Z2028,Z2756⟩,⟨⟨Z860,Z4106,Z860,Z860⟩,Z1549,Z2287,Z2844⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3327,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1073 6),(R Z1741 u66 66),Z2440⟩,⟨⟨Z557,Z3645,Z557,Z557⟩,(R u57 Z1234 57),(R u6 Z1918 6),Z2650⟩,⟨⟨(R u71 Z727 71),Z4052,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1440,(R u57 Z2070 57),Z2781⟩,⟨⟨Z898,(R (R Z4124 u43 43) u107 107),Z898,Z898⟩,Z1571,Z2329,(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3388,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1120 7),Z1799,Z2479⟩,⟨⟨Z596,Z3756,Z596,Z596⟩,(R (R Z1344 u59 59) u155 155),Z1952,Z2666⟩,⟨⟨Z766,Z4070,Z766,Z766⟩,(R u94 Z1511 94),Z2158,Z2802⟩,⟨⟨Z935,Z4145,Z935,Z935⟩,(R (R Z1612 u64 64) u160 160),Z2348,Z2909⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3472,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1156 71),Z1837,(R u121 (R u113 Z2532 113) 121)⟩,⟨⟨(R u6 Z638 6),Z4018,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1381,(R u71 Z1997 71),Z2703⟩,⟨⟨(R u1 Z804 1),Z4088,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u94 Z1531 94),(R u60 Z2242 60),Z2819⟩,⟨⟨Z980,Z4167,Z980,Z980⟩,Z1640,Z2371,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3306,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1039,Z1710,Z2416⟩,⟨⟨Z512,Z3582,Z512,Z512⟩,Z1204,Z1883,(R (R (R Z2618 u49 49) u59 59) u179 179)⟩,⟨⟨(R u7 Z697 7),Z4039,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1409,Z2038,Z2760⟩,⟨⟨Z872,Z4111,Z872,Z872⟩,Z1555,(R (R Z2300 u61 61) u173 173),Z2850⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3353,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u94 (R u70 Z1091 70) 94),(R Z1745 u66 66),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨Z566,Z3665,Z566,Z566⟩,Z1277,(R u6 Z1924 6),Z2654⟩,⟨⟨Z735,Z4057,Z735,Z735⟩,(R (R (R Z1451 u30 30) u61 61) u157 157),(R u57 Z2083 57),Z2785⟩,⟨⟨Z907,(R (R Z4128 u43 43) u107 107),Z907,Z907⟩,Z1576,Z2333,Z2888⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3415,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1127 7),(R Z1823 u164 164),Z2484⟩,⟨⟨Z610,Z3813,Z610,Z610⟩,Z1354,(R u7 Z1967 7),Z2680⟩,⟨⟨Z777,Z4075,Z777,Z777⟩,(R u94 Z1516 94),(R (R Z2166 u105 105) u122 122),Z2806⟩,⟨⟨(R Z947 u67 67),Z4149,(R Z947 u67 67),(R Z947 u67 67)⟩,(R u94 Z1616 94),Z2357,(R (R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨Z457,Z3495,Z457,Z457⟩,Z1172,Z1842,(R (R (R Z2562 u49 49) u58 58) u178 178)⟩,⟨⟨(R u6 Z651 6),(R (R Z4022 u43 43) u107 107),(R u6 Z651 6),(R u6 Z651 6)⟩,Z1386,(R u71 Z2003 71),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u65 Z824 65),(R (R Z4092 u43 43) u107 107),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1535,Z2264,Z2824⟩,⟨Z986,(R u1 Z1653 1),Z2377,Z3246⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R Z3315 u124 124),(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R Z1051 u69 69),Z1720,(R Z2429 u107 107)⟩,⟨⟨Z527,Z3611,Z527,Z527⟩,(R Z1213 u72 72),Z1892,(R u113 Z2624 113)⟩,⟨⟨(R u7 Z704 7),Z4043,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1418,Z2048,Z2765⟩,⟨⟨Z880,Z4115,Z880,Z880⟩,Z1562,Z2306,Z2857⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3375,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1099 70),Z1758,Z2463⟩,⟨⟨Z574,Z3690,Z574,Z574⟩,(R (R (R Z1294 u30 30) u58 58) u154 154),(R u70 Z1940 70),(R u60 Z2658 60)⟩,⟨⟨Z746,Z4062,Z746,Z746⟩,(R u94 Z1456 94),Z2126,Z2791⟩,⟨⟨(R Z919 u3 3),Z4135,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1582,Z2337,Z2896⟩⟩,⟨⟨⟨Z425,Z3425,Z425,Z425⟩,(R u71 Z1142 71),Z1827,(R u121 (R u113 Z2516 113) 121)⟩,⟨⟨Z619,Z3823,Z619,Z619⟩,(R (R Z1371 u89 89) u123 123),(R u7 Z1974 7),Z2689⟩,⟨⟨(R Z786 u72 72),Z4079,(R Z786 u72 72),(R Z786 u72 72)⟩,(R u94 Z1520 94),Z2223,Z2810⟩,⟨⟨Z952,Z4154,Z952,Z952⟩,Z1620,Z2361,(R (R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨Z466,Z3517,Z466,Z466⟩,Z1181,Z1848,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u70 Z668 70),Z4026,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u60 Z1390 60),Z2013,(R u113 Z2732 113)⟩,⟨⟨(R u113 (R u65 Z837 65) 113),Z4096,(R u113 (R u65 Z837 65) 113),(R u113 (R u65 Z837 65) 113)⟩,Z1539,(R (R Z2273 u107 107) u124 124),Z2835⟩,⟨Z1001,(R u113 (R u65 Z1676 65) 113),Z2382,(R (R Z3259 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3293,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1019,Z1695,Z2392⟩,⟨⟨Z477,Z3545,Z477,Z477⟩,Z1190,Z1860,Z2579⟩,⟨⟨(R u70 Z677 70),Z4032,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u60 Z1395 60),Z2022,Z2753⟩,⟨⟨Z854,Z4102,Z854,Z854⟩,Z1545,Z2280,Z2840⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3320,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1063 6),Z1731,Z2435⟩,⟨⟨(R Z553 u140 140),Z3641,(R Z553 u140 140),(R Z553 u140 140)⟩,(R u57 Z1229 57),Z1905,Z2647⟩,⟨⟨(R u71 Z721 71),Z4049,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1427 u124 124),(R Z2061 u72 72),Z2771⟩,⟨⟨(R Z892 u66 66),Z4121,(R Z892 u66 66),(R Z892 u66 66)⟩,Z1567,(R Z2326 u125 125),Z2875⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3384,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1113 7),(R (R Z1794 u67 67) u107 107),Z2470⟩,⟨⟨Z579,Z3749,Z579,Z579⟩,Z1322,(R u70 Z1949 70),Z2663⟩,⟨⟨Z758,(R (R Z4067 u43 43) u107 107),Z758,Z758⟩,(R u94 Z1508 94),(R (R Z2143 u58 58) u170 170),Z2797⟩,⟨⟨Z929,Z4141,Z929,Z929⟩,Z1595,Z2343,Z2906⟩⟩,⟨⟨⟨Z437,Z3446,Z437,Z437⟩,(R u71 Z1152 71),Z1832,(R u121 (R u113 Z2528 113) 121)⟩,⟨⟨(R Z630 u69 69),Z4015,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1376,(R u71 Z1991 71),(R Z2698 u124 124)⟩,⟨⟨(R u1 Z795 1),Z4084,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u94 Z1528 94),(R u60 Z2239 60),Z2815⟩,⟨⟨(R Z976 u148 148),Z4161,(R Z976 u148 148),(R Z976 u148 148)⟩,(R u94 Z1629 94),Z2367,Z3211⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3300,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1028 u5 5),Z1701,Z2410⟩,⟨⟨Z501,Z3555,Z501,Z501⟩,Z1198,(R Z1875 u5 5),Z2613⟩,⟨⟨(R u7 Z691 7),Z4036,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1404,(R Z2033 u8 8),Z2757⟩,⟨⟨Z863,Z4107,Z863,Z863⟩,Z1550,Z2289,Z2846⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3328,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1076 6),(R Z1742 u66 66),Z2444⟩,⟨⟨Z561,Z3651,Z561,Z561⟩,(R u57 Z1235 57),(R u6 Z1920 6),Z2651⟩,⟨⟨(R u71 Z729 71),(R (R Z4053 u43 43) u107 107),(R u71 Z729 71),(R u71 Z729 71)⟩,Z1445,(R u57 Z2072 57),Z2782⟩,⟨⟨Z900,(R (R Z4125 u43 43) u107 107),Z900,Z900⟩,Z1572,Z2330,(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3390,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1122 7),Z1800,Z2480⟩,⟨⟨Z599,Z3757,Z599,Z599⟩,(R (R Z1345 u59 59) u155 155),Z1958,(R u60 Z2667 60)⟩,⟨⟨Z771,Z4071,Z771,Z771⟩,(R u94 Z1512 94),Z2161,Z2803⟩,⟨⟨Z939,Z4146,Z939,Z939⟩,(R (R (R Z1613 u30 30) u64 64) u160 160),Z2351,Z2910⟩⟩,⟨⟨⟨Z450,Z3473,Z450,Z450⟩,Z1158,Z1839,(R u113 Z2537 113)⟩,⟨⟨(R u6 Z642 6),Z4019,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u60 Z1382 60),(R u71 Z1999 71),Z2704⟩,⟨⟨(R u1 Z806 1),Z4089,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u94 Z1532 94),(R u60 Z2243 60),Z2820⟩,⟨Z981,(R u1 Z1644 1),Z2372,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3310,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1041,(R Z1715 u2 2),Z2418⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z3586,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,Z1207,Z1884,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u7 Z700 7),Z4040,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1412,Z2042,Z2761⟩,⟨⟨Z873,Z4112,Z873,Z873⟩,Z1558,(R (R Z2301 u61 61) u173 173),Z2853⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3359,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1093 70),Z1746,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z567,Z3668,Z567,Z567⟩,(R (R (R Z1291 u30 30) u58 58) u154 154),(R u6 Z1925 6),(R u60 Z2655 60)⟩,⟨⟨Z739,Z4058,Z739,Z739⟩,(R (R (R Z1452 u30 30) u61 61) u157 157),(R Z2086 u43 43),Z2787⟩,⟨⟨Z911,(R (R Z4130 u43 43) u107 107),Z911,Z911⟩,Z1578,Z2334,Z2890⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3417,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1129 7),(R Z1824 u164 164),Z2485⟩,⟨⟨Z613,Z3816,Z613,Z613⟩,Z1356,(R u7 Z1968 7),Z2683⟩,⟨⟨Z778,Z4076,Z778,Z778⟩,(R u94 Z1517 94),(R (R Z2167 u105 105) u122 122),Z2807⟩,⟨⟨(R Z948 u67 67),Z4151,(R Z948 u67 67),(R Z948 u67 67)⟩,(R u94 Z1617 94),Z2358,Z3158⟩⟩,⟨⟨⟨Z459,Z3500,Z459,Z459⟩,Z1174,Z1845,(R (R (R Z2563 u49 49) u58 58) u178 178)⟩,⟨⟨(R u70 Z661 70),Z4023,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1387,(R u71 Z2004 71),(R (R (R Z2725 u49 49) u61 61) u181 181)⟩,⟨⟨(R u113 (R u65 Z828 65) 113),Z4093,(R u113 (R u65 Z828 65) 113),(R u113 (R u65 Z828 65) 113)⟩,Z1536,Z2267,Z2829⟩,⟨Z998,(R u1 Z1655 1),Z2378,Z3247⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R Z3316 u124 124),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R Z1053 u69 69),Z1721,(R Z2430 u107 107)⟩,⟨⟨Z528,Z3613,Z528,Z528⟩,(R u57 Z1220 57),Z1895,(R u113 Z2632 113)⟩,⟨⟨(R u7 Z706 7),Z4044,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1423 u124 124),Z2049,Z2766⟩,⟨⟨Z882,Z4116,Z882,Z882⟩,Z1563,Z2311,Z2858⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3376,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u94 (R u70 Z1100 70) 94),(R (R Z1768 u3 3) u43 43),Z2464⟩,⟨⟨Z575,Z3691,Z575,Z575⟩,(R (R (R Z1295 u30 30) u58 58) u154 154),(R u70 Z1941 70),Z2659⟩,⟨⟨Z749,Z4063,Z749,Z749⟩,(R u94 Z1457 94),Z2135,Z2792⟩,⟨⟨(R Z921 u3 3),Z4136,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1583,Z2339,Z2897⟩⟩,⟨⟨⟨Z428,Z3427,Z428,Z428⟩,(R u71 Z1144 71),Z1828,(R u121 (R u113 Z2519 113) 121)⟩,⟨⟨Z622,Z3824,Z622,Z622⟩,(R (R Z1372 u89 89) u123 123),(R u7 Z1976 7),Z2692⟩,⟨⟨(R Z787 u72 72),(R (R Z4080 u43 43) u107 107),(R Z787 u72 72),(R Z787 u72 72)⟩,(R u94 Z1522 94),Z2234,Z2811⟩,⟨⟨Z958,Z4156,Z958,Z958⟩,Z1621,Z2362,Z3198⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3519,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1184 u8 8),Z1849,(R u113 Z2570 113)⟩,⟨⟨(R u70 Z670 70),Z4027,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u60 Z1391 60),Z2014,(R u113 Z2738 113)⟩,⟨⟨Z845,Z4097,Z845,Z845⟩,Z1540,(R (R Z2274 u107 107) u124 124),Z2836⟩,⟨Z1002,(R u65 Z1679 65),Z2384,(R (R Z3260 u123 123) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2437587 ok2437587)
