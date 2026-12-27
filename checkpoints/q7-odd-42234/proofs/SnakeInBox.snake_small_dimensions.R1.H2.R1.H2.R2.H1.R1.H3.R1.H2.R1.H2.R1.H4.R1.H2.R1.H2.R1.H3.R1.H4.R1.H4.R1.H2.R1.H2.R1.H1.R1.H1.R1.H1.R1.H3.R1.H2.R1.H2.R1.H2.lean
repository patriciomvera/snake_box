import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 17114587327) (lf 286725) (lf 286725)) (node (lf 29140078370853) (lf 1916933) (lf 29140078370853) (lf 29140078370853)) (lf 1144019320927797406) (lf 69825364418639)) (node (node (lf 1433745) (lf 3277083) (lf 1433745) (lf 1433745)) (node (lf 4094042157) (lf 15302008932) (lf 4094042157) (lf 4094042157)) (lf 50032947060803) (lf 56631493189671)) (node (node (lf 100615582834835) (lf 3195205) (lf 100615582834835) (lf 100615582834835)) (node (lf 29140480991253) (lf 136351656640566) (lf 29140480991253) (lf 29140480991253)) (lf 15101206735) (lf 132507057823917)) (node (node (lf 12684861595) (lf 3342703) (lf 12684861595) (lf 12684861595)) (node (lf 105016045559963) (lf 138554572243056) (lf 105016045559963) (lf 105016045559963)) (lf 104576584825607806998102042) (lf 8892402629997261095088))) (node (node (node (lf 1597603) (lf 1157564758855909600) (lf 1597603) (lf 1597603)) (node (lf 30239321546787) (lf 1105960) (lf 30239321546787) (lf 30239321546787)) (lf 6644392003) (lf 53332690051105)) (node (node (lf 1712273) (lf 3309863) (lf 1712273) (lf 1712273)) (node (lf 1433647) (lf 102264782405656) (lf 1433647) (lf 1433647)) (lf 1679437) (lf 62129454243881)) (node (node (lf 88520954929301) (lf 3391829) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638307581975) (lf 123159530176596) (lf 34638307581975) (lf 34638307581975)) (lf 6107586579) (lf 69826572574767)) (node (node (lf 6375596059) (lf 3449251) (lf 6375596059) (lf 6375596059)) (lf 68723570860077) (lf 68725718605909) (lf 1892535))) (node (node (node (lf 1122439) (lf 3547567) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 15301927012) (lf 26940786663461) (lf 26940786663461)) (lf 125908377182403) (lf 1153045214564843680)) (node (node (lf 29138736029715) (lf 3162419) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452267) (lf 704552) (lf 16040452267) (lf 16040452267)) (lf 14832771277) (lf 1117024664621465828)) (node (node (lf 50029859659795) (lf 3277149) (lf 50029859659795) (lf 50029859659795)) (node (lf 3825655849) (lf 17046683734) (lf 3825655849) (lf 3825655849)) (lf 120960574849172) (lf 131407411994831)) (node (node (lf 2214846493) (lf 3441023) (lf 2214846493) (lf 2214846493)) (lf 139100905971869) (lf 139103322218715) (lf 68727731888189))) (node (node (node (lf 1679505) (lf 3293455) (lf 1679505) (lf 1679505)) (node (lf 129204361732267) (lf 1187880) (lf 129204361732267) (lf 129204361732267)) (lf 1035941177349128326) (lf 13134550210374361710628)) (node (node (lf 117110136348821) (lf 3359035) (lf 117110136348821) (lf 117110136348821)) (node (lf 131953275027600) (lf 125356405981236) (lf 131953275027600) (lf 131953275027600)) (lf 100949364644900102929465414) (lf 68726792429645)) (node (node (lf 981871590655615122) (lf 3457381) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 101717107974297) (lf 126459138850916) (lf 101717107974297) (lf 101717107974297)) (lf 8120885273) (lf 13577312605488510992432)) (node (node (lf 3422855203) (lf 12214255621) (lf 3422855203) (lf 3422855203)) (lf 69823216705591) (lf 9298167940976811344028) (lf 2089087)))) (node (node (node (node (lf 286739) (lf 141304359002353) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 16643981317) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1441185969646010400) (lf 140202833862875)) (node (node (lf 1695879) (lf 3178785) (lf 1695879) (lf 1695879)) (node (lf 7315365933) (lf 1917073) (lf 7315365933) (lf 7315365933)) (lf 113813212455107) (lf 13208364209916567142438)) (node (node (lf 819738705199775878) (lf 3211591) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11363464594523139899412) (lf 12482953274) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 16174948557) (lf 139104127590573)) (node (node (lf 14832378013) (lf 3457393) (lf 14832378013) (lf 14832378013)) (node (lf 104466222637210) (lf 139654889193596) (lf 104466222637210) (lf 104466222637210)) (lf 122610245001371) (lf 1007715))) (node (node (node (lf 172037) (lf 3195139) (lf 172037) (lf 172037)) (node (lf 56628540153895) (lf 12214919222) (lf 56628540153895) (lf 56628540153895)) (lf 13624729795) (lf 6510321697)) (node (node (lf 3422724115) (lf 3424553) (lf 3422724115) (lf 3422724115)) (node (lf 7449485359) (lf 123155503644696) (lf 7449485359) (lf 7449485359)) (lf 5436448837) (lf 66527500738601)) (node (node (lf 101715094446217) (lf 3408215) (lf 101715094446217) (lf 101715094446217)) (node (lf 11437260579666835849238) (lf 131955623329876) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 51132995624981) (lf 13503584177088541343790)) (node (node (lf 86441664369572614550798358) (lf 3187075) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8389107765) (lf 53332555767885) (lf 17249018089))) (node (node (node (lf 1122313) (lf 3227913) (lf 1122313) (lf 1122313)) (node (lf 31339370061861) (lf 1917063) (lf 31339370061861) (lf 31339370061861)) (lf 125908377247941) (lf 6778806307)) (node (node (lf 46732801187861) (lf 3375413) (lf 46732801187861) (lf 46732801187861)) (node (lf 8781505959783715651750) (lf 15435874344) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 15906611405) (lf 131407411765419)) (node (node (lf 10404368998033204142098) (lf 3318163) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 66524279136297) (lf 15705260122) (lf 66524279136297) (lf 66524279136297)) (lf 6376054807) (lf 9372026984762366017742)) (node (node (lf 6509830173) (lf 57349) (lf 6509830173) (lf 6509830173)) (lf 1135011022429847708) (lf 121510733455517) (lf 1711436586065559612))) (node (node (node (lf 1679533) (lf 3178773) (lf 1679533) (lf 1679533)) (node (lf 102816082649251) (lf 12215001142) (lf 102816082649251) (lf 102816082649251)) (lf 14027382921) (lf 130307766132901)) (node (node (lf 7822230220957683957892) (lf 3522875) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557187619) (lf 136351522422836) (lf 3557187619) (lf 3557187619)) (lf 13893198023) (lf 13429788191944442740780)) (node (node (lf 2214830107) (lf 3424615) (lf 2214830107) (lf 2214830107)) (node (lf 101717040857240) (lf 138553766936676) (lf 101717040857240) (lf 101717040857240)) (lf 8120967193) (lf 141303419363565)) (node (node (lf 6644097059) (lf 14227767301) (lf 6644097059) (lf 6644097059)) (lf 69823216672799) (lf 1826911) (lf 1720444884832075838)))) (node (node (node (node (lf 1204357) (lf 141304358904033) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 17046683653) (lf 125905692565667) (lf 125905692565667)) (lf 1597507) (lf 140202699612367)) (node (node (lf 927837191354318982) (lf 3293473) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15906218155) (lf 16644186232) (lf 15906218155) (lf 15906218155)) (lf 129206375243971) (lf 16040911047)) (node (node (lf 18143619768341) (lf 3195211) (lf 18143619768341) (lf 18143619768341)) (node (lf 103915996881045) (lf 126456320278586) (lf 103915996881045) (lf 103915996881045)) (lf 5839167571) (lf 9298240007368015970476)) (node (node (lf 8117414157133615939732) (lf 3424627) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1548349) (lf 120960977551514) (lf 811059))) (node (node (node (lf 1220741) (lf 3285391) (lf 1220741) (lf 1220741)) (node (lf 88858040197222780681601030) (lf 14228185172) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 55531042021443) (lf 141302345490653)) (node (node (lf 3422773267) (lf 3195179) (lf 3422773267) (lf 3422773267)) (node (lf 4228243495) (lf 131951596797976) (lf 4228243495) (lf 4228243495)) (lf 7315497029) (lf 15638257893)) (node (node (lf 828746454143238280) (lf 3178841) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12416639143) (lf 14630469718) (lf 12416639143) (lf 12416639143)) (lf 5704818709) (lf 132507192090831)) (node (node (lf 10671579287) (lf 3416479) (lf 10671579287) (lf 10671579287)) (lf 68723570810909) (lf 68725987057693) (lf 140754200363192))) (node (node (node (lf 368657) (lf 3244301) (lf 368657) (lf 368657)) (node (lf 89464347826477860678582308) (lf 16644104312) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 56630687883331) (lf 1876069)) (node (node (lf 99516071190675) (lf 3506485) (lf 99516071190675) (lf 99516071190675)) (node (lf 7583703087) (lf 16912449576) (lf 7583703087) (lf 7583703087)) (lf 5436465223) (lf 129758144315562)) (node (node (lf 102814874558611) (lf 3490145) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120639541) (lf 139652607492186) (lf 8120639541) (lf 8120639541)) (lf 47834326425623) (lf 9372022478413690945710)) (node (node (lf 123705863938201) (lf 1089553) (lf 123705863938201) (lf 123705863938201)) (lf 4228341807) (lf 139103322218709) (lf 141304224653533))) (node (node (node (lf 647185) (lf 3162391) (lf 647185) (lf 647185)) (node (lf 837765199746654370) (lf 14228267092) (lf 837765199746654370) (lf 837765199746654370)) (lf 127557309087940) (lf 129757943210148)) (node (node (lf 47832447000599) (lf 3408193) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691405331) (lf 116560447045686) (lf 3691405331) (lf 3691405331)) (lf 16040714439) (lf 132507057873069)) (node (node (lf 2214830101) (lf 3178861) (lf 2214830101) (lf 2214830101)) (node (lf 34638710399027) (lf 136354877866086) (lf 34638710399027) (lf 34638710399027)) (lf 52233044189259) (lf 132507192074449)) (node (node (lf 11476967587) (lf 14630469637) (lf 11476967587) (lf 11476967587)) (lf 140200551866543) (lf 69825498701911) (lf 14093884496544365527102)))) (node (node (node (node (lf 1335431) (lf 141303956250849) (lf 1335431) (lf 1335431)) (node (lf 1026915284114751620) (lf 1187975) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 6644342851) (lf 1144036915530023070)) (node (node (lf 663569) (lf 3309861) (lf 663569) (lf 663569)) (node (lf 12684992677) (lf 17046839422) (lf 12684992677) (lf 12684992677)) (lf 129207314800843) (lf 62129454243941)) (node (node (lf 18143619751945) (lf 3178833) (lf 18143619751945) (lf 18143619751945)) (node (lf 103366241058964) (lf 138550948364346) (lf 103366241058964) (lf 103366241058964)) (lf 6107619411) (lf 69826572574823)) (node (node (lf 4228128799) (lf 3252619) (lf 4228128799) (lf 4228128799)) (lf 8389107771) (lf 53332555817037) (lf 2040039))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (node (lf 127005338427555) (lf 14630838362) (lf 127005338427555) (lf 127005338427555)) (lf 14295802051) (lf 1153045214564942032)) (node (node (lf 10403094675) (lf 3178801) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 12080021544) (lf 12819243183) (lf 12819243183)) (lf 13758980293) (lf 136905372803301)) (node (node (lf 32437673631771) (lf 3391835) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825655861) (lf 1917014) (lf 3825655861) (lf 3825655861)) (lf 14765695172) (lf 132507192058031)) (node (node (lf 14966579351) (lf 3539325) (lf 14966579351) (lf 14966579351)) (lf 139100906021045) (lf 105181121531399715726917660) (lf 8523833435))) (node (node (node (lf 630829) (lf 3162383) (lf 630829) (lf 630829)) (node (lf 1400875) (lf 17046757502) (lf 1400875) (lf 1400875)) (lf 12027736550504854511622) (lf 59930430971941)) (node (node (lf 117110136283283) (lf 3424567) (lf 117110136283283) (lf 117110136283283)) (node (lf 7583703081) (lf 116560312827956) (lf 7583703081) (lf 7583703081)) (lf 7449731147) (lf 62129722662989)) (node (node (lf 120407194820755) (lf 3309923) (lf 120407194820755) (lf 120407194820755)) (node (lf 3825541145) (lf 131956428636256) (lf 3825541145) (lf 3825541145)) (lf 8120885333) (lf 62129856946225)) (node (node (lf 1008894837687255184) (lf 327685) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 4228309023) (lf 139103053717709) (lf 140754468831420))) (node (node (node (lf 647199) (lf 3490073) (lf 647199) (lf 647199)) (node (lf 3288703019) (lf 14630920282) (lf 3288703019) (lf 3288703019)) (lf 127557309087880) (lf 1892455)) (node (node (lf 47832447049751) (lf 3391811) (lf 47832447049751) (lf 47832447049751)) (node (lf 1482805) (lf 125356540198966) (lf 1482805) (lf 1482805)) (lf 62128917192783) (lf 139104127639757)) (node (node (lf 6241361941) (lf 3162479) (lf 6241361941) (lf 6241361941)) (node (lf 94905178124558541550600218) (lf 16644915320) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 104576584825608357357961290) (lf 141303419314385)) (node (node (lf 29139809902627) (lf 15301640197) (lf 29139809902627) (lf 29139809902627)) (lf 860289795624386718) (lf 69825364451415) (lf 141304358887647))))) (node (node (node (node (node (lf 155655) (lf 140203773386943) (lf 155655) (lf 155655)) (node (lf 55528357437477) (lf 1917061) (lf 55528357437477) (lf 55528357437477)) (lf 4228358193) (lf 69825364418591)) (node (node (lf 1695889) (lf 3293467) (lf 1695889) (lf 1695889)) (node (lf 7315267629) (lf 15435874321) (lf 7315267629) (lf 7315267629)) (lf 50033081278531) (lf 13208364209916567371846)) (node (node (lf 100615985504407) (lf 3227973) (lf 100615985504407) (lf 100615985504407)) (node (lf 11363464596172608782372) (lf 138550679928886) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 16174948559) (lf 139104396091597)) (node (node (lf 14832345243) (lf 3375473) (lf 14832345243) (lf 14832345243)) (node (lf 103916399583387) (lf 139654083887216) (lf 103916399583387) (lf 103916399583387)) (lf 122610379350219) (lf 9445818464107209818288))) (node (node (node (lf 873787397950718084) (lf 1157563659344281824) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56627600613411) (lf 12080021511) (lf 56627600613411) (lf 56627600613411)) (lf 97322144410151951708749891) (lf 6510338129)) (node (node (lf 1204243) (lf 3326247) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 116558433779736) (lf 3288719403) (lf 3288719403)) (lf 5167996997) (lf 66527500754985)) (node (node (lf 84122774184073) (lf 3424597) (lf 84122774184073) (lf 84122774184073)) (node (lf 11437260579666835947558) (lf 125358553464916) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 1744981) (lf 69826438291535)) (node (node (lf 4228112407) (lf 3473785) (lf 4228112407) (lf 4228112407)) (lf 68723570860061) (lf 51133398294557) (lf 139654621610166))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (node (lf 31338833174565) (lf 15435874311) (lf 31338833174565) (lf 31338833174565)) (lf 14295867589) (lf 1153045214430625952)) (node (node (lf 46732801122323) (lf 3227955) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819226791) (lf 14630469672) (lf 12819226791) (lf 12819226791)) (lf 15906513101) (lf 131407546245323)) (node (node (lf 50031738740763) (lf 3342685) (lf 50031738740763) (lf 50031738740763)) (node (lf 3825655833) (lf 123159932829786) (lf 3825655833) (lf 3825655833)) (lf 120960574849172) (lf 131407411994799)) (node (node (lf 2214846489) (lf 3473791) (lf 2214846489) (lf 2214846489)) (lf 851282596235411612) (lf 123709890977949) (lf 68726792364093))) (node (node (node (lf 1286277) (lf 3326223) (lf 1286277) (lf 1286277)) (node (lf 102815948431523) (lf 12080021521) (lf 102815948431523) (lf 102815948431523)) (lf 15637995717) (lf 13134568224772871192612)) (node (node (lf 6641530511650192507012) (lf 3391803) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 131953275011216) (lf 126455917625396) (lf 131953275011216) (lf 131953275011216)) (lf 14027448523) (lf 68726792429613)) (node (node (lf 981886983952629915) (lf 3539301) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 136901614297269) (lf 15705342052) (lf 136901614297269) (lf 136901614297269)) (lf 8120967253) (lf 13577312605488510795824)) (node (node (lf 6644080675) (lf 12214902838) (lf 6644080675) (lf 6644080675)) (lf 69823216705583) (lf 9298167940976811278492) (lf 69827243663455)))) (node (node (node (node (lf 548883) (lf 141304359002337) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 16644087928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1441185969645944864) (lf 123710025195679)) (node (node (lf 1433759) (lf 3211553) (lf 1433759) (lf 1433759)) (node (lf 11879686315) (lf 16107044881) (lf 11879686315) (lf 11879686315)) (lf 120410416455883) (lf 13208364209366475784230)) (node (node (lf 819742003801809030) (lf 3227975) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 11363464596172608667668) (lf 119859250413626) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 132506252353741) (lf 9298240007368016167116)) (node (node (lf 12684861589) (lf 3482023) (lf 12684861589) (lf 12684861589)) (lf 855787295844155546) (lf 122060556427466) (lf 1007699))) (node (node (node (lf 303109) (lf 3219847) (lf 303109) (lf 303109)) (node (lf 56628003266595) (lf 12482723847) (lf 56628003266595) (lf 56628003266595)) (lf 111063963566275) (lf 53332555735073)) (node (node (lf 5570207763) (lf 3457321) (lf 5570207763) (lf 5570207763)) (node (lf 3154468903) (lf 125354526933016) (lf 3154468903) (lf 3154468903)) (lf 6241787981) (lf 66528037642281)) (node (node (lf 101715631349897) (lf 3424599) (lf 101715631349897) (lf 101715631349897)) (node (lf 11437260579116744491030) (lf 136353669906516) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 46734814781461) (lf 13503584176538181550126)) (node (node (lf 10805829787) (lf 3219847) (lf 10805829787) (lf 10805829787)) (lf 8389107757) (lf 68725987057749) (lf 17249018041))) (node (node (node (lf 9739988966106397196292) (lf 3293449) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 57727649128485) (lf 16107044871) (lf 57727649128485) (lf 57727649128485)) (lf 8412670172895966150788) (lf 6913024067)) (node (node (lf 83417800140907063963435012) (lf 3391797) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1450033) (lf 1916968) (lf 1450033) (lf 1450033)) (lf 8707854109071898132676) (lf 130857723322570)) (node (node (lf 87421711769747) (lf 3342687) (lf 87421711769747) (lf 87421711769747)) (node (lf 66524279136281) (lf 131956025983066) (lf 66524279136281) (lf 66524279136281)) (lf 5839052823) (lf 9372026984762366017710)) (node (node (lf 6509830169) (lf 1105925) (lf 6509830169) (lf 6509830169)) (lf 1135011022027194524) (lf 139103053766861) (lf 14020088513050138345532))) (node (node (node (lf 918828892453732484) (lf 3195157) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129204361715875) (lf 12482723857) (lf 129204361715875) (lf 129204361715875)) (lf 15638077637) (lf 128108474179749)) (node (node (lf 1237015) (lf 3277117) (lf 1237015) (lf 1237015)) (node (lf 3557187603) (lf 138550545711156) (lf 3557187603) (lf 3557187603)) (lf 14966972619) (lf 132507057873125)) (node (node (lf 1946378261) (lf 3457383) (lf 1946378261) (lf 1946378261)) (node (lf 136351858475188) (lf 139653278580836) (lf 136351858475188) (lf 136351858475188)) (lf 1549291054145634328) (lf 132507192107217)) (node (node (lf 3422904355) (lf 14228168788) (lf 3422904355) (lf 3422904355)) (lf 105015911309487) (lf 53332690034775) (lf 1720444884831944766)))) (node (node (node (node (lf 1335429) (lf 141304224751857) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 17046741118) (lf 125906229436579) (lf 125906229436579)) (lf 4765294659) (lf 140202699612319)) (node (node (lf 139273) (lf 3178789) (lf 139273) (lf 139273)) (node (lf 11879686309) (lf 16912449553) (lf 11879686309) (lf 11879686309)) (lf 129207314784459) (lf 16040911015)) (node (node (lf 1677910037) (lf 3342667) (lf 1677910037) (lf 1677910037)) (node (lf 103366442524836) (lf 15704997946) (lf 103366442524836) (lf 103366442524836)) (lf 6107603027) (lf 9298226494919463764140)) (node (node (lf 1302559) (lf 3473779) (lf 1302559) (lf 1302559)) (lf 4094124085) (lf 122060489179290) (lf 679987))) (node (node (node (lf 1351813) (lf 3293443) (lf 1351813) (lf 1351813)) (node (lf 88859811084653856798556166) (lf 704519) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 55531042086981) (lf 141302345490641)) (node (node (lf 5570256915) (lf 3244331) (lf 5570256915) (lf 5570256915)) (node (lf 7449468967) (lf 136349643374616) (lf 7449468967) (lf 7449468967)) (lf 7315628109) (lf 136905372803303)) (node (node (lf 828750302635278472) (lf 3211609) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12819292327) (lf 15033172054) (lf 12819292327) (lf 12819292327)) (lf 51132995510293) (lf 132507192090799)) (node (node (lf 12819095707) (lf 3441021) (lf 12819095707) (lf 12819095707)) (lf 95509714816837451367415836) (lf 68725718556749) (lf 8523849851))) (node (node (node (lf 630801) (lf 3260685) (lf 630801) (lf 630801)) (node (lf 89464347826474012186542088) (lf 16912449543) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 56630687948871) (lf 59930430972003)) (node (node (lf 117108257235091) (lf 3522869) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288703017) (lf 17046683688) (lf 3288703017) (lf 3288703017)) (lf 6376005711) (lf 130857655943338)) (node (node (lf 120407060603027) (lf 3514795) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339638497305) (lf 125359358771296) (lf 31339638497305) (lf 31339638497305)) (lf 52232641372183) (lf 1974385)) (node (node (lf 725166411895472272) (lf 1187973) (lf 725166411895472272) (lf 725166411895472272)) (lf 4228341791) (lf 123709890928797) (lf 141304224522429))) (node (node (node (lf 385031) (lf 3211543) (lf 385031) (lf 385031)) (node (lf 1053937981860438178) (lf 704529) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 114362498449544) (lf 127558718357668)) (node (node (lf 30238650327059) (lf 3440961) (lf 30238650327059) (lf 30238650327059)) (node (lf 3959840803) (lf 12214517814) (lf 3959840803) (lf 3959840803)) (lf 16040845519) (lf 139104127639781)) (node (node (lf 4093911069) (lf 3195245) (lf 4093911069) (lf 4093911069)) (node (lf 34638576115739) (lf 138553901154406) (lf 34638576115739) (lf 34638576115739)) (lf 52233044189211) (lf 141303419347177)) (node (node (lf 11476983971) (lf 14630821978) (lf 11476983971) (lf 11476983971)) (lf 140200551866527) (lf 69825498701903) (lf 17249067247)))) (node (node (node (node (lf 1597575) (lf 1157564759124410608) (lf 1597575) (lf 1597575)) (node (lf 1026919682161262724) (lf 10200743943) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 5033746499) (lf 1843297)) (node (node (lf 1187977) (lf 3162407) (lf 1187977) (lf 1187977)) (node (lf 15906218149) (lf 10200875032) (lf 15906218149) (lf 15906218149)) (lf 129207314768067) (lf 66527500755045)) (node (node (lf 2214797333) (lf 3211601) (lf 2214797333) (lf 2214797333)) (node (lf 846777897163456660) (lf 139650460008506) (lf 846777897163456660) (lf 846777897163456660)) (lf 5839151171) (lf 62129856897103)) (node (node (lf 6375612447) (lf 3375481) (lf 6375612447) (lf 6375612447)) (lf 33539064504365) (lf 68725987057755) (lf 2039991))) (node (node (node (lf 188423) (lf 3449251) (lf 188423) (lf 188423)) (node (lf 819750800901554310) (lf 15033171975) (lf 819750800901554310) (lf 819750800901554310)) (lf 15369543875) (lf 1013431976714698912)) (node (node (lf 10403111059) (lf 3211569) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 12214255656) (lf 16040468655) (lf 16040468655)) (lf 14832738507) (lf 16175145189)) (node (node (lf 50029859676187) (lf 3440987) (lf 50029859676187) (lf 50029859676187)) (node (lf 31339772813353) (lf 16107044950) (lf 31339772813353) (lf 31339772813353)) (lf 120960574849172) (lf 140203907735759)) (node (node (lf 14966841503) (lf 3359103) (lf 14966841503) (lf 14966841503)) (lf 139100906021037) (lf 105181121531399715324264476) (lf 8523833403))) (node (node (node (lf 9887797121271134814212) (lf 3211535) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1342097980676988962) (lf 10200743953) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 13893165251) (lf 59930162274341)) (node (node (lf 99516339658901) (lf 3473719) (lf 99516339658901) (lf 99516339658901)) (node (lf 91882494582086001678942224) (lf 12080300084) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 6375989319) (lf 62129722662957)) (node (node (lf 120409073901723) (lf 3375461) (lf 120409073901723) (lf 120409073901723)) (node (lf 8120639529) (lf 136354475212896) (lf 8120639529) (lf 8120639529)) (lf 5839167513) (lf 62129856913457)) (node (node (lf 1335331) (lf 1089576) (lf 1335331) (lf 1335331)) (lf 8523341879) (lf 139103053717661) (lf 140754468700348))) (node (node (node (lf 647215) (lf 3162395) (lf 647215) (lf 647215)) (node (lf 3020251173) (lf 15033171985) (lf 3020251173) (lf 3020251173)) (lf 127557309071496) (lf 57731273482279)) (node (node (lf 84022336846697872777953286) (lf 3424579) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 33538930286643) (lf 126456051843126) (lf 33538930286643) (lf 33538930286643)) (lf 62128917192781) (lf 139104127639725)) (node (node (lf 6241624093) (lf 3211631) (lf 6241624093) (lf 6241624093)) (node (lf 94905178115550791936065562) (lf 16913350780) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 104576584825608357357961242) (lf 141303419314353)) (node (node (lf 55528088969251) (lf 15301910628) (lf 55528088969251) (lf 55528088969251)) (lf 1144019321196298414) (lf 52232909938719) (lf 141304358756543))))) (node (node (node (node (node (lf 286727) (lf 1153061708313116862) (lf 286727) (lf 286727)) (node (lf 55528894308389) (lf 16107044869) (lf 55528894308389) (lf 55528894308389)) (lf 4094107697) (lf 105784551419033653416149022)) (node (node (lf 1302663) (lf 3490079) (lf 1302663) (lf 1302663)) (node (lf 4094009381) (lf 15436226662) (lf 4094009381) (lf 4094009381)) (lf 1486230763086635074) (lf 13208364209916567371814)) (node (node (lf 100615985488019) (lf 3342661) (lf 100615985488019) (lf 100615985488019)) (node (lf 11363464596172608782356) (lf 139650191573046) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 132506252353743) (lf 139104396091565)) (node (node (lf 10805813397) (lf 3408241) (lf 10805813397) (lf 10805813397)) (node (lf 105015911211163) (lf 138555109113976) (lf 105015911211163) (lf 105015911211163)) (lf 122610379350171) (lf 9445818464106941382832))) (node (node (node (lf 1089541) (lf 3162371) (lf 1089541) (lf 1089541)) (node (lf 30239724216359) (lf 12080701492) (lf 30239724216359) (lf 30239724216359)) (lf 13356277955) (lf 6510338081)) (node (node (lf 1543675923) (lf 3375401) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 10201251864) (lf 3288719399) (lf 3288719399)) (lf 6241755211) (lf 66528037642341)) (node (node (lf 88520954912905) (lf 3490133) (lf 88520954912905) (lf 88520954912905)) (node (lf 11437260579666835947542) (lf 126458065109076) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 6241820755) (lf 69826438291503)) (node (node (lf 6375596055) (lf 3506553) (lf 6375596055) (lf 6375596055)) (lf 4094074925) (lf 68725718605901) (lf 2039929))) (node (node (node (lf 1368199) (lf 3178761) (lf 1368199) (lf 1368199)) (node (lf 31339370061863) (lf 15436144742) (lf 31339370061863) (lf 31339370061863)) (lf 15369609413) (lf 6913040483)) (node (node (lf 29139004497941) (lf 3277107) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452263) (lf 15033172008) (lf 16040452263) (lf 16040452263)) (lf 14832738501) (lf 131407546245291)) (node (node (lf 50031738707987) (lf 3162463) (lf 50031738707987) (lf 50031738707987)) (node (lf 8120639543) (lf 125358956118106) (lf 8120639543) (lf 8120639543)) (lf 5839151127) (lf 140203773485263)) (node (node (lf 6509830175) (lf 3506559) (lf 6509830175) (lf 6509830175)) (lf 1135011022429913260) (lf 121510733455565) (lf 1711436586065690716))) (node (node (node (lf 1417373) (lf 3391763) (lf 1417373) (lf 1417373)) (node (lf 129204227498147) (lf 12080783412) (lf 129204227498147) (lf 129204227498147)) (lf 13356277897) (lf 13134568226422339960868)) (node (node (lf 7822122132367603810436) (lf 3440955) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3691421747) (lf 15704948788) (lf 3691421747) (lf 3691421747)) (lf 14966989007) (lf 13429734148748914294828)) (node (node (lf 981886983818403986) (lf 3359079) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 136901614297241) (lf 131956697071716) (lf 136901614297241) (lf 136901614297241)) (lf 6510256153) (lf 13577312605488242360368)) (node (node (lf 2886000675) (lf 12482723845) (lf 2886000675) (lf 2886000675)) (lf 69823216705567) (lf 9298154428528259072156) (lf 69826438225983)))) (node (node (node (node (lf 548899) (lf 141304358969585) (lf 548899) (lf 548899)) (node (lf 88255274414894044026257412) (lf 16912449541) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1441185969377509408) (lf 140202833862863)) (node (node (lf 1695903) (lf 3244321) (lf 1695903) (lf 1695903)) (node (lf 11611234469) (lf 16107315312) (lf 11611234469) (lf 11611234469)) (lf 129206509478091) (lf 16040927463)) (node (node (lf 819742003734659206) (lf 3342663) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 103916265447573) (lf 123157785346106) (lf 103916265447573) (lf 103916265447573)) (lf 16175079633) (lf 9298240007368016167084)) (node (node (lf 14832345237) (lf 3359091) (lf 14832345237) (lf 14832345237)) (lf 103366643761306) (lf 122060556427418) (lf 1007667))) (node (node (node (lf 565253) (lf 3227907) (lf 565253) (lf 565253)) (node (lf 56628540137507) (lf 12483354682) (lf 56628540137507) (lf 56628540137507)) (lf 1613893) (lf 6510223393)) (node (node (lf 1812127763) (lf 3522857) (lf 1812127763) (lf 1812127763)) (node (lf 4228243499) (lf 126454038577176) (lf 4228243499) (lf 4228243499)) (lf 7315529805) (lf 132506789404901)) (node (node (lf 720660063086346376) (lf 3473751) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015777091735) (lf 138552693194836) (lf 105015777091735) (lf 105015777091735)) (lf 6241820741) (lf 132507192090855)) (node (node (lf 12819112095) (lf 3375485) (lf 12819112095) (lf 12819112095)) (lf 8389107741) (lf 53332555767837) (lf 16712016057))) (node (node (node (lf 684626317392527492) (lf 3178765) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 57728185999397) (lf 16107233392) (lf 57728185999397) (lf 57728185999397)) (lf 1630279) (lf 6913024035)) (node (node (lf 83418980732527781374738436) (lf 3424565) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719401) (lf 16107044904) (lf 3288719401) (lf 3288719401)) (lf 1695823) (lf 130857723322538)) (node (node (lf 102815008792731) (lf 3375457) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825639465) (lf 136354072559706) (lf 3825639465) (lf 3825639465)) (lf 52232641470535) (lf 8855513644349823500462)) (node (node (lf 87046200935750735069642768) (lf 1089543) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 1564735) (lf 139103053766813) (lf 14020088513050138345532))) (node (node (node (lf 253969) (lf 3227925) (lf 253969) (lf 253969)) (node (lf 129205167055019) (lf 12483436602) (lf 129205167055019) (lf 129205167055019)) (lf 14027366537) (lf 130307497435301)) (node (node (lf 30238247673875) (lf 3350935) (lf 30238247673875) (lf 30238247673875)) (node (lf 3959873587) (lf 139650057355316) (lf 3959873587) (lf 3959873587)) (lf 16040714443) (lf 139104396091627)) (node (node (lf 4093878299) (lf 3506535) (lf 4093878299) (lf 4093878299)) (node (lf 136351858475160) (lf 15705358438) (lf 136351858475160) (lf 136351858475160)) (lf 1549304248956256280) (lf 132507192107185)) (node (node (lf 6644129827) (lf 704517) (lf 6644129827) (lf 6644129827)) (lf 105015911309471) (lf 69825498701915) (lf 14093884496544365527102)))) (node (node (node (node (lf 1597573) (lf 141304224751841) (lf 1597573) (lf 1597573)) (node (lf 125906229502117) (lf 139271) (lf 125906229502117) (lf 125906229502117)) (lf 5033730115) (lf 1008928926708908190)) (node (node (lf 270353) (lf 3195173) (lf 270353) (lf 270353)) (node (lf 12685025453) (lf 16912621692) (lf 12685025453) (lf 12685025453)) (lf 120410416439491) (lf 1071984270166769830)) (node (node (lf 18143619768329) (lf 3391821) (lf 18143619768329) (lf 18143619768329)) (node (lf 103366442524820) (lf 131953878499386) (lf 103366442524820) (lf 103366442524820)) (lf 5704933443) (lf 9298240007367613317292)) (node (node (lf 2214846491) (lf 3506547) (lf 2214846491) (lf 2214846491)) (lf 4094124077) (lf 1810525) (lf 1666398938913718322))) (node (node (node (lf 1613957) (lf 3326211) (lf 1613957) (lf 1613957)) (node (lf 88859811120685952352403462) (lf 1106006) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 11953868503918561476612) (lf 141302345490593)) (node (node (lf 82814444134824463330082835) (lf 3260715) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449600047) (lf 138548666662936) (lf 7449600047) (lf 7449600047)) (lf 100344827939109294114947140) (lf 16175145191)) (node (node (lf 828750302635262088) (lf 3227993) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 855785096552431766) (lf 15301640278) (lf 855785096552431766) (lf 855785096552431766)) (lf 12544200348022960848916) (lf 140203907735783)) (node (node (lf 14966579355) (lf 3473789) (lf 14966579355) (lf 14966579355)) (lf 103916399665325) (lf 68725718556701) (lf 8389615707))) (node (node (node (lf 368669) (lf 3293453) (lf 368669) (lf 368669)) (node (lf 89464347826477860678582280) (lf 16912539772) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 12027664488512300269574) (lf 59930162520101)) (node (node (lf 99516339626131) (lf 3359031) (lf 99516339626131) (lf 99516339626131)) (node (lf 62125695672361) (lf 100067638165556) (lf 62125695672361) (lf 62125695672361)) (lf 7449747535) (lf 1941613)) (node (node (lf 120409073885339) (lf 3162467) (lf 120409073885339) (lf 120409073885339)) (node (lf 66524279119913) (lf 126458870415456) (lf 66524279119913) (lf 66524279119913)) (lf 12617996332616565440534) (lf 62129856946281)) (node (node (lf 1008894837821505680) (lf 10200743941) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 8523341883) (lf 139103322218701) (lf 139104127525053))) (node (node (node (lf 647175) (lf 3227927) (lf 647175) (lf 647175)) (node (lf 1053944579064430763) (lf 1187926) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1044949476048404616) (lf 129757741613220)) (node (node (lf 47830836371475) (lf 3522881) (lf 47830836371475) (lf 47830836371475)) (node (lf 3959840787) (lf 119858981978166) (lf 3959840787) (lf 3959840787)) (lf 8781650092566125297862) (lf 130307900350669)) (node (node (lf 6241394717) (lf 3309933) (lf 6241394717) (lf 6241394717)) (node (lf 94905178124558541550665770) (lf 139653412798566) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 51133398278171) (lf 132507057856721)) (node (node (lf 93469629776035) (lf 15033171973) (lf 93469629776035) (lf 93469629776035)) (lf 140200551833775) (lf 69825498701855) (lf 17249067231)))) (node (node (node (node (lf 1335443) (lf 1157564759124410592) (lf 1335443) (lf 1335443)) (node (lf 1026919682631049348) (lf 10201653272) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 5570617411) (lf 6510338141)) (node (node (lf 1319057) (lf 3211559) (lf 1319057) (lf 1319057)) (node (lf 15906349229) (lf 98966247473176) (lf 15906349229) (lf 15906349229)) (lf 981897982156300482) (lf 57731273498665)) (node (node (lf 3825410069) (lf 3244369) (lf 3825410069) (lf 3825410069)) (node (lf 1499191) (lf 14227783764) (lf 1499191) (lf 1499191)) (lf 5839151123) (lf 62129856897071)) (node (node (lf 2080595991) (lf 3408249) (lf 2080595991) (lf 2080595991)) (lf 33539064504349) (lf 53332555816989) (lf 2089191))) (node (node (node (lf 319495) (lf 3482023) (lf 319495) (lf 319495)) (node (lf 1035923583015338118) (lf 15033491552) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 117111747289283) (lf 1153045214564941984)) (node (node (lf 84672462880915) (lf 3260721) (lf 84672462880915) (lf 84672462880915)) (node (lf 11745452199) (lf 12482723880) (lf 11745452199) (lf 11745452199)) (lf 15906480331) (lf 16712016101)) (node (node (lf 32437539397651) (lf 3490139) (lf 32437539397651) (lf 32437539397651)) (node (lf 31339772813337) (lf 16643981398) (lf 31339772813337) (lf 31339772813337)) (lf 14765695124) (lf 140203907735727)) (node (node (lf 8191210140627843104918) (lf 3383707) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 139100906021021) (lf 123709890978005) (lf 8255135803))) (node (node (node (lf 1286289) (lf 3244303) (lf 1286289) (lf 1286289)) (node (lf 96218878664867) (lf 10201735192) (lf 96218878664867) (lf 96218878664867)) (lf 15503777987) (lf 13134568226422340206660)) (node (node (lf 117108525703317) (lf 3506487) (lf 117108525703317) (lf 117108525703317)) (node (lf 132503030849709) (lf 119858847760436) (lf 132503030849709) (lf 132503030849709)) (lf 7449731143) (lf 68727060930637)) (node (node (lf 120409073868947) (lf 3391845) (lf 120409073868947) (lf 120409073868947)) (node (lf 8120639513) (lf 138553498501216) (lf 8120639513) (lf 8120639513)) (lf 8120967255) (lf 62129856716849)) (node (node (lf 2617548835) (lf 12080021509) (lf 2617548835) (lf 2617548835)) (lf 8523341871) (lf 9298167940976811344076) (lf 139104060407996))) (node (node (node (lf 9961593105864873607174) (lf 3195163) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 7315234859) (lf 15033573472) (lf 7315234859) (lf 7315234859)) (lf 1663051) (lf 61029808365639)) (node (node (lf 84023517438318590189256710) (lf 3457347) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 33538661834789) (lf 15704965174) (lf 33538661834789) (lf 33538661834789)) (lf 12396644407632502292496) (lf 139104396091621)) (node (node (lf 10805813403) (lf 3285391) (lf 10805813403) (lf 10805813403)) (node (lf 94905178124557991190806554) (lf 17047568510) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 104576584825608357357895706) (lf 9445818464107210014928)) (node (node (lf 55528357404707) (lf 15435874309) (lf 55528357404707) (lf 55528357404707)) (lf 1144019321196298398) (lf 69825364451407) (lf 17114718431))))) (node (node (node (node (node (lf 548871) (lf 141304359002361) (lf 548871) (lf 548871)) (node (lf 55528894341157) (lf 16107217008) (lf 55528894341157) (lf 55528894341157)) (lf 1441185969646010416) (lf 123710025195727)) (node (node (lf 1433735) (lf 3522847) (lf 1433735) (lf 1433735)) (node (lf 7315234853) (lf 1916945) (lf 7315234853) (lf 7315234853)) (lf 1486237360290627659) (lf 13208337187768711561254)) (node (node (lf 711652314142883974) (lf 3162439) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11363446580124630417428) (lf 116560715481146) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 15101206733) (lf 139104127590605)) (node (node (lf 12684894365) (lf 3441009) (lf 12684894365) (lf 12684894365)) (node (lf 104466222637226) (lf 139654620758136) (lf 104466222637226) (lf 104466222637226)) (lf 121510733373595) (lf 9445818463007429755056))) (node (node (node (lf 73733) (lf 3187075) (lf 73733) (lf 73733)) (node (lf 56628003282983) (lf 12214255623) (lf 56628003282983) (lf 56628003282983)) (lf 13624713411) (lf 53332689952801)) (node (node (lf 1812111379) (lf 3408169) (lf 1812111379) (lf 1812111379)) (node (lf 4228259887) (lf 119856968712216) (lf 4228259887) (lf 4228259887)) (lf 7315497035) (lf 62129454227497)) (node (node (lf 101715631349909) (lf 3359063) (lf 101715631349909) (lf 101715631349909)) (node (lf 11437233557518980268054) (lf 15705210964) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 5704933397) (lf 13503521126143398363182)) (node (node (lf 6375858207) (lf 3539321) (lf 6375858207) (lf 6375858207)) (lf 4094074909) (lf 68725718605853) (lf 206716307046456))) (node (node (node (lf 1630343) (lf 3211529) (lf 1630343) (lf 1630343)) (node (lf 26940786663433) (lf 1916935) (lf 26940786663433) (lf 26940786663433)) (lf 15369674949) (lf 6778806339)) (node (node (lf 46732801155093) (lf 3309875) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040583343) (lf 15301640232) (lf 16040583343) (lf 16040583343)) (lf 15906480325) (lf 130307900137643)) (node (node (lf 10404224882845128286226) (lf 3277151) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 31339772715033) (lf 126458467762266) (lf 31339772715033) (lf 31339772715033)) (lf 6376054855) (lf 140203773485231)) (node (node (lf 2214830105) (lf 3539327) (lf 2214830105) (lf 2214830105)) (lf 1135011022429913244) (lf 139103053766869) (lf 1711436586065690684))) (node (node (node (lf 1679517) (lf 3522835) (lf 1679517) (lf 1679517)) (node (lf 129205167038635) (lf 12214255633) (lf 129205167038635) (lf 129205167038635)) (lf 15638077639) (lf 130307766132933)) (node (node (lf 7822230218758660702340) (lf 3506491) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3959857203) (lf 131953475846196) (lf 3959857203) (lf 3959857203)) (lf 16040730831) (lf 13429788193594314162220)) (node (node (lf 1286173) (lf 3408231) (lf 1286173) (lf 1286173)) (node (lf 136901614280857) (lf 136354743648356) (lf 136901614280857) (lf 136901614280857)) (lf 8120868889) (lf 13577312604388730732592)) (node (node (lf 3422871587) (lf 12483338298) (lf 3422871587) (lf 3422871587)) (lf 69823216672815) (lf 9298167940976408625308) (lf 1720444884832075870)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304358969569) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413499043) (lf 16912523388) (lf 99517413499043) (lf 99517413499043)) (lf 1441184869865881632) (lf 140202833862815)) (node (node (lf 1695919) (lf 3277089) (lf 1695919) (lf 1695919)) (node (lf 12684992683) (lf 16643981329) (lf 12684992683) (lf 12684992683)) (lf 120410282221763) (lf 15638257831)) (node (node (lf 1253401) (lf 3162443) (lf 1253401) (lf 1253401)) (node (lf 101716973625493) (lf 125356808634426) (lf 101716973625493) (lf 101716973625493)) (lf 8855446076609906966672) (lf 8855504637150434525356)) (node (node (lf 14832607389) (lf 3391859) (lf 14832607389) (lf 14832607389)) (lf 104466155389082) (lf 999920078253801626) (lf 811091))) (node (node (node (lf 1122437) (lf 3260675) (lf 1122437) (lf 1122437)) (node (lf 56628540203047) (lf 14227767303) (lf 56628540203047) (lf 56628540203047)) (lf 55530505150531) (lf 12986944728738600452128)) (node (node (lf 5570224147) (lf 3162411) (lf 5570224147) (lf 5570224147)) (node (lf 7449468971) (lf 15704719384) (lf 7449468971) (lf 7449468971)) (lf 6241755205) (lf 136904835916005)) (node (node (lf 828750302635278484) (lf 3490135) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12819308727) (lf 139652204838996) (lf 12819308727) (lf 12819308727)) (lf 6241820693) (lf 140203907735787)) (node (node (lf 14966595743) (lf 3391869) (lf 14966595743) (lf 14966595743)) (lf 68723570810925) (lf 68725987057741) (lf 141303956185273))) (node (node (node (lf 237585) (lf 3195149) (lf 237585) (lf 237585)) (node (lf 89462576903014139050622984) (lf 16643981319) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 56630151012419) (lf 13060754226330580041762)) (node (node (lf 86321931657363) (lf 3473717) (lf 86321931657363) (lf 86321931657363)) (node (lf 62125695688745) (lf 16643981352) (lf 62125695688745) (lf 62125695688745)) (lf 5436465227) (lf 1071986469458493610)) (node (node (lf 120407194837147) (lf 3408225) (lf 120407194837147) (lf 120407194837147)) (node (lf 3825639449) (lf 138553095848026) (lf 3825639449) (lf 3825639449)) (lf 52232641470487) (lf 9372026984762097385646)) (node (node (lf 123705863954585) (lf 1187845) (lf 123705863954585) (lf 123705863954585)) (lf 4228341815) (lf 123709890928845) (lf 1711436585126035516))) (node (node (node (lf 385041) (lf 3277077) (lf 385041) (lf 385041)) (node (lf 129205167022243) (lf 14227767313) (lf 129205167022243) (lf 129205167022243)) (lf 15637979273) (lf 129757943210180)) (node (node (lf 47830836387863) (lf 3375425) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691405347) (lf 102266795671606) (lf 3691405347) (lf 3691405347)) (lf 14966972615) (lf 132507057873101)) (node (node (lf 6241361947) (lf 3539303) (lf 6241361947) (lf 6241361947)) (node (lf 1531963) (lf 131956831289446) (lf 1531963) (lf 1531963)) (lf 1794139) (lf 141303419363561)) (node (node (lf 11208532131) (lf 1089622) (lf 11208532131) (lf 11208532131)) (lf 140200551866551) (lf 53332690001999) (lf 1720444884026638398)))) (node (node (node (node (lf 1204359) (lf 141304224686305) (lf 1204359) (lf 1204359)) (node (lf 810742502000967812) (lf 1105937) (lf 810742502000967812) (lf 810742502000967812)) (lf 5570601027) (lf 1144037465621381278)) (node (node (lf 401425) (lf 3227941) (lf 401425) (lf 401425)) (node (lf 15906250925) (lf 17046683665) (lf 15906250925) (lf 15906250925)) (lf 129206509461699) (lf 1908841)) (node (node (lf 2214797335) (lf 3457359) (lf 2214797335) (lf 2214797335)) (node (lf 101167217803412) (lf 136351925076026) (lf 101167217803412) (lf 101167217803412)) (lf 5704933395) (lf 1957999)) (node (node (lf 2214846487) (lf 3539315) (lf 2214846487) (lf 2214846487)) (lf 4094124061) (lf 53332555817045) (lf 2089209))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (node (lf 100617059360931) (lf 14630469639) (lf 100617059360931) (lf 100617059360931)) (lf 13758931139) (lf 141302345474209)) (node (node (lf 10134659219) (lf 3309867) (lf 10134659219) (lf 10134659219)) (node (lf 11879702699) (lf 139648178307096) (lf 11879702699) (lf 11879702699)) (lf 14027432139) (lf 16712016103)) (node (node (lf 1269787) (lf 3359067) (lf 1269787) (lf 1269787)) (node (lf 1515577) (lf 15435874390) (lf 1515577) (lf 1515577)) (lf 121510330671253) (lf 132507192058063)) (node (node (lf 12819095703) (lf 3506557) (lf 12819095703) (lf 12819095703)) (lf 103916399665309) (lf 105180088500219139439820828) (lf 8389615675))) (node (node (node (lf 630813) (lf 3326221) (lf 630813) (lf 630813)) (node (lf 89464347826477860678565896) (lf 17046683655) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 12027736546106338197510) (lf 55531981545509)) (node (node (lf 117108525670547) (lf 3408183) (lf 117108525670547) (lf 117108525670547)) (node (lf 7583703085) (lf 102266661453876) (lf 7583703085) (lf 7583703085)) (lf 5302214727) (lf 68727060930661)) (node (node (lf 102815008776339) (lf 3195235) (lf 102815008776339) (lf 102815008776339)) (node (lf 66524279119897) (lf 15705309280) (lf 66524279119897) (lf 66524279119897)) (lf 6510272597) (lf 62129856946257)) (node (node (lf 1008894837821472912) (lf 10201636888) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 4228309039) (lf 139103322218653) (lf 140754468831452))) (node (node (node (lf 385055) (lf 3277079) (lf 385055) (lf 385055)) (node (lf 1417261) (lf 14630469649) (lf 1417261) (lf 1417261)) (lf 127556637982856) (lf 1062977070777794724)) (node (node (lf 47832446984211) (lf 3547567) (lf 47832446984211) (lf 47832446984211)) (node (lf 92484965266054652776169490) (lf 123157516910646) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1712209) (lf 130307900350637)) (node (node (lf 4093878293) (lf 3342701) (lf 4093878293) (lf 4093878293)) (node (lf 94905178124558541550665754) (lf 16108044400) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 52232909905947) (lf 141303419347121)) (node (node (lf 1351717) (lf 15033475168) (lf 1351717) (lf 1351717)) (lf 140200551833759) (lf 52232909938767) (lf 17249067199)))) (node (node (node (node (lf 1597587) (lf 1157564759124345056) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 327687) (lf 1368103) (lf 1368103)) (lf 6644359235) (lf 53332690051153)) (node (node (lf 1450129) (lf 3227943) (lf 1450129) (lf 1450129)) (node (lf 8707709976289488486564) (lf 100065759117336) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1053955576194228418) (lf 66528037642343)) (node (node (lf 84626873552489231146975240) (lf 3342673) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 30239992635415) (lf 119860995244116) (lf 30239992635415) (lf 30239992635415)) (lf 6107586627) (lf 69826572574799)) (node (node (lf 4228112411) (lf 3424633) (lf 4228112411) (lf 4228112411)) (lf 68723570860085) (lf 51133398294605) (lf 2089143))) (node (node (node (lf 581639) (lf 3514795) (lf 581639) (lf 581639)) (node (lf 1035927981531652230) (lf 15301640199) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 125907840311491) (lf 9445746397716005126304)) (node (node (lf 1220629) (lf 3309873) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 14227767336) (lf 12819226795) (lf 12819226795)) (lf 14027432133) (lf 16712081641)) (node (node (lf 50031738724379) (lf 3195229) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524279136309) (lf 16912449622) (lf 66524279136309) (lf 66524279136309)) (lf 14295793812) (lf 140203773485287)) (node (node (lf 1318945) (lf 3408255) (lf 1318945) (lf 1318945)) (lf 139100905971885) (lf 123709890977997) (lf 2072701))) (node (node (node (lf 1417361) (lf 3260687) (lf 1417361) (lf 1417361)) (node (lf 102816082665643) (lf 327697) (lf 102816082665643) (lf 102816082665643)) (lf 15503843527) (lf 13134568226422340206628)) (node (node (lf 117110136316053) (lf 3522871) (lf 117110136316053) (lf 117110136316053)) (node (lf 97318457409680) (lf 123157382692916) (lf 97318457409680) (lf 97318457409680)) (lf 7449862223) (lf 68727060930605)) (node (node (lf 837756402579759250) (lf 3424613) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 66524279021593) (lf 139653010145376) (lf 66524279021593) (lf 66524279021593)) (lf 6510272537) (lf 13577312605488510992464)) (node (node (lf 2885984291) (lf 12080685108) (lf 2885984291) (lf 2885984291)) (lf 8523341855) (lf 8265136760400524181660) (lf 1153060608667254972))) (node (node (node (lf 1302673) (lf 3244315) (lf 1302673) (lf 1302673)) (node (lf 3288703013) (lf 15301640209) (lf 3288703013) (lf 3288703013)) (lf 43435877294147) (lf 61029808365607)) (node (node (lf 87421443301523) (lf 3178821) (lf 87421443301523) (lf 87421443301523)) (node (lf 33538661834773) (lf 131953610063926) (lf 33538661834773) (lf 33538661834773)) (lf 12396716465226540220432) (lf 132507057823949)) (node (node (lf 10537361557) (lf 3309935) (lf 10537361557) (lf 10537361557)) (node (lf 105016045559979) (lf 136355548954736) (lf 105016045559979) (lf 105016045559979)) (lf 104576584816600607743361050) (lf 9445818464107210014896)) (node (node (lf 55528894275619) (lf 15436128358) (lf 55528894275619) (lf 55528894275619)) (lf 1144019321196232862) (lf 69825364451359) (lf 17114718399))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fa4621c99b188326f44dd4c3f8dae27e261ecc1d133530ee4cf89a1130d30e64188148986f166c3e44c358c8a1982619c98b134530c641388af04b530be407881514221ecc506489f9332227a616c37511c3210c4704c2b805600a41834c29888e11ea613c6f30fb1309642e890b9332242a611c07d10b620ae41588b104b52f8e2ca8578916b2f8c4654831910220c445a825a984325f445a4c1f85ce0e7c1814c1d937a259260dc53d0a7e0c540c78c19898a01aa60bc6450cbd2fee25d8bfa982b0b944dd89c1108620ec46488ef11b20c1420481110649304e3398671098e1c040354c0d89e23032608c26f0da5303e0fb8318981b0b1c0484c0b897a0a4403541d983b22d5a604c4bd0b21301e1288965137a22925fdc4bd0fad2fd64ae8be3936226725eec0f901ee2ec25edc8db12d7262c4b541d997ba2d7c0ec8bfa97af07dc33a41d997ea2d745ed8bd704ce29f44fb81d90976176c03541d997ea2d745ee8b5f17ae2f6c363826d04de099c53e8a3d13ee1f743eb8be307060dfc1de802300d6123425c80910a821fd405b80d303b206f25eecbf516ba2f6c5eb826d04de099c53e8a3d13ee1ee45ee8b43093612642498023012201ac0ae85cd18052fd65ed8bd704da09bc1338a7d147a27dc3d987b516be2d0c24d84990926008c048806b17ea05741f98c05831e0e22601c389180306ec2c64bf597b62f5c136826f14fa28f44fb87b30f6a2d7c5a1849b17ea008c5ffc15d0b192ff641e896097df03c41924be984520c8a5edcbd704da099c53e8a3d13ee2fa45ed8b5f0f661ee45ae8b4302b605540488bbf00d61b2c2e584f30b152f6e5f48bd704da099c53e8a3d13ee2fbc5ae87b51686056c0aa8bf517b601ac2c58bf789921b2a5f7cbd717d22fbc136826f0f1229f451e89f717ee1f743ed879d0daa2efc37986ed100e2d540a8814d16a62d645ad8b93004602443cf8af7068a2e944ce883912ba1974216845b08552fde5fb8be897f31fcc3ec4bf797ae099c53e89f7030601ac2ec8bbf17de1f644038b8c97d329f45f78be90b262d0c3dc8b5f0f6a2d745fb89f717f22efc2ed8bfb8f2e2e325fcc6cb147a29f45f78be90b262d0c3dc8b5f17b60fcc1c44bf787121fdc3ed4be997de2f5c136826717d22d0c3dc8b5f17e720041c44be994fa28f44fb859117ea2d7c3d98b5d17d217340354bef97ae09b453e8a3d07062fbc5af8bf316ba1ed45a1859317eb184c308809097e72fbc5af8bd704ce29f44fb83bd07722f9c0358adf17ea2d643ce8b550f2e2fca5fac72f0d952fce5ad835107221e3434f87a713362674421883912ca232c181830517e61c5c3654bf38f1229f451e8a7b147627d4342868303ba1e7c3658b3315ee2f6c3f9845308a208bc0c987d700fa176442d8b211056030c414800e97e3085c33a4bcb801e081c5e54bef97ae0e0c1338a7d13ee1ecc3dc8b5d16860ef40358be98b9616425f0c5cb00d52f5e5eb838d147a29f45f08b5f17d22f6c36986cd17ae27dc5f38b5d0f6a2d0c24c809117db0fc41c74be997c22d7c5eb83f3071d2f9e1de8bbe97c729f44fb849b09222d0c3da8b5d077a0eec0354be197ae29f44fb87b316ba2f841c68bdd8f662d741de8bdc97c31b445df83bd07192f5e53e8a3d13ee2f840c08bd702b62f7c5ed8b5f0f662f745ae8bbf0da12f7e36686d3053a12f40354bd797c2060453e89f716862f7c3da8bd697c329f44fb8be102ba05445a183870f6a2f8c5ae8bbf0d992f96216853e97c329f451e89f717c2056c0aa838717c61b343698bbf09322d7404887b317c92f865f48b5b13ee28f43c6878916861ee43da8b5f16ba2f9c0118387079a2f8c1f786cd15ee1b5437686f3068a2d645a986a51746266c4ce8843107223544ae832317c2197a5f3cbed070e2f8c5f386d297db2d0c3dc8b5f07e60e1a5f4c9f7147a29f41c381b317c61b3436984bd17ce008c5f48155093201ac048829b17d70b0c0fa4be9968605843dc87b503062d7c5ae88070fb52f9e53e8a3d0936125c5a180910f722f961f88b5e97c706cc53e8a3d13ee0b1c048874509da2d7c36887b30f722d745a18155177d2f7e5a187b516ba1ee45af86d114fa28f44fb839103020eec1dc806b15be12442468bdf02ae008c36687170e5e1cfc5ac8b5517c61e5c5ad4be38f1a1e241a8869f0f4e266c4ce884310722594465868506062f8610f81f703e92f7e5a187b916be29f451e80910e8e1b325eeca7d13ee1ecc3dc8b5d16860eec249806a97b71d1c3a2809097b3216c427c05b1056213a5ebcbbf16b92f5641380c317a720940074bd189361b425e7c0c9179b003c5e5c05b104a26a44264bc986462f1e4cd8bc5937a23525e1c6a50cbd2f0642c89a912312efe37d86f900d52ef624c8bbb8c22162a5dcc3e10fd12ede36b8bb587521f1a5d9c45b092a10aa5d8c22d045e2ebe007807d105226ac42d4bad90b601f25d5c7c5175320ec4d94ba7884e1b2a5d2c69f0f4d2e8e35287a69743037c29f4b9f95c61a7c5734b9d868a0d6c55d4b9b964a1a7c5944b99971a2e5e2238538972b0d141a88ad497272e4c5b38b710d322dfa5c9cb9316c21a7c5b24b938d361a945b74b91966a15745a94b8d971a2e3c58e855d16412e3e2b1855916652e365958b3d0aae2d6a5c5c031017205fc0af807f00d5) (ReplayFast.packedGroup 6 0x1f9a6b4c0a101361a5c23d4d6797561e9a4a7cc5b129d3596172830297cb02fc5f24d6381b20c626b0c36b01be0db26afc1cb14b935761028c169ab708143304d598142027c3c287d10f01355e1c48a6c9aab09043b04d538daa19726a8c455184b309403e4d4f8d2e1af45408a610c8a353611486849a970f6c6678d498646351e4e088d9934223626a2c9c11a8726844b44d418de61b2a69fc3070a62198269ec6ed0ea134ee3dc8d39926e26ec2bc87e708fa1c5c3658a889a6f1bb45444d2384522982690c09d01360cdc1ae813314b920fe5388a751a4229c404d883f013a348c0998d3594ba156c53a4d3387221f22691c83f14ea29c4050809d0136020c50c805d13a6348c2ad8a5d025a03a400f8d330f32118423c4d338142026c0418a1900c2274c35e844b0d6e11842394d31840a0c2a691c3671a4534be11482d904a9349e226847291bb155c53e483f94e229d46908a710bd2349c53a8d2314ca027404d805d13a620fc080836501d204d241fc0eb14e229d428880a1013a026c03f8a1900c2274c534810d05ca007c05b8135066e298469788dd107e24bc2aa844d08f21af422584729a5f0c9c1148d2d8f322a12693c09d013601fc50c8d271a562a443cd810b06ce04d2695c55914e934a604e809b00fe2864083810d06c204d2693ca7500fe286405b810d0f363482692c9271335348e2ad8a5c9a4315645484d1f85b21d8268ec3910fb9346e5fa865e9a3317043ed4d17893e164a68ac3d518a9344e40487d89a2320243eb48f58812210642088f49a1f17c43f34d0d81e2342e176832497532ea44af4d098b2a1502683c51b104d34160788d03879e0c92680c6d50fb933fe1148686905326ac4144bd997b201f267ec28504fe103a67dc2e5064933e60e283d9081933de062830499eb0e4c2044cf386a233c6173839306052136426805a97572eac4cf4bd3879a0e1a413c82717a533be1d487c899db031c1824ceb80fa1c9c430894912fd1fb61ea87ec921f26a448743c7884e12e422543c5878e01941e24ce98fb61f642ed8c9099cf130c25f866e99cb2fec24e4ce3899201ac2eb871297c3131422548ab8b9a2f8241ec8ab107a33864d187a6998b037c09748d391a633143d34cdf8a6e11ea66ec7b9199d336e3c382bb0ef933662ac89e899430a6c0354c5993d215644f64c4b888e150a617c3e11945306e14c806a939f0f6c3f448cb9896232c5048ca113aa306c3cd87990f2e27844fe8a110f761ecc4f28a0d1402273c4ee8c5913b1273e4e7802506ce0ee43ed87d9062a06345df4c1b91961e34504802b005230bc4fa879b0f321e5c4f089ed13fa28443d983db0be228344098a050e321fbc4dd884311920c1c60d89dc99a71f14639cc411359232e4658c4b94121e6c4f0834113b1258638c8c4a919728244658c7313ba32844ea802b0052334c3cd879913c227f41728307119e20f44b087b10d2e30d435e89f899a70d944f089d90f321e5c4fe8a1118b308a41ed8c5898e31434396877c9197282463989dd13da232c4fa88151032203c5068a05142231c41ed8cd29997210c4dd8ca29197334c63989dd005600a417283071192232c42188391376229c4788cd7142227640158027101a281416c824f0642201c665840699af17c46674cd5988e0c2a667c3db0fd5320e4d0892a924f26f44934c73994227546398ccf0f2e2842639c3670f621e6c3cc89e113fa320c6394ccf999e334e3cd89e0999f27b42a483db0fd626ec4218c1b914a32844ea83670f3227f460d89e90aae27d440c8a0513b200ac01386a1199d306e4e7802501be306c18a8cd185320c5a667c2d904ad32f660e895a98e71a5c35e86b7197a31ca666cccd13f932f64fe8cbd13f1333661a89f899970ea45064cc987320dda64bc4d3192d331e29b8318998b21044d3494593522512431c94b106f01f441b886299870e7c1bb4cc185ca0c1a650cca113d932fe1dc87dc997b327c61a4cbb82ba0e3a65cc6ff00d522b642088ac996f1c8c3f348a9934222a265accaf0f9130d6016802b186932ce37e8cb1888e19ba648c703192132be5d488cc995b1c64655c6450d0532a63228686994f191438c86990d0932961f78388994717c43f54ca181e227842b0879b1411327e64988a6929b1f9c620894c993b0b0c0484c9b992a23c264cc53513d1325e26a87e698e700ac013869718e532564d888ca991332243f34c9393622572648c70500d521e64a98878988b2e9438c8c44991f32143d34c8d8b9e322e221853891ab23544de88ee907720ec4cf4c8998862e92643c8b910f726a443d4c85933e26844794c8384522762640c1bb080131fe3f584df0fd1216e03e814910b621f64d5887c98fb1b5c34c8c1698ef31dc4644c7b98861faa63cc71f0fcd31de42189bb0fd531d61dc838898e7094c4ec4c71805600a41d4830b1192232c4668843107220ec4dd88f113661fa420387590f8d31be282878298db268c635c96b0d0931a6224806a98cf0e643e44c65907a22aa631c43d0a713186384806a98bf1f2462ec99d18b726c44d74c59805600a417283070646315e5e288c898ab17b43f54c538a1a1902619cc331155314624d8592989f16f42c64c4d9082234a625c84313761fa2624c99d1362232c1834925907e2492490c9b11241311e5fe88ce988b)) (q (ReplayFast.packedGroup 6 0x348466f8d389a43028404f80810106356469e878699bf1a5c69149bb8142027c69b498994f217b43dc898907221e6c53483db199e27044dd89a1137a25a44778cdf0f621e6454287191a9d337e19b8cdf080d262653c85ed0f722a043ec86d513120f6c69c49898f322a1434c87190fd6270c4c589890ec2337e16c8a60925729d46908bf10ba229f453c8807153217b43dc8813151a1f4c050809d0136165428c8d3b138226fc4dd89a1136226f4495893911de15ec09b8d571a8211342aa80eb0abe2974099812d0f5e337a6a0c0a1013a026c23984790a6e298416c840d0f5e04d46af4d3b94f21ee466b8d398f3629a2690cbf10ba229f453c8807153217b43dc8813151a20e469083370142027404d84730a6e04d4530835914b93486540844d0f322a1434c8719195a35143f34bf1907229e43fe80a1013a017403085950bc619046908bf11521348653a809d1a420cdc04d856114ba04d406f835114c934863fe80a1013a017403085e30c8220e453c859517e234845484bf197e229d2690cd210d2e1ff4050809d00ba01842f1864114f22a543da88391502026c2ca8d6917561a6c29b8a8d150a11e4408844d153229d42fc85191a721f144d989a1125615542b080eb025a297269cc0a1013e1b546cf87809a431ff4050809d00ba01842f1864114f22a543da88391502165453a8bf115221e9c5d5899d151a26c440889af15321f1436a8d3a97e3146454a87b51502017c0308819101e2a3438a8a990dae17e43e289ad137a34e24cfcc6718ba1e9a421c7170fd120e63fe80a1013a01740308bf10bc619042f28a950b2a210c54c880f10722a445368d2118ce26cc4d0899f0f4e2fce1a88bf2908729e402e806117e217942ca8d411085363635e8c289a830e4453a85f9152a1ed43e489ad137a26ec3f38c290d621aec54287191519210e53a8a790bf21f8428c87fd0142027402e806117e2178c32085e5152a1ed42ca8d41138226fc4d089b1133e24e42bd813710861e6c5488d8d1851355e1e683d51aad35063f08a79152a1ed4040807f00be017404180610fd61f9c66783cd07aa1c5c5348a6d070e0e240b0801d003e09cc24e86cb0dd61e6c40d4bf19b4a2fc454686bb1ab12fc65f88a911a8217446d74d8798861e9a69dc5f90a32266c4de8d3a9a83361c54c8da514f20174030859514fa177c61486970d6235045424d8797e22a443fe80a1013a36ac6c34d418e32028404d87b90bda1f9c4e089bf134226c44b48939088e11cc22686830f1e15e4544847d1a812fc66d28bf1151136de4e187651b6b262c4c44db3902a1902691cd230d092fc6040805f13a6020c03086f30d9a1b2c24e8021084e09c43378bf1077236a63d487d89b4b02040418da51b522a443cb8db18f321d3a6d4cda50ffa028404e809b0102017404180611b521f4437986410e9a177c22386b108f536a66d48a851b5a36be6958a709b5b1ac46584bf397e629926d4cda50ffa028404e808100ba020c03086790e9e36a42ef8dab901619026d4c5d11b0d36963fe80a1013a017403086fd1b4a177c6d3c6bb1961369640b86409b470f543f44da18f220c8a5eec32517ba0c8a42ec85d00f934de38b8d370f05367e3968a8892a3254c4a848398fee20e26c8c01f02ba345a41cc797152220e44088d879b0e29f241cca890f3e20e41c48a910fe60e1c546879d150a1a7c6c8858714ea1b2c3e88a911b3a208a6c8c5950106020403f806100be017453c8161003a007c139849d0d961b543e88a950f6a2e746b348398fa62a541c885951b22203c4088a91151a1e7c3ce8a6914ea2a141a28ba5133a20e44d787c90f6a29e46cec5bd1b3715645384d918f2e29f46c4ca911b0f157453a4d85840a2982694c7890d0d1ff63fe8a910f2e361241fc6d50ce120363db839f0f911ff64068a8d107e1ff44d78839133a361c5328351174634a26c3ca751b0a36443fe89af107226746c38a95101a2a3441f859514f21ed45f98bab1a531e9c5408d218d2e30a25f9c34506ba34845348a5d0202037c69447fd9b0e2a546c28595010601fc030805d18ce29b46c487c50f921b541c88a891b361ff4365849d003e05845f94d9b8b06365e3fe86ca9b1336142ca8d87152a319c536880d151a20fc02f89d30f6a2a2453c86090b06161453e856914ba36243e783910752299406f853f06320e3422381f10431362602f89d30daa1b5c54084470da214fc33a826f01be085a406cd8514ea3624318880d14fa15745484c678f6e319a6c4cd851b121e7c5344c298142026c6144d8d8d2e1e9c1ad8a609b1316546c28d87152a028404f8d9b152236243c287831b2e1b544ce8839135e36343e2839107321ed45368a790b0a2fca6cdcd890142027c6ccc6bf0f09365e34b87a7069229826cac56114b9364e11483269b1b028404f8d8d0f9d36463048d8f8aba29f26c6c6d51b121e0a6c5c839135e1f126c4c72f1511361e41f808300fe171c2e886149b0b20fc041807f0c2e16f430c4d838e321f9a5d5cba30dae2eaa67fc64519fd360660e89ac9aff1e443424d7d8f9208146bdc9b9189a0c0a6bcc75f1aef26ec6bac9bd130535ce3a786ca908729a454c87b3010201fc2008ccf1376210c4d687c907220e646ab4d718142026c34b86a908f635be2238a809adb31cc3e44d6b98e6) (ReplayFast.packedGroup 6 0x24de4d5893e922326ac48848b1935622c244ac9ab112921ae4d5886a918726a446148679352219a457c9a9115d226e4d4889a90e326a443848f9934223e2442c9a1110924be4d8898e896b26c425a48879362221a05ac9b10169245e4d8893891c726c447148c7937a231a47bc9bd126d06a647b81a890af23dc42b48e991ee23a242fc95310bd24564a9893c91fb254c49744e193161382211c98b08451e564cb879491f726543ca48f993221e52463c98d0f2923164c987948c9f255c32748c392aa193a460c9590c9d138648b84e0896b245425a442391fa108a443c8f90845221647d842285ef231417b486791820bda432c8c305ed218646382f68353221c0d4485f910a06a205ac8650169215e43380b480fb218403e485390be01f202dc85700b52146428805a906b214c02d400f906a003a419c833001d20be417800e905b20b40074e4f8d3e39363518acc9ab31a646ac4c15867a305265ec64519792ec601e8bb097331e945cc4825805620926e4c6451b911fb63dd87ec985f1eec6174d5d8d3a357207ec03b01f90b6e04b82da839b02540e640cd805203325dcc7bb17710836015820c841300ac104420b8056082a07dc03b01f508ce01e8232846300f41184235807a08d222ac03f08a9116601f845888af00fc22b4435805a10d227ec09909f9012e013804a89ff026427f40cb8052032a725c7b3176939263d987e897c300d45f04461808e1182287c0a10a1d038e01880e281cf00c407340e580620392074c03101d10b7e04f82de85c3027c17042e3813e0b8a0e9c09d03a5075e04e81d6809b01040264c0d808e3032083c043020d042e021810a8213010c084423f808a08fa11dc04504750436021810c843b00cc10e41d5813a075211ec0450479112e01a844a843300cc10c421b8066086a10bc033042d369625c8da4878f00d41e348258c8a192c326800f041620944d488929c8f1e4417782090cbd39160e5834f0811390e0c785e71c8301a41e54e3f8932162a71ec4990da138ee6bb87e89c7312643654e3789e613943c24e358efe139c3c34e3389321d043654e3199462c72717c49909e938b62f88b1c9c570cf45f74e298d8e1642713c303119b26844664e258dea111433b4e238dea1b2c25c866e9c4306d41c44e1f8a322c7270ec6ef0de201aa70dcbbf0fb13866133838690b3216403e4e17852209ca70ac5b11c270ec43e44e11856a0acc1914e0f87d238362fa87ea818b03141d883049c1705e4182485580b6252442a4e098daa19d2703c59b163d37ae6f5875e9c0b1ecc3e34e038c8a2c8a414c829001d240e4cc8902920326ac4804e0189ee113423c4dff83e60e1a6fec7b50b361f126fdc28d070d37e6116864d0d092f065e0807c9bef09bc1c34df5885a19826f8c44d1be137ce58e8561154537c627b84729aeb1b5c6f649659aea25926f7c519163d37b63b08deb8f8e316c4c24de9888a19ba6f3c38f070e06045ef4cb98daa1d9a386c70119711c2e38580690e19241e4d489069bcb197c3328647086925a64d089690d09378e3538d1e9bc30bb41f083769bbf019c032870e9bbb171c3ed83fd8b1a162c14e818117f601aa1fdc3fd01160fea6edc3e91bb3180c3f54d3d8f1a1e4469e87e89baf2b145ac8b5f161a375616c83d5080d374e45a83029ba3176c2ec806a9b9f17542eb806a9b9b019c03483c29b9706ec1ff4dc98d361e9c61e86869b8f0c5c189818b01c937161cc8b129b870d046e0c2ed1b7f0f3c191498f931e1e5264ec045193936f601880350a7d36ee17382e515dd36ae1028dab1ab936e652880909b671e5c59e4daf8c8a2db242cc9a910b136ae62383029b4b109c24f4cbd8d0632f432e4d9f8062062c6484d89806200d42a04d6f92562a4453a88391ade367453e4d6f925636224bcc9a912f1237653a88dd1071349e2e08b8c9a4301f407d885f12fa21da4afc2e7060523762e388dd14e124ae41c892b0b8e29c453a88dd8b822372495c92b151a1e644af86bf1a41343e3d98d0e935f1ecc3e2492b8f322a146cf892a92bb0b643b3492b8f322a1454a895f1ade36345408a610c8a1b5c4958d27085a19744ae89b1130a347a495c799150a19144af8d6f0d06259c4d889af125535be34b8d209a4f028404d8d269a831a6432e492b8b2a2a544af892b1a821f1436b8d6e92572a543d9892a9a8335043e286d70d7a2a026a0c7c50daa1b5c6a0495f952a1ff4050809d00ba01842f3895f0c81367e38c892a92bf1e6454280a1013628640418595101e206454c8a8d0f66367c54086450dae1a646ac87c5089a26cc23989a1085a257c32e4d9f8d7a11ec23c843b08c1362e53a855714e1248e4d089229b0f1ecc6c54d819342257a69ecd3d1385357e1ed8d5e9ad30b642064d5f85ca33bc19c8d4e9ab7191434e8d5a9ab31ecc36b8cad1b021f126a7c9b311b20c9246fc8f711bd35063378a809a7b25ac3414d3b803e02ec68b4d398e2e1b3269bc9670dae362a695c78d0fd1348e1e6840c90731ff4050809d00ba018441c8a710bbe17946d98bf19a562a4241ccbf10ba229f441c8d889a43028404d8a19010611e423d843908c1337e62187e69313361c3f54839907224ae3cb8a9890732fc42e88a7d14f217b43dc87e1125620e45408989151a26ec3cc8a850c8a1f9c4e089a112d2))) (q (q (ReplayFast.packedGroup 6 0x101c4af82411e1909e62af827913e629e4650c4470d7a19cc3378e550e0e328213cc2e70a463b2c28c83d50726328c4e089bf138e233447c88e310820dd41bb81ed027e051435e87b1066e101c18282a304f23c0a787c2d9069a101a786c3231e171e6c5794f09938226fc4e388cd11c62104783c30506ee39142048169014e0654780c149019a3bfe436887e9de70f841924cb399963b6c5288cb31de32e1c5af8eed8aba2d02659ceb31d9632cc59e8ac106aa3a044e0883b0f4e1a5c35584471dda2cea659cef11d663b2c77989c1107632cc77f8f0099672d6c1aa87a7147a1a5c6598b589dff271c4208eff11c63254173852307aa0d341c98e45060a0ddc1ba895f080e04fc0a281df04023c161668f03819a30c44344ef19de22b12780c55d16993bfe4df8e809ddb1bf43374ccb9d663b2c6658ac715c22dac1738eed16ce3a044e089c7119a236442083d5069a0e4c4af840704820c8c77ec79b15f13bb65638ea5133631047404ccb9dda332a76dcb5d170a157459f4ccb9d663b2c76d8ccb14a13bee1f283e317b13bc62ae8ace9d4b0d547524ccb9de23acc7658ccb0aba2e1a665cc77159e3ae475283d51996266a778ceb31d963bc2776ceb31d963b6c7658eed16a22b0c63b8adc9df30334417886e9ddb1464776879915c619143cd8aed1d962b547798ef585da3b0a776c5191d960b9c77a8ad31dda24bc4df8ef29deb0b9c7658ef5143a232446386451def1e645ba4ef59d9631da779cecb1d013bc65af8c7715893bbe0a28bcc9ddb1914775c79915913ba643688509dcf02b42c04457807e0f8c3f384dd184a115a772ca790036005c00c893e9dc73b245914ee1918e232450e4edf85b226f276ec2e7125d3b6e5a08ac118ee2b6a76cc55716a53b5e5868ed5960e3b4e2ab8b089da33af40a34ecf95b23b3656f855715b53b2e3dd87bd16a13b265a98557166934861f18d2090eb21d442e4ec78aae2b02762ce771d8724bc4df4ec18aae2cc275fc645125d31ae1148c6a98ef0f5463b8a1c9d7b21f45d64ebb9222121275cc35b06a22ae250ec39314393ade3dd87b916153ad63dd8e789d673acc75a8b430bf22cca75ac5ed0be22cc2759cb5f168217ac5a84eb185da0c8a757c2610d9d3ab65ad859b16993aae27284ef08f13aa61e78399080d3a9e1378de69d4b1e9c5c886a91d472b14750c55d15813a7e27d84f917b10d2e1a58abb06be2a7a1a5c34b06922a6a74ec537084e164274dcb5f0b362d4274ccb6b1d2f1aa45694e9585820b140fa4e9384de38743664e919c3a1b2a747c08f09d61b4c4f382709d1b1edc5894e8b89de13ac2154e898372042a73fce7f16253a1e0e5862e9d0b13bc2304e838f6a2d2273cce791d030f543f54e7f9cee2bf273ec1b502bd39ee041807f0c2d39e66678aee9cbf397c5bb4e7787c21faa67fcb6b15a62dd467f8b049ceb13cc3a7808b0c2d39ce0198031062d39c604480850c2d39be3b787730d9539b63db87b3163539ae0dc81069cd3110c2394e67887211ca52acdab14a939960dc810c9cc71a9c3558b669cc3398455d8343153539861ac8341153d397e36b8b629cbb110424d85410d96279c2c886f51715396e5678b1715d229345b34e5996a615a45554e5796a6166c5a24e5395f228d456a4dab9b562ccc2b08aa8936339444d88e530f89395629f818d0a7128a63fe85c51451394e3e3839f15be166c56e4e518f6a1edc5854e4785161b326d5c55d0ad22a92656c98f0aba265a512c01d144929663db880d0f8a1b5c5704a5596b62cf42af8ab294a32b7c56d855d15d129361cf87b70dae28d465787c69493019c0af45518c8a08a449786870aa20c9a522c6cb13ce1c52520c675139707c44e54a3d8d561e9a51cca9d06ca2b5251ac205183d28c634c8ac8945b2be41b28aaa9453160c2e489e700d5289606c8a21862e0c5414c8218936326c458587b50f892876173834d143308141814a17879e0d042034a0f893610aa4f3c6cb05221b4a4e9c1cb06b2103a4e5c28d042d26f617683cf068208a419188d591aa101a4d8cb0d0b362c2a4d5c203182d26a61728e4693431a746d549998d3232b2011ca070045265e4f78998932b27ac4cb499393c626524c8ca0f1325263e4fb8990931b282c4c7498b942626324beca03131525ce4ef897c92b3275c4b9495793fe25624aac9fb12ad254e4ed89549293279c4a9493f93e6252249ec9d3127d23b64e8893c808300bc0204037939a00da048c02511d90136017804c8097024c01c804a8037006c04840198032024200bc0170121008e5268022933328d401149979462008a4caca290045264e52a8022932328f4011498f94a2008a4c6ca590045262e524802292fb28940114973943a008a4acca450045255e520802292ab28840114953945a008a4a4ca39004524fe50c8022927b285c0114087810e008a042c0850045011e0238022808b011401140418082008a01bc037004523b64e580228113022401140438086008a02dc8ed00b5003e476800e914723b4451407d929201f2419c949106522464a488909097252442548839292220a429c97d10a520d64be8834905f25f441748bd92fa22f2432c99910c920b64cc882c926b266449a48979332225a43ac99910e921b64cc886c90932664424464f9356193a49cc9ab12e5) (ReplayFast.packedGroup 6 0x3e8c63f8ecd938226fc4668c5b11c63ddc790880d06ee16cc766887b10993e8e173839f10a621644408fa3101a1f1c2d985b5109a30b6790827d185a23227d1c2e7136626b446688e11d9a0dda7cfc2e7073e16ac40689ad11c231041bb83750fd21fac65185f5158226cc2b7839f069a0abc4668f9e9f4303241844f9f92be3c84418cecd03f220c2766c2e71eee0c14061814888ff096c1bd427986de09e423f8a6515d63b346ee8ad89f3b10cc5ec4f9b8be22b6a7cccae70e322b8a784c7db0fb21c244554a798c92191c414447f84f20dbc23f8b5d14fa29e46ee8b2094f32d7c3dd8ac514f628ec2b7836f07aa0e4c1a68cf1129628744af8b5303ee3c243f489c7108229e46eb4f099e9219c43798b5692970d341c983d50f760b9c4648c9511c23104478837706ea1fa43f5840903420abc26f816910b220dc444894b039a156c302447f9e1211fc78d4f978a2a145c4144f958be2360a690c3e51a413e4e453825088ff3c2413c847f0f763e2a7c8c04b04a53e3e61386f30d7a1f5c3388299115511fe23f8f8a9f1b14445a04f8b8aae2d027c4c3cf16093e1e049809704ad3e0e1bb8f81826e16327bfc2a90566094275ec419125d11fe23f8cf090eb0c94708887501f933c62918b8c98430e443ed447f88fe0d3423f8c211d7a0dbc7c18f7f0be21f947c38cf111e63e043ed83910c4b18942044f819f021b5417385cd072626847c489ff19213e1e1b787170fb21f5c1c885cd12be0f0c64a829511e23e1c7c4c40705b22cea7c3c6bf0efd3dfe23f8ebd19e227047404ebd9d7a081474085f10bea3e047bf4f8380ba017c49583c30fb53e0659a86f316713dfe1b787d90fae17341e187d9052a0e443f285f1040a1c5c7c08c9511e2101c59a82d91efe2cea7c0c7d9052a0e4410081f9040a1c5c173856f1eee0c140618b351efe2cec16c8721080e23c4471837718720dd27bfc6b90efd3af675e83e51f053af62b78f7e984330846d189c119e323346784c219b4611fc7c085f30bea0f544e088cd1eee08142b78c21138e21041c98409080e025416c8ebd147e1bf45254c21938223347bb89bf11c608040fc82e70ade1f641c8830506ee0dd40618149110230844e38841080e0b3412d4f818fce271c4208f8107ca16a27c2cc3110993e0e4e388410b51280e4fd86f314053e062b7847f0fce3dfe4e089bf11c6271c4208f7e93ff1e644ff4f7f919a3ddc17383d50726101c4af830506ee0dd416682d303f2030c61c447f88fe3df62f88ac0917b2efc25ac2650d9911fe1ea87eb1ef6271c42089bf11c62704466839307aa287c4ec8a5f0ade257c2d484b508fd16a61c981c5081112d61cd82e704f60f541ba447f938223347bb89c7108226fc47182e707aa0e4c75e840706ee0dd44af830500f6029c0ef814910fe220444b882d117a20d4105843105b616a423f86d909f612d27bdc3391ef31e6c55d4f7785ce0e747aac0c906093af64e38841137e238c4e088cd05ce0f541c9837706ea0c1420380a702920a8c75e4f0984f20dbc78487bb15323d545c44f758036005c0224f73860a05ac1bb4f7190fa22c412d837b014e05227b7c8b117593dae3758f6a9edb1bdc33a4f6b8d5a19c27b4cca3167d3d9e36c84fb0ebd3d6617383d507263d62469c2050d52234c4af4f65831614f27b1cc931ec308143324f5f938223347aec305017e14f2784c2790ade3c245c48f5d0be22cfa7aecad1069a3a04783c9c7108226fc47189c1119a0b9c1ea83931e0d3c261b78f0915323d566ee8b2e9e133d5455f8e2d1e113d6e157885a9eb30c141bb84071c8a10240538169059a0334436885c87fb1f6c1fe87d69e130b9c2b783d507260d3478487ea9e03029c7804f5586de3d546ee4f5789d636927aac5c70fb61f5c14e836f00ba0f0a7a9cf4b06ed37762e387db0fae0a746c48ddd1ea2062c0358bfb0b2202e473e4f518b8e14f27a7c2291a953d36325864d175d3d2e47489c69e931abc35c8b550e322d627a3cc2716f93d163798b7c9e870d54790c2e71e4114ae183878f0a5619827a0c71917713cfe62b8a1c9e7b311c1834f3b8a2a145c4134f398a4220b24c4c3d506b6262279bc6e700b625da79aca8314862f62799c20517cb324c64a866117ca0c1a796cf2d0ce13cc628f892e9e5f089c1118bae9e5b07dc6794cdf99be1e9a795c3510f4d3ca6679824b080d3c9e339866f0536085a792cacf1e1e2dfa791c2d9080d3c861cd8f1f84020c0a789c25704aa077411a4ccb8de6332c6e887d699cb148428f8143175d332e38487d905320a3c33a86cd0da211042768ce484f3332c13c8f131e3b2cb45ae8f1b8aae2cfa789cf1317193c665af8f1796823c562ab8b2e9e273c4c35e8ca116713c4e35e8ca11e232c9c659c55716ad328637987d70fb219bc262818f0bbd09e66658eb31d9632cc13c8aeb15a22e243cc879b16e632845814f0d9082271a650ce7707c20cec1148f0c84f309e45098a99194128e65be86f30ce21f5c3ec82991ba109e67598ecb06de09e455c8adf15b6157c54e86bd0f321ec4571833706ca28e41148e7907aa3c366a38eb084f33acc765836f04f22b141ea8393069a1fac4e089c7119a21044af8dd703ee29e637e89f38d7219c213cc2e71d663b2c13c8ac11d0227044e388cd11b221041ea8393069a)) (q (ReplayFast.packedGroup 6 0x1eec7405013827e15ea252c57b094a1602800c7bb20023a02808c1b50b21403e429888ea01b05fc05c80e2a00317c48008b3ca0170b9c1c98e4506ee402647188f0a00f08145b450018be22e348008b3ea00b1a8c11487a7178e3ac2800c5f1158217a43dd835520061e9c35583d51d660b9c1b785c7200236242c6858b0a7214f44648137097205fc470837717160e4402f87dd19222cea801c5e905ce0dbc4ce8c951d6640062e38d890a7214f42c6858b017e05fc05c815f084e12e4182808d00fe0e4424f8bbf0fb9382e1738e0a9f6f3edc1bd4f5b85ce0c141bb8375018606847ad4fff8de61f72705c39d1c153ff6259884e9fef07e41834ff58de619d267bc2e7073a33da7f1c37b19930964366433d800a096a13cc36f04f239b419e8aed15be332456e859b1fc63fdc4df4fe395be345456e4cc9867a09e41b78e6d15da2b7c55c856f1fc63fd44e089bf11b2350c62d88e31fee1e6c56a82ed07c23fec6648ada9ff70e843e3827d06e933261f082ed0b6216bc5318a2313ba213c426887b115e33243d887990d2e2b8c114832b01f23f6c1be854b1ff61c943444cc985da0cdc1928fdb19913fee5d6825b0e4637e27fcc3e507c62eb27fbcc5b18cd3fd619e827906de39b45768adf1f363a027f9c6e313553bce1768ef29fd70f547764fe3867a29427eec6a304522f265e487a69ddb0e64766c1cb08113a6e5328017003600644b9433d84f20cf47f18ad31fba2b4c1cf8e9b101a26b4470836f1cda0b9c7768b5106ee04fc0a28ecd165e23dc4d9883b11b223344af8f21060a28d40fb81f916d63fac5c38eb31fe61e6c582811306493fce54b8a5714220334434886f1682209c41a85191fdf12042bc4feb8f4e1a5c7f44eed96be3bb45c3879b1f113f8e19e836f04f239b47f5834d1fc5381e2d58e069fc70cf413c836f1cda3f8c7f5cac515860f547f04fe3867a0b9c13c839f06de39b47f18b4307aa3fac4648c4d11c231044dc83770fd615cc4064feb87aa3fac1cf836f1cda257c7908a3503ee07e45a98ff313632d0c53d89f514760b9c1cf836f1cda26c440686d50966169c4288eb316661fac28c89c1137e23e447183770ce20514357882d0c962d527f5cb4305ce0e7c1b78e6d171a3fcc4068fef119223847f54ff3935a31047f8ceb30fd53fbe1cf82e7060a02fc7f6cfd510193fae62083770ae61faa7f4c4470ce53f9e4718fd29fc70cf41b782791cda0f547f18fe11ebe26b46208ca316613f965a6855d16613f8e173839f07aa3f844f88a3714ee2c7c2d5880d135a238462083750fd21fac63f82af0bea3e8a7f0c59b0bda20347efcc730fd533c6592871916512856242891300b62854007433d867a2b4c6788fdd86760d54582879b170d3f6e0ce80ad02913f562ca853c99e333c419e8ad305ce09e41cf8fd5136623341828a3516d602fc7d98b2e9b2703ac6c94fd5965e2b4c7e58b87073e20347ea88cf17fa16545978539085a2e5c3cc8b6b1ab62dd27ecc6450d3a19827eac5951fa93f5e0cf8f849f972cbc173839f11a62dac7e5839f11a62dac7de8b2e9fab0b9c7ae4fd3814e0dec7dfc2ad04b50cf6678856f06de09e4736833d158a0f541a6885b94f627d451d82e7073e3efc5ad8fcf136626b446688e118820c141bb87e90fd631fc0b580a70d66068442d4fd190fa05227e7c2e7073e20343e384b3185a3f340b7817906ee0c1446688e49f9b16dc41a89409f7f2c84173839f11a62d4c7df8fcb936623347e4c3051f8f02fc7d94fbf96420e7c4698b531f7b203474ec595172d0cf6678856f05ce09e41cf836f1cda0f547de8abf1f7e3df43f589c1137e233462d88e3101a0ddc1ba8595026e09647508acf1d3a2a6c19e8f789d3b14f429c87990f363a7405f80d30b1a16444a98fc706113f0600c89529f7f276452f82e7073e3dcc7df87eb138226fc4668c5b11c6257c182880d06ee0dd413d81df014e16bc42a8835116e22047e081489f7f3dcc50f8a5f05ce0e7c2fa85f31f7e26cc4d688cd11c23104182837706ea1fa40538f5a9f7b0dbc736834d1f793f1e27581f70c2e07d4045823e9f8b029c0664fc3803226327decfbd0ade0b9c1cf8f731f863d7e173839f101a16547df8f5f0fd53dce173839f1ee53f0e4d989ad119a2384620895f1e420c141bb83750fd21fac0fc80a7055e17d461c4fc180ee096a7dfc61d10193ef61a68fbc9ee738544d989ad119a23847b94fbd8ade38c67838e30985b0b9c6164ee99dd203327ddc1df04f6096a7d7c201061139765958a9114162d9c7d78e5d01ba034c29c86cd131a1124132806a9f7317c459e4fb783f2096a7dac55d14e53ece223853e9f633dc45d64faf8a7a2caa7d6c10f14a93eae4af8f211f3f07e45e64f8b888214e27c2c2e71e420c1441a80a711020522678ccf11d9b3e2c5af4cf185ce09e41cf836f1cda0f547cf89f514f633c403b8b330a22180c7c287ea99e333c4562856f1f560d3453d89f505ce0e7c3598ecd0fd11ace173839f0e421c941578b5916aa0dd435988e511d223344dc895f146a1f1c0fb883f16a53eae562856f1f553e164e089bf11f2316c471880d0f8e0dd42d985b503da09f47c24fab947627d453d834d1f493ea617389b3135a233447c88e106ee0dd40f6825b00aa08040a48fa781860c227d2c2e7073e) (ReplayFast.packedGroup 6 0x1a9c36c8766a0530d640e5840ca04f08a475850258c9a088c34250238e2e1c645728ae31fd31bcc3588f590d993bde480884f04063792766c62d14a13a86806854093630f54766462d8b522b4c316834d1361253e4a7862e93632b4c4d88b871d422dac1028a35119e31345fe89b9101a2d7c2d58b2f0b2a14e42168fd91ded3a865af8ea1189a26e440685950b562e5c5974f1784b60dd2750cb5f1e2e2b4c4d88b87183e07dc7504fcb909e07141668bac9d431af47f449b196be0d542b18fca8c5b16a413c8b8913622d7c569881317060b641a68393152e28447508b6b040a287435388cf192a36d463288f104ae274c20781c90c5a1d9c02586d90db6212442850218b8e14e2750cf1715a6204c5c182d90726408464a88f11d414086569834d07263ede1738fc89d43285c6ebc79b160926c62d48ef0929702fc2a0485b854e0952359c5c7172d16a617382790f763a842d48a3b13ea29ec5628dd716ba0e7c81083d5069a216c59089b10fd631fc3f486b31f6e252c4d989ad1372233447088411eee0ddc20481a1201f403c0e6494b8f7629ec1a6839f147620343e385a10daa252c50e8c1f16a607dc4f949b1869a0e7c17389c1137e271c4668c5b11c621047bb880d06ee10242d085b3032a3e1242dc34d07aa1eec291885b0a460d341ea8a7b13ea1eec3f58c77138226fc5a988cd18b6307c7908fcf03ee07e42b789b0a04316a413c8ea11bae207a7dbc39f05ce0d4c7db88c9189a23844dc8377101a06842d08fa2a037220445b8ff103ee0c240618529029223e403b900b83da096a42dc85b0ade3aca801c8cd06093e9e1028fa714f13f862d985b51df614bc1cd4f0190aa22dc1cf82e71e013b1e1cf87bb1192313462089b90fce20343e3871f0b6616d436f8efa9c631b743af4dd7958a29ec51d87bb05ce0dbc40983d507260d346eb88f311e223bc46688e318823c844af837706ea1fac45ecc7f0fd207e40d082af184516a67188ec71c6216a475087bb07aa3f8479685230f7622f27d4c4b90b213bb662d88d69c6316a41cf87bb05ce3bb41ea8fe11c6216ac40689ad11c231041bb87eb194631fc3f481a11f5138c63dd8fe1069a38c27d4ca3314e60b9c4d688e106ea0abc1bb89b3119a3ebc03e8853175a22dc4408fa90a2e3e5c0a481f91f413fc635e86709faf32bc4064fb786a633b27b9c5ab16393d7e65783049e03307c7eb8fb69ddb16a41cf87bb05ce148c7f885ed0bea0f54776834d1ee63d7c4d989ad119a23841828f0106ed3bb63dd83531ebe0d4c4dc88411dd93fc629187bb07aa3f8480187ea9f630b5436f87609f5f00a401583089ef3320c2aa44578f761fac1f28e7708ae34842aa4f69972e28fa78dc2590e2e1c8412d88b710aa1b345434f0781323a7a782c9750dc93c0e3cc879b15f5345605f8fd48b5316a468a8ec79d8e2afa68ac5a91efa148c2d48ea107aa1eec3f589c1137e271c46688411c8a34545618f7905ce1eec1c983d511c60ddc0a2813f06ea0ce46a5895f060a0aac0f2827b1e0534563dd85230ade22f67bd8f068b533a8413c88bd0b522e2e78d8b2c9063144459f45a98f760b9c40985a910620f541c9834d05b2101c47988f111de23344718c41060a257c79083770fd61fa463f816b03f206842f68721146e29dc7d848318f760b9c5948b4b1a2a17b4289859707aa0e4c4df8c7711c6245c5b283750af209645bb847d0de61b422d4c56f171627044df89c711c621047f888cd0f760b9c59483d507260d342d4840712be0ddc1ba8f21059a20c25c5c56f0f760b9c5c58e810bea0f541c9834d05b21fa4203872111e623c446688e31e420c144af837706ea029c0b581f918712e2e3dd83d519462cea45ec7bb05ce148c45e8b8b169e17b41ea8393069a1fac4e089bf138e2334471884112be0c14790837506ee391420381f9027e05147824b8b8a462e2c7b489c1137e271c46688411f5d3fc61ea8f0f87263c3a7d7c8e30f760b9c1ea8393069a1024203830512be0ddc1ba8f2103920b34053901a9ed31eec1ea8ff09a2b1eec68a8b4a971709e47508b8b138e21047224b8b86a6204c1ea87bb05ce1fac3f48c7f0bda17d451b8a7716960e4c722900b0e4223cc42988cd110233dc18280c1029122f6291856f07aa22f480187bb1ed122f61ea856f0a461eec45e90030fd122f62b785230f760dbc38b90030b8e36243f585e90b16163429e85390972109c80680dd01a62e2c0af805f011a021445e8da487370b9c1cd8faea03f13a424f5011a022162a80ec4470d764006375866e9d433a8413c87bf10393cb66518ac09d4b31744064ea19d4a2704466883b1d422d745628b5b06aa1e9c34b86a90d562d4c5ac86fd1e593eb633a89cb0da13d664e586709d432e3475290011d422b3c5a68fad069a1eec5478a4f0a46271c42089bf11c6270446682e71e420f541c985a91eb20ddc1ba895f060a01ec09f8145203707e478150198a322cf2809c6ad0dfa19c2270c59d2025120e427884d175a209c38f848309c139161ea83931c893a867508ea5138220ec4e38841119a0d543d3835507aa3ca61c98f28a0033a9480085230ade2b3c801c7bb069a3c1a800cea10ade148c3dd83551e0d3a965c6900116b63a047598b5d158a171c1aa8b9920063a9280bd00d0a7940561c88d009d03)))) (q (q (q (ReplayFast.packedGroup 6 0x1f9c38f885d126a15b2241c5a50b4e3bea240c35520c602fc18482051e522d9a062c39f0f760b9c6928305018a12043f589c1137e20ec62d8a3d101a14bc59544819fc23dc428c8483090227044df883b18b628f440685a11655120e5478a6f147a168475244818f761f9c38f8c1f03f23c84173839f060a30ac5268ff9090628f45958f770186168477d8829101a12047bdc9ad11ee15e2241c7bb0fce1c7c7fc88b10e320f8c1f282e7073e0c14615899d1346316c497880d0f8e193c20f8e0b0b4a1d5c7f384829ee30f8c79082e718561eec7b889c1137e20ec62d88e3147a20345478b2b0b6a16cc7804f7187c60f841f28fe10f761f9c7b887191ef53f865278fbd8ab228ba7bdcc1f03f23c845478fbd147a08d44ce8f7b11393dc63dd87e70e3e0f8c1f28c1f03f23c84173839f060a30ac7fc8f7b133a28f45958f771fc23dc44068fe391d226e27bdc2e7073e0c1462d88e3101a382c7b84d25873e1eec17388c9189a238462089b9134e1fac3f3880d0f8e40cc51e87170e3e2de436a86dd1412293c5478efb02de3f8a062c39f0f760b9c18280bf20c603143f589bf11cf316c7f640c585ce0e7c18280bf06de03144e089bf1076316c51e880d1cb6165462540c587c60f8460f81f91e420b9c1cf83050a4629343dd87e70e321c7c0628f7b0a32239c44e82351f7a3fe401f803b149e15546928a3c9f7b024c04b8a8f0d5628f4619825491cf21ac458825b1f6e0dec47288e711f2245432784210b013ede0a2813f01993dee60f81f91e420b9c1cf8305169a3dec51e8e0b1d4903163dd87e70e3e0f8c1f28c1f03f23c84173839f060a30ac06280c11ef614647db89b3135a20ec47b8a3d149e2a3c42e8efb105a16947f74fb785ce031438f8719073e3c846158a4d0f7620343e385a50daa3edc51f8a7f1df53ede79083e307ca0b9c6158dad1e693dee1f183e50f762d3451b8a77147a3fe44ce88e31ee125865bf8b3b20aa0d541cf88d316ca258462689b91f7925861aa839f11a63edc5b2462d84f218b44b08ad11ef617a440a836f20ce2b0c836c5f9158133b61a78cec9ef73dec5608acd07260f543dd82e70fd626fc471837706ea271c42089c1119a287c30d830512be102420380bf02d6029c0ef827b032a0b448268abf0a22031c47c81cd104a1e6c4448abb113608cc6a5504d8ba214f2822c511157d258631687bb05ce09e4826896114a62a4c5c083d507260d348224961a0da20542f4836f20ce0d344b09043992a23c47b7c3d5208525864b085ff0bfa3c843dd82e70f320f541c9904312be23c447781f911c631041ba8f250fd21c6412d8a4315063dba4b0c7bb07aa410c3cc88ef12c22d1a836c8150bd20dbc8338b4b20d717e459d50698c9624ba833c5c10c7a1f5c3ed818720cb0a741e150638b7a14f2431c8630c0941862fc8b38a09b18b4826904b869a412a826c7bb07aa0e4c1a687eb1382271c46688d91082257c20382411d623fa63cd8afe91231f9c38c8b6c8c5b1eec13c861b0c5a2b4452f8a1f159e2b3475c83d511221fac79287e918fe1c5c38c8acb159241347f48ac6a09b0e4c1738ba3133a32544718cf306ea0ddc0ff8207209922461c982e7138226fc4e388cd1076238c4208cf3060a2e8c1ba83770812077c13d816b032a046c10581cd1122226282fc91909f941168229042a0bb2ff44625049807200f451f9047840a094a81fc099012e1d92792c7bb07c61c843f44c618e0e3182766cf87040a29fa3fed05d013a02843fe86428c5b09e41a68ecd170218b41ea90469d9b0d34766903f20920f547924ecd869a3b348258b7e9d9b0d34825834d0f760f544c487eb1382271c4668ecca0bb02740508640a0b717443ed505990b2415e422804aa0ab1564594503989fa016c48f4fa180f613f481c439d85ce0e747d04bd597aa2132829c4330db23d82828cb29209f156459d504d8342308a825c7bb07aa410c78687ea9e4b313464a89a711e23c92824d03f07aa1eec82487e91382271c41d88411e4b28f47925049a07e0f5438b8719208e28f45bc8b71143a3fa45b35047934e2104821504591e623c447788cd11c63104790895f117b0ddc45e8374a0870e4c7915041943a2d1281fcb7f06aa0e4c81dc8d316ca2cec2fc855916963ca45944f9b8ac22cea766c8411d993ca62de8b969e4b0e4c7924ecd9e522dfa316cb8517020d5451e42798c5a2bb456f82791d9a3e6c1ea87bb15be2ae481d87ea8c5318a4204503d86b23faa81dc9bf18b6319c2d58ad90b5e16543dd83990f8e40d44e388411382350c6c083d514c627745cb8ae10a721b8c216884f20761e64571869d0c8a3f6434282410486101a81dc3d514c6288c3cc8ae30e461c947ec8bad038a1024124840aa0731c84167902aa06f40cc81a884d0b5e1b743e250358b620e8c3e45033874240c636f87c69aab329c36b8d55182d40be15482b304a93a7e14387c684f318b45768adf04f22bac766881315ce3e6c74f502b9b6e1fa274fcab915be40ac74f502d8b2a3472815c34120471e6c56a4e9f87aa1eec3f589c710822ae416c840d038a101c1ca83972052270c6da89c11152408c16c8a6314462774816876509f63a7c427884700960954113902aa05b1a84815c79915c5408e5318a2313ba2ae4390871f20462eb47838ae1109e) (ReplayFast.packedGroup 6 0x1ecc38c8d550fce136c01f87e91ede069c34c86450dae40fc3af8859106e24644868f850cba2ff44da87c50956187c27e4f8589b6104c25484550be213f26aac7190d3219143d986d7138226fc4e18d811a86316c6da8c170cba30d46538d550f8a1f1c81f828503ba12bc0bd88551132392c1044f71909e3d627b7c7190d321b5c15882a7194e25943b04f5989b63c860d38bac9e370c9415883269e270304175830498d314f429f818f18d13c1635487a69e03006400d80429dd717f465b48d386aa234a763c56116693a9635187a69cbb3f6472dc42d0a7138ee3768b789a4b17e459a4d218a1a190a616c8170fad308e289857a92c317e459f48c3933a1e9a357c8170fb518b62e885bd169d07b613c862d018a2b341ea81ec88ff3eec1ba41ed943e297c1cf87bb05ce07b423f8acf12c21fac79287e918fe1c5c38c8acb15921abc4d989ad119a23841ba88c306ed1abe1cf87bb0f8e1b5436b8ac70d9a1abc7ac496193b2297c1cf82e7138226fc4668c5b11c620343e3903306ea0ddc2d085b30b6a1b5436b883510aa406c56348c383422eb443e88b11f760c241ce80c320da0522240c8b5060911fe19e81ed943e276452f87bb0c36120456781ed08fe26fc3f487191dd507b64ec8a5f073e1eec17387eb138226fc4668c5b11c620343e3903306ea0ddc0b786dd0dae3f3441a88550aea21bc44c88f903da082c60f8309023a3eda240cabf13b2297c1cf87bb05ce186c4b087eb0bd212044d688e106ee04dc56085f9189e2b0a240ca1f13b2297c1cf87bb0f8e230c36b8481158525861cf82e7138226fc4668c5b11c620343e3903306ea0ddc36e86d702de20d442a8fcd10de22642ba88f903da082c181830906ae3eda49ac6a5158d12067948ac683c7078c1054353957e0cf62ac8ac0818b18b413c80c506a612041ea834d067920fe7d38bac88ff0e7c3dd82e718b6238c40687c72066230c1bb86dd073705bc7e6433d907e258449a8c23067a23241cd433d901a16d43dd90330b66215445b839f0b420b9c4708c4108fe0dd4792833c873724d41cd880c926b308c41f893498470b9c8218c2a907f29341cf87bb14fe308c54186af1ede23cc47888cd18b6307c3e381f7107d308e35087191c7640fa49ac61b126a25864dc88411edd24d63dd8fcf0bf228cc46148bd818620b2240c35307aa2a2c5028a4b09020d341cf87bb05ce22f41cf87bb05ce20343e385b30b6a30b442a884f12ea1b9451a88c911c231041ba83770fd231fc0d082af175912061a68a8b14960e7c3dd82e70c36120445ec9b3135a23344708c41183e3c8445e4481951628143dd906b1f9d0d4e82583528833192c47c4353873e1eec1738a0515160f543f589c1137e316c471880d0f8e3fec1bb834d02de12cc42a8975119a28d437240c58c5a09e4062834d07aa0d4c20c8a8f149e28241cf87bb05ce12042fe85ff118626cc4d688cd11c2310460f8f2106ea3c940fc8c22918717fc2fe839f0f760b9c40690330ae616942d38377109e23a45d689c71e4912061a98419151e293c504839f05ce2d3424089b3135a233423f8305165602fc831448186a610645478a4f14120e7c3dd861b101a1f1c7e786dd0b6a11fc46484810c9f180c59e4481873e1eec1738fa51f0a3d4c792447f873e1eec17388e118820ddc7928c7f03423e8a22bc6d70ebd107e3008b3c88330e7c3dd82e706aa1aac51e899d1346266c62d8c9511c636d4620880d0f8e40cc7d783031e4a382c36a86dd03f210641ba8f1b0fd1106670582e7073e3ebc3dd87e5207e213478088af0ae611fa1a9c35316fd0e6e173839f0a5e0c121a9c355073e40ea126c4b30493215478240c58c5a0e7c3dd82e704f2186c4b080c504921fac4e089bf119a20ec62d88e3101a1f1c819837506ee1b5436e824d02de0b9c1cf8faf0f760dbc60f8a3d03ee07e45478e5b109e213448d88af0ce2096c34b8fa084930924126c3551679092612489c1107628f459e42499a4a1eec3f38a73167a1c7c38c8f2105ce30ac1f183e1073e1eec3558a3d133a268c62d8c65101a1f1c70586dd0eb2214477d889f00723c4a062c2790c5a25841cf87bb05ce186c062835506a60cec5048a4f151e09243f589c1137e320c62d88e3101a1f1c819837506ee1b5436e86d704b205bc427884d16f221cc43d88af049a3f347ed86cd0a22155436884ed11f2107c0f688c304b619e4150874e849b320c28c8143028a23e407d81ed0aaa107c4134249818a0d541a98ab3151e293c504839f0f760dbc12488c9189a3b1c62089b90fce20343e390330e2e1c7c5bc85950daa1b5c2418e5d169909261f180c506aa0d4c5478a4f14120cec1cf87bb05ce12045958511073627044df89c31906316c4718db5101a40cc20c85b50b661c7c41a8855110222dc29785a106120b9c12681f90492096c3b2837b09a23f6c2aa439b8a221eec17387e70e321c7c1cd80c31a4210644d98c8311f2155420f845688331eec406903312690e6e7fc839f0f760b9c1cd830903f2081449a880d1366248c47c85350832193a49ac5b50b663bea240c0c506aa0d4c5478a4f14120e7c3dd82e70c36148c2408b4d126a26fc62d88e3101a1f1c81985a50b4e1b5436b884d106a2d9c457886f1d4a0c2406680091fa53a960fb84470ce924d61f183e50f76)) (q (ReplayFast.packedGroup 6 0x51a818c3af2061434e86989f6a1f700d401885c70a8143e62f687b90fd615ec1e68137071123ae41a88eaa1ef00d40178697218943d62d987c4a1e715a44ac50f19a660e22876d0ed13dd43be309858aa1db00d40188015002600442ac90d6a06f1edc81b50eb9a660c62874c7a721cf231c4cd4c6d84520d246368a3ca1cb1eec1f28e0ca1c71c7c30087ee822f045c2044173881a05cc20350e18e3e17cc3f350df8e2e1fba86ec2d11c221d8284fc0350066427a86dc207074a0c0a86cc3e71c221fa286bc53f1329435613686cca1a7005400980110b2a16ac6c48994a1a332b44c64117837e03ac018802f022e04b44eb50cf87b60c8a866c7bb1b45432e2998306a19306645ec50c78f6633ba862c50d08f5430e35482051a37346c3d350c1837606d41c550bf931a42f62ac8996a177214c4a385590c0942e63238649104d42de1148250a16b0b64859c7b30e3237b2858c1bf0c7534a61148d28a15f0b6450b50ad840a1a9c16c8ff911e6101a855c5f919b942a61b389d6a14f27ec3288a031fe142962ab89eaa14710cc2188bcca1430b644a9509f8daa1b5c84ec67513f5426e46389aca13313ac2c85097835e075284ac5f11d69424e37183ab0f9d424637b86f500d5423e114864b064e421607b882ca1030d9c83cc0df06293e3e03380650e253c5635f847a994311442298bae98330efc1e0806a94731f643eb83bf078230623e6c7990f362d043d687ab066e2a645098f15085a1f3451c908116d632845be4c1b8fb21f5c338818f183532867c786f3184e32843eb86710532373a51cc42d1532284c8408a3916d538961dd83bd1c493d1e46f87949c4b374403584c70fad26f66ee85c70fb61f5c1dd83bd098e01aa3e6d08f16d61eb43e686d50ce207dc5c4879b160a0b9417c879916ea0cdc56989cb04520ea418188c9178a0c8c1e683cf163624961c7838705323d1a3e6d08f16d62e243cd8b0505ca1e645ba8b410f5a0cdc54c8a9714ae284c50887cd1706249445388d711e2261483c8ad304521a841d482d9064e0c8c5be89bd04a21d8412a840f01d603dc07c83cd07ae2c6c0fb81f90e2e1c6c02481bf1bce19c47128ea7175a04b4148882900d61044067898aa0f3423c5b58f1516822adc2239078924b325462d87cd1706423c5b58b891e2a10b43cd8b0505ca1e645ba8b410f5a0cdc54c8a9714ae284c5088ad307520b644928303060a26f43e787c7165e07dc10081f90186032458d85950b4216cc3c4878b0ce22d444288b7d098e20b437b8451110e01ac23e8f5d82aa1642492c3a918b632548428f5c91a3156c55b47cd96823c548478b6b088e2cbc21d8b89085a1e6c58282e50f322dd43d687ab066e0ea4569822911a224940fb87cd0605249633886eb16f91f3646788c9119a25ac5e289b3064e152c29785570f9a2d7c3c4850d0d162df438b86eb0ef9234619b8b410ab62adc288830511a2249429a85570b2a2d7c28686430c7204ac7428478a11f3c54216879b0f322d0419b9080a11b143423c508b884a1182844c51911f142162ca87cea1032dd43228651160a0b9454b8a5715a608a4102869d1fb2256c4b18c1d178a22b467f8685064e094c2298e1101f203c482c4f158f362c1417282f90f322dd43d687ab066e3c545c48ad3045242041d48303119e2324632896b178a0c8c1e683cf163642145b5864513421a7436a86d704a21a145c182cb210f1c5c3bf50858ce63c9c10889cb070e0e3c7a3c18107953c563cd8b0505ca1e645ba87ad0f560cdc56990811e2a2c6c84286d5210e3d1c5b583931341421e11482e507220c0c4648bc51b7d4216569908116ea2c1411482e50fb219bc1c88b6b06061a744678c6512d6421a83ed07d19fd3c565a087ab1532284c84287d90fae0eec6e78dd11e2a2d7a842cad30f362c14172879916ea0cdc54c8a130daa42141c883bd134231845b550858f5a1e643d5879b066e1f6c36a8b0505f22dd454c8a1315a608a4840908516d61a746ae895b12c63074456908799fe41f412950858ce631844e58183071942060fb82052101420e148838ca10319cc5b5507f87120e3c14783caa0fb11340248476a0f70e24147838ea0f3156c597507785ca0ea44d0507587323b7a839c75f18761e9a838c1ab0c7541be1c4838d057e385a836c2d90d561d92835c3a9069a08147fc4d4f87b60b946a78e4aa0771a9c36b82d9137e270c62d8db520761d9a82ecde32097324c4c24ef789fa3bdc48d5043875a071c2074f1b864a3c6c1ec8858a0771b5c3e383ab075a0e643e2901b095601e426784d109aa134c7e6884d1bc6146443d8987130a320c48b8581028e02b42aa501b8f8e1f141d683ab095640e27fccd81119a3fbe32f8fed8f220c0a7f3c7ed1aee378a7f0c6390c8606bc0e94fd386c60d8452a4fcf87de0e1a7d7c4a308693e9e0ec87bd16193e9682e865c9f471edc7d0c1d916193e1653e8019002e263a7b7c64905d223e25e5c1ff179535661d786e30f8d355632482e9125d32f63d986d70c8a1a6438c8d550fce3dbc3418cbd1ab2259c6a1802d095e324c62d8987182e1f1c81f875f02f60a1402d8c970c3e247c27e4f6f8e321ecc6aa87e70d32191436b84db1ede261c4c28d8118b619743e284131f0a24242a384549f0b12bc480852d08693dc601f8f709edf) (ReplayFast.packedGroup 6 0x441630183df0fdd43ee40587d6a1ef0ea43e74bcb886610c45e550bf8c8a080c0128dbd217d009660b89ab004942fe7978bad04a20a0c4274dbd844e3dfc3424203840600960fd8bcc802b0b943cf8992802707fc17483068023005400980111b7a009485f4fd79fae307a6dec011002a004c6de50ed8e864352875c7bd0bf2262286bc4d509f9434e3e387890cbd1dae3b5863ea1530e94103830aa14b165467741a982860f4c0d4509f8cba129c243509d87260b9c4d04d89875a169c3e44bed8bfe1faa509c5c10fad282e3008cb6940f32f401142bd847a0b1415e49fb85961e024fbc3df17b127be3dc89eb8bf21faa4f1c58b13bf13cc36549db8332066c3f549d785b20ea46f640258f3600924e8c4070f8e273662d88f083cf0bac4974063913a08c2019c2b1006500d60f381dd060500ce1528406806302945e6402f843e0ca2012c0110026005401789df13c6018c176894921ae26443c689d7006200cc01a8a1307b600944fb83170632434c1c887c9136626e441d8841214a102450581cb215100960088013002a00bc4ef89e300c60bb44a490d713221e34018803306320e440128023139a427c3e349cd93c600d450983db13ae26e4420840705b2276a012c02f13be00c401983190722278c01a8a1307b60044009801500c60bb44a490d713221e344eb80250f9226cc4d689b91076310442090a50fd6102450585e9037e20646294025805e277c018803306320e4418b89e3006a284c1ed801100260054031878d13ae16540128a0b06ce20643cc895312b2255c11481170bd2333c4f789c101e2236419441178a1a18e2012c0110026005401789df13c6018c176894921ae26442ca8d8913d616cc2da803514260f6c3c689d713a2273401290a5133a266c4d38c5b188221043e387e918fe1fac20484070552066c1418bd8806b018c0088013002a00bc4ef89e305da252486b899113f616546c489eb0b5627dc08b85a1127e43ac1c889d70f2e263485289a710822fb40088013002a00bc4ef89e305da252486b89910f1a1f1c36a8609006a00cc503909ca1d700bc4ef803100660c62503c0110026005401789df13c60bb44a490d713221e344eb87c708121b5c0df8a07102218f286bc031006627fe1dc831893f7018c3c6802f13be00c401990eb022f275c01789df13c600c401989b31372236441d8841214a282c4fd831913fe0e4408b83289ce716243674bed802a004c0088bec80c70054009801100c62fb64fd90ed131927ee4f183db17d9018e03189d7805e277c19b8e7280c700bc4ef8031002a004c008803300c6235c46d88d911be324c490896b11e6269c8528a0b062e0c641b3839112a625642048407059a0b6416981c30396071c50389f713fe43dc3cc895713ae27ec32290d71b7b36f44ca50d793a2273401286870d0a13745d6884f08663f6432e81fb09663e5c08d853493af00d401986b90ce5018e00a80130022018c479883b13ae2634852c015002600444a987a70d5244144fd49d7a242278a41fc5a10f6a1f22031c9e3064a00bc4ef803100660c641c88116805f278c8988a1307b6275c03189c7108200ba031c9e313de44c4509883f13ee0054009801119ae1ecc3dc80631321275e4f7883f13ee44c450989e307b60b9419c80150026004446c91231382264466b87b900c724fc87d90a4805f278c41f90d713ae0b9419c8063006200bc19280eb222604b278fc3a51e3d44d61f88386a2670e94181827f84fe101a42bc0c310ad444e0df81d5035a06ac88951318022005400989ef107e27dc3cb912f8aba2632889c9e3067200540098011081233d41c89112a25b1ed4677512b84da0e3a894c8970415449e26d8682a24b23c462d8ceea2471ecc1d489d1139a009446b88d918b6325447989c11c96431c181911b08121fac3f48c7f050e12cc0ba82a903362f6241fc011002a004c41f8996857b0af43665119913e08ca88bc2c7080120fe88b883f17db1e5c5094a0384da2fb241fd119002a004c008911712a636f44f5851113c60b9419c83db140626443d9911f0fd231fc6ed883f224327fc191483f93a227345d689390f660ea401288d711b2316c64a892f11e6392c3e48303107e446c3ac82870b661b924ffc015002600444a989ff13c5447e1d483db05ca0ce44e089c7119a2364420830306464436120911aa14f1ecc2d085f91fbe431a501c9e307b600540098011222e254c6de89eb0a220b9419c8033140624fc3dc879912ae08a419188d7125e19148534a03a22e278c1ed8015002600444a982e50672280c19189ff845227fa501c8150b821f5c88688d7192a0c0c1028a02a23300540098011222e254c4f182e506720f5c16682250646236447991191426446c4c8911f127e17048868406a23f0044009801513c60ce44a982e5044a44763dc85f91a95446e1d48406a2331e5c88bcdbd13d6005400980110ab2263288ac2e506720f6407c83249f3f08047cf4f55874e3d5267ac339079e33d2889c389129144464d987c8a21f1fac63f8862a1af0044009801513de00d4018855b21ad443600a801300220e441d48991102a1f6a885c6d70f9d44262ab8996a20f3d7c3e35105806a00cc34b8672a20723fc422804b018e10d2880cc9709f90fa61f48325034a1faa87fc6e11ec212bc3e250fd814e))) (q (q (ReplayFast.packedGroup 6 0x298402f87b307b61f84050809f00c32fcc3c087830d7e207202fca950ca2017c03087150e261ff45348a610daa337453283db0f662fcc03f80810fc2100432880a1013e24ac6cc4cdd8682081417283a91af6392a495c07f0102020c02e8a7d0daa29c477287b30fc224ac66e87c7135a310453accd714e933761c883991bee29b25f9c7170e5a1fa454289c10c8a1a7449ec22912d124ae49587ab127924ae495805d093639ec2c5493d80ba29f449e8a251b1529c62cd8a5d18e626ba52ec5ed19b9027653483db00ba027453e48398dda1f5a3fec09b152102763f785f114e9026e53a8d8f00bb017453887fd01362a4440791b1152a36345408a9910322a3465e8d2c8137465c8d88a95013a20e4050805d14e218ec2f487fd0136020403f8083102229d43048a8d1dca2fcc3da8519238e11348e2847b0d2e1e9c4ce899b18b6325449385550ac203ac52e812d017e037c74d83a9176e2ed41858a8123931b545eb51c58ffa204404e883901420174538863b0c121fe48d8808300c2111c21c91c4a38f1ff4408809d1072028402e8a710c7618243fc91b10136020c03084731cce111c8e2c49d148a2a228e1c17508112fce02e8bf314e1355e1d48d3585ca0c12614c5a70b4a213a41cc05d14e216f441c4bf1875a03a62da87c8816f2104207405d97e22a6402e8c29152101765f88a991a6a46c454a852301420274495863b0bd201741b3879b1aad01763d9808100fe020c74d805d06ca29a4530911f199d017604e809b00ba04d409980b701d147061a28328a2970b448a551bf8dbe0b5c3b04bf18ffa203c5f851b78af21f1423e91b6a37b1e6c20051bb8e420f9c72451b984260c628dbc6d50d9546d63db83990f8d46ce1d5840689a7134c26f875ea3631ff440a880b232e2a428d7c1f7182d46b61ed8beea357126c2c551a985b2103a8d3c6ab1a3d46966208bc50fd61e345f751a38506101a8d0c80b0fb5467e36a87590fba0e44203519d97ea19828cdc62b081d46660ae838ca32f2a64614cc2914e935c636b8d710cb946461c8830aa31f2734204518d82ba16426cacd450fd135c65fe89b50f8935be28c8ec313dd355e04e809b00fe366a614cd95150a15642ae8a7114fa30a45408d6f1aae35c45304c298d6230a27fbc2e91fed462e1f387210fdd0bde41782f69b3704d409980b7021936563f080a1013a01fc04185590aba29c453e8d9515023ca430c88390c7536566ca87fc9aaf366c2ac856114e229746ab8a651b0b037c29e4d578fc2020c03f809d014218ec30c899d192a324c1a88d57152a3d4429c80bf085a36146cec6610f220c1a6cdc09d0136020403f80830f4e0cdc2ac8561231629c26cacd95231a366a6cacd951b3a20e26cac99b18821e948c78a950f661f8440d919114ca028404e863b0bd21f9c38b8a890cf2028404d80831b2a465623c908b08f5365633c86510142026c04180610ee6464c2398ba7089614f406f8d94a327118421486caa31f268c4b580a10136463a8c8c9a312d6028404d8d57152a463e40b8a8d133211348c784789aaf0be44cd8c41133a316c3f080a1013a01fc02f805d01061efc3d98e4b218e0f2c36a8595151218ec2f486190fce1fac38b8d570b121b2a8c7c6790ca2205c360518d8d36027404d808100fe020c3d383370ac2462e52e813501be46261a88e9aa30f1bd421f86cb09e210aa8c2c39915dd460e1dc83869f23266c5e2878d064e03dc078832303461e244d1896b18ca1a147088ca110b207ec4228f90a303271c4208406a013007c0724a17879e0bb450b900906e945fe13786d0a2f30c5c189818b22f145f6189917b876a0edc0355179853a01aa8bbc83713012fae361829b17d6379a8bac26d070e0b1c36651738f8a1f2436e83a3109945c61c4838f031e0a3c035516f86ce01328b6c6550dc945ae48a89c498770b6451e8c3b0ec13ce6264818f00d5147e28f8f38a2d3458c2eb8dcf1922459e1dd87d8a2cb16042bc819f02de3b428b1c7db0fae0ef46485161977e0f043ed515f8a8219b418c515d9b0223347f68660a2b729a400c80170036264a312c6250c3a1f22312c9b9108218928acc7e918fe276c1548baca2af00b40158664a2ab19547f6515381b203840b05099a13216328a8ca5d0032006c00b8958a29f0b9419c8322a04f2cdc8138b08a29b1ef4497514b85ae2f6251cc391081d00460088a38937b00444de4e258022389260cc01118313c060088f0098c3004463050918022424270dc0111c35306e0088c1a98d3004463443fd80220ff2784c0111e113dd60088f74999700446654e9380223a4a753c0111d4d021e00880869d2300447484a29802228a2042c0110109010e008804281130044044404580220112023c011008d37460088dd08e1b00443864dcf8022373a6f3c0111bcd38760088e1c9b8f00446e34ce9802233a2671c01119c532460088c90915700444554c0b8022302a609c011182501ae008806a97bf00445ef4bbf80222efa5f3c01117cd45260c78183071541de19d9076a28f1ee42fc87e6a28b12e424e514386a20c12738c0111ce145060c0815ea27f0a34138513d851a0c6289dc18302c1374e19f82e51ba61e9a790c4d31e4144e60208472a26f0b648148958a26326542b1898ea247063488951218a1e11ca889c2190631) (ReplayFast.packedGroup 6 0x1742e485c500d549be1a88ba4a1cf0b9c1a890e7174949b61b0926b81be4962934c34f1e25499e02e8c190fb2499614d83189f87017400d8fc29b73017430886131b71498e414884f05d23c7a930c5591681497e1ed8b82a4bb2bdc1148b54a4b70d1461887a6a2f701748bd5259a0f20c5c14c9257831e0f2292ac29d05360c6a929c9cd23694946435888aa49f0f3c618476b80ba2efc36647698ed21daa7e0c05d00363f02926c18323bd38860dd8e20a4970cec114869d0c8a0814330895b12c62f144568c4d064609442018302a49301742e785d300d5491e3f78d45013949161ed87eea48749045c487b516a149063d987b9169d36ce5c087b317051f5602e916124821bcc3ea8bbf0df6060c0c68db3071a3b0613791129a371a9468d4db380ba45849208bbf0bae176c76092371b65490602e8ec122c248dc3ec83bf077237446e78db39d6e2c1c5868db3163548fe36886cb058209c26d9c5630aae36ca91ec05d0032005c00d8948a4731ffc3654ec180ba458491b87bd24720efc6e78b431ba23b0458f523b857e09c291cc05d0f7a458491b8e1b0bae2d0c2ed8b1f1d96158c3cb8b4ca46f01742e585cd1832386a8b0c05d22c21f5a91ac18d062948ce02e8447172e19bc3398e5509920a6c035523189d210a424e522f8042125c139522d80ba124c03585c3029e1632915c01f020d477e0d891dea45307dc14f5227830a074a912c5a1135d488e0aa838ca443099c366521f9136224a90ec229045a082290dc3ab05ae101a4d4c84d10a2216444b89a921b930c64d3884113362f144ce88e318b61edc1cc82ed18ce46d48058eb106ee0dd4259816f109a00cc0f28c30a1fb15fc2bc81a121f948660db80bc94c32984026c05d0099485e4df8bb8a42b0f84176832aa42703fc04252118f6626bc6398ccea41f32f4573520d85160b7a905c0b1028d4826866920798e646d2902c92f137e1fc2901c299070d07ae0f5825aa403180c3f581a30aa947fe02e849b092605540ae806b17d6021a8fed1b523f731cc74051f9988223dc3f587e70af20ad426c8ceaa3ef1afc23851f595ae0bb456a51f38976127a8f8c3391a0547be84d87c4a3db2c545878abd162234ac57751eb961e081455e4e539ca62aea8f4c339069a2aea8f3c1b707f147962c9858b0306057a8f1c0650bcd478658a86d7161d477e05d815e9e03017400b8f00a3bb19148ee4d418c8a35028eec6830d3a1a6456644699c0e2c842d08b4288cb119423484caa3b709a41c351d989c612dc28751d7878e164c2c58183098a179a6adc42d1ab547560c583caa3a70b1c3a651ad80ba006400d80171321461e23b8479097e112a8bbc2c514f944fe2b28aa494fb017453e50c39c0e1f122a8c69d0aa107b63f081ec8b530be42d4474b868646b23a4c05d02fe01aa2f0c749011e1d2a2eec5dd00ce178277bc0991ded42b61a690ac818b1f840624c778f7631da101c02b04052f2e0158bca98db1a8c6364ca1807e32820f6c2f903d93fee3db8ffa8b531f842d44f2f807a3cba244c489230d353e19c8d4ea13b0d548614f3593fa3cd275ac36f1d69414e1a6909c9e3f0d3478f50358f6e40d2819c6a720a5402e3db903289c31ef427049ab8d3a26aa747c4f31d1d3fce3db91769f5f1a747f94f2181323c82775c7b91dd53d6601f8f589cef1eec73b4de18f7637827bac4151f5d1f363cb87cc9b1b09f48054d8b83e244fa64ec05d0032005c00d89569523034c05e4a8180ba327253ec0191ee9026e3c487e680bf07dc216867680bb017c540805d14fa026c5488d8d1b1547461d48d65867235928e7c3db0452453a8e6c2eb0199472e0608306a38f007407151c58f66335a33ec67d1a1d441e3db839f220d46c61cc90aea32f17cc65b4d7b875235ea8bbc39f0f8d2a661ed914e8ffb0a14140825080bf017c54c87970ff941de1cc91b5139a42ba80ac7b7176d23ae0f88218876723ac1d94fef84de1b3273dc7890cb938ae06f83189b330ea4102906b1366434c670cbfd19c1363e1e78d0a9a5b324c64a8fee9a571b5c83b4cdd8f2e2952610c409081e0a9c16d4bf385ca0c9a54ac64903ba197a546d1770e552a263928e4905620272542cc930cb929d61728e2a94db007c0714a699ada1fa2532c5ab135d298678a908b08f126ee64a830a92570a0c144840e91bb0d84189409f908e012a02fc05f0ff902763228684810708740fa405f8f36017a040c35b1e09017e5348a610682017c0308a850f322a44782899b1882027203fc6db109901861a083db0c8a1a74114868512de25ac46f89c31a56433a02fc05f14d229841a08061138220ec7828a91010201fc54240818e322a3440989ba80ff29a4530834100c2270441d8f050f322a42030ca6900ba29f4030878914e901860308a850f3229a402e805f11ba29841a083db0fc22a4435487a7134e210403f8a8d10420b64610840680ff29a453083410d52017c46e808100fe020c04f8e9b040a430c80a8dd2813f027c3dd8a6d15120ee4050c6ed0fb9027e02e8a7514f9018602f8719151a26ec40987fc80bf29a453083db00ba1f84050809f152a1ecc02f892b0dae2a340308a8892572a2402e8a7d14d22a543d98a6106820f6c4958a8d0d4e29d416c89bf1386271c62d8db5108226bc4ae862b081924ae02e8a69152a)) (q (ReplayFast.packedGroup 6 0x2bac925c2e524954d565c48b3f0be22d729a9d351197a4cde99b8b34a6a32d542f88b36a69f2b4c5b58b7515da34ac582534d97062cec2f88b58a6971e6c9a3c23f03e936be6d78b62a68b2704994cd8126514d0e0fa8333047d4cc63d98b7ca64f4cc42239335227e11ac9938b8ca66344fc84c93310b12138c9a19327a64e18e29a1d13f21320e141c093310916055403584990fba10b4360932f16f60f3434b8e5f16ee3bc43d9934503ee1e849a187b3268e4d2659e85f116b54d1e5ca8b9116ae18745d55345811e4cfa998d33121320e043ee8155070a44fc047842d22fe162c303844300d62dec72f85e9079a1a5c99f81f71de21ecc9a1c7eb13823604332934197222d9a99fc2e1053d4cbe107932ea6634cd4998533d90421f5a998d13f0042112c25f933126772e3499cc81b0c714cde2f88b52a66b181c5c653338b562d4a997c68f03e944fe3cb932e954744fc9998aa30abe2c82999c5570ab62aa289fcb33227e2c72814d0291082258a998d33109164ab2998c58f07021f72997d32b0cd618441f7808f0f3a08fc0fa83850b194cb61a882e51fb94cae3ce86c0a65319745b153278b1a0e043ee87a910354c961de806aa647182c0d6863aa64312ac7e6531f82aa062c1c6531d80ca06240c6801b002e0104780812d22a2159c2b489952492263a5d8cbb10645281e5038954a63701ac2498e90a6331b343778e1d244745ec9115317836e06c41c75315836202ec086531396e616845a35311840a0d34129530f8d36027461e87a6a61b158c5af52e580324b92985c4bf098a190a7c8c3bf0e0a1f62612c229134625ac04e84dd13362f143c68f91064e0c8c708845503463092984d0991b4a1642983c5c71e121f5c3798c610302062c982d0990b2236942a053038f060adc9064eef8aba2bca09fc13f1ddd3c8e1ad8f22a6031b543668afca57f202495f52ff80b625dc37452fd8d6248ca97dc1b5071e38841478272a5f32b143558b58a5ef3f8c1bb52f5874e103a979c84d10f6051a978c1cb07522edc61040e38a7e395407152ef8c6214e2976c49b0d954bae00d897ca5d30ea420452e785721e0a381c7d70e061aba972c0170036262a971c4f303760b1c00c42978f0a1df414b82dea5c3225c42852df8e1a1e0296ec49b247d37b616c8deca5b7061c0e952d98036005c00c8996a5af1aac5644f8198ce0ddc2ca8f80a5ab01ac2248538a5a7316c6fe52d1a49214f2967cc5d18cd48b610a91790ce919fe305922c84f70774155827b0cfd25364a6862ea59b036c18a52cb8ab22cd2964c5a10afd4b1e047808d00d6058424c92c505c21c2c14f52c58ef61dcc14f521f8b1a162c0aa849300d53ff61d48033080e0c0c89982410cff08cc90f820a80631ecc1ed867f0c9600c2141c3a90f6623cc4d989c1223610247258cef050645640ba8ffc97bb236447c864b17b9326e2038c9b06054b0e1b2804ca5830eec70c51a18ba2468295fcce90e064af63ec87d70bb23062018c3a906720b943f489c1137e271c46688d918b62104191832519de2ed48998305006a05e4259803084eb0a3c13a502985b240a2614c7db0fae1c0e3818c1889071ef44ce899b18b631047928c2909061c7c2fe87e689070f9480587bd090621648b94c2993363104792899d18b6402c3de87eb18fe17fc42c8bad185245ca95dc04d08e5496e1e7925aa57309ac00c52b78ba243ea95ac1ed15b54ace16c8ac0a563020456047798c761de431e52af871a06cc0b052ad8fba4aae1de92a9877601aa953c7db0fae0ef463052a590124a8467483bb1ba14a8e2168542a54320248b1529f86264a766b08318a2d3205c8b4529b95821aa459a52998d462b0294bc34515e54a561a88adaa5270d6c5604ceb8fd231fc67551a38512468a13fc28504fd4a461a082ef0442433a945c539088614f43a49281087225cc06e816502be39f41fe808d0116162c6d28bbf04ca1b34945929115d2204c4038db0a5231e94528528b902a4a2c574528f82c201ac0d983bb251b098c1c3528b8ba24a0429c853d172e10e422180dd0e922b844b9928b07761f745df8ae4a5172b5c73e816523be057c1fe808d0356162c40588170c7636945768ae708da2efc13286a502661b3419b87170f4e4a2662190cca50f0cdc18b8b94a50b1cc43998016a5071b2c36882c10e623f0261bc56f1ca230da940c0d30a7949fe93f8ac70d462d8293fc69b0d522b225f5cb690d522b4202ec05d17d53ce602e8f38a2df01748b7517180ba45c28bcc05d22f145f602e917ca2d301748b4516380ba458a008c05d002126f602e89bc9c4b01747124c1980ba3062630c05d18c1424602e90909c37017470d4c1b80ba306a634c05d18d10ff602e83fc9e1301747844ddd80ba3772665c05d19953a4e02e8e929d4f01747534e9180ba3a4200cc05d0031005e02e80168037017400d4dd180ba3742386c05d0e19373e02e8dce9bcf01746f34e1d80ba38726cfc05d1b3d33a602e8ce899c701746714c9180ba3242455c05d1155302e02e8c0a982701746094c0d80ba3032035c05d00d52f7e02e8bde977f01745df4be780ba2f9a89dc38d070e06cc89d527d86060c1c33081770962214293dc69b040e305c1448302a4f31ad439b845f0d2949de5a789ef171149d6322869b0cb949ce37686cea4e3) (q (ReplayFast.packedGroup 6 0x36941fd81070cd60f3434b879b065e164409b93d1062e4fa475c8b78a7f72c645c493f983da2baa95ad2b516114fde75c87a6a7eb10ec04353f3a7d64ea41ff808f27e336942c553a990024ea29f7cb0927db158455053eb811a36949ca53e9a7322df45bc87a7133a20ec4718ae527ce27945158a6b05062c629f3c2e707260dda196c12d065a04d29f2d3e127c72b940f68b12a7c309e458d53a98f3e16342c581b31b4a2eee04783f8820f041c9d48d61261205749ee858b27764f845dd84010872021a5ddc3f117764baa9f0c3eb07de4f8430392eaa7c310e473853dd9b4a109c04451eba3d62b5a5c8cdaf16f22df49cf89c11b022dec72f865d17214f66582833f15d94f5e29e93d126114ec698493d120c54e969d28e80a753041c98481b326bf4f4429e4107878e041c9d4935ea70f16440ae8e70a6bf4e1c6b083cd27ae4f649ee935f0bd210b434b93b0a7bf005c01153dd9ac24e1c35f93d9878e4e549ec858aa7af0f1c9ca8bbb27ad4e1e08383c71ac20f341f882bf057216442c5815d0702055404387dd270d4f6e1a8833916014e1e2168697086e01ac14f81f7270e4e0435b93b2a70f4cc435f86b5270d44fe9988b7d0fd6270441d87a716f1041e6b08107078e4e541ff83c71776292489f93d69493006c00b8a4908954f6699a93d780364f3e00b897c820f0f1c2c58107279e0fec3cd9380a7ab45043ee53d396fa1eec58953cf8ff61f5a083c3c71ac216442c58107279d4ec635b93b0a7a302e49c653cf878e162c400808b011e0fec3cd83fb078e1644237858b08d6206c30b864302fa074c0af91df01720cbc09848e991d21e529ccce8d16f5371e5a985571645041e045846f05720b1c235842d0f061ad435f8697079a1fec5bc93990bd24ef45be881d270e1fac31a81f7138220ec3d38337020e04cc51080b91b8d041e05d8107271a04d29e6ce5f0f8d4f2e045808f0c2d4f2665e8b7ea78f2cb42b18b5ca78b2cb49e1c559167d4ef65bc93679d721e9c4ce8c9326cd4e2e58c8aeb143a2b429b6c56316a54c8e2ac8b26a453019c03483c89ac335849dd801927164c8c9ce9228a64719ac9db5229a716358499193bb00320fc498483810fba36942c585e902aa0ae415f83cd085a48a43cc93bd0d2e4db29e0c3a915c14ef6221806b26c7083c14f5229a7164c8c98483810fba35846d2858b0bd205549dd801907d60fc415c82bf079a1a5c9e08b79277a361434b842d088601ac9149362a77b4cc49de53c1a716358499193bb00320fc498483810fba4cc46d2858b0bd205541f582bf079a1a5c221806b16fa4cbc3f58b7913824efe41d936aa77b2df463d93aaa71735849dd938b00314eee0dd93b9836616329d2cf0d20794e2e9ce808b264600749c59308a647358499193a50cd64e9c9db801902b606ec2c78da504de1b3435886bb0e9d4ede16193b584d207d29d3c3f107e600629d2d3231ac200841e6842d0d2e112c1e3806922fe162c0dd8019150209a41f893a5274e1afc9d98cbf01054ece2f493b1a66236bc5be8b630fd627046c0865d275f397c5bd53ad967a156c55953ab86961e9a9d4c7dd070216429d3d17f27014df69be8b26a74b1adc9c0539b96fa2d8c5bd8b6d26d332f45bb5331a6624da29c9c08115a54c8e6b0846b273619ac35e93931b4a4e7400c932317194e8e13c936b162d4e8673687bb16314e7e3f587e9269a1c649a8539d858e0afc3665393a7264e7c0dd939ca73f163c0a7939d80322a0415f81f4a737008422583c700ce4e4a9ccce6d26d34da45c44891988222445be5397a4c22cba9c3cdaf0bd21a5c9c3866112b62ff462089a30fd62b4c0408b86a70f2c8c9c38b34a7274e4c9cac1bb0366163a9c9c01d02be16429c8c3f707ea00629c7d34304f22c6c5878b11197a2c529c6c17f02bd4d0e13c8b189ac34d0c6b0808d003a42649c5c15f02fe14f2661c2e719854dce0fa879f047d4d0e9a1866b26e612649c4cff127014e1e2ac8b78a70b2b245888f0f15c54e0e189831906c2489a9c0cb2726ff2de49bec55916714dee59485111675497692e8ac4a6e74d0c3358ff126e54de613c8b12a6ef144459c53739ac24cd49b95375961214445835373811a00742c7815f02fa11ac31d8b8ca6e32d749b7c56915694d0e6b0808f011a008400e844b078e019c0af913f07fd4cce9998b22a27f18442c74d61811e44fc84c83851ac219ac35693429ac344fc35f8d60a6db2df49b487eb138236049b3cb6326c336bc963c66115ca08145654d61a6c242641c092c709d645fc89f8d610c0e4d9a9b5cb950f4d4da63d98b7aa6cf10b434b86b526cd4b1e89f936121320e043ee8d6102aa0e1400e842d0d2e162c245849909c601ac35a93690c724b1c0fb820f26c72de475c8daf26c54da621693678fba0f3429e8b7d1b5e2de49b28eb914a22e443d3899d1076324c330802b040a287c52f828315a14d9606f8a54a6c71e9c4ce8c930cc22d8a6b0d09902aa02343088bbb0916138c2378d61102218e26b0c3ef00d6075429e8d611b364034107917ca6c344fc35f913f0d764d82986d30d165d4d8699a935f878e162a9aecb3f26b715745ae535985be20743c1433383ea0ccc3d153458ac62c92993cdaf1cbe4cc45bb8b7d268a224289fd327227e023c04691bca6af2da45b98ad11606) (ReplayFast.packedGroup 6 0x1d3aa22c3850b2550860db8f00a75b2de45ab8563164d4e2645583bb1e11200e0838be108d619ac19684c50d2e200c5c685c3284201aa401c4c5171a18242e083ef079a200c3fb8641037e2dec5bc8b9526d6269c42092e915c9200e1f7917b22fa0c641b687f7024f049c320432d820e0cb49c4939d275a1af440153ad804250bc74781bb0035200ea22810710064e24196939d0cd6131423586b10d7651545c685c30b8201ac3d190f3275a5142a2ac5830d9613cc3a754539a1e2c22a28c32f062d200e9c4832d020e200c35e94509007160c40186caa8a34e24a28846b273a1e7c1fc81ad0fee1902a28c32d289f111c5c6544d86923f72a17c01f093650baa25c5c300d543ce9c893e90ab24ad49cb48318bd216541e687a3065e0c4c18b8391017e43cca2588311659512e69989ad18821fac5939449a4c22e1aa0ec0872839511e0c6818f06314e269c49445888e0cb2a1ac99d18b62deca18cae5101a2c4a9c4c32d0cd64e229d6c81b0c8206b491383ff05860afc15c829f078a03449d4c1f5010d4e465838b2f03da2b628c4c5670ab22a92879d4170f9226cc4dc8923108214d45948b2b1e462afa71ed3ad16552e461b08316949313cc00d432d9722041c1968583275206ec52483ff100628a2524cbe100423a3c00d432d9722041c237846b286216f42e4853724e210e4879832d07f629243cd9438949302340459189149212d2199c2651c7a0062196d2710b8e16f435f86b5065a0fea09ac13514a90cb6a2381ad23120cb41328333041e09e45868aa10ad22c5a8c4c1b7036650d2879c107172250c421c853708d611bc231842d21e649c42e385c90b7a4e443cb9188a8770e7c40687b71fc60dd28c4d2710b7a50ec1639188a87712d491c939d0b0e0fe48f39435817a02129c8c5950d2e0fdc1fa943b0d6e51143a293912869511671784b5286b46b400b923d193a008c4aa94338f6e19146b850f3820e2e44235846f098a118c3978ba7089616f42e485371c5e1e5c879939d23130fe48f39444a00b2c645818b73170a401456850f387ee0fd49c881d5002e3e147e1832d21e52e465c881bb286a041c8c485bd286550de9d7943716f5511e1ff881d25cf0b1c9734b91972250d4a1e83fea88b06b4a21c12d14a92e4608391890b7a11aca1a85c7085a2e443cd83fa97234e6434b8b9107f551065ab85f116712e4615c82c7079a20743c187a1172150d64009434a87f006c9e7c019279d50d68c4943d020e14dc2e485bd08de50d43cb943e9ac34ebc6b0543fa8760fe2a1ec08d036636942c9543b87ee50e60ea832d14a950d6083918908de14dc2e485bd011e022c6d281d50b26057c05d812d19b9462608383c717c2007c3fd91890b82164c0dd88012867185c04783fea313041c5f0846b078e1654216869727324624a1a81bb2872006ca199334a8734e645bd82b9058e023c0dd85e90b2a0f3430b86310f064ebca1bc7c51fbe2df2a1ac10728630f1ca188be0a8671afc35b941aa863007ca17c7fb0b2550966e287c8a8372dec9d793b99b5e4ee2a0bcb2d27d72cfc2ac8b84a7731f14994d3291365462600f87fb1002164a89bc99d1ac3316c3e28b7a8ff7060c0d9815e820f1fec223810694931a343a74107820e1fec9ce8a491ac244dc0dd94110d7a10ec85e5137820e4ee43fd4fa9a2f60c623fdca490ff61f741dd83bd07023ea403547fb8ff6506c9dd8a49284a4faca088d61079a1a5c21c89550112262c4c8899712b21afc35b8023197a32724acc98b13221ecc04485e91f861fac4e0883b0f4e15844ac8d8523111feea0d93bb149250949f59411020e358421683ef0ff6200c308860922b62e9c3ce8c9d0fae25543228f85079a1a5c8d69417131a1afc01189530dae34ac32e8e9b12c636144209136a85b2bfc566911f15cd50ae9a78b82a8532d04a13c561156d50969dd8a49020e35848d58bff243e163413383810fba11aca1286cd010e0224a0f8fc3195a18e43b7881aa84b041c524921f2843099ca105423868a1e9aa10c7ff0d99506e52481071ac20f1c9ca918d0b16506c365880309e6006c04490bd283f1afc35b874ea8370b1c5d3808694932924223810714924e746b0941b1d1e1af40dd8017003642f2a0ec017280a3f0aa0dc10714924ee69ce8d6123561af49dc90bd1c7f38fc00b5419a3562654335858d02be3fc4235817d131a18ec5c74a49a7d64eec1ff8d61020e29249dd88012829505e00d8017195950569af858ca7d74e7408353c996ce2e1c5c293c916e129261e3939527522924747858a94930f1c5248590a7530b1c36541079ac2041c9d493eb0882503e98493fd82ba25f29f5c1070d7a3584083866b27524ff49f594132822503c85e541397fe4f742c553fd811e0afc15c8da5231a1644043838102aa10fc9fe5411802e13ac8c6540fa66a006aa06d18d12f942f64c690bd1329502e01a8ffca7b32e1c9ec87a6a8132db438c8b76a80f16ac5935405971a181c00d801728074b64a00c55913294fe69fc8b18a7e72c4438c8b14a7d32c5c5c381ed15d1409e579902715814ea69f581070cd60f3434b93a927a60fec1ff808f1b4a4fcc2f493e90fae1f742c88391026e4f443d4832f062e2df43f589c1137e20ec47193f727ff2c5c57482e706ed4ff614f806aa7d34fac9d483ff011e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52cc29e80d901c21a3473884b500d552ce9fd827927d22c3c55e91eb15ae2c548f0866506aa52c65fa8a3ca95f4cbc19686c1295a110c29e868d290d52b67198be108960f1c03486d120224ae491f54ab97523fcaa54caf9197a2bfaa53cff315bd52465948cbd16495106578856315ed4de632e9332a65f0cb49429491024e14dc9388ba726f21a5c360932f16fa434451283370f425102997d32f041e51e2093c12729474c24735853ca93713b46d25479851e0c62a20d44128f15246360869717c2112c1e3806700d2162c2c8948d0bd239f400e87a104322df45bc928728f14a16995832d865a4a146d48d1110721f743b788172922110c7a88c19290e062c1e184b51ce2034c52a548f87b62bbaa30c39f06f54c0e95c86cca50b4c0c196842d0d2e51845f0853724e22e9c23586b5250a022ca4794a30b0e1b24a4d8331010a02f4510810501fe0db2198c20f03ea0c5c198823ea947528c04281590b2652960dc80bca9470994368548f903a5282942c81d29421ccc94287310032262c4c88953129226344c7948f27420e641ad83d50c4952867238782a93f523429e5481a022124c045949d0b1a06e430580bd29024d62a4ec14f02b25204035549784524c3aa48c3c70d955186981832d0d6a1a5ca3084430a7a525ca4887170ede52742f4860b28da09e458b8b1916363ae47368cdea93b1a5ca3b946d04f22c5c5848b19161a2c6c75c8e6d0be2337aa48c42d0d2e521c2f4860b2922526e13c8b17161e2af48f58b111d721e9ca4ccbf51fb1525e196930328c214f4a46849908861a5ca0a85e9292e523e399928525ca3f0491e948f1f85525e36694912572524c1309495a91646b2a49c06b04e2035c043549181c2036403584b51316254c4a4898d291f4e844c4548d8b1639ac2c8546188960f1c03380690b16164473e801d247d4c0e19693030d6a1cbc5f0879f066628a4196846308d65184083872f17c249c425a8ba70a6e201473786cd0b0e0984146828f0632522c04280bd01fe2952a45c0171f8248f47e18e9b291325541cc88d2a60711ac196872f0d961b3424983c70a7a521c3fa9302a90f1634a0a87490172520625a8084a763255c4a98949131a264c1a293b0a8fb4f4418c53b1879e3f728fac3cf160536ee6dd91f4865b0cb46d48c2d276151c61f08af0a7630cb4936cda924da51d29d1d397170d49b66d48e7f171926c678689b09cff4c247a88e6b836a4f42196c32d0d2e51c47358b79174e182c9d88ba70c16181c5be8da50896164403480670bd239f49e8801d043248a489f833706363ae2735d4710bd20cb49e981070d2e11bc2358e6b28fa49b45be8b791cfe4e8c3d38d8524b3037c19b9258a4db17a4a3e93d317c2112c1e38b7d00ce16445bc8e7f1cfa477c3d380b9066e04c2735c5e9290e2df4a408e6b26f249b46c24e6ba6f228947388e6b066a07bc18b853701c239f4984548797c2112c1e3859100d206d430b808f09e64d62a42c7a729072bf41a48acaa9030cdc89fd3d7227d51fe1a293db15a939fe4cd8c411cfd51f65be947d162e2b3c5808ab307c20d1c89f547d869651e6a3c913ea8f72c641f08b02a8f32bf41f08b12a8ef11ac31c5471a8e22e9ca3ac58b024e0f1aa39c3d5161d51c619686b50f46475c1969379024e49b452a546f87aa2c62a36cd8514a94f5e1ea8b12a7730814575432d865a34446d4c5c717c10cb62358da90f3e0cb2802c01702bd36a630488110c722e9e2de8be0865b1ad434b8ba70c260ccc21693ad065a4f5a5d3c333085a1a5c8eb8127065b165429b832c86672c645c28ad116060d241e79004865b4e646d794251366360441d93410cc22de456581f7250e3c12093c58b282a02346d24107866610ec19683331492109c0938107098a10b435f86b70d2e1e5c5d385951b52506a814c60709e936a61dd8da8974f0f34455806b02aa4ecc2c94333824e0ccc3358ff086672e9c08384c5024e1afc196842d0d2e118c22585bd0b9214dc2e3927108de11ac35b945b079a0fc41f9946103aa0ccc64e80171f0a3c048d68fc10046255409686d70c8a19748149150974f049c35e8107098a049c35f832d0b2a10b434b844b0b7a14dc2e386b7275e4ee45d383ef26ae4ca487b8ae4a65336bc99453b9a2f61eb418a4ba7a6624ebc1e68d61137e4e7c9dc8b88824f0cb40938a4908724e02524c4270da24e745d383850b2606ec524546b8ab22cb2a34c65d192626143b08b76a8cf099c36854658ac62b12a1ec0811595506e998941a826b17c45ab4127824e111c09a5439880250de0dd943c826b041c196812724e204d42ca85bd0b8e50e41e686c1286e099c34686cca86f2df4a209331286d518e0438400a8bf1e843605439820e1ad42378135024e14dc2e485bd065a1e8c1f69438826b041c09385bd065a17241f981d507de49c429b84c508de517c14c828d026a0c541c6836d262a04b2a2fcfa928bd518630887451c5d517e1f78134a25f4b648978f84900726745428b62826b0dac09a4127820e0cb4262842d0d2e2f84335846b0d621aec4018b8d0b8601aca2d8126a8bb098c4be545ba73a099ca2cc6cd0da2515e24c874e824f17042ca812710632de475c87a7133a316c593855916822b6c8638b3e824f1704998917b22fa20c418c832f1036049c1b654518112) (ReplayFast.packedGroup 6 0x1c6403055398f5a551414c8314aa6732f45875487a73614f4a9e939b088614f4070806b01b247b4a9394871ce239d425a547baa6a2e228f6c1210d6e048435f95232736418c5d3953d2a4e548c09095332a924e849cd8443174e521c2f4879b1cf251ec4e088d92a7247b2aa4cb6b16362e245ba8b832a4b2b4ca928aecaa6704849cd906301c2548c5d38d8508d61ea47f0539ba7360484a9186b70d7e0f1c5f095272a6e54caa9fc9c11cf154ce3cd953ea7370484a9186b70d7e112c5f09527078e4e6aa7ad4f5135922465bd8b77279a22444d6539b80d248a4a99821903e21b449cd554795fe3c3c55d547b9b762c645b98b8115a22bac581947b04521c645dc833b1a9155163d68316aa87351c19555419572353456a553f96f654d458981ed07322b9c5718ab91dbe2b52a9ed48d26123694a9dc08d27a154e60f68ae31572370c56a55378582278c6b9553596362dd45c18ad320ea2c12a99d48d06313fc614c8ff0aa632d74a97cb3f0abe2ad28f6d1ed15ad54b65b08ac9143a2b8aa95cac915f61b5c83b5529958e41d457c55278f2e0482a92c6d720a5548e35e8120a27b44f45924f739ee62cfa89ed13d16e5548618c831306ce0392196c5c717190486090832d2a3f171c693551d957e370c578544f90823c3a196d44f0d620cb2a27c32d0d76513a8fdd1fb18cd544e73687c8a89f513c09085952a262dc45c38b7f0e322e14a8dcb172a33319c63990ccaa270484a89832caa2f1c6486655138b2a1a5c2239512aa2b39b43e483991636431c56b5513a78a4b3ea8692cf2a055436a7e8b06a89f0cb4a86944e9b8708a46e155118f920e646778ad6aa1f0e641d48ad6aa1b048419686970d7654345c294ad8f3e52b2a86c5bd278a1e7c5ce87a71862266c2ac8bc52831542e5ce87a6aa1320eca8155078f121edc55e8b11162a31b45775505866e04caa81c7a7270b0d6c1a950ef8fe61b32090c32d21de04849c287dca9f7266c4d38c411082433455e8b1515de0f6c79153858d2e111c35884450d7630649f48eb927221e9c4d3884129f653b4a80871929ce4e12a80ceb90f4e53fe4cd8c41219a53f62ac8b08a9f749849c854f982ea103aa77c3611c79048609094ef065953de19b831aa9b32a5c5088b1b170653645c454f5988253ce58994f197722bf2a77c447270153b658a81ed15cd53ae13c8b0c9f133e2458d54e996322c342d58b06a9cf0f545885349a6922e1a7c6cf8d165d5396a6387e6a8a7433458c94531619048619686bb065a1ac409054e381ba14f24f1c49913c5538695c93a8824343bc09087a293bf12644ef54df86a22bb29c1d23d1d024b92090c12121de0cb4335846b088e2e3440d86430c72182c9c190f2a9bb0cfc2404121865a1ac409054db80d6038496854d9a4b62c12090c12129b1518658b8acf16e251845bf54d9a1de1e8aa6bc4990c0e162a9d4c6cd22ee4ea43a74121865a513c877881b065a0f14335810708d651dc321860b0c0e061c1e48fe1051e2e441b086cd024245dc19a54d58b1a16443088da4a9a70dd40cf8148a1df0cb487790fb289d518676f8b00816f0b6405b89a69c7b38f46f9d1891be546a68d48ac89f7f0dec7df8376a7e3053c035537f8f6e5182877d37f0c260cb49f8879d011619ac877858d09720564a4e80850d924dca9f8c613011a4fc2a68c01702a6533ea59806aa99b3f0c00c923d235a456c011809111da496aa64cc2b13b94dfe196844726fd498e9318baca8332c2457983cf204d4dfe5c68609065a1a5c2c693d108de11ac35d863b02fa074c8ef8131066e1e7ca0c8b7b16f21e9c9bf8c3194de27a45838b2915e241c46185419977a11142c694190fe64c0c36694c900d652cc80254c980ca054c0438270a95b2c5c5678b7116fe41d45804f739ee62ccaa0ccbbd020e20143a38017003250626cbcd970b155076308941ca92723644725285a5c20822936c3cf15fd41c61e78af092b30b64563463585da2c02196c9591b520cb431a846b0fae4a14410860b20e21632240c4810f4d18d619686c112b236a4a5687dd0c6a49b4a0a9063291a124c60c86070722524c00b8019247a3a6c7e18fc111a62552a56c635065a52b4360526d865a1b0431a89591b5238cca5694150f3a185a31ac9591b520cb4a3a926d0c0e36942c8948d1cfe1b04225806700d211bc0af91df003a1f5c3ee87a10c6a0f0c096836d144149b69368958a27b16ac5aa4959a27a2e9c4ac860b0b1a11ac8384959865a256436054918ac22a72997cb2329222cb2160c6cb05821b424acd32f227a5324a668607174e1a5ca5684432926005c00c92d9247a4b944ac83e10f42264aa49c74326061b3413094930a79533689e8ba70b1650541e354cb961e2ee457c54c9974e18242c5858d08d60f1c31d81ab2829531ea62871915fe39dc58a54c5962239dc57d4a07802e46b464e8019140e4b92a61c0172983006465654bd95f252f457054bf95fe2b9ca5ec33f060952e600b94b8a9774c0c04354b9a35a327400c8955004652de36b92749ddf3bbc57b54878b16126429e9415290e52d6045874ea9671d1c13086cca95f05640425433962e2d9c5c28b7128662dfa89ed32f065a10b436094ad295e14dc938879d0d821a5ca59868d0d9a0a3c89e54afa65e0cb436094ad088610b434b94af0f3a)) (q (ReplayFast.packedGroup 6 0x1a5c89f881b08d610e43218b2727322df45bc8563161a2624562513f843a36dc213868d0876164400f8e7d00ca40448a0948d0bd2008421686970d6a2df410c8b79227e53dc9b351db95b2081455f443d8fba10f49544db7843a10dc10e84270b2205546db92a90fb936de10e8db70c1241fe21c8b8c9b6f0874213868d0b2205548088db7087210dc34b93350036041c035825f16fa41fc8bd8386a0ff1e845bc93310bd2501c9b54db79b6e0874213868d0bd210b434b907f08722c9c9e48daf275e4cc48ed89c129a9476e6c0865d259541fe21d821c9b6f0874213868d2022164435a8db69c670f6c5804e19999e2be26dbc1551b6e10ecaba843722f536de0838b79070e10dc010806b04be10e4a0244e589ca13cc3c1468da022278c160801a8cd72d6459d85571651087610e81211c321a34335858b0b1a504cab98da507061e6414c808f269519ae10e939b0cd522466db87e68cd708743cb821d0d1a38641c887990bd219ac35e933111211a3670c821d0242041c3ee868d28264a34ab9468d9eae4634808868d0c2225f48ed80188d1b3d5c808842d0d2e1afc346838704d2006430387990d7a4c9a70cc21d024238647198bff0b16163490f815b07060a643cb86bf0932048483f956729c141fe24c8087283e1b32719ce19043a048408394811c660ef41dd87d700d6201c40a84b9270d38ce70c81212af238cc0838121205216241e3853d031641fa70cc121020e1f749418e19243d4a0e10e87970cd6041c0908df7043a38ccabe918d0f324e3a719c6bd043919ae35f821d9c6608740909029020e1a5c9d4866b250655e425c92ab29020114304957721a14a0e10e866b020e048471993a92902278ca0e918d2506521aa0ec107024255f49d452838c124342335d283020e048471993a9290219ac10e90290d2e11aca0e5481a2fe16248f6541d885a55e425c92ab283a55e42c4838f04ce09b4364806b031651dca409410a50738cc09081071bee087433593a91c66048481481070d2e1f742169283283b55dca3b52838bd255f49414045aaf216248f685e9071e099c136806b03160114a529410808b26344b989570046262c4c880450e325542335c6bb0cd54a0e8c690110d964a0c4c689731316264438b956e8cd738cca4c89e30cd64ea410e8121020e111ca0e957fa90e55f62c48388a9331aeca4c557b831602f2abcc59107061b42a4cc66b275238cc10e8121020e11ac22384452556278ca0e94870b1247b44f1838f04ce01ac0c3818b1036190c73894a50c2d5076309957729325072abbc61302ba280ca0853a9a75240a47198121243e099c2c6815b0b16126410e8107085a1a5c1c38bff053251dca4ccea71d2a0062a3bc98d12e625544ab895327ee0814a4c53a99c6604842c584990b1a056c90f82670d9a45dc3358bff043a55944c684470d7626549d485630fe651dc4c74e33843a38cc8149575885a1a5c9de54d596fa503ea0487e69c671aec0908e330cd60874814940f29aa4cf43ee83bb2ae6181c305955d0f4555ce2c5858d0972055403554d5a6621a5c22394d50bd22df4a048b792ae33ae466f54d5903651dc9d6540f824238cc10e940f0b16182422393aca81f53540aa866b09723694035808f281b098c9b94e33a81e0482346cf57281901160218045066e0cfc19a8992843b0484083821d1c6643b435a868d04de00647b1c15b071d1a3610e8121020e3d8c34687dd25821b2c1de84b900d555ae1dd87dc9ec708743ce86b1024240a4083842d0d2e3d8c2f487a10d1a55ac36684b9078e1624133806b0a7a062c1c4556f8f6655b61aa8cde9ec72ffc4c689730046254c4aa899106aa3d8c51e556ba31a1b2c4c6898b13221c5c5ca9550aad30e44347cb7916c62b945658afd040a374a10ec121020e0874984815d12fa4c240aa844300d6098c1c382990d1e559210ec6b1024240a422583c700d24634808858b043a25f499a9567a76a08e400c556584c607d2ab1cb271672156c55753b9a7722b42ab0c2e515f93d8e36b8f631339556e92f8afeaa9b0f6c57d51ed84de0e3a814c121020e40a48f684c50a6e49c46fdd17b1bf63ea2a2ec3db15f9501e4cd8c4127bb333c57e51ed820e0484814853d01b20384221917b00d64f741c350298242041c81484c517c245ec1c4815d28b940a6090810723da463465f842d0d2e5534225846b08c6019c034955b0d7e1adc814910922fe55841c88daf275e2d8c32e8bfd136a501c5bd5561870e07c4a905407a79a1f3ca0381d8a2132654884898ea053463465f87972ab24e3c8bf8daf266217848148a0704d20e1c1c88b7d05c650245b682c9043e08dc342954b12ce316c9e6555f83ee1992aaec019046e4ed2a1ed43d16f1556e090810723da46349c0917f217955660ad860b0b1d555e59295558ab22cdaaa9d2cb16454ed69da8018aaa31ecc66f554f8e5e4c6aaa6c121020e47b48c6945caa4f45fc04494878d960b043a7545d8cd611148bd8fa9070e0e243a493dd84ce51728f6c4b9078e45ec335838707123ea40ae874904ce098c9ee41218242548c8f68da927371ea43eb53538aae2cda8f6c1210d6e048435f91eca64f2df45bd8b7726a64c9a9c7c0870112021450351edaa4e47b4a91938f02424e6ca4385372a7249c2aa5cb7316d22e045688b032a93) (ReplayFast.packedGroup 6 0x7d28a4c6bb0d2e1e9c23381071a4e429433a91490422547c90f514992e60d544a94d3388ce1aec083899b188219d469390a51a662644a938b73170209bc10884930e32487c03587e9079a452289cc9cb0d9934ce08386bb08ce19d44ce8c5b1a4e4294a938d3309261264137913184221b3490f806b0e9e4e748a450a582ba53d45ff859328b64e74249849900d6512c00b4d33820e349c4b98089010e1d3c3668267214a487a693c49b08561b2c2789486924b45fc13781f509321b34162874e88cf119c5be44b799a61fa2233c9250d764cc469385e9281e26fc62d8b79020e19d410982152662041c699853908ce05744188311017a1e8c0808e3c88cf041c23388310b2212dc8bd4467820e05542c4806b0996119c283842b226134ce2ca858524e250744188d33278d349e49281070cea084c10a8d272271548e93885409a4f05746938bfea273547c2c6858b02aa01ac25bc48f096e011c89c551fa4e25262a8dcb572a0b157459c54f78b1a162c0aa848f00d553d60ae8bff20f60e242c99271283a063c25d85e6924b1a5c492846b88d62de2492d4a513962492a70d2710a715356a0e863c97672ecc04454a5820e19d2a4cd41d171911ae1e6846aa90317a400c91ad002e3a6c3d9956d12a5512e0db944aa8d3005c7e1544b831a02f2a19d41d243d435639990d4a83b16fca2553d5a406085a9cdc4990e621b2a9c0c01d02ba2ffc06c8d270b8a08547d45327a0f649c28f1c10720ff16f429c4e6f892a006a6c3c06923c5263e2f8898e88d73ae49fb883b08d5349e2c984bb22f620c61c4838d057e09ca235cae5150e291c500828316f5087614c83ca820f118c35b84630f3a041a090c01b02b6164a083c21d2a3e118c83f821d1062041c090801f084e164c0c1815f03561ad421c846b23ae206c3204107843a041c9c0927127aa4e04231821d098a20c408392710a6e37ec2ca8d270d2e1e84a338b7d275e2de49b5899d1b0e2dea693c6b508c520c6358846288df2bcc2ac8af088c7349c3cb84631a4e41fc993821d098a20c422586bf078e164c2e085cd003e11bc0af808d290e4e1a237d07f264e08744188d2708c617041e385930b9a22ac23783bb02b61e6c3ec81d5262a1ebc0998aa29a4f4c9c10e8d2708c52fe65b88acf27362d9a231cbf90f2e118c993821d098a20c45fc86bf0896008400f846b078e41fc2ca810723ae164c2e191df02be023404581ab290e08f432093d30f5e2df419a8b7b281253d4a124463a64e0874262883117f21afc225846b078e118c83f8595020e10b434b91d70b26170c0ad806b28ce178427a801b04be17849d793311b5e2df46b0940916da259c4c28685043e0b2416594690ec22d925fcd32710620874262844b003e11bc23583c720fe1654216869723ae164c2e18bf9283a477c0af81ab0c822044a0b94332a1a319c4d9883b0f4e541471e4bf9843a13149938831089641fc8eb85c3078e164c00f846b0b2a50740af808d035619045fc8e6f290d2fe634b8bf8a8fb0ea4574547787aa3e22418c8310876548aa0fc7c9282d4b3e9679416980b546c5c34bf9a82e4b3c5bc48318d7a0874083941d11564b04083821d283a22ac83d858710625074993846b08c6087445583bb20fe13140838bf9070e13d412f8c04a83b4c9c9c0c21d098a041c9c0941d0bce05548b8541d8b86501c03548318d7a20c2a0dd40916f940a68bd952090631aec10e8831115617041dd8db790423c22602c43b1b2236da418c21d098a041c418806b02aa3012418c107043a10eca039029264e165434b88309b6f506c0ad8db70109506e7e193fd8032500a9decabf04522bc29d9cb7d218e2b92993d3b30f2e41fc10e941d277a171c2e48595085a1a5c9938121003e109c2c9815f011a521ca0d5327843a50742de93bd0b8e041c216869727fa4c9aa0ec6bd27654ef635f93b388724eca8fad1f516314ece9d981070f3e0874262844724e210b434b8121205245c40ae858728ce4ef4a3b5407a7aa519a9dec2632ad20e1a9d9c439043a4ecc083842d0d2e048481493bd27fb49c413393fca76708742e38595020e1a5c220812120524ecc9fe933116f60e1c1c887c9136620ec9fb8b78a7fb49c436893d58b0e41ea9d9c44124e21314131826727fa45c299ac28f0da141fe83f8797276641fc10e93350b82171c9e586b728aa4e1e5ab8b270aae2ce299ad3b320fe08742f484c527aa501c9e5938708961adca2a9334a80f4f549d9907f043a160c2f48595174e4de416086b716fa4cc4a078d61137d4f5635e907ea7671afc83f53a996ba47ec586539ba4962c0283fd38720fe4e02835d06b136541fe83f821d0b060b049bc8b8d270f10e483fc21d0b0a13140839171024136de131838e843b08742138db7273641fc2c553798c0e182c00d536787220e1a9a5caf70b562bc299ac79916fa4cc42168697281e27044df8d8118b62dec21d93af1b5e4de44d7528d96522cec2ad8ab0a0ff0874213868d1b6e41fc3cb842d0d2e10ec3cd879925194aa65b19283a5062b92946cb7d16da4ecc5b1954b197a556a941cf611595450617289a0a0ff1afc6dbc21d084e36dc2c54e7da28251f26dbc21d084e007c6db8e7d0b2240449ea4e7d9cfa182483f821ca27f0f3c5874e7d843a109c2c88db7003e39f40be868d0bd2))) (q (q (ReplayFast.packedGroup 6 0x54c18a80bd0722040455982d907aa0d64203495783e61aec2358b1716e2545c5bf437d83e62de21afc3991bd90b3e0f98b0116e21aec5bf87190d2e11ac58b8bb91382350c6fc89c31b6a26fc62d88d9170a2a3c5278a0927422b3c1148fb1242a1a14344864b167a114c07c80f7194220a441382cf123640dc8b987610eca12cc27e41f386be4ad41be846b0d7642d434b89570f4e0cdc9448f291be635447a0867503e60854109939d247648fca2b86cc83e7349c33a81f304260cd4a2cc10100854a265c69101974229526a8cf2926f9255e9d0899b188244044ab8b7317022cfc38c87e726aa3ca4a354957933631044ce8c5b216a4a24a2c8e810cea085438b86cb092601ac1098d270bd21f949cf8d510e325074aa88956a8b31b548da4d519a4e19d436582150426124ca0e8d51004544064cd8c41280e2dec4cd8c41281e0f941f19409134636d434b8b77207e4404a2c8b6ca203267462d900b134636d481f899b188238144d7875f09a60e8c255861f2202246448d88591392213aa2cc99d18b6402c1f283e31336310436e8a4714022ce42f88a0b16ae216477d8f2922e616d4593435f88d62c6495a93a10d7642d434b8abd28b21e9c1af8aa116122e84ab7c559160d51665888b150e3229ac4f290b50d2e26744d1899b18b636d462087e70bd22c4c5848d0f14162c34a2c86d520361d7aa2ccd270cea0854109923f283a25242498d51aaa201aa1bed2b508d64e8435d90b50d2e35441be87a706962e8423790b50d2e2e843d3834906a53d0633486f522f1264e06d831a86fb4e84a2c899b18820df45b98b811e822c0a1bec99b1882264ca6384df0fca0df457f94858e322bea1bec71713362f14620899d11c6316c1768ffb06fa1b5484886f7135e059ca9194850e321c845648b25069216cc1f48f34a90b2b34a268b6e86fb0bb44cd8bc5133a238c41d8d270cea1b343659499042a084c12c8d8b09260e441be808700d604dc06a80bd062a03ac19b8ef29327266c62089a312d636d44ce8c5b17721fa43f38abb144e27845338aff15f60f8c7d89025132638144d7875f09a60e8c2558efa93272bec57f8a6713c2289c36a86dd1a4e19d410a8213247e264c24980a300d6059c4288f71105a432632586829aa32c645888b15157a2bbc864871918da1e9c3c889a3133625ac6208bc51aa1516658994f129094ad623586bb27f64ad413c8f2921e54ad634b92b483e70af40f9823728b14ad6a768b110e322af456b83550f4e266c62092b51a1e2c347948559272135465158a6b16222af4577871918da08a48dd83e90fce192c19386890aa6136c6a8556d8306164a8e4cc9518b63fcc8e48c1ea9e350244cd8c4129e155a6176944caa470384a91555182a61632a84cbd1131909360bc824ca93323944e083750fd234e612c8d3883e707cc15e5481873e0b9c1ba508f8c9a423a42dc22710b52f5e5eb8306a89716f46c254119b0a2ab2864cabd06922bba85ac66708c511ae34b80450daa19a435d846b0dea424437b816702aa5044a259365072243245b88b7f170e2e1485a8acea1933ae49fb899d1346269c62d8c951b6a2104a408a971422295c5ba8b8915a62bb45c187cf0f8e257416c8f2309561e343b0840f1e3e0ad438d90c8a903268c6da899d18b638145b98ad117020b6438c8760a8971724a4c541182aa45eca2393659c520e3299dc5e9243d4ce69168db30f662dcc5818719248948b63f587e72ab61c64aa6446b8d76011433486670d2e11ac916933b0992130c5bc93391e524d942a05339a6622df45c693390bd2503ca8489c0a6771c448bd917d05220cbc1c3522d88d61aec02286670d2e2de4998922d0e221324261853916fa502499d85e9173a337a916d33100d248b41da8291066e0e1c1e68b7d0f4e310ca03d4090fd14e26148838688d71aec02293310daa1a5c5be940908d61c4426484c316f23ae466f85e926724cc475c87a719be267462d934d26aa41cc9d98bb50c3e2b7a235cb7d08d60a4414e83869c6738cc5c3531da4e216320f7c3f307de0fc400b81eea29305541e550a5a8222ffa0f7c3cd07e20fcc8ad8c9d1f863f049968e9a808b041c02281ef0cea119c73890a51a4e44e44558fff077a01ac249918d2a4d44e614c945b280e3ffa852c76f227139c69c487d683df07bc5bc448b87da0fac00c41ef808a041c33a84670d76178434b89cb1ce208440f788ab267a1f741c883bd1d720b8c03587a70a0e269c2658841091624941e68b771e462b2a738c67508ce085c14c8d338fba3c242e08820924b0e3c164815b0031119e65f82151155011608386970d76119c4928e711a66349c4c5815d214a277ca438493008a4e740dd92e49ce339c44ef94870926162485e8045808a44c68bd8388a17b4e740dd9468924b45fc137892509261264366821100d61d3c0aa939d23d939c669390a5131934ce23386bb020e34cc33a82150426349c89889df290e124c2c1917b22ea3884a088e711e5242f2898cd27214a487ca938089010a021ca0e927109264c742f34d3388ce1aec34b8d3313be521c2c1849b008a4e740dd8c9d282200640118719290101164ef94870936160c24980452afd34ce23386bb020e1a5c8a489a31a6625ac3c48db30f662dcc38c8685043e349c85295271322124c24c826f2262) (ReplayFast.packedGroup 6 0x2c3465f92c11155047e08f9556a84f158c5aa523b8dde041ca79411f823e0d4a716c6e30756381208fc11f171e38b459050bb94de158c53d48798f6617cc2fa8bad109e079e2d883ad0f91047ea788081008a53c432285e9132626744d38c931082354c0f382f910f2047c9e24227844e1c9404e4f59879a51bc8bd83871bee0e2413382190e920c6279dc9a7108226746499426848712cc32e411f8a1a53cc34b811f048521e61ad8247812e02547ac840c823f267485f899b18821a5c4d1896b15121ecc32295010c3615bca3587e918fe1c5c2ac90bb13b60d6c2f481a5133a1a5c32289a312d654044d38841134a21e44cd8bc50ade48ec08f422384ce01aa08fcc931f5e1a5c3229501186a316c5f8840d0812213c42683991212088c79d892f10ce02a4051800b08aa1a1c12082470cbe047c36a8b09154a5544a0e806b03a21de2aa8c267096a2f444cb54f38dde124c2df84ca9eb3025c04a83cd07aa103c5358391070e37dc1c4826702ba50748d588ec8487267485f899b1882268c4b58a8919263ebc61a861b0c8a15bc121835b0f66266c6208c7f14de268c4b59501163a180c5d6884f117b269c420899d18b60eb48e187c8848729bc3d98645134625aca80899d19261f940d3809d0d06136c7ac88631202114421a8fd9048622f285fcc5b19261b8493a84af135d22f6537899d19263ebc61a89a71082316c7b88435075a3f64a0f824129f1079e34b8645134625aca80899d192630d46328c950ea653ec0f38aeb165a4ee41aa88bd213a36f43308723096210c485f8603167d079e34b8645134625aca8081e729e5540601f803d0d0d079e3d9899b188215bc30d946b18fe156456d8645133a324c93e8faf186a268c4b58c5b040a03a4330884f109a2144218890904463cec0f3882ca8d719144cd8c41134625ac54487e5034e0274341803d28d553ee53183551d9953ce4cd8c410d2e268c4b58a890f6626746498c3518b620ec3228ad9145e476c537835521fe198491f87e5050553c60229552a9df1704a6cc817107146ce16991b2a8d7136c85d40e9876203a2a2bc6390de250724c9c0451b5e264c5b1937d287a26746498d5317422abc83f856916ad354e34b842d1aa6118aa27c84f09fe16c40e4862e91d70a3447549f797e227daa13d1a31355088e006822308aa1a1a93ec4330dc2197291dc2290d0e0ca42a981a524751c0e2e088170e05264e0228daf0ea61a5c4c987bf150e291c5008b6316da2b94565909d040a0d5436a87a7020e267464a9191164e49ee10283550f4e267464986610862427425889a312d631946de89a71082266c6208c95117a1c8c85f83df234649f4373878d12ea3d5442a50bf86aa21644b886e700aa49ec17590bea4fb468c373897112ea216442a89db1f2f0e9c20448bd840a0d543d3899d1926198421889a312d631946de8c95213a40947cb878d1e3e49f445e83069f2f0d543d389a312d640943418685133631044ce8cdf0fd2136c0d38f591e5e3e5c0f351918b8e15043ee80bf23214f8e1d3830aa76706ac0be81d2a58f241421a52b58b7a045a91fc7a7133631044d1896b19be1a0c7248f590826240421a523b8ac6218a4c9cb7b0d2e01149fb899d192a316c6498eb91b5e264c5b18ae515964ecc96383a9040a1654216906992960c2a6dbcc4f0a1a16f408b87790ee606ac0be810703a611cc092853a93271a5c02293f7133a325462d8c931d7236bc5b18ae515962c9c9d992c7075208144abc533061522d61aa89570f4d07ce1ad835d153501164c98b8716ea07cc85a86bb170636dc37980450cea2c6c0fb8c2d15da49bc45a8cf29b6f264c5be4d3381b21502616cdb72475264e0f990b50d7630b44c986f30cea41a45b88b7f0e322b3c58b8b7f0de634cc86683d51b6e271ca278ae8a0d342d40f989930de619d435d8c2d0d2e41a291dc21511563ffa834c6f31a660a6445587d710423ca46db89cb27221b3438b95009b6f0a6437982131832124c91f499393262de26d1c8ab0fb9264e4c98da303e642d46db89c1107641a463087070cd21c24a9194ef22f141a635d81f31a6630642e587d710423ca434b9502a06f43345834db7985a1aec9e993d7280d368e35d8c2d27c5264e5bc8da30d7630b40f986971b6e318433483c113262c4ca7887a693270cdc4c9834a9b6f50246db87dd072253ec58994f307aa271c42094231e832bfc7918aba9b6f172c2e08c191b6d368e35d8c2d1b4537b658a8bb915fd368ea0493d30d2e4dac589899b1882368a616c1f3216a011463086690e1230b44ff952301b638f26eac60b0b1930b60f980450d761bcc36a869716f2502475c87a7134636d45bb8d1f159511ae37e85c1185907ce6ea81f308d61aec5c38b750d2e2df46f68b411e820d84a134f41968242d47a08675042a084c91f849300d6548c7d5c559165d37b65698b8916361edc5c18b8714ae284454b8aed04f20b9c1aa839f09023ca43d39391133a03240618c5b192a1f1c40686dd0a5241a47d54dd58d7607cc2358b870d2e53624abd1c913390df62da85b310990b3e2c98183212107ce23581f3162e2e1435d8b7f159e255c4e38841059e0cdc1cc8dd4859f255c4e38841059e07cc35d846b162e07b45748acf06fa2dfc85a8f411a4e19d410a8213247e2634249806b01aa)) (q (ReplayFast.packedGroup 6 0x31fc3f487250c9e2eb24c9cfaf175238b20f5cc9311c63ebc42a884f116e2eb40d0837903d60dda4c4cb1707321ecc3228a8f149e282434b856f2a2654644d989ad09be1c946c0927d167a180c2888bad118e244417a82f3090e20a46508431110918868bd862117fe46ac2c5898d093209bc86a838d02b63f0a310d41d04ce2f448cc838d131a161c8bf411f808a1a5c4c9811f13122b1c31086d50dda1bc470e8b6926861ecc570835510d71e9c4ce8c5b176918864c480451326047c7be86210b8e53bcac0958928c918860228989158e2d8451f8a7f023e148c3a9869716d2478c3d98b531b6e2b841aa87a7133a266c4d38c5b192a31044208e150c42337c65b87eb0e4a0f7c5d68bb50752431c43589390b5e1b9410082d31e3e0c2c4e991cc92af49c490f4621808a1a5c4c48ac71b6e2b841aa87a7134e21044cd8c41133a316c41d8993023e478c13c8b0f16a62da43d98a3f14fe27e47be8957176a431c1ee86210b5e24ac43c4db79312011408f91e3020e2e8472c498f84ca4d8a4c4c993023e26242e386ed020e14e24c4c993023e3df43a98697131e36dc36a86f10ee61dd470e927120d24d0c4c48ac916e62b8c1aa8d98931301149a186970c8a26249fb8bf51aa54d9e56b909d15794d0e938923f81c214f2834c643030a418a6dbc98f1326047c34b810723c636dc5648b730f664d0c13c8ae3162208141aa87a7133a266c62d8c9518821fac1e6923f075241a29a1cb55020e2e842b48aac9b6f264c08f91e3020e263c0228f7d0ea61a5c4c44c358096095a4c4d3431312276450f8a5f15a22b142b48a9b17424fdc75c95711572267441d87230e4a0a0c62d90bf07be38b470a8bd893134d0c3228523131209e49fb8eb92ae226744d1899b134a269c3918725192631944b58c4112a2210461a94fb2a021fac1e68c95192619141ef8bad10b221ac49c89191b6e2d7458c8aeb277242747ec958b09620bacabe86e70722015416990a913a603326dbcc9518b6324c85f8faf109e513c1d68adf0f9208140bc830a93134d0c5d08081133631043f583cd2afe26246db8b0ca6871e343d98fa1141a2a4c568934315d64ee4ac5534397424dba91fc59524e21f241339366931f264c08f8f7d131e17a43bc93509efb1bbc249850908861714265498f9326047c2f4898f0de249c498e87490a79263e4c9811f0bd21de44c787b326a9263e4c9811f0bd21de44c78f7d1589263e0838993023e17a43bc8697131e270441d87a706aa4a24528498f931e020279dc56914b536de2b48aa0931f041c4c9811f0bd21de434b898f1b6e1f94a294db786b619144d1896b2a0226746498c35134e210441d87e91e761c5c93d8db704f24d0c1418ad69b6f17a45d0923f0b2a36da93dc095012e103291fc58d235634cc2a0949d271936de4d1896b044e1914a80899d192630d49b88c5b217e319c43c8b0c931f0d6c4d38841134631944c980450d2e263c04a809729f610348bd83cd2af9263e1ad8697134625ac11386452a0226746498c3518b620ec4c9811f0bd21de42918957079a1f94abe917b26aa3ebc85f923f10f23f641028ade92af264c08f85e90ef21fa438b8957131e46ac5ff921f096a25cc1418990931f488493849578bd245ec4ab91ab17fe487c25a898f2aa1255e93882672b0e1b3a3bcc5bd189e045c3bc94d723561dcc3b7817d0356041c6db81d3260614ec0698046823f047caab424792ae198208fc11f008a264c123927b164653bc9b65589a5560282a32c279161d49eea77927b28c953c600b8fc0a4f753bc376810728d61efc3a9869724f61e343dd94f114de27a4583958915b2476cac5c645213a0d6c040899d192632541818f1f1fb20e9c2588f36ab131bb460c95810faa22ac3b782672b0e49caac2c4d10d0549eea35927b2b09561e2c3838cab0b02044c4899b160e31043f583cd264949ee3228081133a268c4cd8c9312d6310461a9501217649eaa35c6ed092614242e584caa4f71fac32286ed0f7e1d4c93d946aab07124c28484caa64b55f49609324ab0330643ee4247808a554c1238352aaeb40d477d4247848e2e32a79c91909fd53c62b18fa09ce74d643c182b70d9d091e1ad8993008a143491d811f0d2e091c30586071ce63f765378f598ab229ca739c7a71336310474089a312d6089c3229501133a324c61a87531eb22cb458e8b070f6642fc7d78a0b19be1fac38b83cd07be2eb442781671c3a01ac1338e7320f53d6632287a7134625aca80899d192630d4a78878d27421ecc93d91ad15d609b48bd8f59070e3f741f58b02a9e319144d1896b2a0226746498c35133631043f594f11f5e53ca123c0450d2e1e9c4d388411326047c1239574aaff45ecabec389070e055411155758d2e1e9c4cd8c411d02268c4b582270c8a54044ce8c93186a143491d9575165a2c1c3d990bf1f5e337c65b87eb0e2e0f341ef8bad109e059c70e806b096a41ec133815d17a22652abac6970c8a1e9c4d1896b2a0226746498c350a1a48ec3a995751f5e53cc79d55758d2e1e9c286923b0ea653c43d993c2a9e3268c4b582270c8a54044ce8c93186a266c6208cb70fd653c4a79cf5924f62baaa78cc5b217e27da08fc99329e2047aa13d42716495196a328abea8d7158ca358adea9e353bc5c64fa18f763e82a35c3cd07aa) (ReplayFast.packedGroup 6 0x25ac6da871d013a0a943b04bcb81862f2aad0c1970399567ea468540ab371914acd559d977e17345f387daab37305c5e5865cab3314f429c900d2611565e8ec850f09ce1b2aacac2672331564e2e592ab0fb1564629c8b8c9dbb0574044441d8f763b72155c7190c8a2ba45278a09162e1eec1ea82e7219a27044df88cd1a8623e44718ca7133210749ff8375016607941558833114222dc1188fbb1ac9563e2e587d6ab1b17c4922558b81ba418aac4cad92b0f156456d5575977e1f72ab8cb590ac62ca2a4cc7bb07aa0e4c1739498aaa310b43324e2982aa38a40f555178ad22aba91bd23722c1544e4f3895688c7361406f8ba108c649c2a84ccbd16b153ee5568561166d538622194e08b73016c4a185b8a9df0cfc67d546584de07d2a2bc6dd0b5e26ba08fcb550aba2cda022c11f008a1b02a27cb812a2e2c629d1c185030e0c529c6c5bf0a0e18e292acb29197a2cb26a9cb3b197a2cfa08fc11f008a2e1c92a8ad316d62dd4322869706b61e9c4ce8c931aa640849c6536d9b3e1f5a92ac045023e2b4c5c48b6b16ea19145c3936d27260d6c4d9899d192632546a9925516be4e5c2b48ab717422bb41d4820506060c2c3c680bf1a1334246775255a0fe4e8a231d25508c55116377864e8be708640f885f2a83f087c987538d823e4e8a9b8c451110d4dbe70e8bcea6db011408f8b6b170e4d9641d9392988f19846238d64a6c70afc1c45359853645e2992c25f070d4c162e38ce910721f5c6488d9f03024c12976d379279d3e1600d8f84a5bb38743998eae8a57324c64a852b125d498e47c8511167948ee95587dea4470e4c1a88406a4332c241738adaa2ff2c341738ade9ebb3a9c8e6898d0de2387424d92711eb944067408ad6a1e30e84aba50bd8a1648ea834c5af0dc226ba3bac77528ad396604e82b10fd10e8637183a11c0938ee8da8b129b6f00d41184c779ab221325e7d39b179e00625fcc02125b92f3e399930293132c344068ade8ef3126c4f3470398ce2c42327c49322fd17d6a7a9219002d17ce0f584930da1107e91a806a83d7488c035411f823e07ac71d841e89cb30643ed441f823e2de408f841f162e2e1402281eb0daa2d9c5b886f11c3a47f40b38b17159e17a427293430ef209e2272cb8516562c5c5478a09132646d44c489ad0b663104427864e883f047c5bc811f170a07ac36a8acf008a2d9c5b887530de23874377841f26862ba42728d5c883f01145b88b67159e2e142f981670f661b543228a8f149e282434b8b2b0bea2d6c53285ab13a6107c4d989ad136e213c6a18c4112a2246c1138cb7217917d60228b7116ce2b3c5c285f302aa1a5ca0e85f515d208145e78b848beb45ec9b245f382aa059c36a8645151e293c50486970bd24c74595943316b617cc2fa8a6513a6107c4d9884f1a86089c5d641eb823e07ac5bc4621923639620f5c1eb020e047c567804516ce51ac31087030b8e1f74ac0854115d2062c63b806b07762c5a381c11f165601145b881eb0c42041ca358acf16ce2fe458b8c771d022ba44e08703183256043ec88d916b622ac3b78dc3096a2c046db8565156536de1b0831506260344146950897f3011408f81eb020e51ac6db8ae920d22fe499281bb07d64e6ca345069823e07ac022810728d636dc5748bf922024c925fccacf069a2d9c1028b2b16e22c047198bf904520b948a788d7192a14c41834db7983256043ec88ab0ede099c25a8bd11b6d1886a77934883d7047c0f58b7889cb2ea472541eb808a047c0f58acf16ce2ba4102906921e22e14083947d069a31dc3108b1723c6498c9e584e50c2e06ec0ad8e2120f649c41e5818b0a81139640e84990e62140c27286cf05164d62931d10129ea4734398873328d2056c83d931ca39b3a9c976898ca2030fb41f5946909321cc4a2286cea1e317a43bc9348a17b2eb427f89db0c5d41a60f58045023e2dc48348045023e2b3c5b38ae9040a2e145b88697179f51f41a6899316562e143d98645151e293c5048b3d0a2242f43d98645179e270465b8e72979f23348ae8f6f11f20c2c21882eb179d41a65678b6716562ba45c287b30c8a2a3c5278a090d2e51f41a68b3d0c02180c2889069217b16cc93e8ba9283d41a64c982050f66191473988cd1a86457447c830b044e10c417580c924c539ce3d989b3050627de1ee89f68c432a3c5278a09160238cc6b288cd050507ae083862103d5221639184530d05188683f910083d7047c0228b6703d62dc220fcfaf0dc6107a0f5cb2b170a1ecc3228acf151e293c50486970ade264c0f58621162e47f474091fb0dc227044df85b51a86016c4288913167a221424384d70e461a0a442c6450a2224bc17a82f3105a10c422888848c432b3c5c289930f6619143a986970c422d6c2d589d320d255fc03484930a1239cc38b87310e661f9ca3489bf02b6316c8784e73903a39ca834c5ab0f662a3c5278a09079a1fac4e089bf138a350c62d8951044e2fc402d884f123e3964266872300c22c047e1c3ed07d651a272ccbad09fe071431746218a1a48ecabf86210c0e42f26dbd199131907ae0f5850924764d220f5cb85165607ac9a449d38dc249f420fcba914c907ae2f489930f662a3c5278a090d2e188458b83d5073226242da85b3109e193c4e089bf1a86089c20f81ea8c9f0f543d98a8f149e)))) (q (q (q (ReplayFast.packedGroup 6 0x30c61c98ae6870b171c2c694152356162c0a78493177e5272167c3852b4a0b3c6a8474d811a022c3a64bf991160732167d5a5070a0b3c79493c4859f01141678747070a569400a8dab1e5242d434b879f131222d45fc8675042a30c245ad0910d86170c45a4c31a6d62e544ce8fc126d62e542ac8c309313006c00b93fc859f01141c295a51a220b3c4c44d11a16a022c68882e38dee2fe2167c045070a569400a8dab216a1a5c3cf8e390daa19a484886f70b860b3c2c5858d0d8e4f440be818102a64a1ca6a83190f4e1fdc6dd899d1346266c17194cd2762316c64a8fc112d62f1415082c903b646d4a64821f162229ac55e8ad715de2fcc5da911501ee32846944e398cea1b2c3668d110926126c146947f283a16326d5c745093256a4a0e858a9a771d1471c4bf9a83a19fc2c548b5829e163a1c2c385171902ee05d8d3b0b2612ec2c64385a542005445a93430e9a0b1404591d32732569485a8697070a17142878bf9093e10a45bd9431136620ec77787a71b560cdc29f847302460cd29a1d2a12b4a02342768b8d17f342d42c993d10a7d22d65c6935d008a569485a92a10e8a1d1c38b80150d2e22d43cf8eef2a0e267462d8bf90cea362c36884932a2208549a155119d3a54427e0cb0923922b6a45ac385247a005c9388fc11eda22d410a8e9a97f31b5484886c30f8a053c2ca858e859f126c8d582cf17f14a869508b7b2b4a42d4ad693c725434a845c6547fa606534404352a1808a00543cf95a5216a208c40292a10b2a56ac9cc9425136620eca3f54318b2a50c493855ad972e56ae2e4927121223db414686cca8631f1436a8675042a50c2ad4c49913cd473684891ccab4f0e4c240547f8d2e1e9c9d5833708c651faad2c0150d81560ea11915aaaef2f7c14783c8aadb27e453f8b65161e496c57c551b835a06dc09955138dae46d2a50c7c50f920e648f051e7a6f6479c57f4bf789262fda777c7a72512294419f8eeea92b2ff44d1926ea6cf4d9c5b840158d760052a45c3f329ea0212a44c7010e1a055498e5005835605f480254818976164aa35cb07277a3ac457854058f6e5202950c58d0a8206cc9e851cda73a34463668d8b0ce900560228d11254200523b9c8ab0e0a459a00acd11002a01143b98db916f2435470e815514053d766dc873d07e23d7491d95768ee700540228d1128d653d4a0287730ede47345bc546b802a011468883f107e651a45bc8499283255b45de52398932544a688c015247201145bc86ed1a21506670e939aa80b20143978b78a6cf370c5805239802a2e1458b8b71008a2de4397879f16020f3c1769239264f0e643db8c5b11c646d41ba86d5199148e646b8dc3159d479e176892e946b0d5451a4015802a48e402291e70c124ad2967c0f919414b1600c801b12a9005600a937ca5434a8445587050776344a91dc585264d48e6022881123cf0054a8d4d9795ca0ea4347431f8d0e0c7c46343f9811a023c39d83f91009345e802801b1a2d1dd6737849e8a77005c00d94c0802b005437880450a761dd430494328eeb2e3400a8e1d0a760554022872f0de21bb436a87750d2e17244ab8bbd0b22184cabb849b190e46b474d801906a225546cc8fc0990f0fc475380868a77005402286ed0daa1dd434b93f7133a316c29d91b513131e7c199453b961e2c443229366878b005c91e8e9b29123f021c2d4050b19005691d83c5260a0054022877524760f141c289890d1a184c5e78611020e52545e7868d010e365c29d954e93131cbc5144385808a0f14967872f247620143cf939d24721b341fc91e709360e14a4e85bd24e212d40428a911b5525ce0a48c8705b50f1602288090eea25cc1e2923b020e1cbc4c486110c262f3c10d8a290d1a52547be8087258a01ac29dc0d70a754b1613092c4931348ec7be8973020e0114397898923561634a4e9405a7a215024c4c6970eea4fdc4cd8bc5133a316c75c8973008a204440485950f3e0ccca0c855d13114cce05c853e92e701144048015a4761dd4022869727ee3ae4ad4899d24e2487c64a95770d1a184c5e7897312aa254c4c883a900294b3e03380692a9d3446a508d108d1b126c346523b8eea0114a45923b1a2322ac688523b8eea1a5ca45923b020e0114a02958300d64b3c30488110a1a569431f52cf9d724fdc4cd8bc50f3e50646dd8333134625ac4ce8c95259e53a4999934b2a5a1edc2ac8551157d50162ca8697259e48ee3ba948b020e0114a02880928d622ac91d54058eea522c02295a72a9e0554a024015802a2862a02c72f0d9a43542c6826f0c265012ad3c045283a390c397939b0d9607bc25d957ca9170114a4594a180ca1cbc3b5828f1a25522e02294a12b52361cad58d978e5e12d4034879f1b2e4e6c36694b30666126c1c295a7291556ae02294a11b0e56a41e2872f096a086c03492c504c21cbc3cf87f527360ccc8d5858d293a522aa50c72f10221434a5055a9808a1cbc91047758eea56a470e85c9247d548e0329522a6874d0c03555a98eea041c83f8ba11b55569e30988049003319c584438590021e7c1c2858c8eeb1dd45c655a387e64e9c00d8017132942f66338b0c8eeb01143048811217a1dd4ad155a582fa1632ad1c8110e5e18243cf880524724e74366849b070a568c2c64385a93a0e141fc55a3a83a0a2c2868782854b) (ReplayFast.packedGroup 6 0x48d63cb952b2a0e1e5c92a952b15460d9c3cd9235026e57145af8af7158a0e646f094931b8557162d5839918ce26b447085571e3237845795235a46a1632a95ce6d160e2c8458e8b2f07aa328ca8ec9c111b21e6ca8e52558f2e5722381d255165a2cfc2888b7316d2191458c87031dbe1e5c5c493a126d2513c4e088f905da54263cd8b02a6d320643d895c514c1495692a952b166a14445b08b0f073254245b287b714fe27e4381856f26d2203c5b595a528e61fa49049519138226fc36e86df0b6a238c41a8855110222dc77e93fb91b20bb46f088f906ea3f6c6c6822f24294da6a848b6516c23b7c3d893690f2e4feaa95d5092a562c443cb94aeaa575424ae68b6f0f3654aaae9cafb23622b22ae7c39905ce400a682c2ed06863412ae6c79b2b994fee1b193faab9b19143db950929aa1e5c65e947a878f0f1c238842909d2118292ad509164a2c8c92a8797165d571e58495bf8ab62a82a84c7032a123b7cadf95c590321434629863902563c5423c8425174d56fe76f8a619032143432086390312074c0468a60ab7b1e1c3c286f10ea1542638188192b790e6e7fd839b06ed495ea668b24a46b164c6c384bb24ae48d42f347038f2e1c0aa3fc2ed1e8e370a381c70328fe53a65ae8b5316aa54245af547fa8fe4d4c592547f97161c0ca3f8f18a7534954591513d91f20a0a801c34f018e23a680182828e074ea43818b0d16be2d747d18b5516a619141cc8b21166614443cd858d15ee04dc17688e91bc13e0e2888f539d0210744df4ed391c63e0a381ced316e62dd489e94e70e0639b44d68c4119462cda769cb8b27523b4ca748f730f36163409b8f529fc701ec16d4ed3a75257143cd858d026e3b4cadf8b1a9da73b4cae3839918ce3f8c6f04f539cda16ac9a58b2f20e20bb48e283991ea5570605c817f01c94ea62ca856f2b8257345ae8a3b14f62d4c5908b0d16be3e8c9d490bd0c8a0e641ea951909be26cc4d6872511c2573c17695d18f362bdaae7c37711f206842888862ab831654ae0432d91b20cb2ae6caa30b2a571476995cd06ce09e2ae6c2791b0e495c76f8315062606342f384c9097613042c993d1011a022c6c586d10ea2572e16f8780ab872b6cae18aeaab8b571458355c984f23b5aadfcb8916d62c147c68e6d2b7d571e2ab8af2ab8b2cb45978b1d2b8717c48fd55c196222dcc5ba935123f556fe633864505da426aadec7b11dbf3b7c16785c70a7a163429c817f020e2efca9e4f3f959a2c545b78b6515ce3cfc1c24d5195c2378c55c466b803e35442c942cf859e1e5c33555b583021632335c2cf0d7a19aa9bdcf09216a3062833c1870c7919ae9bd866b059e3b7cac8881520cd5646ac882792a0f541c58455918ea64e429bdc2cf26f61afc5b7537b8cd60b3c35f8b1517062d945738acd26f61eec770c6451dc119ae1678edf271a54441678edf28e219acac88b772b6a4e3640a8d19271a3062335c2cf1dbe51c491b88150cd61e6cadad5b5163656ee5878abd2a922bbaadad5b516a62d7c562954915ed56d6ada904595a62b1c8228abb0f761c6486686451de956d6add95b51682552457955bb96d64cdc57c95b98f760bb411495b78682352aadad5b30452370c46d896b194e3c62ad9c55715e151c64098f91115630a283bc55716a93b7e16786bd1dbe51c4588959115f62dcc5b78b610dae41dc56455af89ee42c2a88cb2526a62d5246ac8d5229d3b7e16786bd2a223b7a770c2e71dc15496102834d1fad3b7e76f947127f5293619d8a4ca7f756c49fd94af2b5e54945b555b1a9da2e0aad7ccbd03da2b82ad6cb810e322e22ad2cb650e322daaa5ac08d2969565e2648714aa5323445a04edf859e1af416787971dbd4da6a948b0ea243011c04491209dbf3b7ca3895912b2e2df45b193692a95565ea3882cf2b2e041c221871505361eb48bc5597a8e20b3c83f8ba10a7214fc02685c524e203643d695a5062645e414795971a4e1b44239849908c1569614d820f1a4e4e3aac8c79b059d5336a668b06a7bf00649ef4edf859e1af476f558f821602f2a99c293052a0c6276fc2cf1dbe1e5ca388b89059e1e6caa555118f2e0b3a76fd51128e22d9458782cf158e0e6476f8efcaa230b3c3cb951092cb25946a65511859e51c4a8894afa95e2c6aa88ce6d0c8a1e6ca3d8cbd29a94b1600b92c4aa0f155c58654d5959a2bfc8f388d71b8553365948abf20ea2bc2a57d533162951fe7718d5324aa32f4a3ac55716b151c635f82cea863351c1945045a08a2b02a0ac9b31c094ff6a388b06a76306b432052f78b8e0ff285ac7072b1d0b3e16790b516f149362c5924d0b2542d6ad290b5059e2c5c00a8b7f16e2011497b86f30cea30b45748393159e3b7c9a1c79f16014bde1678b85002a52b402252a1a35652bc2c64bcb81922f2a943cbf71489474e5808fc185da1edc1cc91b5079e4bda777c2d10e3a35d271cc709042219d26a8c4ed093d2e665b7838595fe370c566432d96da2bf46e18aca859f0b3c19680451b562e641c2432d808a0b3c6d5832c870b0e146a894752b212eee0468bba892b023400f849502be164a1c2c2cf008a0e146d5c5c110160ff21c2c3851aa2162c36181072b2130e620384090546065461c4d51865a0b3a694d58109261b2a121c4af04853446570864515c50e1616783851719)) (q (ReplayFast.packedGroup 6 0x26cc47c8dbb06ca56fa28ac05f1a7218242f48515102a17043eb851720a63f6c0f68f8ca0a71b543dd93d30de62dac8298ad29fb70b9c3ca892f11be26fcae4879b28ee3f6c1c255d58f621e6c1b455c995a61e6c6e18b049fb71c643f84517902a17043ed82f90fae0a741e181871a41145602f8d390c12181c30585e905ce186c2b7839b1fb629cc5a089ed14662cfc3dd91fb07aa0e4c2d985b51d0227044df88cd11f2316c47185170a2a14a47fd8375061221440ef882ca7071f343d84fdb8a220b9c7ed839f0f6e231c49789ad119226fc8da93830daa336c7a98b830dae2dac3cd86bd2baa2c1266dc8190d7e143466d439b85ce29bc4f48b2f165a0e4c3dd91fb07aa47f474084b3137e316c471839aa51f155c96c4feb802e006c7f551f18aae2d727f5c01913293be619c8d65060a07fc77c4fdb967e3e0c5c44dab90261ae47f54d399dae0be43cb8278873b130c28742ab8f7e3dcc8fd8b4080bf57241e38b7105f2017c2e082ab0c8a2d9c5bc846b0de643ec9f442abab92017c2e083c7162e2cf4595851116e20aac5b3846b16fe2de437990fb170e107438c89bf21990aaeae4805f078e2dc41ce82ab1b562e1a155cb7f162e0e4c17c80c505550e762e082cf902e045a02fc3c716e257745bc864516ce19343258b17170a1edc59e8b2b0a220b3c69c8b7f23e23f6c0b380c90b6a2fc484889b31246233429a805f073947c6173900b13662334af44fdb96fe2e141c982e7149e2a3c5048fdb170e1c6490490cd0dba270446695e69fb72e143db839305ce293c504856f251e16cc67789b3135a233446c88e12bc63f6c8f855e3912e57944164fdb90fe22cc7ed8fbea51f2e143db839305ce293c5478a090ade579c41a884d119222044578bc511c23efc7ed91f1a3e24d0a69cc3c716e257745bc864516ce19343258b85162e0e4cae482e71656293c5478a09059e1bacaf195eb170e52644668d390b6616d4af34d3987aa546469c928eabd71bac1e38b17059e5724af18b872932233417395e99e3e2b3aaf3c84d10a2209c44b95e581860c14184834d0415578e37595e190221cbcaefc50d0ef957761e38b17170a1edc1c982e7167a2cac28888c7135a2324633852f060a576e1a68aceab9b0f4c9f355c9878e2e32ae3c6db040e305a9fdc3e127f5309634e8c24a0070ea480140258d3a00928b9d00b22e54e7e3f0939e9b330d346cc542582b250920b2c01d02c930ee1ad8c3a9adf1ee46b74e7f8b8e39fa2d4c61b0b514bee0dd92faa9a31beca3352c98a264b2242bc2eb10ad506e3a9941a99974c1c6654f91902e3e446e78c2897630c9407c80f7176126a68ab89a89eb7137c7ad51f98f7247e24fbc7b313ed4bc61a792f0804b455c0124ef7a2ae3bda80dc0992035421e3d99086a973049c29c543b803652e28b9c7b722e538a6714806a8beb05742fa53299cbe4ca2018c03d006136663548d98a2b3025c8ac4de5a2ae379246ac33911a94486020912086bf1edc1af54259a765342947c2e728753a36746942482cb4a3c0b2528b9b0a4a2a9b0c65126c130ee3538c3a9e971eec7a54eef8d323bba152c699054939fe73f9020940f006c50352fb81164bea8ffc6c723fd499e034926680bb09bc02e4a898d362a22062c2f9018908ae326822a916b182c45a42278d3a089a6fdc0691bf554f629b953c98ab1ee462a52c98f6a4b22883c2e7220d47c617291f090af145c42b509586de4252adac5c929c54b7603292dc990f1d1c643541b8cf2506a9bfc2e726fd50bea1791aa99871edc66151f78a1a47da7fbc3551fed51de1b794769b5718246d5522f811e48ba9d0c7e12741451621391449e730a7479c55b1812a025c20755918de619c2115c71d04561a12a84c71d00661a12a28c71b1759495e1ee87250fdd3b56375939a8e07029c7df43c78e060f1c40a83fd8b820ff21e3d2571daa1e5c3818edf2a1248dca6a8aa306ce0f1c45587d30fa20c5418980d1051a083c5e886cd010e5142a84c7971daa5644ad854d58de630b43384f4b87aa43347a593e6878f162c8ec83c6a7cb155c56f52578e06495c40a9386a71b205455152578e06495c2e0938d1a321f5c14e95b50785495e76a87971dbe2a8caeb93e49dab1e5c381881328e23b5441c85c12b913b5638188131daa170468c87d72b6a324276ac70328e21e5c5ab82791da948d6ae38b069fd742d437e8c1a9da7319c4e68fea9a0f1474683432b8d020caa421d07716491c0e3818edf246a210c58c8b730f2e2e24a9595ad219a270446c95091b43370c56848438f361c0c91a87972b9a39b44218b1116362c54577871907b61fa44e088d91a862af469ec6a104520d046d08d4c90871c0c91a87972b9a39b4196947b24ae0f5469e8afb16de2b2417691b111e223bc9938c41108534f61ea8ed30f220bb417982f529aa27845338a2715761c6435092092a3234f436e86df0b6a213441395d988a22bca769c3d51da61c5c38c932711ae0e12769c3991da50cb65be9409219a0cb44e0508787aa0e6447989b31382101c8da87e905961b5484355d786ce1ec2aeac67103ee3592ae7c1ed16e93b4e8669519137e1654769553583da54d2ae6cedf2a5557161ea95ceaa57206428686410c7229840e8941d18261c34a49c2930f0d48d678e92352a2149561608d8b0da1) (ReplayFast.packedGroup 6 0x1ecc17283db067244f2721c7b31fbe2ed22f3c08b02b616342c984bb1c86361c2f3838d031a17d4762849f004209ca762c49b04de0212468cb1d16422cb45788b2f238a31cc86348838d7a1ec228bcd5316690f1ea548b02865b4ea459742ab878e18241558b1115ae2c6c28b888327420cb43cd85e9162a1c643f389c111b22bbc4688791157a08a41a090ce91a3350c55e86a11a990cb61e386070659145e1e3860916362c443038b0f0c8a145ca3885c1102a1e6c3eb8b1515de1b5438c85151579145e5888b19295e0cb635f8bce85570f1c30485e90a2e0aac4418ee3065a2dd45b983d50fd6271c4208ec516de2b243cd91b115f5220e40a937a865b1e6c77a8ec5078e17a446886091d0226fc4718c5b0f223b8c303860b28ee3b5c1968a7313da2cfc96c8c67236a0e645f88ffb054216cc7c18374865b17a43048e81138223647718607065a1af44418da19b422c0a441d4770bd23a044df89c1190623644718c5b0f223fec3c785e90ade319c8da839917e24c9c2ca85b30daa0dd41bb874f0d1a521c33881370542124c10a82131b1a01ac04388b7115e035405180bd110603ac0a4855500da1a04426921513c13bd63cd8ec5078e17a446886091d02270446c86071dae3bd477e85111d0226fc62d8ee312ca479c49789e114ce289c58182f505e6319c8da8bf120161af42d986d510a219bca43882d085a11f49b84efd8a22259457e4ed7a99a2cb2762c3c70c0e1ae45e7c8190a1a1ec48b7919491a30f1c3048b2f168223443cd947a91a3206435c95d711a10aae28b83c70c1217a47628b25166e2dd428882ab16e6170440a879b22c22bec6d7896485572c945b083c70c122dd43dd8b370a22182c3038c9d150627f452185e923f647f42ca85b30b6a1b5436b86e3109a2dbc5b68bcf0d1a021c3cd80a321720aaa762c517078e18242f48ed71d8a51c42e088150fae458436a8daf27a62df4a04879b16721444a3b87f1137e479ca3b87f1138223e41768af91fce4112762c3c70c1217a47628b411d02270446c879b1deb2b046e18af29d8b0f1c3048ee31dae17a42b785111d8a1e443228b6916d629fc4fc839923f647f41ea8e810b6616d44e089bf18b6238c7fd884d10f622bc9fd8efc9dc71edc3dd8b889d8b3b5c28883c70c1217a4762879b26963b8c4b28b03197a2be2771cb8916d62c141cc86d705da426c3e34ec59dae0f1c30486070c1617a43cd85111dc614444b2915b1d8a2c0a771cb0505da24bc46b8dc315a53b5e1e386090bd22cbc5918ed728e2170440a87d716521b5438c8fe7157d3b5e1e3860b0c0e3fac3048b2f0bd22cb49d48ec5a3fa1b5466d4517878e1824303860b0bd227745318ae315b23a6c57682a10f760f5476287910c9a344457290530a2e2bac5738f99073247ec8fe87ed0dbe16cc2da89bf109a238c4578f169d8b0f1c3048aed15b617a456c851112ca408a69ccd5115cd017e02f8b8c92cb1eec1768ec485572c4457d8ef52989017ea888ed71a72191402f8f450f2e09e41558ee30d7a53549c342ab878e39d42f4896505561e6c3c894770aae2d7c5ab8b5d1d024c9c4df4f45878e17a43cb8f4528e22594155879b210d0aae1558b3ea10f155c5af8af72b722b127a2cad91e8a36ac6884d39aa223b5c3cd8d39210e1e5c1e385e926ea2d0457987bb245a270446c8dc315814dd63cb83c70bd24dd45af8af7158a49743dd82ed2b6d4dd62ab8d38a6972e0c3dd922d23ce26fa83ad0751581421e1e38797210e51c413c50878f3617a48438b8916062b4475a8d471b85421ea3b9087055614443db88f913821fac78c508785da2c149a591fa9e8b2bb456f8aeb0b56570a69cc79712cb2cbc1e385e92a3a3a0228ac69912ca378a02fc39b00be14543048b87162e2cac59e851116e217a469c86450c9619345b38f4508d607b27a2cb8707aa0e4c1738a4f151e28245c291fd23f63a0425985b5138226fc4668c5b11c63fecaf34d399ea62e1a28acb8d0737017c2f48d390c16181c30485150f121e441cd8b11247a1914325864d161e2c4c8298b1916362c1c53589e51456145c58a87190fce27044df88cd18b63d12829c5c1102a1bcc3eb4f458752392c5f88cef206212ccaf34a2d8d7a4e0a1cdc60905f20e6c2e088151a321f5c14e83c3030e3d14ae7864514593d166d588391b5d28b651688151a4207b2516cf4516d50e6e3c887890c12181c305861b0bd215bc1cd8a2d13fa2a0c64e8b7516e60a84a7391fb23fa1fac2d985b5137e316c4718ffb280a3e0e42a88b71b1928b62b785e90c3618241cd86070c1628b40f68f829fb7054c0c84f8397121e6ca9a4a2d8c8a0be440c86bf0f623e0c5168f9d0daa1bac8fe8b7a9f3b206435f850d19b61e1c33880190526085a516c3370c8a1e445b48a7f147e27e4ae29087145a2364018c031219d3e0e9728b6b16fa145e3758cda8a2b017c69c86090bd214545928b3716223e0c5ba451580be34e430486070c1617a428a8b0926ea48f41508b1b160e0be428b85c1102a1f5c3ed829d0786059c0c386d5102a2c6c53589e514560be46908643162a13dc38c8fdb27a61bcc58786990ebe261c4c18d811a86310432e95c7110a44147ce4517a7420be428b8b150e323f6e3f389c111f21e6c6dd451796324e8417c881919b61afc36a87b11c96))) (q (q (ReplayFast.packedGroup 6 0x1e9402f879b08ce38a478544678f4a017c05785f31c521e6ca3884672212126c6b590111b0e0864a23931b0e2e3d145928b23165e2bc40308abe9e8b155c78c8b5516a62bdc0308ac49e1705747858e7515453c2e0ae8401002e42941c48f392735107e0ae808d1cea3b1418891991c42107a762c15d017a3a242fa4e7581a203fc05e4e298e6609b498c4d6b80361004a0c80672afd17ce3cb85f293bf234400c93a71ad522ae1dc88ab2b2a4b040438085237922ae4558cbf0df238a22f9c4670f4a017c4ef826f0be607d43cd823f05860b146f3432d865a2c922f9c7a500be02bc23389df17ee09bc10785f303d6565c25e8c111cea487a693d54b17112fde137801d0772460c1c68155177e5484a2d85f293bf1e9402f80af0f3636ac76289df06260c641b395c1071a0e24133826d0802349c046808527761d3c06a8bf700d5277e8bd83b50926349c9c7815d1ce2164c4ef94869d8b1e9402f821911d60a6c14c945b070d39c638a95971811107e0ae921f29ea164c1bf8493083d349e24d8d270e2a565c26391ab20223a2c30b4d27893654dc69382c128aa475a6d5c3b9246e36ac6dec7ab062536ae10c829b28b64b0237fc6ff1bd1119e3cb84669b47019c032871088cf119c5514d3b80ca08546094c01a2f601ac0aa883088cf119c3d2805f015e1c1c37f86b91bd1119e3d2805f015e119c551881f06ce220a383c3670b9919de37a84930582521ca9b94550912164c0ae95268b9b45ec8be8315042a036c0354467a6f60ee46de85e70f361c1c3e885cb0b9a22ac233952122fa05748cc87af18ea097ca1c86768e0f0ee465f8c610e0e1c240aa81eb18ea41bc1348c010801179e37984670acb19d40838670815f1e5c2b28adb166e02bc5a085e71ee62cfc86383a91366233469d8b390e322cec35c86eb0ce207dc3cd8d6515e534ee59f8f73218e26b462087b30fd20f6c78545e78aca02bc3d2805f1b562ce437985e71ce21f4c455826728ce516c2c3838a8bcf1bcc7ff868d1e8a4aaa2b2c56520ee02bc3d2805f1a76368c7f385e70f2e2d7a2f3c7170e323d245ac8b570dd63b5433890d50d961b347c2828d02b63b1498d85e71c4206e4abd505d85520ad415988d49d930e947834da39b5636f47648b831b465022764cdbd1b56506c6d1c6f31b7a1af4ac8866f088a44e49558da29a773b244e089b3015e3f9c56f87a500be076482e8b5f1b7a2d7469d8bb4a0bb1e9402f81d90fd20f6cae85059a0f609ca822c3d705a21032784c78d19dd3b262b293e51d9223647f38b5f0f362b141a68af724ba3c22811c45121913fae422884d0096080412b4ec98aca4f943d2805f015e36f42b291f11d921e9402f80af0aca155c7f586a115893fae6de8d3b03b2275c5624d3b8daa2d5c4688d3b14063e12764c56527ca1e5c7644fe78aae15927efc6b920013b3e0aa838e9d9302bc46c85650a22155c4fa8a3b14f62d7c5ac8dab16ba5744018c2e5067200c476b477385ca23e22b2c0af0f4a017c5928ad90aca3b244798987136627047ef8719165e36f43b98b2d21ee3b3c59083a9157e0d3416c919b12b93f7e5908565157e1a8468f879b15e21dccac68b2e8ee736f43b94ec9815e2c942b28ad9115223647648ecf164a1c6c38e8abf05b22a8c0878abf069a28bc537879b15e24ef488a905904a93b2605787a500be2c947648b2f11b22b643cd8f83957e0d3457893bd1e130b948674ec98aca2b647648ecf8d422afa764cdbd0ee62cb46a18abf13ae1e24342879b27791dce36a8b2711a234ec3b98d6b1fd536f64038f09178342d4955456595b22c845948dab165a1e5c5978bc1138247142b24bc1965236ac59683a90d72233459386eb0ce207dc6b285658f362bc2057cecf1b7a3b240578bc116762cdc2b28b410e322b040308f0a9e8b124c327918d132d2f066de90771e8a36f428880af0aca1e9402f86991f0607644fa8a3b14f62d7c38c8ac505b23c5c36c86db1fbe261c4e08765220a4e7c50584fd07ba2f027efc205069a19146c088a9119a23e47b78fd904ae0bac2188827109a440c9f14f838aae36f27a2c0af28ea36f60578565163a2c944f48a6f145e2c845918b2f16521a642f88719157e476c1a682d91e2e1b6c6de88f3130e27043b2910524ae3c1c0e492f49b7b1c6478b86db0db20b641a686990c8a36044548d430cc236f44cc8885204a104c21a88ff120a2164413805b07be0bac1d38c9a9e2f41746ae4ef985ca0f6c19c8bb08acb15943d2805f100e2e2cace93869db30b443b04b8bab261f5a2b2c0af0aca2b8c5708aeb15ce32f43cb8aec8acb02bc3cb94e90aca2e2a501c3f31ad52346468815d140535ae0ad91ed0116184ca458c8789360482468c74704da321c24d86d28ee70fc4ad14565a9d23c643d9932f0b5615945b093372b4a35ac8634565a6a6155c6a940af8f4a017c05788130ee6458a057cecf1e3a1e5c78c87b30aca27b45398a331ee602bc58e45658f2e3c6476c87971e322c9459186450f360ea45908a2f14de27a457888d105ca47141ed8ed7182a16c44e0851b0a3a233477c40af966e2ccc59a8cef0c8a26cc4d688d91882159478587b305ca0f6c19c8ed71c1e0c943f48c7f015e21d276cced920ee1444322855713ea28ec53d8ed72ba13bf63f587e7079a3bd638b8ea69daf) (ReplayFast.packedGroup 6 0xed48eb8d270ce64cc49e689ad1882273c5be46738b7e349c8eb8493231a19cc36a8b8b16ea2e0c5b58ad30c8a145438b8ea7131646ac9fd93789717475c3d983db058a1f1c2f489ad29ee31049c78ef50fd119ce249918d0c9e1a349c742e38f36086c05786bd17820b8c9988b7b140e2e2c283844508f601343398b7c971745ec9c48710940f19c43378213042a111460046738d7a02bc3838067094216fc283844526a619bc238858b0daa113474285e908222ddca0487e7137e316c3e389af02f6270c6da89c11906236457e867311ab27f45218a83166e2c94564851107564a442aa908510a119ce56583818d42347a171c6772afd0b869ce945b08025074305921e858b0f6ca1c421b815e086c1e6879b05c60b841c08cbb058a50aa1c0c8150b821f6c3eb92ab07023022170c0af04361e6c17183cd26c6475c1968cbb2856145c3d98511140e23545c582e11f322ed417283a91366233446c88f91aca19cc322820515912e2e36a939c91ab17a4a1587b3079a1004046874f23e21654a0e826711aa0b847cc85491abd235636a86cc85c71e6c10d83cd015e2f0465d88d50f660b8ca0389c111b23e0c5b68afd15ca4ddc5008a47150e00c246acb7517062c145768ad307520b6411488d485c70f34171939d0daa1bdc848941d02aa400c1c8933b28710b8e200860b05c62e2a65dcb7317122e045818aeb1fce2b44ad68d7f05ca236c350822912d61a143c484669717516ca0e8dd48c431a844eb42c5a75e502416282e18f661fa44df89c318b636d470283a91a710b165b98b6917022bac78b8ad0853f0b94761421b84361e6c16280af05c20cb48eb8d2728560f6c3d985170a22281c2f48621053d281e8eb8d2707b64ce44e0942d11b219cc36b8cbd28720ea4571467396c227e451f8a7f00622b82310c26d070e09b431085bf264d1886a7a91ab010e3b3c74a8ea685c31e6c16280af102a17043ed87d70c420e4436a8e0f16ea2dac5828aed15a635fc8a0421b8f360b140578b8b065a475c11f8d2728560f6c28b87b30a22086c14fcdaf275e5024a0389c1138650b447c8db505ca354210dc2e10ce6281c30394f5043637dc1378ecf03e9086e28086070f664e3c10d845b235638bc97a8595283a1c5c133829f0fd21b546694b8b902a2e2c31092ec8ce7182c8cd42c5815e2f0435e8d190ce6023c1628cbb003e0574801907b071e0f2c033941d093e51c265dd3b504d20e1c1c78ecf02aa274c33842c5811e09b49fd82c520a632ec9da5053a0a637da9dad3f51e4d414e76793b48ce71af43cd8bc11a3208fca54860729ea414c3394bc18b822f02829d0530cee52a4abe86070932535c97a8f3929ea549a339d4c72a2219cc21d84450cda53140444673a99a19caa88c671299b272c1c354c7a98e19cc3378da30439531e21d844501123b3c33894c5aaca1c42767c9cb1d9e0872a54c01b00323a6c9728c9d235a005c8ad94f123d21ecc01183db05ca08a4a45c71908cd34660ad8d18a8eb0964164547187061642a2ac389070e05540ae88eb2a413e0e5928f8315b151161c894398f661fac6398e04a7f709b46f35029853640a2534c7b314d14f9616f828b052a0e1a9f1d41d29ed4ea614889d307191f363e68aeca7070ae43c2537b97fe09a412f94f7010d4bb6305860725d94dd613390910da14d8e40a8620978320545e087daa6a747cc33784bd00d54d2e3d984b68a2f145c59b532f955a2ac465e8aaaa64f55f48b88f390b0e1b4298cc21520514bd624d91ab283a3ce4a33520f93b610228f9c673053619ba4e7d409139d37560ad8dd4a3e3056c2c651d7960a0f1c57d51cf85ca0ce421f51bd95e2156c54f519b990e056ca7a91ed0109321e045808d190d346683d941d1ba92e2e40a85c11a322e2c95584c30c7144f63d7847a9a6f2e0c5b58d3719fd44e65c186d716d544265718aed15d6483c570510380ce019438a50c99402291c5438bd8a16b27e451f8a7f17b142962648710a10f2e246d08d471cf141de5868af71b862b126d0cda11631400e9b1838c9fcf2dcc5758ad1239e2c0a7b9c7870efa0aec16f4f4985ca400a25fc47908ee12fc2874b9997322c527a2caf91b862b1a788cabd161e01845774ed587b60c92762d4c71d6a523c3f74e298b2647cc2c64d6ba81217cc4e08d431ad5383e5b1940915fa36ae5b68061159535fe19c8341157135ae8ee8b6c99f70ce467d4d4988020e1a5fbc2e515c917cea2e85f294931efc3d98d6d2671274e14e83ca932f0a648ba4621ab3a2e2a233cd490fd110fe7af87c8883f12642c840af8f2e119c59c846716822ccc59b8b1d146629cc4f680af0f4a017c5fb8f73167e1ecc20f8b350c8a32f43cd8af315821a744c980610682274c3918725087e26fc4e28c5b12a22fc443c884f0c4110fe1ed87b31c1e333c5d68879109e26e40e483ad11e9107e2338b410f4a017c0578bf7167e1ecc3cd8af315820d041ed8d7f0d723b547ef86eb1ad638a469d867125b2056c21f8997083e39d41878ec4887f10fc524957e9aff2cdc1148b3b273e1c6435089c111b2350c6bf832297ef51c42f38dab0bce51c45fb4f0b97fe53dc4be4d8785e220b2233c4671e2117cea0487ee88cf1e9402f80af0be635ac3cb84669ad709bc71493190e6200640ad838d288a45ea233c0af0be6)) (q (ReplayFast.packedGroup 6 0x40422393af085a1e5c5bd879d17264ca49e6932714a215741cf8b088e9b04040ec81efaa7a3d42080c53903b204043ce8edf03de47642c38471042313a42148e2883df04042c9933303b204042c987970f3a14e42e391e50ff61d3440141d9820207640f793810f3a1dd422392710b8a0ed4411913504224e9c5d94775820207bc0ec84470f3a4e042c5858d0a82056c7858069076a44d410887749e171d2425e8f0b1893084c33a41ef8f2e2de40ec810103de10e4221913f0e163124938853722923ea40ae820f19593126221917b282655cc6248263041e4cfa89fc1d90f2e171ca36513587e24c92624d37b226907be3cb928903b31e5c3cf8b79020207643ce84470a7249c429f81ef04220574069859323b213a495d41ef83b2111c29f80bf0a7249c40f786d515fa2b9419f82e523e619d434b81f704bf31243d341ef8202262c0ec84470a721e5c8cc879d0b8a49c42ca923310461a5c9b581ef133a316c3e78391070e4e9c12f8bb380364482108c08f088e2ecc108940c83b31e5c0ec8b7890470fcc0ad907a9007208c40241218b0e056c09094c083b31e743cf88030b2a171c3cb8b93275e2dec9df89b30f8a54140ec48038202162c3cb8539085a504cab98da504c6023c3cf879d1726200c9d7913f26d64dcc4ce81f71926198c5b148038f2e14e43ce8b93227e1e7c2168c8b25562e543ee87a70daa200a080c79716f2040422387972512549c3cb94f50b8e165408092330d2e50d43d38a5106aa3a8aa95c6130c22450400c9120aa4f53d4309861125ea50faa7acb9702031e5c0808b78a9535604a7a870ea71f45ec9d35137933a4fda080c6130c224e3c08087972952171c2c2859525ea4e6489b80d9017a1e7c744926b066e35844ce95118f4e4d0497c855d256144dea5485c725ea4e640808797275e49c42ca9511087254f4043820f0f3a0c5c5c98337226e1e9aa88c10129ef1e5c9444101a952171c30885850b2a184c3cb9511002e4bd452a80d329ee040405e55118c2618444be94a90b8e1e5c97a85952a2154762ae8ac4aa231e7ca7bd39926822e545bb8bab16f553d6ac08c1924c9405680a8b72a9c3117421554cda502295289fc79d1b5d349e57c913f1a4d52e657386a515c152a6a5c86130c224e3ca5494c78f2e51b2a54c7970f3a2e4ca5493af0f3e2e543d3899d19262e4c6d78539085a19749a054a9a95253163ee92ab07765382a54c70b0c261844a5494c5093e4aac8c693a7010d53162219020a95310e481054a7940651a2a3ccb8b12ad40565b78ae3162240545b04495896a023c24c849501121b3c06c8d8b28f152068d5858b0b1a124c0a78e1d29393db610a8f6ca8e3341c497545b9fe6203436a85950d9646ac2c68493293951562e386fb2ad550b65b98b111f822beaa15c6cf05161e024e6d00b139a486a9fad367159d4f3e2ca8e8ca333171c5bd466b82ba262c335859309c61e0414582952331302e108867087070e0c60587dca76b0d4491c53a7803209a49d3838692fb00644be50659bbe41929d8ce250fb54e3e8a093cea7172da4575909d15a1474e5c291d3162d4e265c086a516d14e0e75c8480a6ef2e0468f8ad08ccf199c083536990164bda9b1cc9518b63a349c58b68a67720249824a4d96ce2e145678b17160229345745327a94e2c3298cc0d922914bd61f8923a92fb45044be52ed96d24f04a5e523987521202729ce5315dd487e22e8470a3e34c2429c51dfa49a127c714806723bd473e0e48408a2933ea41da828d071912fe84584bea2831844309801aa10b0ea48e74f5f875243dc17283391ebd41666c08c7ca0a718443a29238a053005c00d80409f3b1a9c6b84f83a63a49c480b4f1781a614fa663cf390536331a77ad52d162126f64de90209d9f0ea41814ec389364792720c6d50cde4eba717c7430da512562c9858b03061252707c8d919f536ae0458d509adb1ecc6b687e69b230f6c5814d5f8f921b5c9e04d51a0b20e3a69ccae11a4f2cd457c8a75155534665a08aed160a29d455b4c09841e1d22600c12b00992f065c18ad31bc62daa5c5c2670de21b324c5c15d13162ffa530c0671c81281e24c87411821273e131838c931752046c845f5a00617d2492cae105ca2be246ac3db08cd19de22e843b141d19ce3cc82e28737111495542e38f2e07aa170c4e908e10aae4928387071e0a548a441eb815e1e940f5839b0555086e9978ab483d702bc0f588190d7e14343cd82e104362f3caeb860714c10b86170860b2761086e05781eb0d7e20643d8850d04361afc40c952b0c0e182c7ce87010e1a50740aa8d21030e0e22170d1172706100210dd3690c0e4654aea812b1a4216fc2c2917083d702bc10d879b05c607ac170867316fa475c5b194091b5519ce40a85c107721f6a170c21b0f360b8c0f580af178219cc6d182e122f61c4498c829123310b86057821b0f360b8c0f586730daa2f045be8b7b26621af41e684a10b7e141c22284bd1baa11c4200844d011e11842c584110bd20b82339c6bd140d0b86a0389c1137e270c46c8c831b6a2bf462d9439135e05ec46a940915960e045bb41eb815e4d8c0f582e10ce645ec38a80652b2a40a2339c5bf0926556488b8401057e1b4a0f5c67705c21bdca0e81eb04da1b1caac840085c71e6c10d80af05c651541c883b922f6) (q (ReplayFast.packedGroup 6 0x1e5c40141b1803e038c99d815d231a0fc41c48a61093d041e3098611287e09a422184390362184c30880e30f2e1cf4043938f2a7a0b242e4927105ba09747858237020e1e0484b8e6508da510a164c6110c26110c21c8087271e528a155c70d1b4d09a6a7b81b18c261844a1f81b108721e5c071873d010e09a42e492710a6e0b7412e8237212e0aac52a423787ea08dc16442698f2e29540d893090872021c7ab8269293d0aae73281d684d3038c39e86130c224cec3cb83f1274e055413489d30796425c155810705ba08dc3c0836b08da366a0d8c6130c2225f407181b1092b1aec91941b181c614e43cb933b03622de43ce859503b349fc9fb93631339075e1b5812e83634bd429c41aba4fe1a3a0afc92525d904065318ecd14bd038e0718609189e040405c9062823f3d1458741018202038c30485bd0b16124c3cb8f2926d2313c09b91ab177a057ca25907f0a7a10b408f8a0303561e7c3ce863d0fe62e4ca4e86d5285a474c9d5899d192649d4548411f823e4b14a34801927a2008cabf86a50f3a0fbca1d8bf52b05057e08080e30c12313c79493690b7a2ef48d5811f0f2e057c21681d7035618ec23680e30c1216f462781ab0f2e06c429e879f201a0dac09941d79d3651a400c80230f3a3274a4a943a82bf41fc071411f81161d1c0ec8d6081c704043cb80e3088e110c08f815f0eea075c52687f514b212540ac8e7514a9125600b8e3f0e8a12549384a5981c6111c221811f0eea04040af81d71ca61fd63fa871483af00742e392a103ad1dd6071815f0f3a047c221843902021dd452c80851d8609941079372952355b45b44a5981c6047c0af87750f2e040421c8a59298251a23bac1010872110c3ba8a59088e022c4688747010e4c0c38a829d053639f418c85370b191dd63cb85c72b0230646c28bbf01c21e7c1b6831482bf047c071844302021844309815f01b2005c3a3879f0eea4a0474480bd0b12054c0358eaf0feb0a7414d8d628eeb49c42c18f0b1d5d075e06c85c72b02306494081d71fb62efa0afc6130c22038c21c879702be53046dc415f8202038c21c8443023e057c3098611088e1e5c3a3808726061e7c38a829d05364a748bc415f8fea48da08fc79f023e1e5c07190170f3a10b42238f170202057c5268f8317262a4438b8745002e05642c6859526d626744d18c9318b625ac3ba90149523047c78b879701c6057c52a84432b6a4a040358443088e0404ad48a45002e161c07fc0ff1521047e3cb811f14a9394ea1294b32639047e071844702021d1c2218f170f2e29143cf842d0f3a057c5268f8317264a040698587017a4dac075899b023e2f145878f4516c129364688122823f10b47c18b93023e29349b5925d133a15746498b3b296e2cfa526ca4d172a394ca8850538d522b32729cdbb133a266c64a8bc5064e394c58150178f2e2954080861102be184c00b874714524a0278bc79702be171ca66415f82023c5c52c815e99bb2da47ec8ad094b3414c11e415f8f2e295408080e308723374042879f02be280c78b879d0f2e29627c1cb7f16ce2e1436b91989d874fc498e4a59888e2e4c221842d2b6a01ac526936b133a268c6498c5b12d640547c187171d8602fc29e85950eeb1dd432295410cc208148f593b914b22b32761d36b133a32546dd90171d862b8280bd36b134625ac4ce8c93172a36ec32295410cc212048f5839f27713e0e25a86d524ea2b84587945b16d1337666e80e3088656d40358797088e057c78b879d172610e421681011f063b7c25f804100321e7c52694b326d61b544ce8c9318b6405493a93409f0723444ef912e82bf1e5c0718f170f3a04042e3858d02be056c0a78bbf0f3e1f746dd8391202e171c2c68447172614f494580bf27b61204a30415f9e2e171c2c680e3088604040af80652b6a3e0a693cd2715c1057e035945502bd3c5e3cb80e3020210e466e8f1721a21d3630986110e9a006278bc7970202038c216844708721e7478b913f1726184c30884432b6a14f403580bf23b212fc02080190f3e2934a59936b172a1b544ce8c9318b6405493a8ae1161e441c5b451d981c61e5c223932aa3332dfc5748b1716ce2e145b894ab1a8144fe30888d113be32b46dc4f178f2e038c52a85c7020210e43ce86130c2256d45df87d7020e1fe425f930300813c2e79c926481c753dc0714bb396d232ac5b940e38f2e038c401cf1714a9048e8298a03002d038e09180e28eeb2d945878a5916d1048e3ba8539100604043ce85c70b8a49c43cb853f17663b7c9198123047b023424c91e482472e4c76f850f232a11c40918129089a1184010849b285e08f44f383350e2e29349b589a3023e4d044b591dc949b29345bf4ec3961e2da41cf94bc9767040482989df14062eca401c1010f3a171404788d10a1e3b7c761801f10053b0e080808f011623440718edf0a7e11c40698ec308c1358604588d102bd200e23084708eeb14e43ba8cdc8ff74f6c5ca8ae88eeb1714080853f01a654ac3a6c747145107660338065148a1c5424d94ba820304042de8609189e3ca49b4858b0e1607646d28107011a1404274863b08f205f40e9812520c5076683f81018f2e2de43cb8101088e07643a6879d1726110c3ba939928da16546b0899d0f4e496452a4775aa7a171ca54474d8f2e2de40ec874d2732) (ReplayFast.packedGroup 6 0x38e5bd80e30b8e162c97b858d002a20842e3801520fe3d446d284b92a7a05fc046808f25560e0c6a441e58332065c19240e396f2038c0f28b810d6641420f2c0e303ca2dec13a869f04ba3ca4aab425d802a208412e9307268909d613a85e90c7a17cc4e0883b27561e9c5ca944b2a0509d600a8821260e4eb2071cb7903ca2ddc5bd85e901c62d8c30485f3138220ec1648ba30ab24a5a071c01501c617045c985e9204210b413a40e381c651045c985e90c7a17cc4e0883b2845038e00a88210b8e038c73f463d802a2df2304c015272d07965bc937d03ca39fc5bd41e583ca2dec2de80e30c16181c2de801525de3d5c9849063231a10e422192ab0e921f74148829b070e559ca31427596fa2bf413a8b7907fb508c621924484eb2df457e8b6307b62de4a419423133a266c4d38c9318822104667919f1cf507965bd80151042171c071d3b1204100563cb80e30c121dd40f280150fe61e741fe863d0f3e2c0458b82ed170a1edc1e7827511ae4fd23f9c01501c620444058b850c7a1e74a56463d802a1dd446894a6802b1dd40718609002a07960478745140608f200ac7750fe6079407186090f3a262476f801520a21cbc52c941d2a9e16340be863c94b31bc4723877e83cb1dd43f981e4949b085433841e587fa26243ce8753002a15bc3cf81e493130ff44c447f38eea1fcc0478a0301c618243a2823c940712643a280e30c123044a1985930ef23b724e6c01b27bd1fce3cf801501c620443ba879d20a2038c408880b131200542b781e5a78a11bc3f981e505da53f20f2c7f3068a25f44d3884113362f144ce88e314061edc1cc83cf139a36fc68188bd06ea0ddc0f280ad1871280ea7e87f2931300544688a031311277e0ca8169201d262e27b895c84eb038c304827492fb15645d28b36926b1b7487a482381f20ca2401d01b12b91fd616c8225201e10321fec0e30c120ff23f9c9e914de2c1c5788b9b24b51dde3418c3d28451dd65bc8b39002a4c8a3a6d4472a411cd677f80ca8d1f056c714466b8e021e02309d07716a908f624c95a90da608f400e827086fb402c1be9172878b1c741e2461182920dea29dc35115c914261468272878b08bc04e43958ab228ca1b5c1f7017e27fa198c2e116fe414c5b242e19cc624d456742c9964a2bc4591869b284509d662d88e307323e02134c69b16c509765aa869f16b108de44a8208842349ec8a5884f072a101a0ecc395109d075e16c8c3483571c7404e415f87223c8a071c79701c5056637994a52b21048e55f810d8726234a07fc2cb28e9038e00a8b8c81771f6c83287d6802b038c00a860910224ad200ac10d24e2038c05d872f0b92387425a87790f2e3df400a8085293a03fc52a401581761e5c07180150246043439792710b9238740ac8503093250aa086c0bb177a1e5c091810d01c61cbca4081598a7651a2091c0e301763df409185c902b1048e086858d01762344045935e821b184c3088797021a36e48a094c2821b02ec071815f298e02ec071810d0246057e938858325b9043608684390f2e184c30894c31b71056670e94ce824f1ddc15b86cc8247038c08684390c2602ec3cb8a55250256d49b78086821b184c308879701c602ec397933b021a14e4938874d2b56160c3bc92dd1b720f148d6410d8c221e5c07180bb26763d7446889df024645046564107860a2ae205dc79f0f2e295408380bb021a172493885c5024e10e429b815f0f2e038c99d844702b21cd4a4d873d0e76164c9269005198a0cdc19993cf1366236441d81ab036349fc3d341aba7ea2c5a0acc0bb021a49c409385370f2e038c00a81590a063c2ca99878082b3041c05d810d0b9249c42e28127087214dc0af879701c6005471481ab01161e740ac8085041e0cc413a8318835710e48ef85370b8a49c42e481d51a2e04b478582dd08da1e020afc79722f61e7c7d4914910460c54107815d03aa0db402080430259049ea7b80ba821b1e5ca3680bb824e02ec2ca810d088e06aa093c0bb024e043605d84430f2e038c08380150f3e057c2e492710a6e097411b879f01c64cec98a810d275219aa0afc1070f3e02ec223842d0f2e038c99d858d0f3a056c0aa931514aa075c05f8b79172a49fc3d3899d192632549b0815e817714e4938879701c600548f985390b2a02ec0d5c79701c64cec3ce81b0824308442c940bb820e02ec3cb80e3002a522465840bb8176041c3cb80e3002a07642e281ab04ba04820d5c98b02ba06ac2c94121820e038c3cb8015017607643cf933b0242140c238845f16f24d7493f8d968243006ca3481211c5109760ad83f322e107662c5858d17fe056c73781ab0032127c02390290a1239a20d5c50305c102ee3cb8107011e022c29c85c903561e7c0ec801f017638a49e8823794aa075e0ea81d683b306ac29c85c90116041c3cb80e3002a47949a9879701c614e40d5879d0b2a4cec0d8c1d916f106ae071853924e21e5c00a879d0f3e47cc89a839103562de2083c79714aa041c0d8879701c64cec11b84470c22184c00b8d850b2a4bd4935833726822de49ae8e8d136620ec12e41b18362038c99d81070c22184c00b92f5046e1654223879704d22b3c5748b1716ce54945c242699d724d049b1899d04bb3c14a8e92b0802b1ad400a41b18c22184c0838017046e06c4a514237820e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x6c12e92d9008e01042af893f1f0900de011801b0032005c4768041012200dc780813101be02fc74d88a787b60ce417288e8901f006c00c801704ba008c5fa89550f323274a78879b0f2e456caa492e48047097400c801b002e011c0208f01132a4b642ab855b1f0a454449f8023101e04cc0df879b0f32456c171879729e20b6477292e5068217e43dc83db199e3c34206480f8032005c00d8041008e09744ca92d90aae3e1449f80230ab645444a9833706ca0d9c8ad8e9b29e20b9416c880f0d7a1adc4aa8c9d040a08a43228251114e324c64a8d3e901f097400c801b002e265496c855b22a20d948ad83671d360b94a7883370082011c2ab8f85230e1e641718c9d1dca08a488e92e5101e28b249fc6bf211922468d085d1053a43ea12ed469131a006400b801b1122008c96c8cad0ab215844ca9151127e097474d493f8036006400b8d852896037c2ca85d11dca14fc8d687b5088e2eac4aa425d94fa456ca3492d90ac2454400c801b002e15644ca8cad131a2244011895300823c0417287a7133a269c62d884104ba25544a4812d037e41348d692e9176e0f6c3da92e5002a24fa4a4c0bf01ba120491c8391072626444a485d123421f742008bbf1c2e0e1a53ed46925b215848a880190036005c2ac8995195a26344488953008e010453e836129e23a6c3d3899d1926316c12e8955040a517c23b842d1fb21e8464e425d8036006400b825d172e3ca48d68595225a3b9253ed46925b215848a880190036005c4c688910046254c0208f0114fa04cc19a81bf079a1e9c4d38841214210324c6c0190036005c0208f01066e0d441ae8e9b22a204c496c80df28012246a3480190036005ca01946911222634a34801b0032005c0228cad0032006c00b80470082303c239c50d08e5303e60791510ac24b62607cee5193a445c21689530032006c00b80411e0216542e88537235a04c4a7887b5066e1aec4aa87a718be26741c883a919263a6c6078fd8a22f10b400d8019002e361474d86bb12aa53c41aa82051fb22ff44d19116931b51a400c801b002e011c02084790a1a32b24a9c98d193a006400d80172242008c3508952a243006400d80172242263464e89550d3a254a890c0190036005c0238697008211e42868f8508ee111c9478994931b006400d801722421e644c65121802e006400d80470d2e4b6402088910ab211dc01189950d4a111c96251178f4e1a5c00c801b002e011c0208ba50d362734962847708f2111c28689950ac63e12448c0190036005c0238041195a143435a847884bb111c02380850112021c02091171e521744772847708e6150c96c86970d621aec27b825d193a008ca7892e505b21ee42fc87191121445e22380470082445c35d8476a22f02240428087222e019c0348d970d7a44ba88bc447224144362e88b96a10f0194133876aa08b1bdc91050078a72160c2154ec999f24114764840e9fcf2d7418e952f167e2e242f8861b1e3a4d745c29087221a02fc3cc8b0315d60b9419c8b8907b62b447f388c919761afc1839233200d3f9e5c48bc50f323f9a886cb3f0c3654bc78e935d170a14fc5c485f1210e10b4223879926ad421e06f853f0f322dcc5c48443210245ec9d0908697ab063c2f24221869a0b6410283db199e0b946a589c1193608846c088cd11f20e941d39033060e191c5ea5107a4a63aa287ac04d08f54346070915ea12f27043f84f4f85da425c868855b157e3d3c59250d1955a3d3c54d509795823d3c59b4bcfa32a023475581d38c7219040c481d291071e6435e850d10322f3c441808f22de0a5c27884789e37213478d83d705ca0bbc19482252509317e62f87a6a1133ce40c78675098a109c99a806aa0cb1ed483250778be217ac832cb05002a2bd2829c06b097614e2814cff92829405e03285e2a02b157c557500f8bda47ea0ecc39703b1402e5c485ed169d40165998b3f0b362cc27edc59b16a23bfca1c42c595ee2d7c1628b5c9f1b3e347c4c0151a913e0e8c28b029f030e341c381b3222d37be1e683871eb935266f78d4916393df638b8edc9ebb3e24a3b948e9e2f16845934eff87b62bd26f7cd491bdd1f2e1cc87ca9dbf41ec8ea83889c1f333c1ed8e0f138139167228af69dbb4334a4787e89c8b2b5454f8e4515dd3b0e56f8ec315ed3b36aad8ae719f62bfa761c3db19f53abe3dc8b489d132d44921908880ff1b6403f4e7f8fb61bec6e74e7d842a01aa73dc2050d4e1b5c7fc4e759b02396e72d92749b072d645aa8b431f4e360c5af4e6f88d22d3c5ae8597165939a640a8e658fb21f5c1dd8dce9cc732544978d5506160bac41383a7109923a61d488e89ca741e46c28e479e724af271fd08101be1f4c6f4cc191b7f110c2a14db99a3e35dc8664d9b8372185223ac45d087611d26cbc06b18c237a230bc45b0c2b185400a8616808b00540224d618ab2340a6a4c5130a222cc268bc32d29d2155c681c517168130f61ab82eb239530d6358866e980f139c279864097eb1af491942b985be0adc15c8386977b0d041148c071a992a462898b50940720543ec87d71313175460c48d18abe2ada3f9c31522fa038414d806a8eeb39e463995148c7b0ea416c9125080d17ce1d483db218e0a0c4dc88cd11b22104181910d219d0e0e1a783db0e9609d646c828284bb468487d818b18c1) (ReplayFast.packedGroup 6 0x11a61f68e6d0e2e1b541e68b1b08d21fa456b89bf1d13316c7254e7587da0f3436a87170f9e1da43cd8b87236a4d944d9476987da39b438b86d5079a481c3f4446987da39b40d681bb03661c5c36a83cd096e16540c893950ed2038423447cf97122da49d0879b17122e143f489c11076020456842c5835a06ec38b86d5079a0e4479c93950ed2490c162879b0f9e1f1c5c48b8516ba2da45b987e92016270473a8f008f9f26b462087e91de10b161c882c5076e0fea162c3cd1d660b147f38fdb14d21f3c8928b6b15da2dd458289b30c8a0b947444fe79fce2c0a8ccc6cd09da1b428c6c6cd0da612f424e429f853e333a8c3cc7d193e4602895c3eb2255461606e818f0a79460616c86a704a126268b089890a1d45ce1808534a2bf0e341c381b30801456e38c9146a2af0fcc1f88016a2a717241715151a26a14f47c5914181ae02125ffd1ab17fe021289fcb75160a2b4c6e18b1a87932e4418a8a21041e0f2289ec26f071944ee39283e30fd13cc63258f3088bb117421c8470980b30145c24f9b9f362ac289ad24925a944be07085d30a79086614d8218a25b1f145c45125968235b459f5123a2ae27e2890c741222f1d0c00b459795ea165c57b50a1a48626744cd8c5b18821f1493b8b3e829f053c2c8509981c2150239ccb2b0b422d3239bc7390e6e005a837c7b318b61aa45d68837109e260437090bf0e4e1f1482bc4ab12b94106587808115793eb600a8b309f0b2c4457d8d0515593c067378d6d278d3ba65c28d6d170d3b965b486a715a13b0659d8ab10abe2d6274dcb230d4a2ca273fcb6f15fe525c5664e6796120bb45794e1798822f1473b854f1de5380606f904c9b63144c8f74d79a4e236122f1cd850a7e13140c785e2802707fc0048013060605dc7744d6ba4e2567a6b1c03b007a2fcc5134d3f8fce0ad43f54d33883a2b52656ce6518c2175c1de87da993b2c148a38af2981f2c147c18f5d23023b72516d5d71b0a037ca9c9248932b1bcc3eb866f098a306a4c8caff15f21a6457d47afa6862e1a367c759081d0fde1fb80168a1f1f6c2eb8e1a82c74104561411f91b223e4322811e81cb1e5c33c808901ca143c04693d102c5143e33c80e501c21b3c03490810a1e1ebc189829b009a1f643d491948f5f19e407280e10d9e01a4287916f070b1eb48ca41638cf2039407086cf01b242040448163010a013410783130f5e171c29b8eb3070a1eac3ec43858cf21b5437d8b6316fa35ac6f883848f5f19e43ed87dd21321ebc36a86fb1d662d8c5be8d6b1c020e1633c8ec5281227044e18f1111b236d41c286990ebd1b3e6e8806b0fba12fe263853882c719e407280e1210210e422d85391ba2058c189829b009a1f643d4847682c710e4044916f08ee399c34b87af09ee1f6470d86d527a62ddca0d8b7d1af23b72072d08101120c5418c8f510a7a14fc8b78dd10bb610e4933820f0f5e021425f808d02c6563a044c3b901122054403881301ca00743678679145a26444ca80d9062a444c1b1916f0f5e01a429f931902ae12fc53ec08f0801130e3f784c30fd51b3e3678799166d1b3e3678a2d932a03941dc80d91ac60854512cdd10a792656043938d01111b3e0448815100e22ac072808707721b3c4c848d191a22d7a455c0e5003e007404488070ce626345ff918d1a6622ac7ab499181ca00741dc8c75017237ec88946cf9546007c00e80d91ac60c54889836300d20a6c14691491f02055c200808f093a1b3c80a8b5681cb02240728815010e2a8a261c7b90e322d2a072c0e5197e130c63080e113fe1d36336854289871d340728cbf0112204c1dc8995098601ac38780e11d81130e0448087098e130c810804d227a26424e6c0e1177d265604480e5197e0ee48c1838d03661eac18a87f322a6131c81049558a7214f426387488e9b039465f8089077201a43d587f281cb022404383b90fa2263489d80e51ba20a346de40e58e9a07c414680e5031a1eac18a40e581ca01ac18a9113098a1ebc337408987721f6c4aa8089131b171c339495587721f643ed84c912aa00741398e1b00d641bc05c926684e70194891408987721f643ed84c912aa44ec1488dd100d61d340c681f12225021e1dc836720f20c4c18a867301b603444c6828d00d6021c3ec84c90fb5021e1dc8367062a036c83c867301a2263418981f1051a201c3cd8087011609cc5df808500d6023440984911b621b2a043c161200610041c440858112021c0428016931b0ee44c6499187720c4c18a8a2511d603844c6d2af230525561dc87d90fb6309c63087090306511c109883092a71b5c6fe4949926a213a49eccb70e46136c34448ed8f220ba4175882d1e5e2174392868490b71bcc7d6480f93362f141148349134625ac35186850f220c9c19181a30c961a248128c6501e203dc650882720ae216a1c1c1ff0a3e24ba048c0911cc909762bf84a70f8904ce1a8828281232f9c73f404784521fa4233804193821e4449e403785ca0e0a011c8c7135a33ba00bc25d0f36097400b879725c9005e00b801900360974011915b0122454440789cd008e010401b83671d3653c435f8477085a111c4aa825d24961e6464e41318ba220e201bd15b0122454440789cd0046006c00c801700823c040998131006e06144c881d5102e174441c92ea8123203c4e680170032)) (q (ReplayFast.packedGroup 6 0x2ffc95780851e7206342fa52af97fe12642c9818302ba01ac2448084a43f10ec90f52a78b02129424252818c3617ac940934ca54300545c18a8b1496281483180bf114e2e0440a89bc9b672e043da8db3250300545a5504781be2e427bccf7913813f2e172864506761a747994d7d84520cec34e904690b702fc45341eb8f2e07aa40fc3411af911a6322822906821f244d989b91b02350c4208faf1a9a32a4204840709ba07247e541eb959a1e645b7879b15fe08a41a0885b03d62a2c5258a051706556c40f86bd04ea2b9c3838bf5088a2cec59482e30cde2d2c36a846884eb09d48a7481f8f36556c0f587bf17062b343cc8b6f15fe08a41a08a8b149628145b2869d00c21c9484a8ae706ce207c2318b4b23ce145a40fca0514962a2c0f58acd0f362bfc5c1955b16ca1efc84a8ae70f322dbc03087250d3a08a41a087b1103e2cec8f38b4b28960b8a8f3c64513de35bc4e082ef05e223646a18329259e32a284ac34105ca4a0270bc57b0af205ac20a8bcc90b7216c3cb8b8290b707ac58a83990f6e1e640878b3b0f362e6442d8d472129118e23182e290b72c541ea8acd16de2a2c5258aff17320bb41a0822908ce235c46c87230e4a238c479837713be10220f5cb3b10b62e02043c79916de365c04381eb16ca2c5440388150c8a2e0c9a687bb1d0226fc71f879b23cd216e42d8ae703d620545ac85571c7e2ca20f5c79916de365c5b28645010e2c541b3879b17321e5c46b8e5303d63b2c8f3485b8f320be470b8b290aae2d6440a879b16ee216c0488f3e9c2f1e6c5fa82f90f32385c79f8b7717cf4a2c1dd8be71ba21f5a945c7db0bb6386a7a9c7b9053d385e57f833905ca1e645b78bf516ca191440388151706556c9a68d6f16963d44810928b017e110c1c892ab060a2c544648e171ea54a762a49438a52f0f0418a528f80ee01e4393528b83de171c7a880dd2ae94a061028e269afb0ea41728d7c996b32d41814e2785060ea47134d7b9af633ba93bd2710a7214f498484430e9149ae2af821a9c870f6c7215267888645ea932c1ef16f5459e1ed8aeca0ef2bdc83b8af283df19cc0f790209157062c14c8311078507be0f785c7115614e47a880dd24ce2d8c2169265102a2d5c00a8b7d020e2ddc79e8b390be21e646d7940f16da270434c8d810cba1b54a6248ab9156171cacc4f3da2ce005499893d3131a022433981070a723d442169309017e05549338ae50f1a1e245bb8b63159608143538661069a3cf2933c44918c24ab2932c9bd0ce549667418b7aa2cf1e5c92c4709a54e37443849166a4b33abc5be5253902a32b2926c22911a90b0e161823e91ab1c6446a40478cf22ae45768f9907b6011a925c2e50be70d342f94e7b869a2edc1d48e7b136548dea278b728437086c55b52218dbe0eac859520783da2a828b1c14d071d3cb613c8abc9c6b2b0c2fc8ad29b3f0f3c3e74ce9968e144c5924ce3968a144c59141078d7e041a614caf30a322bd2548cb410a322d4250cd3fd165d204e6d7846d125d1fc61478bde8f2b2bb45b58b1b15a62dd47658ee08e0b2cd45848adb15823b8459b46b999d217449b6904c8bbf0f5458541d593de2b6a096cf2d1589041e0838c91102604b43ed81871b3e30a48b186ed0d7214f43cd8dbb0f3236bc3cb93d303d6352447c87951382237c89f8d2103a9130605e8084820b2c6c1738aec80870414021446d96261ef45a4436995222cba096c1070e0a374435c86ed025907563cd8afd16ae29745a4412d99c64e1a083c6b910261f5c3ec8391031e1e5c3cc879b020e0044262806b25560a3c14a8dbb1eba1e1c3bf8e350e2e130498285d10a6e3acc8a287b10da20cdc3e6846d27a61d443f8808b13820da40ea88cd11b204b450c80eb1da9130626281eb0a1a177a083c8130fae041c03484c110263dca083c8130fae1f640c7839100d6306495582950f0e14340834d25966e17e45a34ce79a4a2d1208fcdbb119a047c77a410790261dfc38b879b0f2e3d743cc86b919ce177c75987b10a7e0cdc3e680bf1d6e1fc44e088cd11b236ec77a8a1917d2041a50ccad515f2286455d4ce78f32204c98280ae8d73204c35c86fd19ce1f5c3ec818f052a01ac2608f7299cf1bf440986b90f0e339c60d51eb94d628ac03e46ff8d761bfa8f2c5f91d0140e62679038a3bf519c84384ed22893fc68b0850f1e72280a42dc85b1fe147665af90cd161944968b585789b2f1af48928d970782402a7a7ce611e9d475640a8a03235a0f0463051cb81b6472a8e9cdcf21f5472e1b08314a35b1f643ed87091b9d46ae06a8084a24b1c24526460f8c1a183a73ece7d0625402e1b392cc93e71bac4f94ff18de6309c3eb818f1fe201aa42dc6f90fae2fec262885a9b2f1af46cb460f8c1e005a7f3d14509da1b323b8c7710ede190c0d786389fb71cc439980169cc70d34102869d0c8a324c64a8d5d0cc242a418384b108621e343c98e629e0320543eb4eb19ef61f1273ac6990e3656143af4bc18c8a19241194a7d8ca21d4c5e08ad309aa1a9c4ae494991e626cc90d8bf112911da60468a7c8d8b2b745768ad515b62b64234c5f90b424842217c829085e213a162c72f0e5a1bb470e86eb0d861ccc3988017058a11a436287688f9f0bb47a38eb08ed306cc1c683fa88d30f3438b83ed0f9e11a43b48e7516d5) (ReplayFast.packedGroup 6 0x235c64a8e1714962a2c58a8ded186233d426f8de1297e417408d89de9c2f1f847ae8ba3161e532c3ad92229bd72be43528afe905736844e088f311ca2e543f08f5d1b7626744cd8c95178a3b3476a8aef144e2be456a87bb19e6488c7928393226607fc2048375105645626dccda113822e543f08f5d1d6a440458a8b0f15de2e8c5e394ee9b432e546dd87e111b220ec7668ed517462be26c8d2490a71052e021814b098135ee29e8f8b01a51fd61a087f49ad700a470b4c4b9eee3d6a3bace6d0ee909d619c827494931f845244a658fc248b250cc791211d22d63228e748f970be49c145158c8a14523d5c0152a6d18f61a6863c8ec71eec89d42bb8f6e1f2a093c2bb024d1a663cc8b8c878b055c6d542cf8d32571a0b0c5d1059d036634c83c4810b0364042415182a202120a5c14b0109055e0ab8084819f033c04240d381a60212068c0d1010905760ae8084817302e404240a38146021200fc01f02c1007600e816082130074084474d9586168455f4749974a39343d346c58de62cfc1ce8b850d8a158455a46c58de60e745c2935d0de60e745c29091278a19fe06e85d3189519de5a88b05165e168417283391af519b659687b5163d19a60f58ec08c271f9c74093f282fb061c0be913c8beb07ac558439d8f361bac3cb86f3015e017c36a8bf50bea0e7430986219b222e22309c6232486184c310954c8c47459c56a46218e320f6c3108aba8c27295c5088a9716ea2bb45a88ad3160a0da459785a10d420b9484283d913ae0f5c8f780c30e363d321cec6eb0de602bc3cb8bf50bea017c92186d519760e743628b5115a62c1459785a11afe18f22faca0514962a2c5c08b8303d62b9c5588aff24be3d2459444b795e62cfc59b9075161102be3cb80ae86c7084c0fa410b9ca21f12057c79b015e1bd4383804d22f6017c37b90910de61bac36a810b06c610141e68def071209b43a4814d002e3ea433686690a0211ea202d243251a0e745c48b75160a2cbc5a88ad3156e2d0407882291cc216841948eed0f890e761ce87190fd226fc4e18c5b1b6a0e045688abf244a2b0a1cecb7315f62c949898d2524210e16350895c86c703842e9874d1f51042e37a80af0e0e45ec848810b0712060c8688aa2821702bc37a87070dd601343b4839d02160e148be410b8cd248cc55140bda4860cdc1b18f5d28f608e4085823d017a16845a58ac30d42101205ed3bd017910165a58ac316161c646dc423da6262c92085c7c5096e26cc4dc88d910822e6438c95d3162102be379805f2486424437586d50f3602bc2ca94470cda3d74a3d8e5504d608e411e84b70e323492057c05f21221bd437986eb0daa02bc8bc866d21324e8c3cd92431eba51ec11c823d0bd23494759863b09ee09ac08587191dba26fc4e18c5b1b6a1f1c202876284d707ac946423d8f365394a1c89bf0722316c80591b5246902be3cd86f300be490c84886eb0daa0cdc1b3916f0f5a1eac7ae947b015e44bc9468239021613dc5e7423996e636846a392368217042c5888d2523f9042e38c8edd138226fc4e188d918b636d4a35875f244a1a8456140af8de61baca3d8f5d00be490c36a9531273e27044df88d918b6409c3098f8514ca48cca35405fa122039c02f810b047202bc8a9923e84731e64085c05f01ce2e34223928880bf017c0c6801501ce53ac08590912b6a00540c686eb01ce4f8411c856927d1017e3cc805e8217042c02f86eb031a1e6400a93e882171e940738b8c80bf005437986eb01ce063437b805f021655c4a13930d278e035436a87190d3e543c3e38deb135a31043f3862323b1017e37b805f021749c45cb405f81ce063402f40e79e52039c375823d01ce005400c86f3031a1b5413580190de60634aab8609278a543436a810a84d72e145c38b1702162dc211ecb29209e2dfa0a9c1530109042e38c920881af134434440d59dc639b458c40bd960e2ca45978a1915e22c9477182ed2915006637580e7031a02f406a80d709321b1c08580188473481c54e4019803208e400a81f5042643ca085c0d70dee19fa06bc0bd0dee50740c680d7021609ac303823c84d7404400c410b817a1d0445a801881af09ac71740d5817a1bdca0e909129ae03540a785f481ab1bdca0e94d7017a19fc3638019047214e433681f4817b1bdc0c69091017a035404280d720c5035624d84411ad502f605e8677010902f637b909101ce1bcc0c686d502a650742c6860b002a17a43d0915101aa02f408581d103223d741c892bb170a50e45c352bb8bd2005495e92c4a2a3505c96691510ab22ba45c38b1725762c028a8cb0715b22cbc50c9150a59b2b6c5a08af316124aee1f09151873e50e2073c6f7283a039c00e91510ce5039e84880e70f320b8c07090628beb005c95c8e2e81cf42443cc82e32b16418c37b941d172e039a0c6c18d0bea19ca0c6c18d2122005495d860b0c0e005c136931f259a2e1c5a0855920c62cba966c18d2576182c303909102aa1bdca0e80170b2209b498f86f30bd2419c5c292c5967e15648318b2ca57b50e49cb52bb8bea2e32957d1ed25c63042833c6d50d8e0e3c1c683cd288917d684881550dee49c42c886c7071a4c7c634418da122055437b931d0ce62e348488155031a44f40c780150de61bac37b931d0ce6206c833418da122055462886f70de6))) (q (q (ReplayFast.packedGroup 6 0x517457e834500e6271c420927b1eee468c427888b138220eca11869711b254145ab86d50a1a1e0416587f5081a3aa420395a116260e448e0821f24f2005c16e82b89fef28043d0945d15fa0d1403989c7108249ec7bb91a3109e22ec44589c11076541472f8753167215840e6840d1fee0b6a039c7a128ba1ecc7bb8c7f00e601b40378eec80e71e84a2e87b318fe3ddc0398eed1bb22ce2039c7a128ba392457e950516ae280403982b304ea2b9459c85590ac227bc5938aaf28962d227fbcf0516c53e5e28c8b389eef1b845b14f5b89de13a42c54f4d9a8e2aba7a4cb390abe2d5a788c50308f1351e2b08b38985f351c6174f018e6e1e02776cb630dc64322771cb630dc62a1c5ec8b6c9d9b2b2c1ad83411d8b2de4760c79b15f9391e307880490b72dcc7818ae30daa216c6928e4290b72dcc7818a8313fa290c339885b20c5385e55e8b0f00822c5c58c80ed208236644ce8ad718b6037c7ea87c48e031c046d34d29996e1c8c8934131902e04c263ccad700822c5c5778dbb29b931c61ed813298d7310c4f74bcb8bfe0f7c3f54b958c8a324c62d892f18fa0bf617e87c694570ea441f4a138cae432a46dc5e90c81220e40a8988905749242a147f587b21fc60e1840c80831e6402047e38c0231e2043cbe90f223532020c7e305c62c2c76687e3160e541c3cd8aef010e2af41a08b1104521a8400c879716361c64667804111a9021e04387e305c62c2c5838b15020e3b3458c85a10f361e5c58d87751106541a3f1c08716261a061ce85698d7a32c2236c7190d4211b2043c797010d15069458e4722c1021e5878abd0f362c242a08569138215043408b0d1032021c3cd8b09020e03b458d8f5d1cf227bc760456996222bbc114869d020e03b46a18ca90a8e15a2340c79b15de2c245878541020e03b45888b1b0be22af434e82290d02350c65485698a9615a2340cb1b0a821e6c58485f1020e03b4a9f456996222bbc1148b1b1eba39e41a094308a832c6c5888b150e322c443cd8f10810f48d458480870f362bba043cb11161e2c1c1718b0b0f2e2c6c2fc8eb70a26191418e829f15ae0d9c2a08b19020e56ec0434541a95e155c35f8b0d0a5720643d844d38f221a04193446d869a0b941ed822917d2119c46d878918d5113e8358bb481e707fc2958d54803303b400c8e1708d903b658c80d5002a394200cc0ed163600643cb8b16803303b458d880b002a00642698dcf0baa03cc5878c270a820a3c14c87450da2422424e40f389a6174458380ed1636202c0cb8b150faa2b5c3cf8aef06721e343c489e514d628ac0798ba3133a268c4d38c93192a25ac4208f550a1e15041c887170e7e1d1c3a28dd309022c4491e81ff01861a0cacd9509032601fc42c844f104d134e0768b1b003243ea076ceb70b8200647808b1709a6205c07644d38032284c75b40198032134c3cd8b1689a700643cf8b1b0dda03b6073950c80332efc0b386f3161e1bb436a861b15de15a458b80f3068a006440580ec80331e2458a8ba3133a324c32e89a71082266c5e28c41134636d468d8aef0f1a29ac5158b1b1eba039c00c8ed504fe2c1c0d287e309a610cc68f89a881db1b543798b0f0f1215a458b80f315de0d143768b1517462674649865d13362f144d1896b1b6a346c5df816714d628ac3ea8ad7213a081c0768b1b0f3a2c4458488b5222a26a425490730e2e1502076c0e701d915a63798b0f0dda2c5436a88150a1e1f541c88ad70f2e3d743f84541802a394458c850f0722065c3ea85690daa1bcc5df8f39031615023f8d0ad157915065878b1515ae1e343c48a6b14561e5c3cf879d162e2e545c98ba31a3612044ce8c930cba10b45e58541160d15a628791d3051e1b320cbc72f1072175c6e787f10a1d05660c58bbe81e71a5c352869b162a2c4440b86ed18e103b63dd950c81cf1eec58a87e127a63adc9d0878d0f12171c0768b0d01ce1f74079815911564132079c5c70fba0e4458786a51ea252340cb849306a203ca0cbc0bf291a120424980f3ab022b5a073c6d501ce2efc587958b0d4a2a841ae8ba3133a324c32e842d204103b675b93a10f761f849e985c70c361e942b48f51154203745df933c80332c349d08eb70b821f849e994d907b61fbc00c8ad7161a4e8475b85c10fc24f4c1a2878d0f120c7458a918b0fea2c3c4158ba3133a32546498bc3134e2104352871f07b627945358a2b01da227445091eb233e03cc0cb8f9718611fd60ac8fff03ee0e4464d875b1ba503b638c83db0d4a2e8c4ce899b134e324c5e28841219e467c54a909d0465006658693a11d6e17043f093d3068a1e343c4831d13ca29ac5158f91162a3d7476292450e2e1c7c69486d500322efc58781670d4a2e8c68d899d1346266c4d38c931b6a2f14420865d1daa433c13f842d152a548c58390a3086603b407987f51351137e26f82a910b13b3658487970bf22c6a760cb0b0bd24ad273ac7251ce92f6685f8a8917b12f0e36d83a5040e3fb45e14dd987be376275ac7211ceb0f743f44e6d86a22e8c62e8bb69c2f00549e94ded86aa3fdc183830b21461e44144909c9bd70d543548f610cc23cdc14491549b730bac06183068a571e2c3c787930a5536864508232986329e432f865d03fe10ba415c7e11eba36ec5ca8da11b7220ac47288f313821e9ca5c8deb29de) (ReplayFast.packedGroup 6 0x10963cc842523b247545f044258a02141c2128bf5073a0b8c6d185e4884b1c2cacb8ba7093a279a095d2350f320a5c0f587b106ca575c23d84250b2a1e5c0958cbb23d60e748eb9109269e1ecc7bb83db0c7a2b1a212c4250f6104ae3d8812b084b18e43218c0109dd04ae3cb87b12bae1f3414b836508f60cdc79c8dcf0b8217442eb8e1b235a0a446a491511bde13a48af808f0116109430c812b0c8113a66d78f3d00821c143b68afd0f9e38d41148d2488f71ec414b879708f61d4431c8641031201ac60084790f32109427484f1179e279caeb81eb1e7a1e6c49f47518f6213bc026916f0256190c9618799052e1ec43cb87511cca17043e68eb7008229260f680468ea30a5c3cb81eb0f621d4430384eb180e490c49fc7cd0d9634f23a8ccbb0b2a17a43d887cd26721ecc4df8c5b2a2a1f2469e839122ea388400b447b8f620a5c3cb875108f601348b792c30256190c32085950baa16fc2f492430f3232ec3e68a490752011a3a8c0670f62131498586391fc204ac277ceab084b1e648ca42978d7e04a640c850d09de04a403484c71ee504a62778129246e1afc40c87b10a1a0a5c69086390256073c0e88eab127e005c2128cdb0e1a112a14bc4ef02521afc40c87b1246e0d94aeb850d020e1e5c3cc82e317aa179403281d11ee6190471b86eb247a0a5c60387509c6f01947b9924308963e3c74280211d1e023c71b876927c93a162f48d490c32022c71082970f2a1c5c3b644efa3ee206428686bf0f6248dc78a812b0c8213bc2f4864302520d94aeb81070f2e1e641718e850f9a490c6a486190042022c0dd81b51e4e0a5c38b87510eda48b437791708edb3d7408f9096825348dc35f88190f6214343b6853f02523c523b6c8190d7e1e6491b87b10a1a1e5c21c8443211624fc094812b20c64b44320876d247b023c04586188edb0a5c603849d2b7a1d443b6828b0da1422e845808f09e20a5a91bc50d10321afc91ac04d0f322f3a916c50d1032336c9f28786a41f2c744f68b3114e628cc56085a10be548263399242a40f3cf477651eb96fa07ac3cd8f3d0f3234f28f3cd1f170502ee2e888150a724ec405d51d98ba2205429c905b1406131c60c51518f3245428c7cc5b107d462e1ef81c325d1459e3cc9408835303bc0d4516182e23cd28a8d4090f2e2df25d4cba9135d44eead68b72a24f205404851178e5a1b32879c4310cc143468d584c09fd3300c801858d0b2213ac00b4c0382b6300a74fc3af1d3e3fb2634c6690ce64a847f44317862e085463483148e0703340048702a19747b47538a0702b6445a856c7b90e3e17f466f508f9ba20efc6e88215211e0c6284cc4410ce9423e6e882150bb6318429b8674a0eb024457250738f72011e5718ab90fc22b9c35080469fef1a74114822723cd3dde65e8e7b15913d265c48b6b170639ec5694eed96fa34f657e945d2812501c4e088d91a862db469e8aca808f2b8c56a8d7f008d32ee3108cba9dc72b8c55c8ad51afe4932762d3391382236476a4e5f8e3a51426c4caf50b422bc26bbd56111f134361cc89b3137223644208b99080e0b6455d8d0d1535351e4d988f90a322cd2659c5a118cd2a1e1148d9e8feb347c234cd77228d01ce0f38b791d8236245be8b63150e291c50083db00e62b9484a8aca80e736245be83db03ce2de403987f51a8e2abc5b18a87148e397c35f8f3d14023ddc06f83670f620c5440c8acb1b0a0e445ab869d0b2a11a2039cd8916fa01cc0f38b791a8e2abc5438a471cbe1afc6d78a01164e0b8c5a485131d8a3b5c57283670f622ce440c8cb29d8b079c7624d8983ce3fda6a3ce5f03ce2de44fd88191e9127ee0f38b791cbe043c0398f490d7e14340268bce83cf351c557937d0f7e01cc83989a71082267462d8ecd03ce2df400a92591cbe1b54a828b570a1a20444fd8ae5075233bc2ca86390c86183c0df873d04d309a420749fb93f616546c249fb81be1efc0f38b7d1cbe54145ab88110a1a01cc83989a312d6319493f8ecd1596005492c87f51b5e1b5462f8391063241040fb8afd1a9a08a438b825104d30b2c3c141e78f4a1fd40398daf0f6609a44ce89a31336316c4b58c4103ce1a5c0228d2916922f2c6c48ee283cf397c0f38b570a1a09a44d38841133631044d1896b133a1ecc3fa80731b5e1b54766927f1dda34a477183df13b63924206871713f53bb6039927f1d9a397c0f38b570a1a09a44d38841134625ac4ce8c5b0f661fd46d786d5075a1f242ca85a702ea2d2420782cb0f021c5c66f86830bd211342c5949b08e1079e3fa87b304d2266c6208e75133a316c7bb91971c1a079c7764e0d87be3832839cecd036109a61348ecd0f4d0ace34382b30d0541ae1ef920ea0bb166c5ab504186c241e2813d18f0f9127aea2e89ea9fef1e5c5bc426984d21fd2771c0731b5e1fd4a808a011dc5384e924811691eb169c70947f596da01ce039879916f10b368e28b3880e701cc3ce8b7c80e754145ab87a115fa0d1472f86d50f66517403988bd28461a5c2868d47155e2ce42ac8b2705721c5c3c082cb02e623cc47788d91882333c4f78549169233eca258ae485730eb47248a69138e05d447a40738f42517403989c710820ae46a380772a0a28043d08afd068a49ec7bb91a3109e222c0e6840d059a2b2a15cce5f1fee064c39b8a010f42)) (q (ReplayFast.packedGroup 6 0x2bc1ce86bd0cde10f402682390d9a13c42738478887b0b8c8a2948684730104171802504b21e6c7308239073210f45cc8b291696463c46b443da4860e6421e8ac90e9a1c64a8c443d85b2285ca428c0e86f31af48f583790f320e7417186710cde111421d8707061e49546c5808f22890de63cc91eb0d7a0e74171835f86f219c2057c0af0d7a0d7c33993872b221bcc1bcc9cb0cde3f9c36840af8d7a2054057435f9b2e4754551430dab221bcc92a866f228a111421d808f1b160c3a0e0c799073900960128bf5061900960128aed0f32070408386bf17121e6c1d48b6b16ea1914569869d040a2c148e88c47119e10b4632896b20fa35f20e0c30d16d61e645ba8ad30d3a00945768b8305b207046eb433b86be254a012c79915a61e6c582834116ea08a45b58645004a0cec1b28a9106f202240208ecb1b3d0de6548836706822dac3229243150e010478c836981be41e4933853e86cb0d9c1718d7901be334483c435fa0b226ca19dcb41004a234218bc53d0a7203745df843c861b009478c425b81be0c5a0e0c229067608147e58f928273142c186412b911a0732012c61b15a62a5c5088a570f322dd41b28b6b004a205440c8b8908962e0c5be8aed025604e492182e320c644bc83f879b088610e4035957f010a099c161820f03e904e6012881917060d945b5881517121b5c3cc8b7515a61a7430d8a1102722ff464989b5130a29f440141398f322dd41b28025103220542258aed15a6186c5b58b8917061b5c34e864518fa3ebc32e81f702721f1c1c88dbc82732b4c5c182d917121b5c5ba869d152e284452b89b5137236d442091e70ece29f438e84a909fa246448d8859109e07041d6840f0682375a095c2d90dae1a74322804101aa0e648da835f1dde26cc4da89ad0e3636046da88e118fa3ebc32e876703f612a427e8919123622bc42c884f04b60f4c09c8378804b02bc35f8b8306ca2dac0958aed16fa3fc45c486d715a61e645ba879b160a08a4a3d83410a2a461c38b81f70f5a55148be83130316141c5ef826f004a28b4186c5cf1fc100965c48b0516fa2e0c5ba8ad316d61a7432282e3165e490c5a880250b422adc6b88d3701a210b4226849108550096597834105b22e2436b869d0c8a2a5c52b924316a20da42d0912d1ae247bc4d989b9086610c41788d811082410c01241b383660072095c0af0d7e2df41b2879916ea0be42258405224e01043cd830d0255112e569834d17062dac5c48f490dae0ea43c689a086cb1af405786bd0f32205440c8b8916fa0e7433785690ce211141718b2f03ee490c3cd947b0cee2bb43839528861f1b3436884ed09390c3614b879716fa2bb4187868106190c3e3cb8ecb2486006440a8be6861b1e5c5b58b7515a62df47a4881517ce01045488ee082573b2c52483690f2902be14b87970f6204ac28380af0f321e6c1868e651406306c0208dbb1e7e1f343dd81ed1dc50c363cd8799015e04ac28085070f620a5c3cb836505c62fd483f90630b7a475c21c80bf0896552c3d9830d2baa011c0f58f7714fe28fc4fc88a6861b44bc186830f010a01ac23084b52a7a55941618dfe88c33a543a7444b8f362df4a3d87cd22f6300c8ba801686cb1e6c3cc80af0256140428387b1052e1e5c1b28b7d28f61f348bd916f22ea1d3c8c986cb228a11da1b2c2970f2e1e6c3cc87b1066e0d942fa955b15fe2b345b78b4b167603c44f7822928610d9614b87970f361e64057812b0a021ec41b2871722ce44ec38c91930d962d1c57d954d166e2b248a289ef0cde11dc88f916f22110d963cb92430f361e6409584f706ca2b0c5a38eff05b21a8481543658f3204ac27b836515a22dcc59f82d90d4202f21b2c79724860a5c3cd8799015e04ac28085070f620cdc1b2804706ce45bc22584610a2e12dc337917b1dda45148ba8d7288c30d9c14b87970f3617e48de83670f363d3c020917b08c219c43378213042a0c3c21d806b02a244c4801942109811186997855b0659112e14b879717ea44bc68191d7265e01ac2fc91470a3203c44e08ec51b02320c17685550082113423b842d228a519c0398b631a822db21b2c79724860a5c3cd879906ca2fd468191d7228e447c7bb8ac686cb112c8a389bf18b60ea41b2883f223e2bc2225caf305ca483a212c5a105750d96560874d057717e46b640bd88d21d92057c297015e07ac3d883652bae1b540958507066e1e5c3d287990f9a02f415d8cbb2212475c6818e4b0f660b9472183db1a9e3ddc4d9885b0c0200ec465854f14fe2f7215dc797080a0aec89392ab1e7a36bc38780bb008e0a446a48def280e35dc4e04405937a0b8a15dc0410f76292205ec797052e0e748f540af8daa04ac28387b1066e0a5c3cb80af0f3257543cd84e504e62fd41ce82e30e2202f42028291053a2f4a139c6d50e161c54681806505360a4414e83191bde09cc1c38f8122be0e349db89e7011602e48ff801e84e70104a3d82391a1a46d210cc38707da0fac00b40af9e72013409585010a0e1ec419b82970f3257543cd80af08ee1184214821923e60e748d690a48433008479c85950daa1e5c139821900d60c6414890091bde17443858d0313ce3e04020947b0472343415d40af8f323ce4283879708f610942f080af0a1e112c663959688f73ce4010843b087209cc10c90090631) (ReplayFast.packedGroup 6 0x145ea028cc30a2e36321e9cc5b0f6e0e7c0b180b70ea61f247f984b3206219544718c9505ce15bc41f85a70e722cbc4f48a2f106a2154428886f116e03141e9895f06120d5c38143d398b61edc1cf87c90b4e3fcc259865511c60b9c32c88ba816f19544718c9518b61edc1cf82e71fe61f24259867306a230ac60f83051c160a1c41a8855110221bc45b80b7055a029c1e98149107e3edc3f68b1c87a701dc1e983839f76501205bcc9505ce316c2d587ad0ce60d4461587b7073e1f2470586551fe612cc60f828700b625dc428861b0a463f3405b8a4b07061b9205bcc5b0f6e0e7c3e48c950b5619cc1a88e0b0caa0b9c6158ff30966307c143861b0a463f3442a88b7113220d4437830511c61c0c1568575125e046c0f180b714790ab63db839f05ce0ddc9bf82ad1f751fb62b086738fda316c3db839f0f5a058c3e48ff3002a2dfc39c86d70ce62d9a3f6c16318b61edc1cf87ad0f9200545a685a71fe612cc32a8a0916fe40c442a88b7106a21bc41f88e3192a0b9c1a6834f0e060c243f688bb8ea224ba42dc5591661203659486d716451eb60b1880d16f2203462d8ff30daa1cbc3cf87ac901b203462d87b7073e1f247f984b30ea6195464a82e706a224bc6158e0b1d3e4554124480d98b61edc1cf87c91fe612cc2d5861b002a058c32a88e3192a0b9c406873906a233cc61583051c160a1c2948fcd10a228bc32c480d8a461fb62d5861b002a058c3e78c5b0f6e0e7c3e48ff3096619544718c9505ce0d446798c2b1c160a1c7e688510a3228cc32c47cfa0322d323e6c64516691ec65278a09175d1eb60b188e316020f3c66494048f2b451433a45ab802a058c62d87b7073e1f2475685ab1cae1efc73782f91d7219ca32cc5750a3e077c9bf45ab802a058c32a88e3192a316c3db839f05ce1e545a689f1168628d470a8ff30f92356425985ab109e215442888bb116e21b41a88cf3060a196438187a7190a4bc23cac01502c6195462d87b7073e0dbc7f987c91ab230dc2598ead0b4e28ec4fa8851070732543db839f05ce0d44679915507051d4614392e103c51cce7cb892e82c7058c2b9c7970049145e03b814882c70b9c62d90c71c961b5447183d5280a096428b85730ca201cc3998c95143a330c0b784b31ff61f8432a82f906de058c2b789d91f9a186c796416398b6431c72586d511c60f54a0282590a2e15cc3288073222e330c3288c950f6e0b9c17c836f02c63bd42ba8ebe8e67316c1cf8523107e1ccc88b82e28e6732540b145738a2e1d4c62d90c711c60f54661816f1c9612cc1738ffb0caa32542b98c2b049115ce3cd91e88a2f316c86388e307aa330c0b78e4b096650141738ffb0caa32543db839f0a2e00a4053885510a2213444c88b710da21ec3998751176e15cc4af834f019a32cc294814900ee3634497457383be15cc1054751965233b42fa4573a18e05bc1ea82f906de53b47878fbb11de01dc3908c41029215cc3f6473398b6392c86384b311c60f54661816f05ce3fec32a839f0f6e3254a028517005221444368855113221340538523019a0d3c60f81df018a082c0f186d7149651c459d4517860a0c241a6834f0056077c2fa8855176e145a32acc950f6e0e7c1738095012e19545378733151e1db41ea840b11de31043a880bf060a0d3452f476d8f2e2a5a3a8ca73194627bc53d906314ed1d364f990c88e6732541cf82e70e6602fc8a147338caa239c5374673888e472232acc5b101a148c2d08a771eb219cc54741e38caa078a20bc4171d791c462d38c5e8e1710e4536853e8e0f0e6462f4705802a178400a80248df343b400b46998d022bb22f0c5e1170d1a060128ad306aa2e1a33bc0251de118f60128b868c2b507477845e18f4a00542f08b2f0b7a3bc22f0c01524c1175e80886150b15172e35880448ad3017c2b2454f88aa135c26d857885e7192417988c68a2f226410545158dae36620ebc8511092075a277c4930df2172cabc414f831e062c0a7849b098113a62de8dd489cb034c29f447b80420c3a135c299031601aa11cc7330d9a098498d413b827602bc68b869902771e6430d9209015e0094171832d08f609ac11c87e7138226fc4e18d4318b6245c6da84e5141a294c5498ad116d22d3c5b98ee517660b6468f82270eca1b6436d84d109fa246448d8859109e168c09d8c2289cb2fc449a844b14fe2d145b08ac713f2256467185a10d4248843b290390af108e6196913b0e3233a49898ac9168e27f45418a4316c21b5c11c844a88f702bc01282e308f62d945a58b6f0bf2354a113c2270e4a0f746ca44b78dc22ea493e447b815e009417184699a06339c69285f9197a2d3a225ccbd0dae4c4c4d743798ab617d21afc9af04733ac44d688f70af61b5c4d789ad188226cc49187e70fd634fc38f819f175a244411c84a30862121211ccf9d0a6a029c53c41c198e64892057c79b015d044e2d085f923f502be11c86bd0ce602bc0e0835e815f02bc92183790d7a00948b387990896044c234447795622bfc6828b3a88d3481c5a5444b9dda2ca2089cb7b1cc2144c2d08d3d159a2ac4aad8aff16de1fa49a582291382390449188d9085a0ca40898534847308e41bc956284731e6c3cc8238887b35a45604239873a1af4338866f042a084c21e844500d610ec3b4823922f605441c4423986f2)))) (q (q (q (ReplayFast.packedGroup 6 0x9569248c8d0a7a190c03580dd244d093e2ab8b1e829b054c26041019ca21ef45a740998f121ed43418b46812f09bc1338157029a124403540958116023410c915e81272d2c0838b4c80e3357c4d7404f809e297a037d249172d01b61c4805382a201aa028c29112a9013e1278a8f06b6013c2358a5a809f01b4037805100e2013c02980951e6a025c049824f151e1a8c080809915261e9c4d18c6504aa08a453389a710821a040fb95b10e720e4446e8a6288d7093c43741018fda01b4037805100e2013c02980951e6a093c54786a315161c6481f898710761d2204cc10114c602647c88a7a813301b4037805100e2013c02980951e6a093c54786a3107a093c547810114c601b4037805100e2013c02980951e6a1a8c2358c8f013111ae036806f00a201c40278053012a3cd404b8093049e2a3c35182550452299c7c381f70ed90406036806f00a201c40278053012a3cd41278a8f0d460be444c89a318ca040423588170ca911ae3f6824f151e11ac53d85a914d61c2485d446ba2d229ac2358a770fda01b4037805100e2013c02980951e6a093c54786a321d629ca44cc24f151e01b4037805100e2013c02980951d4a3cd2437ca8f0ac229ca3f6c24f151e01b4037805100e2013c02980951e6a1a8c3f6835b0f4d1fb61278a8f06b6268c6328a9700da01bc0288071009e014c04a8f35049e2a3c351809701260954114879f14cd1ede63289a30e911db618983611e7519ce5fd86ca849f1db41278a93020e1f843398a7f0e9b2fd4057467380da01bc0288071009e014c04a8f35049e2a4c0838a8b0e321a8481f89871a8619146a68672849f01b4037805100e2013c02980951e6a1efc1278a8b0f2e2a5c09d8cbd17ea29fa39cc3a92b61093e12783410ce5093e127927b0f36299c1ed876c849f01b4037805100e2013c02980951e6a025c04988f311521ce434e8a7f0e9a1e6c0fb8a670452093a3a6c06d00de0144038804f00a61d3239cc8a900da01bc0288071009e014c04a8f35012e024c12a82290ce71e6c533409580e201bc0368053009e014404a90c88aeb10e429c4099872256c204ac5750f322a3c1ad809514fe026454586eb1b4e3f7204cc09701321aac3398a3d03ee268c3388db5197102563cc8a8f0d5202543ce8a968e070d5478246b78dd6445a339c6ab0ce628f2340c7a70ce730cc7c345e7ab220c342f38c2c8cb312ec368409586b6025c04a87a7134e210420683db0f42299a15bc6cd0efe296415b82de8c23268c78245758c220d6c2ba46559f6a29ea2bac5750c231adc54745ab851e373a2bac5ab134631942ba45ab80a2014c036806f00e2013c3588f05216915d6028805300da01bc038804f0d6242d434b81011f0e07dc2ba831907221ad45458ba3190a56c22bac6970d62040453985590ac229bc06f8a5a8a2f28dc8a38a3287c7516426043d381660d544614383810a14f21bdd2710c110c2602f8e7104ce0e32156c05f0b9632c213ec27d0b4e169442a427d8f921f141d686e110a909360aa8fe8823b2cbc012944881834924645806a816f2f9c6ee40b382c602dc0598b87192a0e7c1738681060a03045698f43146a00ac156865518b61edc7f9824d0f9102ce62d8ff30f6e0e7c3e484b301820a1c01582ad0caa238c17383d5280a330c0ef816f10aa25d408e892f0aea02ca08ec28722d902ce0608c5b1fe60a1c3db839f0f9212cc32a802b10aa22dc41a888111c60b9c7df80b3029201dc0cf838281833254173839f0612316c3db87c90a5e3254679816316560f4c62d8ff30daa369c64a82e7073e0c2462d87b70f9205e4014895f018214a4055827d023a033213ecc5b0f6e0e7c3e48ff3096602dc32a88e305ce21a4437887b106a356413e8ffb16d60dec1f285750291030664a82e7073e0c2462d87b70f9205e47f984b30052257c0b18655125e0f8c1ab80c1149e2d9c85c8c7687c70b9c64a839f0612257c0b182f907c63ae45b343e398b61edc1cf87c902f23fcc25980290caa238c1738d591aaa20d442a888110de22dc3818fbf0b42145a1e9c2ad192a058c6798b7e855b19544718c9518b61edc1cf82e71fe61f2481884b307a6148c1f185a7055a257c1848029106a215443788b7023a1c0a156c3e311c6316c1cf80b70ea61edc81887c91fe612cc32a85a70056215445b82ad0aea22641e986d7192a0b9c49781e3018a1a047e48b6a87c70f4c2918c5b0f6e0e7c05b87c91fe612cc8188655192a0be41f185ab005618441aa82791c16186c7e6461187c616ac62d8ff30dae1edc1cf87c92062238c33943e386de0be40b180b70ea64fa21e9cc5b0caa058c32c8a09016e1d4c595837d115e21ec3db80e9170e0f4c1cf87c91fe6238c64a82e7018a184418485290186145c49783e306ed19661e98c5b016e1d4c7f986d70f6e40c41cf87c911c616ac32c8b2f018a19ce308816f26fe0ab40ef9129116518460158c5b1fe61b5c3db839f0f9212cc818865511c60b9c41a88550ea2220444c88b7125e082c15680b30c2119662d5802b18b63fcc36b87b7073e1f2425990310caa238c64a82e701d20df442a887b115e22641568517060a0d5410580090c23077ca69451798b61edc074839f0f923fcc47182e70a52030c4978149033e145a2d5c39f192a0be475c895e87c70f8c1f28d8d0c21) (ReplayFast.packedGroup 6 0x1e6c0368af30e2e1a0457b8797004a343c4df879901662b541b2855f153d05363cd8afd00da1b2457987170d022bdc3cb80251a1e26fc62d87b30f7e16542c387c907220e347c1406d833e1e6c0948afd0f2e009434090770d9a1b2c249849b00da01ac25a828d051e099c0a6853d063216543ba414d8082009404280d315aa058c4788e4480db013c001879b02520f1c57f868b15fa067c365849b0d9a001c7818af90c8a1e5c01286810f662bcc4f081670b920534020806d0dc21b8c426827103b6341c29e80e115aa36ec47c949884e31724032827102a64f2c2c6414da8f209bc6cd91410299067e003879b02520f1c57f8afd0f2e009434090770daa38742e485d700da01040aa906680db1e6c3cb80250d0241dc8fe40078f3604a41e38aff15fa1cc4003939b283256a424c85c912aa1642003c04f00061e6c1e38aff0d162bf439884cd1e062be43228797004a1a0457b90770f662bcc57a8c290b36001c74886cb02ce1b544d791ef135a310447b8ca31a7e15ec1b980b1033e3b42003c003009e1e6c3408af715ea166c61483c715fe1a2c57e8731099a2be43cb802520ee1ecc57989e108fa125c24685791d62245c48a86e1137e26dc65187c9079a43c41c880411716001c036468b97ea04a2340c79b078e0a5c57f43c782521efc3cd8f030f2e00943a98bf5078d19663cb879b22be4edc1c341298f2e00943df879b1e0604a405783c682531e6c5798af10d7e155c0948af68c3313cc30c46558b7a0b8a31ac04f000627b456d8ac1167e492c57945f3809e000c5708af9124a27e456385f316d10bde00182f68ae707c432c847a8a572e7438341898312190228bcb71162e2b3ca3f8b0089d718d458b44638da613ac8c6439d8f765392080ce7f16c903b608080ec872b1a8c5b7435f81a20c5217dc7a51e0a4d02129c7d51d5d00fe04d8559007d026e56086ab167501d603a8ac1147a2cea03ac5590f4e00fe55f86ab165100f63d990648077013c00185a10a261ecc36b835e807306ec30c4003943e00fc5278003148600e446f89a70102195451f4039807e293c01c8a270006290c01e803b23820f6c3ce8a56807300fc527803906b6287a01cc09b1436000c521807525fa00e450f41e7901622442e891a11c0214e48c28e25078500e603a803f149e00f401c8a3f1e0a1aa44d18c652092094c51181f7208d026e519803f0ac2293a03aca2f007e0e54527403f80061e645214003800628ca003c7311d4d00165ef826f2aed000e00280030f2e295a002ca4f03ce1a8c50f400383ce291c0018a4f0d3e1a6c5258a3f0dd6369c7de4003807e14ac51b8519007617e42aa892d12d6320c4e08929122e316c3dc8075000e001400189c905f628ec04d8a4b020e294c2cd85790af60e746fe87c90dc61b840b68a14873b14ac51b8519007600fc2fc855519062704496896b05f628ec04d8a4b020e294c494891718b6272434042fb807e14ac51b8519007617e42aa8c831382145c2958a4703ce118c33c87170e32292c17d8a3f0d3a287a17dc819073a3f7c3be8505228a1b2a0f3c52b146e14642318679007a00ec4e4803f03ce293c17d8a530ae61554494892d18b6245c4b58ca90d1228fc38b8a47073a1e5c52b871914961a0451d88192bbd1a0602787b50b3637f43e485790af60a24253816d049115ce2fc857285f7079c527868105f6291a340c107149614ac51b8519007600fc40a880714ae3acc7bc915a85f7079c527852b146e1464231803d007600fc4ca8a3f195225b447e85550f2e17e452b41e78a5628dc28c8463007600fc1ca8a2f0aba158451d8a1b0d02259c4b6896b192623f44d185550bf2295c3458a3f0c8a079c93a842d0e12294c3da8c5b0f4e0cdc3e3892f07220bec83c8a228e13174429c41e78daa079c95b8a5283cf1b5451f86d703ce5784525468b88c648ca340c463007a00fc6549233147d14ae2958a4f0d02157451d46818a56293c7de85bd0a56293c01e803f1e5228fc34d8ca912d6268c2b08a1b1b0a288c3818a1e8a57005452b84630cf20b8c34085bd0a56292c2028a53197a3da2202c815080914ae1719063017e16f4083852b14a60cdc3cd8a270d1636145118d6318ae355a345c81905c616f4831850d1a4206147f04681802a295c51d85f10d0224b4641896b1382026c525810714a61e6c8e28a26813700f401f871901361a2a340c01514ae28ec2f8803b007e15543c587930f36289c52b803d0076333c1ed954288c71a0452784630d7e292a231c03f007a1a5c3db8a3f195225b447e870914461a04527803b08c628ec3cb8a57197a294c44181ef0ed9118e01f803d0d2e1edc51f8ca912d6270c4b688fd0e12288c3408a4f0cf200ec3f685550abe17ac50d8a3706ce118a3f6c78b0a3228dc00a8f9514ad1ede34086bd149d1c2634b803d007e28fc654896f115a1c223b6ca370a3217e42aa4709947e1a5c01e80392622287a340c697007a00fc3b68681147e32a44b589a327ed1a062b08a1b0ab228bc35d84470e121a023b6c697007a00fc3b68a3f195225ac4d18081143d1db62ac8a2f0ac2286c39cc44717411a06223855d0ac228ec50d867f0d0219d2384c69703ee1c245d08a228e13287c01e803906aa1edc1294681a122291a32aca330ab24bf451745a985de361a235c4151d75)) (q (ReplayFast.packedGroup 6 0x216211cc003009e20da0f7c003009e214a03ec003009e01f20cfc04f106905b6027885480b7013c02d4163809e21420a6c04f109d0486027884c816f013c797406d80062092023c79905c61e6c023865520c641fc03693092a7a02dc4aa829d05360a441c3907f0586559421c815c816f1e64171804720fe1954036930920c6478c0908297016d04860bf8f8b226a302c05c40b780da1e640238655080a1e5c0128b7b16c6058c090910880db01b402382970f321954a6b82e320fe418c2028797016e44bca2581290d1a1eac042849300d6083c23084b482531e5c3cd8799098e01ac14e829b06260cdc13940b780da011c14b87990caa535c171907f20c610143cb8025221207b402084e9002e09b498f80b7098e01ac14e83092afa47fc1638a44816f1e6432a94d705c613a400b826d052e418c20287970d1a1eac9ce91750d9a124c76f826b08c202e2036c79917ea0b8a023c79905c61e5c3cd8bf500da05340238365025205b405b85950a7214f421c80e1010a01ac70e8265041e08e49a340b78f32011c3cb8025000e0b8c5fa836500da0534094816d0f363984a98819f16662cdc59a8aa515823b4c05b8060833f1e640238797004a001c1718bf506ca01b40a6812902da54c40cf8aa915562ab454d85f100c247ec05bc717016e01020cfc00701e21e643cb802505c62fd4023836500da0534094816d0f363984a9883db0abe2d545a98ac524ba0184194871711ae02dc62d90bc82db53a49358d028253171cac089cd1ea1011e3cc82e317ea1e5c012879b008e16542e385f30252552c88481638f663ddc63441298f320b8c023927100da1e5c2e382790082099c8a98595004a1e6c70e8b8b02c643545e887171fb63e042c18587047e4c5c1c8821d233655941e684c101a629a4a9840478f320b8c0a6806d17ea001c3cb80250f361e9429e80bf02da07bc09480411eba1eec9cf80470082001c3cb879b0f3227044df88cd11b23bd47a28fcb1e5904a63cc82e3033e04a20f7c04f0006340ca7491092a9617c43d98e0f1196229a0b6c79905c614f40368797020e09e402080b71fb6056c9dd8ede829b1714645413595922b1c65e8acc80db1e6403682e317ea499479e80070f2e0094090859500e6334c1668b5682431e64171927700d214e429e9309087254f405c917b04c6083c32c406d8f320b8c5fa926500e605b493b81ef1e7a1e5c012879b00da09e470b8121026a16540a68538826b01cc3e28635135a310409a93dc82431afc3cc82e30f2e1e6c04785030ed208fc9f2907b024211c421c815d04c6480cab241218a06116c278815d0f020a6cab2406d8f320b8c5fa926500e605b435f8daf1e7a001c3cb80250f3601b44d989ad1b0231049ee85e926a24cdc090853f085a197434e83db0259048693b80650e1640342c685931c52048429b84e308e101b63e287c70b2a0e44a87806d0a7905b69328797004a1e640f782e317ea53a468185f1275e001c0b68e43221105b63cb879903de0b8c5fa8d0306ca49aa0a6cda50bad02de3cc82e328f22e2c514931b02aa3d947f4406da01a3fa2003c797004a1e6c3cc8f03000e2c0c0838aff0e3201b4020814d05c607bc20280b7219a1ea44e3884102da5354138416d808251dc083954715a905363cd806d000e2c0c0a686bd061a2bf20a6c79b000e2c0c0838af30f2e009457a85f90f3201b4020839d137e30a47818af90c8a34cc3cd80071606053457b888315f905363cd80071606041c5798797004a2bd42fc879900da01041ce89bf122e30a4781861b09c205340b68ad52b6609c63cd80071606041c78180e581ca09361df8c191ba2322a0a6c79b049a2bca036c797004a3c0c3cd8af3000e2c0c083806d033e2bd43cc808915aa059c0338065029a2bdc614816d049b2fd4ad9416d95fe278457c899102d9067e1de898d049905b602780030c8a1c643dc915b1382270c6c08d4311f23dbc6da82cf20460bac7b38bcc829b041c734912724a61c3a036c79b000e2c0c03685951d82449caba92ab09de165c6458af080db1e6c57e879b000e2c0c0368af30f2e041c3cc9127177e534457b86cb290e01ac273855715e2176422184ca80db1e6c0038b03020e2bfc7818797004a1e6423e806d05c607bc2498129a8aa01aa036caf315ea30a43dc85f9224a456a003c79b15e63c0c3cb80250f6604a41e38aff0d022bdc83b868b15f22bf4322800700da2bd4614859b029a11f48a285791276245c48a88f9137e26dc6518d0f0f920dc438b804117163954829414d809e1e6c3408af700da2bd42cd8c29000e3c0c3458af90c8a0f1c57f8afd0f2e009483b87b315e627840a6804102c6099c13680170326067c748806b0e2e12846878d6d138226fc47c8c5b122e37f42bd86e3016205b4979419f8f3604a41e38aff0d162bf40a6804102c609bc133868115ee01b457a859b0f2e00943d9819f0f920e441d48ad501c2444a0cfc79b0d022bdc0368af50b3630a43cb8025025226b462088f721f2063c7b241638da21b4c70e82c522c63f6a0a6c79b0d022bdc0368af50b361e5c012907723f501b6003879b02522bf43cb80250d022bdc3d987bf15e6067c03687171a1e26fc62d814d0bae1b442ca92710f92099c7c1414d8f3601b41e38aff15fa3f6c364814d2776058c7b1804082c7) (ReplayFast.packedGroup 6 0x947598a651382352447c81eb004a02bc2d4827d0c8a17d209dc799011204ec1298d970175094e04987991086022409d80930c8a365c6e3413b8082011c3cd879701263acc01287991e9e001a072c79b020e1e5c02380931d6600943cc8a651382236409d808904a603947c28b3681cb041c049879b17ea0392129ce3f06ce394a09dc79b020e1e5c02380931d6600943cc8a651382001c09d88f904a62fd405d42538f2e009400383db0f361e5c02380931d6600943cc8a651382001c09d88f90a46271c42088d9119a26fc334825313ea2d5456f8ec30a4229d419c846d01ee21a4899806d1aca0c1c1d380cc84a723e43cb8093008e3acc00380250f4a0c2412988cb1c1d094e47c88d9119a1e5c04980471d66001c3cc82530a4233ec07b86bd17ea2d82290cc8311b2193432582c301ee0cae195855486131e645fa8d1084a70ce453a8523122e0c8c19281e901f203dc434913304a604840668305060e0e4c2258b470b3212942bc814708420c24440444b97d201b209dca65138e21044e289511382236446689bf0276112c28c8eff0a8a33ea225c9ed16662cc459b8b3b1e6214841ed8a9919f60ce438c822d22660b0c184887704a6048427d8599129a3a1c0e280fc84a70e9c8e7413b95b6146456e411f9c062c9205dc7cd166d021e60e8bc5010d024e05d879702761e5c01280bb008e024c58f800707b6112c083883716522b642368abe8127112c02380070f2e00943d2811f11da024c1298add08da2b0a129c797004a011c3d288ed0126112c38c881501763524003879b0f3247540448ff104a6010476e82ed102626fa476c797017604ea14bc33905062364018411f800e1e5c01283db0f2e02ec08f813b852e04ea1bcc2c30241047e3cb80bb020e0de4057811e86f30de459d411f906e20543cb80250f72112c02380bb1a92001c3cd87990e321fa44e088ed0122047a476c7190f721fa44e08d491b5e2fdc47c4837902a041c3cb80250f72011c05d8d49000e1e648ea80891fe201048a88daf05da4184902444b808e02ec0038797004a1e6c3cc8b252a9a20dc556829703d6112c40a80af16c217d45718ff116d9112e3cb80250f322cdc0238b47164a20dc55681eb13de26fc62d8b73089602bc5b048378f32156c59b4773847e04822facd4913fa2d1c6928b2515921ee411045a9a0e62b7213ecb61158e11b457040bb852e02ea0acc9ed167e20f456d412996e62da45a78aeb0c8a14643b940bb808e001c3cb80250f361e643d28bf50176490c681827d26720f6c4df8c5b025244242d482e51c1e0ce42ca88cb0a7a02fc41b8158825317d43cb80bb0f3200943cd804717ea09f499c89c111b2001c1ed8d03225e04a429e8d85043603c468283430652010410f80c1087202141079564825317d4094879701761e64012879b008e2fd413e9339137e316c9218595249214dcaa58047000e1e5c012879b294248446fd80730ed24514a3345f582521e5c05d8799004a1e6c0238bf504fa4ce44df8c5b1382236468180070a7214fc2ca92490b52037c10d8d0500820ed4aa5921100e6099c8ba915e8b530f6c88482e5218e05665b98b69169e19146b741298f2e02ec3cc80250f36011c5fa827d000e1b540948595004a4844aa5412997ea02ec88186d50f321e5c012804704fa340c003879b0a7210b40ac8d85025105660129339138223646c083db221229d472185f516e635045b440bb97ea413440a91d90ba21f5c3ed8159017511a64e0879112d109f668185f908d22d2a001c0030b51013e027827c8f63013c3d84751809e1d42124c04f0491075e02781d691d3000c0278c7091cf013c99048d18006013c88748bb809e3fda45bc003009e397a459c04f1bd5229e02780031bd9226602780031861137e027800309bd2246027800317b1220e001804f1ad521e60278003212909d6001804f04e921d602780031c4d076602781d880ff013c03f442f809e000c2174013809e004a437c04f1291218e02780031f3d2176001804f1cc52166001804f20dd203e001804f101d2156027800311d9214e0278003151904ce0278003026521460018ec8909f000c0278f1a909b000c02790a2907b000c02788a6906f000c02788e8806f013c00180368443013c0018220906b000c02789de9067013c9424211800608421bec04f06f920be0278bb0905b000c68348298006013caf34827809e3cda412c04f25fd20660278fea8fdb013c77c47d5809e000c76b40318006013c01847b78006013c8a547ab8006013cae245b9809e16e23d4c04f0006566a3c5c003009e39ca3bac04f0006218a3b6c003009e27da398c04f000621e2385c04f000633aa384c003009e309209fc003009e04fa141c04f00060a0a35ec00321711a2e001804f17b91a06027925a8907013c00184828cb3013c9274655809e000c4d445f38006013c8fc43b3809e0eca2f8c003009e459228fc0030a3d175e00191588407000c02782028b2f000c790458380062862281c04f194113be0278f7088b7013c81d4405800629e21e3c04f0006312a1cec04f00063bea1b9c04f1f990dc60018f0686cb000c0278874861b000c419400f8006003a184c003105d0b8e0018828859b000c0278ce4858b000c41642c38006209a139c003009e2eb2138c003009e217211fc04f0006))) (q (q (ReplayFast.packedGroup 6 0xd6c3d28a55021e2e3405f80df14a208145e1830706161e441d381d70db242722f1c00f120917760038b4d0b97216c58f43efa48649641f785a9a7f6391a2b2c6d705b227422a5c71f04e515164ae904b1ec114de4e593d487df1efc9218e510f6a0fbc57a83cd0f1a001c3ce8b4d0a432d1ca268ac289ff156433644e984e2227c11843ff89be04821b3c3ff0e8a0d9a1ffd4b507fd11b638c87f488cb01a480b44418fa2538c5df4437a5022cea1fbc3f70d4e28c21fbcacd0d3a2dba1e5c07d117e0b6a1e2c0650cd60a4c609436787ea0fda1a1c83508110cae11f905e86134404576427d81ba0642129d15116f105667638aaa825b45ec8014129a00e41fc30b404782f60dca012c0150116056c2748129008e008413e80251aa20f340dd83ed0b1a4c742ca85c70b8a0ed49989149071a037c146800706260cdca988073025a2e1c58080892421009613e80470042056c01285c725f61632012c27d008e008497d815b04fa094c2748129011a16342c985951b4a1e6c5bd80152662053c4d68c4100e6009429f80bf061241dc0ac8cd71ebe2b7a184c01527ba0092129c25304fb011c643849b202249c41339467053a4302129c0470042056c045825307da3542129c015266213a409480470042056c04587fb16f235441e681bb0b1a16549ae812d84a6053c4d9883b05f604b47784253937e316c0a785950ae907ae93f8d66829f01cc3e2413b82b6022c83d83891aa2053c1e5404782b607ac2c6931d002a41ec09d8267012a0a6479c83ed008e1b3412981f50d261e8a129c13b02b607ac98e82670b1a005483d80951e721b3438b80470b8e0e4427481b7079a165426080d3002a54c45348ef083d704ec0dd81b9247607ac808424f8d522b2a09dc08d0d1e06ec91d815b23e104a60ad808d008e04a409d907b071e49c498e9011037207ac24f83c5097a07c42b241eb82b60e2483d849323da053c035413b827606345e8868d04ce49c209dc021008e04a40ad8daa825304a429f815b03764c740db8667286e11040c68c0b098104a60ad81bb0b1a4c7429b85cb23e50396303858b09c618ea065c71d1db1024e0ae859081132d6c59e93490bd600545a640319c5a2fc4090402f8f22266c5e28349101e160c7088270800f024c044802f1e3a0224017879901262d7409d80470f2e0094921800719ae27040728bf5025100be09d8093008e001c3cb80250f32032c4fa8b4316aa14641ed802f01ca0a5c56f402f8f2e011c0498eb30112490c01280070196333c4df891718b6270446c813b168614643cc8b5513ea00bc3cd8e6f0bba484401890bd0f9215ec2bc86d515be0e4409b847d06ce402c1c49003071a0c541898401051a07c4068951b00d610dc232842a819704ec3cb8089008e490c00380250f320f6c8e289c1137e350c62d80cb01ca07ac2cd8cef13ba2b8c5fa8ae1157235fc45d41eb81ca1e5c04480472486001c01289f115ba33bc68a883c81cb00bc0448093008e094a065c0070f2e009409d91c5137e316c0498089008e490c7598e6f23f648443e48cef07560eb412780930f2e02240239243137e316c73787c9072201046a489171382248c017810f1d661e6c2bd8579026e129c1c490030802064c072814710fe2204436819f019600b464c40e58126011c0448e6f1a9226fc09d87972486001c3cc82f101ee24bc2ab80e5164900be0498aa301261e5c04495310276001c01281eb005e157c4fa803715bd07ae0498797011254c409d804724863acc00380250f322a9c5568aa913aa14641ed91c50b3626fc62d891717ea15ec2bc932f155611f43228e2d14e235bc8fd87c9202a1b5437082f1075a1b2c0908fdb10f6064c0a3402f82761e5c0038047012609f428c80f10112490c75980250f322fd418481eb0b2a166c29e853916aa038421c84430c8a0f6c6678343010a01ac4b289c1041e010446c802f2ac90c262af8b5284fb157c5a141eb81e214642af89f516aa2d4c1ed8ccf2422191437086e3138226fc6b78c8318b6245c17782f10aaa1f242bc845308a20eb450a413b81261e5c044804724863acc00380250f3227b45998b31166e401459f83db199e26fc4e289c718b6254442081eb154a04ec1a181cb1d0e2a8c3a9840d081213dc1658281075a2fd435f8b35135e013c37086d5117e05343c0891b0e2e13fc0308fe283d7022459f8797008e490c04990051d6600940038ccf137e316c6778adb03d6094e84080df0bc507ae0448b3f0f2e011c9218093200a3acc0128007199e26fc62d8cef15b60d9c48b89c112462cc43cd87991a922c7463389af0f9215ec2bc80410daa0e4409b847d07120e3418a83130ed202fc14681f10a6a20c421694871fbe23aa09dc0890f2e1e643a68d0281cb14643cb804701263acc01280e5125226fc33e855481cb14643cb80470112490c0498eb3000e009462d89170f9215ec1c8813721f20e244e083cd11b2320c19540af858a09c2044c007015e0bb4020808905ca1e5c02380250f32041c3cd85a8815f041c3cb804701263acc00380250f361e640578eb70f7202245a38b3115ba2d2c38c80e51dfe49144e088d91a862fd467d8b450a962662072c0470f2e009405787b91662024c1278fa0815f041c3cb804701263acc00380250f361e6453289c101ca352447c813b1546) (ReplayFast.packedGroup 6 0x162c30b8b1306aa0da6a5c81ed16f90d563d3899d1346324c6da8b77250625643b342ada0b600420ebcf99228d040e88680118f4a2e3452a80110aba040c5288ea306aa11ec97c8b5903ae2d4c22382ad0a7e1e9c4ce899b192a31043598b43017e03746308dad16aa456c5af8447172e374433a829903ee272c18382e522fe3f3c57b42ad8f4a2e34008855d03ae2d4c223847b1d464be40818a5106aa4d747d183d30f4e2c344cd8c41092a0b9457b8b970b2a0f2462f92fd13960e445ab8fcf055a0da224ac4470a7e02fc3d3899d192a3e8c18381f7172e0f262ca8e091acd075e008855d08f62d6475192f90f4a040c5288355171a081424a84e503ae4d747d186d71756097c332859505f702fc95141d789ca00442ae8ea3020619443d28a5106aa081417d899d192a0c0c0eb83931619075e008855d0f4a040c5288ea306aa194417d899d09ca2e3412f80bf1ea22d0c1e4864516aa081464a830302ee266c62089a318ca11ec5ac8a55092a2d5c97c89f5021e14dc39f90871e3e37440eb85430db2554229bc0110aba1e945c68f5116863bc48a38717210e2892272c0110aba11ec5ac8ea3020619443d28b8d14a20d5424a820525f227d45c7878d0f221e4c32f86610daa1b5c36c842d26ba14dc810841516860bec4ce891709ca3acc5f1933c89cb1e94008855d02062944172879f15ed1256a588b5888f71e940818a511d4600442ae89f5171e2e3423d8411087212546d38b530a7e02fc27245378f220ba41758661001e4b1a272c2050d520d5417d825f133a1e4417482eb1926427433082c3096223fc21a44958f4a2e3423d84391caa17d223dcea30f4a040c52880110aba29545c6823b09ca17649ae84950a6e03747d9847b16a512563d28b8d047613942ec85950f1a125433345d98bb63242272c23b0b2a1e940818a511d460d54008855d14aa2e34308878d0f2245fc6d38b530d52081433385db0bb2139417d842d2339199e75187a502062944008855d16a61aa41aa935d0752317a2ecc5d91ba2171c955861782ca273a308c0110aba2d5c11d8ea30f4a00442ae8a55171a18442ec8dd10b8e1194272844716a61aa45a191df061e2c3414790eb1a262d7a308cea30f4a040c52880110aba2e349ae847b092a2d4a23dc35508f608141aa8ece88f732544ce8f0488cb17646e885c704ca11ea11dc465047517d6008855d0a6f38745ab44658f4a29545c680dd017e3a8c0818a51002215742328af705ca097c1558b5284bf0d5412f44658f4a040c5288ea306aa00442ae8b8d0f422d5435187a7133a324c5cb85391ab62d4a11dc7a5020629447518355002215745c68543085a111c2218b530d52081423287890f2219145aa8b5705f626744cd8c93192a31045e286651fda1b541c891170f421e9475180110aba2d545ab86b50e5a1d4c0818a5106aa2bdc3ce8ef104f2376c86c8b0d0e1643b413783cd04761b2cabe92310d29119675187a502062944008855d171a150c2238b53040a1aa421683550cc22ff430843c98a323e9c49743699d66360a081c0110aba2b143d28b8d14aa0da43d28b8d14aa36143d28a55171a037c29f8595002215743d28a55173a2e3406f842d088e110c21c810326ba30647a88dd106323c2c146830f16ad040e5a986a91f460bec5d58c5f1ace26745ac83910daa2d5c649831903ee23ac7ec911716a900463d28a55171a00440818a511b0a037c29f8595085a111c2218439166a0f2459f8ac1256211944ce81f718b63ea44004465966a2bcc1a286a905f626746498c5b0cc2199463380bb16721b54584879d22f645d47d488eb22bd0f2606f8d8518323d446e883191e160a341878b3882072bcc172833f02062cd456084650d52081405f8dd30bea2cfc7a885370a7a37442ed8b39177e477c1e445f595e60b9419f810315822cd435482050752374a2f5cb3f166a2cec68189531f5915ce22f8f108a6f2bcc172833f02062cd429f80bf08cb2b0412fc6a9040a097a1e4c3931611040e223853f1caa02fc91986bb15822cec51e899d192a040c5eb40118f4a2e3452a836914a2004424a8ac1166a0f24958899d192a287458492a5133631044ce8917192a324c59a82050d520d545998b4116721bb45f387a1166e02ec7ec8be5085a1e4c29c91910b2a1f4c87c8b3087932cd410286a906aa2cfc3d3899d1926316c64a821787520c2c7f68303017e19843c6842d1a11004659d8ac106b61e945c68a5506d2294451e899d192a004404d89ed079214fc72a85390bd62cd408182170d66374471c80d3003e19d40fb89cb053233cc1c68b0887932cec560835b0f4a2e3452a836914a228f44ce8c951926026c4f6842d088e10e459c8b350bd6145450e8f610a7a2cfc58486d51b52477c6e843699b0a3f4c12d80df20f22e44510853f031e083c221806a842f111c59c82ad08ca19d42b982168207424459c401181362cec56087a5171a29541ad8011088e4bf45cb8b370a7e39542ca80bf01be2944937899d18b632540818b3f1e1248e2081c0df1ba2318471c867503ee33cc58483ed0a6d00463d28a5502062cec04d8ac1171a27b459a85eb0bea29446c28fd306d2331483c853f27460f2479c87d3002117d6040899d192a145450e8b3f16722c241f6853d258237422f5c081134631944ce8c951926)) (q (ReplayFast.packedGroup 6 0xfbe1f78e508f37193416247998d362d122b1c39103ee001c5a68567154e158c46e8af48ac7001c5a682f9050a1a9436b852313e20d14a1183ad133a324c62d8563126a2eac29683070cba19244194563800e2d343529423134636d44ce8c9313e20eb42b182850dae1e2493e814d12362b0c6f190d712b91e5e2ac8b1e8f2b2d1400a8b6a8ebf1b4436694b509da45da3acc72d0f011d5e29c853d0886450403546a78c8a32a415984e884bb169412e40498c8a1c6435389c1138636044548d431b6a198412b89990eca10b40248df08e9b10cc2188c9310ba0b3c156467d8f7233bc65783a9196a3f5c185879305d215ec2bc8d6d02d6136433e46bf95860054569425d8f6a24ec4d9825c8d7b08bc1eb8322813319e445b82730ebe134404c46b3934e21044cd8bc507b20794204466d800e216c5a646298eb222dc0ccc4070332103a2d6d1bf0d0a058c0ee912887df1efc9218e8310221cbc1f7451586b61a8c11487a7178e4702183c35b1c0e1aac51e82d91346269c6da8c651082009c2998545060e101c90d87c3029a347c4ae891b21ad0c1e1ad82d9147a269c42089a31b6a1aac2a283071a3e1f0c20781990a6631940138fb1029a222c7038515039915161d694f8860f1aac1ad8a3d134636d416c8c65004e269c420899d18b6381c18380790332103c3e187c1100514ce36e9056804f009c0158256860f0ad42e5835b147a269c42089a31b6a267462d86ab0b420c1c28ac10f1be50c1e70387bf0cda27a458f85a50b4e0c1c1fb895d0f861b7c367814d17f10fde3ab84d50f8e08fc1d58120860f0b647d88d1f029a1f0c44582fb839a103a123c6df0ffa1f1a0afc34507b6041c30e8cce820f271c4208628814307e417c927f0142325489b40a1a4fe028425986d502be1d4c5b08205069a16544fe8f05020e26745b98c9305f62c946dc830716aa205c3ef83911fda091a183c2050b5a22cc29988a685f71f741c88fed06160bec3304107869a3c144ce8c95192608142ca89fd07521b8c1818fed06160ba41758661017e05e4426842d0a862c92050c15f0b2a2d84102834d05f202847fc89b3060e233c64a8bfd133a434c9fb8106860f08141a683031fda1e3484e844f020f2dc40838b7281432d841c883a916e6041c5b8909d014236ba0afcb61040a0d344fe8b6f07ee057c18384ab000e2dc43d3899d1346269c6498c9518ca21045e191810d7e05ec02d89050a2a42747b087910c8e284c21a4515869a081425587a7133a32544d3884119262f0c4d18c6523021afc28a86d5205a2dca183cb6f05b22d841fb8205069a16543598307119e32546da8c65133a1d944ae8ba31efe1b5436b84b30db62dc45b987d70fba467c403839116ea46a438f83df02ea3cd2183c6b302be2dbc16c8b6107ee08141a685950d7a1d9c2a28987085a360432f879114260c1c4a58b248d7b08141a685950daa1b5c25986db16e61af44c388a923021f741c886bf80661afa35ec2d9040a0d342ca876512ba1b5425986db0d7a2dc43d389a318ca46047bf8d1d0d7f27f48d4830b006a05c411a889f02c51af636a87d70fba467c4038391056a2dd48d4830b0e3e0f7c8b046b396de2d841a688f310762e8c0fcc00716e1057e00382e5063a0d3417c859516de0b644fe8b710d564dac4ce89a3134e324c64a8db510823c7c0af8b61040a145412f8d6516e60e440fc8d0112b907e60bc84ab0d66016c09089430b7636e429984e482bf0be45b78b710d560c749b589a71082268c6da899d192a16543288b6d0d7a3c8c6b283db07ae0f640fb81f90956057a0fccb75002a0b643b2895d0e2e214c36a84cd0f2a1b2a0afcb6116e20b9417c8b6f0d560c749b5899d192a3c7c4d38841133631044d18db5122e0d344fe86bd1e4646a48578d650f960f5c1ec817103f205b40b1819f029a3cd44ba888109aa133c2ec8d1f0dd2165c4fe815f002a2d1c28f87b50b011af61c883a91ffe2dca0afcb6f063a2dd499c83db02be3ffa359c62b081e05ec42846938d76111c28690f48d1f143440b8643037e074464887830fbe0b2c51c467da18e26b447b87b30fd60f7c69f83a90a6e09c443e851f0af6176421f82eb028d19a61ed82748ccf2f2c775823e8c5f0b5c9104617838227ba308c6cd241a1e0a2fac02d005214d2097c1bf025d1766053816b028d05260a4887d04e512fe25f862e8a6f2f2c69f8272892b12540e644678e42089423344bf992e12fa272c6bd0cc112fe11f94f2892b07bc447447b985e3bca21bc173084f13f402d891e87f731048a343d3973a01d21e4c4270cdd0da61ac81cc86ab10dc5ac430d8d0a46fc90e42ad818603241bc4291a36a3f044d9857711f105fe1868da082cb3b2c75b8b1a821317440c5829d097e01aa071c0e3002217443ee40e380221744071853881cb17e466f40e380220ab440b86d5020646842e8842d0872038c5df912f01ba45040bf818502b23e6c89e86a5174626744cd8c9318822f1432e8d410f1253ec3d08f5d07f6042468c8e791dba17a438b863b189e06f428092b92319038e21c84c7085a004415688170daa040c8d08ddf1e9a1c3c70080d305220d540718b1306d21e9c4ce8c932551038e06985d10f7e1e944e7816501c608647ad80e5024a1e84022847886ab10b440b91a10ba213dc28086331b4a) (q (ReplayFast.packedGroup 6 0x17a418684c30d562b0a261c753000e2d345a887a71336310426183078f422d1a0b2c1650e8e2d4208dcadd02362c2a0b2c3070e2e17a456186190dfa2d2c0038b4d0d560d6c3f08cdf02ca024475746fd958618640038b4d06b61f8438b85e90dfa337c8b481648dfb2b0c0038b4d0d2e1aa43518b45168e143437e901329263dca30cc007169a0d6c38b85e924821f9c66f89c10d5220ec30c4275875209d4172940a8c3308dc5a24307800e2d3418387f90ffa490c40b8b510e2e17a43e0899b1882491457a87a1296a18623fec7f916a21c5c2f48007169a1f9c4e0883b102a0c343d38237168a1a6c3fe481596961c5c0038b4d0ff22d442f487e7138220ec186875c8e8f183c3a38b4890271474497430f84460c3a403c2c7037613cc00b47fd968e1cb45a440978a1a1aec3be405384da099c04b8017091a48bc02947cda7f62d223e5c30d0ea61f060038b4d16961d7651e8ac28e5740045a44655800e2d3435186a9168e4bf45a245ef8dc205322e5c17506e516de06f8dbe86fb318c1c1430d800e2d34183c35b15850b5e792823f06f90a8e3228d29112108de0038b4d16622b0c1ad85590f4e2c7c35192fd168d07f669d8f7283c303dc2814099800e2d341a289f10d4a1b5c0f081e501322e8c5fe8db512d61914006822d05de26744cd9275182e37e462d8bc503fa0c8c1ec88b7120208dc88585dd0486148c21a4237875a100c0a684a90ecd07860038b4d134606560408ac28133001c5a686a50dae508c4ce8c9303ca305c4d18db5197a191462d831d13e20784183830d12ba1d9c16b80990486442c87b819515b9026635286d7284626746498c1713460a944b58db518b60d142db87c10d66026415182368b6f1b5c88590f7075a20ca186c1e1000e2d3435286d72846267464981e5182e268c6da896b116a49d4152899b178a316c1a289f109520c34885909321ee0eb4419814d17d212ae1ec8272861b1b5c0038b4d0d4a508c4ce8c9303ca49d42548cbd060e078460b89a3054a19144d3884112d636d41a287c10d66026444a893705460c342ee875d0a46103c2a2862b0b6d0a8e3529423134636d436b896b116a266c5e2899d192a324c1a28d2b178648e40bc865483cb07943c485ee83cb001c5a686a50dae2d1ca1189a31b6a07942e58457068a2eac25582a28bdf001c5a686a50dae2d1ca1189a31b6a07942e58457133a324c3df865d09520a8c3ce92428b97001c5a6942313362f144ce8c93068a2a5417790cf0ac507965a381e50e3e158e3ce8b50860f001c5a686a516a2508c4ce8c93068a2eac15182430c8a1e745a342a393e2001c5a686a52846267462d86d7176a2b743e383ab07220d145d5817b134636d44cd8bc503c24374649831d029a22741838c17054608cc191840307b21d841fb87668547001c5a686a52846268c6da86d71bc6257426a81e483c3001c5a686a52846267462d8c93068a0c7436b878d0f220b945d587c70cbe2b740bd839103ee078494f90c283cb001c5a686a52846266c5e28c41134636d44ce8c5b192627c41a2831d0dae0a8c1d483ad07562b740f287b31d6a3bfc66789af0796158c3c8865f04861cc40f045638f660d1419183e910b2446413843cb952a0bbc19141e58d4a508c4d3884113362f144d18db5133a324c1a286d70ac62eac3c690dd0e56214c4c081e507b2228c206832305b20f2a2b1c6a5068a508c15183ab075a0ea41c8899b178a268c6da899d19260c7436b85630f220bbc32f8243060f20cc0fb929f060d158e36b90dd0e56214c4bd898107b2053445183230a660f2e54a823283c3001c5a68ba3133a324c14286d70d4a27c43c6879103c20bc45d5865d109a0abe12180468547266c5e289a31b6a267462d86d70f8e38143c690dd0d66214a0cac1f7000e0e442b1929f163d018e811806d0d0a1a0c0ee850305c64454031411b86de046c2ef83cf0bde2d4208dc195134e210408d8f0f1585065608d8007169a0d445d1926f168a2d1c0a4d2fd0b95046e1c982e706de001c5a6835116961f345a881650bbe06548668e8118fe0524204840713b6137c154886903de251c08d899d079632544718605060a0f1c9f381c903963f1208dc007169a1f345a8836f02ca177c0ca90cd07260d447408c7f0292101c154840913b61e9c3e5811b11a2234c3518559168a2d1c97e8b1e82930e4c17388f311e22334471830506ea4f9c15781a1014e05ac0a4411b800e2d343e68b5106de177c0b2819518fe3a04866839306a2276c3e5811b11e2101c26f82a9111222e446882db0ac201540e6411b87260b9c64a88e3060a0dd49f3811b055e20d20cac39305ce0d444e089bf138e233441d88e3108233cc18287a706ea4f9c2049133080e092c0b882a3032a029c4b947cd96960dbc0038b4d06a22cc41e587a70f3a2b0c3518b468bdf1e7c57a45d7800e00445a643cb961626744d3884113362f1464a8393000e2d341a882e70ea61ff42eb879f0f3a1f3457a8b4716860f3c35986bd289a17bc89983cb080d200645c82da8baf001c5a6835116160b9c1c9899d192a0c144d38841133631044718b5102ca177c301840708124f9c0b885d7014e3f423e6cb0b133a02cc3e68b4e8ffb2c2c4ce80b3169e266c62087cb1d022d0c5a887cd902e065c5a447cb800e3f923d2c61b0021) (ReplayFast.packedGroup 6 0xc368bd87f2860f3bac29b42af838a0f7c20442a7805200ac185404180822c5a12dcdd1032909068ba86d10d9a457c2768218846f0d4486d4217874e0c120f3c205213a097c181817700fd07968768b8b05be1ad43bf41d38a060bac409416586c230648e58e7c820f0f54083861d1d0105863ee838704ce3742099c72f10121bb468992ab077a2fec748411785d60b1208ac6850d12192c22a411189f638c2052c6f308ca084cac084491fe900c601885d6813b099c6e740998e2e507a018c66d0061020e1b0825a8073266c5e28cfb05ca269c420899d192a324c20483050d66044405281cd1132222a018cb1f0062001c5a689f100722d1c0418af5068a02645a58161169e02745a88eff046e26744cd89a71076316c62088410266392456e8b490e2e04542ca924918ce2e2c5854115806205845a7850d070618ec0df840907322c2c0be8e92813b00c40b08b4f07de001c2868b4d1022045c70986410b2a027439e873b0e5e005c0e78aa70e0227ec5a2869b1acd027601888110c8206fc2ca83ef100a0f340d6902703a60ea456e80df2a663c2c3c14099800e2d3457a8345174a266c5e2809d16a2045404c8b0b1b862b0a04cc7171692046c1f983f1002e140408d83f30fee042412a8b4f208a02645a2411b9d4e379c1339249032904560038b4d068a2e944f88ac3101e2cc204ec007169a2bd41a28ba513362f1434f8eff0e3231141fe87890f1a1ddc19285531661020e01c8b1f013a04545a48b45168e2d2c10b8b4716962d140f2811b24924adc0ca8b5102ca2c2c65f826f0ebe020a0b2c007169a1eec1ea8164823701a403281e7169e18b4aba95810776046a0f2cb4503ca2d2a10bcb4f03cf32f43cf8b5083cb1b540038b4d0f3e2d4438c8c3b158506562ba875682cb0c346224115807202745a58b1f022a059437b8b4882cb01bc58f411580de111c5a38007169a2b0c1ad8675000e2d340fb821515ba44347d9926f169e02fc4ce83a91375027658f809d168a1aec223872a813b00c458f8161169e0fbc1868007169a1d4c18e8039168e186c4f8869b0c8a1e9c4ce89a31336269c62d896b188221045a481150f8e317c37186e10b2a0dcc08b88bd02ea151440882a716a234a41ef85df07aa09c403e8903117e30840b2820504822b7404e83830fca3bf20b2cc9518b6324c10b8661086a002c0068861082d045630d800700622c7c0b08b4f07de2d3401c8b470d3619145a4830d0f4e2674649831d13e20e441cc83ad07560ea45858add055e359c36a86e10242016c48281150cc210d4005800d10ce105a08ad041154e001c5a6803102c22d3c186869b0f4e269c420899b1882268c4b58db5133a19141f789f103ee0c64561804d01c20454239879f089a2d446558687056634a4120885907be1fc208ac43908860c3a01cc7a1163e4bf45a2867915ea045435a8b4b1586079401c8b4e82932e2c9244115800e2d3457a8345163e4bf45a28b310cf2186c4f88ac30caa00e45a780991e0a2d2c4ce89a31336269c28683ef18b631946208bc510821e745a88eff1bb61fa471688bd18fe1c5c0a486d50dc21e040cf870b0596223c7bf902f081a073408a884e8293001c5a68ac315ea0d145a78f05107627c45a888e915ba267462d8e2d1dfe324c58f86550c3642847028047072212bcaaf929e8073001c5a68af5068a4bf45a2803102c22d2c5d189a3134e36d4420856305b2001c5a685d10caa2bd41a280311dfe3c8c2068391037e1f7431d86d5131500c60038b4d00622d1c01c8b45032a17a40f3830716a20c5c1f78031168e266c6208ccf0f422bd201cc00702922d32018c1e7060e2d4491e803902ca17a411b899b18823a045858b4927ca00c45a286bb0dd60fd2018c007169a17a40f3831707de0c1c5a882371336310465b8b311bb234fc56186a31d022c2c0b2803916923a9c11f87e7134636d44ce8c9518b6324c18689f1217e38b40188859163e0eb43e4859507062b74261c205042d0e0e2ba8382846f0c340038b4d0f4e08dc3cc4317969e001c5a6830716a2079c59881650bd215642b08b1f154e45a43168b0b1d02271c420830d0d1d0c1e3cf8af5000e2d341a2860f007205943ce8ac3168e08a418b899b178a37041834317800e2d343ce8b4715861a8c3cf942315e90c1e3e68b0a81ff269c420899b178a267447183cf01fd079e1838b510f3e2d2c57a81e7169e02645a28007169a27c41a281650f96196458585dd172e49248228b4883cf0c1c5a881e7166104268d092b7021241320f3c007169a15642b08b1f03ce2a9a183c007169a0c5c5a38b3116961c6434f83070f2e2d3c0038b4d007205942f4862d0a7210e45a484c31d6e0c3466f44c39d4e4b043ab4317861a0c1c5a78b4b000e2d3459884c313362d243cb85e918823a045858165210e373c01c8ea716621e8457a8eff209a4694553831701a5130e0038b4d166215645d18b1f02062d12183c007169a2d2c186875d0f662d2c2f4899b18821fac3f38eff0e320c1a1fac77f0c661e0207fc2ed073237047548375043e03fa01cc4c3079a001c5a6803907ea0fc457a8b0b05da1e7429040398986023c01c44c383760f342f48007169a183c6e58b510802130c5a58619168a2b0c1ad8f05133631043f59169248518668b4924118f608da261c007169a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ac0498ab480bf001c00d80310f6a2e14076803d0d9a0094365805304ce2cfc02f84b9019e45c40ca84fe819f001c00d80310f6a2e14921879f16061e341e680ce80bf006c921805f0f3e001c1e680310f6a2e1458192430f1a033e3ce812916e5024e06784c080bf001c00d80310f6a2e1492180ed0f3e2c0c1a2803d0d9a009436580530f1a1e745b986750cde0e240fb86970722374ca118aeb133645ec1888bc509222b446c984c0808b001c76d403d803600c43da9243007a006c921879f000e006c01887b5167e1b5402f8b03008a2e149c492430f1a0d14a11899b178a1e745b9813b02fa0c9c1148093000e006c01887b5170a03b408d84fe82fb001c59f8b69170a28341908dc908a21c245684045800e006c01887b5170a4e246d98b6901da490c920878d0f120f341f883f3002e13341a294231a3601144d1899b03ba36d45e290dd064a2cfc07c813b00fa214c4508c3b046504ee003878d170a04a6a268ad080bf006c921879f0036490c3ce8007003600c43da8b030ea62da45c292410f1a2dcc094805f069208a40d88dc9261e266c26e82b50e522f144bf8327034601f202fc01b01da490c1e6805e8253001c00d80310f6a2e145b9869b160638740b386d5141a03b4921878d0f1251341a29423008a26744cd89a7045e08b46498bc51082197c32e832504fe04a41f883f3002e133459f80f901ee0fba094c01b01da490c02fc0d5000e00c43da805e81ab20442d44093800e017e7518b84808b1e341a28bc8804b001c00d80310f6a2e14076878918223fbc36a84bd004a44f48bd938b003603b492180310f6a00f47f74025803600c43da80ed24863a9c608802104de46342318fef004a00f63ce86c4804b138c00d924301da06cc0c1817d22060094003801b00621ed411d8b84804b204431f401b802a0354012815b00360574137803d0da6379c7f791ff0932122c200403d802a0354012815b1fb636cc022856f003605743d9809302521b5c38b803d00bd024e0ad81550e0a04ea022c025002a035400d815d02b6055402280930277063409d4093804a011400a80d502b63f6c00d815d02aa04ec361858b25c6432c6fb829d12aa024a09dc64f13c601ac00b89971d29017e003863d0f662e1200dc05f000e005400d863d0ade035401284890252126c0aa85850d1a1b5470e8db31de24de413686d30e2e00f661d86be8037001c2b7801501aa00942448129093600840ad81550f121ecc5c2804517fe1a3436a8e1d1b664e2401e899d1346324c4b5865d085a10ac745844d003626641368e2f16e500f6003801501aa00942448b8502aa01143468e1d271200845ff85630936056c3d3803d066e01a4133877909e6201c00d91772afe38bc19a9109067e475a094cb690f661e52049c007002a4f24304832d0f66154a02fc007002a009424d858b008a1ecc2f0403d800e005406a803d27c6255c5c6403d800e005406a802502aa01ac244849b02b616143468e1d098e3a2c00d826d1c5e4f2401e87b30aa604a4596403d80d61a3426381290c11009600a80d5004a126c23885910f6618f41bd8c5109360912012c007002a0354012838d04ce547c7f44025800e131400a80d506fe1ecc049801501aa13141bf87b30c7a0e44576813b18223fbc264849900be00f40128b6b03ee3a5c6e9413b802a0354262837f14c20e2c2738bff083e15a48958017037606e409d4569800e107c5ff80150f662bb431e83910ade1e3401e857500d6062c26080eb0372005c136838f079a33ec46b88df192a269c18193d903ee3a5c2b487948aeb099c14e86cc89cf0dfc3d98704871700541bf87b30c7a537c003801506fe1ecc26280d501270ed48bd83b70926001430a809286ff005426280d506fe0ed48bd83b7092600141c58092899330448f6849909150dfe262801501aa0dfc2644025802a03548f69465004a2a02264c007170a4f14831935c86ff062c76f89d306fe1b32262c01501aa131424c86c90d860e3c9ce8017004b00940038015282e1ecc08e44c58b26001c00a80d5098a1c5c2f492af01261654a0e880707120e440088ee8898b099c1c6829d0da111c600a80d5093631442c8838b048b09143bc438b800e2e14a0e9271278d0916279826728ce0a741c590c1058e006a022c01501aa05542c3804502ba12241228e91250d091600a80d5008a05742c3815b048a006c16382c109923ce4abe4245800e005406a804502ba12245c2815b1fb64e245c0871716d2161c0aa87890e8213c45b98a0f085a131403594670daa19744ad8bfd192630744d189850d0a1e9c3b0824515a101160038587002a03540ad815517121e245c2826f18221b447ed86d509923ce402f8b8100d655f45b4938905365594606821f1502281c2738b73008a329c4b38c930cba10b4238448982b6055424d818d26ea0b040358489002d158e003801501aa0574346805f0daa056c3c48b850aa62cb49158d852715154e00393ea8a43001ca0b45098f72160227dc00716f113b6003929e84ab140412a447385da3d1c6c74465802a00c2217c0db252d105e47989c102e6103463f8bcb092907c60f8850887eb56bc20643ef885e09ca10bc7b905ca0ce46678e0f1ea6352c4e089bf119607a446689170af615e4056819d08420b1443f85d9042e051a18bc06504b5) (ReplayFast.packedGroup 6 0xf9c233444b8f22112a080c101031915ce3da8eb08ad3166c80743078f720c1a1b3c7b90ccd078607c81e0835317ec0d442c7858e0d9a1a7c34f2315158e1a88bc28aa7205c35c42c9859205f2295d38b0309145eab681288a2b3d040ca450587e633fa27fcc5903450ab601482ac89e71ee45e544eb8056218a273c02d1099138e0158832899301a48a444c7a562060a262d3930c7912f635a857286730ce46ab44bb80561d4224bc6b1243d11d63588474891b0564094448ba9f607e204dc09b030511be237819483c70a1c0f144898dee2932238ce970c79118e74d817c885752e409d441fa7120612200ccd903450fe65f5818487e73a6431e43f1973605f21f7cb9f02750f0e75c81ae8717163c018437f8b2600c21bdcaeb06a206121b6c69f0d090d263dd87ea800f001c3fd4331800e0cc2044c00701110cfe00384ea8667001c3d84321800e301218fc0070f5d0b8600382e08637001c7e1430f800e4d9a15fc00724c50a460038e3284c3001ca3e4255800e4f22122c00727fd08f600383328477001ca1e4233800e4fa2117c0071f7108b60038a508377001c52a41b9800e0db20d9c007103506be0038ace835b001c5ad41a3800e28220cbc007104106560038b00831b001c5bf4189800e20720c2c0071709060e0038b3c82fb001c595413b800e2ba209cc007156504ce00387a28253001c5b3411b800e1b02076c007172503560038b8c819f383469f823e802b001c06a80151719025e2bc857f0342482a00ac0070236035400d8097002a033c0088b8516ce2b3c5748ead103e4d0a067c09701aa046c067872f000e005400d8011170a3ab452a812907221f244d688f701da11f43654129a08213b447586cc821b49fc9fb40ff800e2e1458c8b69021a2b42067c79d002a00c404b80d502361b54067879f0022001c00d8b8516ce2dc47568b3d09d6191428c91ee819f03fc003809716ce04cc0678645025104ce00380150f9d033e003811b170a025c36a80d500360054756803116b637f44d688f7136636045b386ef011215ec09b80cf194a45ec574879d16e2357456740cf800e046c5c280970daa035400d80151d5a47bc0188b5b1bfa26cc6c08b670dde2c041728ae922f6033c094c79d16e1033e00380cf000e305c0fb929f1719046e3768d13101220e408d81330e5e063c1e1828f0ed5046e37688090e5e1f643398c18821711f42be40ff8022035639780970f3e04a408580d50f3a04ec00d80150062046c07f8b19167e2c0c5b48519068a05f207fc0ff0237001c39780970f3e04a408580d50f3a04ec00d8015023600c207fc72f012e1e7c094810b01aa1e7409d80ff15f21a6c09c899d2a1504e63cf872f0252042c06a8aef1022391c00a8c5b0f5a319c8da8ad50b2a36249808d85225e098409c806a81ff204472382a10036005401887e10ea60d140c1899d134603fc6498c5b12d6279458786450d362af41148d4d1f5e372426e8729009e25fa0c1c345036104ee00388111c8e006c5b88b7315f62c441a280ff036104a640881968217001c08583cd0e5e20443cf8097002a006c094879d07e6455c5b88b7315f62cdc5c5813b030a26740c18c5b05ca1f145718595047a3614a7d4185800e2cdc5b8855904aa0b220c1c00716e20d145b9801b133a266c62d8bc5176a1f145f78ae30b2a504411e413b8e5e204409491570a0a0fc436a8610825320443cf8bbb0252183c00b81ad18a504a6085879f0f3a2c4457d82ed012e2d8459b8b7313fa006c00a8031054204a42fb85fb04e64e7436a942d0522051420241298f3a001c15f80150062042c3978b370a322dc45b9801b273a1b4c36a847d1d6253ec2ca81828217001c408879f012e005401886790252455c0cb801b0216046e59e8b670a32191428b410b8e5e025c3cf88110252455c0cb850d02161a5c34d877d0f0a2da45878af90daa0b2c1a291068217025c3cf8811079a04a48ab819700360054018813b13ca2c645848aef161e14641a28645284622f44ce89a31336316c497896b05de0bc408d810b21261b8409082c308a22af418f8514823704a48ab813b10222c240cb80970f3e046a09dc79f079a04a48ab813b15e6399ca268ac08277025c3cf88110252455c0cb80150062146409d811b8b2a060c0038e61002a00c428c850d079a204432186391fc206bc96d860f030a4b9c1b686d502b2006c0c4899d0236324c8d7831a831319e40d841838a1a2044321863903a2183c70e92e6827704ec00d83450e0e2da40bec645150e2b4209dc01b0a562c0a094c8110c1a141431c872f0f3e204430683f9171645a4282924903121cbc00a85e509763a4208dc99b178a26746dd8ebf1a71025e08d88110e5e1bac04b411b800e40745c640ed800e00540188b3d0a32022400d8b851d5a15e2067c69d159d024e00395da80bf001c71e401b8036496400a9330804b10b4542401b80be001c00d80310f6a2e143c49243004a1cfc5b987170e5e36cc6368ad080bf006c01887b52486014e3cf8b02807b1b3402986ca804b001c00d80310f6a2e140088007003600c43da802501da2e1408d93c4804b001c01e86cd003603b401286cb00a609b401887b524861e7c581805f16d22e141e683f3002e125c2468345061e1e7459f8b730d36024c46f89a72845024e3c6832517de)) (q (ReplayFast.packedGroup 6 0x1104956431780724434071810f014a001c2e8861b15c22b9c215862315b62e8c4ce899b134e238c620884121c6413464580bf01ba55d45df8391255618fc2048c791b763ad441a837681c7029400385d101c60efc11289c110760cc43d340e3814a001c2e8904d19164aac07141d598823df20c3c62303a900e62e88039102e14347f08643030e1aba01cc0a5000e00e40ca863d030604ec17281390ba21d2c46b8c9509f6413405f818b0c320c12126c4712b4d040e955870f21061f7201cd10d020602942e8873b13362f1401c831709f100e6052873b133609344d38841178a31044ce8c951926040c00385d10c361ee418b8dbb1eba04c46938edd2992182c4f786a515b62bcc5848563233e0e4c67b8038862f14f40c5d00d062e062c1dd91c704b50c5eaba913d062d09365e28c4102061744052904d201a00c42c684990bd216fc00b824d09f2039c73c424d849a400a081c0a508ee040c25c873ba75612343528f9a88ef174429c904d201a11da25cc99b1882042c5be424d8ba24aac25c8bfb1c4a3a8401840a5849a0292397caa51542479455b460d97060f5458a460b954a27bc55b45db970627bc59d4541a4da2c5227ccab709f22c121dfc3bf0a7913e658d8d0516810df66708664814b0df406f904d002202921bec37d209a06ea23bc0311eae1632131c7db0e761f7200ec263139e025400e43bf8c1a182c29c437d814a1cbc071428d8f1a1e4c2bf422596724f5c4f7410b82162ce2098c4771629042e3dc89ea814b1cbc05284fb02161e7c60c85410fa616dc09c8183077201041e083bf072218f409880c1035904c61ea87bb1362328a085c4fb0216174489795748217029482081ba814b029470084fb014a174408583bf07820302085d57501c21852052c10b031a13ec2a080a5025206543978197037604c46e885db0fa606bc19882d91c561e740fb828d03f219145de87170ed504c606f8de901be1f840d6818d025206543ee86d51c56150c0d7833103ee10b416c866512c6324c4568841130a460467c895d1bc6089411484f910a5042e27d8541032a04c495f86ed035a18f41be80df0e7a16542e08dd10bb61f4c3dc8a5d0bda06bc4e089bf11b2245c0858041061e1cb43b5828d09d9042e13384c91f0204dc08592728e7b037c6df958086fb13ec09881ad0272157c0c140a5a11e13ec7ff80a506fa306239dcc91032d1cbe39780110e7617442db81f30e5d1cee3978341183241040f9472f868206bc1ac8139208e037c8208299183237446df44b98a7a4034018858d09724bba255c3d709551c3e387806b1ba214f40c587dc8e5710e4a704709833e2502383c4990b1500860108e931822019c24e47058b4236c2380c1550dfa3a4c0ae46fd89361b2a37bc0b3242d106628f84190589002600481468d8317e40c142c18582005c2df858a80cb1264032866c8a971c842a545b18b0a16c44a7467f8e8219fa349c6930d951ae63658b8b0d27124c035468f802a13ea346c0f901ee0cca342d1ef0a32060a05ac137016919fe24c86ca8ce71b740a6466d8b5a199e24c85bd0b1519660aa80308cab1a8434f81ae8c9f163c5cb435783060d5c5524641803606145b98b8106f6322231fd2ad01cd18ce162891c8c5b16a42c5462b82ba16320fec50d0d7607f22e6c3610b9916b62c985ad00d513c623c84f12329189e0ad838885bb16a465f428b85160b748af461d814e14d2214c429203d09ae14c826b105518661c980408c2b06e418a460fa13205720f8c38d200607c2045c08b03e2025218cc3b9230631d4ae088eb063118362c58e6b0061182e7ab8da52a761632304c13b032a001c69a45e18a3e058a0e2c1c9038a1dca2efc0930275177697e95888b3b1e7411645998b321672235c4a9038a18ac313827308d615e2116c22d15ca005457385dd15c204ec3038ba3133a3444232879f0bc22b5c6dd914d0bbe11922f0c5e1101641d2303c79f000d178609d8eb913ba177409d8ae315c21a6c572801515ce006c57586d71a22346c23285750b3616842d285a71746267462d89a31b6a324c32e896b116a1f1c1d581631206200c21a800d09c517762ee85e085571a4c33f82aa8bc3178409d8ae715c61e7c0038ad5174a2b6c09d89dd101e2ae22fbce9d133d17862f08ada8bcb16842898c5b122e46da2f0cae50e2e178456f813b0bca42442ac8ad90cfe52422f2c13b0d9a17942ac8ad88bcb111c520459d8b3a1eda2f0c7a50275177e28c8ada8bbb0054572402f81f200ba2ebc513213620fa1a0cb9d032a0d040d745c98ec212b43b245c783a216b431d45918b1e162a2b7c02d0e99013e3da804e80030ba400040978f26025a236c6a108d906a60e181a8807b3fbc01e406580ca4dd200ec56f0039007e2b7801e893b15bc24e40318b2200c22c5c58b006116362c6803082bb0574018415382a600c22e2c5c50061170e2e480308b131624018415582aa00c20adc15b006117062e38030891f123c01845bf8c1600c22dec607006116b62e180308b53170401845938b7e00c22c7c5bd0061126624c80308937126c0184493892600c22c3c7bf00362eda2c2c7bf003638522bec7bf00361f222bac7bf00362eaa29bc7bf003633ba14bc02b0b59009e013881880270f6c14b40018002004a04bc78d012d119e3dc853687cf) (ReplayFast.packedGroup 6 0x46e0d18c93192a35546dc840521e60cca03ec34d040a26744d18d5518ca08d48c0407782364b2c13c811b00fa0b7418b861b0d4a0dc44ce89a31336269c6498c951b6a25ac6208bc50ab227b456d835106d61e243c687b91eaa091459b8683261e01dc03d88b509b6134403f83fd0fde41b43b2889b080636da03bd30f12d61a94341884106ee01dc1ef87ef034206940cd94ef10ae10343d482d900fe226c4838231001a11521bbd30f06ee495c1528605128a01fa1bbc6a5006a1dd41fe436b93da324c35287e70fd23ad407983df07b60dac59b80bb261e34a427482050ade3f621b5cc93192a158c49086a50cf2091428990ad04e608e4138890d08b20dac3c884051eaa36e4061814d0cae167c29a436b8a262484649892f022e10c444386610ae245ca1aec493099509e608d807d062e00740fa89c110760d7496541f583ea1ee43f483cd07b64b0464e8dcf04f1046e03e82dd062e186c00e89e908c62c8c58e836b15b20d445d1899d1346266c4d38c93192a36d44b58c41178a21042b19147220a091408f8b250d064c3c44290230fda046c3c6803507ba0b44092c7650b9210da01acba3133a3254649823f03ce13a454a81250069046e3f38eb50a9a046a1b5c01d163a118c03e831703ea1ee42fc8cdf06330d6c55f407d85ba0c5c38c871f0e420c6403e92cb0e320dc44cd8c4106d61ee4122955486e3156494a8ba286d71c64aaa86a5048a144c279854b0ab227b456d8351174626746498c951aaa2b041028db9080a43cc171407d803a2c8c58e8ad9164a0d441228ba30f7217e428c899d1346266c6aa8c65188213cc667807d114208d455f91db23010c661b892cb05ba0dc418b81f50c36027400e86d5177e0c644e0883b06bb1564263431982ce0ee4390871f09e608fc1b5833706ba0c5406d860b079a0c621b5c6a50a262e8c4ce89a3192624846da9123045610cc2cf837d06d614d21b8c317012207d400e8b23163a02743e88371138220ec0408abe86e317e43dc89ef199e0f3413c8af085bb007482841f5877216a416e95750df605540fa90031c4216f400b432b880600d218bc4fb061300749be422b923208aa04ec3b9197e0274120424d8c8e1924020801918822f141128eb504e21a3444f8bc1242909162d4824d048a16fc2de908703b2005c1de8155200504ae162812a84f30ee418c91cb2ae909163a1874104c60912132d12b002d098e2df801684b7109c3b2424d8b52091484381f4848b1d0c3a0801702b60e2c24986c3255900663dd80188433186c3ba821911a108ae03f84fd0f6e1d9a112c6031bb20866740801884231eec6ec41d9977e1a4a09ec1d9042204f41bb41f58b5218b4249849b255601ac31581552279062e37980650b5205841608493255505862d487dc820b268c4cd85ff1b6a31042e4906d1d6a0caa06ec00304e1029610c82dc803b029400e810501ba111c27d86f319962904877414387aa0e4c1738303193623241658c4121be1e0208bc2e9022d007606e81050d1e0414094818b03f2191405280dd0b3a0584020839305ce11943de801d035a068c076818d0306022428c892f11f623e44628967130a24544728bfd09c2050c16781f507a20acc38e822b048a11447b3813e83eb191428c892f12ce07d20a1c7bd028657320fac37103ea1b6403f814d047e22dc2298caa83eb191447d8915125e26144b38fa5116a1d9c2cc87b7094615e20cbc205035d05fe323817e81b303645ed86bc82c3037495280a50b3a007408281290c0e06ec0c581f901da13ec5f3844107761f4c6e882671f9e06540cb88d702c20b941e68be9035d065e052859d07762f9c3e98dd104ce3f3c0ca82e503f2191479981ae83171e7406e4125874e01fa06ec0a5020a0374020801d04f1040e24d872a81bb007433b801d020a060c044812502061ee428c818b137e245c0cb80dd0375065e5f385951ba21f4c2bd8267026e0e320c5c01d02061ee43f58efd079a4b0412d4125820a13ea08dcd5503a5041600e801081bb322c29e92ab01ba098a081c5c117ce065c37687dd2556039e249803100731c040ad8fda803b00e43cf85530039034e56d85f9061101460fb8df4803b00e4052801d0466029401c801d0ba214e421c904d017e4434073805101ba034c06081030f4255d45df826511561d7c0fa41038ba2413401c910d014a007405f80e7077e08944e0883b15ca1e840768f2a81cf2bb434c8b6b020a093458d4051a09a02fc052803901ce040c3d080ed062e17e402886128207039c82680a5201a02fc01c85d10b1a1e842f480ed0c260c5c028c9c110763e6c2b0848b24de2a7200ec5d10a7210e4221904d221a4aac0c583bb01ba034c3d081030e1e014400e85010b7a162c31d8429024a046c23c418b8a72110c0c5900d020508660aa8c6080a31f74028821886af0f545844317a4322b6c1ab95a71611075e2ed81d593de1ee46228b3682132bb40eb8ada8073042401c40e38f7a006201cc5d10072038c40b850d0c86074464887d681c70c5c07180a5027618f401c85d1209a0eec05f80dd008255d406087bb07260a3c304876b03aa232218bc4fb01c700e4052800701c62bb458282e516fa443421540e38072029400385d1221a038c18b83bb1b7610ae2e8904d017e0374aba8391066212021ddcbe71916))) (q (q (ReplayFast.packedGroup 6 0xd04013865100ee18f40c18291032a023c020833f003213ec09e89ef223a35bc4e089bf138e233446c88e31082363c07b817f02760e4c062913312be0dd4036827a82ff01042f386b1061e06ba09ec027024b1bcc2d4816102363064119411b8a0e11141ae408f803a05f42888195052218f40d1802706de13ec379818b00f602743dc89ef0bf207e409d89c1138e383c10b829f0c9a192c17288cd108203dc2d1859f22660de203bc01d272e007402c807700323d7401383090de63b7473c87170bd21b2c366811b03ae1ac4ac88e230792362c047849c82371bcc36686cb0b520584249828f00d606042c64077803a01dc9cb40818de6421c3668dcf14820e6c7ff40778612009c0c587b900f6007403b904f0ab22bcc59b83db188901ee01386f3013a1ac461a9591088a4aac4e5824080ef062c3dc8b1d15e217e41ed87eb00b3270441d807480931ee42fe84d70af1009e00e811d0c36007401380190092068c0c6817d0252060c020851100b243344e089bf1386350c6da807706820cc40d782d90eca17243d081f90c8a408c8128885125e13f417a863280ef01240138059030600740be8511031a010486689c71082270c6da89bf122e0f5409481a30032186c19881af05b2347c3b2840702e61b5436d839104b605843ee8601099e2f8a02cc049030606340138019062e1c5c38c871f0e4207e402c89c1138e210403b87a1068101de02083d5030600740be85110252063403b8233035e0b64203839100be0d84217831311d61daa03bc8d9067e065447c8ed50c9201ea02cc3170e2e01041ea89ef0b520164049813b00ee0f041a091cb035e0d6409c4059831a1c8438f8225047e222402083d50e3200740be85110252006418b861b024a020402c88ef0eb610340b9811a824b1e840fc4059831a1c8438f8225047e222402083d513de16a42a58e810e2e00740be85110032186c02c82d9046601dc0b3808111de103408dc55b039902060ca833f00822f1417988c71daa01ee323868c80b3065419f8889112a01041ea85110346006430d807b12b623bc2ad85491de611cc46b8649080a238c09e805900ae10cc36c81cd0cca33d4104407b832a0cfc00c824d118d01260138049003a554c00e807b161243344e0883b098d01ee03d8559206d012600e9553004e00740248b3b163a4a4c5d18c4316120f54390871f0032186c5d189a71076210404082190ace4acc20b408196120f544ed843c80930074024807b938220ec0408559157d012600e80490ab2118a024c01d009217e4740956e8093007482a8559009101de5df81d900d25602024c01d160e3a042f4831907aa16a45d189a3134e36d4420919f157e0b641fa895c804f186c00e8077034606340be81290306144401381f5027607744e089bf1386271c46c8d431b6a210403d80ed03f219146539023110a1fb42ef82dd02361ee46aa82bf05d60b8c44e823105b20814024411b8346060c6a181f902761914442818d1b020b3c466801d02fa186c08d878d1eaa096c16c81ae8237068c6a1818303f2191444282dd204623643f68ca71b020b3c2888d5503a60afc1ef82eb05c6227411882d9024901ee03b8183004e07d40ee813b003a04a418b861b048a0cc40be81830a2226fc3dc8d550126017c08785f90cf2270446c88a9031a046c03d817f063a06bc16c82052302095c11a804b109622820bfc51103460a440ca8cfb229e088414f80f702fd046e4e38841138636d40c1818d0346046c1ef81af05b21fd40b9822a8237068c0c689c31b6a271c42082dd03061ee44df817d0a22046a16ec3dd05a205cc3b0822b8db6096a08dc11b04e5077609d801d02fa04a40c68317228e09140768093228e09140fc8645220a14440d1861b0f7e0b743c681dd0c02438c4428453248a259c4b68d431926248464a88fd130e156c167855506d63d540a685b910e603ec6dc80c3060a14d4201865b0ec107760d19147048a07e416e878d0c3608ac46b88f112ce26146558ca720461fb40ee83dd05a200cc0b983a504b507763c69105228e08fc2a387ef079a4b040ee8963189a3d5403f83810ec20cac27441dd847e246432285a90c360b3c192805702ce13f45df806b0eca141c24984cb05b210b427481dd0cc108ae8828c93192a0b3c7aa832505a2495c12d89871a8608aa1b5c4330db2197212dc5c904b50c96139823f029a01fc2198d4085bb44148a387e71d6a1f8c0e989670457151c65541d384e6244413886450a22324c6aa892f03a6045c218909f110d07d6013801d00ee04a418b81f5138636d411542798a0609cc0588911254d08ae0c6809d0daa378c0d74027803a01dc0c18129031a0c5c38c81f9048a09e4115813b01260cc40be81830a2227043dc813b1ede271c42088d9115236040c687190e420b741ef91150ab606bc16c8205206605cc8c08027113608d216ec13b137e060c3dc818d0e421c7c0be85110a96046e0cb811a84570c5c03b81830e2e063438c81f9048a421c6e78279138636d44df8917138223644918d81003a05f4094861b07720274aba86d5066208ac2ad8337085e04e2115c167077217e428881a306de08ac1ef855b0272472c06d819513fe03e40fb83250f22197a115c7b90e421c7c2a5823f10fa08ac219859f094a176429a427983f2066e4f787a10521) (ReplayFast.packedGroup 6 0x35401180010bbd008e000868f01b2000409481f90c8a05f40b28019003604ec0c2826100460c1421f88c90a4a231a011c01b0a5e149c0114165800203640fc812902ca060634e81ae82cb006400d813b0c7a06140b28181089e06ba0c0c01905d20bac0be852d0a620614371865b09ce0ec418588cd1366431a0b2c019027605f40fc864502ca0614130819719aa19820b2c01b00320614297830105fe457488840f38b6612da064c01b076216d4064843e80ff006c3928e58800303cc56c80d9023e05945918b25000201fc59740018032006c34d8b2d13d21e9c4ce8c5b192a42fc6ac81810f26048c0908b1d0ac20004416418180361a6c3d3899b1882268c4b58d29133a24bc17282eb0032006c34d8b2d0f4e26746aa89e9134625ac4cd8c411512316c6ac8927217e325458e817f218e006c4f4861b06e6011c0bc8d311bb2140c353417f803635545448c5b1ab242fc05989170bf223d44f78121112217c4161841b240105961a88ad88247006c1d88c5f02f21202079c019003603640798465002a36bc0918b6900e61c140a2c79f1249048e06c812301e6051423285a100360054039859d06a2359a0b0c01516d9051600c80f3027b00545bd412582aa387401c40f3a596561c1a880d901ca03cc091c69b2aa903ce930801b0f4e26744d1899b1076324c62d896b188233346ac95550c8a42fc694878a81cb006429040e38a5a197206cc0d90d1e036409d81290f4200640ca863d030a068c0d7829110f103663ce80bb165e2c8c00c8b2d15b227a455f870310761e84062c8e915e102ee00c85592b0e0d442908b3513da2b0400d86a9040a1c0c4ce8c9318b632540798d5901d243fc6dc812109ce1392055c58b093618aa04dc01916f5006e00c801a811f36bc84e8aca80cf1aac565402d8e0e16340ad8016803b144c70f4019803a0354016808f0032119440591ad013637340338316813700b400c880b1959019e379806721f6474c3a2828f01c901fe00a8b26805b01fc01640919e621e6c497407f80321e7c00c8465003a026c0be85130252068c047859d032a001c17280ab002a1e74048818d01da07e402080e301b2191446388f9079e0e4c4ad88c911ca0c144af83751eaa030c7dd87a9115e01fa055c4fb01370064047859d08ca1f8400e809b0612005404880e31f1a02ac2ac8b09166e02ec8738b3a8157047c5928b2921ce2c1a048c80b0121026e3ce8018811f006400e808f013613ea04ecb23157e30ec594409b80320074184808f81aa202c4c440678de61f5c613818f0d9a1b2c1478bfb00d5006600c802d803a0352013c02d005200ac6ce89dc80330074013808f0c7a05f404d809d025203140338f910276010400c81f90306144477081ae813713ec047c01d272e009c184808f0156156404e8f9101362b6c1a881b08137009c184808f0156019c04d80191f221d4c4ce899b134e32544718c41108213cc0918e751dd609cc45880d329fa0f54092412f84ce0902092c2e7072611fc6794123a9ce2c44571870b0fd20aa491140ab804e0314184408f813a3e4400e8ad906a22c8c0478b25023e1a6c3d3899d1336269c64a88e3188221048b48019160e0f54173839319e6107474093e704fe02aa047c01d013a2c8c7c88ad9011e048c583409d8dda205c04e40ab86ea0c140ff80ab0aee05ac61c410586b63a92052cb23160e2c7455f86a921d502763eb85a91f221bb440b9169184e1f5c0528dcd013a373a072c6d1093a0a6484440c58dda1cb436680a5902e20e42d5850e813b0a648cc86d12112127204dc8170b5220e2047c72d0dda205c8768b8b1b9e1f7c955850b0c21022e2638b3480f74ecc2c6407782b616fc2c64067a2d2009a02cd55b15fe2b349968b6e804f009c03b805900f63b343d0808b0c7a063402081f900320f5438c87e91386271c6da884104661bcc19b85e70d2e06bc1ac82d902721d940b284f700ce175422295751fea31242658391062212442059459025d022e00e802700ee01ec02c8ecd01021e84379833703e6059403385d50a0e111462484cb057a1244a2c8335058e4732040c3512b1101ee02c802700f61bcc04e83c31d720d3409d407b89f60164013853b066e0ee418a831303e6036c0f8821301160d7c00f80a480b301dc013801d00b218f40c6817d0306144403d804107aa13ec3d081f90e3243344e089bf1386271c4668db510820494040813b07260b9c062895f083a3d2c899814500d9020638c804107aa068c32887bf0bce1a5c0d782d908da05cc2e491a3104901ee00e805902fa060c288818d0c7a068c03b80270ca2186c3df809b0de6062c03d809d0bf207e40d786550276020438c915b05b211b44e089bf017a23346a18917095a408c04784fd099a133c3a78509026e44aa04dc4fb00b3007402c9396811f246c48e8939022e3c7c374405980ee007404780190136414402c87a112fa266c62081d50c2617e41ab4059963a2c1c2fc80591d01026e0478019004e0c243798077003a16a40b0811b07223064828809b0f4225f44ce899b192a238c620861301ca53fc4be40e58e321f947cc83c71621026e00e9390811f009c18486f30c3600740c5807b013a020438b9051013625f44cd8c41228e023a04dc7b9163a0fc4072408f8f72026c560807519be42b416c810480ef)) (q (ReplayFast.packedGroup 6 0x3ec000807d004e061c30d858f03ce006c17087a7133a316c3a981ed02d62c3c03b80af0daa2ed20b5c2e10dae05aa0f3c01900360b843d3899d18b640c464987530002148c9d793cd029e448c02384af2551011600c804481f7006459f801901f64d6a0eec019167d03ee00c800100fa163c0138b69174626746498753083e061c9fc807716f602bc36a801915a22da4000852b01f63d820ecc01b0dba16946b341c9803617e44ce899b18b6310447a90310f8e1f8c339846680fb006c013818705c21e9c856899d1336269c62d8c41108201f447a903102ee256403893c10332169475a90b482ef006c736407d8032006c01382e10f4e266c62089a318ca267464a90ad030e19e45068b6915a24ee475a82d909e609c412b823f04e6212444f804b187a10140f3879305ca01f2013c01b0032009c0e48b5f14222dac5c18b89030e00042918ad307e60814782899d1926316c6ac858521fe058c48181771bc9072600c802716d62e0c5c4818715a6050c6cc41a580ee02be33f86f88153310400d83db199e1fa463f81a50a920d9203dc58f00f618ea013c0190036061c33c802713f22da45b280a9176a26cc4dc88cd108202bc0e3c3db04e902a600c8b69015205de0c48170815300640a18b68804f00640c38001004e0cc45c080a9159905c636a807301ff1cb435a82b6804f009c008818701fe050c0b586a915821e841d48abb07b64a746a7416b8f4e3a244ce41438daa01cc05dc72d0d9a1ad428680bb0f02049c90640ff803200042c7818707f22b449dc80ff0a560df407dc79101f503fe00c818701fe00042c786d501361cb433f86fd21da3fbc131862a8147126c36940278032061c000802716d22dac56381432782004400c8b691c9626cc41d87a70d2e26b462084f31372210447b8c83119a2d9433c85230c36143422e8b350a3217e42b08169014616942f9416980aa08041698f1f0616103c17581cd24a20332051c01900361e9c5b489f90a3217e44f7856128e6028c2d3867d0af6092c0b4840e8147006c8a387170bf234fc667851909e627e40a690b510e6133426e8b630042028a0a1c01900362d945b489f90cf21b54039816b0d2e2cd428c85f9002214349e0814302e212cc2538f7b0a6d050e3ac8ac704ee080416f814321da2c3a0b8c01b0bf2146412486e511ea169c4b889ad057625e494785f282d700645b489f90f4e20ec47480af8f422be2013c1870002009c1f980ae81f710b44a5825e815f00645c48ad301533c144ce805798b6324c64a84c2804f061c0008523004e02a4057869706621aa44ec80110c36143422e83a91c9626cc4d689b91b022334641883b188223dc42084f301f6222445c8171184205ac02b81cd0ac2022a0b8c277040e42a49248fed017e4a8c33140fb803613cc33c887112f208ec3968ac10a3217e48a389ef0ac247f46678d3f0e4e0f3455e84dd1d4e028e2aa80a301f505ae00d88b91262048461085a7038e05a42b585190bf215ea057c01b10d502a600c8027030e00042918a0d07f22b449dc852b0f4e0df43c78791133a097c6498c95122e34b40bb80a9046e058c4818de48153006c00c84af09460822013c1870152009c354865313b22b0428c87d50f422aea013c01b0dc21b8c3d3899d1336269c41d8c9318b6325448b80b31882210447a802702da053409088bf111621ec1d482830a6e13cc1ee859b04e617f466f84d9015e30840e68f13028e160428c8ac0815f006c1028d31060617643c985808153006400d81870002148c50683f915a24ee43d380ff133a266c4d289a706de324c64a89171882254442084f3015e05ac10b80a9039207c42f681dc82d700648d187a10c4102be00d8057096212cc25386611b3a1e3c324864721fa15fc43f80a7058902a600c801b0f4e266c62084f3134e21044ce8917192a324c50681d9042e0e9c8aa8d3106061984054816b02e21e4c174828d081215ec20a83dd0bfa02ba10bc019141a209a0ecc019141a07c40ec420992c215e20fac6b5218907c60bc817b0615076638485ba831f006c2ba86d71746267462d87c702f6266c62091bb134636d435290ad0b4a076400d85750b4a2e8c4cd8c4123762f144d18db5133a245c36b86a5050a0a0468d87610f1e1e4432383e9031e09c44888405113e12145e08323064e1f9477341878032006c3d08ad515da2b844ee8aeb0002148c55c86a91e0a26744d1899b18b636d462081870dae15d40ea87c702f638b44ae8ccf0c3e239a0c3c01900362b8455c8f05133631044ce8c5b0d521e8456a8aed13ba2bac57381870c4638b466787e918fe22f42f4871703e2359c3e385952a1e16340aa8ae51c3a00f20f8c01b0e2e00045e28c410cf21b5403986e1024225e439382a121b236ec35c85c30059061e5708ab91e0a266c62087a1030e2bb20eecd3f097d0766279814d031d075600d85750dae2e8c4ce8c5b0f8e05ec4cd8c410d4a42b44a985a503aa048475a84f3047d07565d189a31b6a267464986a505aa3bdc3b341d382f6197c121828506e502ee28686b50ef900ee0d786c10075000600c801b01760614094813b0002063473d81ae832f006c835418f803609cc2a58c9708ad02ee00c801b000202ec56c8b23165a39b4594418b8c9a41b411841658032358206cc01b0545008e00c93c28003) (ReplayFast.packedGroup 6 0x22e44d989b9040e07fc16d8d4310821a9c20784510a06071408b851d0b5e0af2134c6e10dc61b541e183c724ae07b406781c504e61c5c09080910b6226e427b884104d1024613d90690b0a053200dc01b012110fe00d87048033006432044198036106213cc01b04f110f600d8684886f006c47a442f803611aa215c01b0bad10a600d85e486f700641bd40cf8036033a213c01923e9105e00d841687ef006c1fb415f8036057a123c01b048d0f9e00d83e6883f006c3f14005803200120f5c01b03d5107600d8564829f006c0a742f380360bca209c01b1acd100e00c863487fb006c2a743f9803631121fac01b10050fa600d902687a3006c46843c9803634a21e3c01b232d089e00d82268787006c70643c1803639d21dfc01922750ef600d8cb48777006c6ec43b980363ad21d8c01b11a90e9e00d8882874b006c30943a3803639ea1cec01b089d086e00c821a87370064310439380363cc2190c01906410e2e00d886e86f3006c49e43778036317a1bac01b1a7d0dc600c8f8286d700646814367803624d21b2c01919b90d7e00c937686bb006c842432d80320cb21abc01b1df90d3600d8eee857f006c15f433580365282195c0192aed0c9600d8e18843b006410e4317803622f2188c01b14c903a600d80e8861300649aa425580320952180c019275d08f600c823c85ff006c66f42fd80363efa170c01b27990b7e00c945285bb0064a3742d5803248a2169c01b0d150b3e00d90fc858f006c87042bd803647ba159c01b142d0ac600d8bf08547006c6ba42a1803635c214fc01b0c490a3e00d89d6851b006c1f442858036276a13fc01b206109ee00d8d5884ef006c611425f8036406a12bc01b1769093600c8f8e8497006c22d4245803631fa11dc01b0aa108de00d88f8846b006c4634231803624ba115c01b1cf1089600d8dda8443006c66742178036325a104c01b19ad080600c8a0c83db006c3f341e780361fa20d9c0190365069e00d857a8313006c2bc4185803616020bfc019031105de00c8b0282d700640c2416980322ad20b0c0191659051600c8b80827b00645b9411980322d7208ac0191711044600d8374821b006438940fb80321c52073c01916d1028600d87c480ff006c3e3407d80322b42038c019163100d637185ee804f006400d8027006a27e45b48ae116c201f45b280ed174a26744d189a718b632544b58841206201c423281d911ea058c0cf814d111e01fc30d93c1176a18a459a85192046045c8748303012212ec93482d9011f066417d407f803200d403e8b65004e2d845d2899d18b62d4c2ae85ea80e3006400d803516d22b840138b6100fa2d945d2899d18b640c44d388411336310407689f90002148c5b595a500fe01c475a8e4b0dba034c1b989590a8901fe00c801b188a2da45d2899b18821f9c0d3899d18b640c44d1896b1b6a27e48cb855d0b0a044485a81630562242c08a407d8032006c013803515c22da403e8465002a05146d780731a8e2ed203ec02700fa2674086407d803200d459a80110c362da45b58753004e2d84570810d00ab006c62d85371c9612cc4cd89a7188221045058dd91cea09cc11f893911121b9402a892b0ac20732029c5c50dde039a01ac0110036009c00085230c3600d4232859d00fe1a6c05087a7133a324c62d8c95199a014c47a808f1ab2013c5da88a10dc2058c07d807d167503ee34d84c280a7009c01a859d00fe1a6c05087a71346319400c8b8115a24ee48c0822900a5028601380350b3a01fc00a80a100e6005434d859d08ca230c00d86450d36324c62d8c170e66006c17e40a1803204f401a407f8032006c5b9816100fd023e00d86450f4e267462d8d5919261b5c2ba8b9518fa1f1c12181ff02f61784023407f9cda2dba03ec01b0d361e9c4d1896b133a191428c8d55125e0b9408b84511b920acc118405780361b8c3e382850cbd00e600d869b0f4e266c62089a312d6267401c83a30e2100e600d8c5b07421a6c3228d29217e22441ce8bec806b00e401a802724fe00040d8899d1926316c64a805709862b4a02bc0190002009c93f8035007206c44ce805700fe32f4566899b124e31044d1896b1a06006c3228d291926333403e858f040a397203fc17716dd015e01381b1133a316c93f8c93199a269c420899b1882268c4b58001011e006c3228d2900fe1d4c02b801b18b635645608dd9218e224411f88010a89023e56480a1218d01f600d86450a3224bc175817e8073006403e8035004e49fc8848d1115c6023c01c8ada81a7006c3d3899b18820d9c09083ad0e2100e600d8ad715da1e9c4d1896b133631046948ab9133a324c7d789dd1bb222440b383ad117a387462f83cd0b2a169c01c80e720f601aa047c36f006a009c5718ab924fe2bb43d3899d19263ebc4d388411336310485f8c5b13ba186c00085232a2a543c06983d523860dca03ec035004e2b94039808e806b006400d802716e619145c493b915a22bac506927f000206c4295899d1346266c4d38c93192a31944b58c4110823f6403f8d2900fa2e0489d91dd188a329c6368cdf0826069c42a803480fb006c00c8b7315a24ee47ec84b10c8a34a403f8aeb0c36148c3a9807d1bb22cfa03ec23912ee1b9c1d282d3125642a40b4811904ad009e3ce80190036061c013807d171239b45b5407d8022)))) (q (q (q (ReplayFast.packedGroup 6 0x3e6456c87a70c5e0fe41ee899d1346266c62d8db512d631041b382b10eda058c10b83c906f2227c0c5403d879241b425d8fec80330e9c019805506f604f40a283bf004e0fe400c82dd0bd207742fc858f0136162c2c686c50cce0a1c24d8155007a45d4315821d08c1015675c803300aa2b9c5718ae51f320fbc1d387a707f20bfc4cd83cd07aa17a46208ad70212163c2c88667050e163424d93fb04da055431586c308c2087412040558a460c741d3861b06a20ea402a828b133a268c4cd89a718b632544b58c41108209fc29b8257054e12cc1748b37235207242e542e98752065c1dc87190d3e034c174837305b2151202ac351004e19440198b6f167601543a442e981a60dcc091879105d20db41e484e8874f00cc33b801104aa03540fc8033031a1c640b5826101123a746b6420580660e6c10243a380662b8c31183f915cd0bf66fc83a282db22bc17e40098b42144c33c81c103da1b7436f89c1137e05b40cf8237122e10a4440827703124484210819300122302160c5930dea124c03282c087470784344411b8b261bd408d439f806608ca0d0c3e503410e760199050858f09fc2c282c704e6515c0a64327a15a07643b9402f845226744cd880f04622f1438d802f064d0dd62b081dc85031b7c3b0828100fd0d3e2ac864f16490d26143802b84ce16b2014c029005633044f041858a3201e42fd8141090a0612185cb411f560b6e327801081d309fc1b380e902990a2e51e8ba515910a1e03b8667002d09a61d78dd3050e01fa102c13d03d30fe40a241c58e5a13ea019c1c51d7200ca0e2c13b012600ca08ec6eb1fb61e02062cc5b206a439406c4033818a1a3c01940c5818a00dc01940c584d2004201bc01526f900ce102811d0516081401b803302d604ec0be81830522429a019c28b040a071401b80230cf200cc328801d0b421564201401d803a2b6458e89e915e2031417285f90cd21f541ed88cd044207a47868ffc857b0b74157c9ef03b90a2e3d081c483ff07fc56c420580664bf40e2c037038a00cc102816b027618f413084fb0dd6060c2fc8519055605f42d0842514561c5c4d686cb11ee11f40c441c1838207b2102c037038a00cc155958905564e5c15580e50556555c3a982ab0c36194415e8a2b18ba0ada0b0c5670d462a6a062c9e9018902364f78182806f07140198161055e05ac0d1813b0c7a0c2c1458205030604e4046815b006e065418d82da86170abc09d803302c207140b58041016623c431e86ad0a1a0c2c2ca85ad06420f5488d8717059619aa185c50d02d602cc4df88f10c7a0f5474092e90bd242c2102c28b0e6e1ab4286834f0a1a1cdc356804d08ea1bfc10283c500d6055432c830b0b190a2e1a481cf02b616fc04686ad0a1a125c2e3863b0e1a164c2d6907b07da0a2c3ac849f06fd0d3e1e285ac85170a5414543498e6e1ab428684970dfe0f1410285ad00d6171c32c830b8b7a127a157c1c502c20abc01942e7a5fa017a157d2fd26fa099637580ba82c30714019826502c20abc0b581a3027618f40fc817d03061444009819509f61bac092806521aa0c6c00b82dba0f616b403b42af84ca4e5c132958904ca4df41329557038a00cc0b0826501ca194437582db21aa0abc15b42db8c361d4c15ecb1d00aa041455f42af80ca005c2df82ae856f1e9c2ac9298855f267462d85370b2a00b202ac05513390586132811d04ca071430d8161027607e40be804102d602cc4df88f1073e0b9c0d180c90f560f54866819708120914392849482c309940e280330a1a1aec157802380460582157d5892a1e00cca8680b311e226fc02f83d51d02433420385e90e2e0b2c2e392de84f72c440828abc84d30aac019426580660aac0e242078e5a0ada102c6b713963daa0ffc16101662c1a0e2c0d5002200cc0c0d01d09f502462e185c500d500ce013868f0122009c019813b02d6000413087a1034605ac094863d0ea6071402081ff0329024601380cd012204a2066c0cd004e05ac09d818d030204a20ffc4fb034605ac41e80bf0e5a2e2c96840cd819a009c0b58129027600cc0d7839d0daa02ec27d40cd804e18f409d812902d6068c0fc8645030603340ca829105ca004c141851b11b2350c442882e819b009c31e81a302d604a409d82610ea607140ff818303f2191402080330002148c10385f90a3206bc102839d044e264c37082650b4e00d40b1830710da27044e388cd1a8608dc4208d31110a0bac066834f04e509962be83bd136626b417482eb119a457447b83a70615081e2c781e483ff009c27d41e580ee04943338264838b0b9c05983d511e226fc1a4911b03ce21d40cb84df055208141038800834317fc1a440cf83420622019c033038a033c3ce80ec819f009c094816b038a063436b80cf02750716013868f0067009c094803302d604ec0c68181874606ba019c03302fe009c0b58261025202440e28027025218f40198091011208843d08194812306040fc403382fe009c0b582610c7a06b409d8129034602240c1803303f202440e2c9bf18b605c403f409183f2060c044817f0c7a06b40b58d0f1d021c5c0208091019f0e740d740918daa079427d40338c8a033c4e089bf138e350c62d8841110a0244157827307ba1c940199246819f19143a983c7078608841ba8269019e09c41ce82572052) (ReplayFast.packedGroup 6 0x1e7431e40138066001c0c6816b04c204ec00087e10032004c0d7823305b24bf40be80d5003a26fc4e38c5b1082095c515911b081e1b5427d83cd037e02bc2df801a803b001c0b582610fc200cc009800100324bf406a861b02fa06340d782d90466060c09d81a30776107c1dc827301d226b44dc88f71082446c20783cd037e00742fc85a10ab620d413b401d800e000400e81ed0bd213ec00dc01b2242056c0de91ed071e010c364843b29c1007600380330e2e006c12940138032194400381830fc200cc0c6813b034605ac0008679032a0a4441e8283119a236413a911511e223bc62d8c4104ae14dc13f841f0772004a00dd04527f616b414340198fc200cc19880cc80271b740bc8772800f3ae4003859d000217740c340078026001c011401380021e740098007272d004e003801b06a20e74009801911e226fc23783db1c921d6c88d40198026001c1ce801b06a2009c32880010cf2316c64a853704ae09fc36e87550032168400e401980520ea423783db0672057c15c852f06e5004e003839d0032004a00dc7a1000100661d483510f4e0ddc4ce899b134e169c62d8c951882210413f82a7032e0ee4193401380260d443d3899d18b60e7413f83a906ee095c25986d5192a0a9c4d38841133631044d18db50b2a20ec000819707720b1c00c80e90f16152c2ac821720da2b0200ccb27034a2c82009c3510f4e267405994fd03fd001e1a8802725fa0006019801308ca08b400c8007003605ac0d18261031a07e40ca82e5007a00040be86511456168421580c9136626d44dc835d077a192c32688d91b6a210406180c708320b0c171888d112621cc02a80590d4219ec036832317e633f41ec80fd0aae568202cc64d0152082c2258059051d02a690d91bf00b31c6c25540558dba1b7c156403d803607e4019818d0caa004c11680190036065417281f9006606340b5800708ca060c28c803d025201544d988cd11b208dc8e881f7222a0b9435e81a302d6111c33a86d5035e0a3c2c1871b04e1015600d801308ca05ac11680330a6e00640c681f9032a0b940c18519007a3a74094403d8c8a01642c3401b807a039400d803d8032001c009822d08ca00cc01e8201027a05140bb926f05ca077428c802f00f900f6054803d25ae004c1168019007a2bec172800700aa009a01ec0a9002608b41d48019000e009c32884650d3e49bc0ec8377133a268c4d3859b0b4e316c64a8db512d6210413f8257005205340b1803d1116035c1c9830302120b64275840f033249a40e6410989760a5a06bc79105ca045caec8682815300cc5b78e4d002608b4019801915fe0b9450283a9000e009c328846528460ddc091899d0b4a316c12b8269049102062d285a7024204fc0b640778c8a544c02cc2351359006eaab80330026119411690510fc23e341d483510d3e49bc0ec8377133a268c4d3859b0b42169c62d8c95122e25ac4208b1d13d209fc12b814d0242058c01e888b121e408c08b82310606006c25d9269030a0b6417d40198f3e004e019801902d6068c09d8261031a07e431e82550e320164003819505220b94009883d0cd21bdc0f38a6910ea14a410f84fb008230542ca81f702fa04e4a328d7a80b3006409d8093003200cc0c681f900b205f432a8019030618f4019818d03f21c640b582610276068c03b89b3135a23346a18c4120460ee4882841f04e2045c15f83050c9a030c1624077803205ac0fc8033031a18f431781830e3232f4130813b03460ac41b380e902c6018c4e088cd1a86408c08b82bf0c9a20a2031c3b9220a107c1394059803218f4019818d03f21c6412a83a703060e7c03189bf0caa0162031d1470c9d0166291813b02d6186c62d8c9504ae14dc36a84fb0b2a016421b81f100ca0a1c0fb80772aba183c895405982d600cc0c6813b18b6095c36e8537192a18bc38c826103460dcc0a681630a32456c49989c11a86408c08b801b24d215b200cc0330032001c013865100b204545768b7517062844582869f24de0ea4172899d1346266c4d386b306ee374c0918c5b1b6a25ac5e2884104fe095c35e86dd007a058c0a68df9112e09cc105822901ae41b202cc0590102006400382050746009c32883a70c36018c4fe8b2515f6553417288e9107a159c46688d90186071c67d80a911dd018e1d480070e321a7c937862f07f2018c17f8377133a268c1ed83dd0b6616d462d8c951b6a25ac4f08163029a13bc12b88970b2e1a0c83681e31fd9020600c8007040a0e8c1d3861b0a46016403189fd15f623a441d828a80c70ea4003869f24de18bc1fc8377133a268c4cd89a707b6316c4b58c411082278417486dd04ad016600c8007074600cc02c401980322dd49cb869900662e0c5088aed022a0ea434f837724de269c420899d18b609fc12b86dd007a266c5e289a312d632545a08081024615140f882eb05b20b44031408195da00cc5c1926f134625ac34f8699142204541d48377134e21044ce8c5b04fe095c36e803d2046009c0b1811700ab3f1c9da403d8d9e18a40ba814c8033006401180190102006418e8033073a00f43d3897d07e100f602a839d074e186caab899d18b609fc4d38841133631044d1896b1b6a325441d87190d3e0fe40f683a90a6e095c1e082a709660ba415880e90f16165c01e4055806627741f78ae315ce)) (q (ReplayFast.packedGroup 6 0xcc4049401b8172029427f80b700660cc428b86d7003500ce05c80a500661e9c828846317464b2a05cc001014a02e406380df06621e9c4ce8c5b1faa0cd2063c0b71eba029439d899b18822f1439785db09f215844f680c68173000401380b7014a040c19885170f4e26744cd8c5b18822f1419a85951b0a06e409884f90dae08ac03f85e90722162c2c684ed062a124c60480b881fb029403a8033933a316c019401b814a2c540528b8316ca2cec306801a81af3e6c36b848c8127371404940c5965e031458340cd8662104a063c48327dd03162418b28814b009c3ce80c500be035c06280b7002214349be86d51eba1bac06380a5019a0282063ce1d0dd61b542e385e92a1a46d48fe80c681d334ec00040d78022009c05d80c526f9033620989b3135a0fcc41d8c4113de022a062c001016e004401392fd0186031412680cd009a06e40fa844326b20432066c00101920a6c14e8e2a8193000492485b700d503160138011016e030c97e80730a1a1ad47ae8029009a07d48468443018a1a443c040c580020314a6d80008053143435a92fd01821e0438b8737039e0334064859500510326000801d0c76083c2f480c91c55033600081cf249216dc31d806b0bd206d413e80c9872201fca1c80c793662dac41d84c48183000406f953325a101ee000850d0d6a163c897801d1b0a14e4060820f037201ec22184ed22f216fc14a8f00818b0a5414984ec818700048978e1d017502962d080a5165d02de3d080268053104c9a583f2804f009c01480a88073114428180b7035500a601380e500020044013813d00aa08f40d89047208226740fb82d519260d94216826a804f030c02f80290186009c232810f00ea267462d879f018a32cc01c8b24818b00a4062828b134631944ce8c5b01862c444f28b0715de2af434f82b106ce34bc1148247013f053404f40c596de2c542a08acd2ad22bfa061c0c30022111c062828b133a316c5cb80010b2a49247b68e8c818b030c0148b6f162a393c2fb40c3802200a407687a7133a316c19a8595003a076c01384650b4e169464989a312d636d430d80b31f36030c06280c72a262d82063c7a7133a324c2b0801316690316a898aaa8187001c0768ccd16222c3c8f08645116a31f402b83f509c502ce6c2800081271e9c62e82e080ab1ce40004029804e005404d80270052024c008801505560154aab4093804e005405980290556024c01340b3804e1194589905d133d024e2328b131e2e267a01ccabf15e241c4ab44033a36a5432014c1b1004e0054039899d18b638ea013c027027a045416e81e9004e024c07240278002009c061802900662dd45088b1b17061a7c340899f160a16845978083285100ce01480c3006627f45888b6f09060a2a019c0290186009c328803307aa0fe45028e4d007100ce4f28b150d3e0fe40ec862f07ba034a014c0c3004e00a45ba8b1b00662cbc2d0899f0d462b4a019cad30d46267c2cd82ab16bd00a6013802901660aacaab4029818600a40628033020a2b2a062c0c70052030c0138b130ad200cc08282ab158900ce1ea899d1336269c0198c5b188221048da8c671dd606843b191a309664322014c7530186009c32880c5018e00a408282b7157d00a61ea8399133a269c0198c5b108220fc8da8c6713d200a2063c0c313ca2c1c13d8abd0b42144c4ce899b10761a8c1bb8413124231041d583ad1dd613cc1e080d303de097425888810c3a051a062d01d004d030e013830b004e030c059834f166d030e06180270ca2031472787a71336310427f80c7007253f2063ccf1206d031601380c31c9e1e9c4cd8c41074a193c1aa871905bd030e013801101862dd458d80c5160a3d74176944d15a5031600b8b7c818704cc062955701861a8c0088027002e2b2a061c011004e030c00bc0010a1a1aec375811b200212240fe8671087601ac10991ab0cda052c00b81270239030e013865127ae030a062c2db004d00e61ea803881872c4c500803881672c44a738b550732041c14f91fa81530dd40b44093804e01b6155801080b301a406040558d462b2a028c395159900f638c8280804f009c09e8071022a039c16e869b07f21e9c0a2899b18823a0486682bd0bd20c2438b809b01ca00042c785910936124ca6d853d0de212d40424027804e2d047d5802716d62dd434d87a7133a324c58d899f13362f142ca803c808700046c2801d0a1a03044c78fe1232a1dbc195403d80022dd434d86451682158455b80df227e150c0288b90804f009c5b08b0f13f251cc93f803987f21e9c4cf899d134e00cc62d8841236a00a68d184b30491009e01389fd1622539c59b927f00370e643d3899f003626744cd8033020e316c62083a1236a27bc3708372804f191434d87a7133a268c4cd89a71926316c4b58c411082333402b8a890792009c014950c804f1a6c3d3899b188219144d1896b07922a244ce8c9318b6015c66689a71082009c014c039018a00a410880d900670f5418b402996660e641ea81970431009e000869b0f4e266c6208645134625ac4ce8c9318b6015c6668b09077603641d683770b2a36149f6401d8706000200dc3990f4e267c4ce899b134e0c5c2d98c5b188221041d08e81219a065c1ff84068033126427a40138aea1b5c2ca8e5a800f0be4000c0070276024c00080070026) (ReplayFast.packedGroup 6 0x7c03a90ad133a266c62d8c4109fe1db40eb404f82ca0c6458e8b25165e17e438c82fe8003006c001816d0daa004400f84650b2606cc22285070002132c31c848f0b1203441f1402f80aa000e07b879f01ee1f840c2801f021e2e740d8899d1346266c4d38c9318ca25ac5e288410066000c36b86df12b22cd457c8b61158e14646978229005e012c12882ef108e225408b4003992600cc62d8b65159a2dbc57f8b3b02021b8c370804f04761914114897f0d0e1374228872900060aa415a817302c503e600880c9003503de0c2801f06021b5400d836b227203dc2fc80f90f4e037c17f899b0e2e31047f78311014e046a0c2c011003e119401480c682f31b5c9654165803e414207bc01f02ca2032028c0f700a102963d3899b1882029209dc28913d22ca45788abf164a0eb436e809f813e34ba047cb9d0022186c00f810f0b4216942d387c313d22ca45788abf07e2508c36f82d9134e067c420888f011d047e00f80ed0b4216942d389e916522bc459182c9023e2c941a2899d1346266c68d8c9318b636d44b58bc500ae22d40a6813b09560f2a066c01f173a033201bc6d5015e0c02015c4510005007e00f801b002200ac01b4001989200020bac615000105b62e6800082d338ac0004083810600020afcf6d0001001e00382f682af12240004153a0820002042c085000105461b1800081a30344000414fa25e00020a5d131000104fe18680008277001c271413589920002098cfa9000104b627680008257001c1d94127a2f60002091d0790001047600388648237288400040e181c2000206fc0df0001036e06d800082330c4c0004117800e0832086c3b5000103a61db800081c7085400040c184260002053c361000102560398f1703d500ae000881101be36149688f0b1bf654cc8ab87ff18dd007e00f802b00470154011402b803e01549cb801b003e004428680e3012a00ac02a86510ea6029c06040e380021aec07484970dfe45ec03580db23720544071872d1061038e00086ff22f61aec07480d91061029e5ce810f01a6156405382b7166d036600086eb21aa1224ae540a7800e1684289801b06de267441d892118b6245c05340d3957e1a8c59240c1812a007c00d802b173a015432887530f4e266c62080c115e242ac58e40c1800e1e9c4ce891718b6248441d810f00360dbc28985a1014f17d4912883f05120ac4124825d0962129c29a82cf014e1cd204ac0110036007c35d80e9012a026e2d680e2812f2b143518b54812b000435d86ff1a7645ec035815501b646e4418402b80021bfc2e6401f803e039400f80e7008a01f4782899b1882045400d8107005603241cd82ae8057000400d810701be007c073804500fa3c144cd8c41022a04642f68c5507360d8404d8357144100a6000858f1b09007e008801b06de00ac06c8b9d003e00a45088b6b07e61314597899d1346144c2d0855918b6245c4b5909308260ac40a186e1006a2dd4282819f1212191444083fd0462106c04b4029973a034c0148143022e104a014cb9d0b422afc5918af1163a3c141ed8c6a803f000406c802b0022037c00f800101be03645ce80110a1a006c35a80c108ba02cc92485cf1e163ea405d87810f0e083c03987370c6e18c4014815724260f340de401f80022e7400d81b1133a316c29e85952492174c2e7814f076a099c1c3915f012a0e343b492dd003e127206cc02b0022006c3d080c9272e034e069927f270a555c27f81b108260ddc1d6899d1346266c144896b188213cc06c955281a749fc2d085a513d22afc5918319164a264c11380d281930004823904105320edc0644105849e2d8a071c105000100ae00d8107002200ac9cb8b9d0036041c07186b508de045c08681430825045e08b85592535045e55f86a9164504362ca801b020e0f6c28687a71336269c62088410442079c2f487170c76171c0df840d05961e0470e937c81c72e7400d927f036226746498c5b01c615f40a783910213049480183490719038e000859501c60416092810481c72d8c0398daf01c62c9a015c01b020e00449c287a1003606c44ce8c5b021215f40a78391024a0794015838c8213006c2ca81e526f9041e00080df1b0a14fc2e185c5087201ac7d4820f02ba1322082c031050e124c09640338066281207ec35b159903e6022835b026903de34f92d6818f0dac2ac832c81874344000401b81860d0400d40c5868a05da061c01b002207cc0389384816f17a42e340718002037c820904705324b42022c35b00f9009e2de82628037009c06280b70036039c022814517462674038879f02ee0bb423281dd0a3208c4323899b05e6269c4208bc5040215742b0807d084e363c79182d901f203dc1cb812b081902de00d80270186006c022814501ce2e8c4cd8bc51882045403880b702ee39dc779854903b9031600d80c3a5fa008a022c01b0046006c01380450186026a05cc00101be46e46bd40a589e60c9a049c0011eda3642019cc3f2245006e013879d004e006c97e937d004e006c97e80a5006601d44ce8c5b09fe0314659950c80670004013801b0d62122497e80a50f423d7403a899b134e2f14420809300661b5407e40338002009c00d86b1186a19c4222843b042601ac8d58153098200cc0758d0a81270dc428a4033804e006c97e950c8037009c3ce80a50036))) (q (q (ReplayFast.packedGroup 6 0x5400184650002004c0f981b1133a268c6498c5b1b6a25ac666802303d637f42d08b2916462c9455f88b507e9008e000928d0dae554a00fc79f0259004e00a800308ca00040f981b1133a268c6498c5b1b6a333400f8dfd00262b1c5b08b650172347a009c0011f36004c245401f8002035a00ac00308ca000400a879f06960254001801500e600043cf834b0362267462d807f0722324c6d7812d03ee197c2464003804a000c6d78073000207cc00f8b6280070004011800100be006c000804d0022000c0dc80390b2a0114005c6ef027d000e00d800103e60044026800303d60ddc36a8391008a04bc9244003863a006c01f800103e606c4001899d1926333400540458a1a00747f78fdb0ee213c2005c5a70b4a165462d8c930a46000400d836f091a007432281db00ae058c481851f04620474005843524ea198436a81f71fde0264a32403f80a60494093838d071223ac096832f023100e600081f3003607ac1bb86d5072245d48af88eb02590096000805e8047086c2b0836a803f104c3d38595133a009429c40038916000600f8001028a000c355807c80070004011800101ca007c000814500fa000c06287a7134e21040bb80e71336267448b89a31b6a01141af895d09aa043c62082d91926077402784650a3200e401f8f23072210340b98c650a4605a40fb837d1efe12a42178ef6807f1f841eb83d910a500e60008003003e03143d3899d1926266c4d3884100fa01140a289a31b6a25741af84d503ba2f144b580e702ee08041148c17007e08ec65481fb07b20bc401c404f82ee04541cd83b9077608240b98495081900fe00f8001028a26ac6a084a9007d0116000807d003e000c06287a7134e21044cd8bc5134625ac4ce80e702ee051410086d90db600fc1cd83d707b21e7409e86450452353465481dd0e36114406e823a807f000400f814505b2080400d836f1e4605cc09540038002007c00180450f4e268c6da835f0f3e1e841df40038002000c04180e48007000400f830101ca006c053800101be054c07480030f3e0454022811b0f4e00144cd871707f60772001c029002100060018001003e00fa001c001003e015419840018022186c000804f00ce0594001855908022bc4a11899d1346316c6da8abf234e257426a825e80cf013c0008b9d082600be2ca80b2800700040018b1d2526168420940018002004400d802f00ea01a43ce80011f56019a034c0df25a201a4071813080eb007c000802f0f3a44e2033c79d168100be027802f0dbe000c00f87e10116019c20085f9173a0f4c17f899d00ea1c8462d82b10149019e027802f0006004430d810f15e60d14a11899b10763104033408b809e00bc36b80030022186c087801b01be2e743d3899b10763104085804700ce451c38b904525a1019e5608af307720b641ed8416808f2cd42fc8324805f000c000801f1676059407e87a71336310407c8aff21561e745c140038002004400f801b005200bc34b83310f420f4c4ce8c5b008e1b54050807f0b2a0e44047909100ce000a023c66f0ce2111407181270b5a023c035402f802200a4232861b003e013c5ce83d3133a268c62d8db509fe000c017841300fe022c9308011003e013c5ce802f082600a41e9899d18b601fc001861b134636d427f808b06ce05ec4d38841133631041d5814d067a469c16c871f008e152a047c15501b607440c8408b82f62afc29983ab06e500be001802f002200a400f804f07a6267427f89a71082316c5ce801b08ca000430d810f0daa1b7436f807501161afc5be82b105b20b04057819f024e064c0ad888f07120734691408b803e11940088029009e2e741e9800300ea156436a8003003e0044014804f07a6266c62080010c36006c59c8af307b60ee4057819307a101d636f86dd09fe266c6208b1d165e2bc41ed83b9083e0eec18b8772805f1194001802f002200a400f81791019013e3d08000805f00bc930802f0006156459a89ed01164a4c560857505b226744d1899b134e16cc2da8c5b1b6a31044208e2d234e25741dc871f07ee011e3b68285081900be00180110052119430d801f13d20c6455f8b23165e01d4209899d1346316c6da807f1c5a14cc0234003803e004401490508003004430d801f005e0004047800302ca02744f48319163a2afc592804f00ea1e7c4ce89a315e2316c6da880f01731c6c1fa409d800600bc00085a10ab24a4c2094003803e023c232809d07a605941a98003173a15640688b408007000c597409d80360274047801102da0b049be409d811e00bc00080110c36007c0c2816501721e7c06683d3023e16942d385a1133a268c16c809d164a2c8c6498db50ece1c6c77b40b9803e031c047c02f0002006c06f808f01062e7420985950172150c2248126811f037c0178001003e03e40668b9d0b2a06c42a1899d134610b462d8c6500fe0e440b481f706fa2d945b0895915f242dc563402f803e0142000c01f021e00bc0008b9d07a626744d18c5b18ca13fc0b286dd0dbe0d4c047846f2aae027e158809e811f007c0008b9d005e03dc047837707a6268c632810f027503de017801f00020f4c5ce846502ca0d4c9cb801f00061564068caf3166e0f6c1fc400389fe2bc458e8b2519e2203a000c02f0006006c0b684a10002059436f879f009e49849c2804f02ca) (ReplayFast.packedGroup 6 0x54002814309f6000400180050a1a119431e80230176010470e80b723f9005606a8007800a4bf4000868f0002001c09c80050c7a005400681951cc20a440c185f90a3203c485589c111b2320c35a83290aaa087c22681c50d2900560008017002a007200fc001052218f400f815d0049007e0018391024e50e42f480310c5500760008003002218f400381390252148c02080170c360e641ea800d032a060c68288d711b2316c47189c1236a38b46338de113de1b840b78372802f06ec003c0010d1e000427d8017000e00143968038802f00040018011000e00a431e812900820e641ea8017032a0cfc0c185f91ade42ac8fd91fd0c8e19244df86e311c6020200bc071000f000c000863d000a06b40bf80070b3617b4006819524221b5407f84fa801b1e840024007800200dc0008003008205fc0d6863d000a08bc0b891fc800b000434780010c7a00140068017000e05f400e818309f6000c00885f90b42144c32887530d76143437f815701b201ac38b8167084a451c0e083ab137e092448b84a70311007600380d4802f0004001800d0c7a0104003817d0b421b048fd400d800e004c00280d5002e04ca003c001030200160008003002218f40fc81290c8a007c1b78183006614642fc800502fa16840d7869d1326089c079802f000e27044df8c8318b6245c91282b104ee062401a805b04e6244c0ce848508a21552003c003002200042d081830bf214640fc8221077627bc18382710eda24444d989ad057e23dc13b800d031100160008033003e07e427d80110002060c31e85f90a320dbc0948645035e1a741138005003a451c03089c1137e27140ca8d43046e245c81290230d06221400382790192050407a83df0272070c42f401d800204a400281830c7a17e428c8717007200742ca9249021a099c1c68387026e0f340d3916b13dd00e60a480b2800b000400181290c7a06bc0c181ad0b3606ec01c800502461c5c1c882ba800b00040d7812901be00e4091811b01d2001201cc001002218f419b80a7032a0a441048d4511750076001801d1c5a1c5c3918725007e00e4050403f800600442d385a50072053401f401d8002060c2fc89ad18820d5c00e403f8002000c09c81830bf209cc23383df038603bc4e2943910be0e4409b913d003900e636a8fef003900ce000801f006600e427d403d800600442d985b5029900e601180d4806f00fc27d40338002007c00a8001003e060c08381390abe06b2006c0b1023a0034242402f9dd61c8c4e089bf1a86245c0248682803f0004001801103f204a4322863d00820f540d7869d1326089c01781390306007c2fc89ef23fa47ec4e089c70dc2169c6a181a9029a2214139401f800200bc02681af003e004c094803302fa163c333850d232a053c70e8fe10ef6010a017c001000606bc00f861b008204a431e810f005e060c038817d022600ce00180110002060c28881f90d3a191431e80f3044e0104019832123f6319c3918603136626d44d68239057e0bcc48982f50a060ccc2438431084500ce0008003002207e434e86450c7a03cc0c18227132616d40a680330c06180413940338022000c00081f90d3a191431e80f3132616d4090890f0306144474089c1137e14b46c08d43057e3f6444282f50406121c9b8402f800600040fc81af044e0f541cc819506820c3c03088d711b21c8c47188f30686378200fc0010022000c020863d07aa0e640fc81290c8a06b406a81af0d3a264c113801f027240f49d281cb06b223cc47883e91b02316c1218730803f000c00080410c7a006e044802f23f5005601184fa8027000427d40118002068a001c16b0003007c00082e700060414000805f00060cc400f8001009a006c00980150021009680183891902163200fc01f0006034c00081612aad007e0018051004a007c00180010556545c04b4025803e000c80e8050803f49fc001400b836e030a001c0250016000c000801b002200843cf817501c2016403580e3003d008609380e900b1002e0058021000207ca010c00300020b9c010402d824e00b2018c5c5091e162a010c00128520004010805e805b0e241c3815504450086000848b005a1e9c4cd8c410782268c6da899d18b6000c0008f9b002200f4327915b004227b4052402d805a00048c4402d805a2c9c0368002805b009480e80028047026c08681088007000c005c0010151000e005879d0005002e000805f004601cc0058001005a0d2c3d3899d1346266c6498c5b1b6a31040198b77155e2df459c8acb0abe107c1fa402d8f42000a011c5230006000401187a12852002c000834b0f4e267464980331f360564000834b03aa063c55d40238036000c00580010f42008c1a587a7133a316c03f8391003600040dc812d11d63e0412086d3092604fa011c7a10daa00dc876815b004617142e18127025e01aa011c02d00623204249814a8017000402f80390046002c039800103e61e9c4ce8c5b00fe0e444cd8c41009a000c0fa842d0f422df4096804703ee0df201cc00b00e600040f9841320ba008e00187a100f6000c005800103e61e9c3d0899b18822df457e8b5704122ce2005c0010016017a010c5a7075a0dda005c01b00060004009804d001600563968b8b2492007425e8020801705fc00d80010d6a1e8410381b90015004e01f801a8007)) (q (ReplayFast.packedGroup 5 0x13ec000800700060044007817d001a06540fc81af0caa0d04114801708ca16840c18015014226cc4da88d91a8636d41c283810196135401082710b0610fc015868680430004006819507b2208a00ac0010306003c0be855b0002000c0038011035e07e432a800d0682005c011861b0dba1b7c0c1800f1f1211940be81950042005404389ad114a027a00ac007000200440fc800d032a08a416c83d7002a23646a18d4d0d120bf426940158002000c0088007001a06541eb800f02fa168449d898713661d9415880148043000400380110daa003400b8183001e3e240fc8195035e08a41a086550e2e1c6c38e86cb08fa009401088d91a860b4c194879105de078434340218002000c0088007002e11940068341001e05f40fc893b0716008445b402580020044001800703f21c7438d86dd0dbe00341a08655035e003c0be819507b212ac11f814d108a0ac402589b3115234ba011c00f01a9005e000800703f200340ca81af04520d0432a863d05221c641d8846903cd003e00084fb0002003c02a84470272057c0c1855f00de06b2007c005002200040018007001a06540fc812904aa03b436b864508ca005c0be85a1087e0a8405082f105de10c421989b3136a26b40078d431b6a0a9447b8913116a0ccc24280218006168428980cf2591005e00280070002148c00b81f902521914076800d032a06bc1a082d90452008c01281f7004204b2012c003000e1b5c32f8c9f04a1008e00280010006001c008825508ca060c28c81f90252191436b80ed001a06540d680890676166c2b981fb087a0a847ba841505e2178a00bc0050002000c003801104aa119409486d701da00340ca81f900820cfca898399079e3f0403b89b3136a26b41a68d811a8636d44708c17116a04440ef82cc801b1e7c0064015829a096c2cb84cf03110036000800703f218f438c801702fa00340d782d9070226144c18c5b188219540018011000e00040fc871906ce18bc85983ad029a018c0c1400d8002000c0088007002e05f4006861b03f218f438c801509f61b7c0d7865505b2060c2888023004a16842fc9147084a02f44df89c3075a245c6da8189099e096a012c0010582019418d802c804700040018011000e0b6431e804106420e641ea90cd0b6a00f44e189c7111636d4420825b080e102c03c8368802f003400a8001088e024c27d400d81aa003400ac0070002000c0fc8129197a0c7418f400d80aa06ea003c00500020632002c00109f6005400382650009001e000868f0002000c0038005002a003400b817d0c7a0a440c181430c2d0076000800302fa088421489be802f001c02f80030002) (q (ReplayFast.packedGroup 4 0xa34075821f026e02b416b8151066605f420880850981003e3d0800c800b00143ce800c800b001c00880030002003c0be80050c7a00ec094400f8022001c0018001001a0014007863d025206bc29181830496066a007c001000e000c09486d725a626fc00680010c7a066c0c140058002001c0018015025206bc0078017079a00641a0841d07220014013915f04ce09bc2d680aa800b00343a1800d000a43b4136900301461b4c0ae849300ba03ea00cc001001a0fac18d802708be1d042808018802f0014000800d000e000c0d782d9066204a400b871722420a8c1c88626802f00b42c98de704da0a1a007c0d5001a001c0018001002a04a436b81af0f42041c0c1819502720d1c00782910372157c20e826f035a0e447c086cd191a04fa00ac005000e00040018015008218f409486d7066206bc0d983d52a260e6416c89b5137236d4420895d081613dc0df80d511b647f200ac00700060004020863d025200541ea9513135a31040464015801a000400180410c7a1e8419f8015027200a400d4015800a00340008003000e00440c187a1032a148c09486d7066206bc07883471de611ec46b88d9035a324c62d89c10b1e02847028bb91cee089429e81d30a9617a405f878f080a02d42c6400f801a040c042815d003e04d4048400d8002) (ReplayFast.packedGroup 3 0x13001a1e740008003001a0044003801506de001432881af0c7a0b640c1800b0bf2003c0ca8291068242ac4df89c718b6245c42081732366005c0be801d0b420d9c38b912104ee067c004819311020bc40a34017801a4bf4002400b801a005400287a100161bd48488127005a0554801838d19021b1c1bf400b801a0054057815b000a1ac461a81570ce2111421d806b0182002c0164015801a1e740038003002200040208005035e18f40078195067e0f841a0839905b246c41f382b311e623c4477825911b2316c4718c412522363c8678de1048a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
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
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  intro h32 h44 h53 h58 h59 h64 h84 h96 h100 h107 h122 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u123 Z3256 123),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z856,(R Z3929 u53 53),Z856,Z856⟩,(R Z1585 u96 96),Z2399⟩,⟨⟨(R u71 Z302 71),Z3446,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1071 6),Z4002,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1857,Z2610⟩,⟨⟨Z503,Z3633,Z503,Z503⟩,⟨Z1277,Z4074,Z1277,Z1277⟩,(R u100 Z2042 100),Z2792⟩,⟨⟨(R u70 Z667 70),Z3825,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1457,Z4163,Z1457,Z1457⟩,Z2302,Z2908⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3315 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z900,(R Z3946 u84 84),Z900,Z900⟩,(R u1 Z1659 1),Z2439⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3505,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1110,Z4018,Z1110,Z1110⟩,Z1905,Z2654⟩,⟨⟨Z554,Z3708,Z554,Z554⟩,⟨Z1339,Z4115,Z1339,Z1339⟩,(R u57 Z2083 57),Z2815⟩,⟨⟨(R u7 Z701 7),Z3861,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1490,Z2335,(R u123 (R u121 Z3040 121) 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3339,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z952,Z3966,Z952,Z952⟩,Z1727,(R Z2486 u108 108)⟩,⟨⟨Z424,Z3553,Z424,Z424⟩,⟨(R u71 Z1152 71),(R (R Z4038 u84 84) u107 107),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1946 70),(R Z2695 u84 84)⟩,⟨⟨Z593,Z3746,Z593,Z593⟩,⟨(R u32 Z1380 32),(R Z4131 u107 107),(R u32 Z1380 32),(R u32 Z1380 32)⟩,(R (R Z2168 u105 105) u122 122),Z2844⟩,⟨⟨(R u32 Z742 32),Z3883,(R u32 Z742 32),(R u32 Z742 32)⟩,Z1526,Z2358,Z3168⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3388,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1034,(R Z3982 u84 84),Z1034,Z1034⟩,(R Z1798 u107 107),(R Z2565 u58 58)⟩,⟨⟨Z466,Z3589,Z466,Z466⟩,⟨(R (R Z1214 u84 84) u96 96),Z4056,(R (R Z1214 u84 84) u96 96),(R (R Z1214 u84 84) u96 96)⟩,Z1979,Z2770⟩,⟨⟨(R Z628 u69 69),Z3780,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1404,Z4147,Z1404,Z1404⟩,(R u44 Z2233 44),(R Z2881 u64 64)⟩,⟨⟨(R u1 Z800 1),Z3909,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1547,Z2378,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3292,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z866,Z3933,Z866,Z866⟩,(R (R u32 Z1610 32) u64 64),Z2411⟩,⟨⟨(R u71 Z310 71),Z3469,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1077 6),(R Z4006 u53 53),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1879,(R Z2619 u59 59)⟩,⟨⟨(R Z524 u107 107),Z3644,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R Z1294 u58 58),(R Z4080 u107 107),(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u100 Z2049 100),Z2797⟩,⟨⟨(R u70 Z674 70),Z3829,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R (R Z1477 u89 89) u125 125),Z4167,(R (R Z1477 u89 89) u125 125),(R (R Z1477 u89 89) u125 125)⟩,Z2317,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3319,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z907,Z3950,Z907,Z907⟩,(R u65 Z1679 65),(R u44 Z2448 44)⟩,⟨⟨(R u1 Z376 1),Z3510,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1120 7),Z4024,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1918 6),Z2662⟩,⟨⟨Z567,Z3718,Z567,Z567⟩,⟨(R Z1347 u59 59),Z4119,(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z2124,(R Z2830 u53 53)⟩,⟨⟨Z709,Z3866,Z709,Z709⟩,(R u32 Z1494 32),Z2340,(R u123 Z3083 123)⟩⟩,⟨⟨⟨Z141,Z3353,Z141,Z141⟩,⟨Z962,(R Z3970 u53 53),Z962,Z962⟩,Z1736,(R u57 Z2497 57)⟩,⟨⟨Z440,Z3563,Z440,Z440⟩,⟨Z1158,(R Z4042 u84 84),Z1158,Z1158⟩,(R u70 Z1951 70),Z2742⟩,⟨⟨(R Z602 u5 5),Z3756,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1384,(R Z4135 u53 53),Z1384,Z1384⟩,(R u44 Z2177 44),Z2853⟩,⟨⟨(R u32 Z755 32),Z3895,(R u32 Z755 32),(R u32 Z755 32)⟩,(R Z1531 u96 96),Z2362,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3412,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1041,Z3986,Z1041,Z1041⟩,(R u100 Z1832 100),Z2580⟩,⟨⟨Z472,Z3596,Z472,Z472⟩,⟨(R u57 Z1225 57),Z4060,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u71 Z1997 71),(R Z2778 u53 53)⟩,⟨⟨(R u6 Z635 6),Z3787,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R Z1422 u84 84) u96 96),Z4151,(R (R Z1422 u84 84) u96 96),(R (R Z1422 u84 84) u96 96)⟩,(R u44 Z2242 44),Z2887⟩,⟨⟨(R u1 Z808 1),Z3917,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1553,Z2382,(R (R Z3233 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3298,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z878,Z3937,Z878,Z878⟩,Z1640,Z2422⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3473,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1093 70),Z4010,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1884,(R u123 Z2637 123)⟩,⟨⟨Z528,Z3663,Z528,Z528⟩,⟨Z1312,Z4084,Z1312,Z1312⟩,(R u57 Z2067 57),Z2803⟩,⟨⟨Z682,Z3837,Z682,Z682⟩,Z1481,(R (R Z2327 u105 105) u125 125),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3324,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z919,Z3958,Z919,Z919⟩,Z1701,Z2464⟩,⟨⟨(R u1 Z385 1),Z3519,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1127 7),Z4028,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1924 6),(R u100 Z2676 100)⟩,⟨⟨(R Z577 u108 108),Z3725,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨(R u123 Z1357 123),(R Z4123 u107 107),(R u123 Z1357 123),(R u123 Z1357 123)⟩,(R u44 Z2132 44),Z2835⟩,⟨⟨(R u71 Z723 71),Z3875,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1500,Z2345,(R (R Z3104 u108 108) u122 122)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3375,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z973,Z3974,Z973,Z973⟩,Z1760,Z2541⟩,⟨⟨Z450,Z3569,Z450,Z450⟩,⟨(R u32 Z1172 32),(R Z4046 u84 84),(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u7 Z1965 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z612,Z3762,Z612,Z612⟩,⟨(R u32 Z1388 32),Z4139,(R u32 Z1388 32),(R u32 Z1388 32)⟩,Z2185,Z2858⟩,⟨⟨Z778,Z3901,Z778,Z778⟩,(R u32 Z1536 32),Z2367,Z3198⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3422,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1051 u69 69),Z3994,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R u100 Z1846 100) u108 108),(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z484,Z3615,Z484,Z484⟩,⟨(R u57 Z1232 57),Z4066,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u71 Z2003 71),Z2783⟩,⟨⟨(R u6 Z644 6),Z3810,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1429,Z4155,Z1429,Z1429⟩,Z2278,Z2891⟩,⟨⟨(R u65 Z824 65),Z3921,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1575,Z2388,(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3307,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z894 u84 84),Z3942,(R Z894 u84 84),(R Z894 u84 84)⟩,(R u1 Z1650 1),(R Z2434 u107 107)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3495,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1100 70),Z4014,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1892,Z2648⟩,⟨⟨Z538,Z3689,Z538,Z538⟩,⟨(R (R Z1320 u89 89) u122 122),Z4088,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u57 Z2076 57),Z2811⟩,⟨⟨(R u7 Z694 7),Z3854,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1485 32),Z2331,(R u123 (R u121 Z3027 121) 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3331,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z937,Z3962,Z937,Z937⟩,(R u100 Z1721 100),(R Z2482 u108 108)⟩,⟨⟨(R u65 Z399 65),Z3545,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1144 71),(R Z4032 u84 84),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1938 70),Z2684⟩,⟨⟨Z583,Z3735,Z583,Z583⟩,⟨(R u32 Z1376 32),(R (R Z4127 u53 53) u107 107),(R u32 Z1376 32),(R u32 Z1376 32)⟩,(R (R (R Z2164 u105 105) u108 108) u122 122),Z2839⟩,⟨⟨(R u71 Z730 71),Z3879,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1514,Z2353,(R u57 Z3117 57)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3382,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1004,Z3978,Z1004,Z1004⟩,(R Z1771 u36 36),Z2554⟩,⟨⟨Z457,Z3575,Z457,Z457⟩,⟨(R u32 Z1181 32),Z4052,(R u32 Z1181 32),(R u32 Z1181 32)⟩,(R u7 Z1974 7),Z2765⟩,⟨⟨Z619,Z3773,Z619,Z619⟩,⟨(R u32 Z1392 32),Z4143,(R u32 Z1392 32),(R u32 Z1392 32)⟩,(R u44 Z2226 44),Z2863⟩,⟨⟨(R Z791 u96 96),(R Z3905 u84 84),(R Z791 u96 96),(R Z791 u96 96)⟩,(R u32 Z1540 32),Z2372,(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3437,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u6 Z1060 6),Z3998,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R u100 Z1850 100) u108 108),Z2594⟩,⟨⟨Z493,Z3623,Z493,Z493⟩,⟨Z1269,Z4070,Z1269,Z1269⟩,Z2019,Z2787⟩,⟨⟨(R u6 Z651 6),Z3818,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1452,(R Z4159 u53 53),Z1452,Z1452⟩,Z2297,Z2902⟩,⟨⟨Z847,Z3925,Z847,Z847⟩,(R Z1581 u96 96),Z2394,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3257,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z858,(R Z3930 u53 53),Z858,Z858⟩,(R u32 Z1589 32),Z2401⟩,⟨⟨(R u71 Z303 71),Z3447,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1073 6),Z4003,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1863,(R Z2615 u59 59)⟩,⟨⟨Z506,Z3635,Z506,Z506⟩,⟨(R Z1291 u58 58),Z4075,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u100 Z2043 100),Z2793⟩,⟨⟨(R u70 Z668 70),Z3826,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1462,Z4164,Z1462,Z1462⟩,Z2304,Z2909⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3316 u96 96),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z902,Z3947,Z902,Z902⟩,Z1661,(R u44 Z2440 44)⟩,⟨⟨Z368,Z3506,Z368,Z368⟩,⟨(R u7 Z1113 7),Z4021,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u6 Z1912 6),Z2656⟩,⟨⟨Z555,Z3710,Z555,Z555⟩,⟨(R Z1344 u59 59),Z4116,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z2117,Z2823⟩,⟨⟨(R u7 Z703 7),Z3862,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1491,Z2336,(R u123 (R Z3050 u107 107) 123)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3341,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z953,Z3967,Z953,Z953⟩,(R u100 Z1730 100),(R Z2487 u108 108)⟩,⟨⟨Z431,Z3557,Z431,Z431⟩,⟨(R u71 Z1153 71),(R Z4039 u84 84),(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1947 70),Z2729⟩,⟨⟨Z596,Z3749,Z596,Z596⟩,⟨(R u32 Z1381 32),Z4132,(R u32 Z1381 32),(R u32 Z1381 32)⟩,(R (R Z2169 u108 108) u122 122),Z2845⟩,⟨⟨(R u32 Z745 32),Z3884,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1528 u96 96),Z2359,Z3178⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3390,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1035,Z3983,Z1035,Z1035⟩,(R u100 Z1828 100),(R Z2566 u58 58)⟩,⟨⟨Z468,Z3591,Z468,Z468⟩,⟨(R (R Z1215 u84 84) u96 96),Z4057,(R (R Z1215 u84 84) u96 96),(R (R Z1215 u84 84) u96 96)⟩,(R u71 Z1988 71),Z2771⟩,⟨⟨(R Z630 u69 69),Z3783,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨Z1405,(R Z4148 u53 53),Z1405,Z1405⟩,(R u44 Z2235 44),(R Z2883 u64 64)⟩,⟨⟨(R u1 Z802 1),Z3910,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1549,Z2379,Z3225⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3293,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z868,Z3934,Z868,Z868⟩,(R (R u32 Z1611 32) u64 64),Z2412⟩,⟨⟨(R u71 Z311 71),Z3470,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u70 Z1086 70),Z4007,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1880,(R Z2620 u59 59)⟩,⟨⟨(R Z525 u107 107),Z3645,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R Z1295 u58 58),Z4081,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2051,Z2800⟩,⟨⟨(R u70 Z676 70),Z3830,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1478 u125 125),(R (R Z2323 u105 105) u125 125),(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3320,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z911,Z3951,Z911,Z911⟩,(R (R Z1687 u105 105) u113 113),Z2450⟩,⟨⟨(R u1 Z377 1),Z3512,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1122 7),Z4025,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1920 6),Z2665⟩,⟨⟨Z570,Z3719,Z570,Z570⟩,⟨(R Z1348 u59 59),Z4120,(R Z1348 u59 59),(R Z1348 u59 59)⟩,Z2126,(R Z2832 u53 53)⟩,⟨⟨(R u71 Z714 71),Z3868,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1496 32),Z2341,(R u123 Z3085 123)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3357,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z964,Z3971,Z964,Z964⟩,Z1744,(R u57 Z2502 57)⟩,⟨⟨Z442,Z3564,Z442,Z442⟩,⟨Z1163,(R (R Z4043 u53 53) u84 84),Z1163,Z1163⟩,Z1952,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z607,Z3757,Z607,Z607⟩,⟨Z1385,Z4136,Z1385,Z1385⟩,(R u44 Z2179 44),Z2854⟩,⟨⟨(R u32 Z758 32),Z3896,(R u32 Z758 32),(R u32 Z758 32)⟩,(R Z1533 u96 96),Z2363,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3413,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1043,Z3987,Z1043,Z1043⟩,(R u100 Z1837 100),Z2583⟩,⟨⟨Z474,Z3602,Z474,Z474⟩,⟨(R u57 Z1226 57),Z4061,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z1999 71),Z2780⟩,⟨⟨(R u6 Z638 6),Z3789,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R Z1423 u84 84) u96 96),Z4152,(R (R Z1423 u84 84) u96 96),(R (R Z1423 u84 84) u96 96)⟩,(R u44 (R Z2245 u36 36) 44),Z2888⟩,⟨⟨(R u1 Z809 1),Z3918,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1571,Z2383,(R (R Z3234 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3301,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z880,Z3938,Z880,Z880⟩,(R u1 Z1644 1),Z2424⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3488,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1095 70),Z4011,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1886,(R u123 Z2638 123)⟩,⟨⟨(R u44 Z531 44),Z3670,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R (R Z1317 u89 89) u122 122),(R Z4085 u53 53),(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u57 Z2070 57),Z2804⟩,⟨⟨Z686,Z3839,Z686,Z686⟩,(R u32 Z1482 32),(R (R Z2328 u105 105) u125 125),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3325,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z921,(R Z3959 u107 107),Z921,Z921⟩,Z1710,Z2469⟩,⟨⟨(R u1 Z386 1),Z3521,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1129 7),Z4029,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1925 6),Z2678⟩,⟨⟨(R Z578 u108 108),Z3726,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R u123 Z1366 123),(R Z4124 u107 107),(R u123 Z1366 123),(R u123 Z1366 123)⟩,Z2135,Z2836⟩,⟨⟨(R u71 Z726 71),Z3876,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1506,Z2346,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3376,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z975,Z3975,Z975,Z975⟩,Z1763,Z2542⟩,⟨⟨Z451,Z3570,Z451,Z451⟩,⟨(R u32 Z1174 32),(R Z4047 u84 84),(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R u7 Z1967 7),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z613,Z3763,Z613,Z613⟩,⟨Z1389,Z4140,Z1389,Z1389⟩,Z2188,Z2859⟩,⟨⟨(R Z786 u96 96),Z3902,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1537 32),Z2368,Z3200⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3424,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z1053 u69 69),(R Z3995 u107 107),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R (R u100 Z1847 100) u108 108),(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z486,Z3616,Z486,Z486⟩,⟨(R u57 Z1234 57),(R Z4067 u107 107),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z2004 71),Z2784⟩,⟨⟨(R u6 Z647 6),Z3811,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1440,Z4156,Z1440,Z1440⟩,Z2280,Z2896⟩,⟨⟨(R u65 Z830 65),Z3922,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1576,Z2390,(R u123 Z3242 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3312 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z895 u84 84),Z3943,(R Z895 u84 84),(R Z895 u84 84)⟩,(R u1 Z1653 1),Z2435⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3498,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1102 70),(R Z4015 u84 84),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1895,Z2649⟩,⟨⟨(R u44 Z540 44),Z3690,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨(R Z1321 u122 122),Z4089,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u57 Z2078 57),Z2812⟩,⟨⟨(R u7 Z695 7),Z3858,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1486,Z2332,(R u123 (R u121 Z3029 121) 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3333,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z945 u84 84),Z3963,(R Z945 u84 84),(R Z945 u84 84)⟩,(R u100 Z1722 100),(R Z2483 u108 108)⟩,⟨⟨(R u65 Z405 65),Z3546,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1146 71),(R Z4033 u84 84),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1940 70),(R u100 Z2685 100)⟩,⟨⟨Z584,Z3737,Z584,Z584⟩,⟨Z1377,(R Z4128 u107 107),Z1377,Z1377⟩,(R (R Z2165 u105 105) u108 108),Z2840⟩,⟨⟨(R u71 Z732 71),Z3880,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1516,Z2355,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3384,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3979,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u100 Z1773 100),Z2560⟩,⟨⟨Z459,Z3577,Z459,Z459⟩,⟨Z1186,(R Z4053 u107 107),Z1186,Z1186⟩,(R u7 Z1976 7),Z2766⟩,⟨⟨Z622,Z3775,Z622,Z622⟩,⟨(R u32 Z1393 32),Z4144,(R u32 Z1393 32),(R u32 Z1393 32)⟩,(R u44 Z2227 44),Z2866⟩,⟨⟨Z792,(R Z3906 u84 84),Z792,Z792⟩,(R u32 Z1541 32),Z2374,(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3441,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1063 6),Z3999,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R (R u100 Z1851 100) u108 108),Z2598⟩,⟨⟨Z495,Z3625,Z495,Z495⟩,⟨Z1270,Z4071,Z1270,Z1270⟩,Z2025,Z2788⟩,⟨⟨(R u6 Z653 6),Z3820,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1453,(R Z4160 u53 53),Z1453,Z1453⟩,Z2299,Z2903⟩,⟨⟨Z849,Z3926,Z849,Z849⟩,(R Z1582 u96 96),Z2395,Z3247⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3261 u125 125),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z860,Z3931,Z860,Z860⟩,(R u32 Z1598 32),Z2404⟩,⟨⟨(R u71 Z308 71),Z3465,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1074 6),Z4004,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R (R Z1875 u5 5) u53 53),(R Z2616 u59 59)⟩,⟨⟨Z512,Z3641,Z512,Z512⟩,⟨(R Z1292 u58 58),Z4076,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z2045,Z2794⟩,⟨⟨(R u70 Z670 70),Z3827,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨Z1468,Z4165,Z1468,Z1468⟩,Z2306,Z2910⟩⟩,⟨⟨⟨Z35,Z3317,Z35,Z35⟩,⟨Z903,Z3948,Z903,Z903⟩,(R u65 Z1670 65),(R u44 Z2442 44)⟩,⟨⟨(R u1 Z370 1),Z3508,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1116 7),(R Z4022 u107 107),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1914 6),Z2658⟩,⟨⟨Z564,Z3713,Z564,Z564⟩,⟨(R Z1345 u59 59),Z4117,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u44 Z2118 44),Z2824⟩,⟨⟨(R u7 Z704 7),Z3863,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u32 Z1492 32),Z2337,Z3052⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3351,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z956,Z3968,Z956,Z956⟩,(R u100 Z1731 100),(R u57 Z2490 57)⟩,⟨⟨Z433,Z3559,Z433,Z433⟩,⟨(R u71 Z1155 71),(R Z4040 u84 84),(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1949 70),Z2730⟩,⟨⟨Z599,Z3750,Z599,Z599⟩,⟨(R u32 Z1382 32),Z4133,(R u32 Z1382 32),(R u32 Z1382 32)⟩,(R u44 Z2174 44),Z2846⟩,⟨⟨(R u32 Z749 32),Z3885,(R u32 Z749 32),(R u32 Z749 32)⟩,(R Z1529 u96 96),Z2360,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3403,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1037,Z3984,Z1037,Z1037⟩,(R u100 Z1829 100),(R Z2567 u58 58)⟩,⟨⟨Z469,Z3593,Z469,Z469⟩,⟨(R u57 Z1220 57),(R Z4058 u53 53),(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u71 Z1993 71),(R Z2776 u53 53)⟩,⟨⟨(R Z631 u69 69),Z3784,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1411,Z4149,Z1411,Z1411⟩,(R u44 Z2236 44),(R Z2884 u64 64)⟩,⟨⟨(R u1 Z804 1),Z3911,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1550,Z2380,Z3231⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3295,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z870,Z3935,Z870,Z870⟩,(R (R u32 Z1612 32) u64 64),Z2416⟩,⟨⟨(R u71 Z312 71),Z3471,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u70 Z1089 70),Z4008,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1881,(R u123 Z2625 123)⟩,⟨⟨(R Z526 u107 107),Z3651,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨Z1307,Z4082,Z1307,Z1307⟩,(R u100 Z2054 100),Z2801⟩,⟨⟨(R u70 Z677 70),Z3833,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2325 u105 105) u125 125),(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3321,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z913,Z3952,Z913,Z913⟩,Z1693,(R u44 Z2453 44)⟩,⟨⟨(R u1 Z379 1),Z3515,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1124 7),Z4026,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1921 6),Z2674⟩,⟨⟨(R Z575 u108 108),Z3721,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1354,Z4121,Z1354,Z1354⟩,(R u44 Z2128 44),Z2833⟩,⟨⟨(R u71 Z720 71),Z3873,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1497 32),Z2342,(R u123 Z3087 123)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3372,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z966,Z3972,Z966,Z966⟩,Z1746,(R u57 Z2503 57)⟩,⟨⟨Z443,Z3566,Z443,Z443⟩,⟨(R u32 Z1168 32),(R Z4044 u84 84),(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1958,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z609,Z3758,Z609,Z609⟩,⟨(R u32 Z1386 32),Z4137,(R u32 Z1386 32),(R u32 Z1386 32)⟩,Z2181,Z2855⟩,⟨⟨Z761,Z3897,Z761,Z761⟩,Z1534,Z2365,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3415,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1045,Z3988,Z1045,Z1045⟩,(R u100 Z1838 100),Z2586⟩,⟨⟨Z477,Z3613,Z477,Z477⟩,⟨(R u57 Z1229 57),Z4062,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u71 Z2000 71),Z2781⟩,⟨⟨(R u6 Z641 6),Z3791,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R Z1426 u84 84) u96 96),(R Z4153 u53 53),(R (R Z1426 u84 84) u96 96),(R (R Z1426 u84 84) u96 96)⟩,(R u44 (R Z2249 u36 36) 44),Z2889⟩,⟨⟨(R u1 Z811 1),(R Z3919 u107 107),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1572,Z2385,(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3302,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z889,Z3939,Z889,Z889⟩,(R u1 Z1647 1),(R Z2430 u107 107)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3489,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1097 70),Z4012,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1889,(R Z2643 u113 113)⟩,⟨⟨Z532,Z3672,Z532,Z532⟩,⟨(R (R Z1318 u89 89) u122 122),Z4086,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u57 Z2072 57),Z2805⟩,⟨⟨(R u7 Z688 7),Z3840,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1483 32),Z2329,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3327,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z924,(R Z3960 u107 107),Z924,Z924⟩,(R Z1715 u36 36),Z2471⟩,⟨⟨Z391,Z3522,Z391,Z391⟩,⟨(R u7 Z1130 7),Z4030,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1926,(R u100 Z2679 100)⟩,⟨⟨(R Z579 u108 108),Z3727,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R Z1369 u89 89),(R Z4125 u107 107),(R Z1369 u89 89),(R Z1369 u89 89)⟩,(R Z2142 u58 58),Z2837⟩,⟨⟨(R u71 Z727 71),Z3877,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1512,Z2348,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3378,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z976,Z3976,Z976,Z976⟩,(R Z1768 u36 36),Z2548⟩,⟨⟨Z453,Z3572,Z453,Z453⟩,⟨Z1176,Z4048,Z1176,Z1176⟩,(R u7 Z1968 7),Z2753⟩,⟨⟨Z616,Z3765,Z616,Z616⟩,⟨Z1390,Z4141,Z1390,Z1390⟩,(R Z2196 u59 59),Z2860⟩,⟨⟨(R Z789 u96 96),Z3903,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1538 32),Z2369,Z3204⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3425,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R Z1054 u69 69),(R Z3996 u107 107),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u100 Z1848 100),(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z487,Z3619,Z487,Z487⟩,⟨(R u57 Z1235 57),Z4068,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z2005,Z2785⟩,⟨⟨(R u6 Z648 6),Z3816,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1450,Z4157,Z1450,Z1450⟩,Z2283,Z2897⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3923,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1578,Z2392,(R u123 Z3243 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3313 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z897 u84 84),Z3944,(R Z897 u84 84),(R Z897 u84 84)⟩,(R u1 Z1655 1),(R u44 Z2436 44)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3500,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u70 Z1103 70),Z4016,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1900 u69 69),Z2651⟩,⟨⟨(R u44 Z543 44),Z3691,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1322,(R Z4113 u107 107),Z1322,Z1322⟩,(R u57 Z2080 57),Z2813⟩,⟨⟨(R u7 Z697 7),Z3859,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1487,Z2333,(R u123 (R u121 Z3036 121) 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3335,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z947 u84 84),Z3964,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1724,(R Z2484 u108 108)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3548,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u71 Z1148 71),(R Z4034 u84 84),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1941 70),(R u100 Z2687 100)⟩,⟨⟨Z586,Z3739,Z586,Z586⟩,⟨Z1378,(R Z4129 u107 107),Z1378,Z1378⟩,(R (R (R Z2166 u105 105) u108 108) u122 122),Z2841⟩,⟨⟨Z735,Z3881,Z735,Z735⟩,Z1517,Z2356,(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3385,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1031,Z3980,Z1031,Z1031⟩,(R u100 Z1775 100),(R Z2562 u58 58)⟩,⟨⟨Z460,Z3578,Z460,Z460⟩,⟨Z1193,Z4054,Z1193,Z1193⟩,(R u7 Z1977 7),Z2767⟩,⟨⟨Z625,Z3776,Z625,Z625⟩,⟨(R u32 Z1394 32),Z4145,(R u32 Z1394 32),(R u32 Z1394 32)⟩,(R u44 Z2229 44),Z2869⟩,⟨⟨(R u1 Z795 1),Z3907,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u32 Z1543 32),Z2376,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3443,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1067 6),Z4000,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1852,Z2606⟩,⟨⟨Z496,Z3627,Z496,Z496⟩,⟨Z1274,(R Z4072 u53 53),Z1274,Z1274⟩,(R Z2033 u36 36),Z2790⟩,⟨⟨(R u70 Z661 70),Z3823,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1454,(R Z4161 u53 53),Z1454,Z1454⟩,Z2300,Z2906⟩,⟨⟨Z852,Z3927,Z852,Z852⟩,(R Z1583 u96 96),Z2396,(R u123 Z3254 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3291,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z863,Z3932,Z863,Z863⟩,(R (R u32 Z1609 32) u64 64),Z2410⟩,⟨⟨(R u71 Z309 71),Z3467,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1076 6),(R Z4005 u53 53),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R (R Z1876 u5 5) u53 53),(R Z2618 u59 59)⟩,⟨⟨(R Z522 u107 107),Z3642,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R Z1293 u58 58),Z4079,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u100 Z2048 100),Z2796⟩,⟨⟨(R u70 Z673 70),Z3828,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R (R Z1476 u89 89) u125 125),Z4166,(R (R Z1476 u89 89) u125 125),(R (R Z1476 u89 89) u125 125)⟩,Z2311,Z2911⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3318,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z905,Z3949,Z905,Z905⟩,(R u65 Z1673 65),Z2444⟩,⟨⟨(R u1 Z373 1),Z3509,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1118 7),Z4023,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1915 6),Z2660⟩,⟨⟨Z565,Z3716,Z565,Z565⟩,⟨(R Z1346 u59 59),(R Z4118 u53 53),(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u44 Z2121 44),(R Z2829 u53 53)⟩,⟨⟨(R u7 Z706 7),Z3864,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u32 Z1493 32),Z2339,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3352,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z957,(R Z3969 u53 53),Z957,Z957⟩,(R u100 Z1733 100),(R u57 Z2496 57)⟩,⟨⟨Z437,Z3560,Z437,Z437⟩,⟨(R u71 Z1156 71),(R Z4041 u84 84),(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1950 70),Z2736⟩,⟨⟨(R Z601 u5 5),Z3754,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1383,Z4134,Z1383,Z1383⟩,(R u44 Z2175 44),Z2847⟩,⟨⟨(R u32 Z751 32),Z3886,(R u32 Z751 32),(R u32 Z751 32)⟩,(R Z1530 u96 96),Z2361,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3410,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1039,Z3985,Z1039,Z1039⟩,(R u100 Z1831 100),Z2579⟩,⟨⟨Z471,Z3595,Z471,Z471⟩,⟨(R u57 Z1223 57),Z4059,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u71 Z1994 71),(R Z2777 u53 53)⟩,⟨⟨Z633,Z3786,Z633,Z633⟩,⟨Z1417,Z4150,Z1417,Z1417⟩,(R u44 Z2239 44),(R Z2885 u64 64)⟩,⟨⟨(R u1 Z806 1),Z3912,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1552,Z2381,(R (R Z3232 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3296,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z876,Z3936,Z876,Z876⟩,(R (R u32 Z1613 32) u64 64),Z2418⟩,⟨⟨(R u71 Z313 71),Z3472,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1091 70),Z4009,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1883,(R u123 Z2629 123)⟩,⟨⟨Z527,Z3661,Z527,Z527⟩,⟨Z1309,Z4083,Z1309,Z1309⟩,Z2061,Z2802⟩,⟨⟨(R u70 Z679 70),Z3835,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1480 u89 89) u125 125),(R Z2326 u125 125),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3323,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z916,Z3957,Z916,Z916⟩,Z1699,(R Z2459 u64 64)⟩,⟨⟨(R u1 Z383 1),Z3517,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1126 7),(R Z4027 u53 53),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1923 6),Z2675⟩,⟨⟨(R Z576 u108 108),Z3722,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨(R u123 Z1355 123),Z4122,(R u123 Z1355 123),(R u123 Z1355 123)⟩,(R u44 Z2130 44),Z2834⟩,⟨⟨(R u71 Z721 71),Z3874,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1499,Z2343,Z3096⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3373,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z972,Z3973,Z972,Z972⟩,Z1758,(R Z2511 u53 53)⟩,⟨⟨Z448,Z3568,Z448,Z448⟩,⟨Z1170,(R Z4045 u84 84),Z1170,Z1170⟩,(R u7 Z1962 7),(R Z2750 u125 125)⟩,⟨⟨Z610,Z3759,Z610,Z610⟩,⟨(R u32 Z1387 32),Z4138,(R u32 Z1387 32),(R u32 Z1387 32)⟩,Z2183,Z2857⟩,⟨⟨Z772,Z3900,Z772,Z772⟩,(R u32 Z1535 32),Z2366,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3417,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1048,Z3993,Z1048,Z1048⟩,(R u100 Z1841 100),(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z481,Z3614,Z481,Z481⟩,⟨(R u57 Z1231 57),Z4063,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u71 Z2002 71),Z2782⟩,⟨⟨(R u6 Z642 6),Z3792,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1428,Z4154,Z1428,Z1428⟩,Z2276,Z2890⟩,⟨⟨(R u65 Z821 65),(R Z3920 u107 107),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1573,Z2387,(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3304,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z892 u84 84),Z3941,(R Z892 u84 84),(R Z892 u84 84)⟩,(R u1 Z1649 1),(R Z2433 u107 107)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3491,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1099 70),Z4013,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1890,Z2647⟩,⟨⟨(R u44 Z534 44),Z3684,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨(R (R Z1319 u89 89) u122 122),Z4087,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u57 Z2074 57),Z2806⟩,⟨⟨(R u7 Z691 7),Z3841,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1484 32),Z2330,(R u123 (R u121 Z3026 121) 123)⟩⟩,⟨⟨⟨Z88,Z3328,Z88,Z88⟩,⟨Z935,Z3961,Z935,Z935⟩,(R u100 Z1720 100),Z2477⟩,⟨⟨(R u65 Z396 65),Z3524,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1139 71),Z4031,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u70 Z1935 70),(R u100 Z2681 100)⟩,⟨⟨Z580,Z3733,Z580,Z580⟩,⟨Z1375,(R Z4126 u107 107),Z1375,Z1375⟩,Z2161,Z2838⟩,⟨⟨(R u71 Z729 71),Z3878,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1513,Z2351,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3380,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z977,Z3977,Z977,Z977⟩,(R Z1769 u36 36),Z2551⟩,⟨⟨Z454,Z3574,Z454,Z454⟩,⟨(R u32 Z1178 32),Z4049,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u7 Z1971 7),Z2764⟩,⟨⟨Z618,Z3767,Z618,Z618⟩,⟨Z1391,(R Z4142 u53 53),Z1391,Z1391⟩,(R u44 Z2224 44),Z2862⟩,⟨⟨(R Z790 u96 96),Z3904,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u32 Z1539 32),Z2371,(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3427,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1057,Z3997,Z1057,Z1057⟩,(R (R u100 Z1849 100) u108 108),(R Z2593 u122 122)⟩,⟨⟨Z490,Z3620,Z490,Z490⟩,⟨Z1237,Z4069,Z1237,Z1237⟩,Z2011,Z2786⟩,⟨⟨(R u6 Z650 6),Z3817,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1451,(R Z4158 u53 53),Z1451,Z1451⟩,Z2289,Z2900⟩,⟨⟨Z845,Z3924,Z845,Z845⟩,Z1579,Z2393,(R u123 Z3244 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3314 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,(R Z3945 u84 84),Z898,Z898⟩,(R u1 Z1656 1),Z2437⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3501,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1105,Z4017,Z1105,Z1105⟩,(R Z1901 u69 69),Z2652⟩,⟨⟨Z548,Z3696,Z548,Z548⟩,⟨Z1336,Z4114,Z1336,Z1336⟩,(R u57 Z2081 57),Z2814⟩,⟨⟨(R u7 Z700 7),Z3860,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1488,Z2334,(R u123 (R u121 Z3038 121) 123)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3337,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z949 u84 84),Z3965,(R Z949 u84 84),(R Z949 u84 84)⟩,Z1725,Z2485⟩,⟨⟨Z421,Z3550,Z421,Z421⟩,⟨(R u71 Z1150 71),(R Z4037 u84 84),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1944 70),(R u100 Z2690 100)⟩,⟨⟨Z590,Z3743,Z590,Z590⟩,⟨Z1379,(R Z4130 u107 107),Z1379,Z1379⟩,(R (R (R Z2167 u105 105) u108 108) u122 122),Z2843⟩,⟨⟨Z739,Z3882,Z739,Z739⟩,Z1525,Z2357,Z3158⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3386,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1032,(R Z3981 u84 84),Z1032,Z1032⟩,(R u100 Z1778 100),(R Z2563 u58 58)⟩,⟨⟨Z463,Z3579,Z463,Z463⟩,⟨(R (R Z1210 u84 84) u96 96),Z4055,(R (R Z1210 u84 84) u96 96),(R (R Z1210 u84 84) u96 96)⟩,(R u7 Z1978 7),Z2768⟩,⟨⟨(R Z627 u69 69),Z3778,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1395,Z4146,Z1395,Z1395⟩,(R u44 Z2230 44),(R Z2880 u64 64)⟩,⟨⟨(R u1 Z798 1),Z3908,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u32 Z1544 32),Z2377,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3445,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1069 6),Z4001,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1853,Z2607⟩,⟨⟨Z501,Z3632,Z501,Z501⟩,⟨Z1275,Z4073,Z1275,Z1275⟩,(R Z2034 u36 36),Z2791⟩,⟨⟨(R u70 Z664 70),Z3824,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1456,Z4162,Z1456,Z1456⟩,Z2301,Z2907⟩,⟨⟨Z854,Z3928,Z854,Z854⟩,(R Z1584 u96 96),Z2398,(R u123 Z3255 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
