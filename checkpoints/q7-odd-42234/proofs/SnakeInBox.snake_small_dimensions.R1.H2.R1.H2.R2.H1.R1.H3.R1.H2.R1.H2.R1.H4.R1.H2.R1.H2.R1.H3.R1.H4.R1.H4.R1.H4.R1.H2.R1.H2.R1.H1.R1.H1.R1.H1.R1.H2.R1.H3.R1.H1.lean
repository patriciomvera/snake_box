import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2437587 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 132507057823917) (lf 548883) (lf 548883)) (node (lf 101716705222823) (lf 128653061865496) (lf 101716705222823) (lf 101716705222823)) (lf 69823216705567) (lf 123709622395033)) (node (node (lf 10256632915856673923090) (lf 508966138500743216) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 4228259887) (lf 123159932829786) (lf 4228259887) (lf 4228259887)) (lf 13356277955) (lf 8523604047)) (node (node (lf 6241624093) (lf 141304358887615) (lf 6241624093) (lf 6241624093)) (lf 12416606373) (lf 128107132035209) (lf 486445941139210276)) (node (node (lf 6644097059) (lf 3227941) (lf 6644097059) (lf 6644097059)) (lf 33539064487979) (lf 16040730831) (lf 132506789404841))) (node (node (node (lf 368669) (lf 69826572574823) (lf 368669) (lf 368669)) (node (lf 8560118009301034123400) (lf 102266795671606) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 105015911309471) (lf 121510733373595)) (node (node (lf 84122774184073) (lf 132506789224625) (lf 84122774184073) (lf 84122774184073)) (node (lf 16040452263) (lf 138553766936676) (lf 16040452263) (lf 16040452263)) (lf 125907840311491) (lf 53332690051105)) (node (node (lf 6375612447) (lf 141304358772929) (lf 6375612447) (lf 6375612447)) (lf 34638307680279) (lf 12175328519692063694914) (lf 56631493189671)) (node (node (lf 125905424130211) (lf 3178809) (lf 125905424130211) (lf 125905424130211)) (lf 105015911276699) (lf 62128917192777) (lf 495455339820105802))) (node (node (node (lf 1204243) (lf 132507192090855) (lf 1204243) (lf 1204243)) (node (lf 129205167055019) (lf 125356808634426) (lf 129205167055019) (lf 129205167055019)) (lf 292768064666533920) (lf 68725987057741)) (node (node (lf 7969822186296669536392) (lf 1728691) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 97318524526761) (lf 12027736546106405347394) (lf 141302345441441)) (node (node (lf 14966841503) (lf 3326211) (lf 14966841503) (lf 14966841503)) (lf 7010591510958326464662) (lf 7315497035) (lf 135805726941351)) (node (node (lf 56628540137507) (lf 3162443) (lf 56628540137507) (lf 56628540137507)) (lf 11658900734477227884572) (lf 1080987069898670284) (lf 1062978719843958954))) (node (node (node (lf 1220629) (lf 9372026984762366017742) (lf 1220629) (lf 1220629)) (node (lf 7315365933) (lf 1638472) (lf 7315365933) (lf 7315365933)) (lf 141300197728417) (lf 1135030266232406172)) (node (node (lf 102815008776339) (lf 140754468831452) (lf 102815008776339) (lf 102815008776339)) (lf 3959873587) (lf 3837319124235667931144) (lf 7181459523)) (node (node (lf 123705863954585) (lf 3293455) (lf 123705863954585) (lf 123705863954585)) (lf 3825541145) (lf 15906611405) (lf 62129454243881)) (node (node (lf 1035923583082487970) (lf 3244399) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 16980091037) (lf 6375923735) (lf 68727060930605)))) (node (node (node (node (lf 1597587) (lf 139104127590573) (lf 1597587) (lf 1597587)) (node (lf 128104447402121) (lf 100066832859176) (lf 128104447402121) (lf 128104447402121)) (lf 96114251527134608856825886) (lf 1794139)) (node (node (lf 100615985488019) (lf 132507192107185) (lf 100615985488019) (lf 100615985488019)) (node (lf 7449468971) (lf 131956025983066) (lf 7449468971) (lf 7449468971)) (lf 13624729795) (lf 123710025195679)) (node (node (lf 14832345243) (lf 140204310257855) (lf 14832345243) (lf 14832345243)) (lf 12013838485) (lf 8560226109437932765320) (lf 130307497681061)) (node (node (lf 11476983971) (lf 3211559) (lf 11476983971) (lf 11476983971)) (lf 2287666513556575436826) (lf 14966972615) (lf 128108474212521))) (node (node (node (lf 1417373) (lf 69826572574767) (lf 1417373) (lf 1417373)) (node (lf 58827831877675) (lf 119858981978166) (lf 58827831877675) (lf 58827831877675)) (lf 140200551833775) (lf 120410684874907)) (node (node (lf 119307817394327) (lf 9445818464107209818288) (lf 119307817394327) (lf 119307817394327)) (node (lf 35737416622125) (lf 138553901154406) (lf 35737416622125) (lf 35737416622125)) (lf 125357748953282) (lf 436900846807679008)) (node (node (lf 6375596055) (lf 141303419248833) (lf 6375596055) (lf 6375596055)) (lf 279253966913945622) (lf 120410282221763) (lf 468430992672604198)) (node (node (lf 11611218085) (lf 3195197) (lf 11611218085) (lf 11611218085)) (lf 855787295844155546) (lf 114912858317001) (lf 495454789460115498))) (node (node (node (lf 5570224147) (lf 140203907735783) (lf 5570224147) (lf 5570224147)) (node (lf 1053944579064430763) (lf 138550948364346) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 106115691421873) (lf 12839492372788972978204)) (node (node (lf 32437539397651) (lf 16577781943) (lf 32437539397651) (lf 32437539397651)) (lf 132503030849705) (lf 127007486173379) (lf 9445746397716005191840)) (node (node (lf 35736342749209) (lf 3227913) (lf 35736342749209) (lf 35736342749209)) (lf 9076653869361651826838) (lf 6241755205) (lf 9076870068535266394278)) (node (node (lf 10847144912193109418018) (lf 3178833) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 139101174472891) (lf 745555) (lf 68727060930667))) (node (node (node (lf 10537312403) (lf 9372026984762097385646) (lf 10537312403) (lf 10537312403)) (node (lf 12684992683) (lf 128656283091016) (lf 12684992683) (lf 12684992683)) (lf 7121298999747529801888) (lf 69825498701915)) (node (node (lf 837756402579759250) (lf 139104060407996) (lf 837756402579759250) (lf 837756402579759250)) (lf 3959840787) (lf 119310502125765) (lf 15369789635)) (node (node (lf 123708011454621) (lf 3277077) (lf 123708011454621) (lf 123708011454621)) (lf 12416639129) (lf 5436465223) (lf 7584161893)) (node (node (lf 1384489) (lf 3252619) (lf 1384489) (lf 1384489)) (lf 35738356244527) (lf 51682952658966) (lf 110016824868412175078228012)))) (node (node (node (node (lf 40134926082057) (lf 9298240007368015970476) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447385737) (lf 1376296) (lf 128104447385737) (lf 128104447385737)) (lf 106115691405471) (lf 423388948615217178)) (node (node (lf 100066162565266) (lf 141303419347177) (lf 100066162565266) (lf 100066162565266)) (node (lf 11879702699) (lf 126458870415456) (lf 11879702699) (lf 11879702699)) (lf 15235375299) (lf 140202699612319)) (node (node (lf 12684861589) (lf 1153061708849987774) (lf 12684861589) (lf 12684861589)) (lf 12684927125) (lf 1663051) (lf 130307497435301)) (node (node (lf 15235113123) (lf 3195179) (lf 15235113123) (lf 15235113123)) (lf 270248416591036442) (lf 1712209) (lf 1049465172316979368))) (node (node (node (lf 385055) (lf 69826438324303) (lf 385055) (lf 385055)) (node (lf 10994736874783114616866) (lf 128655075131446) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9371810785588751548574) (lf 990912328639266970)) (node (node (lf 101715094446217) (lf 811059) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737416605737) (lf 139653681234026) (lf 35737416605737) (lf 35737416605737)) (lf 4899528771) (lf 123710025212065)) (node (node (lf 10805829783) (lf 1157564758318907584) (lf 10805829783) (lf 10805829783)) (lf 105015777091751) (lf 129206509461699) (lf 131407277777095)) (node (node (lf 1026915284316102818) (lf 3350935) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 35738222026797) (lf 132505178595529) (lf 130307900334251))) (node (node (node (lf 12013707411) (lf 140203907735727) (lf 12013707411) (lf 12013707411)) (node (lf 3288703019) (lf 119859653066816) (lf 3288703019) (lf 3288703019)) (lf 106115691389089) (lf 139103053766861)) (node (node (lf 10404224882845128286226) (lf 8389492828) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 132504104607917) (lf 126457663250626) (lf 1859683)) (node (node (lf 53330676293661) (lf 3244301) (lf 53330676293661) (lf 53330676293661)) (lf 35737953558553) (lf 13758980293) (lf 9076870067985174806694)) (node (node (lf 100617059377319) (lf 3277149) (lf 100617059377319) (lf 100617059377319)) (lf 139100906021037) (lf 6107586579) (lf 59930565189709))) (node (node (node (lf 30238247673875) (lf 62129856946257) (lf 30238247673875) (lf 30238247673875)) (node (lf 15906250925) (lf 1785946) (lf 15906250925) (lf 15906250925)) (lf 9445602264933327044768) (lf 6510338079)) (node (node (lf 1286173) (lf 8523726910) (lf 1286173) (lf 1286173)) (lf 1466531) (lf 114912455614601) (lf 15504007331)) (node (node (lf 1008911880453079196) (lf 3195163) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 12953526441) (lf 6375989323) (lf 7584161865)) (node (node (lf 31339370061861) (lf 100065759117336) (lf 31339370061861) (lf 31339370061861)) (lf 35738356211743) (lf 6510288921) (lf 132507057873069)))) (node (node (node (node (lf 110512261243017) (lf 62129856929895) (lf 110512261243017) (lf 110512261243017)) (node (lf 6789194545579406164104) (lf 128654135607336) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200686117047) (lf 122610379350219)) (node (node (lf 3246879172297385738248) (lf 141303419347121) (lf 3246879172297385738248) (lf 3246879172297385738248)) (node (lf 11745452199) (lf 139653010145376) (lf 11745452199) (lf 11745452199)) (lf 55530505183301) (lf 1144037465621381278)) (node (node (lf 1302559) (lf 141304359002337) (lf 1302559) (lf 1302559)) (lf 103366039732372) (lf 58829979607107) (lf 1062975421309026468)) (node (node (lf 55528357437477) (lf 3211569) (lf 55528357437477) (lf 55528357437477)) (lf 105016045559963) (lf 62128917192783) (lf 61030211084363))) (node (node (node (lf 1433759) (lf 110620845065368920025317422) (lf 1433759) (lf 1433759)) (node (lf 129204227498147) (lf 105565599039546) (lf 129204227498147) (lf 129204227498147)) (lf 1581121) (lf 68725987057755)) (node (node (lf 119309428072601) (lf 2023635) (lf 119309428072601) (lf 119309428072601)) (lf 11215908654132681343016) (lf 6912811079) (lf 141302345490593)) (node (node (lf 12819095707) (lf 3195139) (lf 12819095707) (lf 12819095707)) (lf 105015642841239) (lf 1053955576194228418) (lf 128108608413863)) (node (node (lf 30239724216359) (lf 3293509) (lf 30239724216359) (lf 30239724216359)) (lf 68723570860061) (lf 132506252353741) (lf 129207851638955))) (node (node (node (lf 14161207443) (lf 140203773485263) (lf 14161207443) (lf 14161207443)) (node (lf 3288703013) (lf 128655746220096) (lf 3288703013) (lf 3288703013)) (lf 141300197744801) (lf 1135030266232520908)) (node (node (lf 120407194837147) (lf 141304224653533) (lf 120407194837147) (lf 120407194837147)) (lf 1080969475564880044) (lf 44535120453641) (lf 6778806307)) (node (node (lf 10625756967207516225564) (lf 3162383) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 3825655833) (lf 14832771277) (lf 57731273498697)) (node (node (lf 127005338427555) (lf 3309933) (lf 127005338427555) (lf 127005338427555)) (lf 16980123837) (lf 6376071239) (lf 68727060930661))) (node (node (node (lf 3691192343) (lf 508967238281003088) (lf 3691192343) (lf 3691192343)) (node (lf 8707709976289488486564) (lf 1917034) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5033730115) (lf 8523604059)) (node (node (lf 4093911069) (lf 141304358953199) (lf 4093911069) (lf 4093911069)) (lf 12282388627) (lf 128107132035269) (lf 1876069)) (node (node (lf 2885984291) (lf 3277089) (lf 2885984291) (lf 2885984291)) (lf 864792845495894168) (lf 7449862223) (lf 132506789404901)) (node (node (lf 3837174995301750308872) (lf 1245208) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 34638576148527) (lf 6510288969) (lf 139104127639757))))) (node (node (node (node (node (lf 548899) (lf 139104396091597) (lf 548899) (lf 548899)) (node (lf 97318121824393) (lf 131951596797976) (lf 97318121824393) (lf 97318121824393)) (lf 69823216672815) (lf 15034163400)) (node (node (lf 87421443301523) (lf 132507192107241) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449485359) (lf 125358956118106) (lf 7449485359) (lf 7449485359)) (lf 13624713411) (lf 8523603999)) (node (node (lf 10805813403) (lf 141304358756543) (lf 10805813403) (lf 10805813403)) (lf 12416606357) (lf 128107668906121) (lf 130307766132963)) (node (node (lf 11208532131) (lf 3309861) (lf 11208532131) (lf 11208532131)) (lf 33539064487963) (lf 13893198023) (lf 128108608430249))) (node (node (node (lf 630813) (lf 62129856897103) (lf 630813) (lf 630813)) (node (lf 8560118009301034107016) (lf 105565330604086) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 140200551866551) (lf 122610245066955)) (node (node (lf 101715094462613) (lf 9445818464107210014928) (lf 101715094462613) (lf 101715094462613)) (node (lf 16040583343) (lf 139653278580836) (lf 16040583343) (lf 16040583343)) (lf 125907840344261) (lf 436900847076180048)) (node (node (lf 2080595991) (lf 141304224686305) (lf 2080595991) (lf 2080595991)) (lf 30239992635415) (lf 113813212455107) (lf 61029808136231)) (node (node (lf 11611185315) (lf 3211577) (lf 11611185315) (lf 11611185315)) (lf 105015911211163) (lf 12396644407632502292552) (lf 495455339820105770))) (node (node (node (lf 1543675923) (lf 140203907735787) (lf 1543675923) (lf 1543675923)) (node (lf 129205167022243) (lf 126456320278586) (lf 129205167022243) (lf 129205167022243)) (lf 292768064398032928) (lf 68725987057693)) (node (node (lf 7969822190145161576584) (lf 135255098540210) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106114751783085) (lf 113812943986883) (lf 141302345375905)) (node (node (lf 8191210140627843104918) (lf 3350935) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9076653869361651925158) (lf 5436448837) (lf 131407143297191)) (node (node (lf 56628540203047) (lf 3195211) (lf 56628540203047) (lf 56628540203047)) (lf 12953559227) (lf 1080987069898670280) (lf 1071985919098699946))) (node (node (node (lf 151734483853330) (lf 9372026984762366017710) (lf 151734483853330) (lf 151734483853330)) (node (lf 3984766962290204688420) (lf 123158724870216) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 141300197695665) (lf 1826911)) (node (node (lf 120407194820755) (lf 140754468831420) (lf 120407194820755) (lf 120407194820755)) (lf 3691405347) (lf 3837319128084159971336) (lf 7181459491)) (node (node (lf 123708011454623) (lf 3326223) (lf 123708011454623) (lf 123708011454623)) (lf 11511056563710617518104) (lf 8707854109071898132676) (lf 7047274569)) (node (node (lf 1035927981128999074) (lf 3285391) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 9298023808194401632412) (lf 51682952757318) (lf 68726792429645)))) (node (node (node (node (lf 1597603) (lf 9298240007368016167116) (lf 1597603) (lf 1597603)) (node (lf 97318121808009) (lf 102265856147496) (lf 97318121808009) (lf 97318121808009)) (lf 96114251522628260181950494) (lf 51133398278219)) (node (node (lf 86871620378770) (lf 141303419363561) (lf 86871620378770) (lf 86871620378770)) (node (lf 4228243495) (lf 138553095848026) (lf 4228243495) (lf 4228243495)) (lf 14161600707) (lf 140202833862863)) (node (node (lf 10805813397) (lf 140203773386943) (lf 10805813397) (lf 10805813397)) (lf 12685090981) (lf 8560262138234951729288) (lf 130307766132933)) (node (node (lf 12013854883) (lf 3227943) (lf 12013854883) (lf 12013854883)) (lf 279256166205636650) (lf 16040714439) (lf 132506789159081))) (node (node (node (lf 1679517) (lf 69826438324327) (lf 1679517) (lf 1679517)) (node (lf 58827831894059) (lf 123157516910646) (lf 58827831894059) (lf 58827831894059)) (lf 140200551833759) (lf 999920078253867210)) (node (node (lf 88520954912905) (lf 9445818464106941382832) (lf 88520954912905) (lf 88520954912905)) (node (lf 35737416622121) (lf 139653412798566) (lf 35737416622121) (lf 35737416622121)) (lf 125358017388738) (lf 436899747296051232)) (node (node (lf 6375858207) (lf 1157564759124345056) (lf 6375858207) (lf 6375858207)) (lf 252231819058266134) (lf 129206375243971) (lf 495453140528185382)) (node (node (lf 125905692598437) (lf 3277117) (lf 125905692598437) (lf 125905692598437)) (lf 846779546229620890) (lf 123709085573325) (lf 131407546245323))) (node (node (node (lf 3025491222364862709779) (lf 132507192058063) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 1053944578930204834) (lf 139650460008506) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 106115691421857) (lf 123709890977997)) (node (node (lf 50031738724379) (lf 139654554501302) (lf 50031738724379) (lf 50031738724379)) (lf 132504104607919) (lf 113263121064130) (lf 9445746397716005126304)) (node (node (lf 53328528793625) (lf 3326217) (lf 53328528793625) (lf 53328528793625)) (lf 9076653868811560468630) (lf 7315628109) (lf 8781695141208057757862)) (node (node (lf 96218610196643) (lf 3211601) (lf 96218610196643) (lf 96218610196643)) (lf 12685107373) (lf 680003) (lf 62129722712141))) (node (node (node (lf 10537345173) (lf 9372022478413690945710) (lf 10537345173) (lf 10537345173)) (node (lf 15906218155) (lf 131954818023496) (lf 15906218155) (lf 15906218155)) (lf 9445602264933595545776) (lf 53332690034719)) (node (node (lf 981871590655615122) (lf 2089087) (lf 981871590655615122) (lf 981871590655615122)) (lf 11289668611578869858322) (lf 128106595147973) (lf 15369789603)) (node (node (lf 123708011454617) (lf 3227927) (lf 123708011454617) (lf 123708011454617)) (lf 106115288719529) (lf 6376005711) (lf 62129454227497)) (node (node (lf 26940786663461) (lf 3187075) (lf 26940786663461) (lf 26940786663461)) (lf 35738356244511) (lf 1777753) (lf 132507057873125)))) (node (node (node (node (lf 145138219417609) (lf 9298226494919463764140) (lf 145138219417609) (lf 145138219417609)) (node (lf 128105521225897) (lf 123156577386536) (lf 128105521225897) (lf 128105521225897)) (lf 140200686117051) (lf 414381199000682522)) (node (node (lf 1253401) (lf 132507057856721) (lf 1253401) (lf 1253401)) (node (lf 11879702695) (lf 128657893703776) (lf 11879702695) (lf 11879702695)) (lf 8338874188302428700867) (lf 1144037465621479630)) (node (node (lf 14832345237) (lf 1153061708313116862) (lf 14832345237) (lf 14832345237)) (lf 103366442500260) (lf 58829979623499) (lf 1062977070778040516)) (node (node (lf 8338730055520019054755) (lf 3260715) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 279255615845777434) (lf 53331750412365) (lf 1080992019110232232))) (node (node (node (lf 647199) (lf 69826438324271) (lf 647199) (lf 647199)) (node (lf 102816082665643) (lf 131953610063926) (lf 102816082665643) (lf 102816082665643)) (lf 9371810785588751483038) (lf 999919527894007962)) (node (node (lf 119307280490633) (lf 679987) (lf 119307280490633) (lf 119307280490633)) (node (lf 62125695672361) (lf 138554572243056) (lf 62125695672361) (lf 62125695672361)) (lf 56629748359235) (lf 141302345490649)) (node (node (lf 12819112095) (lf 1157563658807279808) (lf 12819112095) (lf 12819112095)) (lf 105015777091735) (lf 129207314800843) (lf 131407277777063)) (node (node (lf 1368103) (lf 3178821) (lf 1368103) (lf 1368103)) (lf 35738222026781) (lf 132506252353743) (lf 130307900137643))) (node (node (node (lf 14161191059) (lf 140203773485287) (lf 14161191059) (lf 14161191059)) (node (lf 3020251173) (lf 123158187999296) (lf 3020251173) (lf 3020251173)) (lf 141300197744825) (lf 139103053766813)) (node (node (lf 10404368998033204142098) (lf 8389492796) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 132504104607913) (lf 1646665) (lf 6913040483)) (node (node (lf 53330676293657) (lf 3260685) (lf 53330676293657) (lf 53330676293657)) (lf 4362543159) (lf 14832738507) (lf 1908841)) (node (node (lf 127005338443943) (lf 3342685) (lf 127005338443943) (lf 127005338443943)) (lf 139100906021021) (lf 14698569923) (lf 59930565189677))) (node (node (node (lf 1677910035) (lf 62129856946225) (lf 1677910035) (lf 1677910035)) (node (lf 12684992677) (lf 1835104) (lf 12684992677) (lf 12684992677)) (lf 9445602263833815416992) (lf 69825498701903)) (node (node (lf 2214830107) (lf 8523595838) (lf 2214830107) (lf 2214830107)) (lf 1466515) (lf 128107668906183) (lf 15772442819)) (node (node (lf 1008911880453079192) (lf 3277083) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 12953526425) (lf 7449731147) (lf 7584161833)) (node (node (lf 3837174995301750325284) (lf 102264782405656) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 69823350956087) (lf 729161) (lf 139104127639781)))) (node (node (node (node (lf 11275534473) (lf 69826572574827) (lf 11275534473) (lf 11275534473)) (node (lf 8560118009301034123428) (lf 131952670539816) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 140200686117039) (lf 122610379350171)) (node (node (lf 3246879176145877778440) (lf 132507057660081) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 12819226795) (lf 126459138850916) (lf 12819226795) (lf 12819226795)) (lf 1459208065542299714) (lf 1144036915530023070)) (node (node (lf 2214846491) (lf 141304359002305) (lf 2214846491) (lf 2214846491)) (lf 103366442385556) (lf 12175256455500821782594) (lf 1062977070777794724)) (node (node (lf 1315075283132653602) (lf 3244337) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 103916399648923) (lf 53331750395977) (lf 61030211084331))) (node (node (node (lf 1695903) (lf 110621361578709332567638062) (lf 1695903) (lf 1695903)) (node (lf 129205167038635) (lf 109963645616186) (lf 129205167038635) (lf 129205167038635)) (lf 35738356260913) (lf 53332555816989)) (node (node (lf 6789122479188201341064) (lf 2023603) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11216124826914795126824) (lf 5302181955) (lf 141302345474257)) (node (node (lf 14966579355) (lf 3219847) (lf 14966579355) (lf 14966579355)) (lf 105015642742935) (lf 1679437) (lf 131407143526599)) (node (node (lf 56628003282983) (lf 3342661) (lf 56628003282983) (lf 56628003282983)) (lf 68723839311917) (lf 132506252353737) (lf 1071986469458690250))) (node (node (node (lf 12013756563) (lf 140203773485231) (lf 12013756563) (lf 12013756563)) (node (lf 4094042157) (lf 131954281152576) (lf 4094042157) (lf 4094042157)) (lf 141300197728441) (lf 1008927827197264028)) (node (node (lf 102814874558611) (lf 141304224653501) (lf 102814874558611) (lf 102814874558611)) (lf 1080969475564880040) (lf 44535120437257) (lf 7181492323)) (node (node (lf 106113677910173) (lf 3211535) (lf 106113677910173) (lf 106113677910173)) (lf 35737953443865) (lf 15906513101) (lf 57731273498665)) (node (node (lf 127005875298467) (lf 3342701) (lf 127005875298467) (lf 127005875298467)) (lf 139101174472877) (lf 6376022087) (lf 62129722662989))) (node (node (node (lf 2080563219) (lf 508967238281003056) (lf 2080563219) (lf 2080563219)) (node (lf 1433647) (lf 1966192) (lf 1433647) (lf 1433647)) (lf 5570601027) (lf 6376087583)) (node (node (lf 6241394717) (lf 141304358953183) (lf 6241394717) (lf 6241394717)) (lf 12550824099) (lf 128107668906181) (lf 486445941139456068)) (node (node (lf 3422855203) (lf 3293473) (lf 3422855203) (lf 3422855203)) (lf 1531963) (lf 14027448523) (lf 128108608659657)) (node (node (lf 97318121824421) (lf 123155503644696) (lf 97318121824421) (lf 97318121824421)) (lf 34638576148511) (lf 53332287234073) (lf 139104127639725))))) (node (node (node (node (node (lf 141841429446674) (lf 139104396091565) (lf 141841429446674) (lf 141841429446674)) (node (lf 128104984289447) (lf 138548666662936) (lf 128104984289447) (lf 128104984289447)) (lf 69823216672799) (lf 15034163352)) (node (node (lf 100615582834835) (lf 141303419363565) (lf 100615582834835) (lf 100615582834835)) (node (lf 3154468903) (lf 126458467762266) (lf 3154468903) (lf 3154468903)) (lf 14161584323) (lf 123710025195727)) (node (node (lf 10537361557) (lf 140204310388959) (lf 10537361557) (lf 10537361557)) (lf 12685041829) (lf 8560262142083443769540) (lf 128108474425541)) (node (node (lf 11476967587) (lf 3326245) (lf 11476967587) (lf 11476967587)) (lf 34638576115755) (lf 14966972619) (lf 132506789388489))) (node (node (node (lf 630829) (lf 62129856897071) (lf 630829) (lf 630829)) (node (lf 1400875) (lf 109963377180726) (lf 1400875) (lf 1400875)) (lf 140200551866543) (lf 122610245066907)) (node (node (lf 119307280507029) (lf 9445818464107210014896) (lf 119307280507029) (lf 119307280507029)) (node (lf 8781505959783715651750) (lf 128658296356966) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 112163609419970) (lf 436900847076180000)) (node (node (lf 4228112411) (lf 141304224686273) (lf 4228112411) (lf 4228112411)) (lf 34638307581975) (lf 120410416455883) (lf 495453140528414790)) (node (node (lf 125905692565667) (lf 3309881) (lf 125905692565667) (lf 125905692565667)) (lf 855787295844221098) (lf 12396716465226540220488) (lf 495455339819909162))) (node (node (node (lf 1812127763) (lf 132507192090831) (lf 1812127763) (lf 1812127763)) (node (lf 837765199746654370) (lf 128655343566906) (lf 837765199746654370) (lf 837765199746654370)) (lf 292766964886405152) (lf 12839366271999406604316)) (node (node (lf 7969822190145161560200) (lf 17114783975) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 132503030849709) (lf 127007083520195) (lf 9445746397716005191888)) (node (node (lf 1318945) (lf 3178761) (lf 1318945) (lf 1318945)) (lf 9076653869361651925142) (lf 6241787981) (lf 135805189808295)) (node (node (lf 10846928735012546469922) (lf 3244363) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 106115557187757) (lf 1080987069898653896) (lf 1941613))) (node (node (node (lf 86321931657363) (lf 8855513644349823500462) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879686315) (lf 125357748158536) (lf 11879686315) (lf 11879686315)) (lf 141300197695649) (lf 6510338139)) (node (node (lf 120409073901723) (lf 140754468700348) (lf 120409073901723) (lf 120409073901723)) (lf 3691405331) (lf 3837319128084159954952) (lf 15504023779)) (node (node (lf 106113677893785) (lf 3195157) (lf 106113677893785) (lf 106113677893785)) (lf 12953526455) (lf 1695823) (lf 7047274537)) (node (node (lf 1035927981531660455) (lf 3309935) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 1564735) (lf 51682952757270) (lf 68726792429613)))) (node (node (node (node (lf 13020446866) (lf 9298240007368016167084) (lf 13020446866) (lf 13020446866)) (node (lf 128104984289445) (lf 105564391079976) (lf 128104984289445) (lf 128104984289445)) (lf 106115691405495) (lf 423388948615282762)) (node (node (lf 100065759912082) (lf 132507192074449) (lf 100065759912082) (lf 100065759912082)) (node (lf 7449468967) (lf 139652607492186) (lf 7449468967) (lf 7449468967)) (lf 15235342531) (lf 140202833862815)) (node (node (lf 12684894365) (lf 1153061708850118878) (lf 12684894365) (lf 12684894365)) (lf 12685090965) (lf 8560262142083443769480) (lf 130307766132901)) (node (node (lf 15235080355) (lf 3309863) (lf 15235080355) (lf 15235080355)) (lf 279256166205636634) (lf 16040845519) (lf 1080992019110461640))) (node (node (node (lf 1679533) (lf 61030076833871) (lf 1679533) (lf 1679533)) (node (lf 58827831861283) (lf 125356540198966) (lf 58827831861283) (lf 58827831861283)) (lf 7084410014100092207262) (lf 999920078253867162)) (node (node (lf 101715631349909) (lf 9445818463007429755056) (lf 101715631349909) (lf 101715631349909)) (node (lf 62125695688745) (lf 131957099724906) (lf 62125695688745) (lf 62125695688745)) (lf 125358017413317) (lf 123710025212113)) (node (node (lf 3468267126628559306774) (lf 1157564759124345024) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 279253966913847318) (lf 129207314784459) (lf 128108608643239)) (node (node (lf 15369314469) (lf 3277119) (lf 15369314469) (lf 15369314469)) (lf 855786745484361882) (lf 132505178595533) (lf 131407546245291))) (node (node (node (lf 10134659219) (lf 132507192058031) (lf 10134659219) (lf 10134659219)) (node (lf 1053944579064422562) (lf 109964048269376) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 141300197744829) (lf 139103322218715)) (node (node (lf 50031738740763) (lf 2072701) (lf 50031738740763) (lf 50031738740763)) (lf 106114751766697) (lf 126457260597442) (lf 9445746397715736690848)) (node (node (lf 53330676293663) (lf 3178765) (lf 53330676293663) (lf 53330676293663)) (lf 1515577) (lf 3984911095072614334532) (lf 9076843046387410583718)) (node (node (lf 100616656707747) (lf 3342673) (lf 100616656707747) (lf 100616656707747)) (lf 12685107357) (lf 679955) (lf 62129722712109))) (node (node (node (lf 85772108734610) (lf 1974385) (lf 85772108734610) (lf 85772108734610)) (node (lf 11879686309) (lf 138551887888456) (lf 11879686309) (lf 11879686309)) (lf 9445602264933595545760) (lf 6510338127)) (node (node (lf 981886983818403986) (lf 69826438225983) (lf 981886983818403986) (lf 981886983818403986)) (lf 1499315) (lf 119311039013063) (lf 15772475619)) (node (node (lf 864779649745649816) (lf 3277079) (lf 864779649745649816) (lf 864779649745649816)) (lf 106115288719513) (lf 7449747535) (lf 7047258185)) (node (node (lf 31338833174565) (lf 3219847) (lf 31338833174565) (lf 31338833174565)) (lf 69823350956091) (lf 6510288969) (lf 139104396091627)))) (node (node (node (node (lf 145140366901257) (lf 9298240007367613317292) (lf 145140366901257) (lf 145140366901257)) (node (lf 128104984289417) (lf 125355600674856) (lf 128104984289417) (lf 128104984289417)) (lf 106115691372719) (lf 423388398255423514)) (node (node (lf 18143619768329) (lf 132507057856689) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819243183) (lf 131956428636256) (lf 12819243183) (lf 12819243183)) (lf 1613893) (lf 1008928926708908190)) (node (node (lf 14832607389) (lf 1148553160883421374) (lf 14832607389) (lf 14832607389)) (lf 103366442500244) (lf 50033081278531) (lf 1062977070778040484)) (node (node (lf 1351717) (lf 3309867) (lf 1351717) (lf 1351717)) (lf 105016045559987) (lf 53331750412361) (lf 1080992018976014504))) (node (node (node (lf 647215) (lf 69826438291535) (lf 647215) (lf 647215)) (node (lf 129204361732267) (lf 138550679928886) (lf 129204361732267) (lf 129204361732267)) (lf 9371810785588483047582) (lf 1810525)) (node (node (lf 119309428007061) (lf 6577340466) (lf 119309428007061) (lf 119309428007061)) (node (lf 62126769446957) (lf 139654083887216) (lf 62126769446957) (lf 62126769446957)) (lf 5302198343) (lf 123710025179297)) (node (node (lf 14966595743) (lf 3162371) (lf 14966595743) (lf 14966595743)) (lf 135802505339063) (lf 129207314768067) (lf 135805324288199)) (node (node (lf 30239321546787) (lf 3195205) (lf 30239321546787) (lf 30239321546787)) (lf 68723839311931) (lf 123709085556937) (lf 131407411962059))) (node (node (node (lf 10403111059) (lf 131407411994831) (lf 10403111059) (lf 10403111059)) (node (lf 4094009387) (lf 125357211287616) (lf 4094009387) (lf 4094009387)) (lf 106115691323553) (lf 139103322218701)) (node (node (lf 87421711769747) (lf 8389361724) (lf 87421711769747) (lf 87421711769747)) (lf 864788446912544936) (lf 44535120453701) (lf 7181475939)) (node (node (lf 10625612834976808796184) (lf 3293453) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 31339772715033) (lf 15906480331) (lf 62129454243941)) (node (node (lf 127005875314855) (lf 3318163) (lf 127005875314855) (lf 127005875314855)) (lf 12953559213) (lf 14698569875) (lf 68726792478797))) (node (node (node (lf 30238650343447) (lf 62129856716849) (lf 30238650343447) (lf 30238650343447)) (node (lf 15906218149) (lf 1867876) (lf 15906218149) (lf 15906218149)) (lf 1597507) (lf 69825498701855)) (node (node (lf 4093878299) (lf 69826371108926) (lf 4093878299) (lf 4093878299)) (lf 12550856883) (lf 128106595147913) (lf 15772442787)) (node (node (lf 1335331) (lf 3178785) (lf 1335331) (lf 1335331)) (lf 12416524441) (lf 6375989319) (lf 62129453998121)) (node (node (lf 3837174991453258285064) (lf 105563317338136) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 69823350956079) (lf 5973286937) (lf 130307900350669)))) (node (node (node (node (lf 13423018121) (lf 62129856929871) (lf 13423018121) (lf 13423018121)) (node (lf 8560081976655523119240) (lf 138549740404776) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 140200686117023) (lf 121510733439179)) (node (node (lf 3246879176145877762056) (lf 141303419314385) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 16040452267) (lf 128658162139236) (lf 16040452267) (lf 16040452267)) (lf 112713432342723) (lf 1843297)) (node (node (lf 2214846487) (lf 141304358904033) (lf 2214846487) (lf 2214846487)) (lf 1499191) (lf 12175328513094859710530) (lf 1892455)) (node (node (lf 95119098552483) (lf 3309873) (lf 95119098552483) (lf 95119098552483)) (lf 103916399583387) (lf 62127843418185) (lf 59930565173323))) (node (node (node (lf 1695919) (lf 110621361578709332299202606) (lf 1695919) (lf 1695919)) (node (lf 102816082649251) (lf 1523770) (lf 102816082649251) (lf 102816082649251)) (lf 35738356228129) (lf 68725718605901)) (node (node (lf 7969714099905612644488) (lf 1859795) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11216124835161333678124) (lf 6912794691) (lf 123709890896033)) (node (node (lf 12819095703) (lf 3227907) (lf 12819095703) (lf 12819095703)) (lf 135802505322647) (lf 5167996997) (lf 131407143526567)) (node (node (lf 56628540153895) (lf 3162439) (lf 56628540153895) (lf 56628540153895)) (lf 68723839311901) (lf 1008921229322191048) (lf 1071986469458690218))) (node (node (node (lf 14161240211) (lf 140203773452495) (lf 14161240211) (lf 14161240211)) (node (lf 7315267629) (lf 138551351017536) (lf 7315267629) (lf 7315267629)) (lf 106115557105825) (lf 1135030266232520860)) (node (node (lf 120407060603027) (lf 141304224522429) (lf 120407060603027) (lf 120407060603027)) (lf 1080969475564863656) (lf 48933703852041) (lf 6913024067)) (node (node (lf 123705863954589) (lf 3244303) (lf 123705863954589) (lf 123705863954589)) (lf 4362543145) (lf 14832738501) (lf 7584161895)) (node (node (lf 127005875364007) (lf 3162479) (lf 127005875364007) (lf 127005875364007)) (lf 139101174472861) (lf 6376022039) (lf 62129722662957))) (node (node (node (lf 3691175955) (lf 508967238280806448) (lf 3691175955) (lf 3691175955)) (node (lf 3288719403) (lf 2064508) (lf 3288719403) (lf 3288719403)) (lf 5033746499) (lf 69825364451407)) (node (node (lf 4093878293) (lf 141304358953151) (lf 4093878293) (lf 4093878293)) (lf 12550824083) (lf 128106595131529) (lf 486445941139456036)) (node (node (lf 2886000675) (lf 3178789) (lf 2886000675) (lf 2886000675)) (lf 34638710399027) (lf 14027448519) (lf 128108608659625)) (node (node (lf 92919941079177) (lf 125354526933016) (lf 92919941079177) (lf 92919941079177)) (lf 69823216705591) (lf 6510288921) (lf 139104396091621))))) (node (node (node (node (node (lf 1335443) (lf 139104127590605) (lf 1335443) (lf 1335443)) (node (lf 128105521160359) (lf 139648178307096) (lf 128105521160359) (lf 128105521160359)) (lf 96111964126363120197550110) (lf 14564262040)) (node (node (lf 100615985504407) (lf 132507192107217) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228243499) (lf 128657491050586) (lf 4228243499) (lf 4228243499)) (lf 15235326147) (lf 140202833862875)) (node (node (lf 12684861595) (lf 140204310388927) (lf 12684861595) (lf 12684861595)) (lf 12685041813) (lf 7969930299079227113608) (lf 128108474425509)) (node (node (lf 15235063971) (lf 3162407) (lf 15235063971) (lf 15235063971)) (lf 32439015923739) (lf 16040714443) (lf 132506789388457))) (node (node (node (lf 147339658756124) (lf 69826572574799) (lf 147339658756124) (lf 147339658756124)) (node (lf 58827026571307) (lf 1490998) (lf 58827026571307) (lf 58827026571307)) (lf 140200551866527) (lf 122610245001371)) (node (node (lf 88520954929289) (lf 8892402629997261095088) (lf 88520954929289) (lf 88520954929289)) (node (lf 1450033) (lf 131956831289446) (lf 1450033) (lf 1450033)) (lf 1026932878649893058) (lf 436900847076114464)) (node (node (lf 4228112407) (lf 141304224555201) (lf 4228112407) (lf 4228112407)) (lf 279253966913945638) (lf 129206509478091) (lf 495453140528414758)) (node (node (lf 15369281699) (lf 3178813) (lf 15369281699) (lf 15369281699)) (lf 855787295844221082) (lf 12396716473473078771788) (lf 486447590205374506))) (node (node (node (lf 3422740499) (lf 132507192090799) (lf 3422740499) (lf 3422740499)) (node (lf 1053937981860438178) (lf 131953878499386) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 106115691421881) (lf 12839492374438441861148)) (node (node (lf 1269787) (lf 17114783927) (lf 1269787) (lf 1269787)) (lf 106114751783081) (lf 127007486189767) (lf 8302034753247350751392)) (node (node (lf 35736342749213) (lf 3211529) (lf 35736342749213) (lf 35736342749213)) (lf 9076626847213796245654) (lf 7315529805) (lf 9076870068535266394310)) (node (node (lf 10847144907794660253730) (lf 3342667) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 106115557187741) (lf 1728595) (lf 62129722712165))) (node (node (node (lf 10268876947) (lf 9372026984762365821102) (lf 10268876947) (lf 10268876947)) (node (lf 11611234469) (lf 126457259802696) (lf 11611234469) (lf 11611234469)) (lf 141300197630113) (lf 53332690034767)) (node (node (lf 120409073868947) (lf 1153060608667254972) (lf 120409073868947) (lf 120409073868947)) (lf 3959840803) (lf 114912455614661) (lf 15772459235)) (node (node (lf 123705863938201) (lf 3227925) (lf 123705863938201) (lf 123705863938201)) (lf 12416639145) (lf 5436465227) (lf 57731273269289)) (node (node (lf 1035927981531652258) (lf 3342703) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 35738356244535) (lf 48384015122454) (lf 110016382146554406048989228)))) (node (node (node (node (lf 1122313) (lf 8855504637150434525356) (lf 1122313) (lf 1122313)) (node (lf 128105521160357) (lf 109962437656616) (lf 128105521160357) (lf 128105521160357)) (lf 106115691405487) (lf 423388948615282714)) (node (node (lf 100066162573463) (lf 132507192074417) (lf 100066162573463) (lf 100066162573463)) (node (lf 7449600047) (lf 125359358771296) (lf 7449600047) (lf 7449600047)) (lf 14161633475) (lf 140202699612367)) (node (node (lf 14832378013) (lf 1153061708850118846) (lf 14832378013) (lf 14832378013)) (lf 12416491669) (lf 8560262142083443753096) (lf 128108474179749)) (node (node (lf 12013887651) (lf 3162411) (lf 12013887651) (lf 12013887651)) (lf 279256166205571098) (lf 8781650092566125297862) (lf 1080992019110461608))) (node (node (node (lf 13691617436) (lf 61030076833839) (lf 13691617436) (lf 13691617436)) (node (lf 10994520702001000833058) (lf 126456051843126) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9371810785588751548590) (lf 999920078253801626)) (node (node (lf 119307817394325) (lf 811091) (lf 119307817394325) (lf 119307817394325)) (node (lf 62126769446959) (lf 138554169589866) (lf 62126769446959) (lf 62126769446959)) (lf 1630279) (lf 141302345490653)) (node (node (lf 10805829787) (lf 1157564759124213952) (lf 10805829787) (lf 10805829787)) (lf 279253416822489110) (lf 120410416439491) (lf 135805726957799)) (node (node (lf 15369347237) (lf 3309887) (lf 15369347237) (lf 15369347237)) (lf 1548349) (lf 123709085573321) (lf 130307900334283))) (node (node (node (lf 10403094675) (lf 140203907735759) (lf 10403094675) (lf 10403094675)) (node (lf 1417261) (lf 1572928) (lf 1417261) (lf 1417261)) (lf 106115691389105) (lf 123709890977949)) (node (node (lf 50031738707987) (lf 68726792364093) (lf 50031738707987) (lf 50031738707987)) (lf 132503030833321) (lf 126457663258823) (lf 9445746396616225063072)) (node (node (lf 53328528777241) (lf 3195149) (lf 53328528777241) (lf 53328528777241)) (lf 35737953558569) (lf 14027432139) (lf 9076870068535266164902)) (node (node (lf 127004935774371) (lf 3195229) (lf 127004935774371) (lf 127004935774371)) (lf 16980091067) (lf 6107586627) (lf 68726792478821))) (node (node (node (lf 1237015) (lf 62129856946281) (lf 1237015) (lf 1237015)) (node (lf 12685025453) (lf 139651399532616) (lf 12685025453) (lf 12685025453)) (lf 9445602264933595480224) (lf 8523620447)) (node (node (lf 981886983952621714) (lf 8523726942) (lf 981886983952621714) (lf 981886983952621714)) (lf 1532083) (lf 128107132035271) (lf 15504007363)) (node (node (lf 1008894837821505688) (lf 3162395) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 101717107875993) (lf 5302214727) (lf 7047258153)) (node (node (lf 26940786663433) (lf 92369177608216) (lf 26940786663433) (lf 26940786663433)) (lf 35738356211759) (lf 794713) (lf 132507057873101)))) (node (node (node (node (lf 145140367032329) (lf 1957999) (lf 145140367032329) (lf 145140367032329)) (node (lf 128105521160329) (lf 126455112319016) (lf 128105521160329) (lf 128105521160329)) (lf 106115691372703) (lf 122610379350227)) (node (node (lf 3246879176145877778452) (lf 141303419347153) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 16040468655) (lf 138553498501216) (lf 16040468655) (lf 16040468655)) (lf 55530236715075) (lf 1144037465621479582)) (node (node (lf 8117414157133615939732) (lf 141304359002353) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 101167016476820) (lf 58829979639883) (lf 1044961022799544484)) (node (node (lf 55528088969251) (lf 3178801) (lf 55528088969251) (lf 55528088969251)) (lf 105016045559979) (lf 62127843434569) (lf 1925227))) (node (node (node (lf 148439304618014) (lf 69826438291503) (lf 148439304618014) (lf 148439304618014)) (node (lf 102815948431523) (lf 139650191573046) (lf 102815948431523) (lf 102815948431523)) (lf 9371806279240076607646) (lf 53332555817037)) (node (node (lf 101715631349897) (lf 2023651) (lf 101715631349897) (lf 101715631349897)) (node (lf 62126769446953) (lf 139654889193596) (lf 62126769446953) (lf 62126769446953)) (lf 56630151028807) (lf 123710025113761)) (node (node (lf 10671579287) (lf 3187075) (lf 10671579287) (lf 10671579287)) (lf 135802102669463) (lf 981897982156300482) (lf 135805324288167)) (node (node (lf 56627600613411) (lf 3227973) (lf 56627600613411) (lf 56627600613411)) (lf 68723570860077) (lf 132505178579145) (lf 131407411765419))) (node (node (node (lf 12013723795) (lf 131407411994799) (lf 12013723795) (lf 12013723795)) (node (lf 7315234859) (lf 126456722931776) (lf 7315234859) (lf 7315234859)) (lf 141300197744817) (lf 139103322218653)) (node (node (lf 102815008792731) (lf 68726725247036) (lf 102815008792731) (lf 102815008792731)) (lf 1080961229026328744) (lf 40136939708425) (lf 6778806339)) (node (node (lf 10625756950164884652056) (lf 3326221) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 3825655849) (lf 14027432133) (lf 7047274597)) (node (node (lf 100617059360931) (lf 3195245) (lf 100617059360931) (lf 100617059360931)) (lf 12953559197) (lf 119860928987282) (lf 68726792478765))) (node (node (node (lf 2080579607) (lf 62129722499121) (lf 2080579607) (lf 2080579607)) (node (lf 15906349229) (lf 1884262) (lf 15906349229) (lf 15906349229)) (lf 4765294659) (lf 6376087631)) (node (node (lf 6241361947) (lf 69826371108926) (lf 6241361947) (lf 6241361947)) (lf 12282388643) (lf 119311039013061) (lf 8634112179769926238370)) (node (node (lf 2617548835) (lf 3211553) (lf 2617548835) (lf 2617548835)) (lf 106115288604825) (lf 7449731143) (lf 7047028777)) (node (node (lf 3837174995301750325256) (lf 109961363914776) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 69823350956063) (lf 729113) (lf 130307900350637)))) (node (node (node (node (lf 13423149193) (lf 62129856929839) (lf 13423149193) (lf 13423149193)) (node (lf 8560118005452542083208) (lf 139649252048936) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 105015911309487) (lf 121510733439131)) (node (node (lf 88520954929301) (lf 141303419314353) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819226791) (lf 131956697071716) (lf 12819226791) (lf 12819226791)) (lf 125907571876035) (lf 53332690051153)) (node (node (lf 4228128799) (lf 141304358904001) (lf 4228128799) (lf 4228128799)) (lf 34638441930775) (lf 12175328519692063703115) (lf 61029808365607)) (node (node (lf 11342749859) (lf 3195187) (lf 11342749859) (lf 11342749859)) (lf 105015911276715) (lf 62128917192781) (lf 61030076801067))) (node (node (node (lf 13825851550) (lf 110621361574202983892762670) (lf 13825851550) (lf 13825851550)) (node (lf 129204361715875) (lf 123157785346106) (lf 129204361715875) (lf 129204361715875)) (lf 292768064666533936) (lf 68725718605853)) (node (node (lf 7969822190145161576596) (lf 1859763) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11216124835161333661736) (lf 6912860231) (lf 141302345474209)) (node (node (lf 14966579351) (lf 3260675) (lf 14966579351) (lf 14966579351)) (lf 135801968320663) (lf 6241755211) (lf 135805726941383)) (node (node (lf 56628003266595) (lf 3227975) (lf 56628003266595) (lf 56628003266595)) (lf 11658630518499585654812) (lf 1080978823360118984) (lf 1071986469458493610))) (node (node (node (lf 7748434236364146507923) (lf 140203773452463) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094009381) (lf 139650862661696) (lf 4094009381) (lf 4094009381)) (lf 141300197728433) (lf 1135028616763637916)) (node (node (lf 120409073885339) (lf 139104127525053) (lf 120409073885339) (lf 120409073885339)) (lf 1466419) (lf 3837319128084159971396) (lf 6913024035)) (node (node (lf 106113677910169) (lf 3260687) (lf 106113677910169) (lf 106113677910169)) (lf 4362543129) (lf 15906480325) (lf 62129454243913)) (node (node (lf 819750800968704162) (lf 3211631) (lf 819750800968704162) (lf 819750800968704162)) (lf 16980091053) (lf 5570617367) (lf 68727060930637))) (node (node (node (lf 3691241495) (lf 508967238012370992) (lf 3691241495) (lf 3691241495)) (node (lf 3288719399) (lf 2080894) (lf 3288719399) (lf 3288719399)) (lf 3615931174303144902723) (lf 69825364451359)) (node (node (lf 6241361941) (lf 141304358887647) (lf 6241361941) (lf 6241361941)) (lf 12685090995) (lf 128107668971721) (lf 468429893160960036)) (node (node (lf 3422871587) (lf 3195173) (lf 3422871587) (lf 3422871587)) (lf 34638710399019) (lf 14966989007) (lf 132506789404873)) (node (node (lf 128104447402149) (lf 126454038577176) (lf 128104447402149) (lf 128104447402149)) (lf 69823216705583) (lf 5973286937) (lf 132507057823949))))))
set_option maxRecDepth 524288 in
private def p2437587 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c9249bc93703862caa66ac6f516a5334e2d085f90d45334617a83a4999f1f144714cb1895e32c265ec5fd1979330e66188c2999b30844544ccb8f8a1bea4dfc9bf006d332641088ee998f06f43934cc58dda1eea661c00700121bda660c48d090e142265fc2ed0dca230a65ec1530d4932ee0de8cb9856e07da65bc0790bc932d615b887a9967061c4614cb1902e1c92657c81b11dd32b636a87c70df932ae40b890c9953009c28d89c11299329e0ed8750994b076c3a64ca38c9a2392650c15317f5327e29c8632993b245c4714c9b922e238264cc6f71185325e4158724992b0b841944c938b4221e2648c5a11101323e4158726991b0d942394c8b89321bea644c49709621382643c5cb126931fe03c8c7e990b18d44744c838f8a23a2640c7cf11a531fe1f3832898fb1b543e387690df524e64f6893898f7054457ccaf9006d31e625785e698ef01e41954c758f521e8c2a0851a98e720ac60d4c7182a61aa2637c4b90e5131b640b8c6b8cde23ba632c4af18ca1bea634c94d004d319e1d788d498cb12542844935926e24d2631c4b90bc531863e788d098bf10642384c5d8f92234262dc037107225844ea89e4938327ac4e04c59890615442554be38b722f8a62bc36b18ab07541104b8187ba2e02629c55b0aae1c4a628c84d03b21d22627c36b0685312e6258c4d8caa201c4704c4b972a23844718657170131262b0802f0cae204a623c55d094931162ae84aa987f21344554c3b9876201c4048c3e98871b9438b4c41987620144018c3f961200bc61ec3dd11c930ee47088e307b62c2261cc011013930de098813d08dd2c263298b08986b161c2bd88aa9867213c2d888aa986310644884c2f86ee05ac0614c2d8c021b32615c3d9062930a62638746969f21345a74c278efe1d225e3c10f0ac22f1a612c2d308d5308e40b88f09843205c4774c1f83661d4260ec3fd1771306e1f988f098331bb43a34c1783660d1a60ac29903cd304e3378c1187e623ca607c2b703f1303601b8407135b257c4f189ac981706b43c38714935327b44d44c0987da23ca603c6db0eba2ba2602c6e71185300e0d687870dce1fac38a4bc98ad62f22600c37117492e161b88b8497ff0bbc1e1831297fb0dc41698468928700dc4a1896290eb110c43a86a897f716843544bf98b922fde332860e97eb22fc3de4bf381ce18ca5f8c5a109c92fbe07383ac97db1ffc0174beb906a23ba5f4c3d906252f9e3e288d297cb200c4564be38ffe22b25f0c803178d2f7e463841917112f764108bdb8da61c925ecc6d30e512e862068ba097af07543a44bd585ea108c1d34bd38b1622aa5e8c85d12192f3e41b88f0979b0a7c01f4bcb8ce61aa45e4c56d11dd2f1e402802e978b0b84193496f93d625ba5e1c66311e52f0617783a6977f050421a4bbd91e615e44784bbb8c6a18b24b8c9ed12e12ece17a8bb2977319bc4794bb78a46124a5dac5350c612ece1e483a6976323245c44baf87ca23ca5d6c3d911c92eae2f1857711dd2ea641388ee974f19e44794ba585a611c25d1c3cf074d2e8617a8344973f213c2d988a8973b06b43c4871497371d745ccc6db0e4d2e5e1da88d4972b20240174b938cc623ba5c8c849121d2e3e2098ae0971b0bb44614b8b8cd223ca5c4c2ed06ca0d125c3c1ad06252e16169847297070bb41b3834097030f6c0174b7f85da0d9c1a34b7d8b8e22d25bdc371035a086a5bcc82111e12dde31c88d496eb12dc3924b7393d2262a5b8c91b11c12dbe3f988e296db12fc2f185790e4926fe4ae89e9137d2dae36d88b496d320ac4784b67924623825b2c5c90cee12fc2f14b6392362d861ec88e2932725cc4f1899296bf15740174b5d8da61bf259ac55316692d6e38b87150abe20040174b598e2e1c542af84a496af162c5a44b5590be162c01f4b5384861f0a5a8c6d50f8e1e8a5a7c84b007d2d3642087c296971b543e787a096930a8c01f4b4581be039c0728b45001a08dc11e8b47805e149401f4b4581be0394294852f005e08cc01f4b438a6a2d06121800c967f1b543d44b3d8aaa09ac0174b3b8366064a59cc23d07592cde40c8a90966b15544704b3384660ea2598c84f122e2432597c7c70df52cb603f807d15ad2cae4ac80369653035c1d34b2781ce18b2592cb1512292c8e20883a6964312bc2c74b1f80f20ca258ec1bd064d2c6e2b087ba9633238c47c88c2962f0e9c45d890e962b1a44589c68f007d2c4646286ed11852c3e45b87ba961b1754585c5d300192c26328802e960f0f4c5724b0585f60bf40064b038f7a1f0c13b8b018aaa00ba57fc85b15fb216401f4afb804e055c4a789ed12ed2be64ad8af7804e24ee49d894e95eb20643934935926a0012579c6f30a6a1f02578c6f30dea0032577c005004e24d44f5894c95db1da437e4aeb92b227ac4e44ae989721c92573c94313992b963fd87f9005d2b8e299868f0c552b8617783c3074d2b7e45f88bb15992b761fe88f095b7130c56cc52f09252b5e0e081c315ab001401b893913da256a569c95b006d2b4617088b4959f121c24187ba959b07543a64acb835a1c5a562cabf158a06b4564ca2306ba2822563ca770eba29ea562cabf06ae0d4c0d68a0c958717bc2f98a62958317cc5124abf869a0c4a55ecabd15361d7454f4abd8eae1da45534abb8bde29ca55cc105005d) (q (ReplayFast.packedGroup 6 0x1cac331866f0cf212bc5398a7117e600fc0b180e502852fce36d8a791b7a14cc5f1cbf300192eee00c816b0c02030a5c3c36b014e0d040d98c33119229dc3698b8718de29825c3cc33119229dc369836b014e0d040d988c714fe22dc17a8b431b1e1c9c53d881710560b4c3c58db514f229cc6cc866f047636740a286a90b2222ac45384610fde0e9c081802e968717ac55d85f713f2006461740a79866232453b80a70eae2e1a053cc33067e0dac6e48b43177629ec169878708e211ac1108131021a0f14053802f17c605ba5ddcb431b9230cc4638a7f119229dc45c88211ba6208447786630cf229c461d8bbb1b9a29f25a1cdc906d629d45a18ddb94f60b4c6ecc3c308d52d0e61988c914ee231c53f88b91042374c5a14dd795d229825a1c82105ea23bc331867914e22eec09b8b43075a29e46eac22516a12eee17a808b177601545d98a7c9ba737241b58c33118e29fc477866f14e637460b58dcf878611b26e4cc33067e01bc1b588c714fe232453b82f51b9229ec169892914e62aec33788ef1b06205c530878b044236c400c813108c205bc08183a69b9337245c3cb8714e9373609b8b430c5a29e431a8c5c977737340458a7900aa2eec62e4b4385ea2d0a6e6c08b00aa0eb431982411b9714cc01f4dab9b561c926e4cc33118e29fc4648a7710420dac36988ef0cde29cc4938dc794fa1f6437e8dc5832a2ffa6e1c3af11a537063ec88d298670dac17a8343039a07445d08c330bd62aec2f985f714c227e404280191aca05ac006803f098616bc28682051b2936fe31c88d09b7b1b4436986db14ea29e424f8531092536ee48789110b1a36a609f803e986736a453f836b05ea0d0c0ea8a7703662e840378c3314c21d8c25c8d830cc6245440b872a986736a453f836b05ea0d0c0ea81d1174236ec3a98ac7123e0b4c2388c33026200fa6ddcda914fe0dac17a834303aa29dc0e681d103662e840378db9026e04fc0448bd5075a2ecc488800d075e0f1c1e28a7d123e234c017824714f61f143ec849d15e229d43c487129b7300fc6dc8915102e2bfc39386db14f136e6331868f0bca36de2e48a709b5722bc2f34da985ea0dac5d0834303a207346d5881703aa29dc4108a7b105629e41698da89b6b24a42dd88aa9b6719bc2f484af1b62051404d86a9001e16442864db188e211a449283af078e0f1453e88d3005e1f142db88a69b530f0c5708469074a015409b810304762bc401f8da9005e1fbc3dd4dab86d60bd41a181d514ee07346d58753158e1d5c3b182d314ea29844778da78cde369c5398daf82d224a42dd8dad901a22b25c3c36b05ea0f0c5c34dab85ea0d0c0d988ef0cf229c439386d11a7d2d0e0728089075a2d0c3194da98a4e14c4017800d078e036c1d34da78cc619bc33c8a7314e224a423683c7078a00bc2dc864b0d95369653b8753158e1d5c3b2876314ea284453082d308d20f1c1e2880d1b4700bc6d0c4a30e25367e0d9806f068136762388469124a0ebc1e38a7d005e1fbc46a87bb0c72366e2968a709b330eb41d281071605365e1a68d95878611a25f6ca1103a629dc14c82a104f606cc5f6882309721ca427188af1162179c2fa8327024e004c01b8d4f12892fb643c87270f8a1b4436d87bd14f120364008bec9017202c016880c998701746614d9393d626f26c8c6fd0e021b5c24d4d8f8da620843934d8d83aa0d0a3b5c76b1969362e17083fd0719362656e88f11b0f0fb45114d8583b60d2a218c02b0052203a217c62b04ee041c59a802e869310c401c842e86830d2445d834097af23245eb4d83897217a24a6c95313c625e44a689eb12b223cc477828f080a00dc5e5857702aa360603c85e89aff190c46a80f90d4935f62028d7b8d0623ca652c6f1119232922fac0790bea179a6bcc4cb0afa162c4534d7788422d5a6bac29d048d35ce32a8657005d35c633686a91adf15a42f14d6d88b611341a14d6b828210ca3afc5a110321d7c3e488789ad31d5c3944d67862e0c4c088806c9acb105c04383449ac729141da8a589ac3156c2de4d5f85c235761f383269ab7068438a4d5990a210944874d57859221444554d55885624426a9c62d0c5e123c29c4d518da61b545524d4f93d625626a6c4830a71352e48a890d082624ca4eec9eb13b9352601b808112be278c4b64d47856e22026a2c7550df5350e17683149a83214c4864d3f961a230a69ec7b90c6534ee36d882b198d327e0048055193d34e60d687189a6f0f942374d358f720eb2699c1ad043134c602d80e89a5f0dac2394d2d86ee11a2695c4691a530f944784d2780aa0e9a67fc917109233fa0fac01103e9349663383129a4700442704d218e0e230a68fc5071a3b12bc68dc5c90cca17bc2f14d198972168426f4d1792321b3268ac66911dd344e37281ad0efa1c5a688c3ed11e1343e1f28b788baf001c00585d69a1b1e144564d0b864a1caa684c329165a0c9a683c95d006d341625c85e69a071de43894d018dc622d267fc8c5121933f63fe8c9c99f717242f24cf9902e22a267bc82b11dd33d61fe88f299e7246c6184cf18b9219942f24cef8b421aaa676c665197933ae17788c299d30bbc1d24ce7862a0c640d6837899cb1f6437d4ce38c6a2352670c1950df9337e48287ba99bb319c2374cdb8fb2234266cc6e71719335e40c8b2b8db6) (ReplayFast.packedGroup 6 0x321640b881b14f21bb43a48747036612bc19588b30bcd2eee4fc85f7014e289c6d88ccf14fe243c488868d1b792d0e53a8215014e289c4cd82a705a60b1c53d8c8517762d0c6d88a770f0636ec53f8dd31b9d36ee487881710a621ec6d9c7c714f136c653986d31b6229fc4108de09b63243c48888170cc62c5443f87270e4a29c42cc84bd0b9236be59685e4990b08540378dbb14fe374455d8de1176a20843c18a769337376410acda30429140640b88ed1909085610a88bb0a02117c53a899b062932162f484af0e95305600c80ba9337085445d850108be0e941d382d314f60b3416380a7117222dc082802f17fe067c0ca82471b5e12742958493098a29dc4658b5d1236266a280c50115cd2c960a284688a03029c51385011686085459289f900f20d6460a8a7f11961e0c6428a7b125229cc3028de1102e36ca642c0a711961e0c45d8a2710da32144938a7d0fb2234c1d78469028a1b043618ddd0a1a1d141104c8597ba0f244954c15964a085445d891f1236248453d8a7d17ba1f646e14b25814e14045a18215117600645dd8a73164a29fc465866f0f06088c11081830e82074c60a8a7b1b62051423081650d520e942c88267048e229c3f7802e982b29fc539886d195e24ac53c83c908d205140b286a515ca3212592c8bb116e029c48f891b118a23e453d8a7d14ee1f645ae8bf3032a206410c8a791b32090c60a4215842a2b9e6d18a7492c7062c0c483a4842b258c1698a7b058e0a9c28080a7144e134c10a8b43164a27e403c8ae714fe2ed434e892714fa1f6466d888110f635f42a28bc90b4620a45754bb59bc2208440d8a7714f21bb46e34ae792422b9c5394b258a02258c10a82d314f6117c23382cd058e0a9c00c8bbb017629cc5738a7f125619bc6578a79164a06cc6c78a770dda073c6d784c50e8e205c42a8d15007e29c45848b0d01ca2ed26d7cb051b5e00326e3ca730cde37842f48817095e1d1a592cae714fe19bc6578a79164a29dc3768dc198421d2210ac96305a629ec16382a70f06085453b8b2514e624846e34b259b8e2b9e48d8a7d0fb221ec40b8915162a36fc53849639b460f0c4b149bd80f227e24b1ca751b8214040538a2709a611a40a28b431bba088c1108195164a29fc4de8a7b124a24a453e8a7318d619bc5e58d7d17720a3c35486a5006e19044b18ae70b4926f60d9814509a607a46c78a7703a6374c4fc807906b2026c1958017116222cc4a286ff0bca179c4f5868108ee26f42604dd39776057c539803f0cde131c6578a790dda21543a34b25923e246c4908a7b14fa29cc6e987d914ee1bf40e986d511a229e431c8853164a29c26e0c78b14f637941d783c91b8229f26f2c0a7144e14045a1878b14f61e0c53b8469028a37746e98dc79b8e29fa6e9c469028a246c4908a7d1ba629ca6eec00f003227e403c83590135374e3ec8b5d032a08645f98817122a198c352863914e22c5414c8ce88a03368c2804c3391760e9a280c50108be029c6198091026e2b82281cb05098a1d1a280ca750a0629fc05385011bba29ec4948dd31bc137760538de514fa21b43ec892b1b2a023c0988ddc9b2b05ac6ca4de5879211a46198de382620242281ca75123e246c2818a7b14fa23143ec8a771b8a2d726e9c8171b6204c42308c330121140e53a850100de029c48f891b124229ec53e8abb0fb2140c53b8dd30dfa06541118019011a01545704dd3915e1b542f28a790cc636e642989148a07029c4908abb14ea247c53d891b14fa1f64280871d0da636e400c808d011e374c0038dcc8a03029c3c1878b14ee29ec280845f042a371c53f8503186622ec0488137074d371e4108de1124e2fcc4cdc7d914f9140e053891b186629f404887d9027e2fcc40b89148a031e0c53b86d30f1629ec2808a7f1236371a280c78b14f61e0c53b80a7104237844938a7d13361f64047813f0262336c5f986350a02140c363499b8f1629ec3c18a77014e289c21c80190c02266a6f0cc6b14e536e636986fd032a01bc5f98219102e06cc48a813f012236e417e805505320eb260cc8171036306453c4ddf902e2e4a6eecdc308d126b60e086df0e4d10264118825006e26b42044ccf9042349c53e83c908d60a9c667887a95d72bac01b4dd394ea086c0ca86fd0fb229f41e4892705de2f726e6c03903cd372612183a49b7b163401f4bdd874e3674234499b90421b4c26981e917e61f6c3ee8d8f17ba06cc0e184af0432065437f849508ee126c28389b70b2227a443f899b057136be02783a69b5b2c146d3c49f0e2536963e48a789b4706b45ff4d278fb221ec46982a7075e11aa5a2cb450c5530ce17e8d2697e71b4c37e887b0e4e065415381b304312e1e31c8cda814f0bd41b58c33116e23244638a7714fe029c5c38753158e1d5c3b18da505a629d45308b431b4e2fcc6d7814514e61aa42c88d9d074e0f1c2308dac9b3b04bc081816e97e70b4c00c8165044620340d58da2970f0dac0538341036630cc4638a7f119229dc5c38a7517e6298425c85f30e521cac45786db102e20842f18a7914f619bc3f582d30f0e29cc49488a497e72e1c53a836b014e0d040e681d11866231c53f88c914ee22e445b82f50f122d0c5f98817104220ac53d8a7905a6369c6da87eb1b3229cc453823b0b2236740a286a897e70d040d9872711de))) (q (q (ReplayFast.packedGroup 6 0x206c53c8503078e00bc25187f50e25140e37285031b32090c16682c71b2a0e9c6cb874b0fea08040178bc7820611b2437c0a7136e205c3a98bc7078e0f140178dc514f621bc6d84bdd918a243a281c8bf1176140a5e3c9b715cf0dc423549b787860dc405389b70eda2b9a4dbca61190629ec494891f14fe0b4c40b80a70ea626dc53c882b14ee0dc45e388a717ba258c0e98bb5074a22fc45d8daa97bb088400c8bdd117e22ec3a44bc785a616c42348bc7117e0e9c5ee812f003200fc0e98220978f2f1c0e9874b09e208825e3cdab007e22ec5e349b7990629ec49482d3102e029c3a98bf514ee26dc26b83710dda11a40b2810317ba0ea445d82411b5526de37688a7136e16dc2d8823b048200bc01f8dab01ae30ca5facc8314f6247c53f82d3014e1d4c3ab8bf514e936ae3a4874712c636526cbc6ed136e090c6ca874b03f61c526cac4c7098a265a693c4a30e35333e3fa87bb0aa21c4a641c371014e2fce3b48ae6978f04bc1d3483982760e9a053c371014d1c8e4718bc711c9135e3f787f1005d085611d83a4814f1c8c6ed8c8314e620e439180a7144e085453081e90786368c235846d14ea0a9c163814502c605ac01f89f9199e2fcc26b887b1a4e1f144718a7c89af1594414887109ad320e3918c831bb5353e6a780369907085453085a117e720e439183c308d611b415382c7059a21fc4408ae1102e208440d87c5025e040c53b8a79007e00bc3768bed8a4e1eea5dac26b048d20e653f837110712d1625c8daa96571a2c4894b258aba1c624aec4b9165525366e1846a90731c8c053821514c20f0c1778da315c211ac2368a75025e0a9c16982c7028a29ec01f883914e605ac345801d122222dc4628bb50f1a2fca41cc5f90b4221fc35488170cc6244a391c3710e4629ec48f8a7f014e289c4928a7d042a29844948a730bf22ee4201866f1afe10e44a68c6b12b20f0c5fe8da3028a29d45e586a912ba00dc2cd88d312c2009c4ea825f13ca2d7437e86d5107125763f187e5004d256e147828d064d2566202894f8cea23ca391c371014e289c10a8a61087207a45f68a7f0e46253c4938a7d1afa25624a7c5f314fe21b4539892b0b4219bc1e4887f0d520a9c5924723814e289c10a8a610be62fb453f87231052209c5a2869d124e29f46be803712b627b44a789cf12ba0a9c6f588d311022344080859d0c8a009c33c85c904be178c26a8da30e0229d24aec8271052029c51382151042365453085f303d227e400e807906b208844ae81b3196e22cc1954b4597da29fc10a8a610be621b45398b451255265e01f8b05132d2fb639180a7144e0854530891b124229f453985f90b42365c5f688b71176231453b84b90ebe138c26f8a79001e12546cc82410486079c11082a719221f143ec871314e91c8e6e98a7f0e4629f44938a73042a29842fc8b458b420f243378cd30d5218d40a28469054e320c440499781c20e9a391cdd314fe21b405388cd1256265c45c88bb11961c743be8a750fb2234c46883af0c6a0e9c1d2872311de198c33c8b448e471f640538a27042a298446988d102020ebc6be869d087207a44148827006e257c4f1897902b2135c4fc816b0e4611a24aac02713aa25524cbc86d1ba623344958a7f014e289c10a8a61087207a46be8de712b323c447784030d0200dc4ac89eb132e37a46f5c7d915cd37a6469887b04b60ae26f3c5f31afa1a7421c81e9102e20a44108827103629dc01b8a790efa256c4af86ed14ea27b44f187d9139e25e446988d1075e04040ac84d713f205ac23482a7040a22043a8859d095e19146f2c6791bbb17242f144d78be601e41ac809b12ba17a42f284d7115e1bea6ecc8c1074d0386070800c9ba721b40538a27042a298448d892114fa29cc2fc8d9717da23146d1878c9b2f168440b88790f9229e44298a7709721cac3928dab115e1b742f1866d16592fb60538a27042a29842fc85a103d224543318cd30d5218e40a28a71162a0b1c2348d97075e2fb415282411ba329e46e7c7c911a5371e31c8a709b8b22942ad88aa9b7704d42384b45968a29c210ac371042936c61d783c911a629f26d6c6d314e924e649c8004937327544dc4c858c6a18aa632c63918b92fd640b882b14f21b9c3f587bd0476229c12085b70b6200bc01f80d71b5a0e9a5a1c2b91277009c49d8998936f2fd41d2499b93d226da4c5c28104fe0c9a204c241074908566d18c85042a29d45a180a7144e266c4fc80790bee0d646ec82d314f62ed416382a7116e10e41bd81e910f6220440b84090b2215b453f88cb199e20a44ae85e918ca12bc101874a92bb1a0c4768037065a0ca44ae82e313d2262c0e34409902e23144898a770cc610245ddc8b3196d26d64f689b493372d0c45d88b714ea08540538a2709a600644cd82a705a60b1c53d8bb5177632146e88a7317e6231453f866f10f6220441388290b22167c632807f006e256c4f689b51b8a3642632c5e50bd222bc6324bf394ee2fcc40b881914f236645ae8243032a079c10f4c8593361c8e1068bfe881323ac40b89130cc62c5453885c90bca178c03f872308120c9a5ddcdd115752ed63e287d914fa0f244714b4394ea08540538a27168627e403c899b054e0b4c16382cd14f617dc1ac8bbb14ee1e0c6dd8a7f176a3214693887b14fa1f141e48d7311cd) (ReplayFast.packedGroup 6 0x173c45a4eab837606dc56a4ea982a21a92753cd4f13653a9631b859b8b361a8a751c14508dd3a8662985bc9d3f0adc21f41c983f207dc0bb81c89d3b364c4d949d7856e275a74dcaad0b4229a274cc3fd16393a5e1fe83289d2b162c2654e938fe61c4a748c773056e3242747c40107fe2be2746c5c911693a2e45f83449d131b5445a4e7f83320ec415882291cfd3a1e1f68bb89d0b033c5774e8395ca2e044714e818da61b5453b885314f12a3654680d081e7047402280f301a139fe3e982629cfb238447283dd87ba2b9273dc2f703c139e659a84930abe15744704e7782aa39d64a089789ce71b4c45a4e7194e639be3328a70951b25c45694a81951a19bc33c8a80951b2a643328a8c9cdb08d43df4e6b8afe16242864e6987ce399e1da843e9ccb090c6cc4e638b3e166457c4e6187ce0e3272fc4f709f6229a72ece5d14120d844f84e5d86b20d5c4f74e5b94621f3c5164e5986c200440fc4e57953218e45464e55826a05ba729c29d0542064a728c1d90ea1393e12184d70f79393626b87ba9c9700f42c28e498f86278c1224e478efe1d1a722c13f011d170e2bf85c29c6716242684c8f8db6323a6c3cd871c65390e1f683fd1445361e4798cf51b0d38e671c8ab10f9e2a8a720ccf5146632bc5184e3f95622ad45558e3d90321e8271dc13b01d138e65588e31154538de6a88e358f9e1bea719ca3918222882718c6d50df5386e70d8aad0f9e2a7a717c58d10d238b601c86989c571bd434bc2f111851a4e34b803b0d2538a644588910f75389e37988c29c4b04fc0454e23827e0242710c6ef0e8d2cde59b8a929c3f0bc446181870625387618a831b05e206c270dc7c90fb22a7270cc5ef0bee27ea70bc2d704e2385613287bc9c271d243a884f30f2937be01580e89b0b1b4c0de8c4b916a1ca45d9c5df065527b63dd89e3102927ae18b831504e606c24f4c5350925278e3dd826b0f85275e0a9835b08890d3e17083e7069e2c724eac19916b9273e4938c4a938723246c249b1881a2eca4cfc2911bdd009e4d88026800b26c40024985936226124a5c9b1129500de4ea803692f727544bd495393c6254a4a0c9e3128124fe4f1893e927b27a449e498193d226024b5c9e912d5259e4f48966929327a44a442eb93da0baa4c8c9ed13ad263e4f689ce930f27b44e1497f93da26424b2c9ed12fd25864f6896492bf27ac4c7495793d6261a175c99f05d500de4b0803692a7257c01b402792ae009a4a8c951004d25064a98026800b2504002493f927e001249ec93d000931e61ac8c789b0717cc6c14cc380b6330a64fc5d5193d31064928c409ad31b4c6b44ccf8dce333a603c819180d363e3aa8d8e972323145c84d8585ee36126f4c8c91bd136364648d8c9acb0db46b24ba385de2e8a65fc8c9197d31463788c50969b1bb45a64cf3918e33ca6a6c5511a9931e62fb8079065a0ca40d988b318f21d3a702c19f0352091a6fcc5f7196d37de45882e303361bf26f7c26505b137a617a8d8c98331b9c3fa8714814f0dc40534b53924a37a2053cb5305a6029c2098a7f081e104401f83e51bee29dc5a787811bde30626fbc0a7082629fc5a98def1c0a37da6f8c019018537be053841314fe37e45a9cdf114f6029c2098a7f07ca2d4c53e83c911ca238c6f78a731ae61fec53c8e11903623c25a9ca7b16a622e445b80a7082629fc2078411007e0f947084df194f62d4c45c88b7014e104c53f840f082200fc1f28df114e6249c53e8e119c2223cc47887c50f9219e440b8e0114f1384646888f311e218d43318679103629c453c8e0f8a6618aa706c5330f8137d62d485069bd30f24687c72308e52d4e053841314fe103c208803f07ca37a46878b5305a62d3c3c08c19915616cc6f34b5386e229ec68780a7082629fc2078411007e0f946f88a73183223c41f28817103629e43768b531b472e9c5384c19814e104c53f83e511e2343c053841314fe206c53c881714fa37a42078411007e0f946d18a750fb2306446888f30c6a198c6fa857d1c171b2c362816b0c0d2d4e29987bb0f862d4c57283a3161a194c3184e0789723792687cd0f14ee37a46f88a7306e23816053840f082200fc2d982d3082629fc1f28e051c0e23c2704c16b1709381e40b882b1152135c53c4e05878e05a42394e038fda238a700ca711bff14cc3dd4dfd914a16044564dfb8eda29826f4c0a7082629fc6f48df9925237de6f78a729bd3029c2298da314f6029c2098a7f07ca37c453988f1014e104c53f8a75124e29f43ec8817103629e46f486ed014e104c53f892714fa103c208803f07ca234447986350cc637d42c187c3074619e46f54df58cc61bb43a881cf0cf229c42998dec9be714cc37688550f7537c6053841314fe37be1f28bb89833131c3c18c1911e137b6586862a9bd718bc5384de9814e104c53f83e51a1e24a46f3cbb914e5376e00c850c9ba714cc2c74d0f94ee029c2098a7f1a1e29ea6d8c75714e92fce240874c814f0f0c05345039ba229ea053c371014e140c23582d317e629ea281cdb1123e24a42814db1814e29ec3b48a751b570dc46d14d97880623c26cac66f195d320e00c80c498671eb438a4bf58cf223ba4dbc7b30c61140e53f85031bc121be33c8a708a07029c3a98817136e21bc16982cd14f62b1c3b8876917ba298453a8a7f0dca)) (q (ReplayFast.packedGroup 6 0x41c614f81e0a0df04dc045506b923e41aa836c1630d8d41ae20c890ea0d30a2c13f843ea0cf0ba41f5838c9e5f1b9c79750658d5615ac2d2487790ee1112831c3cf0631418631387bea0bf096421f505d875e0e9a82dc843126541663348c10a0af1e043a4505584820eb2829c2990f79414612084250759413e03f8328a09b1a0425a85e29bc7378c062504b87e62c7a6fcc6651bf1412640d8b50a08f077c3a850458bc21caa821c8311a9d41065e485a2a07f1014194812911e540f62a488d0a07701d419450398cd223cc30783e5018e0e9a81bc941135530964928c24888f0c5c2238318a06b15cc819c4790a3540c62e48df8a05f22e4486502d80fe1792815c94113560efa814c45b0631409e348862aa04b1b4445a50238d1a2442810cc670631407e1e483a4a03b0f0c1d2501b852e0b5a4a7c401129d40664c5887e91eb209c34088f4a02f249c6515015888603e421f501392322432808c8270ce623ba807c2af12b621ea5d4c6811751403603c8096a017074c16382a49f2305ac36486cb0c023e42804c1d1082a0d02803c40312b623c2802c2410f79400e3318d86a0030fcc1934fff8c0603027fec13d01753fee3318cf49ff317245684ff792fa066a7fac6d70db224d27f9c4b919ad3fc606280c1026205c27a9c50b1ea6143a7f7c72900ee3aaa7f6c1390c653fae42a8e489fd304e42164fe78cde361a7f2c7f70fea00ba7f1c1bd0dba0cac03e893c9fc300ac01488129fbf12e43b3c7670e513f7625c85f49fb7122c2be84d09fb312f425f8ad49faf0f7c1f0802e96bf238c47083df07c22d7a7eac48109a117c62f8866d1b013f4e08483aa9fa30e9c13483ac9f9f04bc3634285850a05f41174fcd97820eac14d8bb49f9706b438a4fc9856e1dcc43f4d918b4636444e54fc791a623441de83bb0a8a3dfa7e2c13502d93f0e21183a49f8306b47dfc7f70fea0c4c18b8111005d3af63768ebc9b1f1f9446944d58da61d544108725104223bc2ba84d511e2363c09587550da61f6443c8d4f13921bec2ba85430cde168a7decaf71f69135641087550da61f6443c84d50df5363e1458d8e9f770dcc5ff4fb990ba24527dbc6ef0de200327dac5751f6704ac5694fb186520a2c1954af58db62bd27d7c70d0e1e158a724c8bf1c913eb633186c49f5718044fc4fa98cfa2faa7d3c8410e913e9633e88ee9f4716e43674ed18bfe3b427d0c2d111513e7e49188e49f3b1da450a4f9b85122b4a7ccc7d910f13e5e31e863f1d1d3e564b780449f270abc21f4f918af616fa7c7c4eb0902129a7c6c4890b06132a7c5c65711c93e2625c8a609e8723bc6578821154939f67a187bc87b739f432b83da9f0f0ffc7c2c82911e12e564038b949f07042c3674c978db6325a1edce7d1d8a0f6c6b94f81928a00527bfc5a31efb009c4e64f7b82c611ba024c5f300913de625c84e58e4a22bc2f141ef83de13927bbcf711e6a31a47bac6410fbe234279ac6430772235275ac2f71e69052e2d085fb1d6a166c354864302953dce6bf859b18d13dc61db8f6f8fc2234a0fbc283051a07da7b6c3b711a53dae1ad815308853da636f81b70e4d3d9e2418551094d36464da8af70332364226fc4b909bd3d9635181210d552c963738b251ec93c5e1f48f169ddb06547764f658dce1c6438a888b0f0a2b3c2524f6389623d727b0c6d315553d7e14081f69ebb172c2f14f5b85661f8443d4f598182030c08581709eaf1eec7aac8d90c55052e0a58af89ea715f42e04f519c7618c279fcf3f0c553d3e3f587129e9b175417c88c29e97257c1184f498ef21b943fe87149e8318ec7a04e758d4a1a8c08e81550b3e39d27a3c5ed0b42334c07d86a89e8b16743e588789e8708941c54f418196183a79fc13b0c613cf60aa895312f13cee35485450d493ce60ee87509e6f14443dd4f3583ae0d0a799c1bd17893cc63f988e89e5f1fcc38c4f2d844a1ef2795c3b711a6095c1c54f2988020ffc5694f278fca275274bc2e11d2d3c9647983ff0802235446886a31dd60edc2a38af89e47153c2de4f21876a3c7e0a984409e3b29dc4108a7a9e37147401389c6808b048c02280d29e33049c08f809a9e2f04ac3368ad29e2b1b4c3ad86fe9e2719144e8c94113a1166e320859a809317a42f1804901013c4602185cd0bc93c3e57b8ad30ce63bac5e48f0d8c8239dc3544f0b8a5a16f2784c5cd008a1792783c96f18d11e7e3cf823097571a045d54f058d022faa775c6731dd53c0e47288e310122c22780c98715a53bfe2bb85e29dfb1b6436b89389df720ac5494ef9952a206c5494ef78dce1c5277ac18904893bce52f83e7146d3bc6063862c9ddf0a0c14681f29ddb125438c4eeb97921a8a774c6ed0f793b9e4108a569327034c4c982309dcb2a7c40d8a9c9dc7296440d8a5a9dc321ec43c82ad1cc53b7e37a82390f793b760a684409db704d42374ed9802207da76bc7a30a821ea276ac97f15a53b3637287eb1d993b4e37387f70e313b4600884e49d9f1b94766c7790e293b2e3ed859f10f13b2636a87d10f4510be47288e1085e18b2763cc09149d3a0e73e86510ca63a0a762cae511c53b0e2c28d4c9d831b7c56a4ebf906623c275ec8410e8d3aee40d8adc9d732a444108a949d6f208456e4eb58b4217ec3514eb38ba224f2758c40111e53abe3bb8a649d5b) (ReplayFast.packedGroup 6 0x2d5a893c0190445433e00c8220a0970a8401f4d858eb6361260fc2e1183d3f9e21c8fe69c6f1bcc893486386a2412a430c7971c6d1d3e3aa90ce8e971d3c3a5465d90c200f443146598cb200ac32e51ff8eca331a592c7eb1649449e2919126a2371b5488d4e4b8b1a392a72cc7771cb13c9e3ad8f26a1eb213487a4e518de23942889c6f52225430642990c0a0130dac8044fc385ea3f0a77ac2991de943360c290cca3fb142c2be850e985330a401f51fb90ba2d545e6874ca0df015483751f9802a07e28fbc6dd097a1c928fac2e116d547ce1fe8bc4a3e3001c0d38d66932326445694c7b829a31ea8f7c3d9214947b633486390d4547ae3388d4ea3d31f5457c51e78612230a8f2c8c705ea108c1a151e3801203a28f0c67317d5477e1ba8316a01b054c80651dd835a0dc418951db918a230a8ecc2f51809475e0c581dea3ab01bc8e9c5ef19e147460c281b0a06f0f3c47443c1a06e0f028e7c1b10631473612187bca39701f419551c9839a0d0a15dc3e719290a06220844505020aea8e3c843123e104c48751c58eae2d728e1c6050a0d4706003818b0306359a8dfc00b095525964b2819aa37b122426551978db2465a4f3c9e7107d46ee3e38878a37310641b28342a36f10646274cad8ed232b2613c8c51092309a8dac83711e20a2c8d34d8f876e363a4dcc9b9133946ce2a585470d5546c612d82baa35f19d48d6c3f711e546ae4a38014a35306c418951a78da61c9a8d2c7cf0daa320437e83af032a0c4a8d1c183036146863ee8c68a33f1b4c3ad8cc6a33b206c3b5519b925e22a28ccc7ed11c1465e0bb86fca32b03ec22051938c7e18f457b5191800e03a28c7c7c51b8546360088cb8a31723cc8c4c1270bc909761dd88d304ba11128c3c3530659436615790d89cf70d1473d8340a30b1f1469c51838c1a234428887c50f75308e1f28c22a30306241d6517f8ba6230a8bec8291b2d45ee1b3842306893dbe1dd8f6ea2f301dc34185e4a2ef1f84469825b10f545d61b58d8c9dff15e477f4b278baa2c9a8b9c1a706312f3e1fa8bce981f1dd41adc01106b6303a8b8c17f116945be1da88d2a2db01b418c516b8ad615e443c51698a6a18aa566c77d1599459e15b844485ff0c2c17f871716b2459624288c2a2c71d443a382070f29458640d8c1aa2bf1dcc65a487790ee1aa28aec317009a359a8adc0550c5945664928baca2af1234268515584ba10fa8a9c7c510e623a41d7843ea2a30d2c1038344a29f246c5d6514d81ce0eaa8a5c7e311a1452631e88d0a28f1f3c37e5145917e22dc1b58344a28718343cc88eea283172489e513f9efa169289ec5f318c544ee24384aaa273039c318513786e6030a89ac377018544ce06280c3009a02423a7c8b70e9d02661b08011013144c646488c2a25f1694354512d8a1a3f54287512b89a2123424487baa25300dc4c681c4a24f1fd425087bb0b16124a892c40d22460414570512386ca0c52890c3b51441447e16988a4a23b0f3c67450b1918a42c288dc7c70f412ece4598bb2a23328845258d3b148941c61a390710689445e0898c47222b0024036511384861f02885c31706260444885511185de0c4c887c3cb079a00ba886c2f10dd60c5c18987150e2e04442af910b84ee00ba4f3c94313cd442633788ef0bc615dc2605107884a090442d8915116e1ef27c2c2811f09441646888d50fbe0ee4634510391760e9c1d6811504d200ba7f7c4e50bc617a441a88af0b9617347f75101854610dc01d8866a1ff1bac38c4eb38ac2045401745cf8b9e3aca87ec10301d543ee17388b4951b43e432b8d7317c20f4447141258c2a183409280f7151943e647288e107a62f8287bcae507c2239287ac78121e7074c3a4459b8fc6322a2cac59b0d461a942ca80f915f143c6262874ca1df107448850ed9236217c20d890ea1d71ba4375800ca1d3249416988aca1cf2354350c6a1088143962dd89290d9d438e01389db0fcd307e1fe8add064e205c60f50e180b2389286fc8c111720d0c1a3813d01153f6e2878fdb0a15437627d8c46a1b70c5c0298d66a1b30ad457c4f5d88ee3d7286bc11502120ea286ac5510a6d0b6613782d89e3f0d7c78f50d3820e03a2868c24d04f1433e3ec8b5ca19b099c12250cb822601b2864c3d9021e2392863c80511c54316085846ea187043c0b74d3386e234ca7d9c56b1f65430637688c50ea142fe0be81c6a17724644704eef8dda21043a5451f8a3e11fa4eac6d32172275477790baa17b16ec3bf8508a16f179c2ba85e493ab2d744ea90b6a1773aac56981f304ba2bda777c1bb1dde1c9a1edc92707b542e60cc90b7832e2bba85ac41906d60d02859c6ed10ae4012858c853121d42be48b890ea15b1f94855c3bb11a542a633c8cae910f221c36550a78f022f5a852c92511c5428e25c90a18b9219942f1509f836601bc1a5509d819a0fac09642b1856206640f9509b877a426631f88d4a12f19fc4795095950223ba829c1e10542414a849c46d08d2227c495508f8b92423a848c4170115305e0378c16a11f19e42f2508d8b66228a4a2c9450025422e211890ea1130fdc57c5087922e2442618c8c7186142162c58912a10721143dd50818c5641fe2c687baa0fb21643478914a0f7047c09088f2a0f30a5416c5077922a222c488507588462452839c36d0115)))) (q (q (q (ReplayFast.packedGroup 6 0x4ede41787269f4724a47d153b58aae157436753b38fb21bf29d8c41508e14ebe16987810441431e1ef90c6a0c70bbc83153ad9152228c14882650f0e0b529d5c49d0a12153c24953a9805e4c5c98f5231833e48c2616c5bb18594e9e3c3929ea74b4ca446153a385e600329d0c8bf062d4de637281cf26f14e7e37287470ea21df40ef539d8dca1df40d08b58a73706a418d53998ea21d2c3728794a72f1f648b753958dca1df43a44e8581963a1274fc35d1d3d4e4e14f81dea7233164284538f8dca4b3a9c6c42b0d1a24529c5c13b05ea0eb441c8269048d4e26072803ea70f25bc06850af90a242ba9c2c429270710ac01f538183a20d0256fc783098a2b7a9bfc7832555404e3459012a6fb0b1c10c537b885602241a552ab90ba4aaa82bc84920ad2b363728acca6f31df43a6537786d64c6a9bac40d074d4dce0ea836b0f024dba9b8cb8111cd4dbe9009174a6db0a544544f9f91c24bdc7cf536b8de2076c1768ca50ea216349b489c3027e00fc5a78e53034e1e529b4c58d02822d229b3c417082a00fa9b2c85710aa00fa9b1c8ab114609c416a5361930225429afc849123e244a9aec53524fd4d6e17683671b194d663e48cb4a6af0bb41b3931a9657077401f885d16554d563e4887aa6a7148c2c7855709254d461eb816ea69f1ba494f534d8ee6285a778c6351de14d2e0308096a693216448a534785da0d9c90a53458056042c2df86c6a687487c46a53419ace01b401481b083eb0d840fa533f8e920774614533d84da0b5a99dc57d099535e616a8d78a673069c18b533783ba10a41a1533590ba217c01f5333926624327ffc01f1ffd4cc60d7910b0e314cbe00f80c101761b04301526b8d1249aa996c84726570b24453532985e64c9e178800ca64b1efc3dd81910489410e4199042a6470db45d05321883a243a98ec84f007d237e46f931ca63f01ac18a531d862a01ac5f0531b83aa23241a35319913e224413c531787ae0f5401753158c5a18ac06f852d005d4c4e4f18ef4a6231754006530f87a20852986c36705da442a985d30b13ea0d4c4f8530b86be0d64511530994020d7c52c4fc58d9e3f1436250b5a1be07340064b5583aa232420c90b5189e021c45f8adf16aa2f5a983c19306264c161348248a6071dcc43c530187b222ec18988e325ff2eb413a8561101d4bf615b8f6aa5f7067c18952f991ca238497bc8031fad3a563a48e950e994bd60d38718a3270e043d14f979f0e464c7cb92f3904e3e927cbc4011ee23e5c6a79104a3273e1c7b888f3177a19fc6a78ad323264412974c91f11724ba4428884f007e107481152f18036141a977c3e71e954bb61da8dcea5d708fc01f52e9917240bc48792e782821a2c90252e587ca2e2a971c3ed17154b861ef8318a5bf0624124803d1ca64b763a887490ef6132a96dc8b925b3217c48752d783b607343c952d5913a1b22969c3ab027203aa968c3c7078a00ba967c77b18514b3647492cb87a60f4401752c991ca23841e98b94a58f144c57c52c5922e43e2546c92315193ee645c868b1f714b0e33c913ca58323c45de8c5aa2ab09848aa505f84be417a95fc90f12220a746de52bd874649d295dc34d062d4ae642292b7908e00fa578caf10f761f0414e92b5908a00fa959d2b3142a1d9454d52b38eae1dbc50b52b195421dbc50e52af84c240aa956c77f10964aae263874aa5532a2c5d38ab6a54f1b4c3ab86faa54b1fb43df4d058be634128a3c6d5228d4a8e13a8318a543243c825834aa53f06b47e58717253b157c885529b956a0fcc52d52998ece22c41955297945606f45484f4b86a63d2a94ac273252704541f1529184ee09d418d4e1d80d60dcc70e528f87ce3d2a946cae50f794a2e2e9802f161214a43154887910a221a900c8c9068e1d349008748a51304249105287884a0e9414e89149073050441c5285917622fc3a68e2125070a840ef52818bda318a93fc7c10f760a7412252778f7649dc3df527d916e241c3dd527b87ce0d4c6845279908639343df890f24ef1bd493ac29b048949ce328865324e33f5c76250f7a1ee23823b3c1bd0ecd49be2c184890a6d49b60058531048d49ae296802f0c9e03643165269807200f4933c4cb24cb0024045526390be2452910c1372441498636488970d8d497e085816ca4ab050492a525d8ef21d2292dc3e5174d49663bd8748a4af037c1d550cf8f16433a92ac1390c59494e494911ea4a306f40e0819aa49f0eec15a843e91af0ef48ca88d6a49b05ac366524b850a49264af8c689e970ed41708b9722de3dc45e2838d0716152c07b87c918d241a40be8f4aa48f006430252458d16490e427890ca4831e2c456523f858a22a291ec57b1e4548ee041800ca473099416a52378d6e05a426b88a8a46b07446275233829a398a918c1cf043d48be0ee8748a45b20ac8cf457391e623bc306828f0ae6316a71ac6d51c691d6625c875917b548ae2a98538a45304f421652278c6618ac08480e8a44b00a43305223948e1f64520522180aa03a26a2c6d31a89487e6e38a72a43b4864319862b0212486e2ac8660a43315ec2a785c0a42f3164319862b02121574330521583a20d0a909c429241d484642c890ca41f216c487520d85462192905c4d12413142c28685570955481e3e287bb1c35481620d803ea4070a541105201827a) (ReplayFast.packedGroup 6 0x37be62c8cb3161a18c431594551bde198c24a945787ca5102a1bc04f286d37be14f82a30836242424a87531bde473e6a88e1b965e386c37d8a749bdf00e46f793cd0ea21e0c45f86ef227600340169445009e473aa2ac2950546514424a88a90ea60f94481940c965f2a845578b2f1565514e70d88d29bdf12a425680091bdd514627c85570959513e2ab88a8a88b00ac01683e2a79b13ac24084a89ea3386ca228aa0996732cc0058f51279a1bac3879449289e00fc07281410c5e35342968243094a1ef43bd878510d1513e17d829f289b08f40c95449884a50ee213803ea79b3d44659800b092a316425484eb28764f32a22caaf0f8e2acaa1dc141007e109481b943aa88323cca1fcaa3156231f455a543b8ea60f94889940ca79b444c17d83e50c5e18ac07283a3117a22e401f8bcd054610940c98e51032a51127a8c00b000e4f3445e8705095631640158f510c554f36659943f09f213eca20870f0ef61e24251878528763534a23803f279a0504a23803f02720f94316944914fe512e47988f127f220849fd54499182511c01f9385083a07940c987b7205e50c4499544785460a6c3de543ba876511c0a0803f179a0a6c1788192a88f18bc06c803f179a0a6c0c988c10c555106659943f09f213ac005849509563164a1e802b2876001c01f80e905461eeca208631117239440ca83e5288b1d4c9edcd5127b5510e49488a8a7b71bfc9ed8aa2a883001c074862f007e0a541518903121222a4728819f0f1d50fe00584a9094a1bac387802b0aa250eea1d943d828204e4317543b800e00fc5e680e9053618c44608192a87310a401f5437820a03a2a1ac19f032550b65558c6f14dd504e3a9940a831723143a8818b118550464618193118e0792659ccb3007a00ec005875328261bac38794110a4a14cc2c3857b0b0a129427d877b0f121e14a16843708660bdca12542da85a1b1485d892126b150ce189831906d2497a9acca7914f629dc5088a7d149e20649ac542da85a50c67eb88e8a85b4ccc0f282f1285950be53c86db14ed50b6216800703260924014826901d218b48178453062550ae5598aaf143a28d455494299032508e36d91fea52f4a5c5095333918e1064999541d94f2323c53b54119966504c01d803d283a10dc17b84330e1e1baca0894230b1a1eec96b94278946509698b941f86ca0c4a96bc2f70016129496b941ea8470bdc387803b000e5086317941ba83603a2a0fc193005a0922a08c03b19665074a09800b000e0f943c284a5005603a4a08541da8261c3c659803b000e1a3ca0a862b01d22304a0dc1052833041c18c5413996600f401d8c59000e002c255802b01d2505421b84a909d600b41f294130c5e18c4342858d117a22e493b8ca7166d505e474844d11c15056347862ea82731641f29405282318bca07c66327c95036331940b91e638e2a04ca9d15362994a03c4b9192d500e5b48aa89c7338e455b5401a7aa23c29edcd5111e21bfc9eaca9d10562a6a9e8c91d0d8932ce9e88cb327aa4fc49e88cb327aa002c3c284a50aa200ac38782fb000e18bc1cc93fea7ab1e14347884f27b532ce9e882fb007a002c2558c59095200ac01685570efe1e2c65988bd280a4f54342858d0c4a50040c2903707560f0c8cd54018b1a0bec01e800727fe0bec1cb940103254f5600593d118b250143a98495095600ac254877f222635441f2862f27aa0e6440b9407032a23c4a01540785f6001c9ff54058d1e213c9ea4cb38c6218ac1cc86850d1e163465954038dfe2a8aa00c1e5081a40dc8cd4cb385f600f400388e9233610344658cb327fd466e16a919aa7ff00f401d8313063201b47dd836908694ff655b866f152d4fee3378a90a7f32ad43378a94a7ef1cac25c8a68a7eb2ad45538c8f15594fce55384b914d54f5e0f281929aa3354454e86db15354f469eb93d127e3198c9f7c3e527cb23cc53f53d1a7ca4f5c1f293ef09f613ac27c877b27e214cc9e88b3794f629fc4788bb9166d4fc6889865d0b1d4fbe38786eb27ae0bec00584a527b61544889862f0cba0e8c3998192a7a31b14363845927a14fb62f78a98a7d723a447083c912614f9624a8c5927c94fa65598aaf195a2a829f3c66f151d4f9688993d8a7c7232c46153dd86260c641ba806ca7b329d453c8c7d14f54f5e34793d727b2149496653d98c5e0e6447453d7a7ae1c3c375868f08460bec01e93dd17a24f643c481e503260e8c317862d0b0e40ba9ecc70f0dd60bec00584a50f26154431783a307324f629f0cab314da2aa46038aaea7bf296c5268a57180e29629eec70f0dd61a3c209842305f600f4480893327b613ec27c877b0f12128c36381e503260e5c11b802f02160c629edc70f0dd60bec00584a50aa2155c317858f0746133439c8192a7af1a3c9eb839918b218ba9ebc68f27ae2f443c7878d09f213ec362819f05f6316490b862f117a0e8c9ecc313040e064a5e8c8c517a14f5e347800b120231649eac4ab0952155c275858ea7a72acc5578c7d15414f4629292cd12594f3e1e9802ea79b1a2409986c689ef13dc9e5c55709494f262a28f12a78f2e4c31553c5805e14b47265257a21e495a9e1c13d026e0eb29e0c13700aa02429dfc92924994ef63ab91a6a2d3174c8b453bb87f20fec5694f8b835a0dc418d49cf924e3e2c4e753b98376)) (q (ReplayFast.packedGroup 6 0x2cbc3878705196615743a98c4721ba13f427c877b0f121e14a408051161219349f88c3b1702115c229827906260a6c178824ca7e324c45af40518aba52a41a493f102261984a7093170626014499354e188a2114c36653f18692111c9f89326a9531574a5481130cc200bca6f942585da5092a6fc92d0d9a04cc92f8433053e0a6c14a8279060e536e03394d783260032a54c55d2952193ca6b94bb088d535e49686cd0266532c0b654a98cc204541768318a90352a4a40945994f229ec53b8a1128b2289aa59c91b1875520632686530aba10ac20c88c702e252cc46085d5290201b47eb94c986d20c4aa40c3e5290229ec5398a1113f24bf452754a98c6a52a432794c929ae536c2ea806d29be4936490924ca9bf50aca6794dd9ac6317453d54dba8aa50dc3198d4d0b0e00f421689210d9a2434228844b29b322ec18954d78c6a231ca5988c10baa5356036836929a70c4c1d794cf91aa29f2a64c55d2952193c0178635299250aca6788c12041533ea2a942b299e10b449086cd08a2112c18d54d18bee27e2a67c29b052a53366338278a9970da4a3a54c988324d62a59d4bb118552a62ae86610226042408a831911820bc417994790c654fc61798446965f2cbc65994b30c324fc40a0855d188a44ec00594a8a98f0bcc02f4e0d847200fc37a8e0ca8df0bb4a3754c5949228d45548f331439530e5208b9714a9530698b8314a6db0a8c9b64d4386ca350a891d317224552fe01e8436a97b1b443a88d50a9770bdca5cc2f90019515e2f78a96a8ab00ec09c8d4d0c652cbe659855d092a31649e69451188a44ec00485d31bde2cbc3198753297205043318b09297600fc219858d28ae0b44a2a54bb82821934a3b54b982822c2448589090d1e00fc5e6829b052a1d446a88fd704f252de0ca940d8dfe29d2597ccb30aba44ec6229451279a31641f284950ea62cbca0694b2a827198c1f29412a96732cc62285d318b2529600494219bde18ca9b4cf5111a12cbe0048def0ba618d43a986330282240c48589090d1e2f3401f8751052a35444548f5111a22cba6f7c109027203a2659cdef26d21c14a239421196652cc0a09461294a52d624f800ca94b52cc0a094211bde4da43829447293e5292a59d4211bde32cca58d169164e0032a57d10f063152966de94aca6d350846f78c59294a4da4a56c7bb0f7e22f41d18630a94b18ac31788bd07461f02a10cdef28421c14a238cb3294a52ae0a094a99c9600faa53c141007d52966f794210e0a511c659916929460034707c5d51c1e00faa51c139001a17543165417a93e505c25254219bde32cca105493945a0d644fe542198b250f49f8803f161a18ac725858d227600b493b5417805a49fa9f8c2a31cda49da6f7ccb31bde505c9f89420a9070034a30c03f0b0a44e2a2dc2f50ba612844618335222144e62ea9138a8432c9ca3c9460a82f520c2128b13084a520c593947928b537bea1094171bdd52465588a6f156a301c555548f955e2aa4a038a6ca8fb1e6c1c55427955e28d45548d3b14391d7e5588ab714de2ad4555875f153137bea479483284e10dc01e8d4d19662c34a108def0e1e51f445d8631286e111aa3eccb31bde51f4a4793f09fbf1b6c7ef547d961a1c14a3e5119948644645055427a842520c6f7870f292222e445d8335284e527ca495491a842523c6f7870f2946198c1f282ed26ce0d94189858d0afe0ebc224844d1152524453e54a3a842520c6f7870f29462304a4d54a39bde1c14659947ca94317cc530549f8aa2120c252549d94862084523549ba84a0d942a89475286e18baa47d4211bde32cc20d94830e1e1c14586948f11762424315862d0aa25266a1b9494a92f2a545488a93145651645095495a62e0c62a47d483162651f2a10d483284210cc01e8d4d19662c341a48def0e1e523c19a94938c6250dca3a549191a623cca43548fa84232cc6f78705161a2e341a4548d80d2017aa45c2ed22ba0d1aa01caaf28062adaa44ca450f92291aa43cab10f922ad2a42ca7914c229dc6038a7aa84350844848def0e0a242ca41868f179a51b43a886872882353448188e119662c34461863100b6031c38288c305be0f945c6842d052a0034454849f27c228f41c68d63076a293452b8c0714b5520e01d8d4d2879520605e8333018950866599421161a18b431581391a9a51fe01e842ca84337bc3878705196610ac463947d11821754a3c9420a8fb230c316862b00b651e27efc1bd1fbd51ee49788a90f1951e6241800ca8ef00f434c547585da0c5aa39caa314de2aaca38c4b917b551be1b289eaa8db13aca34546b875e514aa34c4810995519e02a808aa8cb29145208c7d148d517e1ba8314a88313e42ab85bc9bdf37bc81b94411bde32cca2f8c5907ca12543a9940d164e5186585862aa8b306f457a54419bde3164a1e8cb307ca125401e8425161a18c431583990cc6518447394592881518624a8663282551765278353144d37be62c943d28a232cc24a8def28ba517c219803f161a18ac331858d28c2515aa31c2ed1855518649294550892239aa2fcc59287a516aa2ecc59287a0f9424a875328ba2c34a06862aa8bb3164a2dc03f1bdb1a3c6f65455924a22a26f7c03918b232cc5868def0c5651543318295054600f4a2883e5092a5104454945992461a62a2ac90311c1) (ReplayFast.packedGroup 6 0xd94a908b14aa6731142558c590c6200ac0168e3b244204ec0038699007a16340f0919b06ca0d0271ace351c7154c64778b152a3254864158861155138d6a908e3511e554be71c952da81638d4a95ca4907fa28d271ace5b07fa38d2a92cd512a4954a65248a35140a0b841fe8e5d163d549e27d84f90d89549672e9119284e396c1708cf51d2e548e2ee88b4aa4329245548aaf146a547e4158adc9c6b38d45204e5b9cb628b271ace351489396e5188e5b1c615476622951b98b218aaa8cca4107da2952a8bcf67094e15743155513a7f62ee45b48a92aa2348848a854f39056344258aca4507da2962589c051092a1d4c58988b920ee31142548c9b0efe1e2c58a8851161a243c48f94f319665152a79c8c111723ad40eb834b27ff0da48704b139626311464d4b13895213ec27c94f327fe1e2c589891f242e2c54428950b859622a2a7bc691007d53ce343891d28b731143624b1396261d4ca2a849519650e8631a83a0a8ab292450e8a3514ba0d5c1f394c4a7ff014458988c720ee1a4434794211b7b1bdc0c8803f031a2144487889f054932ce53c886114e92c4e3bf84a88743530c46a8c611ac50e561ca882110362a921cacaa710562ab219ac6850b1d01460288cb30aba18d41f283950ba6120c2408dbd28aa0cd4387849f07422c2432683d11e06545401f93ff0b8a2c4c498845704f20e8c319866329e52c4e58989010b1d4ffe1ca80510ba636f4a2a83350e1e32cc1d08b0907a254542438c41193a516c21a43a1872a0cd424f870f00a2174c6de9455090632cc2ae94f72a16193c01795110012193c01785d32a26545401f86850c660e849ff551585360a5413c551387ca0e64a078632aa23193c2e98009084a104c589863307460e641d0827927ba0b6aa85c5d30c6a0f9433080df0c66198c58994f2a9ef0cd43878051072a174c6de94550902120c659855d2a22193c01794f70ba618cc1d1839904f22284a855511866a32cc2ae80510e1e543e330811329550cd60288395066a36f624384830ba61f04a238acf074618cc0a08dbc866b0cd4a86c49527b12c4e2128b12aa130bd489852b5835209e219ac395090e120c0288cb3256a2c2419a833d84761f0219ad2b500a232cc58486530c9a1574256877f09fa13eca288395090e120424185d3092a515462083d12a12174c3a9950d086a002421082f502e2230c19a833d018601b418a550d87ca0a6c14a950d04f14ad6659855d095a1dfc028839509061204a2895090ba60f9424a8753256a485c319864f01ca0e8c1cc802f15e6542ca86c19527b5542e98c827926da223ca09c58f007d4ad6028839509061204a289509090e12540a09413288e4ad45675509884a109c01f868f109e163a672caa3156a339455b55078cde2a4aa2ac14128a954165b493fa9ba71a3c42c8dd2a95f210c3de54ab85de52ba1caccb300a215746228c470e0a1c3c3bd8785072a52ac327802f29e2540ea23823b29f31ef43e0853310d153c61f294e8a9db0e8c31954e3827a00faa6fca310f9228caa55c55d05de539c888866116be114c498490b96120f4478143959966311462387850f121dec387870500a215743a9842508260b6c48594f10c9e00bc11d83950f7a1f04483861d18092cbe11b800c873f206465a4395873e0e5413c490b88465162028ccb3165e1c1402894471216002ca5594029217242c0288b2f0e0a511c3878cb30aba537c30e8c470f761f043bd878510d22c34a5f8239005e193ca7054df996643744858051165e1c14a23870f0aba311c27c877b0f0a540ca7c864f0c9a00bca76942529be538aa81c6190f7616344345501947e2ee452554f98e1e1c142ae8c470ef61e14a7094ed9196534aa70c2ed284a539c49894ec9217014459787051966538430c890b0f7553860288b2f0e1e1c14659855d280653e4327802f188e437427c94e10baa18743e0823900195386a2394e0a9f72e5c52754e1a84253ec216924d262e5384a7fc313063653f6179806ca9f704cca6988fd0d9953e6659805129f2500e2e99402a9f3014459787050e1e32cc2ae94f1a9e2534c460861d29ce1eec3e08661005e24041348b6ea9eb0d5c58e54f1917623f4a7394eda4e61982a69c8c31c564e8aa10c8c71719500e004853528410146a768b2f29a6127c0058051028232cc387855d29e2500c584864d0d3200f4219824d18762e0422b8278a80700240a083e529ea1e4ca019491069210dca258371262e0a5435786b108e553d600483e5280653d2a7bc6850d5e1ab49b6803ea9eb05041a494bf086e1a6415182950d5a510aa01c63505da539ca0154f391e629bc54c8cd3156953c6a768b2f19660144387855d0282185c65f8349297e10dc98b869905360a5413c94ef8c9e00baa76cb2f29a6127c240805102821c143438903121624243478bcd007e51043a8936d2909534e028814119662cbc38787050aba311c3bd878529da534c584864d1fae2d7c498942508ae10dc14d8278a9a7185c31a93291186232c19a94d2a9db185c48493a4a9d329e4a748a7ea94b0c64189836900d9014602885d30906529465954eb888e4c5c03694d586e60c4aa01d4d5280553a65b48a76a8070c646339402a9cf044c08a8318a97f00eca5f54e586ce51d2a71d475066a2e32a54c07913e5520698b8f8a80a3))) (q (q (ReplayFast.packedGroup 6 0x28f46a88ad110ed4afe01f8e5100190e266728c4507123cfc01d8d4d0a5a50c2666c07d1fb1330e2968fd68713330c1c492bf19ca3114253805109563164abc802b005a18ac318878f1a6203a43318685000e49fc45b83db2aea55321c4ccc319ca129c0288ccd0f1a13ec27e83889c6b01340064389988a12542558c59005600b431586312a8e34c407492210cc6551406380070d1e00fc93f885b116e1efc71a88e916e208941d78171017a2aec43b8a3d05c20e247bec3e7149d21de9858a33145628bc5168a2313e24a9c0a98876999b55e4661cce5188a129c028951b1efa1a1c3428d4d0c62551c255803f199a00ac3c780e92442330c46583672701333625584a9005613ec27e87831a6203a4910800711c2333449386b9017a559e1bc89ea9efb3394622951b0cc6129c24a8f7d0956316401586312ace03a447088fb198554768cf943e9efb3df46728c45094e2384474951787b224c27becce5188a546c25380510d1e3534318946d118a12ac254803f005600b43c190ed10be34c416e8e5104960a9439688c299cb129c02884952ae2339445e85d5188a12ac254945118b200ac016853b09f613f43dd87c12b3249fc0c48f611efa44d634495769efb00ec86685d5118222e47be878f10d21a44488862f126604bc09b8fcf226a01b27e7c371062d3df640b84d3118222e43a988531efa4f6caa8862e9efb29fc477959511e24fe4a9587d919b621e438088d30d3e4104080825f1ef93d8607492eb0b1a18ba672cf61188a339434495170c5a13ec27c8fce99cb129cab88f61257e311402887532a3a1a14acb878f007e566c45b88bf0cc6125462c863128ce3392acdc03f18b256663dd829d0f81565eabc9570ab2b290456e8a2ca57f3114343951a9ec355c42539579242e4afcaa24ce59ec23394ac9d57b104228ccac8ccf5148d55ee5218cf5145d3d864778ce595463d846725545988a12ac62c802b005a18c479f8e3b000e38bcaa252bfaae255ecabc84a70f1a13ac90b84f91ba601443a992be9cdb216c736558f8396064aac6c85b2ab2003295fc691092a31142558c59005600b431895471c7634c401f800710b649fc3df86d1116e4afc4998371296e0c5aac5c19d0325562601c88692a85561ea958b78ab0b00e4434558390b608d43de5581807e55fe071800caafb4ef4554557baae2129cabc878e9b7323146dc55798dda37cc62284ab18b200b43e08f3f25d649faabbc62f0d8e04bc0745575807e519e0e8834306960dbca33557390be074c3a85571894e5432ab7c1a9062555b649686cb025e05b2ab5c4d514b555a618a820f0631559ea1f9525872a23baa32c5871a994ffe71c919f9c825192253c4a7233e3114a9293feaacb0fcc22055639496297c51b956185c20f9c1c45525917a54948cc53ff894e467c6228c9b2332222c49193feaabf28e41f98a20a7ff31142558c59005a18ac79f94772649467e253805127fe22f446085d5188a12ac2548c59005a1dfc3c587bb0f8238a493f8843111e21140c292eb233e55763449526a33f205c53f9557233e11c40af8d66a33f205c1b2955d1482282c521919f1441557640b955b91de2b743378a2aaaaf00aca2294a52aa7362451e53ff988a4ffc62c8f3ea7ff554c9ff55458f7e51dc12253ff894e4ae42538f6709f255149ff9556aab31bd497587bcaaaf12ac62c802d0c561eec3df86f5048a00f416594430d3155166229544aaab1bd411c87c0aaa71e2c254554381b2038caa1802eaaa304dc071834b03120032aa2d3ff2a8a3164315954f8cc655366c38a7eaa8b129c0289544aa97297caa4cc6b14a5551e315953d0c613d9e7b3879110823312aa2c4ab18b200ac016862b0c6204ec71d8d312442001c95c927f0f7e22dc77a834aa7ff3114253884300a22b8c25484f927fe247c48988a90d2254ba9ffc4a710864ffc45b8c590f75550e76f800ca7ff01442538843121e4ffc45f952598b238a29ffc051094e41dc34884a90f16230c37a84ab18b200b4a22863103623986a1b83189c6b316401f87bf0c620a64910834a96272aa46318a6c894f014424a87531626129c45e88b91182175462284ab0952514462c802b005a13ec27e877f0f1638d462088e111d2248c1d78e610c5e198c53f95250366361c9edc8c111720d2c9ff83429cc3031c07492210072003412495431cc207940c981951aa24f6c37f9518aa870d2c0d98a7f2a4b54846478a4327f6302452b552195262c545dc4e35805a00aca9286631c6a548471c554186860034a9fc1d7007d54863319521068650760d9941caa4b18bc0749221007600e4097886b0d8e38e48cd8b89226e5492a9dc3fd144d129e2538c452a3612a43bf8b132a7629faa9ec13b286d54ee33188f311de3104a9ccb152a6720ac53b4e61949628dc52f82e11cc1333646488c30e5a0d2a253cb130ea65474a9984a709f21dfc666553197661ca2666c4950d121a1471c866328e624a4666952f859600faa39d5312815129e589951d2a6631140288495094e00ac01694732a5d54de2f989f6aa5f198c3a9952ea8e71a146a686890cc61d4ca9b87910c6238ec01f80070592074412582a5102e23bca395537919218c49108d31007e54d60ee834aaa6754743318b1300a212543a984a909f21dfc3c595331c695486a0588ef27aa) (ReplayFast.packedGroup 6 0x1294a0b87bb0f82566401580071ec200ec4344623ab5a188aa08c1071a61188e18694452822188a7f3d5b1152e29747f38ab6ab63361c627ca4b189e2ad2311d4450c461292627ca5f25de28da311c389125a17d496f830d09f213ec1c487052a4e1b3c08688cb07c609a43e0862329a517d6186870500a217d462788c9262e0bb41b2855106861ccc3dd4c4f8bea0c34387870500a256c43c9931707aa0bb4a7285512a8e1f0493f88b90312313aad8c5f52b5b0c34ad5c4a3262d569e29986850c5555863de904b29ad41ce46088b92a8241cc813506d8d1241b22fac30d288a17d4a08c77b094917d61c485f525bf29fca258a4f1fbb0fb451e45f5a88a0e24496830d094a1c3c382805109f613e4a9386cf0d121a1408683e31f8a09a4a6583690f7a027c825834087130c343828051071223844748c9b0bea504496f9561020e34c446188fb1fb9568651d8a43180e291aab0c62d0c621a3c6a65411861a0e2447488e10e0a504447f8bf10f7550462fa838911d23f763158bf18aa23f5a2fac30d0712238485d88e900a2171c45c85d50bea2fc48698fdd0cc61a3c47f946d257e3b5494053f3996e27fa8b3ca0116d627fa813c03f2b4200327eec91528ca18ba5f8c8b9061a1c14028907d1daa44d22fac30d071242ec55d85d5118222e42e388e9075e326ca59870f0e0a014424a875300721a4496f800d05b236e48138793293e1f0431782250312031caa891670bea0dd410c800f14c22fc453d45f59fba29ac5018a3327e617d27eec4a714c229dc7ee89f8a2cf28fc52995611455409e4748ed589463f5a4ebc9f91422275c5274389861a1c3c38280510ea618241c4803902321a44ad292df0f2e36e481388b9118217544888915001a205c0ba94110d3a2484ad584fb09f21e2425186c705b6569c0a2815d0262064c01781b303ca093c13c8345075e0d3476a8ab3143a459c52e4ed59daa282c523916714713b5646988d50a9629ecad695b10e4e1cac45884bf07220e34ad782871da956c652b9167142d56be1c8838d050e08c2ad6c0f71e2556ae186870f094a1e4c015944527b9504601c830d0e1e1c1449994110f12128cad38193284a0792ad3c7b7047218bc06c802ea8230c3424a8753094a1e4ca4f802b0c5e4884097860315760dc48f880c3001e298453d8bf114e5409e02883890d220c34ad292df1b7200e43878705204e18b42a880e32a8600343db95a7117650443c484a49a332acc54b8aa91a3229b2ad4c4b90e55569e1c48051061a569496f870529a54b7e348803900761c3c3828d4d0c5622e446085d5122a0034432877b0e6612940c9802d25bd5696348803b00a241dc45c90270c5a15446a688432a85568e5128a33145e301c518559f9086244aac6d58d007d129e5128a2b0b42129a5e3c107178d526647f846ea747040c23744df944a318c51744a7944a137c5174389861a1c3c382805107121a1c25388b90baa2454672928f0c5e161c01f528f81d200ac08184a509f613e436344a787121a1c1868705094e18ac316949f286e13ec27e84f90f121e14a9386c71242040c0b692211a620304461834d118e5264947942a87130c34028838911724e8c83e803f10b6556458653a39576175446088b90b8e1c3c38287532746198c347946d2b3e003401f8e531ca24a043c485c70bca01bca2c95a1918222e40eb834aab3f1e143bc8663250329dc539928114c14e8e2ea88c111721c3c488891520ee24cca32862f286e03a40159494a5772a4c57a8a9099cb23047298b0c87130c343878705094e0e245718ce5226a1e2425193a31176231ca4c89052ab2003401f9583005e567495d50c582224312acec069292952663828ae3226a128c316949911f2566eaac9597005e560c01f559781ba00329d1c30d0e0a0e2457188c32b2e566c47f95592745566e5718051264e2452acbcae300a24c9c48752bba8aa4aecabccac5251d4aee08892bb251f29ec5138a4f251e28f2a4ccae300a2244c993c85b007d337e66f862aa26b527c7e7d599007d3396382878510865564a0b4389a6520144186838919ca129c3878fcf094644d46a6868f293218b289ad54729293f3ea4f87932a8e3f3a672c4a7126655c43188ce500b64c9a672c70f0e0a230c4638ce5226955c66a694650d1e244a89ad547063133961d79445094a1e24281942a894f1c143bd88c5293e12944618631005634c21c4c30d0e1e1c143c2949f094a18ac31895470056155c347803f1a62214446188fb11520b2ca228318861b129c6728c450712175447088e9095612a4a288c59005613ec18691352a2e0c346728389117a3164ab887c1044a311447483af118222e402886910c5e031caa89577947a55161c8951d85c2289aa8dc6ff0df61f749c0d36103353df652d83e7146521de7be8a26861b0e24255802d005631642ea88bd188a0c343dd87c11ec249fa186cce50712316462285d5095600ac074862f0cc623849e688c11172129c0288495061a1a1c493868510ee1e3ca8e8b7186ce550243bc6630baa22e495f904b27b65532186cce5188a238447484a72a2e33941c48c59188a1754255802b01d218bc33184a909fa13ec47483af11c24f3446088b90b8e129c02884950d1e2dc447f8171257e21dc036830d2a8244ca43bc78f1576179403780bd22a2)) (q (ReplayFast.packedGroup 6 0x44d676a949f094a00ac89a8c4114fe5416a908a3d149e0fb4a828c08a26b52441ca87932aa223bc331862b0c5e22e4460951096e30e245f8830d05f223844748ed500a2248c3c9865d0e1e527c2528557099a0cd4a48955105da53941b39547117217545b89151010e42d25f8cbf1061a1df43bc838905f223844748ed50e0a0144a8b88e9075e23844938df3293e56e489a87bb0f821a2440b82250c5e031cab194f39b12282c5238a3914420fcc74f4bf1861a0e2417c88e91daa1c145f887872b5953566048ee711dd2fc647088e91daa1c143c98bf11c51526e7558728a8eb01e474b4fdf95622aac50f8a6f1fbe28da9e3ca4514323a64518534b8db61d9a96fca91147e53cc52940a38686028c1a54fe78bee54da311ca3b07da29322fac0fb08890be61c4830d05f21de43c286230bea527c252802b14fe13f433185e18c5e3f9c07444fd91de54cc53c446591de54e447942f98c4617d41c4830d05f211942f08465094a00aca4f84fd0e1e29fc72086630c5e50dc69883192a520c5a89bc6631c833904aae8a449fcf175431544fd88ca1c3c27e45e18efa555a27ed49f094a00ac2ab8fe70ebe24b480186c50d9618bc30380af017234c418b446589461c3c96f931708ca0244047805729a91196251877b0f124dac98b83950e1e1d4ca4b84fd09f611940b5913688cb4dac1ca84f909f61d4ca688e5d11de198ca9386c722322b740a28465146628bc51889f10636335c2f0934aa6d72ad45588aab143e50a451b52df8ef624b496f95772a4d409e92f86c885f30c3402883890bea188cad082f90efa527c2528557005652441ca84cd0cba23bc331862f0b1e48849e38bb18baa409a17cc5f507120c3402887050e1e188cad082f8966f015400642f98f26232417c8b3705da0d945c4949b28ea1a642c4936b1c692cde252802b293e1e4c46495b117610be649682f9166e29ea17cc4a50aae00aca4f879311920be4ad8d2210c5e1a14a36803f03ba4e64672863085f3232417c803f0d0a52ec36286cb068a02e430342f9938623240ee800d05f20d2aad0c3890bea0c3438784fb09f21dec2519425125a4b7c36295778cc654943af46238bea0e24186870f0e0a01443a986230f0a1de43c395769de73bcc5255589948a323c521542d95622aac36d942caaef00ec6a68039094a00b42ab82492aee0794ac4800d01c618bc3318a7f223233d4477957b105628c2ac4c19311823cfaabbd58920da2e24abb558991723cfaabbd4bb007200b4015803b10d651148cd86890c5e038ca52556194860fb452b46238bea0e2418680510c45555ea489551872a568c56e92d7ab422912836c13f2aa12cdeaab875f94962adc52f948722dd188e01d8d4d00721c3c38292d720da1df43c484a5005a155c12495612aee1d7c1ca8b372b460ff431155778d12058c31780c701c6003479f88c10326081c1028469075e5244ad18d8b1479554609b862ea0db4b5c01d8d4d0e1e554425285572ac241b453f892b007200b416b95770c5e198c09a88f308de54ac1d78502aaef24ac01c802d05ae04bc23784712a530ebc1b985032a5141b6344906d0c5e031c79f88c10c0e29fc1b98313075e28f46c58a26aac324b49478fe794fe3f9c9fc9557aa42206c7155551a5ae1d4c27d84f90ef655448368a7f072a525e6359496aaa313e401d8d4d2aa14b5e01d8d4d00721c3c38295570f124b5c00685d51e7d555e01c870f0e0a555cab0879325ae232400680891711558638784a32849555e01d8d4d00721c3c382955725ae0034071862f0cc61a2453f8a4f2a423024aaeccaf148d555e496877b2aba4b7aaa8c92d251e4b7a95bd2b7125e505aaa5c6b708dd505e9d687bc9c57552c688862398d628fa2fac30d0bea1e141c4870f0e0a0144a4f84a5282e1eec3e08e29000e062440b888f108a0894975818f0c4638acad88a7f075e55da715d55714fd188e79f88b92aa256dc1a545f587120c3438280510bea188c715877b0efa37cca4f84a5282e44d43dd95550aae205c80d95612b1224acad8c46f026a04bc3175589a0da058c303837308d15586aa98a7ea51f1a24317812f0d9538ae1c4830d0e0a38acad64f61a126084c2374e2b8bea0e24186870f0e0a01443c484a32b624a3c49595891ec238ac840c533210138ae028830d0e0a1c3c1c485f50c461e24ad8928f1256128cac48f610d3238aa9d1c235058609e274cc2e106ae3a62715c30d07121c1431688cb1186016e02d8e2b00193d8646085d52622558401e853320fe38343dd87c11ec218bc16b93a2ab1300ec01c958910d2385c237815b026a00bc3168edf26214a3e18683890c461c1494788cb274956ceac988eea51f56c427c84fb20da0c3438787051182175498895610a661a14947862eab630e24ad892deaac34bacab055b187120c34311878928aa24b4a9386632b61188e31195b2ab774bac0c946238c460c3438280512b7323246f9949f282e44d43e082f713865544adbc13f0c5d41fe299907eab6b19bc51f4ee79dce296aad9c6230bea0c34387879328670bb41b383128c4717d41c4830d0e1e13ec27c877b0946509496f892d0d9e1b1434482ed286517d61c4830d0e0a17d4311877b075e527c3dd87c1102e089453f9577aaee2e4c3175577818e55da311c389061a1c1431195ada93e) (ReplayFast.packedGroup 6 0xbbc81b9139120a13ec27b84a9094a1c14387802b005a45b472987790efa180c30382dd2b7a3ee4496800d05de02e43658685230102e605780b926713ee67dc91da9ca7241427d860300a20be4aab9139120a13ec25484a500561c3c8b6870509ee1d4c8e787872b5a501400682ef0c0e5074ade8e532001507618c80b506255036a478ab69ca71a143598e52a003181cade82ef0c5618bc45c839d0326400401e81e529960da40528344a003064c0d9942d27a256e452c8a69154a2864518835d200212e44588766a80b1a1c83b93cd917218aa8e7d03722720bbc3c993dd2ae20ebcaae4dbd9c362bc636a8a78920b24142548af10efe36f4a86518185de1bc401f81d9047a0a941d6872f0c4a230a6dec2f900a2555cad64af1920a0be4a2884a900a2555c3a98af1239e1e2c6de8495227212ac0069113005a00ac9e6916d222640dc8c09405117a18ac34c858d007a466aa02d03722264604497849514ea38e489c82ef1ca65014a52922c9ca700fca268e53052622a2a02c3af222638e401e919b102e1634317839d032606ccabe8c8118d62a4a9e8c03f03ae51328c0c03b007221ac8cd4dbd920a014417c95570ea6125489c91cf001a444c6a8945105de5014ad295a10c5650340ca9181116e36f28c0c03f10a20bbca268293115223ec4614af1920a0be481b945109520144aab913905de12543a995bd239e1e2c9e88af1279a460445b88bd0dee18ac0c68a751c721a14916954106960da4a9c53cd9aa252da8c0c49505f20144aab90372272241425595bd239e12a43c5945115e200ac9e693d12b7a44e417787531c7246043158685001a5074a2651818ea64f4471c913914ea0bbc91694a523020032a9fd1b515f148b653b8a1114f248b4513518185de54fc312918127b554feade862f0d8a0e744458193066a54fa8e7c2f900a2555c48284950ea6473aadec0e50d1218ba96dd44d039600fa8e7d139206e55c48e7528f956e2aac55a8a1f14be2ac4a43839e920b1c3c38282f900a2555c89c903705de2414767877b094a00ac2ab916d25b64a3cab882ef2aae1c143bd84a522721c3c015916d25b6558aab2ca4f14f230446578a32aac729fca36ca791bc329ec40d8de0a51f1c3c767892d0e0a0be489c86c5251e1a14a36956311861cdc006944da89a00faab1c8b9257e339401f52db918a476c7dc893317ba244496d885d29ed3ee646286871f7218bc9319388920b1c3c38282f900a2555c89c82ef0ea6558c3c284a5005614ec8b689052aca56b4177837b0c1229fc27e866327f618ac2e38b0d02ea293c53c8c8f192e2da4639882b0db606cc2ba812b07ea22d40c98ad3044a261c17587a90002146aab2c2f905de0144aab956322721c3c3c284a5005645b448285570f0e1c14ad695650d0a1a24006803f047a0eb40c9862503ae4f8aab2c4cd227245b43a9862b0c5e1b1c36280e5028a05b444583352aca027c53c8bb11fbe56e653b8a111a76289aab2c2ef062e0c64a65834d075e0e74ab28fdeab6317cc5335565ab625594adbc1b329ad55966478a572aca28baad8ca592aca28c2ad6d1392ae145b617783c31f7645b2482d5a50f0a12942ab870f0e0a0be489c80512b42230c31589050d1e23ec00688a9275a00fc1498192ab4322e458690770d1e189459c803ea7a31a1c9e8558d90864f12ab1c2f9206e1c3c38280512aae44e41778b2f0f2612946d5802b0aae4f741d795632b1a55c453f93e109fa37449fc558d925a1b14331868514fe5494abbc7bb2b3221a2ab1c2f900a2555c89c9037165e1e4c38782ef094a00ac9ee83af092a1d4cab18abb2ae2140c68c5571a2260032ab1c0512aae44e43c9870f05de4f741d790370e0a1a1c317839d0f82557653c8a7b1b9e29f2597c70f05de128c88794ab074a2f045978ab8aaaf0bbc2a88c59221e1c3c1d28bc12956039c55c823728f154e6836808a9c5b00f4716553783ba0d0aa99ce3520e1545e50b8cb514ad437652c8a31154a0d3c50c44f994962aac50f8a5f069e28da186c8c10c623cfc69842f9861a1c3c17c84f9188e1dec3c295170c9a15745af8931284a437451e5517861a0be427c8c470f121dec38787052a2d2fc61ef8bf0aa5320946a75517a966194c5848a4f147a0f7c5f88a7714220d3c51354dda6520c6227cc2f909f20c343bd8c4689f30be418684f90f0a311a27cc4f905f20c342ae86350e1e29f451e8b97149e509486eca7f14ee29ec75b8a268d7f298c548895d152513e617c830d09f21afa76ac8bb06311afe2ae870f0cc24ca4a7344f985f24374186870f0e0a014462384eb09f21e243c286be96e3021c01f46bf8aba193c017868716e229f435f86cd122222e445d88c72af2058c76a9571226b39843194ed5ab06374c01f46bf8c6a29f432786870d7e248476a9003a9ba235276ad5831ba60b6c13c823917e23b5447c800d0baa534a76ac7bb122a188445d8319062638d41bc814300ce56325f8c8c705da2e342ea94a496e30ebc1c4c635299d0be6186838905f223844748b710ef2545c1868b7107120be447088e91daa0144493877d0ef20ebca4f84a5005628f453f8bf1197e400c3154bf194fe293c1f685d51812198c006862f018e48844e18d8b14123a7c5194b7187122fc418682f911d201445b89134aa4f291451d94071485))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29e44ae8a60a7ef2e649fb43358736157416185d30c660424330802f01ca120431a9413066a00fc11994cc866b16cc19a541391420b14a09544fa9560bbc13395c4a883210c567543faae6568291fc233282538ee3378cf69a3309a43e04cb3a5a20ea261dca3b141e299c512834f14991ac651f8b9714a50b0e3589477092a4f64358839b05862c24a3b944f090e1204028870f093e30ec3478691007e5214462885f21021d4446e82992b8d30ee1cd82c30c9a1ac49f894770d620e6c161864d1c5a50fc028855d289e002c240849f196609343878b090c2e2e0461d8279059a118c3c98313197e22ec9cf4cb39612186c33191031fa22ccc17a943f273e3462599c3d116651ac6659839b05862c24a3b861b0aba01443584cb387360b0c3268b090d1e1a4448b9441007e214491f46b18cc632cc256877f0d6138e617694a49967198c3bc86b1988238ec1e88bc0858751dc1cd863505861abe53e8a7b0d5b317453c42c3873615741618661022a043c0899477289e185c33184950ea61ab43478691288200fca858cb30cc61ab424380090e1e127c3c38603003e508418d8e23017a0de2356ca7f0d5a12b43bf84fc8d5b1de4a0242c3a8ee125435693d9073618d453e855d0c9e00bc35886af285a014471c8a3d172e293c161931708dd38e61cd86ad28ee513c343864f0cc6570468cd52514fd1ab61cd855d0c9e00bc35686af285a51dc24a8753058a22a440b8d190d0e198c4778e389a3350b41cd86af0d5a1574327802f058a22a442694770d0e1ac433180512932346471d549987361574327802f289e50b416286af0d5a22a43c3849f109a205ca3b86870c36198c0288fd105ea23bc7ef5477a89e121c1cd8619159e41fcacc8817007e1a44331947391de29faa27c39b00a20be42ae861b2206185c2558b052af950fe2c68866a85b1a14344803ea7ff0e94148846aa7a70b2c237439b8172120c2e9839b0c554b6698b941b06320c4c06c837300d94b565348a1903ea280244fd2d50d8d0e6e05c84830ba600241cd889f0c623cfc86988e89ec30d5c5134e3b88ca29fa68cc689262e50b244fc39b0172121c24185d300a21d4c79f8fcf1ec21a3c343803f113e38ec49990812a1a125424f8ac314f6293c53c8a3d25da3462840c8c525b138ee2e984831e7e1a3c01f800b001218c471d80290496040c86993d32a1a121c240849f21021e4a9e9d5c9058e5262840c8c510be1d44abe81b30526077416f846906e60d3463bca2718ee27e244fcf610d1e02e42e984831e7e00fc00584871f9e0e6c00486311c7600a4125802b21a6551c02884950ea6227c659c4ad0efe32ca44fc851090e002c38787790f0e3b54487889f054a50840f14f618172120c2e986310736121c7e795471e7e198c02884950ea64204a278f6127a63d4471c88d311e6358c71895189ec3002471d81030052434c331800b092a3d840d8943f1c820d9418d4f618ea64ffc4958f60a7ff198c342803f058e11a41b593fea89f125402880b90736174c2418f3f090e3f3c318800921a638ec08190812a5e00a4240875328e61e0471c952d125e51dca27552d8cc61a1401f884d2a5a3ce64648f38a8e7198c24a875328e6555aa97c663285a424c3a98e3906ca54b2a16c9290d0a54bc23750818ba6198c840942d2b9629faae6ca37196e281aae5ccbf1c8157261638469040e0a921cdd037073555ce47788f31056396a254c8c52ae50e6e05c85d3090618c406f84871f9e12a43438f3f0d1e00fca20839b05de476a1cdc39b2b5b12543a98cb3996629f21cdc48709021c3c24f84a1005e08ccad6948523b6231442f877d07364e64ae3c29304f1570e1d78278ab5b08cc3878851058a22a413c88fb073655f2254c0b90906121c7e785d30c62037c25495ad0ea61254ae155c5a21e0e92ae1cdbd2b83198c24385d300121c3ca84916d14fe475e47995a1195e4002254c0b90906121c7e785d31e7e18c43318051092a1d4c8eb888b113e50b43bc95c1075e0e741e1892f0d0a00fc15281dd09515706a1687810efe1de444580df0cc6121c240800b0012014424a875305de0e94256802d0362091c14c8751119245b471c95bf2b4238c43e78a7cab7f2954adecc11145956e633184fca30308cc8c08278a3af02e424184871f9e174c31880df1e7e198c2408051092a1d4c84095ad0f020bbc8eb83af221e0f2c1e18557289e213445482930ea22324254c4a91c712b26564940b86a60d5c50644a9a81612a452e8c111469513e01f82d52b49475e24383a523ae0a44a2751d78016091c01f95a504ca0e9445d82f523ae4b6aad6c0b90906121c7e7942cab4b15fc2c688a8ab4329646088a30a89f08cc14e944f005d42063bc942c9f9f174c79f90811f9d55f638288c29a6b22fc3138d349b930bec6e44b2f85f62cbaaaec2d51151555e5518ab110c22adaa85c851123e542aa26c8c72ae950b6331940589fa29faa00ca3107e629627b3c77f0f023d9a96dc5890b1a1d4294dc2fb0de251340ec803ea39f08dc0c9518183fe0a926decdbd14e9400694d8a329f7324a47054e5b94ae0fcc5174e53801a230445e92da965f090c1d64905945a29541f9940089ef067c8ef44a99cb6234c1f98a550f9e296205cc2f900a202e42ae8c45188e443c5e080e7165d02e602882f92aae) (ReplayFast.packedGroup 6 0xbbc2068365224a2b841d28bff062a424c07381af034e01b404f824705320d021cdc39b27e322f458cc7191323069c586439b94ee0e6c593862b0c5a037c58c916c87372b0c1cd94270c6a23544688eeb04c253c459283c305de1be457083a501ce037c310916d21d619840d3853b048e09ec0068493095e325c51887e712b2264296cc52f00194896297803e9f1f039c1d34b25805a48921cdca13152634ec51542c394fe0bbc02882c3164e2c947c742c38ea61e1c3c2872f05de5034028863511aa0ebc161839b1f1d466ea7394a487370bbc00385d501ce18cc8c0855307350b0ea06863511aa0ebc177892f116e22e416188cb0e32069c91681090cc2156496a83a507ca107c478881723354b566ba93aca47f20ac53c522d8c66154c887918197820eac14d8246a2773e8401750d1943228c40de92d48e5f1cbc5938051164a0bbc0288f8fa1d6230c38c85d31ecf069c0064b25964e22dc45c87190c5618b406f8b19835e069c482c02f0a520032397c0510c96193c017839ba21e06bc38c86e90dd653c45e082f981ce0032161c8b702ef06bc38c405181720b0c028849502ee36e4462907727b205dc16180510172231448882f912360e6c46e8b091b722454a32885d20ee498c387877b0efa311c16d800b0582434217cc05101720b0c0bb8db9118a41dc1cd86350d5d0b062e9803f01ca18ca0bbc0b9073605dc2ae8b19095a1dfc32682c105f2120432985d30586120c319800901d204bc2438b0900a212549ec8acf15e62d7c7eb872f04ca099ca70890512612c661cd81770c9a02e416082f90902194c2e982c3090618cc00480e9025e00e401d848700162c242ae80510e1e1de465f8b5f1fae24c496c88bb273e219c579826512090b061cd8177161202e42ae84950582316489d84ad067a2c62160c39b02ee2c241e8864d0ca602e42ae870f0ef21dec78184a5126200248b6417781720b0c1cd855d00a205dc16082f90012174c24184870c66042491080e9005e04bc5928acf15e63d9c397826904ca3e3ca2884ad242e13ec366892d17122416234834d12092c962ae8495095a2c663bf93d8858305dc1cd855d01720b0c31a8c59227612b4255877f0ba6485c53e864f005e0cf49b4417781721de43bd870f0e0a0b0c1cd855d0c6a0144a4f84a50012002c2e984810c660424017817701d200ec01c812f14fa0b045678af30e5e09a4132949908d20d3465f890594fe28f460f8a268583219c65f94fb273e22ec96c4177805e0cf435740b9817231641cd855d0956174c16189050c66031c584913b092a1d4c1608b2523021e3c9ec8acf15e6089413488e312362c6416f81e914ea29ec40b8a3d149e29dc36992a7277a1bfc3ed81772a360ecc1c85181922e2d7a592c3d1067a32749ec42c1817231641cd855d0956174c16189050c66194c004913b092a0b04074803b164a55dc9ec4b25817231641cd855d0956174c16189050c66002432982c101d200e4584913b164a38a45af4b258956002c24a87531aa209345af8fd7296e4c62160c0b918b20e6c2ae84ab0ba60b0c48286331612514489d8f8f00a20f4419e80e5164a1e3c32e858f007e0b048c04b25817231641cd855d0956174c16189050c66039458483d128a23e3c0288b5f111648fc674490581720e6c2ae84ab0ba6002425684fb28a231641618635242e18cc3278b25120a03a409786cd124253ea592c39b0aba02e425585d30586485c3278c590c66002425684fb28a244ec31a8495120a03a401d812f0d9a2c947149576964b1d4c6a88e1b125253ea482c39b0aba02e489d8c590956174c16192170c9e00bc19e95ac894f48b448240b981720be424f84830ba6002438282c30736014424a8753299a194c3268633018e03a401d8039164a52cc55d93f128262454abe886505be29ec5798225284228f452784a707ce0e4aa09cb250736533458480b905f2174c38288bb28262b3c57982691631504e59280b905f2127c02882c3299a52149f8c49f0ea6510448b941312252c9605c82f900120e6ca6686530906174c161863301d200e401d864d1612127c005870f0e0a1574a9793f10736533405c82f90e1e002c2418b090012194c2e982c30c6603a401c9573164a2bcc13488e2aae71c3c126855d1fae4c645af55579fae5292a97cc4117021e4cabb82cd21a1390e7218ef2aa5b29145258a43147231cc51054cd81720be424185d300120b0c1cd855d0c6a0144319810901d200bc330803b007204bca66952d2a5e2bcc134826529f62484237552f90ca244c490900314f9533605c82f90906174c161863300120e6c08480e9007200ec2ae802f093e002c38787050c6a54b43c99577049a29f451e8b97149e0b34a66552d81720be424185d3058618cc004839b021203a4097855d005e002c387863500a254b45928acf15e6223c134846f29f554b6319810901d200e42ae802f0c6a0934a7d82d12a1b4c5c13c54fb94fa5266a7d8a3c866b29cc2d08a60817302e419a870f05860e6c2ae949f094a1e4c00485d30c66042488782ef27b902e624f80b8866b1c3c161839b0aba1e14a4f84a50ba61204319810901ca00bc19a83d11e062274445923f263151de50881bd144d0cd63828785293e0e6c2ae82c3094a174c3198109005e0cf4387875314fa0cd4a09c81714ee)) (q (ReplayFast.packedGroup 6 0x1a402f862d00de198c6c149dba4fe14d44ed4d9f81ba18b24edc00d0baa0bcc9f144e19286273427049d38312414a2d3c6df1fc5138e0dd8f5e89c3138427185430b4d0af653f87850ea6523c32e87850f0e1d4c15e91188fcf0edc1dc837f1dae3a3a15ec7850f0e1d4c15e8a171432501c50742bd8ea61e143c3886d057a29da1cdcab90c590af6a9386f90c124dac5348f050be60e6c3378683057a2354469854b1b3e20dc4a189d313b61f9c01086449b3f29a46888d9f06ca296215eca6905da0ebc1db83b50772358c1b28313032a06bc6cf8837006e2b4c4ce8af7057a14ec72c93a91401367e2f988f127ee2d141f28d9ea6d720ac64b8c8f16d223bc2ba84010bb612f45b582e91d554a3e50583571441446688c928f14ee4f1c69d882b12ba289296cc70b01714a3e50b8a192a3e282232ec2c30e1a19743fa928f1fc94b46968934aa51f037c177910f29ce0eac3d991390c6223042e991d796820eaa8b6d3150c5e23043d983aa9ca723cc47790011042396a32ed2d905861c343e2875323ae19743c48e53005615542b0855b22720bbc8b694a5075e4a3c9b594e126ea18ba9b5c8d327fa5492729c811221e52ac888802904d60da4ab6465d8cba1e4ca48930d0aaa15842ad94e11ca5475e96c82c30e1a1d4cab8878923ae4dac408802b0aaa158489c916ca6d70f0c177802d005209aca78914d29d5475eae38811005615542b0855b26d6475c9b583950c5e4dd4a4b55c785de0f2c13583a507ca51849b55571a5b20b0c386870b0e061e4c6d59571102215542b0855b2922197472991d78cc6475aab8c2ef005a00a499883cb04d652ac1ba956da29a01b2a9cc34b06860db4a9c54f1878a09ac1d24e53a27218bc31580e50ba613342c78e52a8c30e544785375925a1b14300956ca5b30b0c3f587ff25b220329a5c2f526e94b6606f910f29e22f02916c8b720ee1a1c3c28ac30cc61c1c37586e9117e1b443c38753245a4b6417c83ad048e0a641a58f8980de3e2296cc0291fa20f2c07394a4a45b298453b907f897251dc3944f898bd23e2453b461f8c3e0b0c0288719034e41fc2128427245a4b56a308b26a45b3e3c01f507f80a21c640d381af05de187c3c282c320fe443c1e192d5113a158c9168b0d118623ec316522da21e14940d380e701ca0e74314942124594b5616192d9075a4b54586854f0c614b6607380e5073a3e3c91688c72487356401f522d8f0e078c01f8851001a0a9429488a11f5d41fe177918101ce037c7c7802f161a0034294907ea1a3214416582a49f1f4b646f64d3f8d1e490a30fc7850f0e0b0c02887530e3206547c782ef035e069cab883af06220c2c916861f11fa34fa30fc2ef0c6a0eb430f942127824cbc86888d526962aa4ae2c4b914d943468688aa4a69723545548a1d14da4d2c51a522d85de0e7458688c311f648b2ab8c2ef2302039c30f8621118623f41d28247007a41fc0065503909e22a27c7c0510e321e1c16181af034e3e3c88783c30ab24b54a818425084e0b5498e88a8aa070bbc1d6861b01ca244c428931c9f1f0bbc8c080df0c36187c01788c30ab23e3c2128413120e55727c7c3a51226214412342c380a20b0c7c786e72a05242e48588e0aa270f445844f8faae23e3cae295130dd63e3c374800d01ce55c41619037161219341e88f03126226c49b555c58f1252427c7d5132ae20b0cae293eb16120f441ca8d29117e3e3c87555c58c9a40daadcc421083e00faab8ca7f2a260b0c54686eb0dd2003407394831745544e16180512a07435c38c548387ca5196a8988f2a29b0bf48a650d7a06e06bc584507f899e124a71fc5d31c7d241688783a68587241437382c300a20bbc38c81ad034e414c5868e3f21ae41fcabb852d0c32443c20488392905435e3738e3f28ca55c4006852d0a660bec1218193034a1ef498a802f10d2511c86b546585fa039ca8d8b270c66540ca23852d0a6600bca32803e9c7f14d424987bb0b1655da482c2c3120a2adcadc86e90dd600345558ab10db6521c55a8c5d1c7e18d42889138ab730dec02887530e3206b450f8ab115562ad440c86db290e31746e78e3f0f463d6c393924b820214fc925490585862414a7082ef072a22f4adc490585865384028871905860e546948904ab830bbc073922d164d24160d38b0d034e0bbca8d81af2b8218b431580df1209570631a923f2a4a4ff435693f8ab7343ac694951aab5b55cc3d055a18ba618b431580df0a5200baabec7c918ba1e94ab9c6352a5f1444315551b81ce2c9c7e883a70c6648fc08a94ef8aa61982a70c6632a4952de1ca8d28a93725fc7da4adba47e13fa30bcadb001913fe36584ff0d910b0ea5b82c30dce40143c3805105de1c640d781a703c2526c0a0813f10720f34887830b278a14b41a0888d0ac6232c30b88c2a99b0dcc9d45465827a5192a5bc2c30dce014438c81af034e0bbca4d8b0d01ca301498a8633119614b42109102a9371b9c8029083007d5196089805ea8a3205c76f54418cde294aa09d23f2629401642390048813511c204523f8c9653ba841c53321050b0e53f95b90585424e20793d2873723bc4798beb105629a450c8f630972360c1cd8c629fbf48fc477472f943a0d84502439b824e22bc2e6949a85871e143c3886d00a21d4c39782c321260e6c7ef50938786) (ReplayFast.packedGroup 6 0x3e7e32689231f3d466e62083e51cb6558417683cf223a2e8c07380df17c240dc5848267233545c68a3886118c2320412f85490202009c63489c7167e2d2c3419042967f15c481941b784ae35443a9882b256e06dc4778b3f18822834764c82b277a325c5b48c730aea0fd40958037131a07142ed9170967f0bac50e4385a34a23047e042eba28e21846308c81192e46d45b4825f0a9204047de41b799ee35443048c8f192e2da42ba81b7037a06ec4158fb5070a25fc68885db05d622d21c2c12b0aea06f40dd8037135e101c2ed838511690bae1758025045e3b221c2c2e9070a3aac23e8b3e85d7261c4bf82eaa56f095c53a51378abe02e2891c929208305ac61647a9825e040c0b642eb85d6000428d87a10f521f4c1424fc198c255cc5a54e9ba6ce0d12661c02d266119762dc802e88c74c34a22943285870d741af89ee84af095c53f42bd88c63a6a12bd2d9057a095c3f986e70e3219741618cc307b23a6e0d78b091e61330e3f9904108c709cc3f986e7034e3f5c296927e84af118c16182bd25b20bb4661825706ce06b418b943307c23f5c5ca86510e3222dc45e86e90dd6551c71a852522a22dfc92a8bcc99870bb41b283d906261c340d78b0911d1095e23182ed0cba0e5416182bd08ca51843319561162a1b6c12b87c5172a1c3432983e106320414661862e84af0b0c32e9461162a11943c98395057a4b648208fd70ca2238449885b50ac6144412b4287947a34445274257aac21d4c36d87a10f52325c6478257050e05f42ed88b5070a526c1174be997d21e8436d8a67154e324c5484be9955a2a4c74d887888c7197416182bd25b2118c0d68be9172a201c3298fc129020dc4082910b118244dc3164be9835a1c6445f8fc106e22fa2820c8e91e06193449844638cba0b0c15e92d908c62e541f08f031f82249c1ca904113b544661a68f5f1cb941061ca8e3f15ba28c46ca8a2a9f830e546ec4463872a118c47483af07b253ca504ca3314123a7c51144638ca22c243268fd7035e3c0c38c8931117a22fc37486eb292a0c4c0068463009e09e4126803d0a7244dc3194e3f948e2b745194dd99b1254b2685c03b0d12354a661c5110f410b0e15e82c3172a0f4c32980df0cba1fcc1ca88ef28c2198c1f28dd90c59197615e92d90ffa0b0c32e86e716cf1c640d781a7161249fc6618f308d0319bc96f465d857a1ff4161839b18821e143a9952708ca4feca90882b1a225104232439b8ffa19345b342bd857a29fa19bc63302123f9215ec68107360bb415e92d9066e0d9c32e89d3835a1b9c7e087188cbb06b4a1983af29ca1e2496c839528c234441f293e127be234c3e287190dd21bac71a9144866f1a041cd865d057a0cdc3c947e7810a003234fc2ed0e320c5c45b86e90dd654ca19bc4d30fce29f437382ed25b20cdc40b89d31c7e1c643dd81af034e14b4017869f001a535403491228d3f205c33188ed0d3e512a575cd9f0019274e3e2870d0fea45bca128ee68d3f1b9c71f87190f7606bc0d38d0a866f1b9c17692d90ea623c468888ef07ca0ffc200866313a61a7c3e28e3f0e3206bc0d3927f0a5a0cdc01749d38cc60bb496c8a5b27f20d947df86e705da38fc4e9871906860d040d781a7117248fc8ad800c8fcf1d4c1ca94612a4a0ffc2008aeb155228743f38aae95d7549420083ff072a134c3a991191b4a1a7e468887922d6151434f8aeb208144661ca875314362a9c55687e79ed2325c2ed8fd905d22daa340c39b0cba0af43f387890d011f9e32e8a4907360af43c98a0b09a6290c523882125b21d4c30488f111de198c3f38c6b1e0a28fc88c87c50e1a1fd443c94251f8e28e288cc6e71c7e1c640d781a724fe342e91f800d0a5a17546cf802e8fcf290c4109589148a06ec36d87c9192e31743d08fb522d611f429f89870a350e6e32e82bd25b21d4c1cd87890fce342a7dfc70d1f7d3d7e035831a8fcf1f9c7af8aa915663adc51a4f5f9ebe564c476911914662084517511985c241144108a76a08b286ca7a8aa69ebf2b7447888ef141228cc51783ff1eb63da47af88d311a221e48b583b90a8a3a3a7afca2f14661b9c3e287df1c7e1c640d781a724fe00342968041005e03c44a88fbd127a1b743924d0b9486291c5058a21251e20848ff88b11a151f9e1ca94270fce276a76bd4df06ae286c3e48a188fcf0e54a92946115ba28c45198a2f29be1b6c6e7916b0fcd276e5218a0b148a508c510439b8cba0af496c87530f2655444ed839b1552561c559439b835a3b4c37387190fea1f14468916f0c6a0e6c4608fc106e23b9c6c4439b9dae564c1cd8ee69daf23bc6c4839b8cc60e6ca4049d3a0a6274c0eb94f89a17290c5058a21104206f4477904506552d1608486328d0307a43a98a3b148e290c410831d11e223bc09584b915d21a0439586df051644a24edca3b1486291c510882111e2188e2f984b91a162d1215eca7f25b20af43f586e70e3206bc32e81a70f0a276c53b86e705da06bc3f581a724fe14b401785350c4623cc3318337ab2e2c34006862d171a01a408a805f066e0c52311c2ed0dce1fac93f852d005e14d400680dd00d2175402f8b8d1dae0cdca6086229daf1b9c3f5927f0a5a00bc8418535001a01a406e82ed171a3b5c2de805f066e022418a83d7256d3b5e176852d005e14d491f800d01ba))) (q (q (ReplayFast.packedGroup 6 0xf945c18a30850303ec1404fb599ee29a278ac7e50dfa097c4694ec785ee47226c4c1271b0507b653e825714ea07b453b4b41850a0baa0f6c1ed02ba2fac5a0903d11e629cc51e8d8f29c12d060f6815d036e0a1447983e505d615d67638a3c85d70b4c1b88929262e11aa142c5b9280d07b653e825714ea29dc0ae81b70f161b4c5f581ed158640f447988ef051e029c5398a4f1afe42b484441ed817223cc78a81ec84a71fc4a7c41c5991e325c5b4828b0aea3ed4259812b1a0e25fc4c38b7318ea05f40e283fd050a1f4c12986fc82bb057412b81b70f161d4ca04815d0ea629f453b82eb14f1057612b8a7502ba135c3f8889311221f145a081b70f161d4c0788663113e29f451e88d311a20edc53986730cea1904a9f8a76913f48fc44f43498dea420c6c4803e82bb06dc1a4815d278d514608994e7041e0c529aec00b0de64d720aec0510cc63c5491f802f02ba17546cf415d8cc648fc8b480511e2a00bc3c5800d02ba222c446889f8d8a1b2c0b3860682bb1bd484182f1033e1e2caac815d113e181c03591de9b13211caac4c6792522e121a4cb410cc6095c0db8d8915424f9c52082cf18ce45a4ab8834914a9319e31a8c67298624a435e8b8499631bcc29a8493196239326c4cb410cc654b45929169036e0b3c01682570f1606a46c485d50c5a18ac07185332572383c2de82352a1a51ea6c4ca3d001a1bd411c82f11dbe0674ac58817039a0f546c4434986923444a28800caa5b54b45a0956d036d561e2e3862c833b067411c8278aadb198cab6957183520b3c014802d06e224a498b951f2aa24e8c18d8e0f00d955b633191690ea60d2400686f504720bc476f958b102e06cc47891a72ac10d260d482cf0baa18b4ad3804f01c600fc95c82350f7a4e84a72820706920a92a96c6352a591af60b186bd2572510aaa8c37702d611caa99c6f30a6a278aa96c1b7168229f40d482cf18ce54cc13c86f3046a420ca96553383520b3c3318c6704f208e411a800d0baa475c31985332a5b00fca8f9498aa4f290c5cb8a56aa3f24a40b18b84a3af0bcc02783189683198c5a087f109ae037c53e87c511a2234c31a83af22d92d060db866329f24e248eb8b27262a22f45a093c5a4ae14b43e053898de614d484190050581475e17781b70cc653e48eb888f041a084ca8f9311005614b49e288bd06260e743195311805e443c089831aa3af06dc05381b729f2547c12193110482475c49781b70f16198ca7c95270a5a156431988a9108a4e22a93c02f2a4e037c319552784ae14cc3db85bd28f5547e33192570a5a1efc3e08845108e4e2445e8632a4af0bbc92b802ea3af198c8eb81b6aa3722f430e833ca3af01448eb8f158b723c528ebd1d7041a084c88854f987960b3ca7c51d785de443ca7c802f247e037c8b48b2723ad53e611d92b49ccb1bd417d8e64a9eb0bf4a8d54f3906a12fc39254f183c20d02830cf5d09351a9e3f6943083db443c17783e5292106de53b81ed04ae06dc3c886a70fda014483054eb8ad21c92830d4eb20c231045275061981228f44798c1107ca418451354eb8fda14b42db86510ac54f3e29685b70ac5418617a905da9224c3c9e746a784ae29d450886a720c207b412b81b70f2229f45278a730da623bc40b8835207a02e479388f307ca538451e94eb005600b43f7852d0b6e4f142b19113117e1bcc31a800d11aa039c82e54eb94e623bc41a903d1e4e23cca708a3d07ca523aa70cf351d1d5296354949b93921692353d06103da095c3c884d310da1d4c0dd8a7d14e642b481e8beb11e60fdc5698d4f13921a9aa20d31708d941860db82570f2216eca0381ed0ea606eca20906111de2fac479881714fa293c81e8f27125244ec0788e8f15ee28f456980df080a4b44513513b89ae44eaa47d31705de523c5705061981206ec53e8a3d207a3c9c78288ef11e6304440b83e507ee289c56982f515ee03c426b802f047641847e8544184ae06dc3c885bb280e07b4a208a4f18424652a4bd10f05de52461d3948f874a037c7d554418ea630240dd85bb280e29f451e903d1e4e23bc5f588f31822205c1f283f7144e2b4c17a8af701e2135c0178edf1fa208ec073942795e600320f6c1b703da508e9ba93c683db07b453b54078fde014478a41ed942207b49e3c66f14e527a637989e8a56f19cc33a8ad315ee190c1de88d483db095c3c892b70da606dc05c81ed14f906ee0dd8837234d4dae2a586fa83db1d4c0f651958b7624a48ca87f11f414656017816915b53eae11d802e9e2b1fbc296864b0ac507b681e91b51e4e16ec33184d303da3c541ae8361149e27e47d593be9e2b23c440b8bbd0b761a0c5698af701e2135c2038a4f12523e8491f936a880f0ef48ca88d483db1b4c476812b234e331c7b487250aea3ed401b89b5097a3f642ed89af093622d478a82e903da4f1c203503d8fc640f495353c79e4e3ef424d83bd1e2a533c0f585f4a77b2c2498a53758c9a248c8cc536b805e452e2968562999719048a540b98ea6125466580b88d4f2bdc2d2864302a21a9a998c26723a106de0db8a78a2e3344452041b784ae1d4c0db8a17153645c49988aa92337466c4795331a28e21846308c81033215244d5c101128226ac63488ef11e620c48218e8f07ee0efa8b8ca9b0ea618248b88aa91f3e4fea96fc1510d55) (ReplayFast.packedGroup 6 0x5244828908328753e7e69f943a913f045445f94508d6b2c94421958d0cc222dc45e86f50a5a1efc120889f084e1ad4697cd3f007d227eac688b7113d2cf61428b2502ba210c3c58b3d1a5e3e7c08981152212420c3de87bb23a2186418d8379118e4e1483b4f9f964a0574ac686611f3e44de45b852d24f134be3c58b2502ba47246978f9f0056042408a931117aa0de27cfc89d0f16006c592805102ba210cac68661116e22f437a86f30a5a1efc35a90771c66470a59ec78b050a057459e8f9e9e67288c51c8f3314193e7e592935d10863e7c089811522121ef48e894dca21322fc37a905d8362539a7cfcb2526ba56341f188bf0dea06c418c8f6580ce003259ec15d050a1e2c59291c9167a34be17794e7164a210cac68661116e16dc6ac955c967b1e2c1428b2523920bbc0ae884329ce563433088b7117a1bd429687bf04821ad444fd07d29ee41da35ac903257a18ca142c15d10861a1c48e8285122640bc48688b71176227c84194470f7a2cf42099317232a43343c88313042e1ad244fc89309ae1fc4327889f15b6040c3164b3d923a210c343890d118e22dc81789131f3e49f4a2387bd0a6a2cf43168635247e08eca7d4b3daa860e8c2164465904a469c13f887a87bb20944388f6515a5095e4938bac82bb29fc12b815d0f1e1e349ba846528f62a6c54f875307ba2a743268b3d07b2405a59eca5515ea2da463981b307ca54645168ba3206e0d9c06f8a5519ee2da4639866307ca546451682ef223a0d0c59e93cc87bb2a6c54f88210ea6417452a892722121f145728f4307ba21ec0b49595054e34ba884c9270c9a0144a969370a0bb193454d8a9f10423444520905d15ca1fec58380df172645b282ec64d00a254b49664f4395ca194c58388e49677089459d4ce184764532340c8212aa511969ba825702ba1e343c7875308ca0f641b890170d0235441ca8f4315d623a43e2843119c22ffca198313061a14443d095071c813d0e6a883d9202e0dc400c89bf11d210c46708fbb28660c4c18d82f3061a0bc4006921918b21554244880f0a0e0b340e280af03ce0a7c23449bf86e20f643288b0903520b340e2942506260bc40f3829f053211ac46c82788d034dd423283d9202e095c0ae878f06e21e3426987530d022bac47487c5157626fc0ca8313118226da4dfc6fd16ba22bc36b8aa715224fec4ff901111de44248bc8829137d26de1ec831306360bc44db4ce18f8a33824dbc3d911d21fe457287fb136e3b2603495471bb314d400649b781be26dc92b4aeb86e20f645848653035253fa340c37107b2006434088e92a3e2b94176806b02ca045c9e08c148d0349cc1ec8651161223640d482cd038a4e8ca12819d03cd11969ba825702ba1e3c0f4875308ca24c49398d511d92543447283cf2a421a047a14465a6ea193412b815d0f1a1e3c0f48753226e2bac6a883951d9241741e78dd911e211941b390b5162a198ca16d52f223541761ca8d5111d21f1421886fd032a50cc6ec82ef27ba001c0738fcc95d7095c3a9815d0f1e1e349ba864d2a7e00aca1887c520ba50b40ca819f16ba558458688f30cc645a4575542d87c250ccaa6866322d24ca498cd169005650c41f083130632081c0348105001a18bc37a87b303254176326802b28620f8401482ef01be417492b916d053650b289bc75306ea55b4a9f8d512ae23f5c89b8fd70b6a0f3cab680190c02193428395890ac61f1446d8ce1263238cc2e9830d2a8e477aac4c5250a521342ab8c64d11d21f14670839528660c4c1778dd8aa7f193457280512a7e23a2ab6c60106ea01ac0b38c82aa7f193487b8fd711b654b62da914aaa3f23a4a2f806b15c9543693983950ca22c247eb81a911c650cc13594611bb254161f2911c9d930e545538a5b155a3b244775273a4e643daa7cc8d311a2538612f81010a923c4a9bad37514fd51ee54f942395362084a06d3e711dd4df60e5937ca16b174c2ea90b4a80f090c0c953c78c8223429e2c6f5032548de91b8a74a6eb4dd453b53bd8216043418a537584ae29d40ae9236a633192c2da86c4a46f29ec26a8a7c9d4f3a9c24d4f2391523c8c3df51cf924a239c239816517c147260d88187030a4f128cdc8e5112223a287cc23703464c627efc2fb239d034e1c5839107d6034a0aec15d14fd3ed617d83aa9db70a444544b4182823b6a4d5c29b074d211e1658847246d08ce11983a48d6b0b4c1428b4118ce547c5e68169038a00ba353c6b502d64bc22bac31b03ce07b6003806c838b0dc40d48218836f43e4448903682bb07b40db878b04ae1d4ca04875304ae06dc3c5815d03da07142ba8f9f22b254122bac15d0aea466c54693fa8aeb07b47ef815d0ea606dc3c581ed151a2faca3288ed28e107166a8864d281207a43048a771fbe2fac53c882b038907b67da815d03da15d43f680510d4e14b42b1889d11c115d63f68b090c32186c2ba83d104760cf445f83aa83db3ed40ae81b70f164dd40f689ab0b8e4a02844ce65001907b60f68575988215d27dad42302b92fae3378a6283db2c243f6951b03d92e0e097803e935718ac29686a683db1fb49c493bd07a20b3c11d819d229a00320aec75304ae06dc3c5815d03da5034a048d511706299c552859b1e2a31844d58c8097073ed45f585f30972360c0378c9717b223cc7b18b2d0366)) (q (ReplayFast.packedGroup 6 0x466e64d92f7233547268638b08a34729dca388a60a32b00ec01e884f085a244a8b6d2250a7144264638d3f221145366b18a3122970b841c6513b82e6422289bc429121d4426463890d20ee21449c150d194aa45bc52050c582e6057448b90899f3e29f27e7c37506353e7e51e8a7514f21f3c6584f238d0e193c785c1690d95372e0848dcb0c6534f682888bb1ab134d6212908899c3231c9094b0b96161a3c2de4b3d805600b46704b0b9086243448988b724fa420c78544f789ee2c2464d48a18de614d47e74895917a039c69e914c912751dc53b44f78052210c45b928d04d23272142c8b71a6a41da0b9c15d108613dc3e28891112a135c3f887ef02e6337c1eb828506e22e14235810b083634bc35ac8bb06290a16142884319be2cf435a8893234606c40c391d10f8614cc01f889f88364342449ccdf1126243c69f9204912722e445d9495020a4314484862c8d6b0f5c31a810f08e611bc646834d07ca2344a6242858826525a0b9c15d167a0a1442184f711221fbc3f884d7112622543e286b50f16180c450889f14c229f446983af02e6002c178819f0dea13346e98b0b121e24343488bcd2b752c2e0cf82f111720c648859547020a081c3d98f2282e72c2c7cf890f121a49d433186911d9201bc6ec8173022e189c06e87c30de600326ecc3751bb20302764cd8314ed2c2e0348b0b1d913e7e45c88bb1d9255a276ac8bb00d6517a44fc7f109ae2244421889f1daa243c4868d3f0d2218643e192eb24e93b5608a88bb28a13766108831a91430bbc1e680df292e41447cf88b91212514498a46b58ea6057459e8285108613dc44887ef0fe2135c44987c50f221ad44508dd9001612ac884945511a60ebc76a801b0c0a141c71984d1205e2b8a76ac2f100d63b5418c5109918e243c7c4cd3f27093b5637a819523a21f0c2998ed49e4722e4316869112120a9401f4ed59e46243c9c28ed49e47231c76ad455147a29d48b78b5d14ad37660d88dd90036181476a85d30de614d4aa387c30c6249d4083890f0636231c1bc4ed58956003428385d515c613426ecc06b1bb2174c37985350f8618c493a81071daa243a6ecc06b001a175417980dd00be0214a2a8d85947a32c68b78a4e91432cf442186351142231c909890f1a7e4e0a450c8d128a91ad63f787f109ae0bbc1e680df24ae2f548e8910b063201ac1bc44f7850a057442186b509ee247c66f834911421e2c16988a9196200ac2de8b0d15c532c6421891f19be32c467083d5221205bc5c24ce1ab1a44dc0174cdf883a1a4448948a182ba0a1427b80510d6a1e449e793171142337c00d8cb100524d7442181b119c21ef493a91d7001a22ecace4ce1923e22dc69f8ce099bf00a41b9806b02ca4c42450c4f700a21ad43c893cf262e057448f8843227622842d88cdf1b0a33824f4c5d313d136160179317108622dc45d87bd2b06099c6ec806d2929338648f9321240a243a66fc37308e611ac0af92049963104c8e3948f116e22e42968cde89ef1ad4142815d167a210c6708cb1005600a49ae8d850f162b0c27b8f1f000e0bc40cf83490d22550c31688b91ace41dc1a683e514fa29cc5278a3d1e433c844fc4f1f801a01a478f44f780524d740358f1f05e213da78fd597001a2c34179862d00be198c7c44d8582ba210c6c287bd21063384658802926ba00ac35a8051050a474478f8f23000e0bc41a486912a8618b445c8d6720ee4e141bc4f2380361e44014815d24ea00348eb82f300d2231cab34f1f996200a40ae88431b0a1ef48e88ce100d6532c9b84d8599c232c4014935d0d6a0144142815d108622dc45e88bf0dea2b8c6c2878b001a01a406e862d0c62017c34887b9007e0b247918903054a4d1c0ff9195011d36160ae87911b0a006c8eb91c9001a00fc03484292acd361601481b100d627ac18c94cb157600341a681070c5a017c331806f0bca29d453b8a11144e22cc6c24cb199c21ad4028815d1962563401788b70a5a452c44e9278996305741428cb119c21ad44218edf22da22dc45e86f326ea2b8c0d482cf1e3e41dc348803f046a0a949a381b3261628f451382e118ed3c7e1f291c9007e54541d78a73149e3c7c4fc516d90863b7c8b653758f22006c0ae88431dbe0a1467086b500a222dc45e86f315c6475c8e4803f08524dc651e8a2714ee293c1a78a10a3af057483b890f1c6622748e151c98d22528a658cce10d6a057459e8cb12212563401783e3117a22fc296954728bd44264218edf0352465484187bd0f76560c1349108a32b0dd43798f65274132c667086b500a2057442187530f224f3c0178edf14ea29dc5278a3d14221b4c1a78a27118e0bb41b49071010a00342e98cb0a2db420c3de87bb2b0609a413391098a6a00346ecc5d523ae00fc348862c99c31ad40ae884305de3384015802901be525c92b9051084e52b412192d51bb1338635a815d2212094c670510980a2210cac6802f116e14b48a594ad113a243a670c6b500a205744218791279e00bc8878edf04763384a1346b5850a057459e88430d6a2c9448f916d232a04540878b8522121ef43dd86191226472493a5311923e2e1418d846d0362472620e8348a32b2c94ac691370cc145b620989130c362b8259ec91724e51ad631a828502ba29f45278b3d0f222e5c51e86b505de00ac0848115113e) (ReplayFast.packedGroup 6 0x5744468891120648b430f488d8ffa2232223c173073605742238b0b167a242c30f88832892244a485cb3d02ba22dc37486eb1ab2242a59ec15d1122187c37486eb245a23ec212803e961705740b9839b088e213c5858d3f205e22dc45d861f0e1a203406f94e70c592c2e0ae8891123a187c45e86e90dd6495c00644478dce210c3f5910727121ef42238243121700fc47dc427001a224e2ea94f4911b245c48544478dce420a1cdc15d07361a1c0b987850d221a3c33187870ea6111c47d8a7914c23b240378893118e50e444648fb8dce210c3f58b3d16161ef4aac94171f42542c122444782ba0e6c0b987850d221a3c33187870ea62244445890311f6111c53c8a611d9201bc4468893a0fe29da446ca6105da0d2c0d9803f03ae2c34a1086d118de29da223c68715861a4434786e70f7a1eecaac85350c3200fc11a8f1f2b190e6e0b9878525b2057422387fd0736245c87c94b3193632748e88b090ca209bc13985bd0e3222a445b88bd0dd2214483b803f0a723fb2223c1730f0a1e1c96c815d0ea6111c83b88b7118e44244898883111a223c42187191126244c427884310a2231c45c8b9f22da48fc6558b4704e63dea655ccab187545b63168b830d952e7e45c8b9f1b3a0ebc18588d508e218d45c1862c9b3b11bc23583731b3a18b4319810f29dd224e5548a49155e224c50e510982ba111c83b88c702e61e1c48f9455173f2e7c7c4c87714792e7e45c8b9f0c6a289c316940b018e2c646974b9f9176549c46a83af158a2c6244eca3d10ee2c62223c1730f0e4b640ae8753113a4a942238aa914922abc50e910911271b6c6258a34888f05740b992d9113a4a943c284471126107420d92e9173d382e36d8c4a973f2d1c705862b0b7216cc8b64b47a47e20041688b9f007d224e96c92a507ca1e143c38753112630ec6558b47121a40bc45b88bb0c5a031c6978b19069a2b14661810707c534be52b8a43145e0ed48a54cab8c6a48fc46a9527100206bc6b1871912ba22dc6554b47911a214436581330859224e4638f88888f057444e83e502e61e1c4498c31083a106c69788b911764dd4316862b286e489422381af034e003406e8b46a74714940175375917622e431a8b2511aa0ebc9ba834d1cba1ad49d494370aa618ca9baca77163328f4a3b8bc5144d224e1f28787293228f444992d9254a29e431a8785118e24344418b18a62b29dca3b8c76a54b210c3f591d6913b29f40ae81730f0e247c1f2889d085228f4449ca2728160b844498326a0ff1b6c83f489d913a05740b992d91122247c445878523ae23f451e8a79163210b4513813905c218b42e38b6b14ed2c6651e8a6107ca4b643a982ed254a0ebc4698b19117a18b4063838f0f36257453b52a588560bb458c8e61917a1c1c730862c913b1d4c0ae817325b21e1c448891f11161e148eb8a610c6a549c46a8d630db62274214907e913b1d4c0b9878502ba247436d8a6111fa222c44e88910f0e12e4394947725b210ac17692a516332c6446153118baa3d9a952c6e90e0e133401f94e729de163a93ec139286d49e6375824ca3af1b9ca238d3d8f7a433438c4285850a224426b80df1a790a161208851084a401414287be968b14cc7968b4515c513de3f684f6a2770a6c9528619233143e648b88430fda13dc4864f2d89ae420a0dbc3b522de0e2c3e28f2c82e729d40ae81b702e635448eb8687188249f4209927922761e2c87c5279923e244c40b8753154a49e45748a190f1629a293ec15d036e475c0b98d5114f244ec2dd878b123e1a1c618875321f249f45548a49146a312c50e527d883a3c8c3438753228e318464081950c6a0ebc27f85e108a214445a5881729b2243289dc687123e44ec31a8fb9111a16e42d9902f19be244c315841b22d9475e0db8c41036e05748eb84130ea605cc6a8860914f229f41779034a1f3247c3a99077117243e45549249143949e66188913239228c28ebc1b7188205740db8abb02e6354453c8a7d0ea6247c8a3886118c2320451e8549075e097c1dc8a77004e26ec8eb87911422134c625849b144e3d743318c30a3af247c3a9878b05a60dc48eb841908d5312e1ab81bd05c2312a835c8c720d549266188913146a472640b8cc6a1f33f0440b8912a18b32048a394e110c10a260808f12836f057486290f9036e0bbc0b98d510ea649241448a75239229f20dbd0c7161206da8e4c68f0c12512481a4289a492057487c90c502e635448e48a7502ba29f43a9886118c2152414488b91a7e512483b524982e629e28e4d1c9258943e686281731aa205743a98609122e43e448182ef14f229f453a903598c2218464087cf228e15241d7810104be0e94634822513821e8c81a87a6a427002429c50f9a18a05cc6a8921314f229d40ae891714fa0bbc3c5815d111641d44488051113a1d4c4308c81228e31842a483af032a18d459382891172174c8d2831920ee00341bc80b1016a43e4a24806b0a0e00bc2c185628513318431a8c810ea6451c12f81010f9e0dec7e0862b0a221e9c0bc8289249208ba92bcb27164a5702909c15d218a222c83a891702e635443a98a7914ea475e89d8a6114fa32048a38a270b36040412f8a7712a212e44c092510e51466e3948323116941d64639074a277318453e50c582ba431489d91c92335474659888c72329)))) (q (q (q (ReplayFast.packedGroup 6 0x17c08a8083186e0de435a4fa1817208d40ae885b10b21b9c96c803f1dae1c648668af32622534a19bc6e70856244449983371182174c2ea8d6509a20034302801b0a0e48642e087f50ab21c640c19538866f1b9c46194bb22d22c9419b4ed3835e3b4a7a5c0b9046a29f496c815d10b2216c0b987930dce00fc69c8ed78f8a3f943d588d101b218d431743378a6a45a419b935c9b9706ac76944cd8a22382a11aca7d02ba05cc1d080b90ea613343c4823528b11ab63568cdd99ba2a9a4edc61711a23b5ca6f82e11632411462e8aa48c2f276c5218a471032291211fce1f11860bcc30b423582ba02e40b983a11b961b9c96c8f4b0736245445c88bb046a18d4315862d22d214b411f8039286e566c3869494847f34f43868fe5020a525211ac6e711a223543e283af0f761ef469e852d0a6a08d411f80392b3600bc0068069062a017c1b9808e9e9705cc05c815d25b224cc8178913121a475c45d87c50e1a23444698635075e18b493e83189b971b9c01d803d0a661f0c3dd82250f8a3f947a583e5122a22e46e58ae29e97234431a8a3d144e18bc1708ec9818e0e4a266c173099a521271ec8bf0e0e0c4a2e2d18511a1133605c92d902ba05cc26687930b8a374c45d8e3c9a7b1b9c69e4e3d86e2274a6e9c39b122917161d08933122624348eb88bb0f8a234c1d79578899b1b9c01e853315b61f0c3dd82450fea002c2e284cd1ba5382e36d8e3c99bb2ab45198e0b14352c6e46887c502ed2b6e29989e2926f3f948eb43a1918e4ccc48a42799da61c6493c8278817329f40ae81730f1a02e41d0878f126e3b2440b844716363d2c48888b91f42216c01f816315b613fc166863519b93e866a88f5114f256b44684f4b85460e1258dc69d0c122c6c7d04ec9807621642c38f5111a218d427f9415162f040c2f0493782ba05cc05c83a10d3a244c48688c7126e3b2458b8fa09d93182458d8b1799be481249bc15d0172243446388b7122640bc0b9878d074200ec01e842d126e3d44a2988d1075e18d427f862d08a250dc35a493795c6192c4f643a1874229f2223c8c712220a8c9c143a182e605743a983a1116e22e445d88c71d9229dc223881710b2216c51e803f023224dc31a8a7b14ea45a4316862b0e9e469c07187b7032a56da49bc75311aa23441db83b9126e29d2223c17302ba02e41d088b91d9222ec45b878f12262c5c571862d0c5604e4a1b852d007e511c22388149e3f09dc18c4937902e1b4c8d387d90fc61c945198c69097e24da4f6c53313d90e8605c817302ba244448683e5102e0a8c1d0885927060e1453d8a3d144e3d2c52743a194ee3e7c6188f1f147a29e451385c723e902e605c8a7c87030b8493d40b982ba0e84490838102e61e3c7d080b91ea235447d0869d0c12223480185110c6a18ac3178b1b11722304884920d10ca00e4a265109a71a50e448a4fa1954e2a6c52b9397148502e60ae83a112420e040b9878f1f42240447c80b8841f00fc04382ed22a102e634e8609163629d442d88170ea61b4c8d380b90e4a06cc25789e9007e52ec1a1915126f6083c00686f503261edc11c923f20d93e860ae83a112421a740b986091f42231c58d5107960609a41f14b1b9636431654f8a4114aa4bbc5164fa182ba0e84490838102e63e82841d07f287244ca83fc133027a030a7d0c9150d3a3e8454f8a4114aa4bbc5168feda71a50e27d0c60916372c6c53d87d919612c6e58d8a4724461d3c46994e1254d3deea618b1b91a2235491187d9076a296a1d0ca7d02e62c6c1c0878f1d920e8443288171e3e22f4586819f19c93c7e7a888d10c6a29ec53a942d14f13b2645c8a7914ee29ec53a88191f812c6e53e81730702057458d885b102e1d4c3048a77007e046451e8e1b14f629d47b887d90e9e234c953846510f253e40808e629c372344655ca750fb229ea637c371033e0c6a5cfc2f128692d1e12f902a96372c6c53e4b3d86e2530258dc17312660e043c78753074222dc45c88bb162e18b4315852d14ee2c6c55c837107aa55ba58dcdad14f629d49d9819529292c5e31a88d5075e2c2ca288660961714b458d43a182ba0e8448a490b859a11a21d0c9330737106c1c2c41d007d0e0653e875302e60e6c1c2815d0742205c490869d1ea235443048b0b2006234c2e38d63116a1e8c1c090c514810e860ae81730f1a0e142d7892107363d446a88753162e0e844858b218b5e00ec2c794150bc213cc08186c6962f2acc5548aa1155e206488d8cd70a222c82585cf511aa20e84315890b8a2222344698a57076a290a446c8d31ac61e8440c8883948e45bc52d438582e60e6c7a88d510f1e05743a989331c360e144418a7914fa23444698a7b147a29d45138a770a920edc0808cad15ea4d8492848838076231c1b589151d8e161c58686331bda04246989510870b24cc2298a7914fa29ec53a8a7710320e121cdc03b02e6057442c85330736187c4f68815117a2b8c44189211649220e0ae853310b205cc01d839b0c3e27b445b8915102a09d413b803d0f1e50cc216461f805615842f0444784ee4a8a1cdc53302ba216401e803b0f761efc45e88bf0dea4334122826922690a16428841b122505ce0b9815d07362234223868f0d220a144858b0b0c3e1ffc406888301be00fc212910f162d0a16142803e9617057445b92429217) (ReplayFast.packedGroup 6 0x3b5c1be8921087622f445c8b1b12222c84906443b82ba05cc2e2879308a208d405c805b06fa24846ce8d3d1dae205c96c875319ba10ec48888b7163618ac31684ff0a22161c08180e90012010429c853b0d5a29e47b88dcf0f9255f408087a1045a31a4370893488770f9490689db0b0e32121becd3d102e1d4c44685c711822ec466e8ac521ba4d546e7843b06fa2dac52b4bb18baa174c46088b91dae400c31a8b21241a55045d88d2f86d2022a590c5d51182161c586862f034e506a446cd3d0ea634bc76b82ed28421ba48018fa10c6a161c73094450a71114605c823502e617143c9805b02ba1d4c69e8451117a22e446085d30baa40bc48a892107ca2234562ccdd21ba1f246e7916f075e295c5628f32911b24541f28d3d25b24e3421490030c6a22346e987c922de295c01f8e0b0a222c826e9ca5b001a3f8c8b7488d9ac6374a228c15d02e602e411a85c50f264b6444689211226243466f88b708a22c6e31a8b1b247d114631684ff286e112c22886b4911b05740b9823500b6171469e8753111a231c697ccdd200618d4315851121ba1f248b78e0b14ad22360ae8173046a016c2e28d3d0ea624541f28f4b19ba400c31a862b0c5a14440638d2f229a1b6c3e4888c9e97057405c823500b605cc2e2891507ca34f496c8753271a0bb4a1086d10e061c1c34f834d06d2400c31a862d1cc2031ca0d83af071a0e3c02088d305ce374c3cd87c904562a9c52d8a030e4a11040a48fd89ba72ab450c8e9f14b134f63a986171486291c5058a451b3a20643e48937996a28e22e2c0b90f12016c96c8173126e3b5c2e288b7117222ec69e93e08b8b02e40b9805b0f124f840b9805b126e3b5c05c92d91ba622f446085d5035a17146ffd41b19ca18bc2c388649ba702e496c817300b624dc76b87891bfe230c0d682f105e61c6478f84cf001a124c2948811005234c46e94f1f8b16161c249800c9daf00ec01c88649bff05cc02d80b902ba24dc37488bf046a3e842c3920d0a722444015802d0c9624841f18e609b3b2484618493781721e2402d817327c202e43c4805b25b205cc49b88b7117222ec96b81ad0b8a1c6431587c50aaa442c1b888d3076a4f7a69ec1ad0e32171431585550c5a34f4909941a9a7b06b438c85c50c5618b429294371e3e204249bc0b900b608d496c815d121a245449089371a7a367409c8dff1182174c2ea800d03421c6476b943d0aaa354a76bd23f0c9e09dc9ee4dff827202e496c8dd38b8a18b26cec0b9046a057449089371a7a2f346ce88c1007e0a6c58681a10325367605c8789046a057449089371a7a4b6402d81731186133c0d682f105e61c6400684930a5220440148d311aa6171631a85c49a7b02e411a805b117a1ba43758d3d0272528c319864b0a7134f637488bf1f4214e432594451cc124de0ae80b925b208d4490805b007600f421689371a7a230458681a1039a1c640c9826b049134f601d803d284210b249bc03d007608d40ae89210172016c96c8173117a1bac383824d28665394a2282d9286e0444316802f0c6a3b5a103c92121dd016e0ae805b10b608d405c86e702e6081c3c98dd325b200fc49b85d30baa003497a8fe50f56193c6ce49379da60cda02dc15d046a02e4103805b0dce4b6401c8d3d0e1a3f943fb864f01b20cdc8b4862f117223042ea87b3271a4f5c006405b82ba08d405c86e702e6081c3c98dd325b2016c45c88bb126e1c347f2864f0c5a50dca0c49378dce1c643dd87bd0a5a14d4133959b247e18b202dc15d046a02e43738173040e1e4c6e992d9122a475c49b8bcd0e1a193c8b4805b11821754a0d862f0f66535a02dd1691186016c3164dd390b214cc56d923f1641372e31995552afd133642c8dfe866f48fc935862a840f057411a80b90dce4b646e5923f22d20cdc26685d5040e216c01f800d03421c647f287ab1b3b03643174207899a175446088b902ba08d405c86e725b2372c91f9169066e374c48a91d70e1a3674a1e800d0f66064c1038fbe9b3b475c3fa86e7179a4c34216829b29ad13360ae823501724b646e58789247e45a40b983370c5618b4296926b286e16fc01780dd0206041c3638607099a4c9c48a91d70e1a3f3a266c6e7117600fc00681a125d6563a19bd2d9007600f442c95a70a6634f470788c10c5e1c34a0d4235866e08d40b9815d0ea63d2c6ce920d10ca29f401c84cd1172174c2ea8911126641cca2c44cd8d5e18d453d8a7714f218ac3e484cc993f015464f86330aa618b26cec1731e960cdc11a80b902ba29f42c3803d0076205c7d08d9d0b8e29ec51e8a7714f2373c36d8b6b0f92464a7f1c7c525e93676319862b021218d45928d312006235416b88c3075e23e44838d9c9f4322f445f87070c6618aca1b863520413d2e19b80b902e61e24a424ed78356171446a87032b8530de30292f0866f02e47a58789046a057442d8859102e1d4c61b8aa9149200fc50e81191ed20cdc46388f9120e28d4a2a924905c20d5c0de8b1d1fc61cac1fc84bf1a0d0cde11a8817186e2aa405c8f4b0f1228743a98f6902ba216442d803f0232292496c8173066e28d41708357037a2c74195872b07f2333261bc0b91e961e2411a815d10b6216437392d902e63e8445c88bb118e23e401f8ed70e32433499e8af30f8214b40d381af001a00bc07180690c5a)) (q (ReplayFast.packedGroup 6 0x34e62b088149a631bac34b4d21ab2a2a8a672c39510322ac234fc7070e061a7a66ec57b0a9e16fa61bc2f123e12fa671a89ea8bc300ac016852d0c960cdc2f04bb1942232d45274b9f953e2cee54e8d95151d264e0c1800c930b54ec51e493794f220ac53f478d807600ac32585250bc1185e1708e7289ff201c32888e085bb3ee42dc9316847f3b5c66f42178c564a2431941a586aa0caa0bbd1692afe18b2074c9850335016e0b9805b042e08fc96c80e9117a05dc76b8b0d034a2c2459081a719ca21920d2c809034a1c620bbc0e9118222f402d815d02e6085c23d823f25b240bc0bb82dd0f264fc45ca870d100e236c69083190c5e354c03592190b0630da16ec8bd205e05dc45c89150baa174c46094b309fe06b458d8719100e236c6908d5282ef2c2446c817681d3016c0ae8173042e08fca59875301d2205c76b878d05ba10bc316862b120223e42888587209624dc4748d210f8a0bb430b90dd0f421b6ca8b8cdc926f031ca08810724420d2c30b8877173d23f6523893714150b760b9805b042e08fc96c80e91dae2c243288809035e0b723c6c15d00b605cc10b847b047e4b640748ed7102e52cc3a9878911fa10bc316862b120223e406394370a22161c5d881ad0f1a22fc4c987188f1b2cec9ef878d07ce568a5d8d575282223a44c9c7c517d123f60b9805b042e08fc96c80e91dae2c24328880903560b7638c88bf0dd20b6c319943725c10b6e2c3853881d3016c0ae8173042e08fca5992d901d210bc316862b05b6264c5d888b7117623f469088db020e0f7c7eb871905ba4a2c29281a703c6092c15295809a4323a45ca870d1a412ec631680c729661d4c48a83e524aa2e7c16f82f105e65044698800d11d211d438691190c2e43745d88aa714b628cc1a78a1a973f230c73083af173e452c504499380b603a40ae823f0c56231c4c98ac5244a52ec461870311d200fc2928fd6973f291c5058e9f14710b6e0ae80e90c56144402d862d02e6085c23d823f085e4b6416d81ad173e245445b88bb0e322e5446d8d21820a0c625cfc78925b21d4c0b9815d2966031c30181ad27820f9492a9437167622fc16f82f105e6504438c800d1bb21f1423a930b0f1a34845cf8a309a432fa45d88dca973f2c7c5004b3b86320ebc3c6838d05c2568a4dfca9302a628023c6ca43148e28ec7f98a4485b7264ca1b8213835a5392074c17300b6057411f94b325b22c24404821301d20f7c0d78719117e1ba43758e3d04f30c647b2837881d32c2440486532966231c4c98ac5121a00fc16d88dd01d209e4a5d8d2084272c2440492d903561c6445b890d122a2374a8a8279042638f223dc9190c9a187476b847b11721754651891121a626fc906447b8c9a2464217423f82e61e3c10b805b02ba1d4c11f85d5118222f423d878d1dae2c340cf8dfe937f161c317478d8b8e23042ea85d3117a354427f8a3d14f229ec45a82e1145e28b4586881915ea2d440cf8b3a89ff2b140068367118222f40cf81cd260d11ee584865303520f7c9ee423f82e61e343c7805b02ba08fc48d842f15d600644df423f82e6085c27f8b9f02e6085c69c8ed70f1e1e3402d875316124f6424a83df035211ec1a6930b0626006445f88bb047e2194825829704312e7e0b982171a723b5c3c7805b02ba231c69e862d0c56161c906886528ce50445cf8d309a7b05cc3c7805b16120f7c05c4d3982e61e3c10b805b02ba34f469c84ff89fe18aa6e5caa714b628cc41683809a7b246c1b89301121934e60b9878f00b62c241ef81a92866085c0ae875327b211ec1a6831311760bcc48a8def0c6613fe2888a7914f629d427f8a7688f7354451e8a7914f654747c488b508f62ec653b89db16cd2e7e21888e896cf29dc6848a26963700eca3f4ac5918e10a448a49db897e335a4c9c8c70f6b10ac48a40e98076002429780e90c6513fe40c911a842f016c0b982170f1e1fcc37392d916cd085e02d821725b21fcc3738d38842f016c0b9815d0f1a085c48c864d09fe187442c885b170618bc3d590ba8c3b193448c902f085d085e02d815d0b8a057410b885b10b2016c3da88bd1182174c2ea861d24e624044c98a3d001a067c98c8ae527ba50c41d7852d0c5e1f0406382252a89264e45c8367041e42d2446cf07008918762ea88c1117a2c24329861d0ff61f04866826927b91ed610b805b0f6a18ac29687ab28611ed60ae821710b6216402d8b090ff649cc11a88f9147a54747c487b50a6a2bcc31982251d911ed601f94d30f6a372a13ec43f088209f408d89928d5b1c9c54d421780b6057410b85c592363a0a10bc05b042e22f446085d30baa0df42288ae5001a067c98c4451a86214b43dd443b8a924daa1bec8bd161218744f1421782ba016c0b9878d042e49cc4638235122a2b8c9c24217842e18b48b48ae30c5614b4a188ae50f5e1ecc06c80dd001a00fc0e58b9e842f49cc0ae8b090ca2236446e81a900a23b7c1be803b0b8244ac4f4800d05e60c641898067042e470a1bec1a906fa245445b958315b600fa1bed515085908d658488dd017306a4a19405b82e605743a982350d3a016c2e2879309a602e45598aa914922874557942b10321b6c6ce8a5d06ba0adc7e4887b19ae4ee42a387cd0ad2168c4e489cb1a9e2bdc1f59014817302e411a81730b8a016c96c815d08a2) (ReplayFast.packedGroup 6 0x543e20d9080a1e7215c879550da8b21224a315341a68227aaa83c5d30a6a489aa7fc7c50e263d42a7ec8570f8553e6072842700720bbc7e845fb8bf62962a7bc00b007e132c42f8e50a9eb217c00684c51c4153be212912493af29cc4eb8a7aa9c321742648746a9bb10d47e854d785322fba17ec039001a0bf47e854c58b1216343a34fd19fa20eb2a61c29705261d22a60c299053a1d22a33d46714f552b611d87f10f793b967728aa2a94736842a881a72a1d525e2c385831899523e11b83aaa8ff1324249547ba8c62f345ab8748a8f3206c88d4ad989922b62912c03d0076174c912862aa8e31d343a382a110cd490e2629242a8cf206c53c4ef99df22a629b0c65125962c243298ae504764d82a31c74d20961d1aa2cc5870b061d1aa2ac7490b161d32a28c6e524aa4f3c5868b270c5a18ac06f94791601434e2a880df172a1c4c4748d5389464b2a2a8c62f1aa61544869544fa8562812a26c6db0f452fbe17e8beea89716cc34288ab05a2115491f86caa87708941525439917622dc1208d98a86b41bc1d6542d85aa099413783a4a20722e4881862ca8331b9c11d8fe50f812c06a0c8b010e2550ae4ff8a0309aa27f2980d30114ad509e83d8440a8331c5c13a8712a82f0b040728893165e0032160c03900760b029dcc2cb082a4ee2a08c02b00522052a05c93714ed0b26164940383a208829ffca3f14a628ac1a78a12935726ac1d553f3915a228c14b82d4a7e3194c5f053e191a64f7e53c87cf14e94f5e286850b0aae1702915c633245618b29e8c3e516d1121e2858487241117ee5498aad14d217ec500521585ea107c90a53cf8ca62c245ca81ab0e294cce2af84ac9e873d0c99953cd91ba4b2c2969138a6c34d8419e53b988e211ac086816e8ec33814998439f8ec20e7a9d9cb272b4200329cec2e512794c9e69a9327007d48de91b8a769b431ffc6d0538d805600a4408538b8dce0bbc0d39406a71300a40d78b5aa6f7443c01780df24f94dd6177910f22220c540d7806b005d435e37387f321ae4dae38c80510e294d8631083a891f734d483e88fb007d3f467e88246855f0fbc1578442a68b168486c887ea6731a44781c427122113fe78184ff2595053e0a786a4a5bf4b7c57b400f82a6003c04d5337855e21ea999c8e12a26238a993c42711f534d669a82fd01ce414247dc0e5165e00e434888fb058314d41604d3590b6090469a86f30a6a1f0a1d1c3a30f7d4c663aa86d315d21c9476584bd09354c46299884522fe3354006530d91e623bc1f288171cc945fe379917ea46f48dc53f530789ae510a980d56b14a94bde0d690731cd94b663f982bd229a4b6438c4e6d8446087c14981e68c33186458488d91cd9389e9a382ed068a3ad45f48b0d1c4d37fe48b90c7161237fc64d4f4f8dce3d3a97ac1af29994bc64fe8cb714594ba60d6915ca27744ec85752e1915635866b088a4a41f106c90751d78fe6475a96bc81914f14a8637387eb288d4a662ad85c0a4db0b340d591269bb718042dd8ddaa33b1fac48e88431226228c3dd91d70b76527a5f2c5b717c944167b891048c471d8c31150c991d6512a650c7c72339083e9a3820e8e0b0bb4aab45fb8bf6328234fc7050d3d02662ff809883eb1ddc0fa4e1d828249b2672c3d71c39329e4368ce4989b232465349d5879a4322491c923218e35cc97c49cf924e273c6268b808eb71d6c4ea4bf180522fc2590c03b1641312e3b28c4a9c5723ac7154fed918e3fb2944c8c725411a9e35b86a68d3f1b9434f44658eaa1192942c40f27fd49f61779180a4f700e4a33418b8de2062a93cc771192149b601c938aa4d7044c9a25263837a4a6270ec0291c393f363ab91b4908f0bbc7e646b98d72211a5a2c68f1689474648b91d083771d6c0dd5259805a513a92bc2f727a14956005939ca4a31b6c9dc52498ed24eca921c00b250947ee46291fa9e4724847914d3590b634d2103c68d040d071616681c499cb1c74672522d919254da8b4d40322d14836463938ca0af231482b4ca78de2329a902c8c7266d46de3729258a147231c8db45ed8bda428a892c8c524c5432617691249c9f11648644e438dea393a59fc37b1c850a1648f82848c3b1a1c30e453d8a7a2cfa8f8c36528c52b364648acca3870bc499c50fd807a49b2819c53d206543b646290ec825f04bc87e50d589064352759c2771d6506fe57b8c6915a606fc49a512786ee449a76ec3eb1db93bde3f98ef6a32719c40a686a4837f20940df8726a30b208c569482f905e070c5cc516d8dce1fcc3898fcf9f9e1c528a6c6e70fe60af438a514b9aa222d289ad1350c56527c38b871b117e201c8855135917a174c5ac512b91b6349c7eb5119a7e628ba886ca4f13f231fc51351098aaa203a877c8ad1bfa16f286fd073035a088c10f82c703cd434e2aa8712a16b06b4a194c878b9a321a839c1a72219411638b849f265140862ae87129fc7069c5ac4fcfa93e3e86acc90cd0f813e2658d89149e4321dc5138a4f13f20d445398f21149d31fe170835118fd359e17685d50ba6437c4c98d669e97013c082806c9e6715842ac88ac9dbf0f5c08986b485b700242ea82db0c653b2678184ff1fad39860358b949c7b09d494894fd062537fe97b88e4976336945d84def853e079a6e9cab310422ada6e5ca9f10422a8a69ec03b2b09))) (q (q (ReplayFast.packedGroup 6 0x1aa41d78ea283d7015c55d804b04f6198c0ecc4390c1229cc53c942f14f629dc563881909ca12fc25e8171296629f43e48d7f18ba373c3d093550c82096c6544171903229d43e38cad18fa21ec57a931904b207ac4dc82b8829729e453d8a77158e298440c8f7880af012c87680572a8a2aec20d827b0cc629cc53c8a7b147a29f40a584d310be2314348868f0cc635fc7b88c5d0c8225440ec899b14ea418463e414b8f9229cc53083350ee23dc46e78c9110f21aa41d782a7103a0514234814b06e627e202bc37b009643b4aa288c51576106c21c86910d1e198c5398a7914f6029c53e8a111afe31746e78641075e555c02b817114ea1b943bd94c117de53d20b8cb471959015e3b98dcf14e631743208d7f0f9210e45308c91056640aa025c04b02e22aec331860900ae29cc53c942f149e29dc51e8a7d01a70ed46bf916f0fae1f5463480d3116a178c17482e70721034e4b788b30b9a321c11680d280af37fc02b4301918e44da0b8c05702e20c0402581730c123c842128c5185de29e4a178a7714fa314453a4f219ffe1a4434790eb1b424e24ad6937a98a31d5c81a4391897a24d2180c6090cc62aec02580571bfe0c041c84b3995221d8c531439194e629e45278a77147a298453e83b50ec6360c25c84e51afe234c940879b0fae22cc1c88f951ee5186eab48a670eda2a6a180c42516720bbc02b8dff00962aec331860914f250bc5278a7714c229f43b18d83097201bc81a84e514ea1ca49408f63105a54d451388c729ad05c6212861b2589012e02b88510d221a3c462804b03b2015c025877910a22314372874903ba1a3c348947b215e518c6288b0d21ea51a44618c4305de0c040b88a3d1e4229f2025c8c500ae37fc02595d918a253d48448fff90a210940738bef17820a4488785b7114e3acc2aa91388097015c6ff9089118a015c21290af009607742b791e506d241bc5e08f11875e275e53c8a75190229f2025c057118a1094857868f13ae198c55d8a7314f229d45308a1114fa289c36a95410f9e234c37e8d7f075e097c0cb859b1ec62f047b990b9018e321c788807d05ca012a0b8c01f0c061a44347913302e2040c085802b021e3ffc31892131c45275e3c0952e80af015c5638a7914f654b402b8abb0d1e198c53b881909ca12bc25c84bf097a2984383cabb15ea06cc38385e500de2cb49d28a268e0f06cc52785c72a6a289c46382ed085250841a1834b268e43ac1b4804d0c0a006c4eb93d7075e1c1c18c55358b9a22cc1a995751a1154b602b94f7957a03a29d2c8c705da56da074ca7314f2293c53d8a7714ea1f1c6568c7d10322bd498c8cb510f6465c4dd82b501d1015e02b885f118a1a443478a7b0ee21da453081d914e9015e53c8a7b2b26015a6c9c5a1096a3244aae86a88adf2314176952c80af198c55d885f118a1a44347860914e6293c51e856f14ea1b940ec94f714c22c346c98cbf1186015c71141d98dca46dc3bd81d928c62c3426293a49b271b9451e8a4f14e6217c4628abb0d221a3c33184d319a6168430194f72bce18d43548b0d028a32fc4618a2710ee0b7c1798353064e00340d98751272a122400f9547017915be462871d0f8e31f48b795a31eba192424d89b3137615bc4e895350852289a2b7cd930bca17a464384c1045a20742b787a4aa6b01bc4e88a2705da54d24e8c35305c20f9c03e8327232e0012324ccd31e8e324432482b513a1564e42f88c5084a0bbc4878b3912662e8c0739592a9af0bd446190eb29ae0d2aa1dc2a7287557ae40e8fc8aa731e0ca9c55e9895e1d2aabcc33514f52cceabc8a670ee22a9a30dcb090c362cca59cc8c10c4a2ce45864ff394f629847f98a76abcf293c4fc95e5866a31c2af1c8c50dda30a278bcaf71e2d578601c803d118a36e4376947aabbf226414887bcabbb11bc056846aabb7075495555d98efe05caaebc8c70852075c17b834aabab0dbc00c82c8aba71dbc50d52a39d664a8aae8caa117b62aa2ae7c8c71e99572e01d8533244d57261798314ab8f2abcace87a2ab873b5c09c89149be30ddc6f850ff834e43fa119c425046540361ac900cab771b948ed55b788520d2aad6d10f2aad568646295a0ab4f50c47eb92a2ab4715242a186a2ab431e0c0e994f50de21d22acecaaf0daa2a82acdc4c50925565600d8508ab273edc8ed558f8f06086aac5c41b10b6244aac4c759151d56166a78f76ab03295c554916f148538a65538a43007e38a46708a2eaafb0da41a255798eba1d8c535557587e22b5aab8c1c1190d55ae16781a9044555a63ab876314c955760a690d8aaaf0bec01f823d28920e92aaac375253d38a652b92ef1551353642986ed1a9a14d426590c1179a0a6485888910f79353637694fd1c520a6c8584b018dca51646a68713271a2c02915c77114c91c2e5598a1d196a2972028c70b00a1411e462803b027210ac915863300161bbc2449046aa9b231442f9125121a106c4995545923e543aa97c8c510be074c3a4952f0e95550e2aa88e895b31bbc56c803ea9c3231437794e09a5b057c69655418eda1dbc507553f83a64e52a9dc4c50a0954e60e9874aaa6f0bbca5583cb04ce0eaa7c4c85d1f1154be37784caaa5b10a4a9a5517885242027eacfd527ad544e837834aa4072c6c2168bcd240506961708079037a0692a88c68f17a1) (ReplayFast.packedGroup 6 0x29f4a178c5121d6159c4288173050a2b1448a8a4f11761a5c3b1876514c228446d0910301be06ae5ad81ab005d1a5e5138697116a0b8c17286e31fb2179c19187288dc719c48164697944e0d4c2e5953128ee54d4aaa84bf0be227e22b3ca7914ee29ec56387c9103231742818e0b10f621e48fb86410c86096c2b38ca888eb004c01c803d00962314892954d29de217c20d829f06920fec8449125053e00e401e86ed2bc2309c6a641b794fa28f45278a27076a0b844eb86ed036d052e428817302950d3e1a983e705c2357419488b500fa01fc37086e31272262456981c70b3257aa13ec2ed068634bc1a540579e8a4d12009c27d04f629cc53b8013149e171462094b314f22b1c0b88a7a802709f4025805700b6004c428814b922e1a5c8178295114a4fc4217401380ae28f413e804b00b629cc0a5866d14ee2b1c53d8013229a29e41a7881908520764513434f94f62b1c51e804b00b629dc01c803d14f250bc40c81d9144e231c56282ed268e412c1a5834306d21814045801b1bae3f547ed8c9e83b347dc1c0401384fa2b1c02b8a3d0096016c21c8a73029619b413d86711a0e252453b8abb007200f453a81d910b62b14513910d10ee0d4c1a78c7f07022c64009847519121344530801908161c1c1ba92028e0f244c48a88b711723d5a205d2192721015e13d8a73029619b43388037135e09f453b804b1a6a1094a178697158e076469a8a79084a1a5c53d881906f609ec01e88eb180e298439389b9053a2fbc8758707142251dca148fc30816015a4dcc4251a6a00f4562891528ee22dc383c789279e434a0eccac7087203a20a5c27d157609ec0a58a4f0b8a31040ec414b937209f453b8abb04f600f402584391bfe2b1c53d84f7158a205c42d8a790296139425784bf097a1c1c53b8a750eae10e413d84f7158a216c07449b984fa2aec13d804b1a6a109434b89b903b2293a4dcc27d14ee2aec02584250d2e2b1c53d8d3514f22064272814b087253dc21c84bd097e12bc212869714f600f4383475b897a12fca9a8dae8d2f214448b89128adf17542b7468fa1b22bdc1d8843e8c930ec457b434980121bbc1a487508adf1bb43de928d11b2367a1a4c5d30912489a13ec04b224a10a414d829f07ca43b467f885f29de23144668abb04f600f43048a73147a29ec5278a2705c20d4c13e800900820fec53a83490ce219b4569832909533bf4a9143fb8dca4b721a4c35305c2231437c876906520d240f584af0bbe4304a5e88b486931f143e38ee914f109f68768a4f224a10a4513835329de28f41708cff14f60a6c14f83e510be231413d8039007a3edc3a8947b095e1d4c58f832900fe09f42e388c10ba62c342f18193099619b40ca84d32b42341c5088949056e47e213ec85f224a0a7c4628fb70ea253bc01c922709121a5c006404b8d221a3c025803e83af1b9c96c4057875e3a7a025c04b1a6a09f40eb85c5083610e455d827b0cc629cc53b8a7d147a015c53d8259144e231c7bb83490bca171c4578c87268e33645088a75032e49221a4c06f17bd015e02581d70b8a29f413e8a7308362aec42d8663123e0b2c0b9805684b30b846bf8f711eee096425f8d4f00fe0fec2f29571065d09f602586ed03ae55142e284391576216c69a866314e629ec53e8a3d1afe3dc413e8f39095e17a4037856e84fb34d451e86ed118a216c13d86910d1e198c51382e104b212bc72890c109522c340d9829914221f0c1ab85350c4e31dc19592bf00de019ca6342598bd2360403f8e751cc63c320ebcabb009634d4348868f0cc609640eb89d102e61824331804b1a6a09f421488c70d2229cc5278a7714fa28f41da89b90c9212fc25e8d7f172e45bc31a86410f8a22841a4800d161a01049a38cd9142229d41ae8edd0eb526e63b187570eca298453a8a110fd6575499689f90b2231c2324c04b1a6a28f453e8a4f0852231c348866313721f145cb85e3069218d445788a12972192213ec79702fb293c53e8a3d144e0ed443b835305c2101c795838b071a2f140be8f0904f9274655d827b1266338471484f794f62b1c30c8a3c83af012c0eb84f713a12d1e3f98ef700a21c620ebc04b1a6a096455d827b0d1e198c53d8a77158e28f430c88c70852075c36888bf0dce1bcc8ab8649097229849a38e270f1e0da4302801b241119262f4909f0e51075e331827b1a6a28f430c8429118e0bb43248f4d22fe075c0064619949e289c43b835305c22f1419481c100fa01fc7ec84e50bc6208c2e5838084b3096402588c513a21bb442d8d350d1e293c53e8a3d076a234c3e295830f7a18649ae8299184e132a4e8c85b122e44ea12cc04b0dda34d412c89332162511c3e289b9949e29f44cdd16f147919269ed942087230ec4731425994f6012c46286491a6a28f453986ed1576216c30c84af072210a414d928d0ca60962324c6ed0ea61dcc8798a108c33293c376885b21823ce40d98a2710ee0d4c5e243918cc62aec2f4806f009642c430c8a7310b634d42b78259947a293c46686ed118a1a3c3318609144e21dc1a98bc50366430412c8a7503d61f1422842598fe646dc45084ca83d7178c2e588af0bd21bec4e895a31376192424d4057914a22ac3e2859104b1012e02b8abb0096106c33181eb1882214448f82cb02e6229445587c50b2229cc53e825991a6)) (q (ReplayFast.packedGroup 6 0xd4009804b0c1241d421182f5122224cc4458849109e00fca7c80e5025a0eb41e6818503222d6c6284051806a1824028827c8acf06b438d42db972e288213eca3d10ee2232096c0e5084e0e9a028c051157600d40968a7b02e6012c5398a7714fa293c513827d05b61d943b18a1114c2159c2d886190c6a2c9c7c790eb05f60684aaa8da113f252ac030900c8c33213c46887c51f96229c45e90eb0dd60b3cae045678026012ca24803f112653e407290eb29450b6e5278a2714f250bc53b8a73009620bc2b3884f05b6224c48a90eb11761a5a16dca77285e159c2b28a79149e29f4513882f06a629cc02583e5080e186431a8b2705b63e3a30cc8d511a2464c1dd91e88acf29e45278a27105e29cc009804b289200fc44994f905b743ac17d869684fb29f453c8a770c1229d462889d718c21d5ca24810104f90146096803500961824462805114f6212448a83e5111901460288035157623140258849122a109c1f2801314e629f453c8a4f144e51241a9840705b629d413e8c610ede1db431a8a1114c22c9c7c781cf26fd0b6e42488c50ef21b949c794e119d626445ac427d8aca29e453e860914ea275c3e78c610daa38c41dd86350c822c9c7c78af7004e31a40ba89c7190e40cc3718b4b1f361e9a096c035025a21b43048170846b3f1c43c417194e6159c53e412d806a21b4499804b0c12231448883e5111a014601a8933009623145e88013267200fa01ac03500a2310453d405180a2012c01a8cf3296621b455e843914ee29e4074ca73144e20bc0b84035806a03a40258013118e29ec8438b31270503a655d8051006a09f453b804b0026016c30c8a730eba21b44638a79149e03a476482db122a0f94096834d06ba284411a81ad11fa44d2096cec910321d7443688c7056a335c57a91f71fe606cc096867111fa284415b8fc924a2405473146718ce205342f2844300de0adc5bf8a10825b06cc1768565118e171c2e685db0bbe5084875812d1d5628445bf8367035a02148ae412d829a464c778812c85b73b2417687b51612194c32888dd035e1c1418c804f05b51866436861891fb06b489594328f6b161c590862a8c33231c43284ff8f6a00fa13ec013006a231c211805110da012c83a8ed7079e44745d180df01ce09f471c818908f3099c1234391835a0dd41894035806a37fc53d403594f2014455d839110da29cc53b8a3d149e289c563881903b200d43368618856b0ad43e6887a872321b40288abb05de0f3c1c88abd0eba1dcc4d78a57145e285c0d69063062601841ba900d13fd0e460288abb07220f3c1778a7314ee293c5138af528ee06b46cf439190da0144074434f81ca109c48a88b92206194431642498386469a028c01300962314028891b03d724445e8838480a3012c67f805114f50286176847880a3293c05081eb0dca573c0288013197e174c00682ed0dca076c0d3819317e209220f9c19503e50b660ea9394814307ac009804b05b20d7c1ae8391085602841a78a18814333fc050434f869e00fa1c8c34d118a245442e803f05da4d6c1a2808713dd028653a8a11195a065405042d983d601440258cff118a004c1c8803f023210ac48a881705b213fa23cc0872af90b665398a7914ea0b643b48c7d07d2446c8dd8ecb08f216642d08ea689ff291452087690f8e4d6c47e439183d6012c67f88c50026217448a83e505b10d3ea888cff26ae08d40509225033e0034586915a85b329cc53c8a750ed21f1c656819520be028450882b70ed6351c2219015103e48ca050c2ed26ae0754a72943306ce457405082d9043107ae0258cff03d629ea157cd4f126a01f485b41eb949e289c1a98051147a0b8453c88770026012c4628f89007e29cc0f5871d06520c9c03781b31d920e442e385d3069e0fec11582af12020e4c0a280c702850e460d98a4f06a6046453986e5118a230c69882f3001a13fc40b8bf314220adc74f81b91f9240541c84bf38dca1df45f98d1289ff2314009804b122a4e5482341eb809633fc53d8051119a2aec30481ea87830b8474441eb94e628f453c8a4f10ee289c53a82e106a61da436a87c7116a0ca42ee85df03d50146025801300a241d42118c7680a3012c4628013193e109c1e084ff0dca24049c78daf05de0f3c67585d3161a069c5ac9063062601441bc8e610e31389e3b88773141d36be3be94508783012c67f8c9f07ca0f02117c22f0f4d0f061bd88cd14e629e45278a7b144e29d41a987c7195a1da482f8daf14220adc74f8d47202a167c1e04dd78de2073ca2a4daf879e0bbc55d8a7314f2293c53d8a2714ea32b40ca8d9fa0c60c4c0308375201a27e26a6cd4d2ba62a7a6a6c7731f3931de63b8d2f90ba00fa64fc8c50096245442e8013007e31de0728ba288eb11d454f876d14d50cd653c8335237629d2446ca7d147a29e45278a27076a0b841a9840711a61f543eb838d111a0ca2638c6e524b9274662c92190816491c28247af8f5e3d524a4c0392a0e00320a5ccff029511d63b4922a802711d40098abb009618244a489d097df006497b49d194e629dc53e8a3d13a221441428ac5149e21dc51383b506a6439c0be86db01a5274653b827b14f6159c42d8ac5144e3ddc97782590cda47aa4dcc35321cd26be548875d15292526009804b084a224c69a8475157609ec3048a7314ee) (ReplayFast.packedGroup 6 0x386c53e40518dca1de43a3404b94ee35a453a4035839e415a009d3ff1521003e02880350026012c007817510b2075c83e890d22d205dc20c8933297605f445e80b682fb14cc42c95cb15c618cc59280dd09ae49da05bc53310b200ec3e18b451e5a43342ea94e7016d05de025803500a2003c0ba817710b2004c0eb890d20fa114c0be805b0a660abc3738adb0f8641cc93a42af806a01440078175009605dc0be801310b2075c486891f14fa29dc51e8a2714ea29ec17086d319b622d431a85c715c5075e29988b711722b6c3e195cb000e09120bec04b006a0144007817502ee14cc42c803b118a36e43768df32a22186456d87c30c3e114c77a927513da1d240c78fbe82ef216458d907d122622dc45c8b45126505d601a801302ea05dc463817d083200fc66c83650142359a0bec04b002600d40be81778096004c55d803500a2003c0bb81d704b329cc53e8a3d144e00fc53b8119083a07645638a7b1eee0964411952884b30b844d691f7190e0abc49a81c307f201f419741d7870a36e20bbc035001e01443cb8abb0c1205da0bac00f00a200d4009804b02ea231c07181d70832076448a8817157a29dc5398a7d147a00fc53a8a7b1e6a04648d38ecb1ee21f643a791971dc24e020ebc04b002600d40ba817d918e003c9c1891520b624420bac175001e00d4304879700a205f455d81d68493209412441d9923e567a0ebc439002629cc53e8a3d144e00fc53b8a7505c204643ab86d3116a3cd40eb87290e4e177c2ed8817065e337c1fc891f04b229ea0ebc5cd0b96070c0e08ad7190e3f6433685f112ea1c940aa856d0d5105f655d817794e629f40be8a3d144e293c43b83b5137105d60078051006a004c0258db910a600fc1f2841d036d04b60c481de801f012c009803500a2003c42c85c50a661c1c58d88c7121a45a4a5d803b025a22f43d78ae30c661efc46e9437219a0c62096c53310b200ec56d87c32b9e2c2486680b7a8365052007c0350096014400980b7001e038c0eb400f957600d402590f9002602dc0718abd00a204b440b805b19e6231c539803f14ee29d4527842b234e3a048d181b30e4a12bc0ba94bb06960d0c0378087069a18144fc800f241105d62e986f3284104b60258013118e13fa071d3831b7102de01a8051016e214c0eb8035009643e405b8853157a01444298817147a289c53b8a751d021c9425f81d90b8a293a05bc04b006a02dc2e2801300a210b47f481750a2204648b483e521f22aec5398a4f147a289c1a982e1025a016c2688a77158e35741948b190386070403e84f71fb219b42ee81d9165a1c7c23f849523ae038a0bad43d06fa18ca096c42d026648a437688c5144e28f41708a4f06a644346ae81b30ea21d2426584f309ea02f4841830300d62c44572837d08a102de01a804b0b8a43e402880131b722454489870700b622dc45c88bb0a6a134401f8119016e05d42888abb14e6293c53b8a3d144e0d4c1f382e1178a2c6419481c300fa13dc7ec866d0bba2d9c36e847f092a3a4c071ca7513a2125c53040b780b6079c006817701c6194c46e928d219a267c55f8a4f14ee28f451383e7221a2c64041821b043a02dc0a140e7918e108c83e9417007d014601a804b025a014445b88b9120e0b0429994ed0f850146028803500960b0442c85331a9633545868b450c6622fc073931085835124096c035025a22dc45c88bb058221642668ae31d662c2ca4842c180a2012c01a9417002600fa096c05111f600d2028c0350026012c0288859289200fc16080e5165e3d0c0068b27279a22549b040518026012c1a78051007e22dc45c85331eae3d0a028c04b00260d3c48a890d007e14cc66a8b0d1bda18cc46c83a2806b014401a804b0c1204b42268c31123e05c22a8caaf17362aca226c12d089a00d402886090aa205c23b6d1270306079a2a8c04b00b6004c53e8a7914ee50bc5138a3d0aa229d43388c4b142119c6169837116f641cc0f34551947a0b8448f801300961f3c62588b51422234446985c705a618d41d7862b0c5a2e1461a8b82889b1824025803500a204b42098a77285e289c05381711422247c3b291c912250cd64a88c69127a0abc03e8fb0825b012c0288619118a00d40098a7b025a10641d0881710ba00fc1b282ed26b602841a18a111ace006c39987430ee632fc90b921d0a120cd2096ca7d14f2012c30c8a7b0f9229cc46284390026289c0968a3d05c2154401d856510ba544448a8453089a0f943388a7518ba4e3c32086432af229843b88f711eee21e4440881f1686353c1ab904e8ce31b5466d92490c6a065418d88b5286e561a2a8ca7d14f2012c30c8a7b0f922314009803f083a245448888170ce229d43728c5d0c6a1db458085511e7e23045869073034e0dcc7a590288edb29ec3be877b142255e49814671902e3a045be8fc0825b012c30c88c50026352c1e182ef10ba04b401f4619918a212448f890c81a71bc44f54051806a18640288abb009618245398a7d14f2293c51e867100b629dca178b970c82190c84480d306be0d744fc8a1105da1db2069c3b511a6034c3eb8f1721cd1db60d6955529961a5e03390ea8ce329f45278a3d118e004c02586711266212448a842b007e1a5c5cb863521121b94638945903b637b234bc779211119c64638bd12706244230cc051118e)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x23140e987410e8a4eac006844d086e00fc23885a9125614242af8e5e89ef00641bb80bb067e22ec18b819f1b9a13da2edc37711760c5c0fd819f0d6a0f541e18b3d185622dc94f801902d6057c22584610bb6177c01e81d10542232c00786951225177e45b81e7007e231c2d485df0a12162c6e292368bbf125462c855f24fe22b455e8dbc8bb700641bb88bb167a0c5c0fd816b02be1ad423083d7116e4a7c1ea83c31dea231446481d30e821d1453f803f160637144e885a90b1e14243318495233d171647983fd147915d626884ff8012024227bc3770d6a0f541e18ef507ae22ec61588b7003202ec641833f0c02232c0f3800f007a0a8434a8b03050a13d653e921f26d113361bb844d0d6a0f541e188bb185622dc94f801905a60b1c22e803f0176320c2d480850c0214244e888cb0abe003c93f86af092f487c53e447f827a10da226c0830747057c60a4385898a4eaa155c2ab07d23daa1bec6e50ef61c4a1a4c5810b1a1b3219bc2d505220a541d243298caa3f5a181c5c91bf109f63738fe50e3206bc0d3927f0aa600ba11ac1b30e95075e08f811d065105f653d800f0cc629fc6578a7882e73b94690414b801e29fa073ce41156103760be8a7a801f052c007868701ce037401e885902e6075c48640dd8296039c11a800f0d0e0374ac58a7b10860e1206ec14b01ce08d41818349001e1a1c0db827d00b649cc53d8843121a40bc48988b7117646741a78337247e56345e6842d0c5a0a6c14a944701ba22ac3e289490b7656040c99569032a2d74868434f8fe2385445243498296039c1be42358296039c93983490746241c007868704fa0c0c11a958b1172178401f8163069e0d34a20434f8296039c93983491172003c34381b704fa016c18182352b1600fc19b837d116e0d3c31a88d119b61f1453a83f9835e1c521a7c14b01ce49cc1a488b9001e1a1c43681b704fa0c0c11a958b007e0d3c51382e10bc222ec79f862d1f223d2c59e93148747003c343827d24e60c0c11a958b070b337c01f434f84fa28f21a4c00f04fa49cc1a78303046a483c1a4437da4e629f21a7d27304fa10e411a830399c20c0a13ed273264d06de4628d4081cf003c4908a4f0296039c0db827d22de2e5c3e28635099a22f4571427d8296039c51e81738a662164007868719aa2c34a0986332a660be2073c00f123a29ec0078921149e003c343814b02e6246407380e300b628f40db88c722de1f143ec8a750dce33642e985d51ece1c5211fc85b1589038e6dc842901c5039e00786871a6a039a11aca7d0746293a0b9c00f0296248448c891d264e0cbc53e414b94f205cc0078687046a08fca88805b04fa052c427944b1225052e13e8235047e54440b9814b14ee1b6c00786871b3a544402d878d144e29ec40c8c0723fe298498b8a110b5e0dc4791802f059a06a4aa88575043509f60b9800f0d0e08d411f951106fa1a7413e88c7121a34fc1a7863520050d3e2c085870076003c3439415162e1b2a13ec8cd232a0d3a11fca7902e60e140a5823504fa0df40078303069222e4527800f0d0e016c51e803f047e337c40b8a77285e289c007868718963f04508867114e90e1613e800f029623141a4c03f040e293a13ec37d02e608d40a5827d06070c0c01f427d919a10e4304827c82e729e40a5837d046a0d241c283f9007e29ec007868702e616cc69f884f114622ac45c8271247e1b2c315862d02064e8a1a4c385001e1a1c1fc869d007e0d242098911122622e42c3844c869321b41a4447b918e108c488438587f20e1211aca79001e248411a8a4e88a328341b089f4889b321462e42ad855a353a11ac235001e247453d423586fa08d43e4899a885f45ac6b7887887f71f2486c8d4f103e4d5443e87711f8d08d653c837d085e0fec2b2800f1242247434e8a7714f6293c56387c91032301c11a442f94f2052c1be842f07f5111e7e38d46885f21740078687118a24541f290750076248448e869d0c1229ec5278a270f920d4c46b8f6f18ba18d478992d51f1e15142a48c7d14ea4e3c53092550ee2351c50843fb86fa003c48e814b007e109c0728a7914f61f2446983af17810df60db837d14f90fe60078687084e039499c91031172192c316437d801e1a1c1be83f91bfe11ea1fcc37d001e18740a583f91bfe21921fcc00f0d0e0fe4488864d0c3a161ca0a839919450df61be814b070b544401f437d801e1a1c1fc89110c9a04e4a1e8b351a1506de007891914f9052e0078687036e111c304800f0d0e052c466837d070a29ec142827c870b29e40db800f0d0e1a74217814b119a21b41a7841b122222e453b87c9001e1a1c62e95731c150df60db814b001e1a1c2128913053a244445d83a5075e214446688d30f8a3d441c2837d034e48fc9d9414b87f6052c53e4447807a111c562442f918a217c486414b801e1a1c30e814b10be11ea1fdc1b7001e1a1c212891114fa0fe645c800f0d0e193421743a3947a4bbc5134385916e4daa1bec273046506de007869d123a248448c81b7069f29f41a4ca7914ee293c5638a7b0f92301c40c887913b63f1a0dbc00f1232248401c803d0d0e2314a77885f224a2b141f2829f06920fec0db432f947a289c52792ef14f50c0e46386911aa90b064288300855f1e142de417d976229f20bbd10d147905d640088a6816f) (ReplayFast.packedGroup 6 0x12ae00c837700aa0e140418085012201ac04f84cd08ce1e2c3c484ab246e493446384190d16083a266c3d909ea38e471a81a9041a00bc234849d26ce130c6fa446789560e1412c878b0f1201bc2ba4091810612ac1c282590f161e2402a8377190647c40b584f6810712ac1c282590f161e2402a806f06ee00640419133012205ac04f82f3157630ac3364259801e0572041c3850f121e2c255805500de0ddc00c803b010604f40af813f190601ac10b802d08ce13ac27784d1091209642668d73249a48da266cabb014e29cc02d861c84b304f410b813f007200ec9e0806f0d8e41b42b18abb0ce213344058ae104b119c63a98439229e2e8c5728a8101d3039c53b80e914f5119e09e82170f161e2403784671c6a127428385b50ab2156c2a7906d0aea0f644744575957619b2233c13d042e04fc3c4878b00de002c27a85751576119c28392190ab241b4336c5db0c3b33c4538446789ea2aec005806f18b231148368467033e0bc49ee45db952a2a5c547921f19b515d62da8507188a1b1a27ac19f05e20f649ee44cd957624ac2368467875e19b21c2c4ab00aa0ddc00c83850076021c86f84670016482a233c05506ee0e140af8c8300d612ac043801921be00ec8968137027a38d430e8e6d0a160c240d4831122ae12240178bfd0b6a15642ad906d074e3e8447484f4870b12ac02a837700320e1464185db0b8215d401f8e6b0986162c266800705e6021461581e704420b4c2338455122648da2bac0550bb612ac1bb8019058e449c110819f03a215d21c2c4ab00aa0ddc00c806700d6027c1c28e350c3a142c261803f01220b1ca01461d9c6a127498b802f059a1872255c05506ee00643c192310e8a12ac01f84c70bb6143428580671c6a160424f848717ae0242255c78306ee00649188055010604f40af800d19061314035850d0a16155c10bd317121600ba02ac377003217ac30082170f0648c402a803b0e3e0ebc1ec8741262d015600c8377042e1e0c3a28671014a0c5c0548601007e131c02a931709560c6c0fd874d117e2cf2255d3170f061d1401f84c70d0e315c048800905e630ac25584730a1216c44954055842e1e0c00c80550ded1d160e982c704411d060378083001a3edc26293ab0ba619b238fc0a5042e1e0c18b8377003248c4054831b0be200fc041813d001a3edc23484c50e0f07ec3a646f7898e1abe2d4850880ab029410b86870f060ddc00c92310c0212742ae800d05e6016402a8c2b062a31642f583af00de18c433646878d5e5202338c0a50c0217ac0378377001e1a1c338831a8d5f128c6894687842e1e0c052831706ee00649188601032a06b435783af07b24c5c37b82c703f61a1a37bc00f0f0608840e98707083a04fc9af8db90ded1c1e007803f266a131c2d495e30a12157c45386f7a6864fa2357c2170f062d54052831706ee006491880a90be21a1c0fd8469083a1aba343d2ab007e020c0068fb721e1085e10b83770c02029405480190b821a1c37b891b0d22003c27bc4f714f91bde236841d08321abeae480908d23247c5c24687842e003c30085eb00de19c61d783d90cdb4d0c54b8cf11515085e00c8377014a1704338821706360f6491b45c184261e2486f421786ee02943388687035a19b491b9317185647c41798091027a34b410682170b811a1e45f93a1185606b491b4671815202941bb801905a61e2c8679127030606b430e931707ae19b42db8cc1001a1bdc22684d72572229a336c19f035a0294336800d0d0e127433892368d0f067c336800d014a0ddc00c83d9185647c44608091027a34b41068217275519c600c878b0b6e085c284466d835a02941bb801905e6021461592370f1616dc10b819f035a142424e855f001a0bcc615923705a6229c11082a103cd17069e0819f035206b405280a90c020ddc00c9317005e17c430e811705a6102c2e08509092a12ac0048091007604f4434846d12564f645d188d926491706054860106ee170401d857f0cda4f04048811705e6016461586330cb119b61768b3c8c3b17c411084690676079a2f8c03d00720b1c1108bcd08d1176e1bb80191906143428581650aae0c1698b939b005d085e18b83770032085c110912703060c142ba8d65010a074401f84c3099915d60f3803d007215d2182c2f305da079c01c8090842f0ddc16982c7060a117c233831b1f1631bc64181950bb6180446082f305da0bbc711800d0912130c10b8869150239242f0c0e714ea177e6568a7a860b0ddc00c85db05e60bb41788e6d01220c1409e815f08d9176e16983771856555491b44cd801a0e16048833f833e073410f431786ee006445b88b911761ad494f8c2b062e2cf40cf833f04420b4c163844908be117405d8c83070a176c01f84cd1196021400684c32755133600c83770d6a0cfc110845d01760b1c45d88b7253e30ac59e8317033e0b4c224845f19060e142ed803f117250840488009099a38cc84245db957a180445c88b7010e020c09f88cb001a003c48993ab102e12bcae884f7a43e02da1c2c3770d6a006419f822108ba320c30080bb058e0b4c45d8317033e0f0c59e88b7253e22e44628a7f09ee00fc0418385001913de263840b0e96205c2c6821721290cfe1bb88bb062e067c35a83c3167a30ac45b929f117200640fd85db0176320c19f860109ee)) (q (ReplayFast.packedGroup 6 0xa8c14d840f0836086454081950a461bcc94640ed80ce13d400680af04b20f641bb848703ce13dc26686930aea2ffc189821901da22fc460814308ae39e22bac259099a2a0401d8869005a065410684690822148c572852b2649148e07385df1536372c69044f780ce13d400680af07b20ddc01f85230a16507410684f708d1142e45f88c1092513de1ec8377041a11cc48d80a7086d121e71c820d03fe11a45bf8417116e22e45db803e82bb012c1ec867100b601541bb801902ba0b34163802f062e019c05784f5001a13ac24e8cc1095614242458487283a07ec26693e309db105c1a044cd92361074236448785da0c24736431787b201541bb80191856305463782f302be13320aec04b09d20f64338805b0c0201541bb80190442449c0d98195035a067c27691f11856305435a8487117e0bcc177815f062e003415082991c5a4a340ae8abd15024fd40738cad14e913b63389127035200bc0cf83770032088402583d900b6019c05789930be215d425544eb87b215642ad88e889d30f64338805b0c020ddc169878b18822f848e790e90ab2196a266c00d0957127401f84c30d5d0e1653e921f11a10c5e02d860100aa2f7c243803d05420a7c074891482e301541bb8c1506361174893404b80aa0ddc00c8171028a02ec033804b0f12437c83982ed269e0032025c05500320ddc0b881450176019c02584af062e48dc338837705a61e2c8678467224e002c4c9431782e2051402d860100aa003c5ef84f705a61e2c18b404b82e2051402d860100aa012c0078bdf09560c5c169838489571e2c1c2c5db1a3629c218bc4cd090d012e1bb804b036648dc16990ce82e3016c30085eb06ee006418b84af02e2170428582d3219e06cc025417180b60c5c27684e909e618042f583770032019c05784cd070a13ac0cf8311001a130c01f857504420b4c2558609001e24ac2368141082245a40b8457583f618740f344eb8c0217ac2d49126870b06b483987171982003218bc37700320c5c03383850f1215d21c2c05b062e02bc03386710c3e0e1401e86010bd601541bb801909d616a41108487224e060c5ef831108ce24ac64643178ce2187c1c2803d00b618042f5805506ee00642e08c1509d616a418b848717120bb422583148ce301541bb806b02ca305230fc05506ee006430f878921be0bb420b9145253d187e02a801906ee057c05d803900b618042f584eb0b52449c24383110c3b105c69645a985a6142e255800f246d121e1bb80190eda08821c2c05b0c0217ac1bb8019070a019c01f85c1060a0b1c24384eb8f1609642554487807e03a41108bcd20960a6424385b7114e157c28444878956102c304889302e2187c3df4385890e0e1412c803f099b015400c837701760b1c2f88311224d0e1602d86010bd60e143c4878b09550e1600c8377070a016c30085eb00aa119c25590df201200fa233c377003255ac233802e890f00641bb838500b618042f580af0b820c1424384ab0f16119a255c5db1cde12aa243c60101d2006412c846708160034586849d0c5615642844467803216dc2848083893a003202dc05506ee0064617808300b6121c233850b099a0964275450b890e01546f8815f00320ddc3c18745007d133626684eba25a142c9eb85572ad600ba233c05500320ddc060806708ce37c40af8487070a016c0418c2f001a1314245848909d6133402a8df100320ddc0608067185e020c02d8467090e057c1c2800d098a122c24484eb007e40248968e6d21be06a401785b709ed13ae12c862b243644b2243c67100b600641bb80550182019c041861d001e09642758487059a00bc2d4850f094648da243c67100aa00641bb80c104b2019c0418221224e060c00681ad03522c342618487275600ba338c08300321e0c263850d0b5200bc336c1a9059a449a30ec05b00aa00641bb80c100ce30bc26684eb09ee15d686f90eb05da5552275c37700320b4c2d88221224e14340c184c3001913363c4878b09ed119e02d80551be2051400c8c2f0cc6119c73587890f161e0c12c8abb0bb612ae24b86a488cf01546f8815f003230bc0744385833e4df401f405b80aa37c40af801906ee03040338083185e0f6427a800d00b61234233802f03520b3489387050f060e14074448d898603a634a800f0d31016e00c837700aa0304033808309ea00341ec8df102be016c26284c3007e0b1c804815d01d2433c14f8c2482bb003c945815d035239b2074c05500320ddc0608067010613d40068df102be130c01f9009058e0f6461780e908362f3422c840f150234cc10c8ec5032a1782074c0551be200641bb80c100ce020c27a800d02be130c01f9009058e123424584c507b2577448d88cb23ce00641bb80550182019c04184f5001a30bc6f8815f098600fc16383d92bba246c540812f17461314804848d091210e489382190ea61e2415082990f8603a202dc01906ee01540608067010613d400683d9185e119c01781a9038a4f747dd88bf11760b34a1291270f06079c150829f00b61e2c48a81e705420a649468a810872449c3a9878901d1119e24e850b0a0e1e2c2d492990ab223a21c2c03d0afe079c28381c5093a00ba048c5610cb5020e1bb806b02ca320a02ac38500aa0ddc00c8083010e0214048806b013e133423384ab0b5e16d401f8415042d) (ReplayFast.packedGroup 6 0x1cd418981c51e96067c04686310c5a155462c91091c5a1614722802f13d2056a036c8d9124e249448d83d906e201b445c88bb11921ad434383131e9609d40cf808d0c6218b42aa91091c5a1614722802f0a6a056e01f844d001902365408a7f11e60f945d1898480db2364493891b07b20dc403686ed15ca43cc046831b062a31bc17782f3001a2d540ad8117027203642348a8103f6370453f408d80da1bb48798ae5123623644938371020a01a4085874511820bc417782ed0612003404689b70d262a0453f8b55175e050a5aac6ed007e54347f5474580da2b9408580690dda249c48d83d906e20c4c461819f161a0034540848b0e9a07ec073d3ef08d101b60368927124a246c1ec837101ce1d14543c6e5253d1d1668988bf05de0bb417993290e8a127ca3494708e8b230445f803b28b2531491385e1950205ce7208a7e81cf10c471e880e80db157c2aa80e700da22fc460947f265101b607387f91bae201c2ad855f0056249c302892512360f641b887c518560c4c7a5806d108e01349bb8b55150e082c28740e7900e1fe42ad85550abe00b401589270c0a246c46c892507b20dc43e28b7b01ce143c28284c5265230ac1898f4b00da067c0fe820b00a605cc42388c30c62092c39d8a81054a0f944798b6682e7065401f8e0507563cfc54085e081cf2dec1b8801d0e8a00fc54388c105be0bbc79f8a811b6e22d407386d502e52a1e1ec8c2b062601b40ca805311861b4423a86fd14e90f062e483c095072a0c5438cad15112df63c082d304352dee9b3935a96cf281c63c8a3696ab00eca5f846908d6249c0b74b458f561d1a59fcc7f14952cb60158fd71da92c9e42086ed0fde229c2a787ba964b2fb401f4b2182d618046f84b17919207543c08ac496171b2c36485bb0c0d2c0e376884b123e23140db91c70b0a4b6c9898b4c95c7131c7234adb8a8a351a562c6ed1f4d2afe490950e941b29d43b48a7a93df099416b498b95324fb4678459785c221e443d859713164eec81d8ad293db39cc52a45dd99ea177474b48518c02006442849eb9f063f124edc18303bd275e52f800f14a12746214842b2bb600fa4dfcef50f8526e61ba80190f1206b4aaa907325ee310c17994b48f3b1e7430649af801e26bc3de87bb24ea00b493749af801e1fd43fb926f24ea1f0a4cfc8ef051e23ca4cdc377174926462f786a492eb00fc345921081db03b45ca865707a623924a4c8730889241e47286571d8912463df8b03115212442d98536920b4b5c53d48fd9636243c2c6891091f700f421a48dda2ca1c4a46bc2ef079e4b4c88e489585de0f3c47188e516de2e54404810929ce069c93e489387be238a446ca650f8e29a2445cdb314e90fee6408c6102021f1c3b5881d07f521f600884e090ef246485d832911c5138e0de83570eca1c9c458832b064e049c36e872b1ed2188c03c807d1fb224d47c084e283cf079c07648698b9219e409285e308fa1472432cae511d121667758f3d0d4921462dd878b0a191c7e5b2875d0b92318c25c8d050cf61c7a426c2d30f1636d2400c7811ddd079e58381e68f6b1ff464d47af8ef61d2a3c6c02904764a323b6c9251c051d06463890d121e1a2c7f6471f80fa2cb43958729104a3b02382c5570aba1b2a357c2ed253d1a6623394c3109a358234ad2830e991a1e45d88b706e24a7a338c3d90ffa4292336c55d29ce196a324c8bb1209187e36286cd021e05b2241ceb3022a1bcc38c855d09063464017461d9d661c622efc66f0cca28dc0078a288bab19e466445c1876619222d4c9bf14b115d6956803e8a47395c55b44fb93d601349a044f78b0a020a279c8bd0ba6175400681cf1d2913ae5dd886289d329fc0078db6896f288c8908a3489673bcc59f955e89572f14a54832c890f289c4de832c88cf530c61f4457807a0b5216dca2305b628d2226c2f301aa5232205c1d121450f4617d948e874755bc01743178fb646820f3c8e50ff635ca0b8c1af005d057625984b715a9053e31d814e81db238c47083d11ae5020e09f80e880b71b945eb8acd082e2d5a02ac4c5093e1422025c37700320154338804b0f061d1491880ed005e016c16993af224e020c01f815f0176019c23384c51325020e2db86f71096157c453405b80b6057433880ed005e0154025801906ee1e0c3a2860101060bcc033844d007e1a1c60a8171098e1bdc20581950abe079c1108317075e0f0c77a84570f7e0e8a22bc317075e0064025878306ee1d140418067089a00fc0b881950d0e057442a83a3a8a64fa218bc3770106019cae441e788ba0c52041c67101da00bc025837700321e0c918808303ce131400641e78ce203b4017804b06ee00643c192310e8a015400684ab0746016c057867101da00bc00c804b0f0614242ad85910c02344c205815d06ee1d1437784ab2b3622e4710874d102e079c18881fb08d211cc20e892a83cf0574076804b06ee00643c19231224e2ffc153927f1ea221f453d415d8ce203b4017804b06ee00643c192310e8a13ac18b8067001a131424e850881db012c3c1866c809719c402d860100aa0ddc00c804b07b213a40ae878909f613cc0768305005e019c05781a9038a13d410b94331bdd03b61ec837701da30ac63782f3001a142c2a9954281db09641ec837700ce02bc27a800d01da0b1c8048469053e))) (q (q (ReplayFast.packedGroup 6 0x23944048d7280d301a40064ad998a64fca543c4e72795262e345898a95073d2c18a49bf8b1a03a24dbc1710625264e2368473052a0b5a4c5c68d007d2616265933b17a5242e2c48da891f713a42f3406380161bc474a404381360274021806290cf002c00389930e661c523b0c13302620d2a3a2c755104653ac43c473f8da61b640e34737807623ea39ac2ef07551cc63de85870f811c1e3de87c30aaa14da349c90d121e3564a5345e1836632e22e9c41f20a9142e01d803d086505ce0b98a7289eb0eac1d28139086913ce21888e2899b19d4ac244598dca310c94e871482df4ef40b7444d84863ed21d4c83707fe23c21c2ca2b19ea28fa186c9291e150c2636e8eac85e7247445c9244858f281c40d8a00842335cc36290f711c2156c407420b807e077c96d420584ea06c2097c77d150d02ce46090da814b1bb442989bf2181027e376855524de2d12033c371014a019c04f800d05e24bea04fc09f014a012c026808d1fca4ccc376848b091202cc13a83091a722c4409787c3040a3cfcaa3824115b10816053820a82e755e4351412f8dda1cfc46140b3813e1324244848b014a01340468fe506e204bc40b885310ae1cc43a1803f043e086c0af80b3059a205469c855b1e7e51cc33186c7150104be1b8809f0992122400580a50dda05cc3e189e3025e113416380a7048905ce04f84890dda1f0c4f180a71de9027e0528067009601340468fe526661bb41b8809f10aa05cca6c8751039e0034298850b0625027e0528067009601340468fe526661bb41b8809f02e653643a3875103a6073c0068205007e27a4208841d041729f453f8a7b14e207ee7cb8a3c82e709d40cf8173102a003445c85550925027e0528067009601340468fe526661bb41b888170f56214c42b803f013e22e445d84930626067c006409f8dda0dc404f83131182142ca69409f82be1bb41b881fb08d20f9404f41fb841a1c1a0adc41107490296376837106361ad4052815f02b64d940b9415b814a057c0b58371009a023418285551fca4a4469c8c6f0f8a056c01e84c90b120034707838482b731bc1b8803f02b60b1c235892b01d236e2052c371009a0234182855506364a4435a86ed014a0b1c10681fb04161d24a2a80bb102e214c3d68b7b007e04f409b83a90413027c0ffc98514fd05ce3a381ff0ea1056e376812f29fa00fa052c37108d231bc0528314825f49d414d80ef882200fa052c3e50dda0bbc93a87c3102e214c04fc8f114fd0236015802907ae01ac7c58814809b0dc41ec804d02b6027c04687f915ca1fec0b28b2d00d6533418d8c6f23e20bbc179800d014a246c46c8117025e11a495e8139086e03bc29a94fc825f0b1c106820b16aa04dc05d40a588e611b4163820d04163ff45aa409f87b20dc4169892517c22e1408791ce811b0dc4026815b00960f64046891b124e236404f831b1f160c5435a8c6f23e210c499988c105e604bc10886031bc6376204fc08d11b2249c48d8371009a056c02583d900d6019c5ca84f5001a027c0528209117213cc2458a810e9a074c5da88d702e508265ca9333025e22ec189827522120824423830d02fa18aa186c8d701d600e43b04209aa8e1782097c00d11860bbc0978489061a1782097c7471e3e51c2052c3d9009a0dc40ad808d1236249c46c806b172a019c27a80a5001a027c10488c10ba60c4c540820d08d204bc1d3817284130134025806b172a4ccc03384f5001a0dc40ad83d904120c4c46182750e6a44242494209809a012c046892700d62e54999891b07b20dc40ad806709ea003404f82ef041200ec01e8ad90bc1082618483d9009a0dc40ad808d1236249c46c806b172a019c27a80a5040a082401f82c7089b11a4055821884130f64026837102b6023448d892711b201ac5ca806709ea029410282ef1176027c0af890b089a1782102c1d3040a34b401f40a580ce003404f806b00960dc41f28459014a2ffc1899101297e22ec30184cd0ea2082483f8bcc899b12241868692814b012c1b88211014a180c06140a586e2029409e9132813f0bb49ab88c926b650cc461806f07ca06545868a81150623cc4c5408d86e201340ad83d9099a023417681d526ae4d6c8f89433013e48041068472899b0f64007914f0ac213340898f8b08611336017865b059a5542046c04d07b20dc4046877d086213341778bad0ac20c1401782cd08e611ac055815f297e07165e681c4899b02343be837107b24bfc189415b917e1bbc3788f6518550236026815b04ea06b4046880e82b70f641b8831b00d62eb42b0802f059a088c0558472809b0f641b8804d02b613322b7c74928aa219a266c04d07b20dc42b7929106363e2c18a86b518de0bbc5d6800d0ac22bac6b98305021e2e14239846d08620b1c10683e516aa1334349ca8127c915be02690cb1759056e1798c2b062601a413a802f011b15845d6406d940e0d6451b404d80da4d5c9ad91f1009a4242036c91b124e0f641b8806d011a2a0418a82ef14fe2614479408d9e960232036c15b00da2364493892512360f641b8856f06360c4c7a588c10c5a26dc0be456f8efa09d40cf81ff089b2c3446c844d0c56442429a87b30f5615bc006444d9c5a05f437688c325b60bcc01f800d0a6a3cfa0adc91b00da1e0c00e877d11b2249c49283d906e222e445d87370d6a) (ReplayFast.packedGroup 6 0x4d6a7c4c6e51f9532465d0906f26951dd63ba82b30fc232427c1c07721393e0654d8a9d10322a7a528ca510c722972653cca715553de65548ab310322aba6e9cdd315513dce5158a991df22b727b5d367245a00fa7b3c8410f793d7e034805e98ab1e0c62a490788320db40b5890708da09bc16b901b06013d5e3b383129d7f0fd475f4f558cfe353c8218fa493af199433789d69e9b14743064bd78f062f5a60bd4c12472229a0fac8c50ea20d2c42e93828133026460b81f48b27199c31b85930d453c0e4c58f03007d3d1641291849933017464c4f438546538a79fd01318fe0c0401f4f2d82c600fa568cad114493c8e17a943525113c860b1846d08e20f5416b4f1f837a357a6edc5c90cf601dc2f2433f80320cfc2dd86011bb6143c2408f179eca1f9c0604f0d8b1621aa6c4c729051a1c926a0c3f7284d17be6c488f2808f199431c88d504c217bc2e485e51a82264445a860f023a011c6348383270d3c0649482d31e013c2e3eb8cf716d23ef464b4f018b7649020e2c1c5005d3bee2d98eca9de724746ac898b12193bc6780851c9ddf1e040ea874a9dd3205c5fa4ee1969e2f343a544f183aa4ab406d877f1b1a4c6c09e803f169e0a54164953909e2229a765c91f2a0537f64528dfd10d53b268218c6a9d8324a45a7908d169e00fc16588a49a030b8c6804ead833e2df2753c5590b793a8e9ef8a7c9d3718048724e938d06462a745c2ed1d3530be54b945719e11cbe3978c2f06c228043e789fc9cf724a498b846d08d605a4168802e98ef262c4894c35986a2f7a5eec77f0b62228a59bc91f1092104c5ee49db98e231dc4ed4137966e04dc0034b37966e04dc0044e79916e3a2a62fc92118bd31e60b18c789cdf4efca85898a98f71a8c352854718f539b6411887125be0f72730c975121d397e90083429caf41ec0ac4e53906a2dd2728c78105a6447c4538929247919fe33f91ac933705ac494899a9c9342c420c88fc9c8b0fc40a484429c7304f404547218bda28ea195c8b10e420caa716c5bf007615fc813490782d60db423846558f16355a248c00f0fda210c8cc86571ae6195424889069c5315e41418d4e98030b4c48f841917be3894600813126a1389620c836b08d52d2616985bb0f16213445687ed0ffa20145f08c49061a05a42c68b41169211ba711c6d515d9386e81e8fcd15f135ee1fb8d7a9c1f20a41fa88f09c0b2e1c52346758cea41ec352405b8efa016c8ba498d931a071a701c6ef0de238d26ffc92117d937e60b186ca9beb06bc25194cc8e3f17cc38f4df391d6394a3a2c6d30e8937c609d95c29bdb1da48dd4be9a6522fa2052c85301492fee2fc8bfa96cf214caf14297852e577a17ec0e105f92b7e1788da88eab0bb45b342498eaa09222e9c2f50ba503ae4298cc481b72b7ca5d400d81b6003206ac0d500190196032800c80bb0174006405380a60032027c04f0019016602c800c808301040064009801203aa003c00701d5022e003808a86b72acc1ad8a1c9bc728740fa8a6c86b70d6c5364dd98342086410d87890039375e0a286c69a730dc469c423f807a00e4074823e976f24846708bb695172a2c3328a969b9b23bca6a949c9b970434081844c9b832a5c52e81531409137e88c84df0bca318c03c89f692eb338421589748ecf11cc3b3846c9b7b0f942364db3956e374c4784d6fa1e635ba266ccc90ce63e1c2664dafa0e601a418a4da9834e064a2e2c5c514fd36860ff88f29b3f127ca9d4d9d82d618043634d6f807e21546144293918e0d0c1498bb69acf1584236846b021e09c40174a898d3a199454493f8814b1bb44f180a49ac34de49cf4d5da29e15844714d559e7644ba6a5c8b7117e0d1c0c690708ecf0a5499e45a786ae138c931876700fe22bc45885a71dfe256c6834d4181f204044c84a89801e2a2269fc41308d934e61eb84689a6b0504a3d4d3395223bec54c4d2182a21aa268ccb4f0e95177e2ef8a2a9a1711cc23581332185340e015843128610a7e14f81e499bf14447d04cd9a602297266bd44f140d33065478a930f8e2a52651c5850f75327e28b92c699371bb414d8f39237a53f247ec6ed2162214c0db814101d223f47258589189932361a283431c4a001c0f04c85807e021c20b8e7a94531724514449184d209bc2484c81807600e4435405f80be003263fc90f0282243263cc41d08dd0226044800c98ef0a8414988a491af0bbc1e790630756013c08288d698b305ac494847298af00e49dc4c518f0a3682160c2c1176d312e165841b08e131163388ce517c130d60378cf088bf229c22f88a2985f28643e78a14984b26fc4874c0785ea11a460382650749301e17a82d717e70a441d24bf185964ec25dbc8c71862081c5db4bed82d618043674bd38dbe22d40bf8728968f1bb4898466d8fe61b9c7978b470cd91a5634a874697770dd47af409191ca024447144f387c213ca5dbc68b007d2ec600586eb1fc52376250802e810b021487588dd00192eb62eb8d30974b09b416a4b9b8dca340a5c1c2d5114d2dbe436957910f12bae47188e5172a1c34a7343df95d60f7c1f08b9516dd2dfe5088e9f14f52bae48c8aea96cf01ac5b34b6f9ae642ea5b3c369062919b633688e896ab003c48c865a968b26f42f3427d912a1fcc87b8b6f16be045413e4b2d944e0fcc5d34aeb91c6)) (q (ReplayFast.packedGroup 6 0xbbc591930d29220e9ca5882f9091a12744f443d5957618d41c9ca7314fa35f4183c66f030105f651380e7029629fc02583d902fa3a0c12c88d916120c1c5398349983a28f2183c2ef1f7608ec0d18af31fe509661ec88651e6233920beca7901ce052c53f8c411bc1052e0738a27029605f453f804b012610e412c89250ce23394048425995762a0424b88f3080a29f45398181933e35fc42c417d875e0f0c1ec849711aa148ca9592a88297039c513804b04b20f5401683731b6e05f40a582ef26ea099413688d714fe125c0c085da84b3039c513804b02fa052c1e182ef05ae103c5f9414b95020dcc6db814b07b205f41778fbb185601ac53f82590c6a0604539425991d22e5447993312a09060681c8a7082fb2a042e2414b925629fc67a88f307ca11ac1e18a3c81cf012c0b5814b049e060401685b504b224a41838d9d0cc63e7416b837302fa0f0c0734307849e060429d814b087218d40be837b14fa29fc6db88d511a221bc53892af01ea183a12cc24f030200b40a5816b00960dcc12c8993078605f212cc3730296093c0c085b504b2427c7ff8bed0aa61584300816b276a1b34016839308be14141a4890b0d3602fc183884122ae38cc005927e860f0c1c18893051902131439d874329b50e4e12c83731ffe093c0c085b517da05ac30086cd0cc6154c2b0802d0efe501499292b9111e0504238425986e63ffc12781810b6a05ac30086cd17da1584016814b00960f0c2368411007e16345ee88a311961e141e183731f7606c42eb8e1e849f249c85741818c024c5c0a5816b00960dcc0c085bb21ca427c32f937500d61e7a0c0d31706e605f4177937514fe29ec4378a71246e42a447788f314f2205c1f286ed1b3211a412089ee82fb29fc0ff8da2829718040b5817d2082289c84e824f030235f40a5424f82d605f4300824f213a289c8209317202e096401f85af0d8e0dcc9ba839314f91e7e177831b017e4cc49e083aa872748fc31a803f11a21f149ef85331c1a2284a8d8be284b34c5c08c818105de2c8a0c0ca3d0c120dcc1708a7f1d2e401c1fe91f303022b72127c17d144e42740b58601208229fc1b99317218609ec3048a3d05c23a5c8f983fd15ba40fc0c0c06f177a02fc4a980370bba01ac4b98995116a00bc0c0824f0f3e01161c5839301ea01120beca2706e6198c3428689007e3ffc12c817d07b62adc67a8a4919d30f0c207824119d109661b986850d1200fc7ff816b0cc6289c53f8cf511de205c86783af262e0f0c46992231c82096466750cfa18628f2865ca110ee629ea861c40f217733a414884689fff18040b585bb1ffe4392857c3d900960dcc0b590ae988b246c04888e302ca311485150418b6a192c363502d924205ac8169040a13b3d8484e50af9246429647190a388e609c44c9509f8c0205ac49490e5277e3ffc236898b297e050434d509d8096284284ac6e90fea14ac7d04e9b82d63a6a848d3df1b7d36be9948dae99271dc46494907919235945a7933e8583248416089069bdf06b41b882d30f0e41cc111821b211a3e2ca198c831bde00740558bfca11b0dc43c381ad05a6088c839931707ae1ffc5ad871b0dd24e842518f65003942263ff8d26993706b45af871a987f0b8c9ce4bf78efe30fc14a8b9091f3142c21982a31935038617681d526b60d9c9ab92011c060c5206bc427074a0e9c06b8dc901c21bcc842800f15ca1eec471891911f2422431a88c30b8e0e9c0638a7317ee29c2844c0d715ca40da842c2430476038406b852b005d420e01c803b1f4e13d2822c71709022d627dfc02d1de93c0e3ec8a8e9cd723146ac4d578f1616ec6ab898b109a3c04169884f007e058c63c8eb30d95356648e8ef31ab2213c7814c838f1206b418988bf20892d267808b4910062e02590c00d005d17c60b5836b0c021e245908019190649b40438fbf005e044408985f1007e16bc7358d9c8e4706b48324691923e0f64391869097872f0c3654cf98ac233e4478507f8b7224a4625841d131600fc36585611d9541f64258b7aa0db1e24357506585da0f64a0f5061918e0bb48dc505b8c6a3ec69ef88d09ecf1bb43f58f66857b3bdc15e87f30e263e847d8949e857b435c15e50578dda4d943a842b99f0a0ae2217c7e700bd0ab643d842f05590fe637383f8a0ab4194352504f86e63162450c6f30a6a228419e923ea08f411c31f863d12a9411e46a88d1077a1f8c4aa503b817602fc300801ea06b022401f502f924223144299026a05b312c4c5495d8ec62572814c91d0581409e48792e71219406e37394aea01b13a445a4d35a98a34d2804c6ed1ecd3ffe165892902d631642388eb326d93ff601680290cbd3fce17c83aa9fdb42cc01f4feb946e0d5c50f4b2381ca2c8a2ccc5990cce1a8a0dfc14f00e606fa74ec2ed283d09663bd82588983130474e849a9fd31b6487d4fe389d23a227edc599103a37b2291c52311aa2ada5b8c8c9245a2dc41a2409d81f203f404e4f0b8faa3c2a7eac4f301213f06373830f00d23f9438a4fbf8b6a3ef6251850e9f6f433401e90d49f631b9c77b87f31f421c4c86a84a3093e00f48668fb09f6b0bb492193289f631ef43e085870a6d3e9eadc83a49f4b00b42b093f29f3b00f401c869a80ef01dc0398ad49f3700f4a344f95abd2179a7c8c03d007203a4a774f8f93a2) (ReplayFast.packedGroup 6 0x1df47c441c590e63d1408fc43f023e111208dc5b30b7224a41759317170a04cc0b481c480671b947b38841182d00c61ae8dc7119a125c3b982b7065a046c019843f249e110c01883af119e0ed457b8a27196a351c4bb89cb102e15b42d18c0720f6052453f89f9118e28f4176836920ea3f0c21183430532262a019c35d056e046c3b9832d1b8e00cc7ad8fc9196a2bdc4678977088a047c0ab84dd13963ecc2b5828b0d0e168a26ec35d056e1dcc08d8033196a233c222811f065a3d6c57b89771b8e055c0498c691f9236dca6885e30bca15a404a8d4f051632e208dc3bd0be900ce147877306ba0cb415b8dc7023600cc093811f02560fc422288cf0776351c2238c6912ae151426c84dd0bd115161ae82b70ee6360c0e4432d8fbe2b6a08dc28f06ba1dcc57d8e210126351c3f08c691a9e15e42bb8db729a2178a018c35d056e1dcc6e3843f249e405422188cf196a351c2a2856d14e2111c6348af712a227744bb8c07006241ec08e81210236075c19688b3187e06f430a8519107d301e15b877302ae3884146868695f7371c538863d0c7e301c7108d47119e1f8457d89489c4321c42b688d31a9e0eec6344c07856e3d6c65a8af7119e25dc38bc15708891a1e1b08ed8844705ac1b483c3081a11b44948c06841336ac0d686871f961abc94f87170abe4ca4a40849f222a120400e911721be088c82a8e2105a64e3440b885304113b2e34b93a0932319944c844498836107401f84491d663b2a88cc8bb204d440e035869716b543ee1b285b90b664d9c73d489988d2226423650f98eae455482f8b5c9f5319fc7d48d4e9fdf0fcc51349c58a3a24f44e24ef18cf21b4c7f781bb29e645e430684bd1de143d6a2c91bc81a71bc43778f6501a543c608986cea1df1ef491c88a88187058404380c2853f19e45d590e70c1e25c406841e583c6079414f82a11cc943ae7a5844ca1d333947264c83990656ac6894e2d853207824f5c3b91d1d155e4f585571c5908a645a87a10f460b9c28c851304522bba873c67f133e2b4a584c1cd161143965e48d4f293541c61099070a1b7003c37688530e921d1c26384c50e0e04b614c812ca1af060c0f050d388463992868c00b099223149cf50cf8072109c7e842f185e245ca810c7ff2041430e5448a94a15f041c09b50a5a4ca38d284fcd4f0fa934261848d0880f74a9c23295a3093601ec4d9509d94b60d4c519508994c65624548505587b20134474504186d6036c0ea936ea05b1e2c2db850ea03b1f9c1a3496b92d6341a136c4c70b621432110c21f04da088280bc6e719d538a67148442867f1e2c19f4fff8efe21245fb93629ffb50e463b4ff3904e2b4a7eacc8718d13a0e37586e51d05398e7318d469d8b0bbc80e4c9f807a00e40744a81903e327a3b3c11307c20c52194d0f706523b1205ec161247602f2317c6630c5e2a0217bc2f70ecd240e9c289011206163a7e9c7c714a93e766ed81be80af05440a680569d5f376c6a74e838dd21f9c6a54e75807a213c5c14e61833e539271cc4232a262f5270fc6ed10aa1f0a706d23b00bd37fe377959a88af4fcc87784570b7937860e780629b5b23243a44da382e250926b7c84900a134fe68d8a9699031b9c7d0871898970c0c516407b9a9e01ec49a4c459d3e2852620c6f50f812fce2af8711284909fe3ae827f104245ac477427f995e1d7413f8b7902562b4c4108e0b289a234c468810104aa14fc57b427f904221ec13f8c8e97db205c1ca82d991920b625f1c1ad06ce42248884bc78bee27fa591d10f13552c2612193c484e752ec13981a303520da47b287e70d6a41c2579c91f0832244a3eac7d70faa31a24f7c6150c22173c31d895093d3069c7dd49d7935a3f645ed48d7a336179a450cdad14ed187645b855d0c390d5603c83550659135650b8a1509aa286a447c9d714a521be1e1815a90b355047578a148f3f1804aca4767868e38e41a145db918e210c73045a78be612e42d345c5879e3f4c048458daaf62aaa296c00f07b2246c7ea45238f061bb46b7448da22a38d21eac765154d0e4e48f8c4a87134ca41ea424fa37e06c20dcd31f005d061e0c38f650dd206c20bec3d92149039e025837301ce003c0be83d9049e31120bed09d144e039c007804b06e6024c21c817d092e0e4c0a58389091a0f9420d841d007e28f42b2886d157636dc2698bc503664ab494b86e30372353c4e48523004603e482a45239e7a39c435241b98372070c50b448d801e0e241d7891f092e2aec236846b028a057c165803f109e244c331848c8297247c007837307860bbc5c7841302962f1c0af8009000e0f567b2831487272aec0078497087229ec1c983d5147a0f0c1778413074a10442348145091b1a945394411852227ba1eac00f1ce10e4e7388389092e2aec6db8a7d1ee20ee42f28e7514e50e2624b94ce82fb012c1b9816b0c022484816817d075e4c5c2da83891bfd05f600789930ece428c2368ffd2a2a262c364414b878634fa073c14b01ce289c84e80930872134c55d8a7f02fa0f541c98a791afa10448038a7314fa36543378c6b0c86190441890431e7a5292208cabb14e622cc3378bb9064217921c9cabb08720e4a1eacabb08720f541d79317078614b41c98635147a0b841fe8cf5071a198c063862e87ab10e41ea8a730cde30744798a3d07ca)))) (q (q (q (ReplayFast.packedGroup 6 0x45441d683af068a0d2c53e800f1be236e40f0803d211541de17a8423118e2eb41a2836703060bd421183ad075e231c5d68345069629f40078e1d20ee37c4845d28908b600c283bc2f50846231c5d683450dca0c2c38a4e1d88460bd4463800f007600f46dc81e110ba1b94a62907483070bd421183ad020e2eb44068ef3118e356417a84230696060c70e82a1193e41d20c1c8c705ea108c1d6834b001e1bac0c18db9027641dc38a4e1d918e0784424805120ea162470e803e9de7231c17a917a9953003c9a14bad88460bd40078bad19520e925d6cbad08460bd4463800f20460a7483a908b1de6327a845c8c705ea003c2118bad20460a744e5829921160e9c6b683af14fa4d1c007803180622352845c00f05ea108c5d69023053a41d464f8bad001e031c17a842320460a744e590750cc629f44638a7111d63564490927b09d2183c018ca7b142200c452750858dd2121438c50239fa2091c01481369ffb4f0c6dc4bad801e231c5d64dc18cc6003c5388abb19f536e61d290850759275e46382f50016109ca1080a1090a1c640d6905323ca0c2c71c42498492275a6c4c7bd0ae21eea67fc90f19fe24526aad0b119fe36e24e5c8c72115258646382f5221e2f547e1810504820c540f083691c71257648e8ffd1ab1252e48e86ca8b4b0d7c503417f952e37046aa401783d221b45028a5d06be17dc0078a710b9205fc54b8dc1151632f431d86371ae2346c35484af12ba2aa463185a5139627344b0894b002e010a4aec8491ddd05fe0078a7111d60c744368a050d3a247489785db15522abc0bf85bb1b12257432a931c9b13247421588c7204525763a08a3482ff17242fb86db14da57143b1895d1b12376c0bf512f90921d02894c7c514be2aac55b8a1f15622f841cf8ab49dcf297c77388f0a24f075446480db0dca397a7d3c3af032a3a72685cd0b11cd18467428610911b22345354c0f82a255724f7cc0f14c118464f786370c21034e45f80d29cff1bcc93f4ad5836a2b5223cc18508f1173e45f85ce95df01f477e4acb811e017a4f0c1891952258a41ec6f515951ec6245873900b20d2a2e7c6f30f6200341d545938a32144c57742ab8daa39fc2fe8153055611041d985930b9e22d41c182e9127a146430a86130cd6199c21d8af88b271b544f089510b261f44289883d0f41161e20487c10f7a13d42c38fa6903f207c99b51258d46348421d8c6898f71a8c2f1856918f5448637a91cc84bb097488fcd4f223e35fc79d8c68a23f4adc88cd1b3278d0e8e1768fd70eaa0e8a4dbc36905da3f5c3aa89b68d430fb43508c08a1fb0ebc24b88d4a0e31bac37288b70d2e1f9c1b4907083f31dcc0fc4c9d85de231c1b484230eaa2f5409b8344966b362441d8bda806b1bc401a4b0fab46126a212c90f166a2c3a1e9c843122e1fb464e8425121e4b2c1e988b7166a393286fc8b50656179a85fd0bf008907ae48d90ed118a07aa33ac99f0ce90f7641183dca19f0f0c1778319062a0dc40d84f6d8fae3db23b6c3d90ed942be1b282ed0685421e6c78e1aa10b041c00350818276433a83fc91717214076462901d118a1bbc9c284c90ea125d611d8d7280eb052403a8096928b231c4ba89108dbf20845d484b915d21cac36f912889c312e46a7894509c130e62ff8c3889df13bc3635015879e03827ffc5bb123a3ffa69dc3e71a753f2612086e71b313cfe1b48ba31e96418a734c6ed2a1134ee17083b51abe39a41c581b3287533de17a8fa7195342bc1d64b218b761e1445547a58b761e1445146e18eca494436d94f31a762da467b812b181915c6120823b210a00fc29390fd164114fe3d187a50dc214fc2b88ca8881f231c79f40ef881e03ba142c9290b6616e401f9317050a106c165954a9a5f105c73d4ae785a62b9a55fcf4b269505660eb8158840f23144908abf040e34bc8134fb3918a248488c8abf040e34ba641c37119053e2612f843b1e252d8649383db16c2095c13a8c489eb70b848034f2586ca0bb49b3846902de04c401c8e8b0682232486b4effa0fe4c5a76cc6d329e6386a710c2d318b126e63c481ad1d961abc4dc4dc780ea353a6dbc3f115a533fe4c5893299d7465c171832697df0dd43c48bee997342bc1d240218042055a63cc8c7210e47449c24c3f801e29c257ecc7718f22bf2542caab001e2a12565c2fb280d26be3bd86e5001e23144d78c3f109247ec20e8427159606b47e58bad0946127c99488c300a60c647eb8277271a0f8a61fc8c52a7e4e3c20e84270dca26e40bb49af918a1dec37288530a464e543a38427039e26ba612c33b240108261b88208982f1f043de8d3d0b0e412a43ec841114d19d633a8eeb1819060633a81808f3b18e430685130f3905fe77f803713ca20f43b184b90e5222d40bf887d225108a645a82e90451301e77f8b31903e2b4a57dd08113151e7631c8dbf0f3a011a56dc63919a5276e3698e8c92af1b4c5ec8d892251237e4628c7090e735fc35188d111aa3c942a392ae8f7f0bb45a346d18dda33aa2fac8af0da2460a2f4c8c7184a30c22e2d5a523a110962138425007e213c3f685e9166216142e287be8bd31fb445b87bd0b8b0e5c471454599fe21245c88eef0b124e12048d2f9001e22541e782ef193a024446f85c529ce0dd499844518ef23b3c42488c513b50b0e161845089bb) (ReplayFast.packedGroup 6 0x1f8c45a8fe918d20ba41c189dd126a184c23e85151669023e0c18843001e29c409b891d03120764047895d1722078c04a8a3914aa02bc51140959086060c09b891d03120764047895d1722078c63b816d149228d41f38353012a3c7c2dd8655143905b64218183026e24740c481d9011e25745c881e30f2e05b409b8a2682db247463b827b001e29c4475886d06a634ec52085c90da61d5c0b685bb0caa282c0de8cc71e4e35a42bb883b208e27920f1c91d18ee2aa45178a5714860d4c69d41d9923a1242047c08f03b239ac53b41d9811e062448e813710862c6c0db8a57001e29c40478843123a062409b8b1b036e17245218a2f05c2060c54d8aa907ca0ed41a981d9131600fc08c813303c6234c20387e50fc622d436b86d90669078e5e38c2d2b6107660478843123a062409b8b1b036e28bc5218aa9076a003c53885c905c240940478aa917ce511a0dbc00f0dda06dc0a0898b179a0a6c86094fd09121c1a047c08f289228f40c18137123a06241f2808f2892124404a800f14e217240ec8635221a16ec48e86010d9e1b140b3898b09ae4db20ecc2db05c227b41708b971ce62a8208ac78b003218048964095801e29c408a80952ad207642e4816c83b322c43698a650be62d94684416d81522b4451d40a98be612e446b4095812a024c5168a23096e28a45608a21144a1b4c22084b91d1a02a46828d6902420ba433b90691a910456513800f14e20d4c51c8a55015f0b844ed4095a61617247f380af145a288c25b8a2113e228943699569088212e40548e8d1a0a048404a8d691fd219dc174895719123aaa057cfe7015e4bc4520867705c23422057c6d3116a12ac17083231a0a28ea054cc6315a1023e0c48843123a04dc34582f30b66465448688bb022a1b14365808f0c0e210c48e868b121a22ec45b8189026e46541798167015202bc72184d71c9a3624298805e811f00ec300808f02da1ea492f8dcb00be14c4261858e822b210c0c48137123a1a2c8ca890d116e52b445d8a8d0b660bcc01d818303b2044c0878109022a1b3422681e30b1e083461684c31595083608a81130c0e517c82e41e38b661a2c48e8189026e46545468843121a22dc0ec8109117604541d5844d02260bcc01e803b0a621ecc02f88a9114643bc047820d23bd0766421800f0cbe154c7264189923a062442190271212081c53b81e322460764209813707ca397458c41e383b20624103839b0b66210c48e90271212060c3c888a31156135c2278edf061907660c4839b0b66210c48e90271212355c1698efb09ae05a418686cd089238243034189923a210c81388b703b231dc35c82cb08de06241eb8e4c831324744218c7703b21ae41c9868b0cc6060c1038137001e23ac14c87ef0f6614dc44f800b03c613a41bb8d5703110a661658663123a23aca8588a50b761e441bb84e903133f9c26f418390861fac14c891d030606240ec8c770d1a0a14a85418990860a6448e8183075a1b9c3f587bb0f4a527c95241838532247437388430fd61eec0c1800f275a16cc86a8189254200fc21392a483130a6448e88430fd6060c37387bb001e1e940c4813712ba244c33182fd0f0e23ac27494a11876318c53b43ad8306210c3f591210dce1eec2b88b8e85330a641e986e710861fac3dd8511001e29c447584e9092e39c430642fd8fd61b9c17e42998dce210c3f587bb0306003c14c878505fb1c547db8f4e85331b9c42187eb0f7648f40c182992a164334a4f87188533210c37387eb0f7648f40c193ad122e06320c8c6650d610636007849729f5062646280510ef243d20c1c7eb203504de48e85da806300c421182f5118e003c09b803903060d2caeb829903ba0e941d68c99020e00220c1c031118e04dc007803d084633dc14c91e505ea0da47888e38826f0bd40078423030606244f091e5026e0e9c1d788c71ffa0644461822500de00c4538836921c241d440b93e1140a17dc0c68f5119e2356454b413785ea003c211818303123ff40c2813700560414a55418d91a6571a0c4cfd1204632e20c1cef305ea108c463834b0062003c0c1880b031a06246dc83ad027641d4442847a831b231c01881831016356417a84230696003c53888eb1fa20784063884920ea198c27484970c1d060e46382f508460d2c0188183118606347e881e10e5a1bbc39e82fd009e41d401f857f08b651bc67f445b966e50b44534183918e0bd4211834b036600c40078a71030607840c48db9075a37c409d8d5920ea205c6a892b30e4e2aa48488a908307231c17a8423068a00c400789c31fa201740c18247074a0ebc0838009210241d423d88171092116c7a88d4d11a61c2a1cec5b50a11060e21188c705ea0d140148369222a4962018c42305ea231c5d6834b0062258c7e18bd505322ed423c818303c21b948ed8719090a01720c1cbad1de500c617a8423118e2eb41a5803103120a641ce8fd08063231c17a8423175a0d140c1907704ee20442af8031225e0c2c6214031801e0bd421188c703060eb46f88db9020e002402e83af175a0d1453e88c30e060d9c0184703918e0bd483b800f084636e41d68107001201743818bad068a0d2c8a2845b2646387479147038e06230a83bc183175a41dc845912f918e0bd4211834506961ccc0ee89cb08b633fa845cbad03060bd421188c720ee)) (q (ReplayFast.packedGroup 6 0x397a39ec87b0a8e21fa1f0c367162e449c2789291005e204c1f080e08e5b059c32786c68bdf1a0c2f742bf8dce275a15cc2b9057d0a4e1b282928423248c108470b8c863aa2019c7790065185e46386168c1f05243074707918a39222e7c0290b9d1c0e01695a68a8b44846c44339922e1512199c333067109fe3e4827e8aef21742bb44e5aa7e1392244c6e909110f4e48d83d28d3700a4a0c46098c121a6a32fc6090cbd196e304865a800f182400340098c12002232cc6090cb1175e30485d68a6f182429b46318c6229c2316c62d14e11afeabf8a7085f30be453846b9ab2e29c2297c52f14e1194e3298a708c43188453846278c4e29c206cc0d914e118963128a7081bf037c53840e581ca29c2314c62914e114a62948a708ca3194453846898d1229c2342c68514e1193e3278a708c9b1934538464b8c9629c2299c53314e114962928a708a6b14d453846af961a29c234cc55919f10a4e17682928d272ce435f40338fd600ca2abd1170aad1a3601c8f208d0f2b1c9ac4633807a1a62091d329024518ae31c8b968b8b245c2e24619876e27aa03fc07f199917a620c85e88c2f0bd471c460f8cf63e0a2fac8c920ad176e3bf890686db0db464245cf84ee38f20d5c7870355003e0078c9c8b1f1ddc3434339867230921a8c361187101d61a880748aef00f48684575918a436a2b8c78517c5130623b84c08a9f1ddc768415b82b6420a282c79f0a0914c62ac8fa4867f0da419f451586a23912272c2d91ac112ae8148c00892f1bc4433421786e2085a248c02d2a6d105620a923487470da41d14489a65241c2190c321135d0bee17d8b0884db1dfc136445b8f063e3a227c7832081112648f8c30857b1b9c15e442586ce41b2207c2ef10dd0fe61b28e8a87cf212c5ee43d387b235721d6ceb31acd0e4e3bd8d9e8707249c5a44377919248ba19ac84b15c50c863c189d0860b0d9c35742fd86e20c1202ac77b00a90bce37690f285b71bb4a7e418d99e60632164c37513710ac642488de85331fdc1fc42219232103a10ec6eb15bd080e0478a7e83c7120454340c38032180406181d50032078a0c4c0190f060622100c62b14e1078e3c18189059215d20ecc63314e101263b184b909ca012441a883712d5063648b847b18f106260ea80db18aa088483c8d8c83071d74393416d914e228c165892e824700bc0349495167a06c204ac21d06ee0072047c183011e05b404a800f14e229f453988a103c629d2082c6d303c5027e5488aa90c72549a04ac843020a027c075818d1f1a43048599121118a1bb4086878103be41d40d9875306f614440b6808f012a060c0078a711576062454b8aa1151629b450e85c906ba183430a82b11b823a9431d81231e123c1c068418d813e04148598843224203ac37688c5011e003c5718c270efe391c5b384c5289243549378b05122a2c9c2a7845b121604d41018201205a18147b28c148313023c04f8843020a44843768d89216603ac462816d001e04343c08f8d2182077c87e8bd4821b43d43a3410582da023c04a84390319027e04a8439011e003c3f881d9021a23140828891013e2b1477a8b4c821b076426b80f10f8a05b404780950872060c0078a710312043470c829904f629245508a8b1552281400b85c90eae1b4c9538cbd143a2d7445a863705d23d7485c410d801e29c40c1808f02da02543e281d9021a135a14dc93f12d904360c4827b157603c45248a9715422a2c55492a70b921d5c3698b5d116a06541748cf11eba2c4cad1806f21720da40358a1d182a043418d418984f629242e4818885332a5c13dd16f1b7e28fa106c8b506122c742e889351fed07663f784d703b21bd488785ce83b3023c55d84d701e21f140b680950306003c53881d904f6083454b8aa1151628d455492a70b920d4c369875711ae2d7445a84bd02f60b9449a8cf12b460c8487c8c6884f7076404787c502da210c0078a7120ea198c13d820d02da025421c808f0f8a210c83a90d3047e0a644e5889711221fbc26b818315422aa495395c5092a25842848019002d0a6621182f5118e242c2c4834b068a00fc0f0836f1072370c00b427b957637720ecc843001e23140478f9103b21d1c25787c502da29c469f820d892e23420ecc8c510861e0444889cb121a1a4c48781410b0a33541054095812a05b63f6891707a6210c86388e321ee3f5c212855324ed041646288fc812b05b4082808f0306295404a800f14a229741bd8a711576223c0ec4105820a02520eccdbf1afe076446a41e39b7e1f8c023416d812a023c52981059086471c45b94ad082639940c18b8f219e362408284d6812b060c0478843001e29c404a906b026e05b45488a2b151e02bc51f416d812a023c55d8183001e29c40b68a49148219946df8d7f16ee07663f192ae82db003c53885c9026e210c8358183001e29c40c4866502d906265548a350c2e2a820b6c843001e29c431c860f0bea2ddc1c188b4826f247c0478843118a1864581932101d102564368183011e025452b800f14a628e452e8a7116ee29741db800f011e294c528818314aa29c46df87c50fc603ac288813705c205b44578e8c82db3fa430988b50dae3a1209bc00f14e2288c3df85c7111e183204ac00f14a6294452e8a5514e217243ab86d31472003c53888eb0f2e235446883b9076e) (ReplayFast.packedGroup 6 0x7763e38a9314024bf450c41b794b63f4c52c401790ba005c028417f923a31da02ece2714361ddc53540178b1215f49af81dc802b1f1400b805d08324e14214842302fe29ec02e81b7002e231c9c2885d202610ac21484190e3a1f1461f826914b22a4c00a84dd271e199450c8a6906ba0e1a00ac423148a231c9c2885d20262a4c20c8a5907ca1c741768c3f153a1da43ee87db0b9219947a091d31a362bdc03784af128e4d5c6268a1906ba4bf41c38a01002a0da42f0901c84d306dc00b805d0832231c9c2885d20261f14214842302fe30fc3e3826908b64d5c16c888d00de2a3c2fc8cf084d306dc00b805d08324e143e28429084605fc09a801700ba1064463938510ba404c3e28429084605fc215938f1586106471393850aca30fc5398a4f2af2298433286a9029a015a0bfc339122e171444982d4827724641f5405d80ba005c0db813a82872aec5568a95153e296c8618a030b92346c3e987d102a6053c4a086a91ae225a489f84d9008504ee83f8135911629ea02ec2ed002e1f144638c3f197e0f7c2eb8abb00ba245c09a89b706d202849168345266a1f9c0428915271e123c84286630b863ebc31a8172826b005c3e2805d12360f7c61f813506fa128ca188635149e29cc67689f8826b005c3e2805d1236245c17683df197e2aec61f85d70b8e1b949ad81b7118e04d43a9813b0f6224549cc866321c206cc1a2834d0bf6050c5268a6b14c657944fb41438286294c5098a95231a27ea0a1ca7b15762fec2f18a4f029a12d402b413b918e1f1400b8cbf0dca0bb461f85d7026a017448d891726b6217c42e803f0e660d2c0449085032a293c4fc8a1113de29ea09ac2ed0e261214623805911d20bfc1a2405d8dca32fc4638b5f1222243c389873327b5005e0db87c5118e00c400b805d17220fac488890f26b63d4442e89bf197e1b9404180a127b62f7c00d81b30e661d0c38a8605032a4f5c293405daa2e00c43e288c708324e14215885d17a216243a08ea309ba1b949c792db0276007c301833106763d6200bc1b700621f144638c3f00ba4e1409a801702863d449ef8aa1123a0cd45578a492b3a2a5c53687d30fa234fc74685c90cca12c417482e7126a3d04634414386d210ac4808429270a106446382ed187e32fc26e938f0bae407419d932f00a6123c2649085120601440d78311126616ac0dc4017920204d42158429270a10641f280310e3a1f144638017197e53449c7813b09ba122c257857d03ba050c0bf8e9514ba281450e8a6d0ea60d6c7768d2283bb13743bc93891ce905fe3e284dd07ca400c4678b7f149d05c617b8059068d050e24582ed0662076c39c805329fe1294a228314827732fc3a881b303aa0cc402880b3032a149a00bcf5127be005c48e8a96826b10641f2871d0dca3d449ef891d152e037400bd3df140a29740188a49155e3d444368aa1187e23ac2e480170e5e4ac450e8fe90555037637886ef05da0da43f3931b01a501760db8031118e0bb461f805d0dca1bbc3788f5127be2a84020886d123e212448e8aaf1492515c54b87d30fa224542e486651fd23d046e085e30b261844013806f09763d8c4e6834506d205fa02ec1b70f8a231c61f80dd0366077402e8849123a245409a8ecf1d4504d69ad82ed032a050c1348747298a242c01f8345027604d4187830b1186122c32c8a7d0996045c9ef8c5102e109a63bc877f27be13da0a1c2ed06d22dc4a6287791d45017606e81db03ba1f141768c3f1ea232fc02e898b11fe24cc134865917be016404190e129c242142bf8faf25e9017606e81db1ea232fc0d9935b00621f14463891510ba1ccc3a1904b29fe1c540508485032a006c044805d17be050c49986c10d861434293c4f70a06233c80144f79bc6281206ec8c7187e03742eb8b8c81bb29f417688c7069642bc9ad93df197e0ac402c93db091624543a688170ea603720dbc8c705da23ac3768853036e0774214922d1e720d2c1b484af00de534447d41b78f8a03ac42986ed011e06dc07189cb084615145d1826881c71bb442987bd01d6023c46382ed187e1c1c13488c3091e13dc9c280e30a6e3efc9ed44f78dda214c3de80eb118e16149a48527292e49d4a18802916a909a649983a109ee2f7a0dbc7c50dda214c3de80eb011e231c1768207036e48344c58d55007e41d42c1949724ea43343a8826906620c4a30ac7d90c27311452a45d1876a233c52d8cdb14a90fae4628afb122106de42988c51232404c0db90b0871f04b40ef87bd0f86002c3fc85850a6d015e3e687cb02a2015c57b8b30870f17e43b88bfb029a334c31a85a11a4230fc75288eb1a3612d46c9934513ce0a3c8a943278982346a192c5f90b42204493c4251916622c43d383870c25083641288230eae3d146a789b5161e4a9c3ee88712249051e19288b50ba20c243ab8327038224d44d9814716ba1bfc3ed83170936054431d85f919dd051e19381c120be0832090c3eb019a0e3c1c6843f0882094411688b305d2051c09085930c2920de36d9069276d20b636d882d16e902a63b180a8906b2514670898a8e371e2438d4811981e1aaa156cc0705591e7620c891f109e243a278c5c90f39034e37280d287c31dfc176879f11920d1c1a192ad066604f437286ef1c0600fc5f48315083e13c41f0880328891e7e46486f103b6))) (q (q (ReplayFast.packedGroup 6 0x3742df83152a1227742eb805280c7232468183cf11d20bbc134857b062a418c38183670662018a2dfc2ef06d2037418995090d5e1e7c0cf87948af707b47a58846846f1c8457884750e420f3c47487c505de1bf453f819513ae0c4c83187c31516340c1e788e905de21d405686c70ab616fc2bd880f007a16ac11b84f490eb44540f687cb8d5e1f2a3e1c0b50c0d1c8652a8a9d15462a7c8b08a2c896b1dc425a8c3e8de31c8452146939a661a4a1f4c3e91f25063e58886ed10a630fc0c7818b251a1f0c01585e38b0614da0fac00b29761bc461f8d1b19e212bc03795d703b607d225ac665096908362f184bd041a25ac0a6887496131f6c64544b5987e0e1c8e98d1b2282015a1c3c1510c76264202bcc3f1d4a2fec1c384b51b26047402b4001800211f40924b0394a630445154afb8de614ac3dd4ae39b3618c4483c90701ca4ae256fc781039e1d2a568c5c9258506261b7818895971b7c5384ac18dca5422557c0df17292a5e33c8dcc951b205caa94a8b8cc65592543c4b3174d05ee2e488b502f64e023e9ca5914a638ec52b41998fa60662538cab507da291a4e8c9d114bd294618189f2828f1b4c0a34a4d8a6e1f0a51cd4971c3d0f463188ec30c59056e11b83d102b6001a514cc731521031e0638bf8828f357c0a382ba93ef2e9c1e0cab1154628dc1e08a4a93df0c640d183190352559a4f6ca650bda2a6a0ccc1990df927ae51f8ef91a21279e6048ee311dd278e4f189e594b242a452d49e38cf22e9c6048b152152291a4f0c39517e927760058847001200e45da815a93b714bc43749d78cf255924e8ca37167e281a4e6c669287d26e66ea911c80c71e5403181b0936b020c31649b386ba284c7438a0a935f297c1ae8a1e9333073417b496d91d612cc479888f06a6177a4b5c12b231125a60ed82f692cb19ac56943ef87de36da3adc6650eb5258e29982008acf1e1c2b34247801600f471b824692c329d445086fc92bb1b9c37a91a88d7b00bca6683150c0e43c222ac16908aa4c1a239c64b0b164c5c16887f10d7a11ca28dc7a70f4620c428d421b8432086c3c5801c928f3e840db831a928b366c3e04915862622fc46093290e3206dc24f949e92234ef4406490f8a8a2b82484c3c311ee42cc077803f01ca2f02483c0df11ce390c17c49039ca23312473c5350de61eea225c925089652fc21b88e71d4e4db247fcd9b2aed23f631087310679188645f86f305f20eaa19ec23b067a03bc3108cb290b714cc077483d8e0a1292393c24110b61ef20aec9ad02ba1b7449e415d935a1c9c39281c302b906860d081cf107923eeacc9113007e1abc3448200912314cc34d9113112120a64148ff291ef1bb442a8e0091bf198c10042db85b61eea311c62311e123763dd94ad05b7366c01742b9807e4bac16d406581be113408b86af00ca14d4318425b84b62d0c15c859b0932266436c88d792ca1c02457c5a1192622044148cdb0c8619045a1825b11a5227e06c862c84ef0b3413b9550912f14941004893821a37844f186af0b160802448c58b0d5e2236299886f8d0a08020c0c6690c720602433cd9b0401217e808894f1f0e3cf2421c935062d20ee40b93249023037c31847f9a3ee01da3eecca715691f4607783a68f9b1abc65f45ab8c9a16aa3e5c2f90c591d0646389110e82213c9c247c7981616ec3c2938927e516ce5a790a706ee00fc2d98ba5114d1ec63bc86e51192429c028942d03c6229a3a6c7790dca23245a790a700a20ddc6149469099235e23a1c36926e91ce601680290cbd1cce4cf8f548b17192c327802e8a1b14342c5912c8e5f058c5a7470792521b2c7dc845d1a191bfe16582a111511b0e3bc8ec0853b0b2c14e88a88d83002402746ad9e9607b493e467d92521a240b18b0a8cb316cc34286ca8c230e9c460862c8bf7037c2fcc8dd05f10b16326903684cb099416284f48bc316ec686422b81b237aa066c6630c59032e1c6838b019a032c3cd822b18d223dc33e8d4e8b8b31449c493a8802f137437288c50ef23b3c15888490e26069c9c981df00a2005ca6188a709ce3a822e1c2ef079e40dc17f90210212196a2d5c6af04010256169809516f916a696488e30ca24b2a293c4a3093e4c5c6d78da28a231bac6ad44f7844a3b1219dc653067513661e784bf862a0c4c25dcf4b05fd12c63348872885707b417844298b6e3ef21f5c51104010d6e37488c2868f042400381a30677194401743398012001c7b242ff8e6a26ac23c42d9807211e40ad4269879e44745d18f4b062a0c641b3933083bb410c47841bf91c623843288b80836f0804a9e86308287327c3164127802a35443e282ed187e2af47a88877157633045b181b70286172433282ff05b20d9c8e98d1b06721f1c3ee87db03ba09a45528a01024e35c425e81be8673346c8e98665157a35447c08a9d153627f48fb87cd0f9612fc7ce42ff8f8a3d4443b8cc105da0da416ccabd1aa2231c61f91d300de0d1c1a281b3270a108c2b282d91f021ab216ccd1b0cca17243e387dd0fb62a9452284bd1fd23d0478d861082871f147a88b63036e21dc6608abb002a2af446382ed187e2ab48618aa7153e17243e887d302860da485091d3097a01bc1a383450366108c5cc8a470f323fa43084143940610e41af8142855707b473042698b521f1c50181531529) (ReplayFast.packedGroup 6 0x18d498685c720721aba36bc02114e51a3e2ee8a7f13d654846ca90c313ce291a323c3cf11c516a696485a90ca62e522eeca7f1dc655222d5c0212ac5168ea058bf48b0f528453b8e0714c115ae00881f68a6f1bbc4c242c5a00e4b0215dc78121dd0a0e53c86d514e9079e07286890c5900864918020830b0d4c51b40ed8f12084c0d690b5022244ac5ca8c9a804329fc14181e7004203b40c282bb152e1b9c3f9877b11920df477b84a3093e3e84a2c85368577079c07687f30042193440784f91fad06160f3818501db153414181e700420aec52c8a5b215203b215dc283058a079a076c2bb0c9a03b4a9294610cc60f943089036858b29e4a3382c485771c8415d42c594f60f3c85a8a110ee60adc43d90a90f8a0b1227cc5b5094615aa141c1e700420a0c2c385a3057a1dec3c484f88b47161c25981e70506554c40b8ba70dce1fcc3dd880f1b363f5a2c3c1e70506061637387f303090a0e1418a7f096613be53c8e1114f50a0e53f81e713ae193417783cf0e060b141d389ab0506211a15dc80f1aa60df2141c807177e1cdc00585391bd5099e22191b10881079e0f38a7e81b71bb4464878303aa036c72f41e783ce0a1c53a8a4f1e3a079c13386ed0e3a205c3cb80211af60a0c6a6876901862f5c5238a7114663d6c960428385060a3633c8c0914790a0e0108267050635ec4148a3d1812198c146835d06be0d4c50889f90312289a146c3ed0c9a1bb440b9153051a289c4648bd70f7e284435782b71a8e076c22185911c26375a146c2e10bba0aec57788b4850719346bd86ed0e3a205c3cb8a4714e23024960866305060a340318a3305da23245eb8a1b168e0d743578443189a076c0a28dad1c2613ba290c73d0a41079e0f38a4e8ad7366c2b141e783ce161c13341e794f6208413381e70ad629dc376818511b219e45d38c1107ca191c513458797ea15ae1e7864d058a15ac43287ad01be1cd22b5c3cf05de193416288650ff6037c2d589ab10721a1401f454da8ce0a1a133ca7f026a099c010869d14f615343b48a551dca45c22a6ca790a9a5464708454d89a6206c4778c7d10f215ac2a185a3139251e44f189c10a79030e52d834d213a0d7c0618a02866319e43994275879e0bbc198426784ce09d416289e114fd09d613383cf05de2334218827515622ad45519129195a0654198d06306260dd42bd427584ce293c13a839529d20f9488e822514f22d4453a4275872a10c43e283cf05de2a7c5538c1b146647140ca906306620c4a133c02104ea0b1453f89e5079e0bbc2a68ba707ca447499883131e7e099a2a6c783202a099a222d11d26b609a499894c884eb29fc13a8ee314b2296c52a844507ca26e20adc3cf05de35cc32692a302b627747b2857a888b3b8c47842758f8a008453d827528ce29d43b58a1084eb10c41e782ef0f06405413a857b20c627bc17f819f005e44244eb82f90abe1abc6ff42758f060bbc1ba945f00320c4c91882ff04ea3d9455c84c5093a0e72133d4670393306c513418585de0f3c81b89750b0d01962ce854b110100860108a7e80c70d4c6af4021949e018c0c287f300ca0fcc1fa83ed07ee29ec3cb869d119a15348b68a3b09661d4c5d489531a0e00dc4bc8b7313b2099c5fa880f075e008438e8acb03d21e4a010c7530df2290c3be8a0b06ba0adc65a81c90e7a11143f480110041099e37387f3102e20843dd87bd1486527c7c688c90ea23cbc1338ef48a9b52841fa83ed07ee21d45fa88750dce1fcc1f28797102e209c4148e650f1a261c6b98f31259614ec57d804110d106160328a7b00c60fcc1f683e5294215340c2464785ea0f3c134875510c90e362e9803e830b298453a82870eb22fd40c28a77071a215c42a85c18d1200fa2a6d4a107ca205c4108185947a289c53b88c905ea1bb45578de5211e12bc037916306890196031806511e21fcc37388170f7a1eeca4f8f2f04ce35cc0c288f30cc62e9c37387f311ce0b6c35786b90c59019603288f08a433dfc43f438d8c9a1bb41c6878d0b550e3642b8855007e03946f58d9b0f564b32032c06300ca29ea064d35b26ae04f447c406588ea29d40328a27104229dc3768a61104e205c3cb869d119a2e9c3268aaf147a35ec4148ac105b600ac07880c906ba0d7c50883a313f103260648b090d1d0b6e57282da8193263c4c388b10dae3bf429080c9004616743ed84990c8e1532064c5c10d1e03241c64ac1805a1feca184aaf8f1a0bd42d586890d0a00fc120841f1b31019653a8353104229dc40b94a1174e019451e82e11d2e17746bd88b500fa3bf441440658c9a1bb43c685ab0cc61a2434284eb007e27e412090b3251a2c1c0b380648b5719342d58d9b0a6a4b2c01787cb1517037c22645ab99aa16aa43ac6e70fe62244326880f11f6366c965406380c629e2407c64d11d12026372877d06091f0e3578b8c80c7018c53d8a7f10360a1a308cb9511b6037c308472195821abc17a864d01da2e5446d80df0b7f0e9cadc8685292e37aa031ca7f00c616fc1ca83cf28c20f945e08bf50e072abc16245bf80c608dc17783cf0c9a0b144048b9501be49f45d182ff24aa0bc41f2831300d623cc47887c306f2198c40b926b189a160c6f5406380c65212198c3690af5018e031864d14fe08de53c90a914f5018e17783cf11d2340c11b806306d2)) (q (ReplayFast.packedGroup 6 0xbb44638c050dce3204769848f048a01643de8901069502c61e7800f0c2d02b610981ad210a014a040c2ed10a6038c0759075079e161441c80e880af008400283df14e630fc3328063015a28f402b8a77285e293c53c88eb09d222d47a082e905ce4a0468d80ed097a284449a835d0eca49447ec814d1dba3cec04040ad85da008446383df079e108c0078fc309b23cfc23c8c9f250d015e0318005015a0084475806309d2005400283df14e628f40108c3f0cca231c7a08d1b23a612bc5668a1100ae35bc53d4057949e0d742578021187e1994372871d0ee6015c8af8a61102e1dec3a340ad80420bb41ef83cf0846003c7c88fc309b211e479f40638042001403187f3014a29dc1ef808f149e289c1a98a7b158e29cc61f88eb09d2346c8e9866516ca12f43ad89bd25020e045f78a3d14220f3c17782b703e619b2052c6e7118a214c07584dd0f7a04b486091b71f1902465498a2b152247d451f406380c6008400283df187e23ac03dca7914e6293c513835309d2340433286e31a36474c1c38bf90d46183403e85690a32164c49c893f15a60fbc8aa905f044e25cc154826307620342031ca79000a008431a87b507be30fc5278a2706a629ec53983031a3612d44fc84af14c20b24508942914ee2314372877b0d2a175c698400594ea01ec03180b1015a0084002808f0f2e30fc4758a7314f628f42cc84e91fd2199468d8bf90d461834067859f08fa271203dc02111d613a40568021000a30fc539863b0c6a43dc03180b1147a02b40108005011e283461f8fe914f629cc3328d1b23a6024453b88a1227a2db425e88b500f60ba44214091987e474c0378d1b095e0bb43df81f501c602949ab848f040a014c46d831880c7018c53a4081876231a2031c081015a00840028a4f011e30fc5398a7b144e28f41a982e1028e29dc03181b31a3a4302040ca75079e008400282ef01ae02b44758a4f144e0204274808f141a289c1a98a7b14e630fc33286e319a6346c8e98173095e01f40488a77114208341244091987e23145888f910a4643042eb81de810302b4010800514e623ac31a84e9206e1fec3e283cf10ca00840478a0d05de30fc3328cb713f2547c0359063032a06c44b0800b0bae063a002ca75015a02440588021000a245c97c8635004223ac2748c790cc60c7461f8a7914e6293c51e8cbd0daa22d47f4860d05d2474c8c985190101001653a812711d629e45398a7b149e283451e84e9103e31f47ed86d5187e3a247f482e90452094428985191272001456989bb0cd605345fd849a845330fc31d86370452206468d86651b261302058c2ed00420f3c211800f04d1024653a80b114f202b4048420fa5f20f3c177864717c2539c08482fe8123008436a88eb144e024451e82e1201902465398021122e30fc048830313f102c653a80ad004230fc53d876914f229cc51386d5195a31f47ed819501623fe451e40b1892a293c4458a73004230fc1e782ef20c60c4c10790370c8e18d4a738b55005a14ec2ac832514c21ab4a0e80b11a3d083e4458a4f14e629e40108c3f086209d450894291a8e3a442cf8326815b008448c80b5015904ee283868b16ae083a05ac3290cae43da056c02110ee1f14491891909e6001c51e80ad044202d453a40c7844204ec42e9384816b205c61f8a7914f6293c5068e81195a37b463e911b0f46457c15a881f0a86146428b822d03364e04742897d0766353c8338934800f21dc48c8c3f079e0bbc4728d7304d64a8c88e8735084e001c36040ad8042248c48c84f311d629e453d8a0d144e29d46568195015a28f41708fe2815b008448c83cf05de02b4472898b046635ca056ca4f0042248c53d88770f8a0f3c177827520c60c4c508857b016a02b46a385911a2d008653f8a4f05ea16ac22287ed004229cc5c592e307ca28f481b8ba30c6a031a14dc4b32a01020614d808085eb293c53f85ab088a170c1d582f51fb90eae0108de685eb1fb448382f50ca2366c57191130d5d0bd62e982f5259611341d383ab0d5e108411d803f005e14cc32988108da31b443168653005d170e53f80210b5611142e18a7306930d2451345c38fda241c1e790370e6a194c3288faa888b29fc2228733004229cc52792e31479111653f8733004229cc222940b1a29111639986690b860bd42d584450ffa1de43728b9b171623bc1f2881706ee1ec22e1c7330b862a1c53f45c38e6600842e18ab114b22a4c82c8a308b8729fc39980210b86273439b45c38b5611143fe80211e921de437285c28f1b29cc5279059144d0726527940b03911cce0108733156254843c680210e662a4c52c8ab10b5611143fe866f206e18d43288cbd0e8628023c6c73300422ac4549940117711d6632888e88e7b0cec474473794a628a451547338e6629fc0108a73088a1cdc71d8a768e6f16ac4648f490dca069c3e1473394fe293c01084fd94e6304c5134445888a29fa0ccc6d50331111639984fd088a293a36bc79f0d5d1aa687286a8888b1b5c3998c11144e30245dc8a3d07ca0bd41e784448e6719bc36b4721a5f2431c19d46d18ca2219a2d5c6d10b5600844988a7f0e061c8478e8d148e43008449885ab0e061b4453f8eb917e91b463688a4e8e0743dc329865124e11b4636b85ab004224c453f866f181228f46098a2711920bd487b86d1079e) (ReplayFast.packedGroup 6 0x2dac51740eb918a30fc01f89bf041616242eb818a818b231400281eb21da246c61f88530dda31fc1c792db007d022e1b9816500d60312026ca7f000a01340a783d9011647c483289b7034e06bc4038f6501d608dc3ac40eb900e3cc457d8ee90675022e026814f01d607cc10681d71c82430c10681d71c8219bc04541d7800a0dcc9ba88070ca24faa045c20d000a0dcc54981d7011619449ba420d800a0dcc1ec820d13d20bbc7dd937505fe30ac16c802b0d8107ce0a7800501ce0f64049804d01d610e43f98f310c6a089c0f9833b1da6311c56788171c7e29cc1108a3c844f2b0c539866902e5022e9f585a9195e384433183e5011507ce3f98005044e0cec3288232829f053c02680eb000a1c8c8f8906506ca3d2c0d381af03e61abc19d8cbf0c6218b42c28083193e4d9ca7841f3829e00148f88f4b1362013483281af034e0d9417680eb03e629cca338d1483e700141ec87f30dce3cc493f87670aa6196a0a7ca7b009a03ac0a781f30452092400283d9112a09441778453074e3d2c06f9259172a0cec9f54229800a0f6454981d7195e384444a82ef0cc60f941d3808b1e964fac92c833a829f00141ec80eb009a1fcc798814f05520cec0d7866d2652239c40b955b1479053e02680050dce1fcc0a78669171623bc1f28817121e08a2040c081144d08ce373833d0a661a6a0f9cbf51df2206c16381a3860628c2045c8d90c2101de5338a251d6e28ea026ca7b01d601dc59d8005009a01dc0f9906480ef0134002906507b203ac045807703460af4a1141a381d6022c03b804d000a41948f8819f0466508a045c04d000a41948f882ed07b203ac3aa8ae510ca022c998827d034631042a994cc84fb4cc47b281b10de600b43e0865b0a6909d613e8259a6ce2dc2045c00507b201343aa886515ca41948f883a3033e19447b28ee915f501de026800506ca41948f883d901d6096413a82bd029e2aec7c3894f2022432456983e500ee3d2c17391c103da0bdc1a086531172022c09f862c85cf4cc4176820509f6352c60b8340857b0d94176827d26ce3c94916933c84fb1bb499887311472081213ac259000a01348f8906507b203ac05c819f046609d455d8f87129e404456980770d5e3d2c3688663199229da13ac00523e241940cf823307b202e40758a911992198c33c86af1e961b4212cc04d000a419417680eb04b24cc451e8005081a407a12cc00520ca06548f883d90172067c1198259147e290c4108d15238a1f1439e4259800a103413a4233a6b64d5c20b90a4844329843378bfb1e8e217a0fac37f1c2101de7c39011129e353c3b48d150cd2208403b89fe809b053c0268348829f03ac539404d94f6053c02680eb1dca5032026c14f009a00147dd81f3832a32b453c414f846601340758a73000a0f2467282591f762b949988ec5081e1cd41f280ef068e2e2c3108730809b088407581f3009a289a03bc14f0b9233c418b8fe900e601dc7ae81f4809b013472e80eb044245f413e8bb9202225641fe8ad3141627cc2fe95b51b0232dc5d985cb0b9a0af213ec9fb28ea28fa110c04d1cba03ac13e82e714662ab45018221143603ac54a89591772100c54488ef1b0232dc4188bb30b96173456a42e784fa03ac59d827d000a29e416dce1110360f9427b8b50857b06d449c427d84fa19e415442b58c6a18b2154c00507920bbc38182270ca61944017823b261e1cd42298a8284fb4c3447983e504eb00141778ae1261e3d2c86742699466280c1818a948423376c606419d945640c44fd404d809a0674108404d81d609a48618269033a03ac33c8a3d0bbe556c75b8817009a4fea135ceb723e63a5c17083fd217d09a66d0819d800a0dc4177825118563d2c57083e5174e06720a6c14d14f5098e29a81d884af258c31680e5007d094600283d905de2ffc25d8c2a849319bc7204233814e0012026c00506e20f64376804d20aa239c32993292ade0b6a116ca73045307fc5c5419d833a089e00283c9044e219454586ae833b00141e486530ca22b94017823b059a067447e4227800a0f244748865102214d429987b3160a03bc80f4221940617f454a421181d639040eb85df183a56d2106ce410cd2075a0facefd0df507ce51990c32b21075e7b98a3e82fb00141b9817c81d700144e780ea831f29ec53b81ff16f1056e145858e829b29e40ff8e10828f23240ea937722ea10542fa93671216258a09dccaf28f2198c1f5407da07e33d456e8e97105201f4254412799ea307c33180ed9f1a0802075c00501d62d8483240eb800a0f6c075864d01da29fc33c8e4081db195c00283db124e056c32340eb84ae0012071c7a315021e9a06bc76314c1034633581d70d49031e45088b4800f246449184f3000d02c6333896480c70bbc1bc84be8043231c345898b270a4d1a002c063000a17ac0108abb149e5284a68892307be02c41108127102e031c067ca7514221dac53d40c78162031c49182211dae0f7c43b8919118e00641d1802d0ab6157c108813b0a19018e002802100c62aec058c9190169020653b8a11285e24148ff4063800a00844758abb144e13a448c892307be13cc0038a3d05c2015e53c8e8914e900160108c3f000a0f7c03188c705da015c04787f30dce09f460285d7047e0204056905301620af43c980cf0e1e128c7eb866c819f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x438a0d5c80d0f0e06ac3738dfc8b9f234446a83b907523c2a2e6ca4315a228ea076c77901da1d2a2e5c8c9267d09961378264822b16ec08a424194221b8453c42338dce1fac0f5889101de090459792b90d5e079c32582330b15170e3f586e71f9e3d3a2d5c7650ec6283a2d4c9290cb24d9c238459f90820a422c8c7d5229231a2258c63909610f1e21c831d0b221b9c3f5840d048207ac40b92d1165e23bc6cd86af074509060f58b2f0f7a1eec46e88e7048214cc1e389968b2707ac0ec85350a662c143e845918cd218e433a8b8a8b1f36fc31c80d1213d0e360f381eb111a0e3218bc40d19a10aee42086ed21661eec18b923d057515fe6be8d4e8ae7410c6cb8d4e800b001439c4569800a197a0b6c00502d9027e002809e80630014018455b800a33fa2a8c0051aa9150e0028c2e8a5b0014a084523800a3a8a28fc005252914660028dd28a2f00147bc4513800a335a286c0050d0d141e0028db289ef001466c408d800a023225bc005096d13ce0028550816f001405b44df800a4fa226cc0051601132e002938c8983001494944bf800a48da1d0c005074112ee002910688c7001423144b5800a4ff2254c0050ebd126e002952a891f0014a22447d800a3f82229c0051259112e002892a888b00144974431800a28d220ec00514b9106e0028932881f00145024403800a29f21f5c00515650f8e0028aa887bf001455b43db800a29b21ecc0050cc10f4e00283e2879f001440943c9800a20521e0c00510150ece0028a1c87630014524411f823e1c5a173c00505ce2a821d5c85b0c61011e0238dbe8747198c0ec438f8a6607621c3c423118e49ec82842678eae46d481e86d31e2a0a0483d83f7080e24ec13342818eae1b4ca7991b51db200dc1de899d050223521c1c36f07030ee484c436f9b1e1d5c36994f3207a386c747909686d73ea484d8c68842308445d3434991660ba47498fd912862b4c6f289c70a3e24e21a3cc690b26257c117433d83aa47941b7861686771f7c8a443298cf240c2193c8f71fd90c5e18b88a2864b1f149ef86ed10821ef43dd82910efe48f476d90ee85231ef41a788a505220b5214bc6ed10821ef43bf85bb04a2229c14b9238862f48f43dd43038b9219e45fa8bab1d26267c62d42f78f021f149ef884124a50bd62e48679228615ca173cdbf151d0b662f985c9057a25ac5d3404d82d201320e3caf72056262417083fd23e6401c67581c6804b04043ec828b11621b5436c903f049e25c44bf89a9131e19140128231077e0ff40228e96858b0ff481f82c484fb17fc008827c83f3336c3ec88d302024bcc7cb8b870c7a07e48158c691c1e19fc6a741f98ed2097c1598701110207e426d8d90858f182c3d342bd84ee0aa68218bf4851704047c486fc84fb2bdc4a8897712ce395c02142778be617245d38bf51d2641341478c5a84a316ec3bf88a2849f2b4c4148bc91f3109263ec8a94845b39a43578dc9048628e4adc4229851656a2113c781118a212448f82d325c222ac2bf890c844330fc0479090841f325c6478b6905163f62106cfd912ad07ae06f84d7120d075e78c88f282fb2474424808f0efe18042dd8bf71156228c4c5827118921b120a7c8f711ce132ca5d8c4d0d5e2d1a075c2010a6a1f2a026c3c7009902d63bf892905a60754227836b109a031439d8d18800f16e430387071f46058c22e95a50c1100160028923000d00160a7817d000e02d4002876d03ae08341ec8cfd11d613a45b18be119ca289c5398a5105c2452c87681eb20fe107481280ea841b00140038671000a05f400381d70eda02d411683c0841738640738ac283af00143b68925041d06fe9dd8b1c831b19cc41888ee82fb001c176800506ca05f20c5ce0714c505f600289250e4245648f787670ac2196a0a7c0071246001c0a780050d2205f20a7c14f000e0014169836b14fe0014492818d083236ec2f4414f800e248c0a7800711d605f600282d3124a0f641b88b8515ce393c5a9813317c2112c00282d3124a1e2c5f2804b1702342a0a7c005000e062c0a783830b0e02d20a7c007031629dc003817d031623aca05814e831700141b582d30f02062a0a7cabb000e02d40df8e07029d06fe003800506d60b4c0c5c005124a062c5c088031e6623820c5c005124a343a05ac005124a02d20bec0070eda00120a7c78b1a2a298a062c163082e11c205ac1bf100a2f8419d8c3c809b03bc2374007800a0134475891b018a081c4e78b61016a001c6a89065147a13a4a8e88b4818b062c002804d07a6453c48d8c3f11d6196c089810f23e205f427480c503ae053c0eb8005009a0314296818b1236453c1e98c3f0cb6043c0be860511d613a470c801b07b204245c7811323e22d8c16f8aeb29ce1c447a980910cca137a0a7c14f14e60c0c8b341d7809a00148a78b6307a630fc32d80c50a5a075c08983d905e247c4014818b123643b40f588c505ae2d0410540c583160014026891b229e0f4c61f865b021e05f430288eb09d2006c014811323e22d8c3e287f3018a35343c780c705be22c4a738195049e3d4c37e81f393da2a3a0ebc8bf0e12539a0c5c005009a0f4c5b1914f123630fc1b8818b0cb600bc13b85ce83170014026914f12362d8c1b883ad0836107401f841307b23b7c3b38113117e3e2c63784311c962bfc486414f9462) (ReplayFast.packedGroup 6 0x289c5398a6105c23cd42c745c3987e11242e286630b85173e003808f0b9e3e7a054c5c901510086010891d0e81173e003808f0b9e40a46a88c3f0b9222d4a8e8a3c8bc3001c8148c3f0736172445a951d144202a451d45d985a60dc40b5899b1dfe38822e7c0070b0b023c2aed3df0cb630fa282ca4107db3c548154007800e100a1cec7530eca1d741828a1a850f3c74143418f8f521b2a003c00714fd03de3f586e711ce1eec99488c30d5e069c87f87150f0a527a003ca77000e03dc37c8a3d149e0fb42ec4007880629fc0c78007147a0a967cb8a7a841f128c5f3839c83af192c015820e831f001c0c782a5000e03dc1b281d7005600a41eb864f0eaa350c61b8ab900d21abc2828535036d14160669524899b14d44a341d781ee28f400382a51b46192c0eb9485041f1b9c3438d9b041e3f94abb420f80761a148c88dea83af192c0eb85b5072a083c3e28555172637ac6ce8f4b1b86350a107c5b50946075c32590ff0ac6149429484d1073a14143a98041072a5494a308663080236742668d43075e37445538a1b155a3da410744cd8d5e1a421cec1ad0e350a960038a3d08722aec86483fd073a0a945fa84b11d710e762ef95b2854b001c2258a3d01ee0d943458da3053a1b9c7f286871b361eec87f91c31a7a38bc2ae94371bd50a76a9293fb218609fc2668a92800f03dc51e829d054a0e744948def05da0d9487d84c30a5616ac003452b805600a40b483d70d79001e1ce84c321f60d94176831d125220346d1852b0aba3ee433188ef102e228c3878313000e024c53b804914c114ae6d1880d01fe0e7426190fb1bde21b437c90ff0a5629e42c2863511a2173c17a45859f72198ca0588ee8a5714ec43687970a5618d446a85e911a114ae87d83651f72158c295858526ce182401c808929e1130e87d83651bde1e142e2801b0bc200ac1eb8daf1cf6127c9b384c30a1117866f785c500361e1487d8929101a368c3d285e109460b2c2848f4f1e190e7621c8abb174e2fd41fe88ed073a37bc21485c38b924a021cec4b114550a7614e80f7054b37bc34d429d81ee170c49490fb0b0620346d1839d0c963ee433186850d1223bc9b3803f102e0b2c37f829d0549160e4948365005605a43278e7b0cb24d9a1cecdef0b8a006c352878521f624a44068da30bc21e9432584a305960e742b1858310d5170e1b280f71bde10a400f86030b861a7c36087eb0d9a30dc368802907ae49fc6a1853500d11b463438da28d9b022c6d1880d06ca0bb43438d9b0f7643fc8e192b90aba06dc45c8d648b8703dc6f784290b861b02330c36520e61224045880d1b461c4c2508f1688531e142e28605003610a42e2801b0f0a0d9498b8da3284a36bc374849f0a1e47f433087128d8329cc356d40b18d51a961b2878520e61abc37382991e9e31445c6802f093e4c5c03486b48b8b0d943c282ed091217121eac3d514351a8630c81dc8b5716ac5338777142d1a6e53b81ff16311a467a5862c8d170d94176802907ae4ef485a89928d0f00b43738fe51b3649fa341d317005e0f640d789150635198644d8f2481ef100c53f80f70cc22a6c52a8a412a3217665bc8b970bb245bc5b491550a96438a330c0f70cc2290c52b95610cd30ed45cb85d90d42363c8b78ba70fc63c4a330c0f70da61d5c78a8a3d0c8a3b6452785d987da101a07bc40314ea29fc53b80f70da61d5c78a94f3147a191470d83b911aa16363308a2688e74fec2c640f794ea29dc07b8a7e86931f643a78fa711a503de51e84bf0eae1b4c78a863714e640f41c1866927be0d94338892921f60b4c16582d108e60e0c3ab903d0da63c5431b86690f9e1f14a798fcd1422191470d8ad301e20ee44bf802f11aa366c07b8563264a125440b8bdb11de3da42ec83492b5d19d61f2936711e6198c4b1467392524f7c1b882d3023611cc6fc866c8ce343ec4948365018a19b63e293df257222a2334c7570da63c54468828911a50dae7e68f2706d5199e6c7863714263a64515466181ee362a329cd8f0c6d153e357864689f3383c32941c58a6a080207dc949038a03ec57b43c595261f2454a4351883245d210ac3c504290ace32586e70fea366c44888fa83af192c3fa84f882b71a142d78d9c81ff100484b409d8bee0acc008815b013a235407d80ff06a1056e5d480110a9e075c57b882915a623c47c2815a83af1a0c0eb459d94060ca451942b38fc20acc469825f1cb1153e3ef859d11a215242a7465f92b6406232dcdbf14e5195e8088ad31eea2bda329d2f306762be2184c3090e3d17c60f4831d0be20f6c2f7c75d0bde0ea436f46518c8e193611d858a8c8f079c446803e8c8b1a0c7584595918e4764018458f905e20b42c740f397f233c40798990816318e42ca866701623cf48d98af6845329047028a3e8257432447793fb0256430c5f582290dbd01262f980488c772aecada8a3b009317bc02441cd839a376231bcf35129e3b62190c849123a3ffc2dd832117ee31da310c63914e518465bb8a728c172034693802e873705ac48f85bb0c023a6c8918e6f1d661a2c4c5839b27a517f65528a3114d2169c50c44f18cca13c22e5c6f1147d16265a785ca821f23243bc86e5169e172c1bb80510c0e00fc264858926761b1436688a3021e20322f5c9290872090433c87eb18421e922f4c3b70772)) (q (ReplayFast.packedGroup 6 0x319a14dc929108209443e284d711a205a431a8b0b04f729fc51e8ffb144d02d602d8007016a043e494809f06ca1b940878c511a5d02d649480b5047e4f7c46983af0efe0bb41b2879f013e232427d831307f208141f3416d948a282c520876f2349016e003805b187e023c0b6865b0f8a005c9ef416d800e016c61f8015024209ec6df8a5282432124835405b800e1dfc02d81210966361414d87c503221b9426e938918a205b40178a7f149e29e40788d87177a0ed43ea85df1a8215ca0c8cd850f8a0a6c2598445000e3e7c42088a504060a9c6c38e67111d048602d8445000e1dfc4648d850f8a04847cf86e510122e6c9c493f314fe139c715881700a104863bf86ed10822c5c1bb88a51c2a0b5202dc0070efe016c073820b02420e840c8416d8efe21047b38ecd0fd63d3c09690cd0f5e139c0b643a194fe51d4513405b85da0c2402d8428861308fc04f86050efe0bb41b2879f11923ec49ef86350cb6234c35783af01c2006c13683f920de26d211fc77f05da0d943cf88c90dda3af419a8589098a08d604483f88323281c4fd8c1d13e1048652589f32b6a28844778cb71b02205c25782351765027e17680dd0bb5004e1f19061176e0642003c403000e23ac274812100260c2404f8b331fce30fc53d833b149e29dc51e8a6113f245bc7b78b97076a12e46828b6501f60fa45e987f88243004c184809f000e30fc53d823f149e28f4a42812122de1b9ca1083a10f8a175c056409f80260c241ee94d1000e30fc53d84d3013e1a745278a77147a2b1c4fc83b50c1e3dbc8b78b9706762d9407d863f21b214821eec013061208fc00382c914f64dc41d0c48906d228f446382ed187e293c2868a1122de0ed46028e9f0f8a175c1f2905306850c8e57b91aa8613027c0098007187e0c2453d8a3d02422edca424309861208fc04f8013000e23ac06284e9147a534453b8a27137a0b8486f40c592420bb41b2841920c22f7c345829322ba368c62f80c5035a435c2519265007a0a8426886a712250c26003809f187e0c241a48323073728f4090ca7714c20484513423f802608fc124ca4f147a29d49cb8a7a847f001c61f8439049210e4009809f000e23ac1a48a7b047e13a4063ca2705c2031a1a4c16b06e6248420c829318bd0926191833b047e29dc7b894d114ea09244fc4323802629ea184c0e700960b0216fc367133109263ec8cdb0e8a119431f8eaf18d108fe0098abd000e30fc19d8a431482488c3698cdb11a618fc28241f392420d9420c8835052651ac235409f813e100a0c8c1b30a2e13ca090c2e10611027e04f8013000e30fc70c865b14e630fc31c8b7704c228f479a8a7b18ca3ddc2cc87df13822bdc53b875d07ba47dc2e486651e99034661f91d517bd02c65ef806f01622a4454a8349151d02c68e98c3e813f027c20140a9986a30fa04fc01301a202c40548007013e22746c287c511d60bb41b4848909d229cc61f863916ee400c0c883af0c1a337c18940d1816202a40498013000e30fc21c80d10f262b0c32d808514f60cec3f08a3d14e618e479a85990242168456d81bf8d5619ac73b412194ce289450782e115ee06fa042cc3f0cb61f141b9907305da231c0428bde81a3001c61f80e717be01bc55d8cf114e502c60548013000e30fc0dc80b10cb629dc1cd81f30bda0922058cc3f01ce0bb446390611aca196c3e293df047e2bfc1b681e107421bd465140a9800e30fc0dc812106ea024c0038c3f015206b4765865b0f8a1c6405888c708322f7ca128ec709421f9a058ca3d14e6001c61f801316662b0c32d8a61087218e45bb8f35075e0edc8ee82df14f6289cabc80d10cbe02c2054c0130242001c61f8323015113c67818a9487370e6c53240a983e60e6c0548aa7170e2a42054c6d30bda02a4515439b94d62e1c531432386ea30fc17688c708322f7c6b2840b1d8e1f9c01f865b27be4d243798e4a8243001c61f804b0371024648e85bb0f16180442880190caa143c240898b28b5004e2018013034a001c048812109e20c8a0bac2ed035a0c1410990b506ce457424781111cf200bc9c282cf109e16c40ba412180261d4c2e781210b5606b41cd41218b9e004c16481a4813f001c04f8c3e8027001c047809100260482278c02102ed04860038c3f147a29dca68812087370dd47658b5b1f96463c5dd4013800e004c048808f187e28f453b94a10243293c53c8b97076a3db441b812116ca18fc6a78590864702440038c3f037328f4527862b14e5004e04885cf000e023c1648013123a06e453b8007187e172451e84f121b906e630085bb0f0a0bb424483690f8e31449c48911221606e428f86ce8027173c1648091000e023c61f809f15760e6c009863916ee36fc2e4866519e212dc6b18b6b0c1a0c8c3cc8b9887371e14176848906d231449c481b9075e1842048c5cf1bde02440d2ca770eca28420d1c5c501cd024653b8007012240a41cd85cf1bde023c61f85c9147a06940d184f1aa3a2daa0d2c9f105c2459a0d1ca31034a2862048c39b0b9e001c0478c3f0b1e068c2e480908347001c61f85c309e2068a2e1c4f11401163e48f8def011e0bb41b288c70832418462b81b3191a07845799073102e1e149fb439b8b9e37bc003808f0b1e40a41cd85fd0db617822c7c5cf000e170c0738007011e30fc51e8ac314f2) (ReplayFast.packedGroup 6 0x4cc49948263025a1d4445c804f01b218b4a73858b097608e413c94d881b330fc09382632a9d013e47393290f76366c3de80d9005e12ec11c804f0631098e003884100aa053a06cc8e701b2556435c4191987e11141928d848207049c0038841187e1bb402a8b170f02080c0c88d870cc6224c45c81f30f8a135c469864f075e18b476a81030c0e49820f9c8410f021bb444988b911ee1eec3de88e71f1a2b7c40081d31dea00fc167834f0d7e21f435d862c824f30fc3cb8055000e049c131810b14fe21b40f9410b8fde4c5c26b87c5003e30fc17683650b06180c53f88d1011618d406686af062a19d4085889884c7001c4368c3f0f2e02d453f81f3800e1c7451e80d5144d049e02a80070dda0dc458b878105a6080c593931702ee1f1426b87f111a2049c00e93af24623bd45a685350245049e31a8055000e2eec76a819f144e28f4357812682ef210448140d585c20b1205ac36505da035447b825880ab001c02a80b503e605dc1318a4f14f228f49768a7a84c7231461f877b0dca214c14c8ccf236e1d1c77a84c7098a29320bbc055016a05dc10ec54d095105de02a805b000e07cc3bd829900aa02d410e84b302ee3ed413482750f8a098a13ac00703e61dec372837d0e2a128c24f81a7005e1abc03486b900be28f40378c9484d312dc5044177816a001c0f9821d059205da10ec77b0dca23243df86af03b6069c8db8c33043907ce05a805503e60cba114c7c52446233c3ec87bd1efa28cc11282e1071507ce00380b503e600546c241f380aa02d41148263218a1f640f94229816a3e7c1148263816a36120f9c05503e6291a114c055000e056c05a92230ba207cc3ec86152a322a8a0f9c055016a2ad454f819d94b629c4334415b86ce036a05ac15b000e015405a877b19063ed40ce80e729a215d461f85c903e6234c468863f0c7a28f453d89f914f228441db8ddb0b221dcc57b82ac83e730fc2e494d10dca23143e294df0e2a069c34a84af1689067600a83650832481422c933d187e234c32d83af124211aa0bed3df040e196a0adc00700aa02d40ad80e7187e081c11482691ee20cec0be88d11b7e18fc515819d13f62bdc170829a82fb13c43ec8c4b13f9056e61f801503e6196a05ac15b016a0154003817d04ea0f04641877b1f6a0a920bec0b5000e05f43bd8c830fee1fd47da94cd054a098a190c77314210a961b286d7197d05f60be827581ce098a0bec055016a14b400386ed0f8a23241b2844f11a218d446983af02c2033410286af063644540db8e350a660fe20b0c36505da09d41894025a2fa009205ac05500b602d4131800706ca0584003805502fa0d9417693df1f62514c1d782a502da29ec187ca7f076e040453c830b903632bc708837f0a7d0a963c180e083eb514c51e8a7514f629e40fa904884e329fc2588a3f1f2e2a520bec0b502fa098e51e825194fe289c122d47513f105fe357819f016505f600380b502b603520b0c77b0a4e0df20adc05500b503561b282ed119223dc9b383f9215e48b483781db007e1abc044813f04c503364648968816b015400380e706e6012c17680dd04b202d406a80cd02da044e1528a7e81ab1dec1be8df50e290336073800706e60bb412c805527be234431a815b2ac502d6003805511ee016e53d81fb14fd0156003877f00b616ec05a8055011e212448e8fff06422fdc12888ab08b605f44c5817f04e210b40998c49161501560b080b5051a02d400380d5022609141bc801b00b60a5c2dd877f1f3e27443728c51022e01548398d87005e162c35786b901990356003805b016a091414b877f01aa3e7c08bc6e52711035602d8601000e02d412282970b761dfc7cf86e518a22e6c7678393005e069c18780d50c6a526206ac1671eca1b1c19a82d5114e2d3c91d80d5017e0c2c08b4335807a00e4304430f8b161abc35c83d0848b09140b0c7c502c10c362dd860105920dd400c956b0a1e157c1e74245800e137412293df02c302d46c240bd8b761dfc300837500322144918826d098a05847b280bc848b044c05a805b0b76001c3bf886d0e3a1e5c101887d059e0914a688d870cc60c0c2c5887d059e210437688f70f7a1eec0b08ef51b362b1401788b9113d09163bf85bb10fa0b3c9968375003248c4122900882c32d3c995803e822702d402d85bb000e1dfc46482a902c2006c08986e500664e2462880550b120cd40178539051a08ae2c586890455044e05a800700b63e7c089828d949e0a3453f411391921dfc56281db0dda162475e84c501120aa417686af0d121afc14b862d00be044c26b4161800e02d417688c900b616ec3bf80dd0c020da42c4879f0072058405080871ad602fc3638f650c6a13141c98ebd1f610aa60ea836707c102d602d8007040e02d214dc67727762c7a13dc77f0dca4e24628802f0c9e0c3a05ac00700b602d407385bb0efe0a6c3728c832712314400d802f00aa0aa43e288d10c6a09ec186430f8efe1b949c48c51005e05a4494867d0cb22d3c01f82cb16410aa63bf86e52712314401793171b5e05a449487a51d823b3c40b81a7061e035408b858b17ea29fa14dc00700b602d4073829b27be3ec4469863502020ebc1bb801b147a0edc1d081190cfa18f453c8c69055229fa1d0c77f169e3b046da847d05960b44017803f0abe1bda1bbc84d0e5e))) (q (q (ReplayFast.packedGroup 6 0x1f40228039009e01540038fe50fee1fd4033801f0132094404e409982d2193c1eb8373299a022c85188c126521acc0e240679fca0f5c372877d00ce082203ec7c5008a00e4003804f0dca2324176836510122fcc661858b11a60ebc6a1816f06263d2c61b870d0d5e1efc26584d9222a37ac71a8d351711019601c805b00ca29fa008c0110b2e026c0fb881d1b8d019601c807d029a29fc02a8039009e001c26e805d0132234c51e83b7008a01f4a50879701aa2344080869d025231a45308a1103fe289c9e4854900ca07bc5e2409980fa00e404c81df290d026603e80390f2e03543ef87e10132233c51e803900fa03548828a7f025301f47c381ff144e23d42bf4099807201f43cb80d511aa28f453f8f870c8a2ea46a7858d18d101f602a8039009e001c26e804511920bb41b2805b016a04a446988d1075e18d46a1831300c2065451e83b702de04dc04c807d02020c2a04cc2ed14d6286c04c8a0282df0d941768313034e1abc0d786e504b2071ca6683890e1e1494a3f4129807204866d28a7a808b00e4003804f008a30fc32d87c5002a02941e28a7b18ca29e2022c03900aa013c53f844b00b604843e288d3147a298453d83b70ee23e1c0b78a791fca1a2c5138cf515ba47cc74b83fd05c245ac0948d0710522dcc4b8897f04d606d4022416f90362dba090c03900b629fc0278007024228f453d8a271d7629e40b7824483bf5224a6f946715b905be1b984dd089629fc3728133075e05bc0148165132505be47b837309ba1a0c01686871b36264c0af82b8826728f45138add07fa0b8440b8e7c8243015401c804f000e137402e8ac300b6112c53f868b016a368c29d812111a629e451e8a7b195e38448b586188243112c3458da3005a02d41b282ed119213740908c370a060ebc6a18993222a05bc0998e35171104860498a7f087202d41e294890a06253c46783068227248411840ff8b3a2ad204ec0551496291c51d8a0b013a27ca076ca610eee2842074ca1f0eee29ba065c0e9101a05a449483d70ef2045c2c5817d003e02ec33e8659007e0b2c23783e51616198ca5088f301d900e6003804f00aa1de45d88039019503b63bc8bb1007205f400f81170b1608a427480e9101a0f5c0b480bb1616198cae640e98ef21b94389949f03bd00e60be87790dca231448f82b1024200e2065c007009e05f402a8113087203a4065865b11a2234c6df89290c7e18f41d78a7914c229fc51e8a1101fe0edc13e859113f2410c1b9816b1b7a23c2065c00700aa013c08980e90ef22ec443684390e3a1f1407689290d8604640b1823501960bd453f40cb8a96233c53c8a7f147a07fc51387d705c2032a11ac365046a105c23640ed9586049a074c0e911a218d40278055000e1de45d886af14fe28f41318a2723e62b7467a81b3102e198c07640e9800e015402781130ef21b943e28713293e077c51e80e911aa0ee41318a79144e29fcaad87d507fa3a5c170879b12de0112131c77917621f32074c7c50ef21b94389949f03be18d453f8a79119e03a451383fd15ba0b84a3e40e98ef21b94389949f1762232411582351a863d2c6f594c501d208e609f83f8846b23243bc86e50e264c5c62984a108be212c11a8b4e845705f400f87790c0619820efc7790dca1c4c08b89290d861a240b1822b0e0a00ba0bec7790dca137410481ad211a2eec406403983be00e4319828508cd044e3bc811710823d9c7668f4f1dea43347cd874a809f044c0278f9e8227044c61f804f02fa001a113c207044d08c61b2841920c21a3459541138226013c0fa8a7e838f0d94176879f0d5e2324069825928b221ba0c6cabb04e1044e0278f9f087221b402793df00aa001c38e81c710b23ec408988d307720edc53f818d0c7a03fc53082bd18d1063602a804f038e216421c8113031a3ec205dc92906e6413c0b582cb05a21964236803f027a1a2405d8fb900d61972114c2ed06ca43ec7dc86890d0a3daa0c6d3df11a60edc1dc8a7f14ea29e436a828b087606344a786a118d1071e0038781009e4f7c02a88d3075e03840e382059bf629d20e3c00703d210e402793df00aa1c7408988d307720edc9ef88d314f2289c53f8a7514c238c424c81c6826f0bb45348a0101322862089d3df1f62234c0808a4514821b5421d8504809f001c089804f026e081451e8a4f272e29d2102c8531ef61bb454f8883002a08a209bc137009f013c3cb8055000e1c74436808f028d06d60da8230826f016c0274113826e001c0278a3d022640bc0cec621016d0356003871d156a03545234137800e04dc436804f0f2e015438e814683230c0c53f414794c209dc53f412794fe040e2588a7280fb29bc50f8099140d013e0278c3f020601f451e812714be2ad49cb8aa2824f32c42e88127153e546430941278fb2067203ec04f187e01540818797000e1c740648a3d00fa313a081cc3f009e01543cb80070e3a049c3e288d311a20ebc31a81470f2a040c37688c905da0d943cf86af040a0c6c0db87ab0219051e61f804f024e1f14468863511a60ebc3cb80070e3a0dc4033817f02060bb49ad8417028d049e61f804f0f2e001c38e80b5020728f453f807d81aa29d451382e100f9035606a8a3281b33d2c17e404f824e013c3e28d84809f001c093810300aa064442086ed11ee1eec3de88e71f1a) (ReplayFast.packedGroup 6 0x1472e8feb01ce161a002c0f700da001c00281130b0e001c0368005022603dc02384c313f20d8450b8a150706282a002c31d01ee024c00280488243161c53f408795a22982024ca7f14ee298433c8048800b03dc023806d14fe3a6c0d1816b125230b43318007010e0014494834d02d62fc43e285230242154c41d88ee8243001417693171cf615a44ae936700d61cc4998831a81ef01b40238929000e0d3407b8e5d1fd6039c0b5801f020b02ec62c8471262e0f9434c85b9178502ee16582d10132162c16e80ba81ef01b40238007069a43ec2c180af022603dc0908105101a368ca21864b102e2e4c7dc4105a1f624a43c88671020903de003806d069a011c05784c3024203dc091ca1506c227f2090c0af0b060bb449482cb05a202642c5802f161619f422e803f0a4a2a0c6f540f7a5661a7433888d101ee234a057d0fb125205ac5f880990d96192c2c5931705a2413a04cc6850b8101b602380071bde026409080af00da053ca4981231e021f14043412387061732057c121013237bc023899b07ca2e9c5558a4b146e02bc5514121813237bc16980471252001c1a6812100da048c09b85bb0f1604120a7c9ff06b228ba0a6d31705d6319ca5f82a31e5904de0238def0242048c003809900da0b4c494834d0c36007408d88d3075e319c5738163297e10dc5e682a3043611540ca8d510dfa5022091c2d312521f14780801d023619cc344866c824302640238007069a039c4cd8e2107ca4c5c32585b9281e3ee204cc047013229fc6f782d30ce224a446983af24b62b9a04cc04714fe001c1a68def05a619c487d8929013223444698635075e3ee40918ae6813324a44268f01102e026469483ac813304840bf89291b862b9c9b386850131041646983af0209048e342936682430b4c0b58e210b52192c98b4113943e0d8450341059156308c23540f791420a2a05cca2706b227e204cc583112e1a4417e408791a218fc51e8a7506de29da023c439000e011c05c8e5d1fd6039c04c886d008e02e4043800702663fac947955b102e232c07b86ac810f001c7f58e5d01ce16ac239928f010e0d5c3338a2c8173011c43681e91bde02e4073861b010e29bc5558a4b153228dc55184b91e6a0b843698729116a3c542cd81c11fa9021e55d80e70c36024c0438a91151e28ac1c28a63211246d46be857909c102e6003811313e60d64510408788e6478455d8439000e024c07380691e6a0ea44a78d4f1e7a268488c83631e1e0b841fe8f2a80d3001cada863b147623cc18f8d82808f10e40348087008e10a404c8a6f155617b454c4099957612c40c58a90808f2aec04c86650c7236fc25886a315562a8c2a386d3008d02665478a3f07020262043c0691bde021c5558a99020a2a8a043c31d00d237bc0f48abb087212c45488a8f147e1b4c3ab85c90cf222d44798f051fd20ba420083ff041901a653f80b9000e0d340438121013630dc35686af05da1fac37386d1171a0f5c76f8315099a01a2090c0b9010e10a4301801f000e0d3474186cd0d5a1a4a043c0b9000e4acc043809b147a04841b08a170ca62852043ca7301722aec003834d147a0554091802b005a1fbc6cd8137116e39344a292b91dea021c27641378fde00b41768d6525722bec992803d026d048e1769317024614d4299813729b209cca664137a6ce0db41fc8eb50fcd048e98b8439024622e435a814f036d048e1768d652572048c45e90e882474c5c21c814f036e19d4100831b215e327c86b40b994e629fc6f782d31576001c1a68137147a055405c802b005a1fbc6cd8123116e0aac93f412385da10540b48845264902e60bf82ed262e053429a853302b24d9c35a846901724ef40f6812282d3266473f815985da10544cc903507f1055600591e114ed053698b8439029e06dc35a814c829f18d41ec8109074621ca0a6c6750c6241bc5c4413783d20c7455d8439000e024c1b189a1134626944bd8a3d129e3cd40aa8bcb2232353c57b83a91b1e2a6a099ca1306ae28aa089c06d022604a6515835913f5044e79a894f02420d645178113145904864a78f3513fe27f4089d1e1210d03560ec82010212393204ec7851b4d026e509836113f50266548836f153101f62d88845114d002e9ef8f351f62234c53f8a790c820edc4a7800a80cb0dc4097405d9f660d4408940558efa0822027c06f0a85001e0038402808b10741ef83b1096a3022008c4b511e5002e6348e8f03b9001e008804f000e002c0228d850f8a00540528120808b001c027800b00ba005e3e2801509ba005c48e84508017011402d805d008a004410e800700aa013c02287c509ba0044229879700ca002c25980d504d228f49778a4e8017232417687bf029e1abc9b28497001643fc34487611079019602780070f8a015400886e514fe01942598133119e2ee43584065829e205c7154045808a00441464045808a01760088d84808b013c02a80070ef22ec408b80110dca1f1426e8b9b293e00e42c587cd14fe1abc46f8d868073111456c84568023011434e80390872013c02a800700ca30fc81789211f66048446988d1075e040431e91dd14f229ec5308a3d142201740898f71128231a457b8a2712f20b840ac94a1002227e41b9816b1ead019601c805b00ca1f14468807d11a602641878a3c813300e453d407d80ca)) (q (ReplayFast.packedGroup 6 0x109202ac03b216a4c5c1d7800b041e0146002805b03ae5212008c88d0a66193c32580d903b1002e0028007069a112c005805100221b9464180650efa137468981ad16b2015445d8067011a157c240802f262e1394166910108d5004602881e9087202240028475002229fc51e8a2719ea430c5f593e70fb222bc539408980a2001c034c0e701710146005800514fe001c1a6880926b60f9402888f3019a12d486193e7174e1abc7088cdb14f218d433a4051800a002c53f8b7b0aca4d6c1f2831d03d210e4003809306c6269447995b521863e1c32280368017001453f800700160144094866f2b6501460058005089629fc0f48007069a0c740288b33007642d43459317186e04ac28c839500b61a1a028c2ed0016001453f8007069a00ec85a8789035a0c1498b915d183252dc73c403b800a12fa005c00514fe024c025800b144e432423983fd00d1002e002804b166629fc0f4831d1e3a04aa002c007069a0014005803b15924c2c25981590f0202240288117025e137468981ad11764ca4406848122060c6c0b384e5098223cc331888680a3001c01d800b000a12cc0ac808915924c2c0b4878101160d3402888f30cc63e7c0f986ed0f8a135c469806b075e210435a889281171e04ab680bd09ae0c32044c007001605bc01dc00b000a001c1a6803b1cba034c073808902d6022c3bc811720e602544258b4f015616e43ff902117363ee4250813f1eca40ea055c16b1cf600bc7a1806b207502563bc8929012a16e43ff88a2812b1de483981171cf653349c988bb18e1022e005800700763974073808902d624a400f8feb01c20d340288104811300ec0058007251e020e0998feb183a289a01dc00b000a001c1a6878105a600ec49480830112022c00e811b115622b45a7814d0ac2058c3038fa2811705f417b8dc306ed020e49482d30f02012c4cd8e21262e16e46e28f33169e05047dc403b800e002c05c800b000a05f4081801105a6001c1a68603021629fc01d8817169e23c41f2808b1a5900ee002817d0206001c1a6800b0c06042c00893df14fe00ec04a80830aaa1584055815f021a02fc9e0813f021d02ae04a800502fa040c003834d0016180c0858a7f010615842aa82d30f02371401d81310dde13fc08680bf0182035423088bb01560c6a098c095000a05f40818007069a002c301810b00224f7c53f80830ac2155416987811b8a00ec9948f6501aa4f0402c865b0c61035605f846128bd02ae0fe87488107025416980050f02229c2ac80d502063944003834d0076002c301810b005a092c015817d00224f7c055815f021a02fc9e08083021f196c6f5410d80224f7c32d86af036d02ae3c0803f03a6402c68c83e52676478c31788f2812b00140be800b0206001c1a68603021600ec3c09317021e11f41e782fd07b206a4ab58f65012a536405586ef03a6226421b810d07ca050409c89f71bd5043e98b82d3114e16f401e94bf049a2ff40b292b5005d042e169878102ee2c9c26b931700d6059476a8d39017e0bcc23f401187be126c00841038016039c003800b017103861d983570861035642585ad114d022e1d793e0811310c41ac840e8077073c756400b800e002c1a68005029e0bb43c082a903aa4d6c9ab850b240204f477080dd24cd002e17680051192001c1a6800b125243ec01d86e50ef2045c087852b005e203481088a31f72212c11c8b4e807729fc0028007069a002c070808b019a006c022803b00a20222057c3611421022607082290206416a01dc8c9047e0e8401d841707f239ec044849d098a42f2045c005000e0d34005809f015e100c028c0050e3a21b451e838114c229d40a382d91b1e1642005ca7f000a0384003834d001610a4115809b04c632fc972877920e623245c48059090a122c9328b9b00a204c4442888908e1002e201800501c22aec21c88c9000e0d3404580cd0136048c1848a3d09623cd46658d8f15ee03545de800b0207042c05a40d58d5e0f947948b890aca3bac83780830569022e00280e1157610e41768007069a027c06e82590c06007c42c884b0116040c0b688f327ce035435791a5292e393453c40d58cc6038404f801f0c06022c1768259109623246b280dd0316525c8c8862f01aa416a0c5c663011623241768d6504b203740c580c10fce488429781d88317198c7b29437099214bc9a983d90c5d05b61768007069a096406e88c907ca42bc5c481db0fce1abc264856505da001c1a6852f09264ccc25680b50a7605b430c93e081c30bb4464878103aa4dcc1698b7b20fa3bbc07092ad1ada14da022c3b306c2103a002c005008a0616a2e800682ff0d4c527416f92da05620b4c41d06a610c20acc18514bd01160028045000e053e527835d142101160028045000e27e41af8a4e808b07a4022800510da001c1a68093067e055430d814e82ab0bb424493a6829f29dc53f8a4f14ea2f3ca5086d329e6298434e8d7b09c104de4fe835f14a903de2d28a5e808f27fc1af8a56808b001c0028045008e26ba036c7bb0f7a0a446cd8533055e4eb2023c0071366293a022c005008a001422282ed000e0d340238049274e42d40d68213091222dc247948b022207441e982cf035501266d88a76808f001453b8a7f1c56011c4158a7518065482023cd850fca28f431b8a72800b100c003806d01ee) (ReplayFast.packedGroup 6 0x29e436a8f150b3640aa00ac00500160dcc1e1843905de039c20689d5013e4acc00a82151b92135c0d8895d062a536482980a2802b00141bd93df1f6235444698a75087604041f6400b814e0012003c005078607ac570844d14fe0f9435788f30cc6164a002c007069a0014005801d05864c2c17688c7004200540d68213216a118c08883af07a609bc0e680ad180a4c240148dcf14f500a610990b50222445424781ad08c61e1c2b381750949008600e800b000e10741af840e803b001c005814f080600740058021002a001c1a681ad1d960b2400282ed118e42d423183af091e1c644698a7b094a1f248428c0514f1008600a8007069a055400ec00b03090056003800b029e002c003801502d202340038015001605a4002808f0051005600a801d0805005600a8021000900a60058f9e803b002c12440158016001461f81b90805002e0028007069a002c00a8e5d20c20074014892120520174062879320e6078415083008053001c0058015013600140688e5c803b00140058007002a397420c8045069a00744908bb70526148c4a6401d800e002c00a8123000a011461f809b0c72088466d8076802b002c0028c3f000e012c0058007007600740058005187e0b0402780290cb600543c98084805300740148489000a231c1768d65000e0d342518051240a4cd49674051809e0074244800b00a201561ce8055154d014600580050582013c00e8029157630fc310906103661224003834d14f6196c46a87c5075e1c6487f8389212a02a495d404f80160014160801d187e188483082ed000e0d342e2822b0892327c86b8d24803b002c0028c3f000e0074025c0e117be0b04027401d80160014003801d058200ea00ec01d0b0a0012009c08f0a46196a005c007001602e4201800500a2016c0098fb300c9004e009804b000a002c61f839b14f5016e0028c3f0c42012c5618013012610e432d8a7b0fbe1f8451e88d5077229ccabc81bf02e501462018013000a0144103801c80a3002c0028c3f147a1724063401d800a067461f40138096001404782270bb237bc201855d0009002e0028007069a0bb45ef800b25d2001400584ab05da0d4400e8bdf00de30fc0098542803b001400582ed06a212ac20c80b112422edc14981351b863892005c005000e2f7c03782ed06a20c740f48439187e024c02583631346002c1a485cb0a8629ec310865b1ee223543ef83b915ed002e176840b118e35943ce803e800b001c005814f00160014003834d00a24c2c07b82ed00b606b410990b51012123c088804707a644541378069003a2ccc252821913a606cc647930880d3001c00580512616016c1a681ad05da457407b8005084a1b9c73c8bed1a51016e003800b00a24c2c002834d00d207549ad9357027a10cc14a8095003a086402d9269032a17d426f4095800e002c028930b000a01a49ad9357027a10cc14a81d5026e0d3406d958f26121a3c0ca8cad018501a607b84f706be144a028c00b000e0d34028815900d202540d682c9025e1b943be904511762a34272409580a2001c0058169000a023684e90c50fb2234c0bf84b680d3001c005805102b212cc002909d1dce0d4c3408a2e80a3002c00280510312100c02dc007069a0bb4097800b01923e7a028c00b000a0a1c53f40118eba4d32005c011000e002c03340118016001c008803b9ec22842008c403002200a401582ed00160014003834d0076232412c8d6500a205ac034805b0107192c34285251bd501a6a1b92212075014601d80110052001453f801108720634a3687f5016900ee53f8011005200ec0288005010607ec2da80688107001453d406983ae192c1ca8b931b3900a61768da30052533201dc0110912001453f844b0d16368c016853b14f600ec51e829d1fca3e5c47f403b8016001401e856505ae00ea02ac39d269900ee002844b14fe001c1a690c907ca11ac1d788d30fc228f47478f3514e500460058005000e0d3402a803b0226011472e812300220bb44648069019a1abc03b8cdb0c6a020c9b383f9245a41bc044c0990c5901de5018361143501a6002805a8077015434e8005001610e4003803b251e3fac07080e71ec201a201dca7f0806001402d8055000a002c01d8007069a0bb412c80770f2a1e7c357808394f602dc0418635111901de01e816b0c0216bc03b40839a9a284453a87d914f2519c9aa81f11c4501de04c86c70c6a3ec446887c501690156005800700aa019e05789f880ab100c0038005147a002c04182ed069a12fc12c80d314fe016c0fa853310aa481c46983af02c10046022942b06c21352005c007002202e4008805500161a740f48439000a012c0b5806700ee100a033c04b0dca01943be84dd1a2606b482288bb00ce02342af84e52202085a03bc005147a29fc034ca7b1f2e3e1c7b88475016e298453a87d911a60ee412d93c9110100462018a7f00d2001c1a6805511920014005935b082e0bb49bb926503aa05c451e83e516f623cc478866314f63e5c008946680d301545bd8565063a07a421c800701260d8c4d08005147a29fc53d8f870c8a353a02ac00700aa01a40f48a7f14ee00140448a7b00ee3adc2f74089800a290c5238a21147620843114055801607a40028007069a0c74176803b035a01541f183b107be0fac28385ef0be20f941ed915d228a)))) (q (q (q (ReplayFast.packedGroup 6 0x293c53b867f0161026e00a80930c7e293c31e8a75144e42b433f894118d20fcc608897911e2055c714405d800a02e442c869d000a18d404f805c80ef016c00c886d00ee29fc04d80c70e3a29d463081468137005431f8a4f0c7a031453a871d215a31a4198814680ef006402d8859009e29fc34e8005015e02f4002405b80b601dc04d8a7e80ef016c00c800500ee29fc063d2b3002a03145278a7711a223541de82610cfe3b6453a40c5949e18f45088a7506d629da061c1eb0183027c325858b221e08ec39a40b991aa3ec41d781eb0172027e177809e816b001405a80bd91aa3ec41d781eb0096174c3578028816b4acc05a405b809e006402d8a7f002a2b2405d877f144e02fc05e88d10f8a0a5c9ef40bf94221dbc53a40bd8c6a005452783f30b76180434e8c1111e2198c40b86c70e5a05142208443119e0a9c45384d7015102ee00282ef017623547d883af03d6012c4d587350d5e194205dc2ef0c6a129c04fc1eb0096027a02dc005009e006403b8005256602d446a8fb1075e07ac02d80b98c9a1cd205ac69d000a02be31a805b00bb4f7c05488d280b7012c357838c809f0054002844500ba013c32d87c527be016c53f40a7802a029a027c01900ba216400a844514fe02bc0558ac9009e0c949f08a7914ea009e0138a26815f006402e885914fe00141bd8051003a3ec49f08a79077629d453081010daa166c5398c69235e3b2202eca7f003202bc02e40b1877a3b62057c0af002a024c55d8ba717ea0a3c4768b031b7e56fc31c81810b9242b463d40af800a02bc03bc77f1192037403b40af802a02aa02ec015088a006402e8ac901560c943bf88d3007629d45138a79004e1dbc50840278daa2344080800506f638c421d8f15004e255481589c7132a0fcc6088c1b0a7a33ac419822e81574acc55d802080bb00141b4805d0ea64acc06988c900ef1624037c421014101761b4800505de01dc028c00500ba012c3574021949e284453a8a7314ee46bc0dd8f271996014476c4019880600640108a7f00de026e00a808d965a293a045c3310b2101be002809b0b0d0086010801914fe022c19f81e910da00545278a75144e29dc33f90ad06a60a02010ca7f00420814010801900de005422281e9000a196c04687c500b70aec02d40a78c7219e4581406f80420054002809b00b629fa00cc40300de00641028005014e4f7c34e88d31f6202a653a82830515029e177825303d6012c2c5809f8d5e18c43238d9b16450066002806f06ea00643c5808b0c0216ec428956b0a1e12bc240858b013e38cc3e5819f043e06cc0538aa31ad22a12053d3df011601240458d510f16006430085bb0a1e125442884af0df62a6c9ea8724813f1e2c1ba80192ad655b4017808b03d6020c08a409b86ea1e046f4935701ba0cca037c1e9002a00840378a7f012b013c102808da7be00141bd88d3003a3ec41de83bb14ea289c53c835307e633ac36a914708764e02027c005004a012e0f5804a804b00140f582ef0d5e009439a89ab17820f945df843511e2076409e8817009d01be0108375011a29fc0378084811b0dd400282ef0ea6186c6f481d501ba4802042c00505de01de53a91a514f101be002805d0d5e01a60cf82fa80bb00140f585d3004a00a202dc61b1586293c53a8a6114e6228453b90ad1996394c8d791b51c36014695b870a8043008453f403b800a07ac025800503d60bbc357803b0e6a26ac5e08bbf086a076409e87b7009f1ee429a87b31ebe2372010c0210089012e121844d0dea443c3f78944808b005427e8a4e8043005426981e910da2aec15480208077001488785b7000a07ac3f78d9b1146377c0ec4029800a07ac5e083e5084223cc01f8663071d009600283af221e23549f087ef0c6a2b8a010ca4f14fe29d45398a770cde099c479903d087a0fdc1fa86a8802b001417783c306e600549ba89e907220c540158f65004230fc0a58b8f08260024762815f082211a2010c40306e6001417783c3002a0c541c89375005a0c4c0c389e91eca0094014802102d629fc11b802b000a0f0c17783131fca102457d933d102e34aa010c025005200141e182ef002a0e4421c809314fe112c010820b030229ca014c373000a0bbc1e18015062a27a47b293750d5e00a40b5864b03ce276c07790bb007d00a61b9800505de0f0c00a831513d23d949ba8529072200b4189818709421abc2498a7f0896264c942815f267a00fc23584c91c6e520a012c01506e600149ba82ef07860c544f48f6509421ffc0d18b9b0242005400283c305de0e440d1837326ea0c544f48f6509421ffc5cd802d0626061c35788c3119627a4357837305de0f0c18a839126ea00b418981871eca12842948493062e091c2674015800a00540058029004a100a014c373078630fc5c784131d8a4cc4208831b08d201ac0af8338804b005400580050052088c0128a7b142229fc53a803b03f1009600580050052088c34e80150872353453f8a75007629ec5138cdb0fb200944694029802a002c002843908960084073800506f6284453a8a6114e602dc53d87750fb2332c321902b11a500861b983c3081a11ac2088316802b100c002800b02960dcc1e18015003e2164a50802102d624a4827846d07ca02ec5d38a7e804310e4002837b003a049c003401d9f624f8453a8a610202) (ReplayFast.packedGroup 6 0x208c2d38d9080130bbc1b480310846231c1a280a115fe434c2ad87e70ba6003c0838008808b004402a81e90122029c0228091015d029e00c8015000a0bbc05380310846231c1c380a115fe156a053c06b01230014177801100aa029a008c01900222af202ac015003202c405e8ac9019a015446a8a110126289c53b85a70121033605880bd187e284453f80190193289c53b8f1d09c502f6058805f0f8a00141b48489017a031c01891e50b2a175c82940c780f629dc2ea8a7e817b001402f87430f8a007c00c801505de30fc32584530172180425185b521fe158c36286af0a52189c7b2842e8163017c3e28019000a0bbc1ba81ad05924dd476591df0e321284a4f8f6522265212057c019187e12fa008cb3305920042053cdc30721004600883d4813f19fc27c409184c2293c53d8a27142229dc1de87df064632ea02ac0151592007c34e8019012618f431f8a4f119e29ec50887e1056e25044bc811e808b234401cc019157a005431e863f149e29ec5138a75114229dc1a98aed1e2a1d1457b938107de33aa00fc0450cb6011402a8039003e005400c87c514f61f24046807f94f2029453f405580aa011203dc01914f5011661f8a7f0072011202fc019195500e602f80390c42001400f88c900de006400a841b00fe29fc55d836905de2e9c5fa83e5102e23b4916938f02e5017e01c85c90c42006400a8005083601fc53f82ef0cb6235427883af207100e600f80dd11920da400282ef007232fc35781a703b60c4c0c98397068500e6002801f119201bc00a80390032106c03f8a7f1422353402788d311a229ec0808a73002a19bc5dc8a4f133e0fdc1dd8e62809f1f1419381348073007c06e88c906d20064002935b26ae48540ea83e50846108453f803f11e623c4861881710361d4453c84c900d21f9a00fc0191576007c02786210072196c53d87df0fc228445398015149e29dc5138e6d09c500e601c804f00ab2aec00c865b00be13c2027c01f187e013c53f401f9576005400c841b000a01fc53f806b091201ec508805514e6024400f8a7b17ea21c48f6401f800a005400c841b00fe01ac244807b00aa29fc508801f0123005400c809e803f005400c8369000a106c03f806b0e8601ec048802b0942128c00f86030f263fc45d88f64813f293c53d8f1d1969024600c8015000a106c03f8a7f21920f94035807b0e861f1487f946d0d5e12241b4905311fe0d0471b87e680ff108c463847b139602844df407b8032001485a821309121d0c0d683af14f6234c3e287c90e3229e425080691ec901ae00c84be80bf00141bd86391b7e2fe407988d50cca172407a897304c218342a08940809f006400a8a7b14ee01dc5bc4039803200141778375072206b41649375075e3b2c8ef88d30f8a29ec38c87c9293e128453c91131ec90066201800505de00e402f8019011e0054027891d1ab239ac45b806b0b5601ea035c6010b761f1c628880d221e01ac0b382f10d9e0424423407b803223ac002804f123a13a46ac88b71cd6023c018801505de00e402f8c3f00f62844513942f14f229dc0de925116d6340439482e51fb201fc33d8cfa80f700141bd94a1144e293c53b8a790f8e20bc68086db16d61f1440682e511a2234c078863d07760d1a027c0050032023c0188015187e23ac55d862100f500e6201801911d6001401c84e91cd6023c0188c3f009e021695993df1aa2234431e863f116a284453a8a2714ee29e4a3b914710c20b945ec84772171013e00c808f000a00e473583750122186c04240398806161400c4029919602ba00cc40314fe013c00282ef0032017c00a80290ea616ac08b803901922ec404680b10b161abc5cd809f0bf60f4201cc019000a0bbc02f804f005216ac3728753022e005401c87c50ffe029c0584029800a006400a8029017a031c04680c98ef21b9417783690e86232422c87ff00de16ca063c019017a1b943bc93890052013c00282ef00be005401c87c50ffe029e3a180a711a102f6014804f0b0d00a6027800505de006402f801500521b943bc938901623b3c5cd8039034e162c357949f013e0f4440885f881631fac40683cd01be01ac17888468053013c0028019005202e446580af016102e60028743056602c653b809b94c224dca178ae88053006400a80050052232c04d80af80961abc80b409b8fa650fca3283f30bbd00a6027800505de006402f801f002a0da4244874300561ffc3018ff10d82012c0f585d3128a026c35783970051026e177804b03d6366c3578f65074e18c4188848280db1fac373806c80ef3fbc527405f86ea06b476593a6809f013c53f405b8fd61b9c80282991705013e02d8019002a0014027808c80b7016c53f405d8b16027a02dc0050032016c2dd86010592013c3c28005002a2b2400c82ef149e289c1f98c1111e2198c40b872d101a229c1538265087e0ebc19b405b94fe0064002801500b6013c3c6405b888a0b24177805b0fd61b9c02581eb013a01b43578f651c1a4ae202dc445009e1e1416482ef00b622f437486eb0d2e0be4248805f24fa48ec88794dd0a62050a02dc78518a24e24887802f01be01ac178927c809f122462887428033100c53f80150032016c42c80771592013c34e800500ba026c46a88d11f620ebc3e28261015e1bb4420854524b62f02057ca75002a)) (q (ReplayFast.packedGroup 6 0x1f144688635004e191c53f844b0021009e1e186af048611346e486291c3e03ba012c005078600244648365192100760f4801d004a0a0c01c4025800600740129452803b002c004800f0006114c0138043195603fc00e88d321360eec04f8a7e80870014007804300060024a68800b08a6009c357804511a218d4075804b8cc6293c53f8a2709d627e2022c0031955010e37682ef033e073ca03402780120014177836711924d5c9ad82df20de10849328e35004e514c1d782ff0635009e0ea800505de2324004836726ae4d6c210926502e2485401f906f0dda056c2fa936525b6181c7c6857d240e076430f865a80231bb4002800905de33a448482570a5a198c41c89bf1caa23cc70b8d36800f095c3188bbf1b361922001c00700224f7c4698fb10202000c31e8a4f077629fc53c833118d1000e004801127be53444698fb1020200141bd8a7914fe29d400191470daa38c40cc8197087640ac63489c11af6321c8218bab20661e82012cfb103d2000e08093df14f229fc53a91470daa097c21d8c692702270400181790a3500760048a5f13ea0ca4511401190da003c38e80090f2e53440c88005000e012c53f80510049001e002837b0872001c9ef8fb111a60404005801d0c7a29d453c80111421007600393df11a63ec400e869d01510076003800b0012003c9ef88d3087200141bd801d14f229fc53a83091cba009a003c009001e5344436871d000a1e5c3768841295a001c0c8805c800f10e4022800680432b8413680ee802b03943bf92ad1a324a6c26282f880230664815400f8022003c0028015004200c40404021802a004461f800f0012007c1618cab11a2234c6df863d0c7e293c53d89f914ea29dc50883bb0e8a35146a3846515ee254422384db15a6259c2ff81490085007e002800905de0f0c5c784131e9608546e490ce802b004461f800f000a023c01885c901090046007800506f6013c9ef8d51003e0044a2988d102023c5437d843b15ee40ac63489c100420e54a929461002a14f41fb83f51696093c5564021943e2aac55a839f1561007e02793df001e008400f843900be234200fc01f0041005600a83311549007e0278d5127be00141bd88d31f6218f431f801e804329fc037800f0046008405a80ba8043003c010406f801e013c21c8069800a0dec53f824114ed008e00494d0800317dc6ed85c9000a0dec5d3908f0cf237945d583f500e6439c0008125130e1474011863d053d013e25f8797001e0024a68804f0b9229fc03489f914ea29dc5088439207a017c778406980125344002837b13f229fc53a88a114ee53cc8da83290421013e00281eb018201a40278a7e80d3001402586af03d6002400783c30b264d2c570866307ca23cc5138a1f1556281c0de835480bf031453f404f801e02aa022c0091c32049a00ac67f1db1003e0078015187e35440f48039a7be3ec400c8a74802b003c0478c3f03d229ec6558a7511420cec66d8aed0c7e0052007c4bf001607a4436800913f2293c53f8a75001e29da00fd02b1e2a095454d8aa3153a4f54a2640198c7e18f437e80159e2a05ea008ca9f15362a8c13f8a9c801f0d7c13340098806006400282ef001e00243a980110dca555486540118012006450640098022007c34e80150126001417780390012172403d8a4f144e0d4c468833b0c7e234c1d783bb12822bdc4bc804f14ea0e44508915f056e351c2b680451f8d013e00880150072293c0048a2706a6234431f807b0676234c1dd894112f225445b9898115ee31a42e4801f0d3a024c015915f056e351c2b68d91008b0fbc2f9844302ae047433d85e48057234c1dd83531bee22d48078ff50e7e472a004c011002a0064002800914fe001400788c900de03740088019008a1d0c015867911de519c7f2804e808b004403d80150cf229d4022814f00ab07e45084045801e2ebc9ad4039801e1f1403d87c900aa00e403f805e8073015403d87c5001e0054475803909ba2b240224039802219e401c805500f61f64ade4055800a003c464806f01ba01ec3e487c500be1d0c53c804fa1664d945924039802a293a008c01100720c8403d40398022007c34e801500f600e446888d30202293c508832d07763c4a01cc07b002a004401c8ac9187e01163f087df149e29fc51383f31c1e2ea46bd840715f100e6002800f003e0bbc1b480dd119201bc01c8cbf0e861abc0d391c303b6495c18980a30732020a01cc005001e23240378019009e01ec008801f0d3a00545278a1114ea234446990ad065a0a22008c019001e00141778375025e283403d80390022003c00282ef06ea04bc0f4801f187e1a7400a8a4f14ea29fc513807706a6234467588d3215a23c46bd82891052152446b4039801e00141778375025e017a008c00f000a0bbc1ba812f003e30fc00c935b07ca107c210804f11a218d400884ef14fd0046034854e801f007c34e8015003200140088055008a003c03d8a4f142229dc0638009144e138c2d38823088d003e0228019187e003c50880c914fd003e0028c3f001e007c3a182b3007201ae53b8a7f04fe29e201cc01f000a003c3a1864b0566005400c8c3f08a6004455a80b9072a23bc30085b51f59003e022801100aa007c34e801500320014057807b00d6002446880390c7a18fc52782b7019e29dc53a8a271102) (ReplayFast.packedGroup 6 0x30fc21c802914f60cec002801900120dec70c865b0c42235495780f901fa27e451389bd012d00a6002800108263b145c783c300060024177808f123e3d2c178831924b235d423c8913007a0b2c8498c9f0d6e0134406950a80030004201401d801200a2000c003001200141778001069a00740978e5d004a0b0a00ec001069a000c004800701ee011c161930b003a0114229802d000642d41d782130012001417786e713a6109430385570c210116001834d000a0bbc00482c3035a457498593a7180639e49e89308803b0024003930b0586084c00290b5079a44547a5834d035a02cc8888047001e0074016d309005a09fc1af8a02803b366c80b861d0c61003e85a83cd101a300c00e4007801200146d580191cb900060078001000e293c84d8a7f008729e419880398b221f548554025800a0f0c00488c906ca27546a18c37091a2e82007c00114fe0064013400194fe003c0008007004a00e453c8a7b00ee384201cc00f0002001c001802508a6001417786e50012232465f86af034e076c7ef8193047a15bc3bd86070072162c04c86c50d9233743d48dea80730004003800f28da009600180050ef20054527800929a227e45138077137a218c60d91871166205c0d98f94802b1de437282ef197e1abc0d381db176232945ad80151b5a0f346bb83a6801f29fc00080250872001c0078a7b000a0deca338a2714f245dc5d48d7d1b9e31742b98101134e0efa007c00100060024007802984f6032a007c001004a289c53980030ef21b9400494d10cde31ac5dc89f9137a32dc6c0850103662eca003ca7f00060004002800f000e00a453d8f670ef2300c4208033025a3d3c02d81e30e9500a6527909b005100ce40488c90dca1de442080331e9e078c3a340299ede027a003c00929a2001401c8043000e0de461b80290d5e0114159858b221e00bc06f804a808b29ec5278e0f1ede29cc80891af223e054432b400780860bbc0d684dd03421fd47f286af221e037ca7390171356001a021ccbf0d5e076c9c540398dca1de460187eb018611142cf400f800200940078027801227e41948a26801f0014001802712121f143fa8fe511a2003c06f86350755004617780650dca3d9c3bc87eb108204b47a789090f761d2c6678acf0bc500060018009000a0bbc008800100720114a30952507ca010c46583c30cf22b8406f842b0d5e0d6c17c404580720044002837b1556521c5588ab50fba23444698af5289a382c8bb924a8087396ca00827f200100e600080110006002400282ef00862aac5038a37156a232c60285f700f2171c01c90df0bce42dc6ed88b105c60b9425e8fd915ae20940c1404380020044001800505de232c6028039008619e46f94043800a000c00082ef1196301401c80111b56010a01cc2ef0d5e4e2c12181e5039600e46d5910f09e9010e53d8a77144e3c749798b7922fa101400f8d0680731b9c3fa8944803f2844513800913f251dc8ff89ad0e561b7449e80710655003e88782ef00850006008803914fe000c00780050f2e004400482ef14f629dc4fc8a4f29a22de400f800107ca29cc159910f00872f041d280df1f55003e0028dab001d00e60358a7a805b295c52c827f14b500ae004800505de05241f8807508820ebc0308ce6803b15c42b38c4707a10046008800300120014177801d14ee29fc527940b285e29e4011809b179e323c64b8f050d8235ec5fa91f70f0a15c40d984af0b76250c00d8a110a12271c755849f18ea010411286eb1b5100a601681af2221008e0e48a7e803f2f3c8f08153235e097200ec01100061b9c3f58c030012001453b8a7f13f2293ca688bcf1e0a0074061844514e631b4036401d800a0dec5fa8ba7211e172433c881700e63cdc0924019800a0f0c0048abf1a85004600180051b5610e40348003004600146d5837b14ee29fc0088a73046617ac0434011887200141bd83c7096200a2007c00519d20f0c0048e9d06ca10349a590d720de0d02001c403001200140078003187e004400c93df0062196c34e820711a62344080863d149e27e453a8a7b14f2289c1dd8591003a0adc28a83fa803b00649ef800f0022000c0028c3f0cb6081c469803111a2293c1dd8a75208e260c53c8a7b195a289c1418df70336015c0bc82c680330044004800f000630fc475871d0f2e007c6558a4f13f229d453d80b711a60ef41dd835f067618e457b89df003228446a3876b0ada20fc2b584468033234c1de8c3f06760eec4a8898115ee262463483af000a07a42e4833d0056289a008c003187e003c004800505de023c7358b3727be00c4468863905ce2a4c8d286d506f207a400c40038012000c00e80390012003c0088fb10006514c1d7801d000a010c03180050022000c53f8a7514f20b6c53d4043800a18d400488c9004a114c02188bd0d5e076c027805120de18943d489c3008a1b24adc85811c25014617785be809f29fc53c85dd14222e7c6508a7a80970bbc4d58088808b114c0c740438c6a29fc53c8a7b027629d2008c01d00060024008803980ce29fc53a805514f5004600e8009001e000c00282ef002200e41bc804511a623441d780430d5e43ac18a40438c6a0024a68804b000a0024316825704023d2c8598d9b25220f2201cc005001e32ac46983af04590046002801d001e000c1e18ce91212))) (q (q (ReplayFast.packedGroup 5 0x132c2bd4013800a06b400184dd1a26157ca5582ef025e00043a981a11f81003e0058a0d0001002e00180010ea6002400282ef00161b9408b81ad09ba300c5ad87ff079a52ac7a5800f006a4602007c005001636ac0018809180607a400b400b800600140058c3f1cd6004a005c00b001e00649ef8fb111a6293c31f83bb14fe022c53c4019801e080c3cb886d00061c7400494d10605003e0008205001e002c00181e90552005e004930b00061c744fc8a4f14fe29e403b8a271d7e35ec4318487177a00dc171898c801f002c0f4800300021d4c002820301862c5c04a84450075001e17789ab17822efc3164003880600040d28001158e0014003808f000600246d581ad00021d4c177800f002e0c647a589ab1782109ca24925f109e16c400c88d10f8a144445382cf2301006661f86350c42262c4a5400780022b1c00080070349003600087530012001437382990fd6314404e90050e2a0b54887802f034e01f40068daf007e2f042108378801f000406b8a76800f000c0038c030b4629fa003c003001e001a00bc0010ea600141e583cd0c15003e0008753001200141828213117a1ba47a5800e800f000c6018023000600040028dab0349000e024800188060004001800505de001cadd8009187e007c01880190bae005c28183af19ce018c7a5884709b9005e0028001000e30fc00180171cd6196a00fc0010006001417780072b7630fc00485d70032007c2119449014a15dc3fa8053221e339a00fc853011e0bbc7e485508033001c0008005000600246d58207004a3974016400788060024a688005000230fc00c801f000e00c40048503075e000c1778ce71e961cd4112930b13f2293c5138a7b14f250bc84d83bb00561f24071401f800e00240028001003200c49858c3f00060bbca68801f19ce3d2c5e08a7713f2293c5138a79289220bc84d802b0aca353c01c401f80120004003800500060ebc88783cd003e24746ac85b9116e31443038ce31f89007e65480008033001c0028001187e000c00482ef011e0064985801f19ce3d2c5e083e528921594a688a7713f2293c5138a7b090e426c015833b249e070c57c401f800e0004047800900324c2c00186e7187e00141d7910f11aa234c29d87f514ee27e45278a2714f618fc3f0895101f6007c0d68b9d0e323f9c530949f094200ac0ae9113008100660038001187e000c00480050b2a175c00c87f5221e42d430b8e2d1f8500662ca88c70846023c37382ef0e4e02b4829855b06962bfc15f8058800f001c0018005003200a46d58080800f000c00380051b5600042098ec5005210441e18ce9005a248457e402d8002) (ReplayFast.packedGroup 3 0x43a9800b0006045c3728c51005e0024003801b000a007406f860500410036007800b000e000c00280110019003e00087530016000c08b886d000e1c74002802500660054018800f01d2004c46887c517361d3408c82f4802718fc0218a4e801f002c001800500021d4c08b86e505de31442c4910f005e1084594400b800e02fc00040078006002400282ef0016001c00781ad09ba344cadd855f090a443c00994aa800f000c00087530012001400786e51b5620240d684dd1a261f142af910f2956234431a8f4b002e2d642428007011a29fa00bc00f000a06b400184dd1a26157ca5580090016443c24f80138026)) (q (ReplayFast.packedGroup 1 0x1c86580008007000c00380ed0001000e001800500122cdc0084009801a002c00186e518a20014887800f000e00240314011801e00440138a7e8023) (ReplayFast.packedGroup 0 0x4030006)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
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
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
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
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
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
  intro h42 h43 h58 h59 h60 h61 h64 h90 h106 h107 h122 h125 h188
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u26 := (R u90 Z1269 90)
  have u57 := Z2912
  have u121 := Z2913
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
  have u2 := (R (R Z3917 u42 42) u106 106)
  have u66 := (R (R Z3918 u42 42) u106 106)
  have u3 := (R (R Z3957 u42 42) u106 106)
  have u67 := (R (R Z3958 u42 42) u106 106)
  have u8 := (R (R Z3993 u42 42) u106 106)
  have u72 := (R (R Z3994 u42 42) u106 106)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2437587 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z2792,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z982,Z4027,Z982,Z982⟩,Z1550,Z2267⟩,⟨⟨(R Z495 u3 3),(R (R Z2885 u64 64) u184 184),(R Z495 u3 3),(R Z495 u3 3)⟩,⟨(R u7 Z1118 7),Z4132,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u65 Z1670 65),(R u43 Z2399 43)⟩,⟨⟨(R u6 Z653 6),Z3246,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u90 Z1297 90),Z1844,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u1 Z808 1),Z3491,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1433,(R u71 Z1994 71),Z2680⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2811,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1002,Z4063,Z1002,Z1002⟩,Z1572,Z2311⟩,⟨⟨Z555,Z2904,Z555,Z555⟩,⟨(R u71 Z1155 71),Z4151,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1725,Z2439⟩,⟨⟨(R u7 Z695 7),Z3300,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1334,(R Z1878 u5 5),Z2610⟩,⟨⟨Z875,Z3581,Z875,Z875⟩,Z1466,Z2028,(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨Z368,Z2833,Z368,Z368⟩,⟨Z1045,Z4083,Z1045,Z1045⟩,(R (R Z1610 u64 64) u160 160),Z2343⟩,⟨⟨Z577,(R u121 Z2944 121),Z577,Z577⟩,Z1190,(R Z1769 u3 3),Z2480⟩,⟨⟨(R u71 Z732 71),Z3327,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1369,(R u6 Z1915 6),Z2638⟩,⟨⟨Z913,Z3661,Z913,Z913⟩,(R Z1506 u26 26),(R Z2061 u72 72),(R Z2751 u125 125)⟩⟩,⟨⟨⟨Z421,Z2853,Z421,Z421⟩,⟨(R u6 Z1077 6),(R (R Z4102 u42 42) u106 106),(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1629,(R Z2381 u106 106)⟩,⟨⟨Z618,(R (R Z3205 u122 122) u125 125),Z618,Z618⟩,(R u57 Z1229 57),(R Z1823 u164 164),(R u57 Z2505 57)⟩,⟨⟨Z772,Z3388,Z772,Z772⟩,(R u60 Z1395 60),(R u70 Z1951 70),Z2654⟩,⟨⟨(R Z947 u67 67),Z3821,(R Z947 u67 67),(R Z947 u67 67)⟩,(R u90 Z1526 90),(R u43 Z2188 43),Z2768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2797,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z987,Z4033,Z987,Z987⟩,Z1558,Z2276⟩,⟨⟨Z512,Z2889,Z512,Z512⟩,⟨(R u7 Z1126 7),Z4136,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u65 Z1679 65),Z2412⟩,⟨⟨(R u70 Z668 70),Z3256,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u90 Z1303 90),Z1848,Z2574⟩,⟨⟨(R u65 Z830 65),Z3500,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1449 u157 157),(R u71 Z2002 71),Z2689⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2815,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1013,Z4068,Z1013,Z1013⟩,Z1578,Z2320⟩,⟨⟨Z560,Z2909,Z560,Z560⟩,⟨Z1165,Z4156,Z1165,Z1165⟩,(R (R Z1743 u66 66) u106 106),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u7 Z704 7),Z3310,(R u7 Z704 7),(R u7 Z704 7)⟩,(R (R Z1345 u59 59) u155 155),Z1883,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u90 Z882 90),Z3599,(R u90 Z882 90),(R u90 Z882 90)⟩,(R Z1478 u125 125),Z2038,(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z2837,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1054 u69 69),Z4088,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1615,(R Z2354 u42 42)⟩,⟨⟨Z586,(R u121 Z3040 121),Z586,Z586⟩,Z1196,Z1784,Z2484⟩,⟨⟨Z745,Z3353,Z745,Z745⟩,Z1373,(R u6 Z1923 6),Z2642⟩,⟨⟨(R Z924 u3 3),Z3689,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1511,(R u57 (R u43 Z2076 43) 57),Z2755⟩⟩,⟨⟨⟨(R u90 Z453 90),Z2857,(R u90 Z453 90),(R u90 Z453 90)⟩,⟨(R u70 Z1091 70),Z4108,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1634,Z2385⟩,⟨⟨(R Z627 u69 69),(R (R Z3209 u122 122) u125 125),(R Z627 u69 69),(R Z627 u69 69)⟩,(R u57 Z1235 57),Z1827,(R u121 Z2522 121)⟩,⟨⟨Z781,Z3417,Z781,Z781⟩,(R u90 Z1404 90),(R u7 Z1965 7),(R u60 Z2658 60)⟩,⟨⟨Z951,Z3854,Z951,Z951⟩,Z1536,(R (R (R u43 Z2195 43) u59 59) u171 171),Z2778⟩⟩⟩,⟨⟨⟨⟨Z161,Z2803,Z161,Z161⟩,⟨Z993,(R (R Z4037 u42 42) u106 106),Z993,Z993⟩,Z1563,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z2896,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,⟨(R u71 Z1139 71),Z4141,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u65 Z1685 65),Z2424⟩,⟨⟨(R u70 Z676 70),(R Z3260 u125 125),(R u70 Z676 70),(R u70 Z676 70)⟩,(R u90 Z1312 90),Z1852,Z2586⟩,⟨⟨(R u65 Z837 65),Z3519,(R u65 Z837 65),(R u65 Z837 65)⟩,(R (R Z1453 u61 61) u157 157),Z2011,(R Z2697 u124 124)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2820,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1027 u5 5),Z4072,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1583,(R Z2327 u125 125)⟩,⟨⟨Z567,(R u57 Z2927 57),Z567,Z567⟩,⟨Z1174,Z4161,Z1174,Z1174⟩,(R u43 Z1748 43),Z2465⟩,⟨⟨(R u71 Z717 71),(R Z3315 u124 124),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1353,Z1890,Z2626⟩,⟨⟨(R Z894 u66 66),Z3613,(R Z894 u66 66),(R Z894 u66 66)⟩,Z1483,Z2043,Z2733⟩⟩,⟨⟨⟨(R u65 Z402 65),Z2841,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u6 Z1060 6),Z4093,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1619,Z2363⟩,⟨⟨(R Z601 u5 5),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1204,(R (R Z1798 u67 67) u107 107),Z2488⟩,⟨⟨Z755,Z3375,Z755,Z755⟩,Z1381,(R u70 Z1938 70),Z2646⟩,⟨⟨Z929,Z3746,Z929,Z929⟩,Z1516,(R u57 Z2083 57),Z2759⟩⟩,⟨⟨⟨Z477,Z2862,Z477,Z477⟩,⟨(R u70 Z1099 70),(R (R Z4114 u42 42) u106 106),(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1638,(R u43 Z2389 43)⟩,⟨⟨Z633,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z633,Z633⟩,(R u121 (R u90 Z1251 90) 121),Z1832,(R u121 Z2529 121)⟩,⟨⟨(R Z789 u72 72),Z3443,(R Z789 u72 72),(R Z789 u72 72)⟩,(R u90 Z1412 90),(R u7 Z1973 7),(R u60 Z2664 60)⟩,⟨⟨Z962,Z4017,Z962,Z962⟩,Z1540,(R u43 Z2230 43),Z2783⟩⟩⟩,⟨⟨⟨⟨Z187,Z2807,Z187,Z187⟩,⟨Z998,Z4043,Z998,Z998⟩,Z1567,Z2304⟩,⟨⟨(R Z551 u140 140),Z2900,(R Z551 u140 140),(R Z551 u140 140)⟩,⟨(R u71 Z1148 71),Z4146,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1705,(R Z2433 u107 107)⟩,⟨⟨Z686,Z3293,Z686,Z686⟩,(R (R u90 Z1320 90) u122 122),Z1869,(R Z2592 u122 122)⟩,⟨⟨Z858,Z3546,Z858,Z858⟩,Z1457,Z2019,Z2703⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2829,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1037,Z4077,Z1037,Z1037⟩,Z1587,Z2332⟩,⟨⟨Z572,(R u121 Z2937 121),Z572,Z572⟩,(R Z1184 u8 8),(R u43 Z1754 43),Z2471⟩,⟨⟨(R u71 Z726 71),Z3319,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1360,(R Z1901 u69 69),Z2630⟩,⟨⟨Z903,Z3639,Z903,Z903⟩,Z1491,Z2051,Z2745⟩⟩,⟨⟨⟨(R u65 Z409 65),Z2846,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1069 6),Z4097,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1623,(R Z2376 u106 106)⟩,⟨⟨Z610,Z3198,Z610,Z610⟩,(R Z1213 u72 72),Z1806,(R u57 Z2497 57)⟩,⟨⟨(R Z763 u8 8),Z3382,(R Z763 u8 8),(R Z763 u8 8)⟩,(R u60 Z1385 60),(R u70 Z1946 70),Z2650⟩,⟨⟨Z937,Z3816,Z937,Z937⟩,(R u90 Z1520 90),(R u43 Z2175 43),Z2764⟩⟩,⟨⟨⟨(R u43 Z484 43),(R (R Z2880 u64 64) u184 184),(R u43 Z484 43),(R u43 Z484 43)⟩,⟨Z1105,(R (R Z4118 u42 42) u106 106),Z1105,Z1105⟩,(R u1 Z1647 1),(R u43 Z2394 43)⟩,⟨⟨(R u6 Z647 6),Z3242,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u121 Z1258 121),Z1837,Z2541⟩,⟨⟨(R u1 Z798 1),Z3472,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1426 u124 124),(R u7 Z1978 7),Z2674⟩,⟨⟨(R Z977 u148 148),(R (R Z4021 u42 42) u106 106),(R Z977 u148 148),(R Z977 u148 148)⟩,Z1545,(R u60 Z2240 60),Z2787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2793,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z983,Z4028,Z983,Z983⟩,Z1552,(R (R (R Z2270 u106 106) u107 107) u124 124)⟩,⟨⟨Z501,Z2886,Z501,Z501⟩,⟨(R u7 Z1120 7),Z4133,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u65 Z1673 65),(R u43 Z2401 43)⟩,⟨⟨(R u70 Z661 70),Z3247,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u90 Z1298 90),Z1845,Z2568⟩,⟨⟨(R u65 Z821 65),Z3495,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1434,(R u71 Z1997 71),Z2683⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2812,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1003,Z4064,Z1003,Z1003⟩,Z1573,Z2313⟩,⟨⟨Z556,Z2906,Z556,Z556⟩,⟨(R u71 Z1156 71),Z4152,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1731,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u7 Z697 7),Z3304,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1336,Z1879,Z2613⟩,⟨⟨(R u90 Z876 90),Z3582,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1468,(R Z2033 u8 8),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2834,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1048,Z4084,Z1048,Z1048⟩,(R (R Z1612 u64 64) u160 160),Z2345⟩,⟨⟨Z578,(R (R (R u121 Z2945 121) u122 122) u125 125),Z578,Z578⟩,Z1191,Z1773,Z2481⟩,⟨⟨Z735,Z3328,Z735,Z735⟩,Z1370,(R u6 Z1918 6),Z2639⟩,⟨⟨Z916,Z3663,Z916,Z916⟩,(R u90 Z1508 90),(R Z2062 u72 72),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R (R (R Z446 u2 2) u26 26) u42 42),Z2854,(R (R (R Z446 u2 2) u26 26) u42 42),(R (R (R Z446 u2 2) u26 26) u42 42)⟩,⟨(R Z1079 u150 150),Z4105,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1631,Z2382⟩,⟨⟨Z619,(R (R Z3206 u122 122) u125 125),Z619,Z619⟩,(R u57 Z1231 57),(R Z1824 u164 164),(R u57 Z2506 57)⟩,⟨⟨Z775,Z3390,Z775,Z775⟩,(R Z1396 u26 26),Z1952,(R u60 Z2655 60)⟩,⟨⟨(R Z948 u67 67),Z3823,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1531,(R (R (R u43 Z2191 43) u59 59) u171 171),Z2770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2800,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z989,Z4034,Z989,Z989⟩,Z1560,Z2281⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z2890,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,⟨(R u7 Z1127 7),Z4138,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u65 Z1681 65),Z2416⟩,⟨⟨(R u70 Z670 70),Z3257,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u90 Z1306 90),Z1849,Z2579⟩,⟨⟨(R u65 Z832 65),Z3501,(R u65 Z832 65),(R u65 Z832 65)⟩,(R (R Z1450 u61 61) u157 157),(R u71 Z2003 71),Z2692⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2817,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1019,Z4069,Z1019,Z1019⟩,Z1579,(R Z2323 u125 125)⟩,⟨⟨Z564,Z2910,Z564,Z564⟩,⟨Z1168,Z4157,Z1168,Z1168⟩,(R (R Z1744 u66 66) u106 106),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u7 Z706 7),(R Z3311 u124 124),(R u7 Z706 7),(R u7 Z706 7)⟩,(R (R Z1346 u59 59) u155 155),Z1884,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z884,Z3602,Z884,Z884⟩,(R Z1479 u125 125),Z2039,Z2729⟩⟩,⟨⟨⟨(R Z391 u137 137),Z2838,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R Z1055 u69 69),Z4089,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1616,Z2357⟩,⟨⟨Z590,(R (R Z3050 u107 107) u124 124),Z590,Z590⟩,Z1198,(R (R Z1794 u67 67) u107 107),Z2485⟩,⟨⟨Z746,Z3359,Z746,Z746⟩,Z1374,(R u6 Z1925 6),Z2643⟩,⟨⟨Z925,Z3690,Z925,Z925⟩,(R u90 Z1512 90),(R u57 (R u43 Z2078 43) 57),Z2756⟩⟩,⟨⟨⟨(R u90 Z459 90),Z2858,(R u90 Z459 90),(R u90 Z459 90)⟩,⟨(R u70 Z1093 70),Z4109,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1635,Z2386⟩,⟨⟨(R Z628 u69 69),Z3211,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1237 u26 26),Z1828,(R u121 Z2523 121)⟩,⟨⟨Z784,Z3425,Z784,Z784⟩,Z1406,(R u7 Z1967 7),Z2660⟩,⟨⟨Z952,Z3866,Z952,Z952⟩,Z1537,Z2223,Z2780⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2804,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z995,Z4040,Z995,Z995⟩,Z1564,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z527,Z2897,Z527,Z527⟩,⟨(R u71 Z1142 71),Z4142,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1687,(R Z2429 u107 107)⟩,⟨⟨(R u70 Z677 70),(R Z3261 u125 125),(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R u90 Z1317 90) u122 122),Z1860,(R Z2588 u122 122)⟩,⟨⟨Z840,Z3522,Z840,Z840⟩,(R (R Z1454 u61 61) u157 157),Z2013,(R Z2698 u124 124)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2821,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1032,Z4073,Z1032,Z1032⟩,Z1584,(R Z2328 u125 125)⟩,⟨⟨Z568,(R u57 Z2928 57),Z568,Z568⟩,⟨Z1176,Z4163,Z1176,Z1176⟩,Z1749,Z2467⟩,⟨⟨(R u71 Z720 71),(R Z3316 u124 124),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1354,Z1892,Z2627⟩,⟨⟨Z898,Z3632,Z898,Z898⟩,Z1484,Z2045,Z2736⟩⟩,⟨⟨⟨(R u65 Z403 65),Z2843,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1063 6),Z4094,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1620,Z2365⟩,⟨⟨(R Z602 u5 5),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1207,Z1799,(R u57 Z2490 57)⟩,⟨⟨Z758,Z3376,Z758,Z758⟩,(R u60 Z1382 60),(R u70 Z1940 70),Z2647⟩,⟨⟨Z931,Z3749,Z931,Z931⟩,Z1517,(R u121 Z2107 121),Z2760⟩⟩,⟨⟨⟨(R u43 Z478 43),Z2863,(R u43 Z478 43),(R u43 Z478 43)⟩,⟨(R u70 Z1100 70),(R (R Z4115 u42 42) u106 106),(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1639,Z2390⟩,⟨⟨(R u6 Z635 6),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u6 Z635 6),(R u6 Z635 6)⟩,(R u121 (R u90 Z1252 90) 121),Z1833,(R u121 Z2531 121)⟩,⟨⟨(R Z790 u72 72),Z3446,(R Z790 u72 72),(R Z790 u72 72)⟩,(R u90 Z1413 90),(R u7 Z1974 7),(R u60 Z2665 60)⟩,⟨⟨(R Z973 u148 148),Z4018,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1541,(R u60 (R u43 Z2231 43) 60),Z2784⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2808,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨Z999,Z4044,Z999,Z999⟩,Z1569,Z2306⟩,⟨⟨(R Z552 u140 140),Z2901,(R Z552 u140 140),(R Z552 u140 140)⟩,⟨(R u71 Z1150 71),Z4147,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R (R Z1715 u2 2) u42 42),(R Z2434 u107 107)⟩,⟨⟨(R u7 Z688 7),Z3294,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R u90 Z1321 90) u122 122),(R Z1874 u5 5),(R Z2593 u122 122)⟩,⟨⟨(R (R Z866 u2 2) u26 26),Z3547,(R (R Z866 u2 2) u26 26),(R (R Z866 u2 2) u26 26)⟩,Z1460,Z2022,Z2704⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2830,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1039,Z4078,Z1039,Z1039⟩,Z1589,Z2333⟩,⟨⟨Z574,(R u121 Z2938 121),Z574,Z574⟩,(R Z1186 u8 8),(R u43 Z1757 43),Z2475⟩,⟨⟨(R u71 Z727 71),Z3320,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1365,Z1905,Z2632⟩,⟨⟨Z905,Z3641,Z905,Z905⟩,Z1496,Z2054,(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u65 Z411 65),Z2847,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1071 6),Z4098,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1626,(R Z2377 u106 106)⟩,⟨⟨Z612,Z3199,Z612,Z612⟩,(R Z1214 u72 72),Z1812,(R u57 Z2499 57)⟩,⟨⟨Z768,Z3384,Z768,Z768⟩,Z1392,(R u70 Z1947 70),Z2651⟩,⟨⟨Z939,Z3817,Z939,Z939⟩,Z1522,(R u43 Z2181 43),Z2765⟩⟩,⟨⟨⟨(R u43 Z487 43),(R (R Z2881 u64 64) u184 184),(R u43 Z487 43),(R u43 Z487 43)⟩,⟨Z1110,(R (R Z4119 u42 42) u106 106),Z1110,Z1110⟩,(R u1 Z1649 1),(R u43 Z2395 43)⟩,⟨⟨(R u6 Z648 6),Z3243,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u121 Z1260 121),Z1839,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u1 Z800 1),Z3473,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1428,(R u71 Z1988 71),Z2676⟩,⟨⟨Z978,Z4024,Z978,Z978⟩,Z1546,Z2241,Z2788⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2794,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z984,Z4030,Z984,Z984⟩,Z1553,(R (R (R Z2272 u106 106) u107 107) u124 124)⟩,⟨⟨Z503,Z2887,Z503,Z503⟩,⟨(R u7 Z1122 7),Z4134,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u65 Z1675 65),Z2410⟩,⟨⟨(R u70 Z664 70),Z3254,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u90 Z1300 90),Z1846,Z2570⟩,⟨⟨(R u65 Z824 65),Z3496,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1439,(R u71 Z1999 71),Z2685⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2813,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1004,Z4065,Z1004,Z1004⟩,Z1575,Z2315⟩,⟨⟨Z557,Z2907,Z557,Z557⟩,⟨Z1158,Z4153,Z1158,Z1158⟩,(R (R Z1741 u66 66) u106 106),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u7 Z700 7),Z3305,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1339,Z1880,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z878,Z3586,Z878,Z878⟩,(R Z1476 u125 125),(R Z2034 u8 8),(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2835,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1051 u69 69),Z4085,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1613 u64 64) u160 160),(R Z2351 u42 42)⟩,⟨⟨Z579,(R u121 Z3036 121),Z579,Z579⟩,Z1193,Z1775,Z2482⟩,⟨⟨Z739,Z3351,Z739,Z739⟩,Z1371,(R u6 Z1920 6),Z2640⟩,⟨⟨(R Z919 u3 3),Z3665,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1509,(R Z2063 u72 72),Z2753⟩⟩,⟨⟨⟨Z448,Z2855,Z448,Z448⟩,⟨(R u70 Z1086 70),Z4106,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1632,(R u43 Z2383 43)⟩,⟨⟨Z622,(R (R Z3207 u122 122) u125 125),Z622,Z622⟩,(R u57 Z1232 57),(R Z1825 u164 164),(R u121 Z2516 121)⟩,⟨⟨Z777,Z3413,Z777,Z777⟩,(R u90 Z1402 90),Z1958,(R u60 Z2656 60)⟩,⟨⟨(R Z949 u67 67),Z3824,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1534,(R (R (R u43 Z2193 43) u59 59) u171 171),Z2771⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2801,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z990,Z4035,Z990,Z990⟩,Z1561,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z2891,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,⟨(R u7 Z1129 7),Z4139,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u65 Z1682 65),Z2418⟩,⟨⟨(R u70 Z673 70),(R Z3258 u125 125),(R u70 Z673 70),(R u70 Z673 70)⟩,(R u90 Z1307 90),Z1850,Z2580⟩,⟨⟨(R u65 Z834 65),Z3505,(R u65 Z834 65),(R u65 Z834 65)⟩,(R (R Z1451 u61 61) u157 157),(R u71 Z2004 71),(R Z2694 u124 124)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2818,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1022,Z4070,Z1022,Z1022⟩,Z1581,(R Z2325 u125 125)⟩,⟨⟨Z565,Z2911,Z565,Z565⟩,⟨Z1170,Z4158,Z1170,Z1170⟩,(R (R Z1745 u66 66) u106 106),Z2463⟩,⟨⟨(R Z709 u143 143),(R Z3312 u124 124),(R Z709 u143 143),(R Z709 u143 143)⟩,(R (R Z1347 u59 59) u155 155),Z1886,Z2624⟩,⟨⟨(R u90 Z886 90),Z3610,(R u90 Z886 90),(R u90 Z886 90)⟩,(R Z1480 u125 125),Z2040,Z2730⟩⟩,⟨⟨⟨(R u65 Z396 65),Z2839,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1056 u69 69),Z4090,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1617,Z2358⟩,⟨⟨Z596,Z3158,Z596,Z596⟩,Z1200,(R (R Z1796 u67 67) u107 107),Z2486⟩,⟨⟨Z749,Z3372,Z749,Z749⟩,Z1375,(R Z1926 u166 166),Z2644⟩,⟨⟨Z926,Z3696,Z926,Z926⟩,(R u90 Z1513 90),(R u57 (R u43 Z2080 43) 57),Z2757⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u106 106),Z2859,(R (R Z469 u66 66) u106 106),(R (R Z469 u66 66) u106 106)⟩,⟨(R u70 Z1095 70),Z4111,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1636,(R u43 Z2387 43)⟩,⟨⟨(R Z631 u69 69),Z3231,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u121 (R u90 Z1246 90) 121),Z1830,(R u121 Z2525 121)⟩,⟨⟨(R Z786 u72 72),Z3427,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1407,(R u7 Z1968 7),(R u60 Z2661 60)⟩,⟨⟨Z953,Z3868,Z953,Z953⟩,Z1538,(R u43 Z2228 43),Z2781⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2805,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨Z996,Z4041,Z996,Z996⟩,Z1565,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z532,Z2898,Z532,Z532⟩,⟨(R u71 Z1144 71),Z4143,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1693,(R Z2430 u107 107)⟩,⟨⟨(R u70 Z679 70),(R Z3263 u125 125),(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R u90 Z1318 90) u122 122),Z1863,(R Z2589 u122 122)⟩,⟨⟨Z845,Z3524,Z845,Z845⟩,Z1455,Z2016,(R Z2699 u124 124)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2823,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1034,Z4075,Z1034,Z1034⟩,Z1585,Z2329⟩,⟨⟨Z569,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),Z569,Z569⟩,⟨Z1178,Z4164,Z1178,Z1178⟩,(R u43 Z1751 43),Z2468⟩,⟨⟨(R u71 Z721 71),Z3317,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1355,Z1895,Z2628⟩,⟨⟨Z900,Z3633,Z900,Z900⟩,Z1485,Z2048,Z2738⟩⟩,⟨⟨⟨(R u65 Z405 65),Z2844,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1065 6),Z4095,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1621,Z2369⟩,⟨⟨Z607,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z607,Z607⟩,(R Z1210 u72 72),Z1800,(R u57 Z2493 57)⟩,⟨⟨(R Z760 u8 8),Z3378,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1383,(R u70 Z1941 70),Z2648⟩,⟨⟨Z933,Z3756,Z933,Z933⟩,(R u90 Z1518 90),(R u121 Z2109 121),Z2761⟩⟩,⟨⟨⟨Z480,Z2869,Z480,Z480⟩,⟨(R u70 Z1102 70),(R (R Z4116 u42 42) u106 106),(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1640,Z2392⟩,⟨⟨(R u6 Z641 6),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u6 Z641 6),(R u6 Z641 6)⟩,(R u121 Z1255 121),Z1835,(R u121 Z2532 121)⟩,⟨⟨Z792,Z3469,Z792,Z792⟩,(R u90 Z1415 90),(R u7 Z1976 7),Z2666⟩,⟨⟨(R Z975 u148 148),Z4019,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1543,(R u43 Z2232 43),Z2785⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2809,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1000,Z4046,Z1000,Z1000⟩,Z1570,Z2307⟩,⟨⟨(R Z553 u140 140),Z2902,(R Z553 u140 140),(R Z553 u140 140)⟩,⟨(R u71 Z1152 71),Z4148,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1720,Z2435⟩,⟨⟨(R u7 Z691 7),Z3298,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1322,(R Z1875 u5 5),Z2594⟩,⟨⟨Z872,Z3550,Z872,Z872⟩,Z1462,Z2023,Z2706⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2831,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1041,(R (R Z4079 u42 42) u106 106),Z1041,Z1041⟩,Z1593,Z2337⟩,⟨⟨Z575,(R u121 Z2942 121),Z575,Z575⟩,(R Z1187 u8 8),(R u43 Z1760 43),Z2476⟩,⟨⟨(R u71 Z729 71),Z3321,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1367,(R u6 Z1912 6),Z2633⟩,⟨⟨Z907,Z3642,Z907,Z907⟩,Z1497,(R Z2059 u72 72),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u65 Z412 65),Z2849,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1073 6),Z4100,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1627,(R Z2378 u106 106)⟩,⟨⟨Z613,Z3200,Z613,Z613⟩,(R Z1215 u72 72),Z1817,(R u57 Z2502 57)⟩,⟨⟨Z769,Z3385,Z769,Z769⟩,(R u60 Z1393 60),(R u70 Z1949 70),(R u60 Z2652 60)⟩,⟨⟨Z942,Z3818,Z942,Z942⟩,Z1523,(R u43 Z2183 43),Z2766⟩⟩,⟨⟨⟨(R u43 Z490 43),(R (R Z2883 u64 64) u184 184),(R u43 Z490 43),(R u43 Z490 43)⟩,⟨(R u7 Z1113 7),(R (R Z4121 u42 42) u106 106),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u1 Z1653 1),Z2396⟩,⟨⟨(R u6 Z650 6),Z3244,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u121 Z1261 121),Z1841,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u1 Z804 1),Z3488,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1429,(R u71 Z1991 71),Z2677⟩,⟨⟨Z980,Z4025,Z980,Z980⟩,Z1547,(R u60 Z2242 60),Z2790⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z2796,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z986,Z4031,Z986,Z986⟩,Z1555,(R (R (R Z2273 u106 106) u107 107) u124 124)⟩,⟨⟨Z506,Z2888,Z506,Z506⟩,⟨(R u7 Z1124 7),Z4135,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u65 Z1676 65),Z2411⟩,⟨⟨(R u70 Z667 70),Z3255,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u90 Z1301 90),Z1847,Z2571⟩,⟨⟨(R u65 Z828 65),Z3498,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1445,(R u71 Z2000 71),Z2686⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2814,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z1008,(R (R Z4066 u42 42) u106 106),Z1008,Z1008⟩,Z1576,Z2317⟩,⟨⟨Z558,Z2908,Z558,Z558⟩,⟨Z1163,Z4154,Z1163,Z1163⟩,(R Z1742 u66 66),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u7 Z703 7),Z3306,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1344 u59 59) u155 155),Z1881,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u90 Z880 90),Z3598,(R u90 Z880 90),(R u90 Z880 90)⟩,(R Z1477 u125 125),(R Z2035 u8 8),(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u1 Z382 1),Z2836,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1053 u69 69),Z4086,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1614,(R Z2352 u42 42)⟩,⟨⟨Z580,(R u121 Z3038 121),Z580,Z580⟩,Z1194,Z1778,Z2483⟩,⟨⟨Z742,Z3352,Z742,Z742⟩,Z1372,(R u6 Z1921 6),Z2641⟩,⟨⟨(R Z921 u3 3),Z3670,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1510,Z2064,Z2754⟩⟩,⟨⟨⟨(R u90 Z450 90),Z2856,(R u90 Z450 90),(R u90 Z450 90)⟩,⟨(R u70 Z1089 70),Z4107,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1633,Z2384⟩,⟨⟨Z625,(R Z3208 u125 125),Z625,Z625⟩,(R u57 Z1234 57),Z1826,(R u121 Z2519 121)⟩,⟨⟨Z778,Z3415,Z778,Z778⟩,(R u90 Z1403 90),(R u7 Z1962 7),Z2657⟩,⟨⟨(R Z950 u67 67),Z3825,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1535,(R (R (R u43 Z2194 43) u59 59) u171 171),Z2776⟩⟩⟩,⟨⟨⟨⟨Z141,Z2802,Z141,Z141⟩,⟨Z992,Z4036,Z992,Z992⟩,Z1562,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z2892,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,⟨(R u7 Z1130 7),Z4140,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u65 Z1684 65),Z2422⟩,⟨⟨(R u70 Z674 70),(R Z3259 u125 125),(R u70 Z674 70),(R u70 Z674 70)⟩,(R u90 Z1309 90),Z1851,Z2583⟩,⟨⟨(R u65 Z835 65),Z3517,(R u65 Z835 65),(R u65 Z835 65)⟩,(R (R Z1452 u61 61) u157 157),Z2005,(R Z2695 u124 124)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2819,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R Z1025 u5 5),Z4071,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1582,(R Z2326 u125 125)⟩,⟨⟨Z566,(R u57 Z2926 57),Z566,Z566⟩,⟨Z1172,Z4160,Z1172,Z1172⟩,Z1746,Z2464⟩,⟨⟨(R u71 Z714 71),(R Z3313 u124 124),(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1348 u59 59) u155 155),Z1889,Z2625⟩,⟨⟨(R u90 Z889 90),Z3611,(R u90 Z889 90),(R u90 Z889 90)⟩,Z1481,Z2042,Z2732⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2840,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1057,(R (R Z4091 u42 42) u106 106),Z1057,Z1057⟩,Z1618,Z2359⟩,⟨⟨Z599,Z3178,Z599,Z599⟩,Z1202,(R (R Z1797 u67 67) u107 107),Z2487⟩,⟨⟨Z752,Z3373,Z752,Z752⟩,Z1380,(R u70 Z1935 70),Z2645⟩,⟨⟨Z928,Z3743,Z928,Z928⟩,(R u90 Z1514 90),(R u57 Z2081 57),Z2758⟩⟩,⟨⟨⟨Z474,Z2860,Z474,Z474⟩,⟨(R u70 Z1097 70),Z4112,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1637,(R u43 Z2388 43)⟩,⟨⟨(R Z632 u69 69),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R Z632 u69 69),(R Z632 u69 69)⟩,(R u121 (R u90 Z1249 90) 121),Z1831,(R u121 Z2528 121)⟩,⟨⟨(R Z787 u72 72),Z3441,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1409,(R u7 Z1971 7),(R u60 Z2662 60)⟩,⟨⟨Z957,Z4015,Z957,Z957⟩,Z1539,(R u60 (R u43 Z2229 43) 60),Z2782⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2806,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z997,Z4042,Z997,Z997⟩,Z1566,Z2303⟩,⟨⟨(R Z550 u140 140),Z2899,(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R u71 Z1146 71),Z4145,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1696,(R Z2431 u107 107)⟩,⟨⟨Z682,Z3292,Z682,Z682⟩,(R (R u90 Z1319 90) u122 122),Z1866,(R Z2591 u122 122)⟩,⟨⟨Z849,Z3545,Z849,Z849⟩,Z1456,Z2017,Z2700⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2824,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z1035,Z4076,Z1035,Z1035⟩,Z1586,Z2331⟩,⟨⟨Z570,(R u121 Z2936 121),Z570,Z570⟩,⟨Z1181,Z4167,Z1181,Z1181⟩,Z1752,Z2470⟩,⟨⟨(R u71 Z723 71),Z3318,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1358,(R Z1900 u69 69),Z2629⟩,⟨⟨Z902,Z3635,Z902,Z902⟩,Z1490,Z2049,Z2742⟩⟩,⟨⟨⟨(R u65 Z408 65),Z2845,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u6 Z1067 6),Z4096,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1622,Z2371⟩,⟨⟨Z609,(R (R (R Z3184 u58 58) u64 64) u190 190),Z609,Z609⟩,(R Z1212 u72 72),Z1803,(R u57 Z2496 57)⟩,⟨⟨(R Z761 u8 8),Z3380,(R Z761 u8 8),(R Z761 u8 8)⟩,(R u60 Z1384 60),(R u70 Z1944 70),(R u60 Z2649 60)⟩,⟨⟨Z935,Z3811,Z935,Z935⟩,(R u90 Z1519 90),(R (R Z2112 u106 106) u107 107),Z2762⟩⟩,⟨⟨⟨(R u43 Z481 43),Z2875,(R u43 Z481 43),(R u43 Z481 43)⟩,⟨(R u70 Z1103 70),(R (R Z4117 u42 42) u106 106),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u1 Z1644 1),(R u43 Z2393 43)⟩,⟨⟨(R u6 Z642 6),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u6 Z642 6),(R u6 Z642 6)⟩,(R u121 Z1257 121),Z1836,Z2537⟩,⟨⟨(R u1 Z795 1),Z3470,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1418,(R u7 Z1977 7),(R u60 Z2667 60)⟩,⟨⟨(R Z976 u148 148),Z4020,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1544,(R u60 (R u43 Z2233 43) 60),Z2786⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2810,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z1001,Z4047,Z1001,Z1001⟩,Z1571,Z2309⟩,⟨⟨Z554,Z2903,Z554,Z554⟩,⟨(R u71 Z1153 71),Z4149,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1722,Z2437⟩,⟨⟨(R u7 Z694 7),Z3299,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1328,(R Z1876 u5 5),Z2607⟩,⟨⟨(R u90 Z873 90),Z3555,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1465,Z2025,Z2713⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2832,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z1043,Z4082,Z1043,Z1043⟩,(R (R Z1609 u64 64) u160 160),Z2339⟩,⟨⟨Z576,(R u121 Z2943 121),Z576,Z576⟩,(R Z1189 u8 8),(R u43 Z1763 43),Z2477⟩,⟨⟨(R u71 Z730 71),Z3323,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1368,(R u6 Z1914 6),Z2637⟩,⟨⟨Z911,Z3645,Z911,Z911⟩,(R Z1502 u26 26),(R Z2060 u72 72),(R Z2750 u125 125)⟩⟩,⟨⟨⟨Z417,Z2850,Z417,Z417⟩,⟨(R u6 Z1074 6),Z4101,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1628,(R Z2380 u106 106)⟩,⟨⟨Z616,Z3204,Z616,Z616⟩,Z1216,(R Z1820 u164 164),(R u57 Z2503 57)⟩,⟨⟨Z771,Z3386,Z771,Z771⟩,(R u60 Z1394 60),(R u70 Z1950 70),Z2653⟩,⟨⟨(R Z945 u67 67),Z3820,(R Z945 u67 67),(R Z945 u67 67)⟩,(R u90 Z1525 90),(R u43 Z2185 43),Z2767⟩⟩,⟨⟨⟨(R u43 Z493 43),(R (R Z2884 u64 64) u184 184),(R u43 Z493 43),(R u43 Z493 43)⟩,⟨(R u7 Z1116 7),(R (R Z4122 u42 42) u106 106),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R Z1661 u161 161),Z2398⟩,⟨⟨(R u6 Z651 6),Z3245,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u90 Z1296 90),Z1842,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u1 Z806 1),Z3489,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1430,(R u71 Z1993 71),Z2679⟩,⟨⟨Z981,Z4026,Z981,Z981⟩,Z1549,(R u60 Z2243 60),Z2791⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2437587 ok2437587)
