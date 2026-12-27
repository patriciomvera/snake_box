import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3195139) (lf 286725) (lf 286725)) (node (lf 29139809902627) (lf 126458065109076) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665325) (lf 122610245099727)) (node (node (lf 385031) (lf 3162439) (lf 385031) (lf 385031)) (lf 128104984289445) (lf 15235342531) (lf 56631426072614)) (node (node (lf 7822230220957683957892) (lf 17046683653) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12819226791) (lf 14027432139) (lf 139104127639757)) (node (node (lf 1946378261) (lf 17046839422) (lf 1946378261) (lf 1946378261)) (lf 4228177943) (lf 47834326425623) (lf 141303419347121))) (node (node (node (lf 1597603) (lf 3162383) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 15705260122) (lf 125905692565667) (lf 125905692565667)) (lf 8523341883) (lf 6308888608)) (node (node (lf 1187857) (lf 3195245) (lf 1187857) (lf 1187857)) (lf 102815948431523) (lf 954875284410613892) (lf 136904835916005)) (node (node (lf 963857191877664902) (lf 14228185172) (lf 963857191877664902) (lf 963857191877664902)) (lf 11879686313) (lf 14027448519) (lf 69826572574823)) (node (node (lf 1302559) (lf 102265856147496) (lf 1302559) (lf 1302559)) (lf 66524279021593) (lf 136903762043033) (lf 141303956185305))) (node (node (node (lf 1122439) (lf 3178785) (lf 1122439) (lf 1122439)) (node (lf 6912548903) (lf 16108044400) (lf 6912548903) (lf 6912548903)) (lf 17248542909) (lf 15772442787)) (node (node (lf 3025491222364862709779) (lf 139269) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4094042157) (lf 127007486173379) (lf 131407546245323)) (node (node (lf 119307817394327) (lf 16912539772) (lf 119307817394327) (lf 119307817394327)) (lf 12148170915) (lf 7583965261) (lf 132507192058031)) (node (node (lf 14966579355) (lf 119858847760436) (lf 14966579355) (lf 14966579355)) (lf 270248416591036442) (lf 122060489179290) (lf 16980476092))) (node (node (node (lf 630829) (lf 3178801) (lf 630829) (lf 630829)) (lf 26940786647049) (lf 1153025970829459632) (lf 125909316706469)) (node (node (lf 83417800140907063963435012) (lf 14362001413) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1433647) (lf 120410282221763) (lf 62129722662989)) (node (node (lf 10404368998033204142098) (lf 14362484822) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101716973740197) (lf 102157552558725185994768402) (lf 1974385)) (node (node (lf 3422855203) (lf 136351925076026) (lf 3422855203) (lf 3422855203)) (lf 33539064504365) (lf 6376087639) (lf 1153061708313116862)))) (node (node (node (node (lf 286739) (lf 3260675) (lf 286739) (lf 286739)) (node (lf 55528894275619) (lf 138552693194836) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021021) (lf 140202699612319)) (node (node (lf 647215) (lf 3162451) (lf 647215) (lf 647215)) (lf 128104984289417) (lf 55530236715075) (lf 131407277777095)) (node (node (lf 47830433718291) (lf 1187975) (lf 47830433718291) (lf 47830433718291)) (lf 1450033) (lf 15906513101) (lf 132507057823917)) (node (node (lf 4093911069) (lf 10201137176) (lf 4093911069) (lf 4093911069)) (lf 34088618868758) (lf 51682885550102) (lf 9445818464107210014896))) (node (node (node (lf 172037) (lf 3293455) (lf 172037) (lf 172037)) (node (lf 125906229469349) (lf 139652607492186) (lf 125906229469349) (lf 125906229469349)) (lf 8523341855) (lf 6778806307)) (node (node (lf 663569) (lf 3211631) (lf 663569) (lf 663569)) (lf 129204361715875) (lf 1630279) (lf 136904835915945)) (node (node (lf 13745439023113) (lf 14630838362) (lf 13745439023113) (lf 13745439023113)) (lf 8855234388183685070992) (lf 14966972619) (lf 69826572574767)) (node (node (lf 6375612447) (lf 119858042454056) (lf 6375612447) (lf 6375612447)) (lf 101716973658265) (lf 136354006220952) (lf 140754200363224))) (node (node (node (lf 1122313) (lf 3293473) (lf 1122313) (lf 1122313)) (node (lf 88859811084653856798556166) (lf 136355548954736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 17248542897) (lf 59930162520101)) (node (node (lf 10403111059) (lf 10200743941) (lf 10403111059) (lf 10403111059)) (lf 7315365933) (lf 1035941177349128326) (lf 130307900137643)) (node (node (lf 119309428007061) (lf 10201735192) (lf 119309428007061) (lf 119309428007061)) (lf 837768498751226002) (lf 114912791199888) (lf 131407411994831)) (node (node (lf 8191210140627843104918) (lf 131953475846196) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399648923) (lf 745501) (lf 8523726942))) (node (node (node (lf 1679505) (lf 3326257) (lf 1679505) (lf 1679505)) (lf 252224121671548936) (lf 1153024871049330848) (lf 130307497435301)) (node (node (lf 99516071190675) (lf 15301640197) (lf 99516071190675) (lf 99516071190675)) (lf 4228243499) (lf 129206509461699) (lf 68726792429645)) (node (node (lf 120407060603027) (lf 15302008932) (lf 120407060603027) (lf 120407060603027)) (lf 99517816152213) (lf 46734814781461) (lf 62129789599792)) (node (node (lf 3615787041520735256611) (lf 14362001480) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723570860061) (lf 6376054863) (lf 141304359002353)))) (node (node (node (node (lf 1204357) (lf 3227913) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 126458199326806) (lf 55528894341157) (lf 55528894341157)) (lf 16980091053) (lf 1004422578034032798)) (node (node (lf 1695889) (lf 3178845) (lf 1695889) (lf 1695889)) (lf 8560118005452542083208) (lf 55531042054213) (lf 131407143297191)) (node (node (lf 5838659603) (lf 11275395112) (lf 5838659603) (lf 5838659603)) (lf 11216124826914795126800) (lf 5436465223) (lf 139104127590573)) (node (node (lf 499741) (lf 125354526933016) (lf 499741) (lf 499741)) (lf 3825639449) (lf 122609976533143) (lf 9445818463007429755056))) (node (node (node (lf 1220741) (lf 3227925) (lf 1220741) (lf 1220741)) (node (lf 8412526037914533249156) (lf 136354743648356) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 17114325179) (lf 15504023779)) (node (node (lf 1712273) (lf 3342703) (lf 1712273) (lf 1712273)) (lf 1053937981860438178) (lf 56630151028807) (lf 136905372803241)) (node (node (lf 31338296188937) (lf 15436144742) (lf 31338296188937) (lf 31338296188937)) (lf 3557187619) (lf 16040845519) (lf 13503584177088541343790)) (node (node (lf 6375596055) (lf 131952670539816) (lf 6375596055) (lf 6375596055)) (lf 16711622825) (lf 6107586587) (lf 1153058409375531192))) (node (node (node (lf 79791760605864921497911300) (lf 3309861) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005338427555) (lf 139654620758136) (lf 127005338427555) (lf 127005338427555)) (lf 17248526521) (lf 59380406698020)) (node (node (lf 1220629) (lf 12080021509) (lf 1220629) (lf 1220629)) (lf 15906218155) (lf 43985364631620) (lf 129207851638955)) (node (node (lf 7969822186296669536392) (lf 12080783412) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 33538930286629) (lf 6107603027) (lf 140203773452495)) (node (node (lf 10625473221738958618640) (lf 12482838586) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105015911211163) (lf 1024085) (lf 69826371108926))) (node (node (node (lf 1417373) (lf 3309885) (lf 1417373) (lf 1417373)) (lf 101716168335525) (lf 6644342851) (lf 1062975421309026468)) (node (node (lf 117110136283283) (lf 1916933) (lf 117110136283283) (lf 117110136283283)) (lf 7449600047) (lf 1053955576194228418) (lf 13429788191944442740780)) (node (node (lf 120409073901723) (lf 1917073) (lf 120409073901723) (lf 120409073901723)) (lf 846777897163571348) (lf 14497259716) (lf 132507192107185)) (node (node (lf 15235063971) (lf 1917000) (lf 15235063971) (lf 15235063971)) (lf 11658900734477227950124) (lf 8523603999) (lf 17249067249)))) (node (node (node (node (lf 1335431) (lf 3244301) (lf 1335431) (lf 1335431)) (node (lf 95119098552483) (lf 138552827412566) (lf 95119098552483) (lf 95119098552483)) (lf 9298010295745849426076) (lf 778321)) (node (node (lf 1433759) (lf 3318163) (lf 1433759) (lf 1433759)) (lf 1342097980676988962) (lf 117111747289283) (lf 1044962122311188646)) (node (node (lf 118208171548823) (lf 12483354682) (lf 118208171548823) (lf 118208171548823)) (lf 132503030849709) (lf 6375989319) (lf 9298240007368015970476)) (node (node (lf 10805813397) (lf 136349643374616) (lf 10805813397) (lf 10805813397)) (lf 8120639513) (lf 999917878962077846) (lf 6577340466))) (node (node (node (lf 73735) (lf 3277079) (lf 73735) (lf 73735)) (node (lf 2751782947) (lf 131956831289446) (lf 2751782947) (lf 2751782947)) (lf 140200551866527) (lf 15772475619)) (node (node (lf 5570207763) (lf 57349) (lf 5570207763) (lf 5570207763)) (lf 3020251173) (lf 98530627489893313900199942) (lf 1117020816129425576)) (node (node (lf 252219172996677640) (lf 16107233392) (lf 252219172996677640) (lf 252219172996677640)) (lf 417811) (lf 62127843434569) (lf 132507192090831)) (node (node (lf 12819112095) (lf 102266661453876) (lf 12819112095) (lf 12819112095)) (lf 1531963) (lf 14899962058) (lf 141304224653501))) (node (node (node (lf 368657) (lf 3162411) (lf 368657) (lf 368657)) (lf 1384489) (lf 17248493745) (lf 128108474425541)) (node (node (lf 29139004497941) (lf 589829) (lf 29139004497941) (lf 29139004497941)) (lf 12684992677) (lf 43985364615176) (lf 1062978719843958954)) (node (node (lf 50031738724379) (lf 1187912) (lf 50031738724379) (lf 50031738724379)) (lf 270246767524986900) (lf 5839151171) (lf 8855513644349823500462)) (node (node (lf 725166411895472272) (lf 125356808634426) (lf 725166411895472272) (lf 725166411895472272)) (lf 855787295844155546) (lf 8389304397) (lf 140203773386943))) (node (node (node (lf 253969) (lf 3178821) (lf 253969) (lf 253969)) (lf 128105521160359) (lf 13356277955) (lf 56631493189671)) (node (node (lf 117110136348821) (lf 16643981317) (lf 117110136348821) (lf 117110136348821)) (lf 16040468655) (lf 7315529805) (lf 132507057873069)) (node (node (lf 981886983952629915) (lf 16644186232) (lf 981886983952629915) (lf 981886983952629915)) (lf 4228325415) (lf 118761551593620) (lf 141303419363537)) (node (node (lf 12013887651) (lf 17046683720) (lf 12013887651) (lf 12013887651)) (lf 12685107381) (lf 69825364451359) (lf 17249018097))))) (node (node (node (node (node (lf 548869) (lf 3219847) (lf 548869) (lf 548869)) (node (lf 55528088969251) (lf 15705210964) (lf 55528088969251) (lf 55528088969251)) (lf 103916399665309) (lf 140202699612375)) (node (node (lf 647175) (lf 3227975) (lf 647175) (lf 647175)) (lf 128105521160357) (lf 1017924579749298371) (lf 60480052314150)) (node (node (lf 7822230220957885309060) (lf 17046741118) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 16040452263) (lf 13758980293) (lf 139104127639725)) (node (node (lf 4093878299) (lf 92369177608216) (lf 4093878299) (lf 4093878299)) (lf 34088618967078) (lf 51682885648454) (lf 141303419314385))) (node (node (node (lf 873787397950718084) (lf 3211535) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229436579) (lf 131956025983066) (lf 125906229436579) (lf 125906229436579)) (lf 69823216705583) (lf 1859683)) (node (node (lf 139273) (lf 3309933) (lf 139273) (lf 139273)) (lf 129204227498147) (lf 1026932878448541828) (lf 128108608659625)) (node (node (lf 963857191810515078) (lf 14362001415) (lf 963857191810515078) (lf 963857191810515078)) (lf 132503030833321) (lf 14966989007) (lf 62129856897103)) (node (node (lf 2214846491) (lf 11274879016) (lf 2214846491) (lf 2214846491)) (lf 12416622761) (lf 136903762026649) (lf 141303956185273))) (node (node (node (lf 1237127) (lf 3211553) (lf 1237127) (lf 1237127)) (node (lf 56628003266595) (lf 16644915320) (lf 56628003266595) (lf 56628003266595)) (lf 12819308721) (lf 8634112179769926238370)) (node (node (lf 10134659219) (lf 1187845) (lf 10134659219) (lf 10134659219)) (lf 7315267629) (lf 127008023044291) (lf 131407546245291)) (node (node (lf 119309428007063) (lf 17046683655) (lf 119309428007063) (lf 119309428007063)) (lf 12148170899) (lf 7583965257) (lf 140203907735759)) (node (node (lf 12819095703) (lf 125356405981236) (lf 12819095703) (lf 12819095703)) (lf 279255615845777434) (lf 745557) (lf 140754468831420))) (node (node (node (lf 9887797121271134814212) (lf 3211569) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 2066251531580122365960) (lf 1153025970829459616) (lf 130307766132933)) (node (node (lf 83418980732527781374738436) (lf 14362386518) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 3288719399) (lf 129206375243971) (lf 62129722662957)) (node (node (lf 102815008792731) (lf 14630469649) (lf 102815008792731) (lf 102815008792731)) (lf 101716973740181) (lf 1744981) (lf 62129789829200)) (node (node (lf 6644080675) (lf 138550948364346) (lf 6644080675) (lf 6644080675)) (lf 33539064504349) (lf 6376087631) (lf 1153061708313116862)))) (node (node (node (node (lf 548883) (lf 3350935) (lf 548883) (lf 548883)) (node (lf 29140078370853) (lf 139652204838996) (lf 29140078370853) (lf 29140078370853)) (lf 12685058221) (lf 140202699579599)) (node (node (lf 9961593105864873607174) (lf 3195219) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 6789194545579406164104) (lf 55530505150531) (lf 131407277777063)) (node (node (lf 2080579607) (lf 10200743943) (lf 2080579607) (lf 2080579607)) (lf 62125695688745) (lf 15906480325) (lf 139104396091597)) (node (node (lf 270365) (lf 116558433779736) (lf 270365) (lf 270365)) (lf 34088216215574) (lf 122610110881991) (lf 8892402629997261095088))) (node (node (node (lf 303109) (lf 3326223) (lf 303109) (lf 303109)) (node (lf 125906229502117) (lf 126459138850916) (lf 125906229502117) (lf 125906229502117)) (lf 11732696719070832476190) (lf 6913024067)) (node (node (lf 1187977) (lf 3244399) (lf 1187977) (lf 1187977)) (lf 129205167055019) (lf 47833655337027) (lf 136905372803301)) (node (node (lf 18143619768329) (lf 15301640199) (lf 18143619768329) (lf 18143619768329)) (lf 1466419) (lf 16040714443) (lf 69826438291535)) (node (node (lf 2080595991) (lf 125355600674856) (lf 2080595991) (lf 2080595991)) (lf 136901614280873) (lf 136354006204568) (lf 140754200363192))) (node (node (node (lf 40134926082057) (lf 3178789) (lf 40134926082057) (lf 40134926082057)) (node (lf 96218610196643) (lf 138554572243056) (lf 96218610196643) (lf 96218610196643)) (lf 17248542881) (lf 55531981545509)) (node (node (lf 12013723795) (lf 10201636888) (lf 12013723795) (lf 12013723795)) (lf 11879686315) (lf 1035945575865442438) (lf 131407411962059)) (node (node (lf 6789122479188201341064) (lf 11274616849) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1482805) (lf 131955422773392) (lf 131407411994799)) (node (node (lf 1318945) (lf 136351522422836) (lf 1318945) (lf 1318945)) (lf 103916399583387) (lf 8389353557) (lf 8523726910))) (node (node (node (lf 1286277) (lf 3178813) (lf 1286277) (lf 1286277)) (lf 252227970163589128) (lf 1597507) (lf 1062977070778040516)) (node (node (lf 117108257235091) (lf 15301910628) (lf 117108257235091) (lf 117108257235091)) (lf 7449468971) (lf 129207314800843) (lf 68726792429613)) (node (node (lf 120409073885339) (lf 15435874321) (lf 120409073885339) (lf 120409073885339)) (lf 103915996881045) (lf 5704818709) (lf 62129655382064)) (node (node (lf 11208532131) (lf 14630469704) (lf 11208532131) (lf 11208532131)) (lf 68723570810925) (lf 8523604055) (lf 17249067261)))) (node (node (node (node (lf 1335429) (lf 3293449) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 15705227350) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 16980091037) (lf 1144036915530088606)) (node (node (lf 1302663) (lf 3195229) (lf 1302663) (lf 1302663)) (lf 8560118009301034123400) (lf 55531042086981) (lf 1071984270166999238)) (node (node (lf 5838725143) (lf 12080021511) (lf 5838725143) (lf 5838725143)) (lf 11216124826914660876304) (lf 6376005711) (lf 9298240007368016167116)) (node (node (lf 10805813403) (lf 126454038577176) (lf 10805813403) (lf 10805813403)) (lf 8120639541) (lf 122060287959238) (lf 811091))) (node (node (node (lf 1351813) (lf 3277077) (lf 1351813) (lf 1351813)) (node (lf 8412526040113556504708) (lf 138553766936676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 17114325167) (lf 15772459235)) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (lf 1053944578930204834) (lf 56630687899719) (lf 1117024664621465828)) (node (node (lf 252219172996694036) (lf 1916935) (lf 252219172996694036) (lf 252219172996694036)) (lf 3557187603) (lf 8781650092566125297862) (lf 13503584176538181550126)) (node (node (lf 6375858207) (lf 136350717116456) (lf 6375858207) (lf 6375858207)) (lf 16711622809) (lf 52232909905947) (lf 2072701))) (node (node (node (lf 684626317392527492) (lf 3211559) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 783718705347707014) (lf 139654889193596) (lf 783718705347707014) (lf 783718705347707014)) (lf 12685025441) (lf 55531914428452)) (node (node (lf 29138736029715) (lf 12080685108) (lf 29138736029715) (lf 29138736029715)) (lf 11879686309) (lf 360328107062231048) (lf 1071986469458690250)) (node (node (lf 7969822190145161576584) (lf 12482723857) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 31339638464533) (lf 5704933443) (lf 140203773452463)) (node (node (lf 10805829789) (lf 116560715481146) (lf 10805829789) (lf 10805829789)) (lf 102816351084699) (lf 696349) (lf 141304358887647))) (node (node (node (lf 1679517) (lf 3277119) (lf 1679517) (lf 1679517)) (lf 128104447402149) (lf 5033746499) (lf 1062977070777794724)) (node (node (lf 99516339658901) (lf 1917061) (lf 99516339658901) (lf 99516339658901)) (lf 11879702699) (lf 1053962173398221003) (lf 132507057873125)) (node (node (lf 120409073868947) (lf 16107044881) (lf 120409073868947) (lf 120409073868947)) (lf 828761849185206420) (lf 14497259668) (lf 141303419363561)) (node (node (lf 11476983971) (lf 16107044936) (lf 11476983971) (lf 11476983971)) (lf 11658900734477227950108) (lf 52232909938767) (lf 141304224751857)))) (node (node (node (node (lf 1597575) (lf 3260685) (lf 1597575) (lf 1597575)) (node (lf 99517145063587) (lf 139652339056726) (lf 99517145063587) (lf 99517145063587)) (lf 1564735) (lf 778273)) (node (node (lf 1695903) (lf 3195235) (lf 1695903) (lf 1695903)) (lf 1342104577880981547) (lf 125907840311491) (lf 1071984270166769830)) (node (node (lf 118208171532435) (lf 589831) (lf 118208171532435) (lf 118208171532435)) (lf 11879702697) (lf 7449731143) (lf 9298226494919463764140)) (node (node (lf 12684894365) (lf 138548666662936) (lf 12684894365) (lf 12684894365)) (lf 31339638497305) (lf 122060220711062) (lf 1859763))) (node (node (node (lf 188423) (lf 3162395) (lf 188423) (lf 188423)) (node (lf 56627600613411) (lf 136354877866086) (lf 56627600613411) (lf 56627600613411)) (lf 1144019321196232862) (lf 15504007363)) (node (node (lf 1812127763) (lf 1105925) (lf 1812127763) (lf 1812127763)) (lf 4094009387) (lf 98531217785703672605851654) (lf 1117024664621465768)) (node (node (lf 88520954929301) (lf 16643981319) (lf 88520954929301) (lf 88520954929301)) (lf 3959840803) (lf 7583965263) (lf 132507192090799)) (node (node (lf 14966595743) (lf 12080185396) (lf 14966595743) (lf 14966595743)) (lf 279256166205636650) (lf 14899962010) (lf 17181941996))) (node (node (node (lf 630801) (lf 3195179) (lf 630801) (lf 630801)) (lf 26940786663461) (lf 17248493729) (lf 128108474425509)) (node (node (lf 46731190542357) (lf 1089608) (lf 46731190542357) (lf 46731190542357)) (lf 15906218149) (lf 1663051) (lf 1071985919098699946)) (node (node (lf 50031738740763) (lf 14227767313) (lf 50031738740763) (lf 50031738740763)) (lf 252230719546621972) (lf 5839151123) (lf 9372026984762365821102)) (node (node (lf 1335331) (lf 126456320278586) (lf 1335331) (lf 1335331)) (lf 846779546229620890) (lf 8389304349) (lf 140754603065566))) (node (node (node (lf 385041) (lf 3195205) (lf 385041) (lf 385041)) (lf 128104447402121) (lf 13624713411) (lf 61029808136231)) (node (node (lf 6641530511650192507012) (lf 16644087928) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11745452199) (lf 630853) (lf 139104127639781)) (node (node (lf 981886983952621714) (lf 16912449553) (lf 981886983952621714) (lf 981886983952621714)) (lf 4228325399) (lf 1761367) (lf 141303419363505)) (node (node (lf 15235113123) (lf 117661971955796) (lf 15235113123) (lf 15235113123)) (lf 12685107373) (lf 69825364418639) (lf 1157564759124410608))))) (node (node (node (node (node (lf 155655) (lf 3227907) (lf 155655) (lf 155655)) (node (lf 29140078338083) (lf 131955623329876) (lf 29140078338083) (lf 29140078338083)) (lf 139100906021045) (lf 122610245099679)) (node (node (lf 385055) (lf 3342663) (lf 385055) (lf 385055)) (lf 128104447385737) (lf 1613893) (lf 131407277777123)) (node (node (lf 1237015) (lf 1187847) (lf 1237015) (lf 1237015)) (lf 16040583343) (lf 15906480331) (lf 139104396091621)) (node (node (lf 237595) (lf 98966247473176) (lf 237595) (lf 237595)) (lf 34088618967062) (lf 51682885648406) (lf 141303419314353))) (node (node (node (lf 1089541) (lf 3244303) (lf 1089541) (lf 1089541)) (node (lf 99517413531813) (lf 136354072559706) (lf 99517413531813) (lf 99517413531813)) (lf 69823216705567) (lf 6913040483)) (node (node (lf 270353) (lf 3342701) (lf 270353) (lf 270353)) (lf 129205167038635) (lf 1026937276495052932) (lf 136905372803303)) (node (node (lf 1253401) (lf 14362402902) (lf 1253401) (lf 1253401)) (lf 16174686381) (lf 16040730831) (lf 62129856897071)) (node (node (lf 2214846487) (lf 116559507521576) (lf 2214846487) (lf 2214846487)) (lf 12416622745) (lf 136354006221012) (lf 141303956054201))) (node (node (node (lf 1368199) (lf 3244321) (lf 1368199) (lf 1368199)) (node (lf 6912532515) (lf 16913350780) (lf 6912532515) (lf 6912532515)) (lf 17248542905) (lf 1876069)) (node (node (lf 10403094675) (lf 1089553) (lf 10403094675) (lf 10403094675)) (lf 4094009381) (lf 127008023109831) (lf 130307900334283)) (node (node (lf 88520954912905) (lf 17046757502) (lf 88520954912905) (lf 88520954912905)) (lf 12550824099) (lf 101553901283135817486237712) (lf 140203907735727)) (node (node (lf 14966579351) (lf 126455917625396) (lf 14966579351) (lf 14966579351)) (lf 105016045559979) (lf 745549) (lf 2089087))) (node (node (node (lf 1286289) (lf 3260721) (lf 1286289) (lf 1286289)) (lf 252227970163589156) (lf 1153025970829394080) (lf 130307766132901)) (node (node (lf 83418980840616371454885892) (lf 14630469637) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 4228259887) (lf 129207314784459) (lf 68727060930637)) (node (node (lf 120407194837147) (lf 14630920282) (lf 120407194837147) (lf 120407194837147)) (lf 103915996995749) (lf 5704933445) (lf 62129789829168)) (node (node (lf 2886000675) (lf 139650460008506) (lf 2886000675) (lf 2886000675)) (lf 68723570860085) (lf 8523604059) (lf 140203706269886)))) (node (node (node (node (lf 548899) (lf 3178761) (lf 548899) (lf 548899)) (node (lf 55528357437477) (lf 119861129461846) (lf 55528357437477) (lf 55528357437477)) (lf 12685058205) (lf 140202699579551)) (node (node (lf 1302673) (lf 3227987) (lf 1302673) (lf 1302673)) (lf 8560118009301034123428) (lf 55531042021443) (lf 128108608413863)) (node (node (lf 47830836387863) (lf 10201653272) (lf 47830836387863) (lf 47830836387863)) (lf 62125695672361) (lf 1062963875027697860) (lf 139104396091565)) (node (node (lf 4093878293) (lf 117657945423896) (lf 4093878293) (lf 4093878293)) (lf 1515577) (lf 122610110881943) (lf 9445818464107209818288))) (node (node (node (lf 565253) (lf 3178773) (lf 565253) (lf 565253)) (node (lf 6641602578041397330052) (lf 15705342052) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12819325103) (lf 6913024035)) (node (node (lf 1319057) (lf 3285391) (lf 1319057) (lf 1319057)) (lf 129205167022243) (lf 56629748359235) (lf 132506789388457)) (node (node (lf 31338296188951) (lf 15301927012) (lf 31338296188951) (lf 31338296188951)) (lf 434227) (lf 14966972615) (lf 69826438291503)) (node (node (lf 4228112411) (lf 126455112319016) (lf 4228112411) (lf 4228112411)) (lf 136901614280857) (lf 1794139) (lf 140754200232120))) (node (node (node (lf 79790579942186610048679940) (lf 3195173) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127004935774371) (lf 139654083887216) (lf 127004935774371) (lf 127004935774371)) (lf 12685090993) (lf 59930162274341)) (node (node (lf 12013756563) (lf 11274616837) (lf 12013756563) (lf 12013756563)) (lf 11611234469) (lf 44535120453641) (lf 131407411962027)) (node (node (lf 7969714099905612644488) (lf 11275477032) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538661834789) (lf 131955422757008) (lf 140203773485263)) (node (node (lf 2214846489) (lf 138550545711156) (lf 2214846489) (lf 2214846489)) (lf 105015911276715) (lf 8389353501) (lf 8523595838))) (node (node (node (lf 1417349) (lf 3195197) (lf 1417349) (lf 1417349)) (lf 252227970163572744) (lf 4765294659) (lf 1062977070778040484)) (node (node (lf 99516339626131) (lf 15435874309) (lf 99516339626131) (lf 99516339626131)) (lf 4228243495) (lf 129207314768067) (lf 13429734148748914294828)) (node (node (lf 102815008776339) (lf 15436226662) (lf 102815008776339) (lf 102815008776339)) (lf 6936804533563976614036) (lf 46734747664404) (lf 132507192107241)) (node (node (lf 11476967587) (lf 15301640264) (lf 11476967587) (lf 11476967587)) (lf 68723570810909) (lf 6376054815) (lf 141304358969585)))) (node (node (node (node (lf 1597573) (lf 3178765) (lf 1597573) (lf 1597573)) (node (lf 88255274378863047984037892) (lf 131955757547606) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100905971885) (lf 1144036915530023070)) (node (node (lf 1433735) (lf 3277149) (lf 1433735) (lf 1433735)) (lf 8560118009301034107016) (lf 97926090784102505085681668) (lf 1071984270166999206)) (node (node (lf 84023517438318590189256710) (lf 12080701492) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 97318524526761) (lf 7449747535) (lf 9298240007368016167084)) (node (node (lf 10537361557) (lf 15704719384) (lf 10537361557) (lf 10537361557)) (lf 3825541145) (lf 122060287959190) (lf 811059))) (node (node (node (lf 1613957) (lf 3211543) (lf 1613957) (lf 1613957)) (node (lf 8412526040113757855876) (lf 139653278580836) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 17114325151) (lf 15369789635)) (node (node (lf 1543675923) (lf 3187075) (lf 1543675923) (lf 1543675923)) (lf 1417261) (lf 56630687883331) (lf 9150666052579048063144)) (node (node (lf 252215324504653832) (lf 1917063) (lf 252215324504653832) (lf 252215324504653832)) (lf 483379) (lf 1712209) (lf 132507192090855)) (node (node (lf 10805829787) (lf 138549740404776) (lf 10805829787) (lf 10805829787)) (lf 136901614182553) (lf 423388398255423514) (lf 8389500989))) (node (node (node (lf 756683911430455428) (lf 3227943) (lf 756683911430455428) (lf 756683911430455428)) (lf 1035923583082487942) (lf 17248526513) (lf 59380406452260)) (node (node (lf 46730922074131) (lf 12482723845) (lf 46730922074131) (lf 46730922074131)) (lf 12685025453) (lf 40136872591368) (lf 1071986469458690218)) (node (node (lf 7969822190145161560200) (lf 12483436602) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538661720085) (lf 5704933395) (lf 9372026984762366017742)) (node (node (lf 10805829785) (lf 117660227125306) (lf 10805829785) (lf 10805829785)) (lf 855787295844221098) (lf 1024077) (lf 141304358887615))) (node (node (node (lf 1679533) (lf 3309887) (lf 1679533) (lf 1679533)) (lf 101716705222823) (lf 5570617411) (lf 1892455)) (node (node (lf 117108525703317) (lf 16107044869) (lf 117108525703317) (lf 117108525703317)) (lf 11879702695) (lf 1679437) (lf 139104396091627)) (node (node (lf 837756402579759250) (lf 16107315312) (lf 837756402579759250) (lf 837756402579759250)) (lf 846776247694688404) (lf 118761551593620) (lf 132507192074449)) (node (node (lf 12013854883) (lf 16643981384) (lf 12013854883) (lf 12013854883)) (lf 11658900734477227884572) (lf 69825364451415) (lf 17249050873)))) (node (node (node (node (lf 1335443) (lf 3293453) (lf 1335443) (lf 1335443)) (node (lf 125905424130211) (lf 125358956118106) (lf 125905424130211) (lf 125905424130211)) (lf 4228341807) (lf 6376005665)) (node (node (lf 1695919) (lf 3309923) (lf 1695919) (lf 1695919)) (lf 102816082665643) (lf 125908377182403) (lf 1071983720075411622)) (node (node (lf 711652314142883974) (lf 1105992) (lf 711652314142883974) (lf 711652314142883974)) (lf 132503030849705) (lf 7449862223) (lf 9298240007367613317292)) (node (node (lf 12684861589) (lf 139648178307096) (lf 12684861589) (lf 12684861589)) (lf 66524279119913) (lf 136903762043093) (lf 1851570))) (node (node (node (lf 319495) (lf 3195163) (lf 319495) (lf 319495)) (node (lf 3154452519) (lf 138553901154406) (lf 3154452519) (lf 3154452519)) (lf 12819341497) (lf 15504007331)) (node (node (lf 5570224147) (lf 1089543) (lf 5570224147) (lf 5570224147)) (lf 7315234859) (lf 98531217821735768159698950) (lf 1117024664621449384)) (node (node (lf 101715094462613) (lf 16644104312) (lf 101715094462613) (lf 101715094462613)) (lf 3959840787) (lf 5436448841) (lf 140203907735783)) (node (node (lf 10671579287) (lf 116560312827956) (lf 10671579287) (lf 10671579287)) (lf 279256166205636634) (lf 122060489179290) (lf 140754468831420))) (node (node (node (lf 368645) (lf 3244331) (lf 368645) (lf 368645)) (lf 22542605918217) (lf 17248428193) (lf 130307497681093)) (node (node (lf 46732801155093) (lf 14227767301) (lf 46732801155093) (lf 46732801155093)) (lf 15906349229) (lf 120410416455883) (lf 1941613)) (node (node (lf 50031738707987) (lf 14228267092) (lf 50031738707987) (lf 50031738707987)) (lf 270245118056103956) (lf 6107586627) (lf 9372026984762097385646)) (node (node (lf 2617548835) (lf 15704997946) (lf 2617548835) (lf 2617548835)) (lf 855786745484361882) (lf 12839492371139302883356) (lf 140754603065534))) (node (node (node (lf 647185) (lf 3227973) (lf 647185) (lf 647185)) (lf 101716705222821) (lf 15235326147) (lf 60480052543558)) (node (node (lf 7822122132367603810436) (lf 16912449541) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12819226795) (lf 7315497029) (lf 130307900350669)) (node (node (lf 1286173) (lf 16912621692) (lf 1286173) (lf 1286173)) (lf 4228276247) (lf 52232641470535) (lf 141303419347177)) (node (node (lf 8338730055520019054755) (lf 119860995244116) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12685107357) (lf 69825364418591) (lf 3162371))))) (node (node (node (node (node (lf 286727) (lf 3252619) (lf 286727) (lf 286727)) (node (lf 55528357404707) (lf 136353669906516) (lf 55528357404707) (lf 55528357404707)) (lf 139100906021037) (lf 140202699612367)) (node (node (lf 647199) (lf 3342673) (lf 647199) (lf 647199)) (lf 128105521225897) (lf 46734143692867) (lf 128108608643271)) (node (node (lf 1677910035) (lf 1105937) (lf 1677910035) (lf 1677910035)) (lf 8781505959783715651750) (lf 14027432133) (lf 132507057823949)) (node (node (lf 2214830101) (lf 102264782405656) (lf 2214830101) (lf 2214830101)) (lf 30789681332246) (lf 47834259308566) (lf 9445818464107210014928))) (node (node (node (lf 73733) (lf 3260687) (lf 73733) (lf 73733)) (node (lf 125905692598437) (lf 138553095848026) (lf 125905692598437) (lf 125905692598437)) (lf 8523341871) (lf 6778806339)) (node (node (lf 401425) (lf 3162479) (lf 401425) (lf 401425)) (lf 102816082649251) (lf 1026937276964839556) (lf 132506789404841)) (node (node (lf 18143619768341) (lf 14630469639) (lf 18143619768341) (lf 18143619768341)) (lf 16174686377) (lf 13893198023) (lf 69826572574799)) (node (node (lf 4228128799) (lf 117659019165736) (lf 4228128799) (lf 4228128799)) (lf 16711622837) (lf 119311374647448) (lf 136904835801273))) (node (node (node (lf 1630343) (lf 3277089) (lf 1630343) (lf 1630343)) (node (lf 6912598055) (lf 17047568510) (lf 6912598055) (lf 6912598055)) (lf 12819243169) (lf 59930162520133)) (node (node (lf 12013707411) (lf 1187973) (lf 12013707411) (lf 12013707411)) (lf 7315234853) (lf 963883583311200390) (lf 130307900334251)) (node (node (lf 119307817394325) (lf 10200743953) (lf 119307817394325) (lf 119307817394325)) (lf 12550824083) (lf 132505178595533) (lf 140203773485287)) (node (node (lf 14966841503) (lf 15704948788) (lf 14966841503) (lf 14966841503)) (lf 103916399648939) (lf 1024091) (lf 69826438225983))) (node (node (node (lf 1417361) (lf 3309873) (lf 1417361) (lf 1417361)) (lf 216195324652584968) (lf 1153025970560958624) (lf 128108474179749)) (node (node (lf 86321931657363) (lf 14630821978) (lf 86321931657363) (lf 86321931657363)) (lf 7449485359) (lf 120410416439491) (lf 68727060930605)) (node (node (lf 102814874558611) (lf 15301640209) (lf 102814874558611) (lf 102814874558611)) (lf 103915996995733) (lf 5704933397) (lf 508967238280806448)) (node (node (lf 6644129827) (lf 14227767368) (lf 6644129827) (lf 6644129827)) (lf 68723570860077) (lf 6376087583) (lf 141304359002361)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211529) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894308389) (lf 125358687682646) (lf 55528894308389) (lf 55528894308389)) (lf 16980091061) (lf 1144036915530088654)) (node (node (lf 1433745) (lf 3277139) (lf 1433745) (lf 1433745)) (lf 8560081976655523119240) (lf 55530505183301) (lf 131407143526567)) (node (node (lf 5838675991) (lf 11274616839) (lf 5838675991) (lf 5838675991)) (lf 11215841098488869093392) (lf 1695823) (lf 139104127590605)) (node (node (lf 237589) (lf 119856968712216) (lf 237589) (lf 237589)) (lf 3825639465) (lf 119311441649815) (lf 9445818464106941382832))) (node (node (node (lf 1122437) (lf 3195157) (lf 1122437) (lf 1122437)) (node (lf 8412490009117514285188) (lf 131956697071716) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12819325087) (lf 13060754226330580041762)) (node (node (lf 1450129) (lf 3309935) (lf 1450129) (lf 1450129)) (lf 837765199746654370) (lf 47834058006599) (lf 136904835899561)) (node (node (lf 18143619751945) (lf 15435874311) (lf 18143619751945) (lf 18143619751945)) (lf 3959857203) (lf 16040714439) (lf 13503521126143398363182)) (node (node (lf 4228112407) (lf 15704850472) (lf 4228112407) (lf 4228112407)) (lf 12416524441) (lf 6376087635) (lf 136904768684216))) (node (node (node (lf 79791760533807327459983364) (lf 3227941) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005338443943) (lf 138555109113976) (lf 127005338443943) (lf 127005338443943)) (lf 12685090977) (lf 59380406698052)) (node (node (lf 801725406134829203) (lf 11275378728) (lf 801725406134829203) (lf 801725406134829203)) (lf 12684992683) (lf 44535120437257) (lf 131407411765419)) (node (node (lf 7969822190145161576596) (lf 12080021521) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 29140480991253) (lf 5839167571) (lf 140203773485231)) (node (node (lf 2214830105) (lf 139650057355316) (lf 2214830105) (lf 2214830105)) (lf 105015911276699) (lf 696397) (lf 69826371108926))) (node (node (node (lf 1679493) (lf 3277117) (lf 1679493) (lf 1679493)) (lf 97318121824421) (lf 5570601027) (lf 1044961022799544484)) (node (node (lf 117108525670547) (lf 15436128358) (lf 117108525670547) (lf 117108525670547)) (lf 7449468967) (lf 981897982156300482) (lf 13429788193594314162220)) (node (node (lf 120407194820755) (lf 1916945) (lf 120407194820755) (lf 120407194820755)) (lf 846777897163571364) (lf 119311307415701) (lf 141303419363565)) (node (node (lf 12013838499) (lf 15435874376) (lf 12013838499) (lf 12013838499)) (lf 11658617006051033448476) (lf 8523604047) (lf 17249067257)))) (node (node (node (node (lf 1204359) (lf 3195149) (lf 1204359) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 136353804124246) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 139100905971869) (lf 1144036915261587614)) (node (node (lf 1695879) (lf 3162463) (lf 1695879) (lf 1695879)) (lf 1400875) (lf 97926681115943859833552900) (lf 8781695141208057757862)) (node (node (lf 118207768879251) (lf 12482723847) (lf 118207768879251) (lf 118207768879251)) (lf 11879702701) (lf 7449731147) (lf 8855504637150434525356)) (node (node (lf 12684861595) (lf 131951596797976) (lf 12684861595) (lf 12684861595)) (lf 8120639529) (lf 118761685827734) (lf 679987))) (node (node (node (lf 1105927) (lf 3227927) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 15705358438) (lf 1368103) (lf 1368103)) (lf 140200551866543) (lf 15369789603)) (node (node (lf 1812111379) (lf 3219847) (lf 1812111379) (lf 1812111379)) (lf 3288703019) (lf 56630687948871) (lf 1080992019110461608)) (node (node (lf 252219172996694024) (lf 16107044871) (lf 252219172996694024) (lf 252219172996694024)) (lf 417827) (lf 5436465225) (lf 140203907735787)) (node (node (lf 10805829783) (lf 139649252048936) (lf 10805829783) (lf 10805829783)) (lf 1116994424494424216) (lf 122610245001371) (lf 8389492796))) (node (node (node (lf 237585) (lf 3309863) (lf 237585) (lf 237585)) (lf 1035923583015338118) (lf 17248526497) (lf 130307766132963)) (node (node (lf 46732801122323) (lf 12483338298) (lf 46732801122323) (lf 46732801122323)) (lf 15906250925) (lf 43985364631560) (lf 1071986469458493610)) (node (node (lf 1269787) (lf 589841) (lf 1269787) (lf 1269787)) (lf 270246767524986916) (lf 6107619411) (lf 9372026984762366017710)) (node (node (lf 10805813401) (lf 119859250413626) (lf 10805813401) (lf 10805813401)) (lf 855787295844221082) (lf 1024029) (lf 141304358756543))) (node (node (node (lf 918828892453732484) (lf 3350935) (lf 918828892453732484) (lf 918828892453732484)) (lf 128104984289447) (lf 6644359235) (lf 61029808365607)) (node (node (lf 117110136316053) (lf 16107217008) (lf 117110136316053) (lf 117110136316053)) (lf 12819243183) (lf 663629) (lf 132507057873101)) (node (node (lf 981871590655615122) (lf 16643981329) (lf 981871590655615122) (lf 981871590655615122)) (lf 846777897163456660) (lf 14295793812) (lf 132507192074417)) (node (node (lf 15235080355) (lf 16912449608) (lf 15235080355) (lf 15235080355)) (lf 11658900734476825231388) (lf 69825364451407) (lf 17249050865)))) (node (node (node (node (lf 1597587) (lf 3326221) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 126458467762266) (lf 99517413499043) (lf 99517413499043)) (lf 4228341791) (lf 663585)) (node (node (lf 927837191354318982) (lf 3178861) (lf 927837191354318982) (lf 927837191354318982)) (lf 129204361732267) (lf 125908377247941) (lf 132506789404901)) (node (node (lf 963853893275631750) (lf 14227767303) (lf 963853893275631750) (lf 963853893275631750)) (lf 16174686383) (lf 14027448523) (lf 1957999)) (node (node (lf 846764701413228692) (lf 98967321215016) (lf 846764701413228692) (lf 846764701413228692)) (lf 66524279119897) (lf 119311441764505) (lf 2039929))) (node (node (node (lf 581639) (lf 3277083) (lf 581639) (lf 581639)) (node (lf 56628003282983) (lf 139653412798566) (lf 56628003282983) (lf 56628003282983)) (lf 12819341489) (lf 15772442819)) (node (node (lf 5570256915) (lf 1106053) (lf 5570256915) (lf 5570256915)) (lf 3288703013) (lf 118211393151171) (lf 131407546245347)) (node (node (lf 119307280507029) (lf 16912449543) (lf 119307280507029) (lf 119307280507029)) (lf 12550840499) (lf 62127843418185) (lf 132507192058063)) (node (node (lf 12819095707) (lf 117659824472116) (lf 12819095707) (lf 12819095707)) (lf 279256166205571098) (lf 14698496154) (lf 17181941948))) (node (node (node (lf 368669) (lf 3309867) (lf 368669) (lf 368669)) (lf 26940786663433) (lf 855787295642878112) (lf 130307497681061)) (node (node (lf 46732801187861) (lf 14228168788) (lf 46732801187861) (lf 46732801187861)) (lf 8707709976289488486564) (lf 129206509478091) (lf 68727060930661)) (node (node (lf 10404224882845128286226) (lf 14362001425) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 270246767524872212) (lf 6107586579) (lf 9372022478413690945710)) (node (node (lf 2885984291) (lf 131953878499386) (lf 2885984291) (lf 2885984291)) (lf 1548349) (lf 1826911) (lf 140754602934462))) (node (node (node (lf 253959) (lf 3342661) (lf 253959) (lf 253959)) (lf 97318121808009) (lf 13624729795) (lf 60480052543526)) (node (node (lf 7822230218758660702340) (lf 16912523388) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16040452267) (lf 893005) (lf 130307900350637)) (node (node (lf 2214830107) (lf 17046683665) (lf 2214830107) (lf 2214830107)) (lf 3422871575) (lf 52232641470487) (lf 132507057856689)) (node (node (lf 1351717) (lf 125358553464916) (lf 1351717) (lf 1351717)) (lf 16980091067) (lf 105785658223678075989245982) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0xe47081cb118622ec01288ed100e23d446c800300a623341d183270d4e119c14984330fc5000e5668b11047a000a578c1cb07322e245788807119a23d441583df07f20ef446a426391a22c04131482b87462c2a131c0270052134c47c839911c2041409c81cb04c620ac3e642638056009c20d8381084223541fc846508c60c241d18262912f22d444b4b0189a623e446888e1020a2c0447e87eb0fee240447a83990052009c09c882b0f9a1f24210872111aa23b44788b2f867e2a1a580cb2f12021fc45804b8b867e0fe41b74af187322e24466832b0f2a0cd45784b8984822c42597c8d10f8a009c01484d311f20e6409c81cb0f66041401587fb10561f3420d8381084223541fc8b2f16b70e8c193845e905700b401385df0c3a166c2548b5a9017022c405882a89a7043c2694b8787ca0ef25c0c5430c412df63cd86d489a723840828b7d09a60e343d58b8111a20e6c4668b2b0d5e2e165c288ec97032e042ce88dd0ba22dc447e4b8595f223a25c0c38d0f592df64708b7d1702167446e802b0052174447e87bf07be103c1af88d097071e5c2b64b8196fa00ac0148b4b16362342582cb0511c92dfe23c84c896fb238408284d38fea1fe447e88f509a616745a844d391b2150c01680270b2e12a42694b7b8a862de62ef862096ef10143e04b7582e60f725b9c70700ed2dc620787be96df1bcc3c54b6d8e561f22096c10f02592d563858b5496d71c845b4c6250cf92d9e312868096cb2ce446e4b638c4a1c8433f4b618bd61f325afc60b16bb1d443ed4b5b89a62362581c7dd16061f7a5acc301013d2bd635287a8825b23840968029004e2bd41bd813896af17bc3108b4f8a2a1f225a5c3a70f592bd65a7812d005a009c5a5838d072a0e6446688f90f561ac457a4b558e1a01da5a9c3b10f5d2d3e09681050052009c5a789010fde23e41cc8138969f2d2c1cc88f90fea23f45a78b518ba223725a7cabf169b177c3e64b4b8052009c09c483b916a20ea5a4c7cd0a3a1f2a5a3c3df0f7d2d1619f83d6907b22dc41e412d821e04b25a1c6df15892d062c1851b0f912cfe39387c884c7098c4664b3d880a0f5a59dc36b0ce12ce601680290a9e15b259bc601166b13ac2e04b33893215c2598c71100ed2cbe13488cc965b1fbc595c6a9161b0ec43d5480795fe2362096cb0d025a23821bfc73d0fb904b6096837f162223341be802b0052201c20d8157165a24042108b2a965b106c0ab8b1716522392595ca6511a92ca61d181cb1656118c2078b2896571fac594c5c711f92c9e2ce87ae964b16743d64b238b3a2c8635087ae963f0e9c3d54b1d805600a458dc32d06b52c662188a64962f180c2dd4b0d86fe04b45864b158bca1f32589c5df0b292c3658688cd162300ac0138268961f18142cd4b0d87060cac3ca832d066a2344578c8d507460fe457888e904520dba585c32708d11f8e46188bb0fc6182c306809e8fc7230c45d859b098a1a4404f84350fc52c261d88b07864e0a4a582c6030fbd2c0e3068745013d201e1ad88d08cf3104403b437f900e04b41bf86789603236447a8aff805a009c5794afd8fea1eb257dc3ab0f5d19e6092867895ef1c843e54679919a08dc46188bb005600a4012867915ee23b41ad88d107462be4474822900a60a4257cc62515e12bde016802711b2135425486990c4618c457888e88cf32334016802715ee23b446c84d509b219e42a18af111ea1ab44744af7805a009c3538af591b223d4579c54309b12bc6016802b0ca52bbe301859a95db12c433e4aeb8c4a194a574c8b310a9201e087880695cf1fac3dd4ae5865e2b8e015802906b52b4635087a891831c9c3e54807835608f41208ad0800723040168027000622e44034ae18df61ef256fc4b70b06147433e4add874e2b6e3fc87aa95b300ac013826c910722cc4414ad381162b4c4114ad78966135256ac5570be612dc2c14ad39006216c14c4ad1918200b40138003117223645668807811620944038883097a1352566c02d004e2b32567c40f08d12b3626a851109b12b2e19783e506ad2b26196838f06b52b1e2488652958b18943284ac38dca1b9c0314ac1893e15bc1ba840d081601da55fc59d0b292af6337866d0a161c2403b4abb8cde19b428584a0956314bc5584ab98ea614bc04f4ab7855a1b6a55ac24d0d521a62559c7350db52ac6182809e955f1fb43ed4aad82d605cc0b88aad00460a84153807709ba027a556c16b02e213842738077053a027a555c50505a201da554c5050b7d2a9e28287ba954b0f242dd4aa3887210dc04f4aa18e861fa43ed4a9f8226044452f4a9d86ae2a6e0ff86709533032c3ce4a97887218343f24a9581a20d6a549c3d7038e16ea548c1730b752a3e0878384951b09041c14a8b8d861f4c3de4a898c12181c04f4a878c721e72542c801001d2a0e338866b0d5e08b2536c00f042229b2540c40914d529fe1a28347004529f636a86db05ba141403b4a7b8e9e1d3404f4a79904629de0318a759006205a3fec7fd001d29ce31f84ed0db129c636d863f0c82008a537c00f14db018c3fe88b5102929ae381870100ed29a62758a678c0e16e2532c33f07f20f5a531c4210f952986273848294bf09141238a5d801e022c40088b71045296e4018a599046022a52bc47d08f61b4a52ac031018a06540ba808d00ed) (ReplayFast.packedGroup 6 0x10a42fe87cc9a6f131c290852f0f1534d62f486211a6714442c14d3186e60dbc0ce80fc95772aec697c0350cdd30be2848548960730bc5818915081e2ff437a89349a430cac3ce4c098d62300a581cd2118121fb458184331812348421a809e9a5b08743364b59808a2d62695c7451a5310dc3ee4d218c162a82617c7ed185e2ff437a8c091a41348e022830104a534866938d210fbe2a8421a8d229a4f1d14692c4330fb93486306860b1a45346e01880350ae930be6908d1b0e8a1d0c39b8c09185e1834691c935013d30be3f68c090e861d1419683df0fbe10f421a87ab013e1aac488892d071e30ba690c7ed1a3f1ac45864d1b98121fb43ed87dd0c16183468d4d1d8b3a15ca68dc4330826027c45f8b550f7530263f68c089547027c551860d0fbd346649e809e9a2f070c2cd4d158e6e280a689c625146d34460cb85be9a1f22d44104d0d88f613c2685c031033a2d52684c031006a15da683c4310fc9341639e8cda914f22d44534d03865e0d5a613c7eb184d3406371865099ff1f9c3ed4cfd8fda1ea267dc7f90f2133e6259895898e718946394cf784821a0a67ac6f312e133ce3d48c25984a1eaa5edc8c712122f6a5b7c0b1015e1cd45b74ce58e8e3392678c3d30f3933be207837499db083c5644ceb8fde1f7a674c7ef0f59339e3fc8af499cb1fbc3ed4ce38ff22d2a66fc0b1015e1b7466f4c77883631da670c0f106e1337e4b887350f193376082859a99b71fc43ed4cd98da20f7266bc72119ab25b4669c63912e133463f587de999f08a41454ccd811a0194665c0cd02e9332600f84c3023a166a663c7470fb5331631286df14b5330e38f86d499831c7c3b14cbf918e24245ed879c997b0ebc22f4c19871a0e6460c4cbb823a2ef465cc0c907ad31c6638835a996f1ea43d68cb587621ada644c0b1015e32225f7c0af015a2fba659c6250f3132c60a68948990f02c405786dd190e1e2a657c24d0d2932b638f87ca99570cfc2694ca983de19c2653c4b3194b150c2684ca3867e1e72650c08f012218cc3188758993f0d0c3ce4c9d812201a401081ed09de1b6264dc6ab0f2132662f287c8992f18c411486a30cdd32562598b6899271bec4b84acf815e02b41d38ace99231a8c3354c8f87021a0a646c8250115322e34f866a984f0e4c613895099131c7c614878c990f1cd44b84c858aae17846064c838d5a2532640c08b104e22b442381d098ff10843e64c7d8e8e25c263dc08d121203dc078811c98f31cdc3f24c77820a0e1263ac4ed14e60f4c2e04c738dbe193a638c20f1299315605680ab075a168c62a4c6f815e02b422f87d708d131b61c9895098d31b74634878c98d71b6c4b84c698e6e25c2633c091011a185a632c62517c1318e3ca867e98c30234484813d0186047262fca6512a931763ae86d298b7106c1ef845e98b302b4055838d07260e644a8894918af167c62ac0f702a9314e39087c8956f190455b4c51865a0d5a627c41b0fb931362548c06988b03446224c4b8e3e1f72624c0f106e9311e3f48c08988b12142ba4c43983e1e72620c20f158930fe36683dc987b16845a74c3b8d4a1e3a61cc71f0f9130de36e864e986b03741ad4c338c4a30c6120867e985f083c1ab4c2d982e1192615c6390da530a637a8970984f02bc056838d159d30961d985a69847019c46381ef045930863198970983f007400f8642983b2a1c4b84c1b84822532604cc0912e130660a98948982f106c3e64c1587f210ea609c3a712a130462a78c0c981f1b644b84c0d821e1612605c43d0f59302605880af0e6e1bd43c64c078e3e19f2602c3df0f81300e1d587aa980306c43104bff839a18825fec7e90f792fee3f487ba97f317ac3e44bf7821e25225fac49115e52fce2a1876a97e312cc3404bef883610842328bed87fe25525f5c48f0c9d2fa62ac87fc97cf02b4055808d121203dc1b9814b0686048a5f2c4850aed2f8e36e87c097c309043404bdf8ada174c5eec5530aaa29ba5edc3410686008a5e6c59d12b212444ae4a85871a0e1c1968bcc900322dc4004803900612345424a7994f2022a5ecc2bf0ed52f5e087858697ab043c1c34bd38a861d8a5e8c32d07092f3e06c8358979b0e8c4a84bcb920a230c05081070216297a5e4c5df0b752f1e40a8062978b10c42324a5b8922193a3ffca5b102d1ff63ff87fc978712cc2c14bc181ba0d625dfc08b0e5e20a444c88ae8e1b1fdc3864bbd8196047233cc4130cf12eee28485070cd52ee63a082510d292ede3ed87df086a2ac25cdc4c517352ed63a0878e97631eec387871117612ece318866e8e1b1eec386870b176301dc5d7c4130f7d2eb61cd804b02712eae50d859d14152ea6295851f0f1d2e9e2078370974b167c2cb4ba3848209a25d0c32708c12e7e1908294973b167c5c74b9b8e7e1a4a5ccc6dd0cd52e5e23c8570972b08dc34e4b9388422d825c8c02d004e2b5a5c7c0f70ae52e3625482370d352e2631182370d292d3e1d687ac965318e43494b1191ba2c2e59c88e0960b1cdc5574b018396054a001c10f000521ce41388ad10e52bc611486ad0cd921b645b886c8fc712cc33e44d38c661e72131c173019d000e00184d311f20e7c58e412d8a262d3a001c10509a623e4468810b160204b41318901004e00a41cc88e1027204940018b8915e2233420d8b291609)) (q (ReplayFast.packedGroup 6 0x257446f85c713fa35dc53283d503aa2ab42dc86011b0d35363ff8ac294ff18e434e48259a9a279c53f83af13160e8c4de84511049355606c83ed06b120962a188251b5521562138a78904b150c196838d12b6247c38f87290e421c9c5008a030c7237340e6808b104a22cc42a8d550d2a1a4c11b84a9070e04ac26b4d5594020cb41c68259123e09e4351869d13fe12a426b812b025e0e1c1ad8209049135364f38a7f075e262c1d189bd065a0e341dc895b123e282c2a18d4d13f6043c1c2838705da21ce6aa85ed0bd221ca6aac6210b12073425788729a9b279c2a18a7f075e115c2d587eb1412262c1d189bd065a0e3412c895b11ba36a46a68d6d0ed21d8c3f282c314061d1c5008daf1b12091c6b94d53831e0d62544cc0d0f2e0e1a53fca891416115c4f38a7f13f61d843fd85430bd60ffc6e74a7f9512282c6c289e71ae228241ff85431b5624844ae88df0e3e1c845008a030c721a4c6e68695098a130c0e58d951aaa027c53f8d529ba307b41ea4d8593ce2a245058d7114120ffc2a18d851b5736ac3b14d8593ce150c1ff8d8513f617ac6e7c6210396117c1848be30ed536163908a01140618e438f89e70a8624844ae88df1b9a072c22f8309063609dc3b5869d0dba13142618b7d013e29fc6c24d539aa60f5a6e6c92112ba237c31085df0bca27f42dc85bb09da2ab453f8d569ae32a2422b8d70903b018c44c881c9b97155c2c14d8587ae0ab46a9c16d00452a264f387eb141229ec4fd8a891a9f256c46e891f0e3e280c3a38a0109661a0c33e8d590f2618ac2c185e9153d2a2622b8a0713ce150c12c892112ba1f942ef86210b8e072c4fe8a890636354c6a78d8494f7115c50389e70a860964490895b11ba25746b687e50e3e1d8c3b486df0dce1b941848a0313fe1d1c53d8cbb140226f46c4832d0726372c1ef8357042a214444c881d0bae018a6e5c45f03aa06dc6b1c5ab0b2914263c485090f1d115e1d88d6308ae1eaa6e4c1bb08cd115e6b1845713f6279c35786a90d6227fc5008a05096637245b58a0a9b9336fc50486df0fba36e638f8bd29ac7115c4fd87ef14162fe43f78a0b08ae27ec4f387f9140a0ec438f87211402280c35486390d261a5411b824f194626f46e1898b1b72358a6e1c32d021e36ee1c883869b73257446f83fd14fa0f1c3ce4d638c721fe450285431242257446f8db90c72130423f809f0da6075436e845f06121daa22bc3b108ae358c4f38dbb08ae0ec46df8a091ac2370c4ff4dc78952164a6e1c5431b7936fe1ff87be88af36ec1d889e70ff21fd45028a090a8636fc4de8dc30b421e844c583911b8e2804490895d11be014c4de832d08ae0f7c22a82951af307fc1ab44579242257446f805313ce150c22b83090ed1115e1498d7708be093c3cd8a7f08ae130c349859b037635e26e3c9e70a8624844ae88df0cea370c2d087a100a61da43b183090dba1b7c5018293052a27fc31981eb09a6089c541825714fe0c0c52b4dc587d617540314dc39b7a27fc6e0c6af0f5d36fe3fa8a090ff228141d88cbb13fe36f636f87629b770ec44ae88df0e3e36ec6de8a050d620c9c3c484610f1e0ff41fd850900ed36f638f87dd14161c845958a009b771c7c49088df0fde1fe45058a050e42280450186a90c721a4c2618db994fe1e7266eccdd070d36de23a867c9b6b18944ff4db3901e2006400800e9b63177c2cd4d739ae60c3c45b88629b5f0e1c3418105095216626b9c6e71ae536166c283069a9b1c7c6a64a75861e018c53a886296fb2df41ea4dad80c6125440c887d916621f26d5cc9913fa24844ae88df0dba280c6d58d7b0b722ab42dd4dab87aa29cc53f4da9871a0e8c4de832d04b2256c46e87eb14121b7c6a6871f0f6e1d943b183ed07d615040318817116e218c1878da785ca0b8c1c14d4d9a9a1f926d2c3df1b4703441ac4da1916e21ea6cfca091b3b0ffc3de4d9b818a06540804d9983da08ca6cbc1cb08bd36560fa81f307a9364e25486929b23043c4c54d8f8e8e1f926c6c71f0fc9362e11b83869b130914316867e9b0f027c6c2c2ab1405360e391872510e7022c439842a9b03141438c4d7f83fe0a526bec2ad07a935ee2ef87c89af314c404f4d7787ae359c22f4d75867e0f526b9c817109a2b0c10a80d906b532ee1148b8a88af06dc22b8cba99730d1c65c4d718ec21ecc3fd4d6f8c061f926b6c6031ad7171c4fe4d69872626f26b3c1b5032607626b2c1cb0c4135666ac867c9ac7281435887aa9ac31abc3d54d5f87be1eda6aec4e90905356e2ab89fc9ab31e4c2c34d5787ba0f540cb8a7c9aab0bd417d845f07fa29f26a9c38d072626f46a8c3f908bd353e4d2824f14020bec18182371a9e282c3908d509a9f26941278a0105f60c0c170823712b6237448f8d510e46353c4fd84b30d02135c3c987950b0e2f5c1c181af009a022c687880c9a9f0c0c1808d4f0fc935463b1867f0dba188c36a8a029a9f1c7c490895d0c1a182c04f83010fba353630189fd0b8e1fac5044b738dba1daa38ac70916e51c4e38980750e29352e187808b1a1e2182440c8b51101352632886550c4e12526a3c33508420ef26a2c07300e21c5a6a1c7bf1a8316ec2dc82dd032e2a9c03b4d3f8966162269ec81b115a211c40a88b510421f343e482f10852022c5ab851b03a234ee08785889a73) (ReplayFast.packedGroup 6 0x1582045c8290115206e413808a80c7207c03148199032018a404c81b00c5003e404800e900b20140074ac1806a2b026c1c7211b052a7e01d8a9e94bf00f452f4d37808e34da621c0cd1885332600d8cc8976f011c5db48158c66205264ec1f119392c363578b0c967b0cfc59e4bb98c7a2ee26d4c39316392ae60238ab8822b00ec08a4311814e0c42559c63915650c4e053831283a302940e840e38052038a072c02901c90c3e053830e842f00ac10b42138056084a10ac02b0429092601e8248897300fc25c44bd807e12f225dc03f097512560168494892f00b424b4ab58c7a2ad2027c027009d0136013804c8a8b02a42a24051804e0142070c02901c136661668d989b3b1fd46ce4d9f874e2e2a65dc3a319752b3e3fa8ace985f02c46174b6f8d3e2dba5bfc04716fd2ef60218bbc8a9702c42a544c7808e131a265c0470995132602384c8894b00d42524055808201522a6c0b10a991526058854881f700c407d40ff806203fa07ec03101f904060188100865302bc19440538082014a0ecc0ad03b12ac60238ab0823b010c08e41218086048208fc043023d0956022825484a7011412941238086048a250c0350941040e0188102846b00cc11a4257808a095a251c0350945129e01a84a6846700cc119422f806608ba118c033046108b6019822c9acf02b46b34d9b8062366a686c5031a19362e31986fd0cd936163fb8dbe9aef13ac2dc4d4f898a1a726a6c6f50f7934f60eb84689a2b14c4291878e8a4b1e2429287909a1f106c3e54c4b846e0e0a538c4eb0c721d24369427584ea10c4505892112ba10b4217809f0836237c3e58b610f9a1c7c4fd85e5140627f42758b3707a205cc5384b7987222a3a561c4270f952ab611b84a90d312a8e113829490f71b242df4855844e19b2412c19308c52086457872e902b1bf436985030cd513360e083d688af155c4fd42759042215413a8a05064e115c50389e7104a0ebc4c583a3137a0e342668815140921566df8a08902f1bdc37c807684eb279c41283af074626f41c6882104b209d440b47ff854a0f5213ac9e7104a1334410871f0e42280450186390ffe282442a828704ea1a5242ac3ff08ca072c2a18dcc8fff133441283a3137a256c46e891f0e4e1ca45518d710ffe35da412c457140e133441089e712b6237448f895d11be2094502832708c2119c1ef83f907fe0ff41fd81cb137a282403b832d072621ec1ab87b709ea0b1c6b885d70f962d5c42a48739a1e022a412c457140e279c266882112b6237448f8543104a26f4196839310e61d8c3b483091b4e118423383ff0396282431085ef154521ce4f38543099a20844ad88dd123e1c7c39487210e4e2804501863910e60c243b586dd1b3e2a8e6b885d71a9921ce23381cb1b99209626688211242257446f83f908c2118c184831b06421da43b58a650e3e1c8436e81b503262804501809f00ee18e426f86d290470b4415844cd93ce282c41183af13160e8c4de838d10420cb4625892112ba237c02983b904b2256c48f8817140a0c9c41289fb021e0e141c382ed046e21cc26683df06ae07fc14786a7140229ee2598d58899b11940e587df026e177c2668588904b1f7c695860b1545205e196898b12b623742a187630ed21b741618da7061e218c45b88171b3e355456148239042279c41183ff14122ab436e8825140a0c9c23381cb1a2a1f843c685df0a6a1882412c9e708ae281c410882307fe282455686dd104a26f4196839307be0d5c0ff83fb12ba237c1fe807714f61b7c4fd89ff1406353c31986d30a0619c2556c9e710422ab450283271abe1182556c54317e61d8c184871f08ce1f840e58b78904b20844f383f9104711842318309064e072c50285430ed2188438f85df0fc1208622b8a0713ce209450283270fe21fdc5058a09155a0e341d783a3131626f440ac8150bae0cb46b8895b11ba247c41187cb0f92109c2f7882090470cb46b88a0510f6208c28a851b09ae1ed4097835890470cb46b985d712b6237448f88218116208c45b88171b5d20566b8895b11ba247c6bb8815116a208469e87cb0f92109c2f7808a9a7b23744ad8d77102a22d4410832d1ae2247c38f887b1ae6187c045872b0a36280426b8a030d4e18e40958d8b0d292ab622b8a07104a28143fb8a090fe2282c4ad88dd123e2ab44fd85eb0bae34f46c289bd065a0e4c6e24d85904a28143f88a0b0fee28244f38aad13f62d84213895b123e17ac2eb8d3d17f235c446e83f916b632ec0e589ff16ae18846c2808b0a7a1edc414806311320b144578ac50e5d2ab622b8a07104a28143f88a0b0fee28246b8895b11ba247c6d487cb0f92109c2f7808b104622dc40b8aad137a0cb41c985d71b8b35dc6d7c5d50f6a018c6d5c2c706ad36a622b8a07104a28143f88a0b0fee28244f38d71064e256c46e891f155a26f419683931ae6175c43d81cb08be0f7c3db835906ae175430f82c700c6205440d88b5115a2084423808b03a2146c09784d690f7175c19683931ae61c7c6b8825912b6237448f8b570116208c41088b7116a205c43d880d1aee1b746c289ff0d5a1e2c29a86210f8e17543da8d87070a0d64094804c9b0f135c26c846d092d361637486eb00c535de3db83ed1b8935ce17882ef070535c62148d6d8be21f32556c32707f22d6c19f83f91242))) (q (q (ReplayFast.packedGroup 6 0x3a22777c20f1a053bb636e8ee7890a1952741c20f0ca939de6848e769a233a0c6888a09136a294c63f85df0bd6286455f81051dcd3bae5258ed514793b9e1c7832f1d35350e5258721147934461dc8d1113022a9c5054d119a22397a6a0c7bf1a821eea688c32f07721efc5538ee71a212a9e3df87bb05ba34246a18aa70df61c3c03b8197033a16fc2bb8ee98a523432688c96117de2d82553c7bf0f760b746848d431a22067403b8aa70b7e03147084d1185ba34242bb850b094601dc23d8d109dcf0f7c2ce8d1d0f5a3b96068838d06b13b8e315862d14b93b8639a86929dbf1bec5234edd8ba6173c53b4edb873a3abe1978eae9db30d6c2b4c7930ad2194a76bc5c514ed3b563908a629da708041058bdc9da3154c2aa87fc9cc316847304ecf9352170c4d24ecd8dba2fca75fc55f10093a0e75f8e8318fd3b2e3298a5909fa29da764c6ef00c62292741c5e51d053b1e23684bc9d8b0d6c0688d1c9d8716743d44ec192d624bc53c4ebf9cda294a622c653188a0d6a75ec55d0f313aee11f823b14b93ae60e6887310f13ade0e584649d6b07fc3364eb38cde19ac758c2db04592eee5dd85489d5f0f8410583569d5b179463f4eab9482150c4f84ea99412170c5134ea78b86280a752c5c314093a8e5258c5314793a8637d87ba9d3f1aac3364e9d87661ec274dc42107093a6629784c69d2f27c446d89591cb93a56520897511ee3972749c6310d421a4a748c49d09053a3e318866a9d1b14842a44e8b86161da2744c9691cba28b2742c8e31d093a06212842314f125962ab879891cf239c4b28e809d0f23ec4bc8e5d14853a164b08e5d14253a0e4738965144e3a0672e8a209cff1a943d54e7d939a39ee4a888d31cba271a0aec15d14dd39e64678e77929a39744d74e758b463982739c831103139c627f8bc69cdf150c26b4e6d9206260472e8a469cd702a405286209cd30cb43cc4e6792ca006c00b80191131396e72d89fe9ccb0cd43cc4e63865e1e62730c3b30f593926724815e9cbf237c4ae8a031cbb1eec3df841314d5396e2e18a1c9cb320dc6464e578dba1eea72ac1d11012211a729c32f0f320d6c68186270c52037c06b83e10ffa173c5e34e51938217844df4e4f8b86275a726ca0b1c97170c5144e49907a2962723cb570b9e29e2722c3970726267a721ce430bca17ac5064e43943617845144e41866a0e0a71fc29f0dad38f62e38a249c77182c306801a9aaf0ab46ab4e398a8214ec53c4e378b0a043c4ca4e3581f210341b84e3387320e5c4c14e318742012c1364e2f8b8e28a2716c091011a1852715c1bb03b138a638a8077093e19c2713c2ff060607f2712c2510d39388e15688170da9388640b86d29c3f02742948e1d8db624841574e1b8a5a14a42414e19808e010c2cb4121838a048270bcc7f13b93856291854a9c27171c5104e11838205d26f8cdf11481383e04c86149a5f00cc6974e0d8a86382e02584d69c1328d44db8c65147d381e30785310c2a02640e2875d0d12165a702c5310eba380e04c86169c0300cc01883729bff1904309c3410f39183e309809b0c1d37f604b80930c2d37ee3b9877d0da537e631f879c9bef18ec3494df586821e740f8836e9be70dc41bb8341045d015605580549be31b7c5164def8c66127427685770da624842df86fd14a937b60088013069137ae2e38a1c9bd3007417d82af00ce005a6f3c10f131d37962e38a0c9bc700840fc84ef0db5378631f86410045377e48c87b707ca37762e389c09bb70ca416b8dd985961b526ebc5c71131375623d84991b3124e600e83431271374e35e86949b9f00cc01883769b9b011c022869c9b8b1e643408daf8b020e1a6ccc6d312421c724a2c6d5128319c448ec1ed123924f61078aca927303c449ac37306e20b64117493189da1394496c4a30ae124a6319849d124b13b424149218da60b4436d491d859a08b248cc5c713ad24561068ac4804723dc011491191c62452486c8df122123fe47f890c921323ec48449079206241a45dc8f3117522de46d88b6916b234c45a48b3919622ca456c8ef1159228647588a0913b233c44e489b91ae226a44cc8e71131027e463809e9127231c449488f918a223a020c02f008100de45e803690ef009443b48bf8066366202ac02f00a9014e0178052809f028c027404d81460132028c0a300a1013e01c804e809b00e402640518072014204fc8bf013d006e00d809e8033006404f4017802e027a011c93900452456492802292232484011490d9282008a484c93d0045241e4a28022917724d401148b7923a008a45ac915004522ce4868022915b24c401148a1925a008a44ec9110045226e48c8022913324a401148939212008a447c9070045025604a80228127024c0114047808e008a022c045004501060208022806f00dc01148779176008a04bc0970045010e021802280c721dc031486990ee21a2045c8990115212644c884890272264409481b915a206a404c8ad1011003e456800e90cb22b4432481f9166207a402c8b31009213e459884e906f22cc41b4831916620c2408c8b3102118be45b862e905322dc414488d916e2282445c8b71125216e45b885a909b22dc426482f916e20ba413c8b5104d216645a88588c5f226c3174889913a18ba2b0c88f0ac120a64458560904f22242b0481f911a) (ReplayFast.packedGroup 6 0x2b4e2f785f10bbe0cbc785895b123e281c1ce8edb0b76055c2108a631c8235cc1e1823915a53c2e30c85eb0bbe0cbc78580a312ee257c1ce8421070a04142cd8f8992ae3e1e25484d69e1717ac2f785f11f0e293c47c893b08420e3c5318f0b07c23b743fb8a590e522922788c5ef0be23cbc2118f109f0f0cbc2108e47007600f41c54e47873a2b947234f8584020d6a7c1c6fb0ce12f3e19783e3179d3c5e78b83ba9e2303741cd85ef0be20cbc79780811e220d6a797c0dd07363b6c5728f0d007600e409a4f17852e1b52723c39d1c8e3c5a6eec39d1a210cf63e38a6283030604797833d1bb93e061f387b7057a0eea7bfcf731a8d3a2e3948e8a9d3710942118a58867b3cbc0c089cf0ba226f419e8e9b18fd3df6096851b09ad3a6e2ef85eb0c3626fc2ce8abf1a3a1eb408280d1071a04f40998984922b1bac48a43bf866a3a6a19ecf2f139606044e78f7d18fe267c2d6894f122623442f885ef0baa175c21087cb1efe296441e8a7707ce1edc15e83bb077e0cf40b04f7f87420b9c177826b009626ea7bec985139617444de8c7f1ef7177c2f589bf0b3e391419a8421070a04142ca4f798a0215227bbc951002e006c00c88b49e5f06047978e2f1e5e06047bb838f1eeb3cbc0c08f751eef171c4d44f759e5e060421085c71eab23944b18f549e5b258c4728f2c9ecb171c2e889fc9ebb28043908a049e5f3cbc4db838f1e5e26dc2d681811eca3d727b9c1ab017605827aec3e50bae25fc48085d51d5e207442f8d0304020cbc1de83bb1eba3ce27b8c3e5065e0d6475785d712fe24042ea881910620ef44fc8f39016e06ac0d180e3009604da7b2cf2f030226dc2d683e50bae17547b24f6f896633da7b6c537095e135a7b5c1af034e04da7b4c1b30bd229627b2c97f12020cbc6818eaf0402207442f8f5f078206b479c4f638bae17541f28a0b065e25fc4a189011a063abc1ac820110322074068883110be15dc24289f91ec6038c79f804b09aa11dc23a87989ec702dc1e08f5f85d20a62797cf2f030210847af89a51ec63d943e64f67803222727b2c38d0bd6269c7228b2513653d8e3e685ef0be2175c48788cd129622261f287b70baa0cbc68183bb0f960b1c4444f5f871e3d7a7b0c01912113d7e7ad8f430f9a3d6619783e50bd62b8c7ac895f1b4634727acc5d7065e3d6401d83849e8716b47a18f551b5223e27aec08505313d6e1c785d70f9a247c4ad88dd1eb317bc2f885d51d5e29dc52c87cb065e0f9417583ba9ce739cc0714f5792b623742d68a07073a3d5619783e50bae0ef43e685d50be23ce27a9c1df05720a627a8c0b50ab616127a3ca771e8e29627a7c6330ce13d3606885729e97210c52c81d10a6e18827a4c59d0b4626327a3c5ef025a3d162ea8e550c41009e0148027000604d27a1c32f07ca256c05180a906b203442bb84851e8313644ab4f2d8baa175c2118425065e0f946818eaf1e72080440e8f2d07813cc621184251e613cfe6818eaf040229ba79ec55b01761612798ceaf14ee29642f78f309e7712742b84f39865e3abc1ac8809016e3cde41f81609e6b002400685609e63210c7988a589e6717bc798c12d03a2188269ac1d11a693cbe2e881809e5b217c14c4b418bf62d02795c51b0b0539f63748a6e8303060473e4f2993921c844e24f1f89221352401cf010f32194c19d88029e0318a431388009cf317ac73b4181830239e44da8a531e023c7c4cd4f278aa615544004f258c6619b2791c6311d26130c55d4f218d561a845258af714793c7e06e839b12f624fc197835b08423c4278ec1f3055d3c064da838f1e0226d2589c10516253c0647e897b127e04947808e479d5e344478884250846391a78dc54f14353c6630c84d09e03108478b4e479e0207447234f17865e3abc57187cb0f9a17c42f78f131e193c5605180a704d93c4e17382ef04c922261758a7888e31e642b6847111113c463e685ef0be21f2c688820b0402083c015832f0b9e3b74769881d14b21e6439682eb111211c41dd83550ad93c3e23887989e1b3b7452c4e53865e083c76c8e529e170cbc1ac80d7127625dc72cc3851ae6396408a4f019dba210a73cce79071e39e478087bf07be340a784c6390da93c1e24886549e03083c3dd8eff1e02324c4b44f01975e2ec47804f058ce218cc4794f0391c639844654f0194d628b277fc8eb0df623ca77ec7650ec60c2c71c4efb8c820a8c36a4e778a9e1612688c32f07c6037c1ac41819a2239dc0c08a529d1306ec232425d8036005c022418198fe04a64da8a4f1d1217bc2f8839d1db60cbc53187c702520f8c1ac8181077904a638f89b5149e0e7447e897b127e09741ad8385070635cc05a82370482296451e882f14ee18c434e80e313ee12a40948efa905320a43cc425d8e3e26d4527839d11fa25ec49f83831ae608dc120825d14b228f453b86310d3a27dc2548efb8a7a135a77cc04b04d53a262f785f1136a293c1ce8edb11fa25ec49f832f14663bbc1f18a630e3e1f1c7448a45147a18e41c18d73046e022c6e988af0ec21cba758c66f0cd607ac7584ef18c621bcc7784ef78c661bfc3384ef580961362779c6311de31a7c3364e779cee397a765c6e10a821d8a744c20f0c4a31043968eca9cef39dc744839d1d0d3a2673b87bf07be1eec6848eef1d12324c5d84e899a12)) (q (ReplayFast.packedGroup 6 0x11dc1c787b91ca7174450547b9936e1ee452887f9149a1ee452883e5065e0d6406885730b4615dc7ca899c8f730e742e885c71ec63dc223bc1290302294c3fa8129136e25fc4a1890114a20e747778a0b08ee394c51a44778252294c77787b914a211dc5054ddd8a8627e223bca53136e377476f8a47073a26044bf89431202240c19786331e5e0f7c33c835706b213d40ff80d71da63cfc338879908ee121478c89f88f7304a40c087f70f712c0652b84a08f73282c4c0890307722c042e18f5914521ee42088679148e18cc27286d90da616e42df82ff0382180400c82ae960329344db8a0b1f6e267450d8e77020a291c7978451160227e27dbc32f1f963eda7e6c4ab1f693f2e1ef8f589ddf04a452889b714a63bbc09489b7073a2604481832f1eb20f7c33c8fc986b2127c7e14eef946a0e74197820f06b603447774fc787be3f161ac8fc381a215da7e0c0b502293e562428f9513f13bbe5f28eee952b07fc54a4fbf8b3e15ca7dec2e504d53eee27d8e829eb706bc0604f599e5e291a0f3c1e7053131163728762825331147ac81290ba22692094cf59025206042108f5b0ff226c27adc90f12960cbc3e68b6116921f2c2ef85f1134e1ca4390859d0b262afc64689af135a130c0828ae90c721e74065889d03b609241c54f59988a3d6421085d11eb53ee625086709f6f0e6c5e04fb58ab2160a7acc129188a31fc210838f1eb13ece18686e70ec93ec629e84d09f5f171c5114fad815238e27d5c81d041e3ea645186ec9e1739ac6408620988b04a40c08c450fea26d2622c129030231143fa8f0b14113e9e2a785829f4b150c7d1c7210ec53c2e3fc8a4b11fa25ec49f8c7f0be217bc1c78f0b14c53e8679387989f3f150c3b44f9d890e12f27c5c39b179e3abc53b4f21839a29e2622c129030210847c588fd12f624fc19787cd16c21f2c5a485f1143216747ce899b071e3abc3fc83b314961ebc3948f2114b228cc42d820f188a0d6c3148f01053202dc1e14f9d96c228642ce87cd0bbe164c7ce87f914953e762548e0d13ed3e2e09487f503013d5e70885be9e5b149c27848899f1616e2094c129111226cc1c78f2c9eab1bcc3354f2d9e5a3d0e2e88a069e5b26cc7a18e3c911339140948f2d121e23344a584210f9a2d242f885d711113cb609485d11e5a10842e38f5713f93cb60948c7f0bca3d0c7968f549e87158c2108f429f3719c47ccc91d0db12c062a180550b4a2c043104f97834a0e127cac5431de93e4e34f86310e0a19b27c8c543031618827c7c6410f393bbe1ce8eef1d060f7c5f14129825231fa7c6c04b09a93e2e0e085be904313dc310435580963df219ec195018a03ea094c33d0bbe17940948a4f144a23ec4bc85b90b76290c27284ed0cf21f047978a6b09460bae0ca857682530cf42b1812910420e7c5e78ae50bde17c42f285df065e06041aa894b121e26a42dd815713463e2c3e583c3077a0aec17583df14b2022c3e08a7710ce1b743fb853d061e1dac4d84f8b921e252c2f785f108461f1c04588670fee26c4798c5431d8f1d8c3b482c3061d0d56410839f179e2b942f585ef0be2179419e81811db610843e58355124e258c3fb8a230e421ca471c8c8d110627ac414c04b08e3135c76384d886ab0e7c5e78ae50bbe0cbc2dd815707860ef423880a5014604e41aa8f1488e30bac2f585ef0be217942b184711e22296442d8299001200340f3882888e311c479887f7126d3cc6025839f0bd617bc2f88a59191a022c53b888310ce14f418884d709b209ac236824109793c4601f80391cde246a76bc4211c8f090472048218bde17c419e832f0302391c49f897b136a1fec1ce87610842298c6b98383011609044104e478bd617bc2f885e5065e391c721892712c626a44c7859f073a15cc2108a6301a239641c2838306b635cc004800b017a0904107862f94b218bc3cc4e478bd6177c19783b90b7616e40ab8ed7073a391c4a3895f0b3e15c42b98d470a06034452a83df06b61f04107871112cd3b5e2ef85bb02ae16e468485eb077225344d389830b3e15c42b98d4708f6140c07a80eb07be05d43e0809b14d613c2723c32f073a391c1ce8ecf1db6177c2dd81570bde17c42b1832f08421f2c1e182eb14b220bc42d829900120804071835a9d9f0cbc7c54e47807600f41c344718fee27ca19ec181067a391c76787cd0f923c441cd8471141223744ad891f140e27f43fb8edb140a1c9c5e78ed71d3511c62e18a250ba6173c2384f118f9a1f247888a0911ba256c48f8a0713fa1fdc50287271d363b6c2e48ed69e231f342e185d30b9e23944938963144a0e747984e478bca17bc472892712c626a44fe8a251e223b6c7238edd1d350cf60c0833d18fd3cbe37d87c088e303741cd87cd084610941978edb15ca0d6c735820f04023cbc40e808316da3b4c2384f8b87c6354a19ec32f0bbe0cf44d285bb02ae243c466894b0bde17c421087cb15a70f0c1de82bb05d63c3219ec6190bde17c42ef832f15a60e6c19e8a0911ba256c48f8a071db616ec0ab8bcf0fee28147c587cb07862bdc38f8729052e28045018a590c72216c53b86d5053213ec37d820103ce194c4ff4f8b8f8e3a6c3b184ff14ed0cf61cd861b01ba0cf40518138867b0e6c2f785f11e22293c47c893b067a1f2c3fb8a491e171ca452c8eaf1db9) (ReplayFast.packedGroup 6 0x15ac44e4f75871a231445e80150026009400883a3075e22d4459903501ba2f1c1ad82091da21e64325c64b0ad915ae0c885d906562314012856b11a60cfc46b83e718fe10845318a770a3a39046b988a904821cba2b5ce83041e15ac1ad4e7da11e1eea5fec0150026004401a803117fa34be2bb890c97fb4274697890317fa37b43ee87df0e8a1d0c3b88dc9013d37b62188dec97fb34bc4818e7d20b62ff273ecf750f3600d4019867111d6004c0088015213a22d4832890911fe0e4c00a801300220cac46288bd005e0094019835706b2083c104821101ae037c467832721521a9c14588db115a08dc24886250d02193c2568e7c9eeb34bc48180130022005484e88b507be1ef447f83e5113610c469587dd0fbe118c3a181bb013d34be00a801300224194484909d116a0e4c0098011002a1e6c01780331a5e3dd435683270d4e23ac14588db115a08dc24886250cfe193c45d871f0dba1b5417d82569eeb004c0088015213a22d4195879b006a00cc44e8f7507be0d5c10788eb0ce242ae37988f29eeb004c0088015213a22d4697889d215611a40e58f75116603745d688b69eeb004c0088015213a22d48328d2f113a42ac23084690372106c3e2856306561e6c018802f1eea226c2168253013e0e0c120838511de041439f81510d3a13142d250ab802a004c008832b0f36231445e8035004a00cc3bf867111d6083c1ab835b07be035c06f85690f7a23fc81a87992066189c3fe90958bb22f1a697c0130022005484e88b506561e6c69788eb21522274107835706b60f7c06e88cb21560c2418f8265046e00540098011113a1f1445a879b00da01bc7ba889b048223bc84a86950e3e1cd42978c990562027c2788899214a16e2855c01500260044854889d0f8a427445a832b0f361184234841b03aa3dd444d842d013e094c1c1824111de1cfc34a50a9805e00cc84f50a7841e1942852c1c703820f62851c1c30295428620d8384a13f0c9c14a509d802a004c0088dcf081e426e47f90819a12420284cc0150026004483289090656043c1cc8384a12f3b444258212a12b1e6c34986990e82094a849c6270c521ff2848c20f06b5423e37a88f2968f2d1c1ac508d876a1eb2845c24104c942265de8596a10f1e4c2b650858b42420e1d987aea103174446f507f8fea1eaa83ec6f50da541ee3a387dca0f3090444e50778e9e23ca83ac73711e541ce04f874d11e533ae2188ceaa0e30ec4148506f8d02043475d506d8dbe008a835c49320d3123453750659a12237c0088013002a41942e888fea0cf1b7436f867111d541963fa9063a0b61efa830c7491c39417e29485bea0bb0cfc44d505b8026004482cc40f07fe0d2282bc8ef20ab1d1c47950538dfe1bf403b5051848218ac1c381111009413e07b83708e3701cc038871aa09b12cc5eb504b896a12dc52e4415882a105c03b504982d616fa823c5e91a7541161eb82cf07b9410e0d78d8290472d141ed82fd10454106114866ca07f188c81ed00f0c9d40ee32890398f2a0d5a81bc2290dfe1bf41b78373033a01da536c20914d93b8631c8ee0a06b0fac37587b6a06718a41988798a05700fc81550318e421f2436f86190ec540be431830ea05b16742c9502b94ee407a814c799070a0e0c31581070216297a813c3a5171540963f78e60a04706f408e50218c7618f445d501f8a3240760d98a58a0370e141768386895715642558586a033034c19983589c3b1e6c70e50178032006c02150158e6a1a52809c5970a5a2dfa808c52f16fd403e24285709917127c6454f418152028c7a0500d8bea283a805c3250f1940261078f4d9e9a0d6a803c1e30429401616a8328a00713fc7d4c81d1f51400623c84a29fff3ff452c4803820e200a7fecf010f313fee23f8527098d3fe63e48721146d3fde01c803d1256083c1344ff58152029c3b44ff388463f7a598c70f16613fc678a820f12cd3fbe01f803b0b0d3fb6406804e9fb709b47e7c26905c60c420c0c1811f9e1fe47ed4feb89663fa633e8fe78f26160a7f2c6a50f5d3f6e3dc8477139e253c48988d113923f6c7f1c5f10bde10847ef8fe190e63f727efc7290f953f767e98fd49fb711dc4e78fdb0f993c862a185d50c42175c7904fdb88ee10844e74fd9892e21f440c4fd7861a1daa7eac5d70baa2f1a7e9c3e71fa31b9c3db4fcf8f721ecc23b89cf129e244c468899f0302272c3fd8761084231fc2ef85f10bde17ac4df89bb0f96391419a83851c8235cc7c081050472296443988611f9e16542cd84a91fa22614569859f13793f46426804b1c62041c26a8217091220027e7c31105863f2e1f387b69ee309ac13482bf06213b4e458872e9b8f04ac13547b988ee06044e687f508ee27344e781811da63dc44e589bd133e253c48988d10fee27243dc85df0be217bc2f589bf1b8e10843e58e45129e244c4688ad3866a0e1472c80bb15a5371e2a18125009616ac6e384d68f73150c2e787cd0f92174c3dc87271d020c3471882c70ed53d8e316823b0cfd3b4e23b89cb133e3dc40c087f71392150c7698543139e049477a848518fe177c2f28f629f6f15c47cac47b1ef7140c2514f7188ee26ea769c477130a244c4e78ed30f713d8e4e08f3f8b763bbe19e85769da711dc7bd89ce8f731f343e48621084a108c393818b1e1511de0c08129136e)))) (q (q (q (ReplayFast.packedGroup 6 0x233e00a80130022342448180110026005447f89090732373c45a8421066a00d401980dd0706237c46788eb0e0a3bcc33988ad0d5a41e246fc0150026004448488b51206108401a803300462bdc46f818111de23ac3518bb2919f0d6c11b88c5117a00bc00a8013004a004401981dd0422083c4678327051e1a9c46d88ad092218942b6864f1a2223ce7688e7091bf03741cc8421066a231445e802506b631fc3e58b49070a0e0c0ee81b11ae6041c52c8f011f41231e0088013002a420447f81ab1206373c45a88c711be0e4483989110b8624342ce8d1a91bf00440098015210223fc46387f5119641742d185c311bd231e0088013002a420447f8dcf116a1fd446b8335118e226455388df11e60e441c78f03119e153c59588ad0f322c3431288ea91e700440098015210223fc3fa81ab1206231c44c8aa711be373c45a88d7084223cc06e8b611e0541ce46b90658842418e19a8a8ea0bb00c40178011076639846b6c15502a207540914b478fea1efa479c7f50026004400a8dcf116a0cd45a3436d84720a620d5c0110026005484d81ab06da004c00880151b9e22d419687eb01aa1e743ee8623086610d404f860b0c0e238c4b2889883570db43ed80130022005447988b50fde24246b681ab0fc9416e08985849e731744684cd09121906ae00a801300221fac47f832d118a00bc0128033083610c4222844907060e1446b823707ca175c14583bd0baa171c44e81ab1e7123ce06a803100660dcc1ba88f3087a1f821f7c80910de0fba479c0d5006200cc1b9845106e90db600a80130022416c21a836d122218343ef87eb11fe23cc3a38dd7013600542dd81bd180313242cd436d86da300282bc6090fbd415630485b898031c7c82b88c5004a236c7f584b30bd2161c33e86830c562a7a1b6c71f20b6068460084350132026c06a8015002600443ef87f10046415445682570eb20db426988ea9803005400980110c121834600436d8f2e1e4c45e80150026009400887eb0fde23fc48486df1862233c1b688b507261d8c2eb90350eca369c7d6436d81aa00c4017803307460db422a828aa0b741dc8394e0187fe0f526e7c0d5006200cc6774d6d81aa0e341c98e0111a5300644c855711c523061fc83d48ad70be4194417f884a35b206dc39f17810356195801500260044859909d070a231c8589063020a05fc488859b1802240c06a81a50952036c1c1856b004623046e7812b1cde236a600c7eb176d0356195801500260044859909d070a15ac011905b11b623042a18c0101a9416e092906306560054009801120ca42cc84e8385020a05fc48885951a1216aa06ac32b002a004c00890b3213a0e140bf80d50ad6008c46288bd022a396441c88db1036150c6f6cda70ed1373e46588c5117a00c401781cb1902052c11e83af119d05fe83190b120b60cac859909d070a043c465908f02fe2d84481417fa1621fac6f687de81b706448588013002a004482d832b216605fc68488df01b60d644698dcf07460e9444e88b30272012c46d40db81be036c84c41878a8622da0bfd0b3213a061c0bf801500260044195835911a60ef482e509da13a240c85890630836334284ec0150026004421384210852226c19f88b52162416c00a8013002215ac01188c5117a34243e088df0dba427485b8a5921731c9c2f787c8a13b427485850b781aa0cac45e80252171418e8588013002a004482d85df0ad6008c83189031176035419588c5117a009468488df0f823cbc36e88eb216e109c210842911360cfc45a87c90e4e296485ccf010f3219441048f26a16f177c83187cd120542d61e382aea16742c400a801300224194484838d0726234c82d8dcea0c742cc83190b0a1671fac858c0150026004484d50af8e3e0c1a856c5fb167d42ae127906786360c1a317c3e50f6d035600a80130022419448480d5071a0e4c4698dcf07be416c47f90670f6d035600a80130022035408881071222232c856890d0b3e346a06ac0150026004419580d5070a406c31790ab116d42b606a8015002600442e8906311fd42ae00a80130022342446f8555092215b42e880d711fe2dc4469462f802a004c008856b004600d401888db0a8634bc3cd8035006623ac33886dd083600540098011001600242b580230656231445e85550ec61c7c3ee890308521c9c390862e81ab342446f80d51206005400980110ba21fac47f507594ee06c452c5067802a004c008856b00461e6c01a803320cd035600a8013002200d40188d2f20ca1f142b587fb20b6155406a856d20ea42764758f2f11e5035606b80d52133234c465908f874a373a83ac015002600447bac491116d39f636483d88ad7005400980110ad642043fb88fe9aab29645fec4271ae61f2a5eec2ab0da915ae5fe856b120641d400a801300221f6c3ee81c7083637b421983a5013e22cc305909911c515ae5fe838d0ec20054009801106561e6c01a80331a12237c73e88ff211e19c4475856b119e0e8c1d788b5116635542ec8f748ad723ac1c6832b17ba1e6484e856b0f6d42762ed85d90c52189c1c6832b118a22f401287b50dd619243238bc706ae15b43fe88d301aa0e944654bdd8f26231445e80250bb2176c2b2864f0ca61bac1018bdca11f1d8484790ab11d5423e00a8013002223fc1c686dd0f6e06442ec832b1eea) (ReplayFast.packedGroup 6 0x972714c0111c5139760088e5c9c4700447114d578022355a04ac011012937f60088dfc9c43004471040938022024a021c0110085025e0088096808b00440224e1980223862023c011008d37360088dcc8e2b004438a48178022205a698c0111a612d560088b54976300445d84679802219e2386c0110e192aae0088aaa957b004455e4a8380222a0a03bc01100ed29f60088a7c94d700445354a8180222a02635c47f08f2007c04680910f36130c30885bf199a0f241e983cf211e25f43df87d318d5423e19f80af015a01942e8895d0aee15c407d90598292117a6d6c79b216533063cc85d708de17542e88dac88b3004486487bf20b2427486b8577008a011c3cd8cc10d3222b445086dd00822b140ff908f01f222d4620889d051e1164148508f80224164449908ea193004482c909d21ae15dc449819d211d3306868909d20b233042d187a121ae43243df4cc1a1a61efc84e90590dba224c86a8cc0a19315dc0ce90c8a1af142c25150d58e16342c8674cc1802222dc3cd8045008e330401150d38022427482c86dd0f360114023877d004622dc660c6b30a86330434e50d1a0b215c428584a3213b427482c50cf894615da866c0f50b51432e2fa87c8a1930d9c07d50c58022431282cd0590f81431e28184eea16b0b3c85a50c58b3a3862861c19702e9430616682aea163004485850bb881e42ec3e050bf8332119285ec39318a1333e1d18ccea03b144c80e50bb91763dd600886fb112629ac20b86f500461c0c36e8f74a16f18e4859c7470d393dd63df87eb1ee942c638f87211b9a22b27bacf75120d42a619f843a9eeb004402280471eea226c531871f0e4229fc4564f75882e0cfc7ba83a3045e0dd40ca87bf088a2cf27bac33f11422e2c71a81ff121a3dd432a509d8df622ea84dc3c321330794124508f94d622ea536c493091a29b27e3cfc70f81420631c87350d2d41e62c385190b0929be11f8f130cfd080e106820314dd41de104833106b541ce06e8efea0bb1ac43d8502b8c721d2c5ee4fd189663ec62ab85e10b053e8630285949a5f012c6974f838bf21f3279cc7370fb917ee2fd8b6c9e0b40c40114f0388c6117c3c287fa9ce3155c7384eff841e42443ca8ac69d9b122431386529ce317d42c24dcf901a0132697c4ad09a9346e2fa87cc9a13155c2f0858497431fbc3d54b7b8b722d1e29886d295a71d3430387e49207069c0d487cc91f71f943b987de91ef18cc7c148ef867215543cc48eb8922421c52d48e3880a0dd246dc71f0d35234e2cf8574918f2d2472c48c5909e085245ec5190cf906ae574824881ab0aac36d40c1855610dc1ee406d8bf612bc2c140358c4e2012012c5df0fb500560aa81b70245004e35487ae8023231c0088013002a420447f83ff004a2d1c47d403381ba4242018c2411b85009646380d5006200cc01288d307f20dd2017c2530d39009646381ab120600540098011005e227406088eb11c623fc1c9832d118a22f401a801500260094008803311be23dc4778bb30c621a7c33888db00461b7429c87b707da01b43938d7314b229dc2ec8d0891ef0e4c19688c5006a00540098025002200cc1208383084e22ec31986710dba1bcc3db802307da0fac39087630f921a0c27b902a91c700540098011113a03044758eff006a00cc78240c1877200540098011018223fc1ff88e3112221ac420820f07260cb41ad8357031a0fd403082c1059209b48538e830c4e237c47b8e310922133c0e886210bca177247bc879101a013c06e849491c700440098015041e0e4c19688bd004a0d6c1ab88e3214e18a431387fd01ae3422471c18d0022004c00a88ff118a009436e82c907ea21c440e86e111ee232e3fb87bc8183083c1c9832d07722314012903506b60d5c1f688d714ee2f1c40c8863107621f446f88cb01ba034c0af80c10f26429c32986df08de12547188da70621237e214838503621f3246bc6e91f75232e1c9820f065a0d5c1f6835b206a231445e80250f6a429c74186290c4e13ec3fe80b520363d1a017c0150026004479c802e81830cb445e80250f3240cc31387fd020e034c060453987d63f420c3c429013f042c1c2406f891e3ec2036c8c5117a00943e487cb0ec606cc21385390a7e29e2017c8c7002a004c00888ff005e22cc0088013002a0ee401a80311a5e0e4c19688c5004a03745e0835b058a174c2e7806b87ea2024437402f802a004c00883af11ae008c46383ff07260cb43cf80d500da01ac018802f0066232c0a581cb03aa01bc1848447063611741eb83d50562027c570817709d6061c14886b30c721d2446d8ecd0da5061e18480150026004412b86390e921b4c36e81870ed501be00a80130022235c01188c707fe0354036806b005e01bc019828b052a08dc1c1841b07ae0f540bb82fb0562027c12b84eb0e921a3446d854d16f614ca46bc8c707fe00bc0098033064e42a4467828b0d4e10b412b48cf8fee2e82465c3af118e0ffc1c9832d0f3e0354036802f002600cc0828385070e106c11b83d505220a2c179832705620354269879d0c721aca463c1ab11ae420446388cf1196240c00a80130022242447f8dcf116a0e4c46f8421118a22f40128b6102fe1f2c5a48ad291bf004c00880151b9e22d41c9890308420cd4018802f121a04a41d78385020a05442cf8b6111c5)) (q (ReplayFast.packedGroup 6 0x1bd46344cc5979a25d405880af0d7e33ea5e6c64500d22f344a88c83198a25742bb897101e23ff6320863f112533166348bcd159e25425e6c645087a188c05780ab00ce0d2c4b886390c823ff44b682330b3a2f344ac895d0c9e194c66286dd041e25f44a687bb0f4a1e8414a4ffd92c225b431189050142230c320863f112602cc4ac84b31f0a3ff44be86df21e22d0c32782110412122440285d710313ff63dd87e716d626027c2c96d0c82019c1a58645046610f404786dd1882253412b909c9963320c2bb443d99a630844b48f8512ea10f44b687ef130240c46584f858ff210f266bccd70f9132c63fa897c992705cc66c85be98e305cc2df443d984231c44ba8c9312fa1eec36e843d1302335c650cbd312b1324e21e898118e225d44b4903119a931c60348c830ae225745cb8c698ba225f221ec7a90c4601a421e89750d5625a44ac8c830ae2257424885d112fa30dc3dd4c13816202bc634443d98421eb421e8c129817034409c443d92d2302c21e897d0f5a0e3463883b11299320e23e84a298e324f44aa8bc5815e02b45e24c0b887a25f43b087ad0f52023c046809118161f743428ca112da25a436f83a71eee0ec4620894c8caf25c43198968887b1efc3d687bb00ce1d8403487a90cae1c5c35f843d0fb930a623e90d6972f30a43dd4b3f88ce10c420c4b01815e02ac11b8241129a0ec4358829291b7365412941e1815a02ac04681e08d2f0cc47c24109821225b434b8b010d3e25d4351894d11b604144ac8905015a02ac05088c3021e044c088894902a605340688b970bd63f3459f8bf714b92e5e1cb8b9697ef109c39487ce972f023c0468091066e0e947c28f769603236c08280ad0156023c046809112d217ac3e68b010f2e0dec087894902a605341d283af01a231c47bb4b0192d217ac4ac88db0f9a1f2417881af120a02840368a5594b22414461811106fa3ff234bc10912da334c4ac810912da236c2bd80910d2e25a42f58a5512ba1f2438f8693172e131a52ac105015a02ac2a7849117ed1a5e4ac810912da236c48280a1011e230c52a897d0bd61f343e4841b035e1c7c1788b010dba1edc1ef8191190625742a785d900da160c52c84a914ee1a5c1f583e712a225546ca8cbb04a5320e79d857b0122320a580c57b012225c4580866b093a320e2638692960301a4580866a980b12143354a559926236c0828a55011e0234048866b0cda12140ff8c831eee32c44ae857301a230141af4cb1815a02ac2a7856d01a203746584c838cda19ac2428105015a02ac1118c8312ba153c5fbc56d01a205345fb4c83893a224c07885729833324c4be4a55815a02ac60c48db990604244b6857b0bd616142c484a90f92295446d82371b5d44ae4ba8cf996de25c2641cc831cf215c44ae4c83990617ac2c24c838bd604244b68c830a9e257424e86630d4618c44ac87c90e3e25c436a8573129a034467c894922530e84025813499f31f1407b80eb0302224c1568954990701a44b485eb0f921c7c2c28e770f2625744b88571090a128c61b8a5694ab02b4055808d071a0e644a481e182a605540618122821317ac0848959021b241405880af0142230c2598bc30b123fa43c9855b0ab21c7c390872b0f9a1a044ba8971035e1bcc75d8c830f1504262f58969021225248958625201e194c8948625041233e448280a11186160c2c486811fd2156c2ac82ef0e562d8440281af191904264b487c50af602340488617225615cc80781250c4a2414050808f011a230c048864f0ca61b7416381091cce04344be8bf92062175c37485fb16c21cb40318a77110e29640d789031a7e1514310410d80ce01a43e085bb14aa101419e41098c4a241405088c30aae346c7388c990f32160c178810d02120784825512b92ba153c67c8582a2532e3c4a85127849a0a3a892c6530f2a0d6a891c97d206225d26a8c0af015a3542890c26f08bd447e1938788a1c31a8c870511d882629aa6bac4051ae936be3cb8dae9ef7295c7bd511b803e03f288cc2ad0db144461b9836f033a444288bc33f06de4456200840300ed444e1a0863706e60dbc336866f033a142c888c2dd00ed443e17885eb1cf2153c0d785830a362efa886c80b1161442e2f587c90b06146c25d510985560f5418286d49fbf0b947ef51078d522bea837cfe90b06162439587930ab2156c837510587fa05ac0cf46ed858e0d3c0318799114a19243765103860a10ec04d875aa20318dc33850ff8c0a43f60b785baa1f716742b84ebf8aba3afa87cc33f209d39262da81ad030a392287bca6b082e1efa87ac6a721e7093c34a50f18dd22faa877c60d21db10d43ef50eb8fd643a63a98d24a1cf175c2ea8fd314e943961a083432189438e1a186390682373419f8e1d0a0a11ec23f86930d3a094c64b90e18d4e1c7286fc02d0056195286ec8ef066e201286dc64920712e562108a6307061c7c5ca50d981e203e40bb505fa0be16ea86ac9490032006c00b88b2a1a70cb465950d1833a03ea864ca111c8e2752859c6b100ce01a435787170d52023c12b81f51f1d427605780ab051e1e9c145508f87be106c05780ab07fe10f44aa832d1a060e0c0ff820f046e0a2c4a64fb588da3ed220ac7470d2500460088414a02f004480b4b3180222cc2829c01120a540de00890369a8300446a0425d8022) (ReplayFast.packedGroup 6 0xcb41c382370d321e9c60b846699132c044ae859d12c201bc3d086930e3e2fe260dcb0112ba16744b08c1500de023c046809118361fd43d0897d17f2171c4b8871f1cce1a4c8ac84c698372c044ae85a3129230544ac8b2b129a012c4b88c1b1cde25d260dc0b1015e1a9439a878e982b2c044ae864500de01a44b68c8922de305400f84a3229a15da60acc1b0f8a02bc056808f011a0e9c2338c1508d1306e2d19123011a25844a48091011e019c03280691eee03ec2bb84a3004208cc4b6808f04ae370c84e8c1a96f30cb45bc516f8c8a2c044ae8c89224625843e28091011a185c31280af015a023c0328069125a45bc251847b0b72399c2ab90d30f32254419a83a712aa0fe4234516f8af245b673a8b4b01f524b600f892ca24701940348d1d0b3a43ec7308b4b0946395e00f80fa99131fd43fc9122960331a4580896d0fea2cac4a68091011e02345678f770f8a02bc0568c8908d20ffc0c0895499130e341d98949065a00ca580cb0112ea17444be87f51912256472b8bd296033224580916499133224634516b80de1e727f2c5a31fc945a6047808d0122177c2f28e670b76459e2769152a2cb189433f51638dbe25d43528c86a2c30f7c0ff836ea2bf07ac117515d8dc62f1a644c72112ea1fcc644515b8b7216ec27690750f3945660378065003e13b42dc86db0b7e33c4708515780de32fa8aac295052607ac1195153811a01948a9801d055a05d28a9c08f00ce224c0b982aea2a311fc264514f8dea1eea63dc7290ed1318605780ab011e019c03490fb0b3a3474251802108f2165c6308c7b0f5e08cc3548ffca29b031c3ce514b8dba2a6a8a4c0d106b203dc4a84dd5893a37528a3c75d0da9451600e8174a2871f348a0c1af0b0944fe05680ab00ca05540a980c3020144f652f8680a27719ac33882830d7533d667a8968987702c4057873d187544e635087aaa26f1ca45614f2b8a3a3caa89ac22306e92e662428b98887b01bc3e4871f12e21b54276843ca26701bc2dd879d067e333283ac0cd199a41a61a288928a27144c28e876299af3cbc4b84cd589da16e2610c72914b12f0615786da972f014409c4a558a9e161448280a10f921f343948727035e295232bc69d0d2609e435e443d855a224a037ccd512e201bc4c08c2112d210f44bc865712fa023c0468091184e1fac3dd87bf16e21afc6588f7680df01bc32b897d19ae25d43fb8b9697070e7c5e080dd17053e1608581cd026d2fb62e18e6689031144145406f8bbe01bc33a809109022fb42c94481890213225f6c06f0cea2fb421e809112e216ac320863f20d2224a037cc2112d22fb44ae8623120a028446189610a9e2b7c4ac8ac714b612442598bc3058e15b433e86810b0e01bc0c782ef20e9320e3fb8b7097db01a46108c8317d938b636e8ae697db2fb432b897d184215dc4b4857112e2190431f889301d6252421e89790122023c04680f11eee0e7c06185a9226a38b43f587bb0f7e1afc658d08f0fb92fb632b897d0aee25c4320863f112603ac4a4843d12f20244047808d01e23ddc1cf80c50b7e1b147e387c1065e2fb2537c17307b51bb605780ab011e095c1cb8393129a333c4a846579842195c047808d012225a44b886390c8218fc44980b314de0e346588f771f0a25742ec86ed12c241a44a480dd0b96399c5488955065e44b61f28358a0d3045c60046eda06a41a406f854f120a028446186ed14da44b2376c0df0c460284461864f0ca61b7c37650698a9e241405088c320ee15b42ed85d920d13e16048808f011a32c47bb89710c823e1431f88930cae15dc06280c30b76399c89a913312c144d631f8639180144ce31185571cd13e160348c82996325c431f8641112601a47c28cb10c7e190444989691f0a29bc32b879b016202bc047808d00ce02444ae83a3045e0dd41ef85cb1cce16e436286cb08a21edc3c686df12e944b6311912c94df25a431f864111261e6c3118a6f1f0a0dcc0ff8653090a15dc4ae912d958e25627c2c657011e023404880c501e216ec4ae85cb1ccd29be4b4843d12f218e44b6863f0c82224c0598623011e023403380911eee08cc7c286e90dd644b44a6839d127a083c3298a6f226a44cc2368be0a267230c0508819120a44cc11d8804a26b0fb40c7835ea267241405088c310322f1c4028859066244c614d81e8a25b02bc055808f1ffb095c1454f858c7225b431f8641112602cc32b8623120a02bc05580a1011e023446180910ca2193c62082110412121427d894d051608dc340846d0ffa2f1c2ed85cd12ba399c649c577018a16ea32bc6571302177c3cd87cd083625c4320863f112638b463f8c9312a933b62ab8bc2980f03ac2d446578cae301a669c9710e6e1fc43c64c07980e15c4662c5d112b9301e603843d0b4a16a42bb80eb1ffa25c2603c08f011a02443018bcd8b8e399a32bc47d00d23084251443d8cae10f4311808f011a02440348645179a25d4669896d198a1674658896112b203444b884b30c8218fc44980f11eee3e1460386b119da25327c2c091011e023466280690c8a32c44b886410c7e224c0788f7719a63e12603c0b1015e301c3c54cc592ba25c45e68975198a10f43d080b1015e44c4896878ca2632f344ba8cc5087a1e843b687bb18d144be2a78bc2998b2f344ba80b1015e25c4662878b225b))) (q (q (ReplayFast.packedGroup 6 0x144c5e5d10d0e6529564ba89590a8608dc03788030d3a12a434a86a91c162532401c03518fa26022b4c20f006a260449e8d0312fa0f7c23bc7eb0f7d07861ca8399129a2cb44bc40358122023c04688031eee07844bc80a1118615a44a4839f14aa253410780350f261e5c853865306ae0d6c61a82c909fa11bc1ef80d900c620745f1887f10ce25f424a86df00963f3c71840358122023c04688031eee29544a6820f120a0284461847712fa175c81a88d72066206401a8333100a3b344ac4035918602840f089790122023c04688031eee15a44a4839f08ee25f481a85d714aa253446b88192066083c482835b0f32034c01a447783c225e4048808f011a200c7bb87c514aa11dc4aa894d041e15a44a4839f07fe2f2c1ad8c3501a225743e08eed0aed2f2e048808f011a200c7bb87c514aa11dc4aa83ff129a1e545f190a6950b0ffc3e04a5583c225e452a8091011e02344018f77065e321c3128799150a15a44a4839f179e05fc48280a1084231fc53183851c8217946b98bcb14b211bc41e885b0ca63dcc7a983c2990f07844bc8a55150a15a44a48091011e02344018f77073e2f3c0bf832f04b22414050842118fe298c1c28e410bca35cc52c8c8d107a2ba47b9909a950b17bc63f4a558ad2252403780af015a255452a897d191217bc5a48b5716da1f2420d896d0e3e1c9c4ba86a7190e1edc1ef845f0d2a256411b8f7d02562a12644c1e112f20244047808d10063ddc2b4894914aa25f481a8c1a99071cb43e582ed22c9306e2eb839f120a028446185d514ee0cb40c38d5494ab0964048808f011a200c7bb81e112f215a44a4839f0c8a02bc05683ff065a061c52a8c1b08ca1fdc4ba8d4b01a20374069895d17c631dc64487651906369610882c106ad3226048808f011a200c7bb832d03c225e42b48949073e061c48280a1118635cc52c85771e0232226a5c091011e02344018f77065a07844bc856912920e7c0c389050142230c1ad835904222f8c63b8c830eca1dac6b981911c71320e48280a11b4e352a63bc53b0e4e1d8a60dc4450f7d2956048808f011a3ddc1ff832d015e02b4055806700d2117c20d8383046e0a2c0ff823306b630d401080d1219e25722b4c091011e02344018f7718362954196895d024a07844bc89050142230c1c98d7118ee0ebc4a6820f06b6037c06b85690f323c0441a8843022a074480d8b5714b131de0f089790122023c04688031eee0e4c19680af015a02ac62c81ff041e2534145823707060e1c20d810508be36940a54a5592ba17ac73b8b6106fa153c2f5890501422d843e487990c4a29548874c1b8122023c04688031eee07844bc83931835316e0f782329837306c048808f011a200c7bb81e112f202bc05680ab065a31640ff820f129a0a2c11b8383070e106c082845f02960f7c8a44c59865a02bc05680ab217a0d6c1ef80d108be31dc0a54c1b9836167c4b085eb03c225e44ac8fcd0ac60494048808f011a200c7bb89050142230c1d7894d041e0cb485e835b031a3d44071882d105e1ff411c8383084e10a47a54c1b8122023c04688031eee07844bc810912c231641968c1b075e40244a64c1b815e02b4055815302aa04148a48c5b0709200e4b8880312fa306c4ba86df19061c7c6a8c7630c321f2260dcc830e3e306c3e58a63129a106c4aa83a31aa1320e046808f0122200c4be85c71cce01bc0328c830db616fc8a9801f194605d2644c4850c9d320e401897d011a023c04885c71cce317e03784ed197d30ce03786d30daa2c048b487cd18fe106c62f4c1b8e3e1cd4619896c9603023c04680910b8e459c7334803881e1f04580895d015a103c0578c1b08be0e341d1894d08ca1fdc4ba8c831292241405080651186200c644820d21520dd407e80c507ae2554531817f211142a648280a111860cac19f818712aa298c844cff30e4e3c32644c6dd16022574783895890071b74580895d015a103c0578c1b08be0e3423287f712ea0e8c64189490c8a24140508067118607fc1b0822f0ca207b43c9879507aa35c44aa8a6308423fcc39383851006296260dc7c500de306c3ce4c839602257420787c5015e02b41d2845f18360dc40688be311d6256260dc08f011a42a2580c40f0f8a02bc056808f011a2c041d290f918c12c0620787c1081e19143e2806700d2320c38b8b01090a3222580c6450f8a320c03380690e2e2c042078be30c9e19543ca862503fe25b460d8c8980de327c6448dff1125322605780ad011e02346fc8577067e0d8c630c43b08bd306e207806f0ade0ddc1ba838d067e2f6c4aa847917293056312864e960319140f08979021225842b88069094611e4046908922d50786580895d0c8a01940348c15183624b42b9916d0fea32244be80fb22c631842bd83b303c13186048808f011a3ddc322896121f612146308e83129932264ac87f912ea150c60a87f512fa458c580895d18360e9c62a87af12921aa44a68c8912c2448e87d8e6f890a3bd2644c3a7015e02b46448e6f08bd32263fa8d5f12f9306e580895d0b3a258460d83a7191202bc05684671cdf106c5b04c89960225742ce896112e2305460d8acf12fa023c04680911912131c5fc871f22b22f3260dcb0112ba16744b085eb0b46252460a806f015e02b4047808d01223ddc60d84a919122cac4a6839b021e) (ReplayFast.packedGroup 6 0x2447bb8be70fce1eec36e8e75076625744ac84911d06253462d8b9697cf200c01a89810fde200c0998949006a26041d98b3e925b07b41174803806a260440187eb100604cc4a4803513021914037808f011a02444be892d0ec21b7c5f38f7718260e3422283af08a2253449e89551882236c4b689710e8e374a609c92d12fa1b7c01a8981015e02b460984311abe117a609c091011e02345f38f77125a25f436f862f12a92f9e496897d0dbe04cc4a480351302023c0468091074a1edc2e383df1cce31bc899492d900600d44c087f112e921a615686d4900725e40998949015e02b4401897d125a21a41d28c1c90d300d44c08091011e02347bb839312fa04cc4a48b3f075e21a44a64b3f815e02b40338065167e11a2434c92d006a260449e8c890f6d200e4ac8979006a26043dd87bf0dba0f7c401894d190e0e4c107903a900725e440187bb0dba25d42a1808f011a02445f38f77072621a43b14be79826257401a89810f761b740998949015a02ac1d480f702aa052c2cf810512c22f9c0ff86510f2618942c2896d18fa0092609c80312ea1eec36e8c1316e22542609c4910a8613642488133120a230c52d8e8311d618a4313804d01ae36ca496c03513021b7c609897483c31b7c6204133987625f40998975006a2604047808d01221fc460981e1188e3dda0f0c1e112da18940998975006a26043f88c130c9e12144b8892d1c723bb44bc83991d953bb639b806f011a019404890fb155e327c3088e1118be16fa765cc3b12fa00d44c0813312ea1fc471c895503c225b460980af015a1edc1ef84651056106c723894c9c730fe45e24da7896e411a6a5c7370fe232c621887dc988f18bc3db895507be1fc45e24c3b8266200c4ba492d826625d401a8981188e15a2401c035188e26022b4ccc512f904ce2b4803513021fbc4bc81e112da1894401897d0dbe193c2428125011e023404885d10b8e2574733857701a224b41cc8132925b01bc03286030f3a44cc06380fa8ad307844b68625100625f436f864f090a00d44c0808f011a024449689790ad20e642e885c712ba399c2bb80d10266180c899413392c2043c099861b0c3e30342c487630cf636ba2b4c091011e02347bb880312fa07844b685d70dbe310481a86250c9e30ec27d8568991325541ef8bc48ad3200c4be81e112da0e7c2eb90350c4a1b7c32780a11186018c43f8c890ad219f423684949913200c4be86df03c225b4620839f0bae230c050903514ee203c0288bc7120a1c943918f8510e530ee36f86250142230c878854317e629dc3b188630e4a0c3a496c1e112da1894401897d0dbe193c5a181ff024a023c046809118763ddc620892d129930ee401897d0dbe02bc0568c3a900700d44c0880312f21f9c3dd8bdf0dba07844b68625024a023c04680911eee3104562864f129a07fc496cc890c8a0194034909d12b212444ae8573125a03ea644c1e100de023c12b8c2783ea1e725cbc0af01561eac859828a900700d44c08c27006a26045ef8091011e02347bb880310d31c7c01a89810fd632c43df48039006158c0f0896d0c4a459433e8ecb172e3104562864f0ec61d94108846d0a860b8c24a887f10d20c3a2b4c1e112da45943128a5b0ec61d9429d82e30ad1200e01a89811006321e4a88bdf881e11da5cbc0351c5a2602401c95d03c225b431289050142230c06e907712b2296c24886e10dc62f7a2b4c1e112da037448280a11186310456282111dba3c3440781cd172d07860f089588a7b008412942b7865a0e1a0f0c2b712f200d44c08569086207844aa91630a7a25f22b4c03513021fbc83d897083c30adc4bc8803129a00d44c081e10fde02bc056843112aa14f44be856912a230ee1d38c1d9abe11a2401c035165a260229ec03513020adc4bc81e1011e02340488acf165a3ddc2b4894c856f14f44ba8543056e00d44c08803184e1fac60e87630e3e1f7420d84311c82255260ec091011e023401a89810fd62dc47bb8c270dba1f0c4b8908f20f5200e4b8853d12ea25f436f85430ec61dac173853d12ea1b7c2a182b70cea00d44c081e11006135c28d8f851a9529560858136900726040f085430cea321c1c3832b150d14f601a89810fe200d44c0853d12f21cf403780b1015e023c3c786a7129a200c34e825303ea3072401c4a900960e8415b826909ae083c644895112c2130c5ed8c1c8a7b1fb461d42b7806a26040f08959046e01bc401869d0d2a12a452a86a70d4a25344bc8239047a012c26b84d50a6e14f42448da7056e04da6d3c9050142230c085810714b90ade0258035120a028446181cd039e29640458a77100221d41068107067238c409a838505820adc05b83c1085532260878d3b0c3a04da52ac971046e01bc01a898110061a74048806914aa1b7436986d508fe131c277860322a616ea52ac035130225644ba8543046e01bc401869d0952078452a84d1091e122432286950d7a096433a89050142230c3b1876b05de32240e681cf1a96411c4b084c31aaa09244298a7710020b040599019112637fc4a84d558c5207743284d4b920a02845e54c89806a19d44ac89750a8608dc037898110061a7425481e109ae1d8c1778c8709a2123c05088c30c4204cc2ef8513031e1f6c3f287330fd610c4454897d12aa3f2c53b4c87920a0284085812b0c42)) (q (ReplayFast.packedGroup 6 0x1bc5418671015a02ac3ce836906c2052a5d1c03512d201bc541867103fe25240258ba2959f04045674bef803a03ea567c03512d225d4541806f065a2b3c4ae867117cf2a542bb4acf806a25a44ba869f12da1ab44a68241065a0e0c6348a8315ce1fdc5f78980950700d467a4101806a25a4047808d01222f9c4bc86af21f625345678f77071e0244047808d1eee0cb401a896902021b740128c1882030244047808d1eee257401a896900de019c5418671003a07fc61a810112912b3e87d895d159e31a260dc02512f92f9e60d86dd17ce25f44b886e70dca150c5f3897d0ec200d44b4806f015e02b404780670ce231644c08c670daa07b4157843109a60f1c19f845f05062472633c06f006a25a433881ff0f3e02bc056808f011a02443a386bb227608a47bb8b3f0faa117c1ef90bc98b301bc047808d012230842ef85e522b6399a610d0b9120a028446185d70c421f2453b890318412f9e3b0803512d2023c04887b315ce25c47978be7081e0ffc3ae89550d461ee260dc543004a1d8c4be871f12e22f9e01a896900de023c03386fb0daa3cbc33881ed07fe0aba5e6c7eb07fe2f12012c02519891e8e3558adc86c703741c8835882030ecc0328101015a02ac046913f17ce052a0aac49d0aed009601a896902aa25e401287a3011e1abc03780af01561e741b1825707620a4a1b1c03512d202bc055821d03ea0a3a131c6af18f90556047808d00ca02441b18f7702aa171c733826301f60cf406387b70c5e0f7c4aa8a9107ae177c20d84310f9a2602131c1550f4625b4048808f011a0d8c7bb89490b8e399c2bb879f0ae616a45bf8263023a2bbc4c087b707d6306c376c5ef16d9098e046808f012205544a483631eee0e7c196808d011e02442e38e670f6e18bc1ef8955068e098c08290a11971055601283af006a25a40128155043a1e8c37681ff0122023c046836318b23dda0aac091011e02341b18f770f4625b4012803512d2241405780ab0142055406883af052a0a2c356823712ea25642a1832d07261d8c1ac838707060f948214155804a0ebc3d1896d004a00d44b480af015a02ac0aa82950b3e1ab44b0895912ea12cc2a18be509a12ad61d4837286c7455c3d18025006a25a403780af0156023c032801f0042127455a85710aee167c07d82290f3a0d8c7fe4afb81ee16a255ac03512d21e8c047808d0122132c4b8892917991e8e012803512d21e8c00f849d156a25e4048808f011a00d44b48c971eee01bc351866f03fe15dc0688afa956b43ec55a47a3804a319c01a89690d4601bc3d18c6b0d251e8e01284a91942224c4ac803512d21a8c3d9806f00ce01a43d189750a861344242866b0aee1c640638a86994300d44b486a3015e02ac10e912698cf0094047808d012245ac6508f77199a007c0108349006a25a48b58091011e02340128ca11eee333424e801f18ce0f241e78025015e02b4032845f0aee0ebc07d4c67806a25a48b58091011e02340128ca11eee333424e801f00ca171c2b885771cce03ec2dd859f18cd33363178955068e41a2650c03512d22f6c24e8c96991308a4643c3a306dd2bee1c98b1a956b00d44b4809115f615dc24e8893098e2ad257dc03512d2019457d85a30ade325c07d4afb806a25a4351806516422bec1da80fa98fb168c637c3b50f5d316e1a3879c90070b141608264804b0094401808f011a02443db85c71cce25c4037879d18b630b601a896900de019c1a38345067e224c116849d0ce219bc37986ba9007200c4c08c2d18d71c7c39e8ca112e930b6047806f006a25a43ce8c5f065600944bc894d072e1a5434e869f095225d44ac8c2d0a862fcc26b825f070e06bc1c14c5f83ea094a616c7b700de1e74616894d0142175c48288c31dfa1c7c1ef8803130201bc046808f0122171c733879d12e2315462dc955199a0f942df8c5f12a131560478431068e0d1446d87e5112631ac6d64c2d9fa614e44aa833f12a1200e012894d0f66241405780ad0142230c3e28d710f6e17542eb83df0f4625d43fd8c77226e296453b830d0ed6186461647a3806a33e44b44025929a00d44b4806f011e1e8c012896d0d42200c2548699184e094a609c1eb04a5200e4a687a3004a25b401a8969225625344ac88031c1a2522012c95910062524609802512e9304e01a896912b216744b084b3016202bc35587f90f1e1c7c67b47a3806a25a44a687a3164225b460989750d561eba609c95910062524012c54317e61d8c185830d0e3e241405088c30e421c8c4c08f210fde00923d1c94d1006252401a896912b2241405088c318261aac35087a312ea25b42a18bf30ec60c2c186871f0e421c8c79080251301304e60987ef0f51304e04783a7182625d403789810302255462a8451088a328438f872112da236c34a4c55806a25a45688ec312da2584623c72117f1304e01a8969016202bc047809119fa1fe456887910f1e1bcc3af4803806a25a42d1880312ea1aac5cbc7f91d39200e2d1803512d225642a18133076626043d786a11f4625b2099c7ef1ce900d68b58b97006a260440181331292304c3f78b4e98272e5c60980d1026625244018c5512ba16844b089590a9e30ee248856c982704cc4a48803172e0eb41a180ad015602340a5815517cf16840914b97806a2604401813312921914047808d00ce) (ReplayFast.packedGroup 6 0x131a611c335137130864ef89d9134207844ed4c0f93b2083c4d04bdb93be1b7c4ec4bcd819205d25e2c49119492e560128017202d2dbe2a7879896b3182c59fc74d0fb52c5e3a787dc95c30c143ac4a83804a006400d801711fd29fe18180a1804a0282536c74f146d260619a8b9492fb09644b84033873600ca094c34b025125e63508f228eaf00940ca80768eab1d5404e875692eb1e5486e49718f8a0602101c02b040525b60158a6c92d300fc825496186960602094c7c50251257601e8eba92b30294640495588fa37524a8c79b1bc525364768ec092931c1c64549058a62387a461c74121e922ae054901c912700fc80f47b98c7a38923afc6412231079e15e81e68cbb18d4748456985f63c7220ac52722a10d8632e8c28850707e485a425d83da4302086c0c92045040631c90208163009400c8017003622b2057c025002e006c00c8dcc815b03ac06740ab804a2d62050c01904b902465048a531cf22862047cfc306b501be2ef8c7e804b00944ac4069866a0e1a033c4211c81019600e82231a6100d61a2879c804b22ac012803512d202c405780650d5633ea032c971014201a4037808f00ce0244032875d22d61b540fc8893068e0aba032c0a100d200d44b4802500de1a84336879d00ca02363fa87ba80cb02bc056808f011a019c0328bdb03de08b444983b1068e106463040a180d200d44b48025020201bc05780ad011e019c048802108f622ac050916b0ff225c452b86d90eba0abc85a86a1067e0f34336822d0762117a050c02100d200d44b48025020201bc0478067012202844b88a570eba1a843d5866d074e2cac11640a1806a25a405880af193501a6012810100de028400f802108f61e743f7806700d202ac0868a8305061c645ef8bcd069104360378c0e8157023c03382af216a2f12050c025006a25a43f78b0d0202019403484a1014245ac61180ab0cc62b9c59f87a70ae6031c8b640ab806a25a403788ab0cd902863f7803512d20e9c5a58bdb0f5615bc3338372804b040401a896900de04344a88025093a32fa012c569118622ac4c0810d12a200944ba80a1081e232a050c97d12e22604012897506c2253401a8969004a25d45b7896d021a254405086190f921c7c61940a1821a25440808485015a02ac047808d012201a42688ef5096212cc4a48961074a171c73380a10bbe16e423d8c570941028648280a10f9218842eb872d12063202012c10d12a2150c20a897d004a1b943738c5912e1105601a8969081e335a086c34b082a25f446188ab0ebe04344ba475f92fa00d44b480b1015e023c04887f70f1a1e44356869f0f721d7c4aa83ff15c104364be88c3130222ac037808f00ce25c4086871f0e421b544b687c107fe25541578ca10f7104364be88c3115625f44c087c107fe0432461c8ab15cd10564bc80b1015e009436e895d082a334c4ba4415804a1b74080848500de0244034854312e2134425484150e3e1b543698a5709de454c461896d09662c5c4b048c3806a25a4037808f00ce2a1c53f869303f242d478e86a318a910562a18101090a00944b884d109b21b9c37280a111861ed42eb85d11faa20744048a770ed221444338833101e1054187839d1dea09841ab835f0666038a60dc39306b11056254803512d201bc18582e3129a01341cf8c1b12da1a8c20a4c1b806a241446184ad0cfe1e5431682150ffa3066069835a92bb009448280a1118626042eb895d12ea150c37286e7217230845e385f110e62c067ef8c7a92bb25e44c080250dba0d2c080803512d201bc05880af015a023c046809106c204a44aa8c1b0e3e30643e587c919321e4466f841b0bbe399c2e886670ebe11942dd895d154a16e45808173093a09540fe889298370d2c4c0812912aa009436e8101006a25a405880af00d21e2c34f897114ae128461684d29833009436e8101006a25a4037808f011a024438f87730f961f2464c841b0bbe399c2dc85bb1a1a11ec8b4907507aa0f7c5d1c66d159f07fc85e43619302009436e8101006a25a403780b1015e023c04680910d5a1e2c38f87c91932177c73385b90b7611ec336821d112605cc086ca6312a9042668685b88203040401a896900de22ac3354101806a25a4037810112c204244bc86a112da12cc08688ab0ce20d842c1854f12ba15dc21ec3690f390d86047808d0122177c2f091331ccd04360848979006a25a40378361006a25a43578c2322d504260808961006a25a4037808f011a019c048879f021a1a8c567866512e22e8c4c085eb021216942d48c191eee08b4094801d12aa446421e8c9c983303dc2bb4ba3806a25a4037808f00ce1d1c36a891d03da32ac1574acf806a25a4037836091570a0c4b8410d806a25a4037810d06c325c43388283806a25a436e86fb183504361b0879f0d7600d44b4822918da04044b0896d06c200d44b4879f0d7608a44b8828303fe04344c08091011e02347bb80af015a42f41ef88ab12fa2b2c4aa843108bd22ae01a8f2f12d10d86080896112da12cc01a896900de1d843568a83129a0e5c086867103fe090448288c30d021a0c3c987950c5a3cac789873120a222aa086c03512d217ac0864101806a25a408089750d561ab44bc894d072e04044ba803512d21a7c4b686ad129a2b3c4a88ba3048201bc1b081051a420e1a1b0c03512d2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48b690a9192a4570274084522987be484a913c479098d48968db9193037e488430384332435488e2838548a4433e542dc402f8d5200ba90fc0170045487623e879ca437006c90cc0171175485e86187c0a42b03148f852139be21eda904d031149147be283878ca36f47bc8db920f23f310b400c421f843e0b7a8f7d1b7241e006417e8305241218dc33386d51a1a464c8fc8157032e1f04055801905fa18dc0fe830506820cac36a91eea423162c26351ef883647ba907c1c7241b06fc2dd520b8f6e27641f289c2a413482432091fea4130264010801d232605d403984a2a40f0a9c0fe5205886e10e400c52039be22912900c7cd0f96472439091cca3ff0c1417e86d4a3fb26dc52889cf073a26dc5468a3ea3f347e48fdc1c7037e16f28fcc01d02ea16fa8fbc12913b947c60ca8174a36f026c8db809d23e210ea8fac6af23d147ce0c089e297e3286c51f8bf113f147c68db809b003a181c53485b920be13740ab8175032e1f048f84b87865e2e1a8f8c021094618dc20d879d06560d048f7ca45138e2e1c4ee51ed947227cc56b8a14984f309c34e51eb940a153c50a51e9830227728f3c6790f8147964ea854f13a5478e2e889fea3c3177c8d951df841e26ba8eec3a5209d476e7298a5284ab1abc12a51d9875642728ebca411ff2291a8eaca33147a26d471289cca3a7294c2f58a18a3a3473481891cf8bd6283a8e6c5eb1421472e4db8a35147e07844e751c9949a17ac50a51c78966284a8e2c4b313e1470e2e88a00a38328e425989f29a27344c516425584aa07f28dbd1b7237f18dc01a51b7a36e008426e84a2a37b17ac50951bb8bd6285a8dcc32105bd46de218875f0b7246d62ef841b23671f3452351b18c7a1e728d7ca45235b174450151ab86de0dd41d480fca3530cb454651a78a0e1282858d0b10e4204044565029867e0cf2771d0290f32109c77151a594be0e0a782cf051141468e03b84e51c41326e7768c9aa34306f40648122a33f01cc03a8418a33b20048cdc41d083e29628ccc22907460dda89fc019227d465e36f8650a32b0c9c353829291c70cfc4715193a0be34342df5191a1f20dd287ac077219e43d262ac21b18a9463e0b885baa31b1e741a08343008d462e3cd8372a2a718c41269152a31318c4349869d0d46094a8c3c6310d46461610e8abaa3070d0c1a09158a3031d8c5cccb9909a145fe1128376a2fb164c2ca84c502322e528bdc80f009945e607b88d2a2ef1a7434d86310d7945d608b859aa2e718c4351869482bb05640ae516f8c1a45ba8b8c117019d45be30580a08de3018c45286f0a2d7175c29c8efca2d3266c7068a4aa2cf0764233516380a60a2a8adc4ed0da545662618046a2af006c45d51538d461a628a8c63d0d3a1cfc3a08018a29b012c6c3514989861a7289fc0170036241a89dc74b0e922e52899c84f103144ae39e87f10fc1449e2768dd4a23b130c2628017008d446600d80170032244288bcf7d015e1a1c2cd51158e9a1f92889c63d0c76010a698cd3101fa01c411751118742012c134510f85a60ca2886c521098d38ee71d859aa1f30d0c1a08906a1ef10d43ee45878a9e161a87ac0f306e143763c2877d05bd433e206840b00ed430668e90fb033a142c03b50b58b7616e40b590b389ca01da854c9210ad1428620387fea13b086c1b7470b8e16004274cc6951d321a62742c7f51d09426e36e8bd2a11f1d3c50942a985520062844c6110fc941d61c989bea0d31d4c3ee505d96621f02829c5c71431412e1fe83fb00ed410e3e090378812408e2038076a0431f2c5a48bbea03f0a841ea501d87a233ea80bc7390e76005a012c0252239402601291169ffb00948894011804a0042598c02516613f3e01290529f47009481b4d41804a3502553c025154d38a60128e289cbb009472e4e23804a388a6abc0251aad38860128e208033009400c4017804a005a00dc025003538ee0128e3a8e2b009438a4817804a205a685c0251a152d560128b54976300945d84bb7804a2eda33cc0250cf11c36012870c958300945604ab9804a2ae2555c02515552af60128abc80a700940294ab1804a2ac203bc02500ed29f60128a7c94d700945354a81804a2a027c2c211158a0b241ab4f7d804a028400b801b0032011c34d4f678c6a18dc4844f61804a006c7b04f4b81a60d6268cc0250c0e182468c4f238a1615da78ec02504524104337850b22213c365f08795070d3bb601291149d970b7416d83769d8303cc1d28df29d77009453586d49d73009400d8f669d3b14ac2dc4e9181860472266c1c7099938e66c38eb90c41389e258853709ad3896312820f0ca5387e3cd86991bee378e18182529bab1b6436982ff055d36ce08f81c89b5b009400c80170036226a67ec6d319fa1b5a690c0250e6e388436b87dd19fb190467dc2fd055d33e601290f70f7533de01287f51cb933d61d887f920b9337e293847f09dd335e01084e90561334e3548694999b08747134cc5868e0d1445a4cbf8ea61f925e6c1bd179932e63128a5a99431a7c34a4c9d8922134264dc16b07b5322e29d876299030904122821298f714fc24784d098db1d0c3ed4c6b895242da634c43508663dda08dc11b0125319e28f8f7898c3108419a838a98b306044dc4c57a062272262ac24d052130ce16c83d4985b1d3c4e34c2989da) (ReplayFast.packedGroup 6 0x1c40b48095055d4cfe8338659235e29a499c533d81ba15b299dc5d113f54ce69248e3f2646006299bc6590f394cd62308465075e359a999cd0d25c6181c3f0533199961e72997d13304254cb60c7856ca65702bc3dc8dcca61713948f3525b822225a2833d25b20ce1aca061c0c30085419e9859066a653103c8f4532787460dca992c175055214c42de52e7a646139497686d5053e4b9a991c6d305fe1b62990ca6313b1496604c8077055e03bc92c86d4a63f4c743908c7f13bd4c7663f89da9e0b005c54180b100323c1489f531b8dae4c6604e82aea62f306c4e44c73802e2a0c0588019114231cc011531581321d7496d531381321d72988c74f053e1b52987c16f0125120619081f9043207d424082dea61b1b7c317530b94e218e47ca84a324421b4c2df80730e96070495953099b1e18e4538907b0c121f4c85b86d505f602ba983ca4513ba18bc4e3520ba4062914327920aa60b1d4c127869ca5fb1f9497185b8a0cf496c1e692fd20ce4b349105303a58a1f2a980c22506dd4bfe18d8460a0cf129491092df0c0e484495a84a30d661d4c12780750f720acc83352fda4b61af297dc34123614bde9689220a5c714ac68652dfa442464c2b986092429496e386925b1f2a222295fc0f901e2433c03b821f0125496e96f92bf090a4b8c94d86a7064e01cc03a8503094a48842df92e50bbe055c7088573003a405c6ea86d70c460a5c2b482af013a0b8430b859f00a6496c0ff802b05160e341d192f6a5f3278463f8a50a5ef308c7a092f50f9a4b1c63f891713b226e44ed903516da3f5446f8872a5eb279452989cf25e70f941e052e3a5c64afa978c5970186386276bc57325ca13ac97692e7053e005c89f80b11b5a22744848181171e38cc76b52ef88422a32976c64105521b52975c343019d4ba632082a30db14b6e0b2816f25b601da973c077055e03bc04a52e58b724b3c2df52e39f2a1ae439a8c2aa5c30f3447d52dfa57e4b7639b83cd25754b6e77d8092a5b348541ba52d7943228f496acbc313ed4b4e12287fd1fa9308e1968c22a5a3464c2b992cf8382485295fd221257e4b362ef92cb9c2e291a964c397135d4b1e21089e2a58b10844ee52c393c6293c50c899b066a10847198a8ea5830cd42108d4714c60efc46f8f8116920fa46b9803b14f14afe1e688fb256a4af63a292bb8fe21f7295cc20f13994ade18f878ca56b181c30491b6a567005c0ba52b19ace1192957c64303f600640fb87450fba1e1418352ada49a1f2a955c3a706e14aa600c88baa54f0d1445d5299a05a4a642cb528f867e4a3a952c6ab09454a8e21b860700354a861c989c2a53f27c477a8994a53b0a9436c529b8d5a128a94cc60117294a5e3ce8347068a386294aca37235226ba8fec9cf065a47f2949c65311414a460868598a51f0d1411852598f36190492c528d8c9e28b2945c7370da94a263018592a4cf0cfc9335287854222ea942c181250726844dc89db13aa00c44c35241a482286a940c5310eb949fe020828aa4fb06046d6527b8fde2d2a93cc65914e21a8c5438747244e317c34e5277872e2a3293ac79d1bfe0d0c04952738fea2ec23ecc09b0fb149c64ea810f130d49be8679198a4db0c143ed526b83fa0252932c9d3141604a44de52638fd62ec292cc0cf0125483e8678370a36f006c8dac01924311f6604e843a8faf1fd473043cd883646dc8da87d724c619648ff9259093a483c1e6926524a6025c65243cda4ca1f6436a83cd0f3949962dd83cf09a5496693481c70fae46d4931865923fe49648db841b24924992934d2490b71499e7768374a4c749643eb922124c646d48db920f08363e54932ccfd0a62006c65252638fae46d41828f9519f949868e58a4ca4b310c43eb4cfd8dae0f442df47d799fa483c8da865923fe1f5c21d4ca5802e2d323ebd259241e46d467e865923fe46dc242849d24c2241400b88b7008e02ac3eb87d90c0642dc36a8911244602c415784b305961e346528022a4c347fc2dd8f7b02ea01c467d86d508763dec45b8043008a011c2dc84eb15de42dc39b89110162329c0115259a36a33f432c91ff236e49640e38905003638fa92fc01724bb006c91d5259a36a33f432c91b719aa38fa7bdcd77002d38fe9249259094133f671f920f087646d49078e3f14d2006c91087d91ef633f42514e3fa36a0c147bd8e3ea41328c45288a4f241228ea92dc65313b231fc51a4cfd80ea33f292cc0751ba938fe1828e3f19f9495e24e9255a32605cc45d4b4d969a241a915ca91245616e2929c0170a5231c2928cc711175493651b8721148148fe8678c498686312291cc9f1135e28dc509923f132948762cd85930b4204328dad1b7243a48e48da924ca49f0ddc90a85bea49b1964912524b8eb602ba924c50308f61282923c9e114a204a44e55239a43a46dc21986592471432686489a6a48b433c1ba5239a4724894303921aa4870b7c03b524193aa04a44df523f89663e32013c027119148f68f289d5181a261a91dc5d1121948e604d8d0d23f547de8fb89c6a46f06044f24ae595ca2352912c79d0b7616e4066922aa43b46dc9079225232605cc1e7922b0b7210b42189237243a37f291bc60122ad48ae686847b012d48969079225087646d49155235971e15cc74880f1246745642cb5231981e26e2917c393139d)) (q (ReplayFast.packedGroup 6 0x42483380d9050e1a7c3568a43148e3b5e51b89dd25de26ba143cf1b01b2042483383cd1dae48b414392e923d1489629684c8850f1fec24f90cf244a0a1c9af9192a44b199c32c84852672127c91f8b9d023a385c2ef92251582165299cca4d136e27e45ce85431dea2672934c62f138948b652392f524d13b5e76b92e924594c961c989c6a607433c643522d8cce196452391f7148e48b497ac5df1c2d48b6912849f245a4912912c34124493b5e97484a100e649243338a472586385c2ef85bd242a332c76b8372a5d31a8c92c52e793be04a44e440c98192010a961d2650ba247ca941c28913c53c6e06c8f1aa4b3291c921d24d260546ee8dd8a50a2ef06f42cd4f1b813634344444ed7874a46b49614e899e36282a71fd31f0f91036608490670cce196424280d90d3e1ab471f849f16f645dc92186d525da3a242dd8b7b0c2e15ec2ef924325da1b542b185ad1dae167c3ce832b24b206041a488d5122e254c4f089d11342276c4f28dad130e02cc72287c91ae20b841aa8d2f1dc6207c6465259a47e4d4a921c73b202e00640588dad227e3ae49778908a2ef419c32c8e3f093e042406c869f0d5a199c1e68099034245dc36a92db0b7606ec30281c50f3a49d4195828303f20604781809324b2235448b89531342278c4ed89e525060e3415a8125151a109c2eb85d51e8d45de4448b7b09921c7c3bb877322ee16ec2ef860526a945de0de81b52486119c86783b703022e944f290e797f22752744d3411c520a7c9594e3fa0ce036432c92491c7e1b4c36c873911120aa206cc10920ce199c32c83cd01b2439c3518a7125d2127c744879d0d4629c499292471c8a4ce436a92ed015e0bec97a92e722ee16ec9088572a6731d2c3448dad130244fa992d23f1bfe43e48c6932b11364c5638f8a62a5eb4d0403b935925653a2683386590212036487386a314e20f34974849f090a06843fd8e890e3e49d48f9818111aa245c4a989d1134226e44f289df0a8645ac7d985d7226e3bd43728f469d13026496d8ddb1d1216ea921d2db02ca1b3c92152e9a49238fc99c86d325d215ac3fd8465037606d42de50e7821203648338659079a121435d932504b2127c5bd84c9262a1fec143879d06564d842dd85df0c2e4d8c1a180cb002e2e94170831b03b211840be838d0b5a439c38f86d515c63d0498f829713ca294c4e783e525e94d8e2ef825926a60d2497680190e3e0b84873c7c912fe24044f28a4d14a627e42a190e70ed14d860c98ccaa6bf48547df8d66850f3c0c1438464a6a737fc9a990f8a62b2dec04c93150eba1fec2dd86d50f3a06ec0fc82af064211929aec0f50ae54d6e2cf810d0b352dee2758b7aa6b30a7c9abc31705bd4bbe19a839725dd4d4e44d8421169949ae154926a968f13ac5a353318bd6275297cd3152429036608490670cb212141ef80d90d4629c497c849f219e06048f9924711aa245c4a989d1134226e44f289df0a8642f43db820b0bae3bd46b8913709fe3d1a97cd24911124ce27a5c2d50831036608490670cce196424286bb264a127c99885df25f2177c86783df0b5a3d049ad857301b21b5414b82cf00ee05f47a5931f120248bc97acc2313ca293452989cf25ea4d4c05b83589e974d6461187c915c64d5c4f28a4d14a64bd405b935281b3177c61185ad0e3e3814298934f0b3e1d7453f805305c20c6c145838d0f922b8c9ab89e5149a294c4e7899d1fba03645658f4b10b23d4c9a9535b98460f7c068819d08320b3c36a871f26ae4d663e4922ea6af1f241ac89cea66316e42dd84eb262a4cc29aac7c9147e286c7f589f8a64b49242508e3f0da61b649918073003a4c9404d875ca6a3065c665534f81364c5499fc6050b7549ae36a8a7f24d61d72998c1972661471e51b89f11d56471c26852dd8b7616fc3038d0ca3db0f0482ac3bb1ebf06b40b04109a0ce498c0844af3942230344c94ad79c6e284a161c76905861d8a240c3c11ebe0ef2144c5d113a5042614486090b7605bc049816520aa140c03b83cd20ce4b7408492db0d9e1c7c0de81571b1e026c33386590c8a12143ce87df24ea1aec2648aef04b20cac0ed82b509020c8402482df07be2b5c8f68af323da3fd49aa83c1077a0ba414c885d10b2213c10a90bd11a23f72970c5d113790426304809b02114b7630492e09bd3005c0b4931100ed333e0118911116e329c4564289a5ba4cfc1448a6920ce127c3338659079a12142d6879d06564d3c9a886030fa6489c97686d30daa4c242db82970d76333c05980c70686005c6f4857326220bcc2d48077075e05f40eb828b033e01241ef91ed26ae2b5e51e8a1915ae27da9abd35715e72bcc4fa53579e824d549a98da911a14d5657989d0a6a73f4c3db83c1077613fc20f88091e6d2b8e57188d0999f011404a804106920abc1908ccea6a329a42dd87e51b1e4854066874f0d7600649378348a69f41ec3ef87dd0bbe180c38f874f002e006488c80b126933fac45b52dda5ba0a26833933f079a464c90a857326920a22412c19710494d3613b845e8513485432c879d25fa332c06686030c0e01c40cb81930b52489c8d0934d0d760ebc0a5828908bd4d36351932b0ad64d2e3e98464a693419c8c98659079a1e74665819703261fc423287770fb94d1e2598be0a68b00649a1d23b150542fe0ce90bea683) (ReplayFast.packedGroup 6 0xd1c0b980c124a51ad6465927901b20f342428a910b7216ec85a938d0a0613ac0b882a523721ad494d83fb07aa0d1404a8c728d6b46e446580d9216a0a9493c83cd0d6a0fec1ea8b7d251e1ddc16f51b99196036485a82a50cce4ad495391b8a56b036446590b5054a196436a866724f24ad416f87770d754ad646580d9254f0fec85a528784960c1a465d28701b24e641ff88caa50f03649438ee91112177c93c9395068a076c95383cd090a4ad41ea82a700321804522939d2737344c51687b50c9d4ad69cc939b254e4ad406c92871dd216fc44485df24f24e540ed83cd090a0f7c1e58327148e4e7c3008019049630e4183539f948a4e763db8f41145a1bac4998a3711e2284c4f88d3f1f9a2f0c7ea80bd0ff94e6e95392790d714a1e06c9395068a0f3494352fda49a1f2295ad395254e03641e692dd02e24e6495a8f9514ce00643a282a704960c7418352b581b24e549538685079a4bf41a292b5054e4e2c1ea52b78e8a1fc495b52fd879a4bf29ccd2a724f21aca943d287272f16e42dd850302d601da9cad25501b14e267749250a4f303641e6938914e240ac93c8345055a00649c9c17107b94e3606c90b5080e1f0293cd389261249e406c86391f2a488463886d30bbe4de2984ca71079a4c243a38d6f098d49e69c480d924f20d142695279a712036481592790d3e4e342ef84d327230d1c0118907271f42c43e4538da7120364815863924f22a4485a80470086241c15286d50e3e166c5fc8910a4f30f343a38d6f24f14e2e1ef91dea71303648c98173270622ea9c3c9f117e629029c2c52d0a621a729c1c63d0069481e31e920704a20062953c0d90cb24a9c8c942a1854207f2953c173254e1e729c0c79d068a4dea8efca43138e28b48ef90bca6ff09cc18352b9a57226d29bec8a1041e42f29bdc095012e024c9255329a65228129bbc3d707ba0b3c9bac3fd00ed4abe03b928787f6407a55ac2ad07b91a1694380d9067e0f343429375156a15bc2ce87a10f4e3e54251922106e61e74638888900ea07c411788b7012a228404b89111bfa1aa405887dd246b12cc38f8b68956b0364943833f0ae603c455a879d236218e445d4ab5a50e15cc0788b8f01b24dd41e68f95244216fc55a92af246a37f2957c601099204342cb52358d0a121406c928726ea2e3c1e692210bbe3e5455a875f23ae1ac491c4ab58bbe22242b980f1171e0cfc83386070f3a2ad445b88ad1166244481fc4b31a752ad65bb875f255e480c81f8a2c8d0b0364943833f090a1a142b792351f2a48842df8c71156a2a1c9bb88baa5270cfc1fc91dc956b177c19f86b9156a344c9bd81ff04364a4a9bdd3270d712ad619f875f008e010c45088ad0c4a194c0ff8375156a0f2c2d486d715de4de638f92678f92241a91ac667093e499a342d2870ae60f3406c868526ea03c49108f9511124ddc0238095012e48d430b9309236d4dde19f91b0a6eb0cfc99b53739c3237f2342c0d9250e0f345c7857301f203c434293730a0616fc6b386b926ea0fe45ad5373867e4dca342d375067e1964333849f1c523bb434253758d660cfc24f93739dda01dc342c68507a94a1e94384a4a6df025404b809318e54d566418a78a63703442b6528781b22ddc19f84d3235d481e9038018a33f1cdc8d14fb98da64c8c3ae4685854a4a1a06cc0d9011a3ee406c83cd26aa1a1435286a91f2a128c03980752636467c9b687a10b461e9c2308463065202640ec531b9f2a128c0398ccb0d524db42b787a7236224d2342c0d926aa3ee4342931b254a3e54039807526da16742dc85bf1112384430b801d1886027439c936e9c070274701535f866a4d7a98dc0d926aa3ee43428f95094601cc03a931aa6e304ec22f51d1948e291452091d123ad4c6e9b6859d0b7216fc4448e051c22185c00e931b18854dbe15786d6a6db4b942b9536b812a025c0498f04a69f40c44ec52f99f2a4b92909d21314893bae77589e2a50b04a44e48ed5138947d691b9241030227444d089db13be12cc12090e58e421a0a7dccfb9093e036435786a10d56196434290e523ea4be42d1859d25094be62b98b7b25f216ec2ef84c926d64d3c97892ed0e3e1f2491b536b96f64be42dd80550c2e06ec0e2928526d30ecc0a95365a5ca464c686936381364852872cfb9093e036435786670d0a0e9c91f90cf06ee0dbc07b832b21f243941a0889b113a2444459842126bf0e545474c5da6462dec62e468581b20f349af86a11f2a128c252807319964b943ce85730d0a4d8a9afc3cd01b24d549af9364984330844dc53678d961e729b2cf950946488403985bf0c12181c9728e11256615cc621874f26c71e843ee535f81b24d541e686590cce127c3ce87ef0fbe1f74304860726c64d943f787a726be332c41285bea6cb15cc97280c726660d243a78018a6c72d2c1d390cf0ade0dda9afc7a10fbe1f7499986090c0e1d3c9acc01700320d229aac4a51f7319643338fb9249201cc9a9cccb0f394cee9748a00a6734cec50c53298ba2292a974c5d11479332e2df888919954a263928872a4b348fc92283411211419e9448d6f0a5e1322084ca3d1432292c65389f681b3419c08480d90f824ba492c86a32651496608492e901b21c3492c52e9a0ce03643e0865923ce10442818dd5245b1b6478dc1f90f390a1e4ae868081b3))) (q (q (ReplayFast.packedGroup 6 0x430c8f782550d7947be8f7831b26952f565ea898aa473481c303922301b211ec44492b70035481e06c831908f611f40fb92cca3df0c6c22f8279060d408e4de820f134919663e0849920450c6618c83ff0f820c6606c847b08fa07dc44484790632181c00d82550cb21acc86ed3050d79196606c847b0b7e05ac23e81f70632180c44486070036095423c83cd0e8a196434e82fb235e1a9c1bf847b0b7e05ac24c807721ba0f7c77691dea3c3043c15b50dda3de437232cc5df1b3a09543a2847d09321ae403b83150cb21ad218cc0d908f611f40fb85bf063247848d751efa51e0f528f0c499209605ac24c807704aa1af41e68321228f1fec99a478587f6101e14e93568633036423d847d03ee22242df8319080e19661e4879c880f101c353869f0f0a05ac23e8ca30cea1d848a380210462177c2428077056a0b7c14e801b0a1e47845238f410f920bc44788a450e5e229c7ea440782d6101c8a3904a880f0f34203833f07aa095432c84990d7209d48dcc5d11489196619f8077059a4c0c35c440784aa1e143b983cd080e196400d86b500ee451e24c91ae9b3b27c45018a37225e284a35ac29d26fe0b7a32ccd130bbe12143008a4527364e7c51686530412271a203c2550d710c6606c847b08fa07dc2df816b11120f3432c86a706320cfc1fc847d07aa1ad417984068d6b008435a82b08633196406c847b111216fc0b5847d03ee095435383cd27160084118847d08f20c6403b85071b3a1d043c6901f85ea1a726cec021003633c61299384863311f435a8319080e0b7a35ac01b0a6e0b2c1ea8c5f2709196606c847b0b7e222423e81f704aa05ac2ef86b9148e196400d9223063a30e43c64659a35e14dc24c832300ed14de29185310f19101e14e82ff23de01da12ac49d235d07de4448b7b2646006a06cc53701b2101c35a81f70b7216ec9159397154a34341e591b105b20274910865904a907de29b80d91b3a07da342ca37148e27c4509924d0fc507de06c86b5080e3ba42df83c9111214dc9c491b10d0a181c00c8c73266e1e740f881f7094a1adc099831b0762458a639c7ed1a551a1606c86b5080e3ba42df83c907be1a1499b92129197284c60889948d0b101c06c86850a6e3ba42df816b111231c424286ab0d621a9425287f91196180473a923891971fe473a80fb1a3a185a35ac40701b20f3435a922b272e0d1480f46b59dd249441a283d503f707ec3ce44078a6e03641e688cb080e2a442dc85bb216a4e34552817107960b6435a93670fc91ad628192a509d6036435a8641240e49aa35ac503254a13ac04a91b90daa19649334407919614dc06c83cd26ea1ad420484070f7601dc3f387a10a0631c49b946b5879a03649ba86b5119633c41e680d926ea31cc8a38c712732499e31c936aa28f3e54639c3cd01b24dd429b86590d422dec8a384d2919714dc06c83cd1afa232c3e08c73152216e485a8095012e0a945be8ceb23731d743508f9498e7232c1e680d91afa31cc678d3090c0646e4456891119e2008a712c3d30db133c62428ca7116d31ce46583cd01b235f46398f9518e216fc9b58639199f33c436c4c7391960f3406c8d7d0a6e19643508b7b18ba49242db83d7068e4314049861691970f3406c8d7d0d6b14dc35580d91f2a31c445086b1113a1a9445684850d0a389445a4537919649e406c83cd090a1ad466793750a6e499c94d8cd918e216fc4448095012e0f2c36b875d0fa61eec639529b890a4e64281903726ea4a9c8dc936ea4cf49e46678537079a036446586b526ea12149338cd90f8231c49b75267a4f2333c29b83cd01b2232c35a9375090a2dec9338c711f721b4c3e987c326dd499e4659279199e14dc1e680d90d6a4dd424285b70f820f5c1a3936e8a6f0f3406c88cb0d6a4dd42ef8537256a4a6c2818c710b7e0f2c36b871f0e6e499a95ac537079a036446586b526ea333c34292b4a6eb1d7c2db8ab4a56b0f7c95a8cd918e2242445a937d113933663cd85b719b14ad69cc850326ea1cdc95a86d4a6eb4e642db85df273a0f7495ac2a526e914de66786b50bbe232c93c80d90d0a0f342428d7d256a4a6c27a850318e222243e08909116a21dc4478095115a22dc47f88a1012e0e4c312864f0dd64e544838603223212cc69f8fcd16ce134429b8a9ea72b0cb44478877006e2db464188df272321cc2eb8bc6a33f467c8d18c39227d35f61a28d7ca56b49e435c8ccf8d6a232c93c80d9079a121432c866716f64ad435693912732140c9cc85b7156a333c953d3990b6e2ad45bd85df228e0f7415282ab00ee06749ca92a724a54e56456802318a6241a8a3c347078e02548a35391a7424de4667c6032372333a9bcc5df1f7216dc9c883d6a56b199c32c86b5119649e406c8685079a4e5479792b526f24e861a282ad1b2a07f29bccb7b274213242ef93790b6e49241eb8347198a2424021803710ee223c456889d120e22dc47f8b4d048210a421387c90e5621cc6fe8ba511663f541059110a6f331c49bc86d2a743177c39b86090c0646e49768911115a227445b84b317c21e4c5e153958cb21ad446580d9079a4ad49ca93990b6e2ad42ef84d3273b0d1c1e3890718721b529ccc5bf07961b629cac65916f6036439b860923721b5497680950506134a95ad2790d752ad61a28ab4a54f071406751b98c12) (ReplayFast.packedGroup 6 0xb445d68cbb0d750b465d691d7175a050416887190a0a16e2168ca4307f605041688a6f05ae01c45d686bb0cc64de42bb857101f60ebc0a387fb08d14de65228141175a1b7452386bb04ea0ad412c89c7065a49343e584270f6e271c52081910bb20e4c7fa876515c629d25d6c1410de61ab438487070e2a1df43bf816b20964e2c9bc833f14ca4df4266842d003218045d68a46a6f3412c0b59379038e10b42df905f003613c29c5c16b0b754de6230846503ae0eda929c6090c0e494a9b7c4310c6e18d447d86070c124d263f88d2b2431494e04a9156a347494c54845379946036433886ad028214dc3f8822d123a10c40f5834507ba05c48d480190c0e468a8d4c745063e0c1a29bc6ad123a050416982d9044229bc53391a90fe214da8d4c41b086e10e47b04a67a716299a7b0c0b11ec23ae48d48f768a6f24745378b4d11f607042ef85370c0634ac3ee80b10036446438f9348a54f181c636529593ee12cc50c51fd879e139c2e051a38e861f827a7c6330d5a1dcc48e86d482832a140a04a6f868e29ba201d1bd0f990506201863302823d3c5a38fb909da468c20d91ff038e006465251a3968e3ee427685b709ca2ad495393789e9f03640a084031e9e18cc54891a3044242d28d1c0d9228e025c04a875d233f1b5415290b4a28f13b424186d30a5e3ee2201ca470282100c7819294880705049268f031a1e100a781c5df25f9100e201814101b21e7433882810b760f248a34d7b8b7616e40b584e100ed100e0a086ba85430fec6ca82a0828303643568141080632ac319814326fe44fc0b88f03156a35ea781c41b23f935ee3388b4d923a4dbc11644039e06050431986ad01b235ec19f86710456088c5a684cd08063bb48d184e50eea14325a6c5df0c664dfc0a1801b002e2d3420d919f02d6100c5a250f5874a43d26bdc63312821b5438f8d7aa71b005c7b04f03828232ac0a0863326fe050c35680d91e0618cc338891d14e61b5438f918f0162006400b9119113a3dbc45b537f8e762f72781c6ad01b218cc7818670a6cf166c08c85aa9e07050c48e86d50db21c7c39d84e50f96106c600817104a930ce619822c9c7310542cd4c0180362e54600414389d61ce43694141948e05043568143175b177c51b87cd16da25bc47889f1142626bc7e684b31a7e3c0c5e141438282177c35680d9175a0cfc8d7857701e2050a5d6ca37235e19142b187c90f9a2db473582f1138e24cc4788a4513e226bc2ea85710aee167c068899500962eb430f8e388283291c356814126cd2bee2b88afb0aed4d9e51b896f11e227c450989af16c217ac25985fb1a7e2f0c7e68f03835e1e4c2ad828686331cb443941418282036418c8a9126ce16ec2dc857726fe3c0a9b3c5bb0b7215dc20a93670ce208ac111875709c222b29bfc14101b20c648bc86ad13e226bc4ca8241222207fc33892958c6a18dc54888ba8633290c0a086ad0ec228dc72289af138e4a5419682411ae2109c1c381050632167c2ca4319935e27c4499896f132a0c64025820b1c4e09ac7b3c87310c20c42781cf670ce208ac111875709c224220a1d37f0f3905060a08a47142617ac6ce4141952216e42dd841502824d9c3ce4141879e2a942c9859b0b5605040a18f02a717139c04b538989ce006a9bfc6350c6e22ea9b3d3670b354df65a283db05fa0ac29bacb41129946a61cb91a8a6df0b641ec53678c6a18dc021526b8d521a843ad926aa6af433c16f534b803605c42e05337a49a291a984c24113494b7e39b8a56a5b30c9482582dea59b1a8425352b58d56129a952c241135d4a6e67191e8a3af177c8eb529985fe0bec34e5279828a117a18ac6070c1241a400d4255a0960f6206cc0d9003e11ec23e831504aa16e2935c02f0d6d493e4f18a19141245b619a8b6e9eaf3d5c4e643cd8b462e3a18ac7c10b7e22243ce83c92185095606c847b08fa07dc12a801f079a0c54935924f25ba384403984a722da4b7a927c60925ba007c708807308f600843339337249e0d22935c3150bbe036423d847d03ee4b2a927c3a7219e493a933c6010c0a006a342cd130d09484e2ce9298a3df14c43ad516d9c221e843d388249eaf28244da8a330066266a18ac0d908f616fc0b588891eae177c23e81f704aa0f3418a86070c061fbc00d906922da47bc9098275142649462a78a37238b47142c15213a2da1ada8f7c7ef0fba0bfc24c81330d6e412c6b391ee862b036423d847d03ee46bc06c847b0b7e05ac4448f5708fa07dc12a847900420f3424e8315003614c4300802f23a1407e19f83f9074e48e23aad251138d0c5623e8479093a126403b901f0d520c543aa86b507be484a80fc29d0d6e1e741e4928f05be0be480f52519d0626ba91cc3d505e611828b6c6670936101e825840700ed3d5e06c847b22da095400f83cd0d561fe491c84a700e63d5a91cd36d0f4e16fc4128e10a2db09548b692178fe61eea8b6c0d908f611f40fb91af01b2095423d8889242e16fc0b5849900ee45b42ce87a10c2e0c9429b516d81b211ec2df816b04aa007c8b68572a42f181c639801aa2db1fe48b6425581b211ec12a85b8a40f430c96c431993e226bc888899484ab036423d801f063209542df8889242d095618c80d908fa11ec1e681f7240e48e423d88890c0e006c010801f0b7e384403882b30326)) (q (ReplayFast.packedGroup 6 0x256c9aa429f913e4b6414f90170bbe05042dd85b909ca01dc0b28169195a228244fc29f01b24b642ef93bf04b21d84960912711fa24fc51e89f71412278c3128ac719720b1c79b832f04121e6476884ff113e1bba79bca0913ee28f43128ac719720b1c24889e312f624fc47e87610b5a17bc2f88f370b9e4cb47644f378f2e155484b81dd03be45943e3872d07860eec40d81831e6d4b062dd85b909ca4e7a893d2d9053e405c2ef9127258248ec65681a10bde175c2e885d51402247c4ad88dd137a320c4399357a06a2f1a893c29f25b2177c9df9127258316ec2dc81692165449e80b85df247632b42dd85b9037e06d427290cf16b532b63208143195a006280bc0210c7e449a656c73b25d90a7e06c92d90bbe05043b082b5053e23a44b38a3313b217bc2eb9017195a270c31785d51f5132b64ec892b12ce23a403a82b50baa47c47408caca02f05049e54c4d8c7e13b42418c4d1c410a7e2ef92d9053e03649df85bb202e4afc0628576a57f16ec66a832300e201d406c817527a64b6c0df81b504321dcc23383af21a215da80bc5b909d616ec66a832300e201d48f8873b0d9e15dc95f92b29ef7235448b8953278a276a14fc071056a4b642ef93bf04b20a7c47e893f12f628f44fb8a0923a6278c3128ac70bd617bc2f885bb0b72055c5e684150b3216ac9638125066a298c47783c31cb21e640ef8393212d0a7e66a807126ae4f549e985bb0b72055c5e6816f082a405c7bd829f0daa188c61187990b3647942e891c312b623746b493a925814f5677d871f14c64a0a9abccd5277e0c8c03a822527aa16ec0b78f7b053e4d5a9ead28324764c5477d53d3812605d42dd421984320a8c16f53d18c7e13b449053b586864ed29e7c041008a4f261d1828aa5b3177c96c86f9216932e651e89f71972282296cc5df02824f0c96c8a910b7616e49e488a0a79b13943af53cba3c628ca96cc5df27864efc96c8a910b7616e445693c982e213ac8ad52d98bbe42d415280752792086496c53c98bbe42d415282b527864f241fd8a6ea79300dc43b888f11fe4f1e2f785f127524f162eb9354a78718fc276814326fe4d2a9e0c16b0b81326e19f8c9b00ed456e320937f0031355e2008323054a089416f4bad867e3bb45d64bff910e242431f915a966f05cc1a38a91166e0f7430282ab002d221e32083451aad15160318a77110e29642a28bfea77f050435c53bd98fe27629ddc2a3043d4ee69cd8076a3e316ec66a93790aee4b6c8f853b7802e3ae2288c5110cf9004600887c09d03175c74053b5818a0dd29d9ceed067e4ec61eb83d502d64eaa789cf130f960b941768264924b18fc49253af89fe193a9d6c0a70146090413553ab854a01da9d4c6e909f630529d3c03f007a1a02561c72d15854e96272850ca747018c53b888714b215149d0c9030c4130de2428c3701b14e5e166892c9127124c374864e85a314642be84750971050644982d1194a4e5c31986fb028219c45e493a1246d4e5e4498a46a6f303c42bb4bc9a6f23cba449cca505a2224c37d86330ce22f249cb93a1843a089c9858dd4a72f329416888930df618cc3389397273b103c79753978df618cc48e930b0db14de616c86fb0c66088c00884e51ba94c7e5208eab0ec5452e1c68d431c65425653189de9127224c5e492429e9f0e644c24bc985a20504598816b11261bec5e492fc9daf26bc6188a3691270b4465287050282224c76b86330ce208ac1118dd51e5e13940084ed794860b4438281410d5a3b5a449c2d10e0a05043568ca523d21c1431986711e9e1eea168c89314a60b444f28ca52296291c319909504520e8c3388fa30dfa43e493784ed25c9425652889cf245e323a5f3c5db2129224e5f38a3b1126292439082d114c627828a5c8930d753e8e11486331f4619c26a1c0f306ed330e315867c97cf2f9c1688893194a1aec11492430c6619c47e7939b250608a477b86330ce21bf4531931f0bbe4e5c9374c8f8c5e452c5654be791264de41688be7184618cc21087cb1e52350c1f2862f0dba330a5f3c2d118462f9a53dc4b3191e29ea5f3c89305a226e41c989db13be1c843e485df26f218cc652939d13a62f9c3388ef70dfa16ec9cfc7570aed4e7616885d113c54de61688893248535e61c989ba91270b4465293790c661bcc4498d790ce208ac1118dd509da43e43ce5051809626726bcca5313ca1ab43798633194a273c19783e50ce229444db89cf073a35e2449d3790de618cc1688ca5112619c411582231baa13b48288c9f12114146652889326f21bcc319867104560b4411186ad1baa13b4828939d25de327c44e539d993e22b29cdc0f90aed4e660b485baa0a3327c44d489385a24de43798893149e272c4f0832f07ca18cc2108cc2a007063c8014cc387761f2c14b8cc291270b449bc86f30d5a329444941a9836206a27dec3e5065e0eea4a2c62d20a108fe11f8fbc9127251444989da928b18cc4a28a629127308c7228ae30c66245c4a989a1137209045468387084e224c4a2c71f1289224e3e4867f1ec61a0c449862b100202d454dca9b06b506a60d48136a6f3291c16886ad26f14e5e3ab85baa6f33b5c52151d7872e2682652c66301b12eb643d83da85a305041688fcf0dfe1bf40b5904b216a16fc36484eb09da09541ed90a5083610b41a28ca485a3) (ReplayFast.packedGroup 6 0x50c36a86d326220b3c2768cfd279d4ed61d4863f231603a49e74cfda76a005c30485ba8f07036439b807709ca4e9467e87830fb94f1e21c92050036005c48653c5822e010a690c4e51a414f0e392916505c61d929dfc6e1178e41dc1ad8ed10c9a15b29ded2e50aed4e8e1f082bf1a0525b6312896ca72b1394972496d958a25b43274e638a9e398a99ac2fb03e6095a95fca6313a945c60b98096998329ac3e04c9b881e0dbc1bb8341081e1f043808a6b0e06324c07692e509da42ea649c16b10f6326a626c92121692fc60b9834722e105063db834d198102b605681410d652f461c98bd083fb0ab40fe4bad940a40c4504421f942a40c450c40ad8e1a087c2ef8141015a28d451f862514a2250c480897f0b5a294c9df89f9186e17445058bad13ca175c62689cf065e40d43cc8fd5107621646498a1b17e234fc7e6855b1ee61ff40f292f29927273c2d686010c0a44fc170922f065e0f94565835904123d4c05c84811ebe3ef2626ca350c4a291c2bb80f9102e324a5d6ca35147e189452989f90ba2282c2ef8943120225fc62689cf175a286c5f88bc31f9a156c81a92d2a3e309143fe4bad946a18943008605227e10b45238bad0e762cdc4438906989b18941d1833f17164de471a821b189a291a649cafb0aee4de430280f91925313662689069ef31e347bc86d69927313465689068eef1fdc3e1846903ae2d5210fc70d028202b451a8a3f0c4a294c3bb89e523e24efc61b821f139e18bc36e8a472582324c95f421f828202b451a8a3f0c4a30dc8f887770aee03e4523821f08164b0210fc817043d47c605691daa3470e644ce4777815a291c54891a319aa412c48386f72799087e2dc84e50b76335406c91f10eee1b3c2bb93790eae087c48351a39522335448382ad068a35f41ed81bf02d6205c6564ed9868a0f6a740c2fd07ad342e3df914f0f762d546858197232615da60fcbcd0b352ffe76c8798911b007407e47758746089414544fd983e316a1a7c34f0ad902b638680ac879717ac4f442198ca613f437740ad815a08640a08a2d146e05045228d130f921f345b6872d12de24cc478888d053f1bac32882c50f6d02b61e580ad13c2086463f40ad87960a7c10c81410f921f3438f841b0eea05cc1a38a91166e380c8d18e81038a02b42d485708eeb221c5ff8909102e13b482443cb843205043ba93bd02821dd410c93bf053e1f3420d87c90e3e3a041e58887166e4e544504f7b8f2632e654f86808eeb1dd465c829f04321f243e682f1266a39ac7bd892f11da28f44ed8a1102fe175c7e585d5129a3d1c28d8f6d16ae04ac2c44f7b9cd61f343128c3715f64b1c5b68625274e2be43e693a9114626e44ea90351a7e06bc7bd53358eea086414f93bf263a1f3420d87c90e3e189461b9335258e2db431293a715f239ac3e693a9114626e481a84291ef54cd65ce857701f24b9440b84e523e2433c7158b5a8eeb0a7c10c93bf0eea28f43128c37175a1f243e6871f0836221c47f8b3707951dd63ba829f043205049df87c90f9a1c7c20d8e81266a0f2e19383cb0ae216a41d7904b08be051c2bb53358f921c7c3e6841b110e2cdc99a88ad272b18fc2768cd501aa499a99ac7cd08362cdc3e4871f110e18949d493a30ae2167c9ca43cb8dee13942df850d0dae0f2c3c19334a72b40d4443857707260cf42df84ed272922364468fd4a74722d45d6c4ed209231323bac29f277e05045d680730dee13942df8e8115f622242868b9d03b21dd436b8cfd07962d6a981c0a90146257c25984d69d0303647ca9049102d2eb618c8bac997308644fb8cb913a227bc4ab891b11b23f2c5b687cd0baa3a0265cd3bf13ee27bc14f82190ec232e44dd93a9206a175c46c895712362db43e4872d27453a6e82593b099730cfc18c8bad0dee13943af8c711bf222da5d6d3b3193601dc1e8939b175a0362446c42910e50a7e10c81410ec20a7c981893f12f628f451989f7141232e44f1862516da2b1c16387cd1d3622342e786eea60705048f1933b053e08643128b6d27522be49d387cd1cd617444e988a39f963a0214fc141053e27dc5048a33197228f43128ac7058e25ec47e87610b9e1bbc45185d310390a7e9df824b8ba209d210cc24b1486092c52785df277e4c0c4e5821913c20a7c2dd8cd50b72139403b816502d2242465693918dba18ba14fca3b056a0a7a8b8c0eb22e10a7e14f89e08433177c85a86f906464f0c1fd8218a6074c0c2ef8141272216e491084e527714e4612593bf0bbe4e444f08a4f14760ad414fc5d512ee24ec47c829ea73f091c8b25391863242d2981c24b224f281c6abc5d1149d0c6637c8d56853f17bc2f885d71d022f1c18c87ca84330a9453782191211092e0a0829f145a0a7c5229127053e05049df8d13186e092c4ee93911f971bac7e5424b8bbe25bc49988f1146e4ea4641939f0b762a442dc8d7b02d605c445d807709ba006418e824b278a271c81a9302a78b086c2bb80f700a64f229cfc2b5272325bc49988f1278e28da981c5ef0be24e4296cc075044a0cfc9815127853e46ba44fc09709e10a7e2ef8141053e205c44f91272795227e14f88170dba4b642ef8141277e096444f91278b7616e484bc1951e6f3e542bb489f82fa227c65c862f2505227e86f8f3725061edc1f385ef0be217442ea8a01123e)))) (q (q (q (ReplayFast.packedGroup 6 0x1f7c3ed8433086a1d3492ec017003249729fcd06f27e54d3e9a789dea7e7478c9f4c5d1175941be243906f160a4fa451f93f327ee473498e53f3a6764fa68378487160a1ac435593e913f24fcc9fb8a1b096638229f9c48720de2c148ed93e9890e4fa49fb86b10d561fe49f989d91356283c73a899126bf10849af53f3890e4fa49fb93f313a22e4c4f453f78b3a4fb29f9c625090e1ac49f989d509664fd65f089a0a7e7121c3fc93e90d6239d45c989a71c8e26329f4d3e925062e4c99c53eb9726269a9f4c48725374fac90e85baa0df28dc9f48a47090e1ac49f491af253627c44ee8181079a284c2f584b3135e25bc49988f120de265294dc59d2535391e21083951c8d4fc600f811ca7df10844e953ed8b264fae20a85b8a7d3121c3f687db0e8a1f7c95393e7886a46da9f2c7db15c21f7a9f1c38f13952b8674e8ae0a7c310cc3f253af886610d49c6477f845619c2243c487015a498c3bf536f8a5613c29b3c57727362cc459dcb3b0f814b065098a8f13294ade6a287c082eb026c00f84e702ea170293fc7eb1cb943f627d93ae9ed314bc2958483012d1d6604d80990eb1121e24391af24fe0b3c24390fd0eb202647b450fd890e4adc8d74f698efe329477d492d859a29ca243c0ad0efe329416786bb125a096493f874f0e9a3da42438ca5015a1d343a782cf0d7624b47b484cb124a18cc9e785bd0ce20874833d0fd012516f67e786c102ca16f27b4c0ad1802349466a84c926ce419a496d2c1044e3bda2c3c62b0c5a20044b48f690b05121e4fb8a3d143212cc525854312f624fc47e8a090b0e044c08781110212135c4968487009a17a452f880d0d0218b43fe527fa4fe4f848d7527f8efe329405682cf27c64dbc265892524fe1aea95ec633257937a69768de901294f3e00c801724753e8e1d18fa2a4ff1f6c3f284350866112422293cf0156006400b866524fd4dbe9b780aca7c718cc04e84eb24361b6c78d82aea7c31dfc0568ca527b34f543f253d792a60fba9b7cd6f1a4a10cc60052b78efe329404d8efaa43713ac490520f860a10d46d680b10036006488c8017121a228419a854f1965467e2758d9882a706e40e18152a0db005c00c906d1141456e1d1821b06ed402e0898bd09d730e8c9074d9d886a1f9266cc433086a2a0a649c32108bd1dfe16786b28a6f1d1421987e0859f0b3c0568c9319b2177c30386090c0614dc6ce86f30efe456c75c4537815a180c30486070d5a32949ef900b233e14dc38a90cd8ae243342bb519f815a18dc695921a99b30b3c66c8c92a01702b43be900a9ec32a440494cd9815a3d8466c900ba6de14da7b0d38b0e29336631987370de6467a0a1c6330285324e16780ad19261c145fd4c93815a4f6416786030c12181c2ef86ad194a4f5c7b08d9d0c661cdc3798cd919261b54976900b256e0aba7b0c6030c12181c57d8f610aee15c42d48149028e03d42338463064a10627b0c41b08663d829efc6030c661cdc37986d515f625029ecc0ad27b223ea959c1b503264aca9ecc0ad27ae0b3c65293d9086a10cc9ef530993a64c2472050c9a1920e5c4d353dfa54e46da9eec01922ad4f6e7bb83e51b594f6639b86f3279d4f5e3f880aca7ab16ec2bb81bf24294f3e31991ff257b1b54626c25d0ce11dfe3bf877d1a551dfe1558745086e4dfc3bf86d6986f13ac62642cf859e02b43f893cf186e346495e80aca7a71d143ee53cf859e02b421a8433271a1fc49534e398ab617b452f4c9d902e050a61bc7e10e6e290a167c0ad186e1fc471c82cf193937161cb8241066a37129e6c3350f3215642ad8a9f14be17b469f53c98b6e1432969c39d127930de05687f11a160b3c6898a2d1c72284c61b8a45146e27c42598c9521e21a0438f8afb138e4f2421887e10bbe4b4a9e4ca4511e224cc4b789dd0bae0cbc81a8799178e47c62ac855b23e14c0e4b5930312ad4ed600c801b11413d8600b8f60993b28b451b8a0313e2284c6ce84b30c323272969ce6b1a2628b451b8a45138e24cc47889f1142612cc81a8fcd17861a042ad92d2a3cb276c4ea89d123ca2f0a988ca0113f632544f34e398c06348495388fb0e8a3004692c6030f07070c0df8e390b810b3e0568737059e1e0c3be86f51a9602b419186dd0fb6181c692931115054ece1d78466a62336b43178f76a35310dc4438094a2bf488477dc5bb242a15da67ed0bd13711e0e05687370d721e0c3f883270f1a3364649cc930c0e152266cc07300ea33f2649c7370fb524b651e912f141107de31f84ed03ed1e0e6a580ac8eff336447d42cf815a1cdc167877f0efa205c37c86f72736324c1b08f9509461b6c0108efa8eff02b4167873701b21ae49cd87f106461dfc3c18cfc8eff0e8c9cd8225081620ac1bb80f703b10b3e0568737059e1df43bf88170df21bdc6908323081a24b41d1882b08c20664219837704361f6c95385df1d73005c00d9310925b4ecc39b83231d72457c11781f1125a1b6c2758019086646a275cc40d06461f74953914b083610cc00b8eb91b5a391c05853b388624eca0a8c3a902a20a141bb5311a23202c4486912f116d3bee67d87dc9a43180c3ed42cf815a1cdc3f886b9064e1e34167807314d21522167c7370fe20c8c6a58cfd08160b3c0ec882a99fb348403b4323886a18243f042cf8e6e3bec1128323276a) (ReplayFast.packedGroup 6 0x27eaa22c5df0c0e1824a21911921aa3044a1f54438866510aa1fc017003650faa21c7ed27a5510600b801b003222da847d08f0fb950fe00c890c85ab0b543c6543d803e00841a454318ab21e62570c783140e28ec570943d0c4a290ca188d56a87b1e0ca1cca0728722782a1dc1d508cd50e67318a16a86f49fc52154358dc608445625433949e50c69078a30828300ac0a045878f26161a900c7c524013b062068ec0a66f1d8499b4d218e8e348431c907b16be1f6c30680af05fa1b6c8ff85050156337c34e51a5870a044c08891a4a77f1b8c9df45459cd6151277ecff51df9360631a8d80a5ef4bdc2b84d49a1be35229ebc39b18694df646a93d69ecf029c7b35239885a48e29b0c33f26f90a861a282a0a5a34b442b84f0580363c12613c63d184d445e5ca91169e1b09047864ec180e23b02411c33f104525f61a5897c848718b4121506d803641b280fc42d203d452e8a58e44a30f00848c34e1f8042387a8d4c74f23511dd61908774a66f19d499b534182d64d02979c32f25e54a8e0e392a2a3b30d048ec50c185ba4302666c63719991a5e1ce8696a6a3112c5b84e238c82388a29bc7f10a6d4846296921099af027466b49498c6225221e4c3c926a106d60da9360998b0cfc66250c788f6431aa17ca77178e296412187fca85b1bec79242438e4a090c33f542b8e4629620a1c6f3028525b62e78f851d9225b2a14c0b70901483e31986fb0cd6483c3364bc98c661bec5e4866ca3d747ac50a899723923032a13c5050e2d1e0e3c187f51a821e0a292c7910a4a15226c8cd9113f536063358d81090550967fe822928430a54148831b04ad1e0e94d8782a79f29fc149478382ea1e0c1d38ba1279e50849fbd3f314792fa62ad8be89ffb088c7fe53cf82ea2b743c1d421147a1e0c52593cf14a6474c6294783a8421e0c0ba93f714895086144933928422e4c72954239726282aa10c175283f1fbc679541d87661eaa9fbd3f71f3318cc379866b0cda49247cc541b876a1ec2a0cc6331489504e38f8768a7f718cc379866b0cda492411582231ba94fde31986f30cd64c463369249044e08746ea520fa49247d6991825d0db141ce31a866a9b37335493a4c21873641ca3c1d1f50f061fbc61093fb27c930863c18d9b071a0e9c1d88c210ba227fc4de893d1349366e8fa87ef1b351e0e8fa87ed155e1f7c9538745241e1e0c60051f5a3ea4cea896c32f072244b28fad1f525364c449f9ca5323a64c4c3e45311a3ea4fca5d6cbad13fd47d68fa931107620ecc7abcc2324ca17447ab531182ea2b6a8fac17515b903f6062819501f931be2d08c6ea0df0efc4db4d9b82ea1eaa243cd9b029505d6243817515c22a9c3d085730b7615c40ca80d914d64d92570cae120de498c0ba4ae1890e47d4358906f02ea1f9c3ef8cff1cba2b82934c0dd132947d635b870d02e941be0ba848724e6121c94d906f184605d424393f70d6247d49348a3f262227ba934cc2323ea49a4a03c9d9146a4fe65c98a0ea3eb28e45028a2f0c4a47d29fbd06f02ea121c67b91e8a6231d8404687f51cba1b749268bd2a4d31d8404687f51cba1b744e39337262218945e989d11cc627a28facb6f142941be24381751a4b1fd45b84bb785b63b2c9fb836e8e17280c73c8a1286cf1c2c3df4175890e2edc6928175194a47d20bac367147a41bc51c89db14561b7c9348367146e2edc692922102e93496243836713b628fc9fc86af1a4a04a44e24d2586ce28dc9fc8ca5176e4e6c8378d24a7f341bc1b38a3d1472276c51586df24d20d9c5db9407146d4fde06380fc976f4cec1b3c48727f20d9c6528bb723eb1fbc9ea87de976f121c1b393cf27f20d9c65291af176e121a1b3c48723ea4fdc1b3848727f21abc96151f5890e4fe4357836720de47d29fcc48727f24fdca09541781b215c2a09c48727f2504c3f787df086a457aa09d06f2826292c51989f714a628645b5c4b316d5504e1b3906f269e504c51a8e892641504ea0986df2062505631789cea82729348e48c7ea7e74fcc7295411a5ce29329f4ca4527d228b2a07c30104ad4c4e525872114a53a26517872114691a1604d931286cf121c1d386851d123294243940b26f215c42bb85bb27aa3bec3d085a31ace024c31a879d06ce118aa06cbf91425502e31b86129a4b32947e791468d0b3a242438685244215c49ea87a10fbd05d66ff8d2527364de40ba80931df51a162438e8920de501c9fb8684a80f488424393f720de4e6c0ba9379280d05d64928175099550269908a34a80f37fc9b552bd9ace117a744c4871d124af49e7d3fb14894af68d78e8927f2121c6528bb78fde2edc3ef87db124a10d4219874d279d487e00c921e9d1346bc24393f91d1218cc9f68cd524ea1e742d0918d21cf2ef42cd406586820192744d3f920de121c65291470cca3f3c37e90e71d12286c4fc83a7219e41341bb80f31339439ea0287211daa439a8a3c6330ce2451c11582231baa13ac95e8c9f01294af63ae92bca80b277c9fecb9314294fe69fe93f920de292c6928a530e42500e53189e29a4b121c83793ed0f421f7c9f287db1a4a2d641828c00a803030c49a53e9a7d2291a9ffc49113f14d3e9a789e4a7fb41bc9fc8a33141227dc2488108a7f71fbc3ef87db0e9a33629fcd1ad27f2121c9fd8e52a76b005c9da53fb8fde)) (q (ReplayFast.packedGroup 6 0x1e7478292c3068637fc1d386010f5e162c928809509da24947dc849b0cd2433c97283769e0b33dc31980d50f06087c1d88dc10d5e16840298e851e0a0c6c14982fb06061b5436e916d0f6e4a0c1f292e0a2db28f4529931328053c16302860126b1376e03980710e39360618186da966f124450140d5a8a603548d74aeb91e224cc4b78a7894db23a4495896714f1163695286808207011c021859a81ab040c10f858d14da1fe48b680d5166e2baa667d3730b42333a575cf8f1cc2243445b88a1115a333c2488d9f03fe2baa59bc6050c022cdc2168016999f243444e88a1116600cc45a4a6da8a6163410f8bad22da18043028f8f1e09163610f8ccf09a645b43028d8107662ef4081858d0f4e165c20a8a6c9b03087c8df8ccf09a60d1c8b686050c02360420d842d227e006c01190b10f95360610f91bf199e50dc269834722da1814300904b0c66040c2c6877b012a13b4536477b8eba006c6ed93730f4211822c6c4d3067e18cc8df8eb3249229b2081d453020632ec68f8cf30ef645b2081c21f28a60ec48b686010c0a347c3bd8cf31b821abc8df85a10b1a162c0299421044e360445d834702e6005c74080cf07fa040a6c0d267085a499c6c0831b09360a4c825807705f605ac1ec477b843e347c302860128a609d47c7877b1e0b3c1421682ab166e4dac31f84ed14e61b6c36e871f0ba2292c94dcbd313ed1dee10f8f8f0762514c2698dc10d5e1dec1a385a1286e014c8259421044e01dc0b59251085a0aac1ec52518c0a18049339342a2db4a6c10f510f8d6231ba740ce8107b5035631f84ed24ce1cec06a4033865a00ca610ca091336273451989b5184227da847c1170b2d407e18e82929f1f0d147c74f6184665082667c633275e1bcc9248ccf0b7d1dee6b086b118de014c31993af0de6134c924937f068a1b4c12b877b05253a1635783ab284933ce9f48a3698e71f04286903695530b745544c5d8a16129a536c63318ba513c2df421f8f3e29b4639821f0fde10c43ef916d0c0e423a10fcc73043e1c3499c421f98e633cc5078a1b14223a1410f4cf398e649cc99c4c739ec21c343fc879f14da33cc6399443254e45b42e88a8299e73d84386933b19e61e7c536901f04ea27fc4d28625268e279a80fcf610e1a1744a264d1f8ff2347a7b0c79f14da3d846cf83f9074e51443f784311742407c2308281221d3d86679879f14da3d84a28945724a2280413a89bd13fe281450481e1134949463f784310fbe177c92854578fde36faa28ccf328a21e7c53694538fea36fa7b0c79f14da33dc7b08cf319ee51465d685d119e62eb4a26ca3d23a644bc4fb525f8bd64bf28dcc4eb0b7d33ce8dc87f90d5633ca8dcd25f140649cc8dc925fa4e61e7c536944d1ec31fbc21880c122da2b4c7b0925f15055136a268a01140a311c505544da4e6513499d544f82d63f3aa26c5d124e64fca631cc6307053d860608019240a3d825d6cbad14012aa6554871ca87701cc0388718a87301c41158abca6c33bb403b816b26c1241e6388906a86f18cc37e84e518b9508e19f8eed20120dc411580f300ed4fee33880d90cd94f4e7da84baa78f41141584cc3896a330a027c80d178e013c105826c9c1b12cc70653c1890a13529d7c6ab15c145b630484390fbd415e0f5825698e731cc3f692a722da415ca1f446d88da194a8d4c4b3178903068d4834702e603027b0c171156a02643048f61261713b49a551a98e9e0aac8d4863f24b713b436d516d886e4f1a893c7cd0f92106c38f8886993b13ac9e08c9c9eab087c5074e658226496a5d6cbad1415398e3128e6494db29b47318a5113c246ec63f4e6394da50dc8934bfb8fe22fec9538d19275e4f4a5fdc7f10fbe4a9c9d743678fd20d9c5fd4ae18c663d52536cae114da514499d8ae11cc629b4a2887830bbe18948b6930b1466291496a9458a6172b84536828922da1744a1152d58d564fea8b6d4510f06181c304944c9cc729b4a288dc9937a30b62e889cc94db1e0c2ef8c2d14da31a698e8a3e985b30b46348d250ba2493a634cc6914161e0c2ef93ef0f9931a63c186070c121fbca2787ef287645b48474c2d8f06177c4dc8dc9139230b462989ce985b1e0c30386090fde31a47bb8c2d0fb9372673181810d623722731c6070c12510c7bb4b4786820252570ce631476281c57092d50c4618945188a432872355c37d870d168e4c2c7dc54399462498c6ab52d59cc650e276fcedf1469398e5708e6328a24ceca28928328a61894a2b92d50bbe1744a2cca5318a6292aa2bc70d06964f2c35581811b931fe41d883271a2a185c0e38dc8a8ab097436a54538c0e1824a269451a4e633dc689544f93ba2c5c6d6544d8fde512c21987dd0e9e46baa25c017268b006c9a251e58f1e30be61787889cc7398c50092e9238b33dc51b4a6d8c0e182405887ef086629b43ee4e6395c2177c8f291c51cc6286ca24cc531429398e7319283288f33dc4ee4e639cc647148f292d58bbe28146298a0aa38b181c304943b0fde177c8e2908fa23210cc84751c58a9e4b5467b91c4a5ab153c2e892d4962f10cc58b54458b7e310c861543b8fde50fc21987dd0e9e280a8f2c5df23ca0d2c3869445288e0ecc3fc944903020c9c3588d150c2e071ca1d54498c0e1824a21943ea88b1c34a229423288f398c99c5423a846) (ReplayFast.packedGroup 6 0x492c44e93dd08661f7438f91470c6a3b5a44ec2f9249604cc3f786410c7e2c5c0238097116622b49099119113a1f6c2ef903f116d227645a8de10c7e190431988a10fde397447f86df0e3e2f4c45b42f9a4961fbc44e82f900322cd63038e9d0fb50be63f7924b113a2cd43ce8345154e07bc1a0801d116a04cc21987dd228e1c7c17c8b3f251e3b5c336866f28764ccc6654b3fa17e03ea59acb170032181c59f489d8f3a2274066905f0fde492c44e879d019a2cd41a38aa7018e327c45a8133002e10cc3ee91470e3e4a3c76b91931d654a3e2bb8ca522af1c4c06c4b35962e005c3038b34913b299c3ce924b0fde455c58b801b01624314488928f0142010444e8b0d276a1894a2087e30e3e1f7421883491c3a1dd42728f9527714a3e09990d500364314488810f06560e541208386a2cf4d1c259879317ad455e925813322ce455c8a3c3b10fde10cc8a3831b0fbe119c0cd8e2aa2cf22d492581330fde455c21980950fba1c7c17c9167163e3b5c24e8eb29daf344c76b51678d6e32942bb8571217e1e9c8b348b5a49604cc3f792a72886347c00c93b70036005ca2090d5008e484c4888ccf016222d435588a124d718949a348b595ba00c445a4ccf8d4a333a925c7ef0c1243b2879c74b21e5467e3a4919ea3f3131c9b944a195763acc1168075094141a69b5847f26e537f610f924b01b134c6698893499e31d2c36d4ceb808e011404a94210d3618e43ad4315806a0c543048cea999f1cf47be4315806a087c3f7843119d641a418a907b0c0e46d25eac0210032131c3a987b895eb02840238a6fa16e22ea128c63d068a0064902875304a1035621b8cbe806b087c01a8639251d00d610f8a6f01aa00d43028af496eb0264049834717a92bd63fc86a5184a2bd206ac21f006a29bc352926901aa2ade5dc801881ab087c53786a50ff200d493493730c2e162c56880d509861e1456e91f916ea333a537c03514de071c0b8928f156a18143ce83471bfa2aa6276888894df4a3c67b8035043e2aa43508a6f19e22adc00c4cf1843e00d49478cf715521a84537944b19ee1a8453786a919e12aa693493731552185a5bac2ff16e949a629685310d25492e28592cc9553162c261929694df40ac3a582ab0db616dc2768aa914dd47f630b915926e547e630b911d26e52f569e383dc96f30be417a869485ff0bec17f86949563270c5078b791321121e248844f841e268a21fcbd513f5048e15286f90da900d610f9393043e00d4352844f23f2007401083451562026c39f8b9b26b21a4c12681eb03e6443402a81231b3e1fe43c78447088610fc3d883db090e169a8fcc21f006a1a94558873f26d61a4c2e084c122e12ac601a844f043e1a942178784806b087c01a8ab10c7618f454880969b6749a44e34ab1806a2ac4a29821f235e2ade2758749156d2ac62278ab10069365626084829563316c3ce91fd012d00d69f4844f006a10bc8fc4035889e087c217842d2496087c01a85bb02e205cc66a810328051e169b980ab15621a5201ad3e9089e087c01a8c5b279e1e741e785c119ee4dec23f926b060a0c0434e444f843e1e143528a91089e516c5cd93832889113e3c28a91043e1a94080844f0e7e4d6434984c10a42025c6ca87f90f1e11343d5444f9522087c35287f9288a0d145dc801902e20f5c3d583b3089e36caa22ca91043e1a949e75421808a011c34c53cf8b7216ec0b8937308fe011a90eca41279e28b23c2c21f0f0a2a44a10921d0b7529862608a60a843040410f53818fea2caa3c2c21f27d21e14a22928fa8a646ba3c2ca91043e16e42dd817128be492c9c0927328a635ec23f83fb286e50841ea86a1251e1c4c3c2545f8b7605c4a298a91043e3354a01545d80360064081545b8c7618f4081521d8f3a0d148ac921ca8a31c7c98f544f9e0e27c2a26c32d13855116548874919aa221c04b54378d321a4c181875aa8431aa41278698a807131c995874b28954fa610f939395220402128c69504a207cc9c98f7ca79f2f144f853738d3229fc349536b8a56149c34953598d2a14bc34c4e479c8e266a97fc4e10a1929be7408a6f25c30d1404a52d58c6a18dc04a4b75868e2dd295ac2db04654a960108eb2a4e72a44153829d1af60252928c9d913b627944ef903113c5102e31990cf0816139437e8dd4a28f0ec497f4f798c660a947e786d89eaf014c14a4f5599e619ac28280769e0b3d545084363865a0d8a723c993132e40c44c84cf38cde0b6c33547838f0605c45488ab501251e0e04c809b2615087e10f808d0c0633ac3c1477b88621f7a06ac7f9076233d419386b10b42479402993ce811b1dec10f80d5011a1fe468f8e61148e28dc4ca89dd1c8e26ba046c77b043e03543c186051e0a33cc3fa808d0f7e1044a1394449e0b1dec93991ae8ef733dc10f80d50f061814300877b1e0a1fe468f8e611eae0e9c6ff8add19c6162c7cc8f790f360d0c04a84ed124a4c8c28592b49ef337e449a873b063e025407688171c563de417e84669f3336b489f93b721aa391c0584f058ef633dc06a8f0498af27144e789cd18ae270a782cbad0ba245b23bdc0d50ef6347c96a86ab1f311dee10f86330f3a33dc06a87830c0a180478292c3074e37fc1a19251194a451c7e78665081a0ddc97284ed012a10ec3bd5251843e03543c18cf70c66))) (q (q (ReplayFast.packedGroup 6 0x18dc278879d0a0a32a2150c2510aee180c17c85710b5203ac07d88bb0c6a34a43ce40fb84a2181c07d8ee9093a127c8c98c7102d601dc45d8221240a18dc15040fb84a215dc30182f90ae216a407591bf24a646fc30182f901aa181c26584370aee15c42d480eb012a4b5407d425184a2182406a84fd090a464c32c8d130ad5196662190c3256e384227ec25105f2180c57d88fb04a2101e3f58aa684a303546898407090a15ac128840706c22b9a203c0d504a219643cd82f909fa38543018afb0aee15c406885a901ea500c3898a43138e0cb41c9835b1f8a07fc1ef840727920f5a32cc6090c0e4a9c00c864284a3094427ec6090c0e4a8c21b92052431094606a8d1304a2121427e856ba4064a3227ec251232605ac7748c71090a03543ce93870cb21b74689928c84a318243038251053b4a9c8da425185f2180c06a8607099603ec3ce84fd25c103ee24185b709c2095414e90cd00ed035607d856b01aa180c1288d8f0c7229a42dd93d5037e32943c240d58e8e18e430180d5186e2a5c88b456b84a203ec301856b0ea21d4c49c86310f3a16e42dd92e321d2033477d915922ed24e6318879d0c0646fc1a3833f22b2040c2cd849d0036046479f456b84a203ec2b58d6f0c621e7430185b90b7637349ea81bf019a445c652944a879328cc4e690a71369094612880fb0c0616e42dd8f951df643fc0de945b161e165426180470b3e1e741a08f3e84a303ec1e486030ad61d44548945b0b764f3c0b882508ad7180c68343c981f6180c2dc85bb1f2a0f242b5868922ee457a2b5c60327b10f2630185bb0b72035454881712712040c00c87511a0d03ee2b583c901f624e46c78cd50e8e18e453493d5098e3294349493987922a1c3a3863901f6181c30489391bde131c9958ca5018e15da2b5c3c901f615ac91093d51b1d02be21a80ae8ad70f243a386390ad62ae43038609079218e43a3856b01f60be453390dd26e5299e263847914ce15c21e4c3c91a0a342c6a0920b079216e497bc63126d63434335943b1ea94b4631d863d0125482e6a08ca50c621e741e480fb05f216e42dd80cd27aa3bec3f290e91a52024a874c02103de4dbc28286709b9b16e404e80991a1a3bea6a0c3c91a0a0f242dc8f9501f6342c6a0871f27b13506901931e9a170f24603c7eb1a812f561cb89aa87930f24303860917aa4c2c55cc7f121d122763f48d0a879322741e489398c0e18245ea8631157212749f443c9913a0be4303860917aa03ec60386230c76131c6e68753012a43ac34d92030156093c1e4848526ca15cc2d4920b074a24e26e6c6090c0e4862603c89d0c12181c07d93e926e641a423c93bc91f7480c983489d8c0e18245ea930b0c0e18245ea80fb05f2227431d8631116a4bdc04a8c070aed22763a986070c122f5407d82f911f61e7469484c7113a4caa47dc0fb1b9a0be430386bd0e264c1406c88fb098d3736303860917aa03ec17c92d10f3a299c98286bd1a52116444ec0c7019a2272694c01f093a2bec1a44a67a42211e447dc47f277903ee6e680fa8ad7181c30480ae81f734a407d856b086223ea35ac63b14c2006a2b5c6090c0e2f5407d934901f64a8c183c7f106fd03ee69483070d6a18c48df86a30f3a0cfc1a380d5245616e42dd85770ae2299c552817102d60f3c07d801b09e202bc0a4814700ea15ac22f46b5860e488418386b51a0e1d4454885bb02e22f5445d5387868a116235ac30701aa18ec530918f00350c1e303860917aa1ad4318879d068e0c1c929d2a711750c1e35a86310f3a0cfc1a382f91a521a8c304860717aa1d4c21b8095093a15dc2b885a9029203d40a38317045a0c1c338431787f60c5c22f43078dba0c1c2db84e115560952183c4830b7e1a341e983068d6b181c69482f90d7a1ad491380d9116a435c98292a68d6b18243038bd526160be4304860717aa1ad404a8173113a31ce60385708d6b0be421b8d290d7a093c3a98e150c764c1423f85bf02d61ad43ce8c7307a61b74183c30706124e1a35ac7130a1a412c18d86b500ed34a66948db924a648826dcc631093a46fc6dc879ca4a734a430386091dd2094491393730c7631c49294db9868e5082694cd2901aa16ec2dc8a9102e24e246dc944ba6d618f45334db984a222ea65ec1d5197934a6303860904a22ae46dc873d0fe234a255cc6090c0e0be43188cf30cde4fa49b98afb045a4a9c55c9445849e45ca6dccdb928071fac6df4db98862181c304825124060f2617c86090c0e15dc2b885a90292051c07583c9254e51047be8db900450f2604a863b20d21e745bc85bf0792117a985d2a72431373654387470c723e3c060834722e23734953930aa7d3181c30491f8a78f03c40804d299a523df29dcd20d0fc94e4e23f8df6a5bb1fb473f52cd8e7a2aba953c6070c12006a8b8c6070e9a13ac61b85c10c7e45c2947c01f00420d246fc514788de193a846c0eb0ae93a767ca86d7167f3e541b086da966b168c84648b586c2036244ed2dd0aed0be63f7924b05f243a4459801b002e028400c889d008e42da459c60716b922763f782f921d2492c8db42f98fde2cd444e82f90c46492c09987ef002e10cc58b91470fbe180c456ca3713e2284c9a389ae913b1fbc59a889d05f2492c09987ef27ba10cc8a387dd0e3e22b404a86371dad22b617c87ef0266) (ReplayFast.packedGroup 6 0x1b2e9108afa88030a8407d81a3216a100403a833f08624ec2150c497034603ec06a82a111b21d3460085ff99aa16ec26481bd15dd102e5348c008543196445b80d5034605d424b80fb0f8a22ec46c871f0d960a84470840b13e626ec4e883e50c5e1b7436f89ed0c662e8a205c1a10e3e05d42b185ad12224c0c2058a15139247043f18c951fd618bc3118a2f0c322e62205c5d70a863f4c57f87631fba1b7c372889714ee210c20586330a861d8c36e91810cda12cc25881ff137e17fc5658621073e0742205ca0f138612cc661840a92231c7c4ea89df09661f8c64a854309a2188c4ec84850b7a19aa470c9f71432292c25987e3192a150c311918114650a8606a80fb0346196445b817505411b2e38f81750162510400b801900362a0c88c85b9004612cc36585430ec6460483648d98cb222ec45b80d5034605d424b80fb1b3a36b45418f7727b618bc85e86dd20da07fc79248bb94d203ea150ca39138a276c51e82a1217a1edc0ff86dd0dbe3c9451548b78346301a32cc497034603ec06a90b508620fec3c18a911afa45c4058801b2882341c600888f122221dc38f84b31fd217a46618683153e356227ec0fb0e9e10cc6b74497834603ec223c74f27c1068e30380d505f2068c68c844714920b3c27e444785f2068c4fa854301aa28ec07d8d19018227843018a17096649fc527897711f2158c2688447090a2bec4e54447865e101c2a185d70baa12cc205c4d11fa618bc40c86df10fa125a203c62b2861068e07d82f90c06035430486070bbe068c39b82cf0fe213f48f292a7002e510400c80b122320c9c447887709664edc21b8241090a2d9c9ef93b48347180c06a86090c0e177c45d930303464a9c00b9441003244647f58877004612cc69f8bc31f9a19620d1c60301aa22ec98181a30bbe03ec17080c1080e299c22388d913e627447ee860313d2246c46c80fb0182101c3a782f901aa182430385df15f612144aa88e1096a2c3c97688b701660d0c07887fd0ae618b42d483a523ba0dcc20581ff0ca627b2587c50b21ae3f3c33480f9247e2d1c92248e193d227cc46c93030b12160c7f487930ab21c8c65c44478bbe180c17c88bb05c203ec0608407034603545528afb14ce4c0c242844711c2248c50a85d50bae150c7e9862109a2136453b84b1101e296479081a7009a09648644aa593aa277c551c4b30a86134449cc48515f5068e30188bb0c12181c2ef80fb1272101c0d192a7002e510400c91191eee2a0c2ea85d7111e21dc01b80231a7e2f0c7e68aa31fd5068e07d874f05c2180c45d8939080e182430385df01aa16b49818a67034623644f989bb13a23f742eb83e5065e18bc41d86dd0dbe07dc97689ed116e18cc05986d50e870a5c8f6425f9ebe0f020d1c5df0c0622ec07d8939080e0b8406a825f2606299c5528485088e23844918a15137e17542eb85431fa618842688a77096229640d381a3170d097e2ef860305f2035445d80fb12724c0c20382e114ce2a943a7860709961824492825f137e1d0c317425f81f603543018607099624942ef82f9117624e4981840705c2299c552874f0c122e442598bc30f261a0412f87438dba4bb43a1425f8c5e1edc2ea85d713920f9c2a18bf309ae097c53a4aa591aa245c4ea89df137217542598d3f1fd22f0c7e68f911547150c39187930ab6188429c81a5285d299e49f89f71432292c7f584b31a7e3e442a1872309ae18840d2812b12b124e630486070c06177c06092a7002e510400c9119006e008c2598d3f021e150c0898fe90e461c9447dcf911e1522ee17c860301aa182430385df01f6158c3e288ed12d627bc5088a390162150c17080c10e9e101c4ed8a3d0bae17547e98fdd1f9a188445388bb15f6121426884af129a1ccc0d381a503461d8c2c287b50f2e0ef245dc8ed12d6206443e8a3d138a0a84197862f0dba1b7c51584970c66134436a84af052e25340d383ba913b3e5425186d70a0e22723a1c74301292276179878a8e8731cc2bb46598e463dea223d303172210de2598d3f1f9a2f0c2688fe9017a044c3c9851522790a9e1908aa284a310c43f887de81f703ec06a85b90b76105432c80d505f210dc16782a701f616ec2dc88bb0fe2468412893651a1a4ccc5d4857308860c9c22385a900aa052a128c0fb0b760be457d8251037e3bea128c7f1113a16ec3f0874325663bec2bb857102ca0cf40a48250917710dc15380fb0b7616e4548817127121fc421888bb0fc1088631b82210cd922ee3a192a8886f035407d85b9082a16ec32c80d5086e035407d85b90b760a9c45d8efb0eb24f6245dc431152205ac0b8938911760d1400c84dd255d0b6659880770f820b6433642a781aa03ec2dc84150b76196407d85b9013a343404c8efb01f616e404e8d0d05f22bec21985370b760354548816b24e60a9c96a85770ae23d5419e86bb0292051c18d831708be35ec55288bb199a4a1a153c0fb0a6e16e404e8d0d05f22bec6038a450b762a4421980990aee15c419e8149028e0c5c6bd88bb24520a9a3a8ca7517e519669ad93ec853b03dc1bb40fb81f6035417c82cf0c12181c27e829c8ad71bac51644fd8e8a1fc418f91e4854f0d1400c82a7240a0f5207dc60301aa03ec21bc485238d0a864e283e5147909462318f4b08cd03ee07d82510aee4b9430382a10042)) (q (ReplayFast.packedGroup 6 0x354569933901aa225c3c18ad3064612dc06084470c6602bc2e885b68bd33f4c5f344b78182111c31980af01aa16dc5418cd918f2030497484b713c60cd447e897b0c661f9438f8cc30bd246941c98d9b139917a652584b713c624fc47e897b083a182445d45b791ba256c48f89fb1412274ca1f8a01034210d463c8a051fba160439192888b030cd46c48cc317d22bbc3fe8247083a04441c540af9b1e1d1c057432381aa2b4c99c8b0f15a61e0c19185d101aa1e0c56989088a2b1c949cf4323888e035446e895b123e27ec50489d3287e28044ff8335034218943cc85d70a2a1a0433f85810afa1c7c1c58323083a1fc42db45158ab61564123824514be2fa44b485e9208e210433e81d10a2a1882587c897088e03046c787470c7202ba0f9c1f304a52bd621a8d8e95a749fc44b478388622bd40608a91112e1e0c06a844715a64d1257ac0c1161d225e57a85d1112d2e661c989c8972320645e3880515de044480d4b4782c20f0259cc63d12692bd65228af50e1a290257aca1301aa2bd49318a37140628b48d489f0961f1fac3bd4aff859a0ac2552c22907520dba25bc4b715492bd622380c10fd61f7c5ae93e695df21cc3fe811120f12a962f48fa6954718f41269358953f27d42488a308d9732041c144478182111c3654a6f8c623282365c0d50d9646ba533c9bb178a270a4b6c9d313b22f144e849298fd64f92488c0d5235d24262bd933b1466189492748e1957a089c03b48d98bda416a365c0c108663342304c5ed14b218641618edc8c0f07c4119443f8c724e6475d40c181aa181c30480c1254e028400b8019008e10fc537821e8c071a843189372887f182430380c100324a9c00b80d5268603043038609087e02c468c87b301aa181c304943f0c06446400c92a7002e223c43b80370bbe1b2c01183671eee0e4c19685d31cee0444931896d27691b2e06a86070c1250fc301911900324a9c00b888f10ee00dc2ef8e771f4e498c9da85d3022212dc25a811314be18942e786cb0e4a459221fc0c1087d227e85b91b6887f4a9c3048607059f005c00c8af481830354060821f113e0b3c3f7907a860318e435490f2859f035410f86390e9e181c301830105fa42dc61486da8183227c30180d524fe4ce4167889f018210fc93f85df05c2174445dc97b147a23f44f18335116f153c3cc862d1f4e399473b42cf913e030430180d5087e49fc17085df11ba256c48f89fb140228244e982cf0b6f16dc50242cf81aa227c93f8a09087e10cc3a785df0fe20c7c16787890f1e1b7429a88b68b6f0cd42eb8fd31fba22ec25b88730226107c2c291f1071510fe44f927f087e293c06a8f42887f035444f927f0c064ce421f889f0c722ae406a927f0e9e030417086090c0e177c59c8fa7095242dc98282fb0daa1b6c36e84ed0b6e4cac94185d11cee04142a78a4b136a3034089899b11c223644e648e18a9e3fbc2e98edb1f5a3bf43108f2b12b110fe44f8ab901aa49fc0608a051412274c2eb8fd301aa03044e9860313f6247c4ad88dd0c721d3c17086090c0e177c19a88bb095242dc982823705f6269436a86db072e1b7427685b7087e0e1c317932b020a26f446cc0e925d522ee2c48d3b02263eb47a2489f8c06284c06a889f0e1a46ba0cdc46108ce412c86782dd0336106245bc7b70c420f7c75b489f81aa46bc520889f0bbe0b8444b92631cee39ac7d3854f1fde2ce46898a37145a2b7c2e785d30d95227e06a90eb235d225e06a8a028977153c2c28111022630347f78fa714b23234417888301c212ec7da856c8d9712d40898111285e25a437182070ca1042659e81730211196609b89468b7b253c7f8894a89fb02ac800869c896328cc5b48a3c892f28644cd89cd073e4782200c3931e9d0c2e113828c85f31d641854221844644020d1cb770b724de4282889e82df18c43ce41098f3a03ee31d863d0129035617c810917f60be4084865901aa068c0ba80fb0802125c66a85b90b7613940b2816f00ee3f3c1108908892f035417c8109147628c4200809b13ea068c07d85ff142e48d40d193b8880303ec53482f9021227d4524854301aa28ec9c684fd142e12cc0d1865905f2042444b89f484a3048c85a414393a2276464a89d48213068c07d80d505f2042439b82cf04a2102c20086330de6050c57088150cda1b5496f85bb1bd20972205ccd50b7216ec2728165102e4b6a200c10904a2068c8af430b837e1f92128c1a304a10a861158ef68213068c07d80d5092e042415080fb0346035420542a1813617fa084c2a105f203ec0d1840101aa05d424b88bb021222dc0d084cb061612c44f985bd13da18cc49492748b7b1b7c49c8c14896316f43198939260612c450a88f523823c6421b44b1a6061b2c7888aff0a863f7426884b3096221cc392841d0ec6432436e90408d97329c4ea45bda60616f450a893711ea277c8e08a2f16ce189419a93cd048209143cc8e27208e2fa46e745bd954a3c4457f85431fba2a8c50786df0ec64f0c391887286170be406a80fb0346125c15084011176042445b81a102ea27bc51c89db1422150c2eb8fd30d96367431985bd0e3e41043b18769230226b437284af0616253245bd1192882005c00c80b1003612cc0118543112f13442428efa82130be407d81a30542100406a8175112e24e408448979792) (q (ReplayFast.packedGroup 6 0x4edc3fc9167283a435277dc0a10036006400b804116124edc0188ccf01620904355944111423bec78291189df700c400d8019002e02bc7338b03218a34c654185cb121900c6050801b0032005c0208b09276e1fe40188f77074e373c77d86ab288222847859119187a43147cc8cc51a613c2e93580b09e0b12cc5b34efb8142006c00c801700822c240188add1eed2c263588b0880633bec01880351cce006400d80171e07170c4864ef78d4a3b82018c7f91cea435400b80190036431488c93b7008e00c477b80b09df70d2c93e4ef78d4a3b848db4ebb80e20a9475d4d4d8fee35321aac5d50bae3f547a3835510e53ade89d925a985f415c14a40438232045c55b8042976b1a4c8ba945a96f32ed45bc8741185d16462c881c526e53aa69349373038a165a6cec341177a45646ce4e658c623a4c6f1cde30d3131963fc85a3076639847f287b119ea286c4fc8a3f0d5626dc2598c651469241e0fb890692f3258c057897e89433a4c26186310d4225e40f582710941385652985e5144d384631e92d101f6025c7be4dfb9c5e294a6f7cde51431356e129869a9833356c60c89fa9bcf379c5064de993ee12445194dd98b96280a6adcc191ab52ed65bc8bb49b9f1a9456e4dcd9ade2dfc04d8e909b5b146c1614d9d838a164a5a9c59d16a535ee3fa8d7a9aaf165c2c981c51aad342e81b8d0b07ad35de2ce8d769b37179450f4d599ab235ba6c0d30100ed35be2ce8d6e9af716747618b350d5235de2b88d591adf404c55f4d598b3a355c04d81c516fe40b26abce910ae5350655f92250b2d34d62d1908c9a531b848ae4d19846e0ada685c347270d339656287651aaa0afc12d932e99a33d947544ccd8b862822654c9d51372370c4c344f1a6d613c2650c5691b0132561498291064208ca63bc469086a1fea639c79b090531c607490ba8c231844057861698870ebc079813b180130de05780ac9853390c9654c198aa2153c5064c0784360d0420791aa9803433c649807697f7093c18d829297ef027404c831b052602ac22f4be7a19e45fc03b4bc99e0a286a5e2c1c308752ec61cf833318312ea60ff91f50c46194a5d1c0f9074e38d40aa90f89713103c3fa87bc961f0ed40094ad78762004c10f4951867e0dc480480f905b601da496c1f90f36254436a85050db5222e7ca936c8fab07d43cd93590d2a1d2c360888900311f4e3e987d503911c2e05786db03f2387467d809d01324222065c5930b2e182c30680cb00862e543a789508b0b17944eb44bb925a405a0d1c0af015a329487d821e82132914520806515de068c2f58a130b7216ec7ca85710aee167c0628f3f021a103c3e086dd263e493408081088347385c2dd85b9150a1b740b88a911f2a4c7c2b8924d020216142cf8cc91e7e184c0d141098c2645642cd40659486290452284bb0212177c4f88bb1015e1c2c2078a471c2e0cfc3e08b310e221c3c0b5936121ea299422280648e17291c70b8bf7140624cc4e38eab0b9e0e4c19686210ba6210c3858a850e4e1b744ac8aeb0ed60b0406d4843834e3e5a25dca4502122bbc2ef84bb1ff11c2e2a187631c2e1b7454244bb8bbe18c425d840f26ce1f0424f849d1dd2464c3348b31247e42ec444816b0682481a25dc6310c8a23c4499896f138e0e4c70b8bf713e23aac54286210dba2cc438781cb03164c7c63b876b02d6441438f919320be16fc07a857109e216a4235857b0c420cb433a84bb09a212a425e869d110a08dc40581a7070512ee2b1848509760b047e244bb89f63f62084ca43148a04247818aee8213222c5208a2d015e19d425d86010c0a177c38592cb236e10b4084470b815e19d425d86010c0a177c50192cb236e271c1ff82e112de23c44f88eab0922173c2e98be30caa1dac74182bf14e912ee2ef8e6b148e385c1ff8a03145a284c3858bf70a9e3034088811315ae210c4e383a5067e13345d3861701a2143c2b684910ba612ea421c54f0b9e23c42e98b0f0dc629dc57588431a692c3e49988f118ee29645758f0111f70844328488b9482177c57785850c02181447d85851c2e2fdc5428a2d236e1b742168c771116042619f810891172a1436e896f126615ec2b186750b5a271c1968b0f132a061c52c8c8d0116222c441886713e23aac310876b1052073c18780610bb92c3e2168bf10b3e04042b8879d090a464c3aa83d3263e0c6c12790ae91f70e641c98e17132a4a4c4e345859c2e2a145168a130dba31dc69c8a1312de24cc4788bf714b223ec2b884850c9e1e4c78081110b0923ee5fb85a9126604944f88eab11f52bd6214900a95df02bc5234ad380921362550cac713e129a650593ff146925b654f8a0692531be46ec8788922308ac33649098036487a45dc161090122ce3519040912f261c1b189b890831e645c48382888f1d4c3ed40d58c624632060c1d5276502be06a80c1015e087c67280af2496210405780d5043e111c0608b5d236d21063f780ae8f071c243c545b78a4e16e2057c0af14d216dc48845ff8c621a7c34945b7a4fe16dc05780c1154224a22dbc0af0fd622ca057c0af0b6e030422384b70bfe030422380af0b6e2bd425b460992da277a2dbc0c1015e111c25b920d1222030466844b7802e5172057c0d5112e02bc503927f1aad0c8e27586391566486c6fd85690d2902be06088971aee) (ReplayFast.packedGroup 6 0x40524aec0af1419243604e938524d21a9c129490985960ca223ec47d004201d42858dd491ff3e542dc88890c222dec285919e919f4b9481485be918f0cd44ea457f98fe15fc1df48a196260efa44fc209001241dc1ab818d1ce5226e2b486da913302bc44c86d50da633ec03a8cde913302bc37e86ff19be33ec36d488f8c1a182c011487b8b7222248fe4877807600f415b46778f920bc43e646038d5204a22fdc6af174112de1d38afc88a7142c2b843858fea02b2143c0f914d502c62b885730a161d5a056c4050f7d011e59886651a8500de3f78b1716b2006e8778030802f005c301913e802f46dc00b87c90bbe0e1400b8bf880330d6c1ab818d059201aa00bc71f002e006c00c80230162011c31c932a8047180c89f84b70032006c00b802311fe180c89f87210e1a2422011c0190036005c91d8031271a008c9db8603227e006c00c8017111e21dc01b8397048215f40568795065a0cd419c833718623ddc44d872d252643541438805191a10a40858388850f02b401193b704821e5434084ad288102b6018938d00464edc301913f048215f41cb80ad0036006400b888f10ee00dc3cc927711be18b43158427050e323422988048afb2db439585190d05114e88c8023276e00c49c6801b002e00641208397070e011c5ca8107174a4352143c8df128a17ec64641038f2e1e4c61887c724ed02b63c98023276e180c89f801b0032005c4478877015a44642fd855b0ab2040c2fe857d050d040e00d8019002e180c0569119227e21dc4478023276e1e4c2fd855b0ab21f34a2084b31a7e1a040d7895c815b00c49c68603227e008c9db91b70cea006400d8017008e223c43b8037172a2e94081944121aa177c30a804b07421f2462987cd015a1c7c396890908363dac1aa82b5122a4ed440a86330de601dc36a879d0cda4d0415783c7168a08b2128c6fb0c663e6a050c241072e19fc3ca8387070606bc31586831ec629ec087811112d21ff47f6823e80831a8c31886988047180c89f84530036006400b80230082226c1a58cc507f209440188603227e42ec54183a30f9a497420d8e3503b2118c5ad87fa808300c49c68603227e005c00d8019004642ec541825121aa0e646b883a3111e010443b803701420cd4531842118fe2e4c38f8d730cee2c542ef911910e6226488b8fdd015a2c1c48442518c0644fc00b801b0032094444d842117d9094601180170036006485d8a8325264972011c031271a3ddc1c98f7700460944301913f096f1f24301913f08a7177c2f58385896e4462128d1b70062180c89f832d1ae6006c00b8019114222640c38047111e010443b8037014209444848327113e1c3405880ad15061cac147887303fe0d5c1f58fd484a3180c89f80190036005c85840b78786351c15d829880473ddc19680170032006c0208b950142435401183af07be0d5c1ac81ff01a20a2c229814a8047006400d8017016e23fc12890d5075e3ddc45088990c0644fc02080a1070a233c0118a6311360f541eb9341199e0ac403b8f2f14d6325406c854b2749008e301913f0032005c00d90d5075e008c1c2c603227e35c420d8603227e0cb41c246778c0644fc00d8019002e0104050872b0e4e02c48ca8908870b0e0c1c2801b0032005c44780370f962d843e68b490e3e44642ef8e59222e02f405886770f3102de86a8603227e3ddc00c801b002e011c4478037172a02dc20d87cb16c21f345a4871f2232177c2f88599222e0cb41c18e590b3e02c433b88ef121902de301913f1eee006c00c8017111e00dc19688df10f6226c9ed8b0314c610845c98359016e231a43dc25121aa0ebc00d8019002e010405083d510f60ac4667c321059a0a2a581c01b0032005c44d93db1a8d21ee00c801b002e094486a83af11422264301803100820f54152879d0c6604040568f6084a3005c00c801b11422264301913f0f36333c1a4887b02d633ac58184b722322fe438f90b1121209448db4ceb8036006400b88ff198246da667c603227e106c5f6c01b0032005c5b087cd2232177c081487b802e006400d88a1113200c41a4887b150616ec581d0d50032006c00b8047172a18445d2923a90f70f643d9870d0b76019443d87c09143180c89f801b0032005c2d685e5162a18543e4841b18fe226c45090d5075e171c47f83ff0047233c8588022914317943e4871f190a446488b80b118a6242438688a08c07028400c801b002e011c3019441015e399c00c801b002e011c5ca8fd122322c0c86a8ba51e052c0e0578e670036006400b8f03024a02bc00d8019002e375c47f90bb0fd62b9c3df867921a23c8a450c5c71505227e353908085070a0c36c4603913e02c2167c5f518a500c6a2086032232006400b801b0062008c16780b11142311c89f48a1859e02c43019119015e3f4473342cf859e44fc30191190bd62282167c01b059d228600c801b002e00c49c780228c07006400b801b0062008c02390c5121a2c0c2d0944121aa150c6678bed0c061aa445093b709223bd25f6c019002e006c8628bed1219333e00c801b002e43144868ccf17db087c5f64ccf802e006400d8031008e0284675869b0e8e4f72581c01b002e006470c40318032006c00b87f9006202bc7338efb199e44647618b031a61333ea2080311df6333c05880a10036006400b80411612))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1940798b3118ba03a4603809316e21fac1d18717012e103c0a9843d22b2120c2828c011886051c2cb443d80ca0e8c38b879d00ca2dc404a80f3166231743f580e9180e024c19f843d0136027435a8c28887b0da404a840f012e01941d1871716e21fac07980e9180e054c13d843d002e0c6c22f8145051510f62078065012a025c1d1871716e21fac0798b3101d2301c0a9827b067e0754649843f185109ee1278277197a005a0a9c0e9012603cc1d1841b087a2e2c1b791030fb224342d28a7f0d3a09ec0a980aa94ff11fc6658e43236524368ac869d09fa02aa38bc79b0c7618f46388ba681db1a549ac875a80cb2dc404b8095074603b42d580650e2e007400f8343174e1e7434392f08e2f103c1d18717121a0dbc10d9232921b0d049194717881e0e8c08e81c3036e117c1408d9d06dd01963f58095081e0e8c032890d1c860dc419f8717050f0a1c3e6490d81fa2432032c0ed0fee1fac04b840f0f6602541d18a7f06ee03f42dd8c9b00c929fe35182db043609cc21fc7b314fe16e4a1384ed0d921b0421f8f7494ff380c03286390f3a4e141a180171552024a486ce430e2e1f3420d8b3d050f108491e40ed8fee1fac20783a3050e03b46fa890d0f360d0c3469159286e026c9348cc8921b103c1d186dd06de1e740b781ff0c4611663288a2c81db18e43ce8a6b08b20664076863921e61fdc3f5840f07461b741a0833f1eea45643ba86930e3e13f422f8309121a1d9484a490d8eca293227ec1c71a2d116631c90f314d6103c1d1837706e2456c19f83431eea45643ba869903a609bc27e42878fd6103c04a83a3050e18e453590f308b20ddc1b8915b067e0d0c7ba877503a6067c0df816508be390c137871718721a5222cc095050e18e48798a6b0fd60e8c0ca80ed033211641a0833f06d23dd408f8c9b0c1e390c38b8775182e07223bac639002e41a48304459950e0a1e14387f70fd6103c04a83a308b21dd43188f1c8eeb325c3cd833f0eea489ca1b47758f364dac93485b91c86385c38bc99d1436304450544599a8a2edc38b42878fee1fac28585050e021164143879b1b2a1a32143c07508b202743808aa305621c3c282809507461b741434459812a1c3c380850500ea1fac36e84588d1b1e6c1a0834326f511661d1805318aa2fec1588017050e0cfc4448c28850f103c5d3836f01fa07fc1ed879d25ca188c3288e5a812f1aa414840958746025c0c9850b0a0a4de404a840f06de086c049863b090615c48ac828715f60a463fa8b1e850f0e8c207904f0d5216a20ecc6a7064e0a3204ac095012e064c2858c9707462cfc07b836b00a60764353909e83b32a1c3894095812e0e8c1b8836f01e2086c0ec8093812602520ecc0970c761e720c9c3a31c6a433c6c0409787461e6c1a08343012e5084148819303b21274285871b17ce03dc1b48b9e83b3064c04b82910746325c38983270aee03dc1b48f568327025c148834306821e6ca1083a30e1a41fc0c98c971a8a0a1c38b8be705b603dc0ec42878a0a11620ecc90d0e2d064e1d1849d0a16351438b8be705b603dc5cf4097867e0e8c35386a3012e142c80081d9032635145f3936501ee15bc5ef8d571851064e143819283b31a8c28584a30d4e1c4c870895503261a2c07b80530ee9025e35186a90d4e0d0c1a0879b03b201d4282857701ee0da402984590e2613cc6399275012b025c04a801689e71a8c353871307461a34344828b0636438a22cc34306821e6c22c848322b22bea0ecc6a30d521a9c1a1833f06820e8c8678a7f0e26351438b87b308b22f9c19080f700a61dd4346868b18e638ac0ec84f300ca2bec60f85ba83b3026c3ec81d908bd38ae3cd80af0fd613cc70d87da94ff433c35486a706860d041d1819301f203dc535807700a60c843ba824f0d1a011463984e9002e29fc3fd84351b1e38ac22f4a7f88d206e40cd429183260da41a080f914d603dc0788639074650845cf829114fd32763608692973f142c53fc077121b014c5cf42918c7243cc03a850521c6120c34880530521064e31c819321e624347918a7e967f3c8c75c4a7f87463b2c9378eb90e3a1cd4871490d83260e8c31c86fb14d600943808ba706ee456c4a8834308b209742bb8479167e1a643a4826f14fe074c27ec19f037e117a0c9c3a309fa064c64e927f14d600943808377033e2544140845f037e10ea27ec6a30d4e0e8c765874b049e243431c87010d3a40042bb419389fa0e8c00b8749193a29ac0129351174e064c8ad8b45068611642748e1c993b1a8c35383a31d962436791871c89fb0e8c0e98f2317cd0c8e31c87350646375c36e86f30dea1bdc40b8a53121a279431787b7139e0f7c8ed832710560e8c230939b03a61f6427e490d9bae0c8c3538735064e1e3c37a8a53102e171c514816b18ce294c2e385bf14510c8e3fb8a531bae205c35387350c72230c53d8693049a171c5148e73121a32741914e738b8e28a400b8e7321fe4562739c4c708fe333a6ebc6a7064e34c667587350c721e2c746869299d71cd431c86f70f1614043694ccf82ca16fa663cd5f033d33160c893be985f0ecc2d087b097db1ac42d18053185e0a4a5d2c6a528392e5650585cb14512c4e50385cb14492c1e3a0873f002d2c0e27586010b712a0e31c873f0fe2331c6a58529270a42a45594a7b8c72) (ReplayFast.packedGroup 6 0xf34690c7f5265100d674685a107662bf45258a4d25ce00d47d78bf18b420ecc3d78d2116422bf47be8bf127064a5c8ac8597242615c494c80d91d6e1c4a01aca4b140a00d42e58a229a430404343908e99c3130c2c84c558042130c7324c499a422902601c40d08bd1e160e3878497db087c3d78ca50ae11a361a186b6887f1ac41d88cf50ff20c9c5f6809d23c90d0e0768f7b088e1c4c1a180d9015e111c07d90fb17910d0e7bd80ed16a602bc22391d081f7497c52340ed9ef6111c3548f971f32014c7ec8dcf18060eac62a92030e262fec076829503fe03ec1b58577090a195451640fb81f60d0c67040fb9fc20894057809301f61a342bb84790b7247bc21f468d81f215bc03b8a610a964bfa076c0af08aa3f84076826f06de31241bb868d01f6233a7f0c79b19c204027eccf7b1f3216743548f9700a60ec464a8237138e3f641c889949fb316744ca82b7021e284a64acd0f19293e8631d85b9111248447cdcb070d3508ce95a823300ea14927ccc3b100253e5e2d18b0e9efb168408c8fa081f702bc27080fa9ef7111c8d74d5b813a356a7a2c79b1c230d047a24447888e087c05780350fea2cac5b891e881f703ec9c98e1109e12a9e2618df681f714ac3ad936f013203ec8344447a8a61fd455344398fbe2d742238439002d3dde1ed8e810561397e3fa8e5e9eeb1fd44734f6b8e520b0a7b4cd1f0301391e723899c98db182c6364f618e9a1d3c00b4f5f8c6e46127a7ca031e97170c5104f45868645646f14f43898e11fc0108e1d1bf13c962f289fc9e471e4c2ab89eb13524d1c50f4f19a7de282a5d7c5c313fd2abe2ab90d2819f033c04947f3a42e2d543f98bae912f225c4e94745802e18443a28aae9e17279419789ce9e0b28442fa8a1e9e07403450e430386060bd43c44efb8fde32c276fc7df086a005a76cc78b08aa1e1a1a9c3530ad9378e6f186929d97105c7974e9f86823a7a6a1c3a91a8505660ac83bc9ca326fc72885eb015e273a0fac1f52361035626180d49d7b0d0475cc34301251d663ef87dd0eb23ace29886109d3f0cfc1a18dd508f6024a194c6330de63a7a17bc46308d20bdc1944e8d8d5231ba72dc3470125343e010863d1d3130964f289610c663094662c66b0cda127c24e8227043a01dc04980ef0ae530964f286450dba3b7c3178a5297070d2c51a83b115a318cc7c784d31d660d1c24e809281cb04dc09c80b501c920ae9ac86991d32489c95247718e721cec00b476f8d423094568476d81ba0e7c371876d0ada2e0c3cb8cc48edb03741cf90770c9a2ec41af819120d5144639185110ec5122e312862904910a3e400848b14ed06e637986f50dba1c7c39d87390e6a1db43b787710d821cdc00b81b91cb6343c5198a3d105606e4234841b146628f44e6838d188226d41d7832d070608dc56281ff00a60a3a415c625105630c44da4e73867e0f6a687c7370e6a1bd4360873b0e72005c72d81b90ee21dbc36e841b1a1e28fc234838d1ce6279419a8e8d10562a344db4e8da82a2792739c73b0e720a02687c71f1a1d396e38f86dd23f60f7c3db8a531932289a6a7c7491a9d38ae36a86db0a0a13ba6fac5270db534ae3ed87dd1a56071c00b4d9d867a0f5a6cac4c524d240b26c0c5a32105345e4aa90fa99f7106c6854ce5a86a1b8c6724cc993e627dc4f6903113dd2a2e54590a4993b183400b4c9b9f3e27aa649c0ef0125321e2f88fe095233354548809298ef516451e4c71855a3b62621c72d08461f2a614c62b1d79008e21a84330045307e0db819e8b23165c2c88592982f19b4335822b093e01da603c2db045d30069349372978318e43a3889b216d2ede84a8a4c973f18e404e874917811dd631c850519be3272279c4f323b21dd400a809519a11dd63548b1f0fde0c0431c8095006a327c3ce809315521dd2279c639002a025420690cf07f214149a98cd089d317944fc427b946a179450e4153a1be23a2022c3a302a603a4022809306824272022c153008a0da45434045808a130423f84c3002a025413d871f0e8e1d2c00b88891c8605443e48b9484f70e8c02281530c7209ec34a836f08fe13040108639002a0e8c19f86db1242387421e84f3063649e213dc04508fe00841278c87067e3872022c15301d2025400a80651f9e317431c83a304f61d2421f869d049a01142748c7306dd09ee00a863907462e7c349869d0d52093c13b827b002e075463b4b9f82a6025400a80651f9e3174360874b002e18e41d18b9f06de31cc93a4b9f81d2086c1b48b3f9bf2024a53fc42f07a924363a487178e96005a0a9c3a3002a01945f38505012a054a21fc69304e61a720a9c3a302a60dc221eccfb05fa0a06217801682a70cfc6658cd082a31f24529406580e601c420680f323321c7200ac3a3081e019438b8151002a1c04535870303ae03cc87a837722b60cfc1a1809302a61fac0cf828108be40740df843b02f613b4678428186360a0413f8775037a052a0a9c46908c60c6c140827f21461dd20a8c40f0746025e1938776802b0e8c0328717012e103c04a8b710fd6054c765837723320dc48ad94271a8a31741a1868d18e610f48ac82850b4a00540a8415396e21fac1d180650e2e025407980e9180e054c5988c5d087b10fc049879d067e10f423f8ccb185110fe8ac843d8d263da4a1b4153812a)) (q (ReplayFast.packedGroup 6 0x1f3253cca23143e3e944f54585811a390c2ce85710cc62b442c248cd82d21c2c37d808d10f61bcc36e88cd246e377c77548cd8de61bf420d870b011a1bec36e8633209635f44668a4b147a4c4c94d48cd9bf63ebc2e38a1f188e283462d859d1e764312385c6fb011a1c2c668474d8fde2c5c3ed87df0e9a10d4018470b8fde1c2a3eaca99023d1c2e43d808d0df61b743ea870b0fbe1f742ef871f0e9a1b0c3608eb30996070432e88cd1bca29e469a83dc94f329e44dd862f13a129e67f585c7143d233651e89b514323dbc4fb470b8faa1bfc3198431162e10d400b874d0fb614a4385879c9137327c59f487b9f9e1bf40b480f9074e433c1bb86690aed1f562ce8ec30cc615c230bc5e513510a262f2898e82d31bec0468cd081df292c5298a19147a0b3c513408d815e378407782890c2e05a40464617851203bc6f080af0dfe18cc3508c9f11360e9c7fe809309da21ea144c289015e03bc37d86f31bc218cc0b48c9f2816024c66a85df1c7e476a0b4c6331c0e05a2144c61701de37847e786fd051217445038e07273603e4334925885130a243a8c0af01de37847e786fb23b6381c9cd80f921f219a45608572851303bc6f086ff1f9e18cc3a885d113a6381c9cd8289194a49d444d91f88ea303bc37d86f31f9e1d441cc83971cb603bc37984210dba1edc7f98c7f16920f7c3ea88cd190e00ec01e8c60919b251c022894a8fab232402288cc8ea31bec37980ef1f9e18cc19a842118fe298c1df8b490706177c6b9803b046e33543a8939b0512329474c4751a652174446e895b190d185e05780ef0df61bcc6f08a5313c64b1c1da8a3d18fe0a248e943b594a64c4c3e542898c660a242768cd50986499c1a4d29919e10a2631981698f3a502c75c40ef815e1bec6f08d5101de0ed452791f31e662732077c6331aa20a2437f8de11c0e02bc7e786a10f3a226c3ea834902d203bc2dd85731a3a3fa430b43b58512378405786f31f9e05f436e83b5024a4d742cf8a7904b21d4431789cf172626fa3a8c8d512a6277c4f289b913a227545fc87b70e520fac2ea875094f3060491b924113be245c4e885eb17f22e043938729120625621dac0af1bc21bcc7e7817d0dba0ed491b818125ce23544a9891713721edc1f58d71217244dc2ea8a78876b1bfc6a886fd0df643841da87d502dd0ed637f8de10512381c6a88fcf0c662e7c049816901de16ec2b985a9242243fc9b942898df637847f182891b92293c4f089cb140e0ed44cc4dc98df602bc6f092c31bc2354414486330dfe1a8444d8fcf060200c40b28f99267e169a1dac0dd22590a2614486fb1bc20ed244dc4eb0e92226c9ac43b5815e4b0a144cfe31aa21bec6f086ff0dfa18cc8708dc90512293c1da91870f5e0c043ce8b9f006250f47f4cfcf02ca333c2dd86c124223a4a5cfc4eb173d3f8e37d8dc9015e1bec6a88de1051247cc799c9e314a64b1c1c987cb1c821c7c74ac23722e50a266f093910511354637d86f31bc21b7474a8d51015e45b26a8c0af1e6627944ed87211aa13cce057862f139e271448988d1129e3c367f18c529d2b292c74a89de9d6f279462389d49d2b18bc4e44e5b872e26c41cc8065132d38660b480929c0f13b424e93bc984b30944e74de19f9e05ac2df84ed1b5734d42694d6f8a9e2d0269ac3451cb515963c985650c9d2abe2bd85e1155e47225e0c63912422f02690d15323112f862138d730f9d2bd6196820b06b52a061cb80a11e1a2f8408987930f2a25147958d731919211601a857b0b4a2a045268b931089212631886a3002a4102422cd210af62a048e48a4d0ac600d452489df252627241c9832d15ea00d452489c9024a25cc49b8677108a4c5c1ad82c503220fd4435887110e6212479948458cee3d440c780e3105a20c443988451e6534862bd8a812392293401a8a49024a25cc49b88f50bae34e433b8c7f0baa3d1c4ef9293139232e61c9832d171f0fac6d587b6950302bc5118a811d6d2b2604a88b2950349fc520411793e6470451c857b12e623d47e88a23015e29348e48bc31f9a16243c98b6d197100d66908a81079a00d451c85a313e60ecc0998a4d0f5e04ec357849d194a4b9c5208a231fa2285408b8f8f1c312a0654080551a6a168c56480d1171d2b2654080551a6a168c5648b8f87662e3a564c0f5079a2a0409d8d35136227245208de11f9e19c40ff8ac89adb1c7c3414b8f91a635b2557c0af14452a061da85a31b8204ee2d183171b024d7409d43479f2a0d1a18bc3b30b462bf209dc5a3171e00d418b813b1502288c3ce8de1116a34d2540c9c9145e00d451c8a81155e2852540c035022e37843ce4117822e35bc69a431794961a347d7413b806a168c09989c915021e6c09d85711f2a0c5c1a3c95521ae1b4a18bce072022164a09dc0350b4604cc4e48a811d2a0ecc2d18f8f068e386427693ed0ae615c42df92671ade12643ab83cf02760c5a540ca39145e18944f98a1501f61f8c869871f0aae288c74a8f8f068e2a040494e959262332a540c9550ae104063df8a810f7500d674a83b30fea34842d18035020203ac2b940358b462c843d780351496171c511857111fe455a7f2c085010e1cba690cd211d2b39d474a93289fb310c42314eb78b8e292a624c7e70f5100d601a8c490fde00d2746c117222500d62d08035169e) (ReplayFast.packedGroup 6 0x284c4e384c507f210ec5324bbf92de020c3d98df10d4e26bc8098e13015e291c0ad81590f3e19d4844876103420d5421089dd0c9a271c8ef83ed0bde415a326c17114c910ee46d915102e5020e3d98e13015e291c6f886a7135e404c56687cd08521f240ad86750ec224cc4b78083002e143c5df40839c261ecc0578a471be21a9c4d7901313e231fc4ee87cd0852056c0ac879f211205c453289c723be0fb4041905682b72ff421383350f96056c4ee423da11235c484141599be21a9c4d787b3202605646588a47083635c43e586750ec225bc1aa815b945a27c45fe823d1e260b9c3cb832d04d607fc32689c700960fe44ca83a525260ddc98d8a0282b3106c6f886a7135e1ecc8098acd0cea1d844ee8335126625bc0ad8e41047a05648108a4682b328b4375841b211202bc21a8a21002e143c57583e902b1056e4ee841b034210ec0578a2102b60cd43da83bca11f2d243e690891be21d842f8905700ae0d52566d08d159a291a846c0af1c252b366b88df10d4e0b844f889af2112020c2b5c5d720ad0d564999020810701f404185ef159a1f242b58354a1131ba451645b78a5a16da841c67720ad02ae055869aa1031ba4499896f11e2228c4ee50798c0a180400b50699c2641a41a580af030141a668f8df09a1f37c43fc86a50dba343c58390690f0e1e2404e85210886113446d869a9a1f1ecc6f88a13021e404c3528add138e10bc83c8d191a1d41e66f886a5113218ec6f184a91a7541b60c0843ea0d32c1c00b831f0f11418610d81d89d1b165c2c981191d1a3002021c4c3098a010a82dc3270f15415e51686eb15d5404e4d79013072e290a814c6eb12de3ae451b501d8bfa450a809d01d148a404c9018dcf079a280c10f85cb144140764d7838f138d405e3fc8e7ea02b02bc5295013935e0e544ca4cb18fe21cf46585011978e34a410886549eb71f3433b8873035a3d6a45ecb6d0e5622f2479c4910f26194c52d8211041223ca806c6a3186d402e1c9832d11bd3fc63958aec9fdb0cb41c98d5387da354a494ca7b125215a27a1c6a7064e3586633878a995318943cc8b43069a1eda447c023111e1f7a538cdff012510fe6b089d3087e29c44ef8dcf1e8616746544f4394e2277c673843e995310fc35285a313ba32a453d4eb78b46395a538cff113ca3fb46b089d3087e171c4eb8a710b460ecc2b98f430ae129c64c38d6113a629c44d089d100960e5473789d524e22fe44ee8eb70aee3fe606881349d6f35844e9843f0b8e275c31c879d0e3e1ecc3b0895511fe3af43508eb69e872c8497c4a719ac2274c21f83b10d5241fc4f185c713ae10fc35483b11f2e014c5fd8b5313aa3fe404a8bf90e3e277431c8a711e861a4a7fcc9d517f23ade21f871f13ba18e434a8ca9846e32a2727c1eb045935862b185c31ff24a0a3d6cebd0f3910fe72789db1ac2268480589df0f5a10fc4c389d11d6e39be2a19122923339bc2b8443f923210fa3d6c13313a235844d089db130e459c3d6500b887e1aac4ed8d6113421fe476189d52012261c8b389d0a013168c5cb4d61876235843fc843f0d5e2c9c4ea843f0bf615ec4ef8eb713b535866b0843ea00318d4049443f887e3fc605789d713ba49fc3f1c5c713c51eb64ea803713b910fe4e889db1fe227643d689d50c4a1f8c38f84b31c9e10fc9fa47ad9fe2347c4d089db0482393c2ce89d90f5a04142cb84a916cd1eb67f889db1c9e09042ce87f916961eb4611838d070d3fe607889d69fe3276c9a78feda88e278a7f4c5c313a52b6e3fc87ac92330ecc48c86ab15b5246648c8e4f93a6087c727491993be0ecc4ed81330b463adc3eb89e317da24627f1c9d11fa227527b7c20917fe40ca799c51d1e653d7e2a18bd30ed6144c799c2e710e53bae75e83749d734ea49aa4e5b8666035c1ad4bff8f261e5c5ff428f9e0219443278209051d38567e78c169c0f02548204de5838a44ea6f0c5731bbf3cec0754dc98b3a18426a8c7e70fb9341e2a18a4a99cb4e9ca174c9f80c233924a2c79512891446312851098eb17ac2c44907815e241a44ec73b11390be60e082f898b73af4a004bc18e8e2f02346c68d186d2dd60108f5e913305b45ba417b98ea34d20bbc747185503c667b8446812703c4049416782ce024a0b6c16d0125039e073809281d703ac04940e981d2024a0b9c173012503360668092818f031c04940c5818a024a059c0b30125007e00f8176823f007c0bd40ff803e047a00ec01d01fd05a600e8176823b007408e4131936a44444fb40cb98b605a42b186f30df6292c51e808d144e25ec49f88fd1f9e05f436e86330c8a4a6c38f93130e4a1c8c3ce85c50656032c2cf899b13ee150c3b583091132177c30586210046072c0e68a591b4229dc6c3830d057e0b0409889b506ae300c4e648998de61bec989871f1b1a341c21a889921cd032e319879d011a1bf479d80cb1b56132444c860b2229226604686fd0c66337c44c81f90db5300e1d18c0298ef03449374c5b8df602345138c251432155c96b4c25944e178450c4a7994f228a25cfce1518ed2e0e37d808d19a203be2c286af16a61bcc37d808d0b0a0ec42fd80ef0b8e2cfe5118a29143e311c5064a9987623702466cb83184921ee4e0812913ad00d601a89968e172bdc50f45858e161bec466808d10f606046fd8cd10b0a))) (q (q (ReplayFast.packedGroup 6 0xbc3d48d8101561a1c38f823d0c621a5411b8ba1071a0e9c57786310e3e1a5474983a71d62489c3f7852d0fc2106c6c0905695df267450d91e1138d12860498370847b26544d78687005e08f452388f1138d08f6516834b0d0e08f452380ab20e108f6343823d0b5a400211ec23d202a289a11ec39b0e3e24f421f8efb148d02ae343802f19fe1ea45d083b3005e12841d883a70d0e1c7c5778a47015608f46104ba1805e1a1c5d044a1805e1a1c2508cff9d861fbc5234c499a6a1e72250c71f005e1ea431886950d0e12845d0cba1148d12861d384a096bf1a1c52340ab98921f9c67f8d5121ee2d7c2c580aa8f532904343871f2026381c5228cff1aa242243d48a410d0e404c38f8e07148a354420d802f0fce1eac14883b120ad1ea63438a412026381c0178a450fce1ea405785a31e9d381e3438a41211a404a59bcaa7252d23c61d38ba08f4f024c49a4687948200bc34387a71b02280a3d3c563166d1a1e34391af0f4e271c4ca8687148a381c4d78e0b240628b43db83ed07d627c44b788f112661c9c3948f210be2235c5754e0b935e493438f8e93095227c47558e0a9c0f1e9c4e389950d0e29144b788f112661c9c394802f16a6284c4f885eb0a723c823d3c687148a4934017871f0f4e26bc2e38a210686325c74982290c6211e47038aba8f4f09644ca89f100961e9a6abc30d0dce2fca59bc687235d1e9e75589f1005e49341d3871f1f42135c25486931bee3a4c3cd863d167228b40498b368d0f111c5108ea7005e1fd43e2907f0766111c5108ec31c86284c2ab8e36805f00bc6ab8f4b0f4e111c5108687142617d450987f51cea38da343c7a7005e3d2c343924c9aaf1e9c223802f144249342a885571406284c343c59d0d521f5c25b8d5723ee130c34392969e97280c3d384471e9500be0178a370f4e423c509844714423f444f8508f8f4e1c7c5238d5119fe42262198354805f1e9c38f8a4719fe00bc841d0eb06a9420601a8a23190a2852017ca470f4e2f7c3d3844714421e9c523871f0fce43dc67f8611013a284c2ab852d138e39a43118c27005d41c638f8d510836415e4e389af071e0cb496047a7948240040578a470e4e1ca482b86a1148a1aa44f8896f11e224cc38980d924063aac8d690fb142615c42f587a70f42168c4ca87b707be188479081cb056a0bda834c10f1ce1415e9268a41202640a60579000a0274cdc51f50019c262912365c0af1fe21b2c9284ff1a62628f2365c3351ae602bc7e986df02a61edc31783e90d9625ac4978a3f263a1c9c64346cb866a40c45a187230c4a250c4bf90fd14ee20648cd884f0d9531563508c549d1f1a847474fa1935e3aac94f4f778b3a46b42ce85a11eee3d9418a843f043e37f40c04f779eca3ddc02991ad1eca0c5410f86a90c720c043ce90790b7650f406681ef049a41c27bbc21f0d52014c1d58bfb20f23dec66a8eeb8c721eb26fec6390f3a3af470884ed098637f46394ed98e6a1b5273fca931d0216ec2df8529002d2a4e0b88a929be305541b94dd98ec61dac15f82e714e934ae07180092851327639385f70f912efe69a816e82ab055475e4b3b9676105e59880f9082e15dc334849d1dd52cee64e8bbf1676343e31b9000993b15dc5dfc49f00212e963cd8ebd159b127433847098cde19cc31b86350e2a1c241fe81671eed2ade063879c8c171a1c26187ac8ad73a449f884a30ae9147e31c9296887706741ec44398b9a2062177c725285508f66ec8a2082b71a04177867c82b31674671408393e2056c8468a47047a05644f88a2d211a291c0ad80831a264e9c47885f10bae40a20adc1590106344c7f8815a86ab182c64e4159810628da00dd44318da006a041c3551be2056439e8a470e3e020c52186a514c61f2421f83150ff23b0c8de43559be2056439e8a47160e068438f808314861a948448a210ff21f243e590cb0bee109c50990571d86176c50141598106290c6f887f906aa020c5218159087e10e46f88083174a290a21cca47132a020c52185c7144203b46f8808314861a942e38a21062a3b0c73f8a130bd6343a1aacdf10106290c35286dd0fda1e1c1aa8159087d0d563f684390a4634aa0accdf10106290c352906915ba271a041cdf102b21cf4523871f0106068484487c90f9617bc213856a82b305640add08d148d05660418df10dba1f142e38a2102b2147c7a1888882b3026421781710c9a16ec4e390790876284a041ce130dba37c40418b07015e291c0ac89dd02b6284c28f8f43015e291c28f89dd084237c458387cd0bbe0d541cc8995176a131402180170b2a230c1278fa086ab277419a84210cea0d5228fc7b313ba0cd4210867520260d565fe908e82b72e4c5234159815e1b746f8808302b610b400b850f02b20d545094159960e056483c84c51736170434d863d0a3e416c129415b815e1b746f88083160e056c4e3843b14262a9c0ac8d3507ae3b6463385be88770e4c52390890bd62fe46d48d390bae19dc43b8e6b20ae146c5168d3b0dd63d1a0adc0af1be2020c19f83f914ca0f540ac8a1302b6143c1aaca470bd608f62eb823c82b7005c308927282b32c1c55381730c7a2e6c55b40838f6619d48448df10ec21b7435389af20262b340ac8e13015e0364523815b010625bc5168bbf002e1ad42878d7120ae0d542f58fed2102) (ReplayFast.packedGroup 6 0x1b7436f896f12ce18cc6328acb03fe4fec4ba4c65871e0e444a58263128d23fe47f897f025233d42d18391128d23fe0998d1f128e0e6c4a5473387ca0cbc39988fe98371b7c3b549758b8e258a49cc6a7223d23fe2e8895b0aee12147a0484781a20d740ff93fb0ce618cc9b2473381a2306a365c6f315d517b632490068aab11bc78741898caa19442479039212606241608bc68a7737e4049448d82e60f6a130c0af186e098405543f78f6604e21f1cd1f01550ce6815801684c31abc61b425b815626dc1ce8a50847b0e5c4db420da4563ba42df42078d3e30da101c3e30901051e6188241070e0e2419a8d828213293409c81471bba05f402f8a4d0c9e1214328864512fe250c3b5876305ce062c2e485d30c4228a450585df0ae204244e78f3f041e167c1878a1b10c217b479941098f66103c6608108828f193c27d814683a3041c1c34147949a19444bf8901028e083c6ee8dd8828f293452886510c9e04e44e7814703a212244fc41d18ac625fc480894303a20e341d183a5136e2674106820310320ce4083887d070e125412d8bf283a307fc207856312fe24044a1837701a203dc0e8899d103221f424a85431bb2080c083912883a3103c0ff82bf041a1d944db87c1012a0e8c8098377039f03e466041478272273c2078a4d0ca207fc327897f1202250c505848d028e0ae416282bf040e08343b589b70a760e8c5c5836f13ca0cac477919d0775051e3278a0b091a273c32881ff0f6625fc4808943178e206440e8a7710e20fdc0a387990aaa3b4410181df136e37641d1853b171627948cd83ba828f24044a189748273476c526814714a61b7c528897f1202250c4fc8543047a04e44e785d7039e465c85390f11bb1073e36f8bf305ce189429c85d5178e202453a88a72126211c10787331762021c28981d1170104e65298a4d028e1b7c52889f9047a2fcc173864512fe240447f81390c4618943db8a3f148e175c2ea82c114ea37fc44d82590d7a384209cc57b05ce29342a18a530dbe171c514864512fe24048cb864f21e20afc242848922f2267409c89e50bae3f7453a88810742098436584d70cea146c25e413983fe25fc4a183f9067e2e2c1ba838d074603444db8261225204e408381cf040523fe5298a4d028e1b7c47f89390c9d23fe52981470b8e28a432286230c4a28fc52388ff15f51d46216932309ca3a6a0a3c14714a61ed43a84b7b8c662a549fd4751828e291c51a86330dba37ec9fd91db03fe051c5238a4d14a227e46fd8a350ea232942a1848509b218cc36e849d16f607fc02589b7208231925bdca51133a2dec632d0bd139d2dee31983a51d7a3854206904e8ea329444fc8543146a18cc52986e70dca1b744bf89010f6a37ec8ed85d10bae206433586710aee21f480681ff1b0e26dc02590bd133a03dc4e742cd899a07220a3c14713f1052644486110b71051e51a91db16f637ec2b8857714a617542eb85d10ff629344bf89010a862fcc11e82e70e3e319416680750f6e0f7c1608a751032096443e8d87009626740a4814705ed0b365268a53146a15c45f985430aee17542eb85d1198e1d440fb82cc998f0c2451a8a5312fe2404663900d0f6e26dc1ef82c1103221f46c3804b133a05240a38468998f19ac679871896f71fec52684851bf6476c652849d093e27e42a1823d09a22dec632c6310c66404a5bdc4a90e3e0b343499012859b294c5f983090ea24fec36a8b7b03da0b3421e8077217e38642dd85df1702072c6634c218c6602349fd433b8c520cec3cc4a9d8f360cac54e406b841e0e740358d010582424c0274ba3833a333c27680ce831306240c681388aeb03ac2ba4a95843a089c03b8e190b7524965e48f031e0a17d48188a268d0f1794511413b8bea284a055c9b713f204ec54a899d0156273c4928687119a2b6e6e78a470c7233dc6fd879d19463af427688ff2736332a492c3a7133a27e434386310d422c8452385a717463852055ca47015633dc52940ab8f6624944db89f9152a2674025813b143602ac56d93c1275d02ae52685431bf6383477a808d015628fa492c9f9136e2a544ce813b143628d467b89250d0e26dc1078a95133a0e6c4fc804b0d4a29ec11b826895b712a42598ef7147d2496529839b009629342a1893d1bf610fc70684d909ae28fc24284a90c7224946244a95919a2a542d183b315b52e8624e8daa952b291c46683cd0b4604ec67b8a53152a49846fd863911fe15c254ac8cd079a291c4e789b7071e48dc1d9832d0b462c842c286331b5612742ba8a950ce1233650591db01e2392a3f0c48511ed04ee3f0813b0fae294a09dc7e1119a282c1e689cf136e0e3c2d0813b076631945908a35127a10fc5f88e2e82771f844668a0b079a2e848e58c6502752e863f088cd14160f3491b8a0b0b42291c5afcf3b1b552bbe10f8cd0919b158c8ed87d70fc31f8446680f11c9923368ed87e18b3a15c46ac88cd0c8a16745908a47074e1f82466c59d119a40b42cb81c51d223472466c59d21f634747ca8dcd08f2291c31c929725ca33dc6fd456b8b3a40b42cb81c50ad51a1e3438a3e8fc3273c51a86a1119a2c823d4c0eb0ae51a1e50d86870f264d1a343d04d143514ae36a86d90a5613ba11ecbd3149902ae2428e8e805f02ac343802f047a507c523423d8f5208f45968b5e847b)) (q (ReplayFast.packedGroup 6 0x20fc1978481017e058404281ad191d0016002807f000e171c45d42e9831e18bc16384ff00561ccc4458438857b03242cd418f865e0f941ae802903ce1ccc31784ff031e0af43228fa907ca340c1c98603065e3e043a1842114a10af619783e506ba063c0148d0305d2159c05c8ca507ca18bc27f87430e660cbc41688331076202481a82bd1f0228d41e084250b620582174c32f07ca0d740c7862f09fe00a468186030e661e64174839f01a624ec518909326ad0ba619783e506ba340c301834b05d24a8451842e987ca063c31784ff00521ccc19790352066202440e883f1066217c69584810b96211a0f3c6030e660f94197862f0a7213fc0f38563077a16b42e682e91a060d740148809103a20cc42f8d2b073e38f2174c3bd0e8614e431784ff0e661734015881d10be0ba42d88851065e0d2c3cc88590bd90ef63a1834b077a216612c8180877b0ef45a3862f0dbe14e466543bd87720d2c30187430c5e1b7436f83e503ce158c27f85390e660cbc47c8a25148628c49238633201a19b40ff8d0306ba063c404881d1066217c66741e78e66180c66388f90e86281c2f488591076176c5288b1307ca18bc197897d18ca0d742b380d7108e1e640f383bc998f2c4c3a1862f0dbe14e45a38cc7141625f4665cc65030a4bcc17481df118a2172632c02b0c5e1b7c1f284ff0a721ccc1978809103a2b5c41f885110be1e6410a82e9017e3192663cb47005618bc36f83e509fe14e4399832f0bb617a440e883b10b22144174884706b20e7410a800918cb077c82a48478bb618bc197856701ae1e640b081ad108d2d1e1f287430c5e13fc29c8733065e0d2c681835d073e00a40c78809103a20fc419885f1a56159c06b8799108e48bc0f3c423084a079c5a348479f7a2e1c42381e696270f9430187430c5e13fc29c8733065e16b42e585cd1626282c46e891f1012207440c883310be25f44458d0306ba0e7c695488b8b9a18bc27f8733065e222c6324c8f9ea63ef2174c3e5065e0ef497982e91ea5319656b879894bb24ec47c8a5c989f18cc9454b7b8d5a447a582c529218e19c2565c0d10ac63f1405c84850ae6038c4f581250b5215ec413800d1a5e0852445c5b11d7e077c97947438b8e02bc3018e3d07261d0a3a2c5431b0d1d0e05785d711ca1ecc1f28cd10e8a37ac2b1862f09fe1b74399832f15960d64163881d10322f1c42f88311076288469586332032323c24f849d0e8614aa3a2c0af0e8a1fc405787450c8a171c31780830e6e1b743ee841b1f7a0a5c36a86391116287c5ac802292531b5c14b8c4f07751d1631786df1f5d180e06c86030c5e020c20589290dba1d147d786df1bd52b5e16391330bd9222e44587da8e8b1fb458287370fba106c0e38fbd052e1b5c74e852921f61d1206cc40b01b238ba494c40b1ec9222e3ee841b038e3ef430882970a521b5a205c60301b202bc055888b12522b5c2058b7b1469102e05780ab01da0c0435487351dc216dc89f8889081613b4908492981b202bc055888b0d520f94197892918c9222e30180af0772087c494888b0ae124a630180d9146a24a45bdd30d149924a62d1899d198e02aa301c0d90c0624a40578b7b1996291a663c391159607fc6634ccb815e087c2d1899d07ca2e0c31993fb03fe332a5bdc929015e036430180ab0d5e1ecc31891db0b4626741c88acb03fe291c046866c9563127c29249298b8e03643018e2f0f6633442ce85a313d637bc4c787ef161a26a48b38a1f0f0b2884350863120f61d3493487848c070f9419780d9153202ac674838d06b2034405787b30ae6334206cc603125203640ff8cc70251036630180d907ca0cbc1ae80290c8a18bc27f85d70ec21ccc55840d98c5e13fc2eb86030ec21ccc19780d911d22ac67d4889d88423e0206cc62f09fe175c2e3860312521ccc81a80d911ca2074404885f106622740ff820f198e26a244ec56307ca0cbc6818ccf06b90366317808307ca1b743018929065e0ee40fb8ab106ba03442bb8d1d01b2128c7ca889d244201cc03a81490b7e22242989145055e3a72558c62f07ca40d427f85d70e660cbc0158209103a217c240815700de16ea301c73307ca18bc27f8603261a40d401a88f50b8e175c40e880910be20fc6a3842107223ef456590191ea6211e04281608c07180c1f287c50c5e1b74494832f0772171c55881290d5e2d4c59f88470aee127c24e8cf30c662dec3368e051c065152679c92907ca1f141dc85c702521abc5a98b3f065e18bc36e88470aee351c0ab919295631f145158e8907724c82301c929069633cc2108603025236045a98ab099e70f9431786dd0d4218c433681ff1a0633cc1c8803499e724a41f286310c5e1b74350866d03fe340c197835d0052175c27f85630e6614e47ee880910b220cc667c3911a55332e1c88d02925317447b2821f0f8a1ecc1dc862f0dba332c98691af140a18e439a87f90d4a24a436a4ccb87ca18bc36e85d70baa237410f8733065e0d2c1dc89ff0d4218c433681ff1a060d741c691390ff228148d6853903ee4994404821d106602cc652c39101c531963d78ee50ae523fe31c8ed88e6717444ad873312ee319447f8ca51595331e67a86b107620c9c2d18f56994b07fc03e807b00f2016c02b80591a3e252c107896706522baa632c9730ba2256c39989770c5e) (ReplayFast.packedGroup 6 0x15c02c8cbb252629b44ad823589223d0209cc13912ee0e5c11a425f820a196209cc13905b6097a1aec5c312b50b6e1ae813926060b6c3eb897a86bb255c03c807b00b201f402b805b0272253416d897b0fe625cc4a38e0d12be16741ae44ab8bca4bf21aed00f1e810b6e09c8f412606121487d895b043e172c4b1425f92b6087c255423580f201ec02c807d00ae016c09c93ad129904e603e807b00f2016c02b805915d60d744bd825f027208d44bb8639014e028c16d8695046e16c61cb826a85b7029c054871f0e6a1da44b9425b814e096a133ce6b0bbe171c4b18cd50f5908d61d388f10f5e07ae4bf8e6b0bd63ddc4af413986ba25ec053807d00f601e402d8057015201640f589730272306c536413982720d744bd825f0c7219b4046897483d707ac12f863904b229ec17f81f2846308dc53d41eb80b2016c03c807b00fa015c2b38a6d129e07ac11b820f014e028c13341eb84be29ea09cc63904b201f403d807900b6015c02c891d027229b4118823503d60b6c2d88ed912e516c61ae897b04be18e405380a90dbe16c22b3c6f311fd04e612c891d129e097c09c856715c225ca2b3c94f04b2247409c81ff04be18e405380a90ace25dc7478eb10dba16c634a871f0ecd04e6334835d12f618e412c85bd015e04e45398c490b6116f631c86d50db21d2486345b18252254a1aec25f06ba259ca168ea103fe1fd44bb939d129e159e1ce8f1486bb0d7467b89768a0303c44ad84ab8b86258a1aec39706ba25cc3228259014e02a43b585bd08731b741fbc40f0f810d7612f87f70c721cd437a86d30f0e140433c8d4c84bf0d7412f897686bb0e5c1ae425f87ee0d7412f8439129e09641ca89471d8229ac5c44439871e0d721fbc35d00b2016c03c807b00fa015c12f8a6d014e25ec1cb89770d4a25cc12dc25b12ad0d7612f82590b7a029c051835d046e09aa1aec35d12ee2a1c19f895312ae18e405180a909ae12a434e90b7262a02aa1f2c57712b50d7612f879f04b2029c051826b046e1af431c80a301521cd47c4869c85d318e4261869d0b2637942cb425f92ae1a7c12f89730c72029c05180a91e2a13640ff848516e619c212fc6a1072e25da0dccfdf061d04e60dc835d04be0ba43cd86330c8228d409c81f713ca00144e7819301261394993833b8aee12145d44139827202ac1748633146a18e461b8a3f0c46097c12c81b913ca24044bf8a0b000a224c4e783a306761b7c526832713f2014c6bf8ac686771edc562856507d20f9c19d932e827302ac1748633146a18e461b864104be0d740fb81b913ca1ecc1d78139141627e43118ac703fe00144e780e9231504e605580eb0aee15cc7ca92210946167c444850702723acc82d42e987ca0ba2192c0ab0271097e3d980ab027206e44f2825f064a18e41f2c35d078b07dc3d6432586ba06e44f280ab147e30dc00289cf064a394c1f284e525ca0f121f2c1f71d7a26dc0558a5100ee433c87a80f9232226740ff8241222227e21e2c1f71d7a222465687711baa1b5c31982af05e64e5c49a878908a24642192c1b913ca00144e7835d0f660c941e291da87c718cc48843c580ea07dc86793bb012615dc03a91910456128a1e0cebd03250ef67b1823b16ce146c25c435d8372279412f81b906ba205c2068e53011a28d437c88170dba1ecc9cd80f9090a193c60a86550c4628fc0ff873506ea464487184ed08f2328434e435d81560fda174c1b913ca097e00289ce837302ac3d980ef037234d427685bf02d6205c09c41b981de06e431f86410d8a08ce0b985be837303bc36e81b9055610b46af83d4837303bc3d980ab03723a6c37b8138837310bc89f84eb03721b6c1e283d11cfd06e607780ab0f6606e409c41ad89d606b49bf801682c30e8c5c540ef82c203bc0d6c63f0c8205cc3cd86d109ca412c1ed416182c21d4407784e509d6412c549801682c334d41a284ed120d03be3af8906815702ac0b08f99119a291c0b080ab035a28d435780ef0c6633120d6ca4719ee0f8c5268a530dbe28fc31288cd207a05860d6830902c202ac1d886a920fe294c1f18a4d13f208cc51a825b8dbe2fca119c1ad02c22334523863901560ec4354907f0b3a08cc747866d093a09bc74c4233811a37ea0d6c161119a02ac1d886a90b46014c4ce856317560a541498237021e06b44e7832d1b7506b60b088cd0b3a02ac1148ada82c323342b18bab13f228fc2d1899d0156291c67b8161139e37ec0d681df8bbe40fa0d6ccd50b723af42728192831f0ec43fc83270d622c24604829503d608ca0b0ca3f133a24044bf8563175601fc4fc40859cfe13b469a407f8966043c1c882b717ae12ac81f8da71c7100163018743000a294403f83e5065e096c1ac818f136e3b6c969802b03ce1ccc801862e80ff058412c818f00561ccc1f2832f0b8e18bc16384ff10122b5c41f8799010a01fc00481df04bd05863a180050c0629441a5922f1d9d02160c78fbd170e077c2d8807e800b079c002818f00561ccc31782c709fe175c2108fbd03be3eac31784ff031e0b1c01587331032180c49d832f15ae222c03f8798800b00141c98ece800b18bc1f284ff031e0b1c0158733065e202440e883f10be04a412c8ad70f320014174807f0012077c1dd83c1084a058203fc18f0c5e0b1c1f284ff0e6600ac40e885f1012)))) (q (q (q (ReplayFast.packedGroup 6 0xf46e78dc31225037601c803f123e099c06e890b076604d211ac6fb126504d6054892f0d42247c83f85d1127d037609c80a9125e049406e838d026a08d449540dd923e00e401f80dd04cf3c7c49540dd824a247c09c80a9125e037448983a7026b169c59040dd807200ec06e8134846b247c0f5c039007e3c7a09cc0a9125e07ac5958235121602a449781391256243c133859d123e00cc48989331bfa09f62e1892684cf07ac5a58913027208d4485839b1fed08d6054892f03d600f401d85a1187a244c1968235121e0e3c1c342358d52506a0f5cf1103d504e609c83a702720e340d64139815224bc350803d00762c9c09c8927015e0c544a18c61122d04e6054892f0d422c9c2e1891e8153029449180a9027219d401e803f274e188c312893312562e0c341871f04ce250c39089370d560ca43c487ab04fa1e8c11a42678fba1f6c8ff8354846b3b0c335866d2492247436b40a9815224ea103c737040d02a60548943027200f401d803f0d021a0c3ca871f0fba106c1c5420796b2008c3ee418f87f20cfc3bd923906a902a6054818f126d02a633a803d007e081c1c983971226243c0a280a8840f08d4103890e846b00fc01e8b67125619d401d82b7028a244a103c139007a00e401f826b031e2d9c3418309126e24cc495871f0de61e3448d853509ad04e6103818f128602bc3f58138840f00f401f80a9126e081c133891a840f08d449b87f7127e081c2e3892684cf00e401f84d5090a2b84499414584520e8c19386ad1ffa0a54146825f2332503c029814516b5097e1d186ad04520c9c14a8ffd081a2af431a918b01d2014a12dc0d1026a242a09cc139124d08d611a803d007e1fe48728936846b1fbc4a141eb8ff224da0d6c877122504e62e3893e814b04e4052418f807a00fc8724139815e250c2f5803b007e1622054cb671255029e7888936814b249c2ab8fee8147015c73b81111ade1f3433b837d1ffd01f615682a502da058c271807680f71fdc72e407994461fcc512405ba3ca14843c7405986aa45f202bc25f014625dc09c894b0762015c4bf89790fde2c941ae4057814e25ec09c894b014625dc1d8805712e61ac43fc8c2f161a014c0c740578f8a028c4bb807900f6016403e805700b602944a68139129640c44b381eb1b81029e09c894b014625dc6bd8500814b029c4bd80a50f8a04e44a580a312ee0ec40f58012814f04e44a580a312ee1aa483f81391296028c1d88976814b25fc051897702722cb44a540a380b2016c03c807b00fa015c57580a712e6096c02c805b00f201ec03e8057014a29b40518237015225348b2871f035a254c0338e4112fe106c95d41ad80b2016c03c807b00fa015c0528a6d04b6028c11b80a9129a459438f9335014e25cc09c894b035a106ca0783831c460cb41fe894f1ce606548ad41ad814e25cc11a81ad12f508d61ff8d4c835b016402d807900f601f402b80a514da096c0518237015225348b2871f110e095c04c809d266a029c4b9823507be412c1fc86f7129e1b5c0d6832d218e258c7e285cb12b508d602c805b00f201ec03e8057014a29b40518237015225348b2871f0c4a4cd4053897307b20f545be879b065634d436e86f70df21b6c3cc847b0eae15941f240a9814e25cc051823704b602a44a980671c8225fc20d8306815304e44a586a7064e33ac77087350c72028c126824f0246412c03b826712be2a9c88e8d3502ce10bc0e9811b0599029e02c805b00f201ec03e8057014a29b405380a91fea1dac38f86dd0dbe25bc4bd823512d60b6c4bf83030f8e39aa181c25b014608dc4bf806712a618e41c1832d1946253a16dc0a30272252c127823704b60b6c20d8e410862254a16dc0a30fca45bc12f423580b2016c03c807b00fa015c0528a6d1fea1c7c05182370cea2d8c4bf93350daa1904a0787eb0fb9029605180a512e608d416d896f0c663fd438f93350da90b6e09c894b0c6208d43518c051e81097e133895e846b1b740528973014e02a43b540a5814a1fc44bf80a3046e096c03e807b00f2016c02b80591cd6177c2f2896300ce254c2dd938b02e216e438a82da814b01f403d807900b6015c02c86cb0272252c19380a50d5a1492052c26712be04e44a586ad014608dc12d87070a120c0c3c885070ce608741148e6b04ae253c2ef8691065a3372051c26712ae028c0548f871cd6177c11a896712be1e7c09c894b00fa01ec03c805b00ae0164020894d1e821214052895b0b8617444b1897912f630dc2de85bb0b3625cc5ba80c90e0a41ca052c95f04b6028c05285930b3e15dc6058946846b257c4ab825b01460294054823509ae256c25485930b3e097c2cd45bd814e02a4390876886cf059c03b42db835a2baa133ce6b0bc217ac4bc425b8272252c16d897304b625ec2de87eb12fe0e4c1cc894f128e103c7fa872112de25ac02287c084b70d9c03e807b00f2016c02b805904b61e6c1338aea84b704e44a582db12e6096c4b38229071a0dbc867825b12ce1e7c09c894b0b8e258c8068d8b12dd16f62de840f06cd16f616d8973014e02a45b987bc85b70b6c1b3c393129d0b6e16d87c512f20d9c2e3897a85b70b6c1cc894685b725fc16d8953084204e44a58327071a16f44bd840f0eed16f67a08b61090a257c2e8917912b50b6e09c894b12ae01f403d807900b6) (ReplayFast.packedGroup 6 0x1dbc50f8b0d13521e7c4f58a5d22ce3b0c5064a738f3e297473a879f161a1d844d4898f0ede2cfc4f58e6f14bb29cc52e8a1e94e72894055867514e61e8c5118a750e171c2c21f4a75867e134c510470b88421c2a539ca25161a41b44bf8cd094bf12fc7dc4a5d944a1dbe58686a1163e060421f8b0d0d422c7c89c83b3131e2704318876f1d8628344158a59846e370a3b7cb0d0ede31546d58a2092ff514c512497b98e634d2460c33f118125e604e80990c2125de294852d178125d633c8f2e92e73e8c24f819292df0e5454645fb876217ea4b5c3a7164525a64148967910614724b1c06310fd257e3198e1492b7024c2b949598e921b6a4abd35d14d5254e5578a14929f02743ce8c5f26b1252e24e8d348fbf184400b926d0fbd251e2ef85e50b72289232ec4c30cb90ea607b83a9045237c2131c26300a6251c74247838c661b4a169c0710f060b4c55e49478452441c1d58c970ade37c24a2cd7310751dfe07c8d0f0efe01da4a1c0f5033d24fe0e28bbc92773cbc51049379d7a2b0249ac7211fbe1d92499c71f1e1224be0178a42925718d431b80e88c9b082c1f590bc8597086c0b041fb82e207ec2dd420da64a290a0fdc92f085e19340fd802102e206ec444820d09c215dc2b8892b2096095403882cb20b2395a497caa903f5226651a9165147d07ee0b885bb03f634d40e381c5125e22220fdcd35231e071c0b883dd03f62262497c17107ae41142728ab5174601da495c02101320ac444490a509c2412a493c39306ad249650b91bb0bc202bc51249238b6a1d7c2e483068ea339149f189b281431e541cb80a10ea235cc28e42a3854601da48fca1f13d60f342598d3b131d246e2b2851c922f36d45004913a50a10fa135c26904d60afc3e749118a7a0b6a487c50905b5242e4da8a1913ee459c4cd43899422287c834899281472f242fa8925144501fe08783950711001e00380a280af015c03f490980ae2972483c05715ad23fe02b8fa88313015c0038188828f001c02b814691e7015c72a406b80ae001c03548cd800e015c47948bb80ae001c7ad48b980ae376245bc05720210bbe003805705dd22ae00380571ebd228e00380571e190a3e02b8007051d227e02b80071d71222e0038057150121de02b8c9e8edb001c02b876c90e7015c694485980ae227a423c00700ae321a050c00700ae028241dc057000e2f2a416c00700ae41aa00cc0570031207602b88b69037015c9974581800e015c2c04819800e015c5c845e980ae17a221bc057086d202e02b91a49013001c5f4480580ae3392400c05714e91ff602b8ec88de3015c378404f80ae013a3ebc057000e228a1f7c05707dd050602b81408b0f015c00385868f9f001c7b34545800e15123e1c057000e40823dec057000e466a0aec00700ae05723c8c00721251e26003805722d51dde00380571dc51d9e00380571c911d7e0038ebe8eaf001c4554751800e2512399c0571fa91c5e02b8fdc8e0f015c4b44705800e015c79046cb800e3c9a362c0071da11abe02b8edc8d2b015c7c54691800e3c0232cc0071df9180e00380571e8d17b600389588b7b001c7d645b1800e015c72c400f800e003a2c4c0071001159600388048a7b001c3fe4537800e015c52c451d800e015c646450980ae001c4394501800e015c40543e5800e015c40d408b800e015c045438b80ae20221aec0571039018e02b8062860f015c40c430380ae29da16dc057178d0b3600380571b0509f602b8a5e84cf0704759425b866a278211ac6db0a5238aa084ca3f146a189408441f19c7e28fc60a8a3483d7292451d8a510e4210843e741ad835a4a640f941ad8db614a430a8e2b013214f20c1cd4f0e2d04d64e98f2518fd037631d863d023502ee64c80b794c6275a052c7f118da0292054c057000e0cd45318c7f08420efc5fe88df0a3a396404580bb10be02da053c1f101d218d4117403f8fe202bc1d283f9067e2c64218803f104a075400f816901d20dc2040c2f3121100fe1fc8fd8807b103c6608f2f1d8100ee14c803987760f0c0c18f72800f037449d80a9125e00fc09a80a712260254487839700ae246c054892f007e04d40538913012a243c78886dd035a24fc040803d0072001c01d88b904d209ac15f831110c6213410b83870f2a43c453b81910f6d04e60eb845e807f3c4401f40a781ba04e449d403f926e00fc48d40a58a6e005a01fc0a5124600e401f84d70a6a1354242823503d6029c487813501ba24ec01d85710aee167c0689129121508d6054892f0e6a24ca0f5c0dd127600f401c878b06120c9c2d8890e835b04d4054892f035a07ac78889370fee252433c87c283d708d40d6c0dd127606b40f58397121d07ae06e893b04ce04d4054892f081e02543e041ad835a00e401d81eb12163fe401e803b070e0e24195833508362e9c67789171c020e8c9cb41eb881e04d401e803b23ba0cac1c34135923e246c0f5892b007604d44a1803d18c2245c12d890f04fa32ec0d6427d84b6243c09a894301ba24ec01e803b18c20e4c48b8cbb1225099e1c9891284b7037449d8397007200f41348135128600ec63082b7070e244c19581ff122e0fe401c803b06ea409c12d4139872621da053c0a9125e1a9c0534135923e02bc13e40dd92363c4406e80a9125e24dc3529009121604e449180a9125e)) (q (ReplayFast.packedGroup 6 0x1c34077811707fe0214211870d01de045c1ff827b010a49fc5428cc11e5e1b740be8a7902a606244f98a390d0e28bc2e28b6d182a2b142428489041208442bb82db060e034429e875f066622ea042ccc102d60214824427b93921f0436e84e8822f03bc386827b022e3ca464c89c0822f1c34077827b022e277c7568a22822f1c3467b80ef04f6108c4ab8e5d24fe33dc077870d022e09ec21182890a7e060402986b303121b74228c4510f8114fe29f89da8847292451d853f144909ee077811700a633dc386827b1e5e33043e0817d0dba108c5248a3b1daa2782211c617084613a44e4461793a2277c7d289da8847054c197842313e6265c51c8a2f02fe1bb41cf8c43182a3e14284848f05b5108e211839f13123e944c9442392fa3fcc0bf90b90a12218421187650ed61c842a189ee88474e8c0dc428993d6287c4e089d70a861c844be87c915ee17c42f784230a120b0c3b48861037109ee72e83df24fe33dc61b88e708a20604923923119f906263868e5d01de33dc27486b3022e014c93f82890312114413d817d19811146208845508a2455229fc721193113a64dd8f2917a50a262d6828918a6264a13dc5ad02a632740c482590c2e1c8449a8c530ec617e413d84e90a7e1424a1a82da8c2f27bc2a18bd30ed61ca42e2880111720b0485e4189873e054c30b89ef145626b42a1820f00961dac5d881888c2f16b4629827b1882185a077c11700a649fc67b870d01de24f454286dd0df60422077ccf724fe39743868c3711ce042436e87c101de104422a845122aa48da08bd27f0e1a1ea408b895d13f228fc50d8ca71fa21214514857701ea29ac077939523cd045e08b8a1492bb1c343d4895d12ef26ec4e28f29137e39447f5495d8f5204944ae897718a649fc67b8e43239e30dc473497799ee28ec51586fb150a255a4aec95d13de47345088b81031642b43e48729120617b24aec95d0796314a4aec72116d62f4c36e8a85257d255e67b870d0c661bec4738f2f0d760f7c33c849f11ee07fc8fa821d09c615dc06880eb08020d7a49ed27f19ee1c3452889f91452279478589cf147e30a47e88a1b0f5226741cf8bcf0b8a24f479783df1f9219e249eca3f120228d408486251f0a1b743cc83070f82157c2b283df04120d5a48fc7211b351ea62cf89570f521f042b885730cf21264281922d01d512fe25f8d5c8f5318fc32087a89233103c00a87c091cf18cc37d866b0f43127c4ba4785873a4242345c257266a1cec36a457586ba219a1d5ca191792171c4ae42078c8215d20e9d05f0c21036603c80d9144e1f9c47340d98f66334451080790fde081c51181d31352036450e8e75131e0d1c4e0839b127a10fc77d874703c2287a1a3c74d0fde23c493d818f0d6e41ec21a89771b91063e1d387ef16321dec0c782671df5081e10389c10fe6289c03c8a211a961d0c21f42078fe601e453989eb1b9e287c0e98207141a3c8c826420780f2373c50f87ed040e288203cc34714460eac4fe80791382373c0ac8785141901e61d589fd068e288c3fc8e75131e074c4d4839b01b2287410789eb00961e7c03c8a2711ca40d42eb85d50606218c7ed43478156074c3d0887b03a626a406c8a1d0f4227040558f75144e40c450f86df075627f447289eb0a86288431c8c490f6e0fac1a3898f00963bd424290fb141a390c5fc8f6d0e521c121a3c0ab01b228745139031143e18e40e983ab13fa168c6c08347141a130c174902d0d1606b21a3c76117f21c7c1a385708f4327ac2a181d301563dd451383ab13fa26a447287a1141a390c5fc8e8b0e4e355c1e68705131d1e862a181d3135216741e68919131d1dd6393853687570eac3ba8a210fea33e23bac0ab0756074c43d879f12fd0eae2b18cd083a73dd466881d3131e31f43588a231f2e287c4f580d9143a0eac0558b6b206228346bd8a268757074c4c787ef1669077e02688110a39074e0e989eb0eea287c48f83ab18122c945118a0d0f4202ac53b8a7b0e3e077c3ed4a7b97a6288a53bc0d9143a1b7436f87bb144d247e4e089eb0eea287c09288e51aee015c50647759656074e09281d30eea35dc50647758eea27040e987ef0f0b15ec721891e83a704943ba89c107561aa45938a0d1bce373c3548b2d01562fe438f802f0c72074c349477581b204941a58785143e1aa43ba8a0d0762014c52cca59192929d640482da8f0b1dd450687f914461e143d0c0d9143a2dac4f547759af616745138f99143e1e843ba4a5f88361e9683d8a208f43036450e90310f0b1fbc05547758ff2288a385c2db226e14222c2c47f14bd03662c287f519a2161406c87a114422d7c2c287f90fde036435080ab0e16288a06cc5850ff21fbc0558d8114ea1e942ce8a0d167e03641318ffd1bce39940e9c4a918e903664e080d9087e074c51040d98b0a1fbc3fa80d9144d074e2c287f90fde29d42ce8b3f0f0a1e946c0805317f62704318860f141a263c2698dab065603fc24e83910cd63f3c3ba897b09822a3c00b841b02c6074c0e447858b0a1fbc3c280aa94eb16143f780ab15321ebc1d3878590f62b44510476f923a30ca2c2cb0d13521dbc4f58785143e29d451086330b0a00dc50684b3048235b487b86d30a52184253ac76f0e9a28823c2c7850edd29ce4c78a5d826633423b7ca7314461aac3d583b3131e) (ReplayFast.packedGroup 6 0x446c23d847901fa014ca1282950b7e24646fb832728761c7c3a384a3016e3c643e58a0a8947278c5318a52816f2e542e580b6891b24ac8c544898e9e0d5222ec32d20350fde0458866878b0ebc69e43ada14e26ba194c45f0f02118a180c67b1a750abe8268a2a854f18f431d80e91671006e3f7801a83eb07d4691429d843e37f410f863909e60f12118ce5721ad07160b683d6811b3d443c840798cee14da009c079053a004c04685a1075a0c54153843e811b02345198079141207144da899b0066273400985a7075a0fdc10f41c580f2334403c81c50026169c1188f7b16060c0400b907900f23dec31c829d14a60c5421f8cd514c61c7c669824d20cd071600985a100f2286450485c3144e0c541944013838a004c1578b0f13690abe03c82af062a0eb603c8cd0855f0abc12c829d12c210fa157c013139a0abc1d68a2687ef37f452243ad80f20c5421f829d04b229146fe82a7854e2862157c079040f16b46684013840e004c4da423180f22bba103c079141202340e28de904b2475404683ad169e1ebc3fc86b6838b266c0e28013876201e40098aee838b27dc04681c500f228246f489b50096341c26c41c580f228240468a3319ea338c4da8033139901e64fb8079040e07146bb4079811a28cc0e28a3d0c4a286403c93471369071603c81c5136901e668f8078838b01e43528add139a0cb4103899b072a01e435287f91d8628640878231070d01e61578079038a0dfe3548b52838b023403c82af040e16741bf83a7164e047630585930b2e071408e437f939a0cb40468a33257226d4103899b072a3b1403c4347a5f6024a03cca19055e081c4cd808d00f226d435483b100a60ca41a38a5913990d1e1fc8fe119450ca614e8a5302a32e4c21f4079853a474c50c82af040e266c529879f02a21c7c497863900f20e5408783bf13c607ec62484ed12aa1b6c15586b480f3286414e8079040e0ca21a0c0d30d21054614e8150855f0a7451e93f31aee081e04685a3055e31f47cb86b106820d1c1a18df90f3a22d41034347853a2e7a1a0c2af1f2e0a7463e86b1173e0abc63e86b113ee3e5c046829d147a4fcc3cd8a331fe2292c2d183431efa2da425492131262426c99142fb9f2217b431042af879a273419689b5071e023451992b90b463d32118c23114890236046829d055e28f417d93f31a3e1fe41fb42af8d420a741578079011a28646688d81065332144cd42af855e0a741948a3d0c620bec6c08053011a474c529834107622fec63f89e30f3a07ec69a8db90d690d061948a3d055e0bec6c0899b011a286414e8a53136a0e541a0827f087e4b1c8314341853a18c417d808d10563ac48f9849d18910ca615782fb1b02023414e93f31a3e242a17dc08d053a1aac35093f6855f0c5421f808d14320a74153cb9314a5023604686ab054e16845cb42a7854e26d404686ab13361fe456e8ec3139a282419693d703fe0ca452242a79a3e023617d8aef06820a745298347062a4b1c3508c6f00a6461c3cf83b1054e2fec15787cb125e0234499434785f633421a0c6a1210a292c4fb89b51a0e266c025916909b212a42428e931d1e1c7c84d42fb93ee167454c82fb164e36041d394190f3a0d0479d8d3486830a744da859d14a6244c6ca8591095245a217dc6a1053a45b4522859d16bd07ce17d81f2853b0d0450c80af01b2155c61292d7165a0d1c14e87ed08ba4b341bf92dd19b2110c68a445d86820a743f68a3d07ef1eac1d9890a868f27dc1a08a19015e03642ab8c25053a1a945e18a3c823b04749f88c5a853b02bc1fb829d068e19d43f7845d19a22c9465a8ec288bb0d1c4fb80af01b230946768a18868f28f421189f707ee0a744cd834714890e6e8028462868f2cb44da804b1466341c26b84a9216e08dc1a389b5139a4ae41cd8268884702bc66843f7815e297214ec9f7133617ec4da8a4b053a28f47068a19068300dc522429d815e036466685fb136a27dc683829d0d4218c41a0882b1d6212140998ef513350d0635087ef1d850a7635088f085130d0489a427f867e0fe46518d0f255505d635081751b3e196c65141f184fe05ee2ef874d1c8602ac0f8808d184218cc0bd84bb23ea1e7421f84e51d7a2a540c041f1a39e07c43e28e430bbe0a2431c879d053a335475e429da39e07c4144829d12a61b7c21f862f1ca10b564b8843e853b18e46e78d1f0d4a3b84947894f098d0a2621f87c51c86177c8e681752062472456e8f6883e31f1472185df062a42d41528289239a40c48e487f903e10a2631c8c4909da2564678934a81bf035c06f891084ff284c12bc5eb0bc202ac05780d882f705ec26941f183f642d47c787710df20a949e8817b0dae123463382d480b70c9c353805b0d25047e3868cf71cba49fc042840f01de0a2437d8a6b0e021c0c07c81f1007a350c1d28b9d03ae250c1e091a10aee052c23d827f18061f640df8149023d07c607c86b30dba014c0f8857706c2128c23c847b0042301c2b983a3032616a414e845d0526328412b429d833e2fdc0868e1d2502166a0f8c0f9248a0ddc2bb85731d7a116c24284790b52067c0f8810d1b610a261fb808484f70e9414e41eb83d627820c4c91f0d0d045e52889f9147e26744db8241222103be542833f1cba1bec53587011c6a03e40c9844511c64e5c6ba408599ee))) (q (q (ReplayFast.packedGroup 6 0x8c4e0862d11ca0cb412081e10c9a0e0c1c38a21143a06bc0c48633059a3624618862b1fda1e2436e86e5060e159405980b5093a2a6a011c0bb144e008c5118a2103c6287c04f8a1d0c663d940c4889b1d7a12742bb836901f23f3c338402383c6287c5108023145235c437681f913ae0cfc1fc81e70ee229fc3668ca283cf008c51480bb1ae2078c50f86ed03f2275c13983f904d228840f386330c7e190415e8301054a101c0498cd0880f0fe419f837506e20e8c11743019ce61b5c0b38816857b190431f86d10a52149c15e8e7284e70fe451082811afa230453282ab00fa399c0b681630c7e38820fcc1e3143e02ec51380d9144a23942eb92ef100607e2134ca2903c6287c05d8a270c5a28347218bf917263d944eb9293131e0c04355402383c6287c05d8a270c5a28844728d4b0e6e1fc405289d70fba283419a841b0046101c287880a83c728840f18a230e6a102455c87f1150643dc73341e3817633443b08a210c7202ec513862d11ca158c2048a870e8e0cac75e833f08d625544eb871704e615ec8bc9149098627ac4c782370d420e1c6c781070bbe0d54413853d17024c143cc812b1352078c134427394420624543833f1d7a0cac3a386390176289c316843d178242dc34984e3046e433c35083871b1e379c4bc827b04e6317a21ec7470c7211fc26086db1242387421e8979197d102651086390cea02ec5138a290f5e079e65189d6817702ec48c8a21017618e45ef8a29007a10244fe860b03ce1e72305ca0d1bce39e2204ca21081e330403987c117be02ec79786391452062407c80ef180e275c9228b93141a079e06c8a2513520e5c19f8e110c1626044eb40bb97be28a451081e71446103c50f8721017626a4120916506d73cbc50e40bb9442079c5118bdf1452287c390836b143a32ec05d436b874628840f38a2317be28a450f87210c4a02ec0778b8b13fa07fc56389ea846b23643db85d7058a2062052c7f1014a349c1aa40a58fe243b405241f98cf628720f3c40f1a9906260c4927f144e062432081e713ae1d0c30941e7831210c40f34189804206243208c48831307e450f81e7083628a44eb88b5143a08d451387cd0f961c340c4423591ca1f342f885ef0bae200a0f3c1e7143a07e450f836b144e08d420487e50e6e288c04fc6df182a027c3db440983ce28740fc8a1f06d6289c51487ed0dda239481a80050bae275c44f85f1224d0dae93f8a2903f2287c3868a231daa275c4438d7d156a1a14204816883cf08d432088bb06d6275c0f386138c2627020f3d27f18f2289c0f38a2286d7190401080d9144a35f455a83df032e3f3c295849f06d622e433848bb83f2190401080d9144a22d44eb88871afa2ad41ef819702d23f3c295868500ea0dac71488b9959e270245aca2903f222d451380cb1172088c008849f11ed22e651488b5144e07e41dc80d9144a255c4e048b581b228940fc8a1f0c82239400289c102fe1bb462185090e2e288c3798af125de26a2401cfcb113d08d611a85819afa2ad40e0819702d108d611a871f03f2287c4eb8803144620ac7b08489141a160493f8a268b03068447285810e2d20ae29886850c29200e38f85df0e6e1f2451442358c82008478d82348fdb37fc4e041f98fda1d1c3208a87184e07e46fa892c8fdb19d4320802114521fb45138c490f5e275a3f6ca290c8200844158c4913ae1fb4401482b81b228941cc83970726263c4d489c1081e086c13d48038c822e4c0338a0d046e353c496879c8fdb4c5451447af866a108431688e518fe17c42f78bfd108e1f0a3d5c88714411e3681a820f05b62ec43c8919686d73bb424f867106d615da3c0c04b01c91d362808ed28df303f4471452ba75614aa182c305038e14c400b46b9877e061c083827c8d6b0cb45fe44df96fa35f450e80d90f0e1e34184832713521ae410782650c7208dc369807d07ae34d423f869c86cf00144eb407d85560a9403e801709be335c1b346b181b2402c5124281885a0a02355ca0d131e379c54446a1883610c472089d68d0f059c1eb467b828a26a232dcb3312b518b606c8a250c5a0e5c4d4462d8f66334412c80d9066e289447289eb0732263c1d49293143a275c3168a23064e196c04186dd2526275c19a87b5173a28345c98a290fe21cdc4948c670f19196e07b87b707be09ec0ff8ee70aed18b62eb85430dbe3f4c6de8bf30baa0b9c40045fb8a861b7c6de8bf305ce0c3a288c625117a227a19bc0d9144a0e4c4e04147835614720a0cd55066e0e0a04fd0311452189406c8a2507be23940a089c1232e07fc9e185110bf6263c7b28399028e275c38b83350a12107c04f4147931e03645128399067e058458c83751352436461881a10e3e051c54b8de68bf707fc1ef85fb04f627f20a0c6250ca218941f583ed11ca4f0c3168bf3028118b6853880121e2050230bc62d0ac917ee2b18f648b433cac2898d330ec50d1650e80af146903862b6932d01c107f61a281fc85ff0bfc15840b7874602da2c8c7350f1507de0fd81f71a6a05cc1ee905f0556005a29fcebd113513ce4a58a9c8693233c1a444e99b72298469a42d99e7615cc2b880eb01ea127c31b82d8869313b431c8cd50aee241423c8349002d131e462830689771b9c40187b689470e8477c40b7997608a48208f1d0cde142c75e926f093a) (ReplayFast.packedGroup 6 0x3640208a270c5a021450f8023138228944728a1d000a275c0d6820f144218e402d8a290c1e175478990350bae1f24134835d0e3e1c9c433831104ca42f411b83df229202ea02dca1d0082289c01189c1035a28841078259000a275c0b680990bbe021450f860d19621d1c5068a2300b6465c2548fe6835b008c4e08041144e00144eb8a1d02da18b40428a1f11ca26a40d68a290c1a32c45068a23206a175c36f832d0f6e17442ea83df060e0d7416d84cd10fa219c69a85fb08d6352411ac209101208d20d6c02313820104513800513ae28740b681c70136177c0428a1f0f8a183c3e482690e3e1c9c5108a23064e1a9c6758aa7209602ea0b6c5df035a28a430a850f02da2874134c041144e008c4e088e50f9a1f2417890350baa175c18181bd9ae214da0b6c1ad0c2a14c40b68085143e131428780411452177c513862d11ca18c42ff938524d227ac51182370d462e043e687c91352062c0d385d505e212ec48741ad810a287c0b685df01b20104513862d144a008c4e088e506aa1d4c19681ad0c8a51144d489eb000a19344eb85d51962288c2a18b810ba2175c421830711e621f48a641ad8082289c01189c1000a021450f816d06aa10cc02089d71962288431c82ab205631246788ddb003e141412a416d8082289c0428a1f00462704472860f12f23acc308852d0a5200144eb8cb10862288c0b68a1d00b640d412c85d7144218e46cc89eb09ea15d42fd416d8a5a021450f91890b02288202dc085143e10c43d5825304d101060428a1f02da0dac5069083008202747074041810a287c0b6836b141a420c51481bd00b606b413b8c7f13ae361435181bb038e026c318908307fe133469a84c3008250dca16826f04e2117a13bc16d00b606b40e3809b010a287c318836b141a420c011818113ae0ffc85284cd123a236c69a8f9322923cbc3ad41ad810a287c318816d06d628348418a290046185493486a310f60ffc49d405b944206b451187f7010a287c0b6836b141a420c06c8a250046270431c87350dea41f402d8c670a5226a40c08e67073a275c21783ff09bd06b60428a1f02da0dac506908304ee288431c84c10c2a131429881ad270913060428a1f004609dc06c8a210c7205b41b58a0d210628a43b0887b07fe026c21784cd0176317c26186bd0d3109de0428a1f02da0dac5069083145206f406c8a2500462704260871f144218e4196839318fe275c1ff809f1afa09dc04d81bb04f202ea13bc085143e18e43b080d90c2a4474600938513d6195c13b8d97170113061b58a0d010a287c0b69083145206f43e4427989861a74553827926990dae0b68085143e15ec30787eb14be021450f816d0af6183c3f587a5010a287c2bd860f01b2289401189c107260cb41c18237086a18442968269a16e28820b6c2690046270406c8a2507260cb40428a1f037a060c5148be102da283469c8c7f13ae0ffc3d988e5144628841b585631e5e28743e08cc10dba05f426085bd0c421d8c39385370bda0a3c2ad8c0c8983018410885dd06b61944046889086d706f40428a1f030628a4510816d141a34e463f89d707fe23944fe8c19000e0daa21ec5bd11e61882134c085143e060c51481bd18fe36144eb416d810a287c0c18a29037a31fc0b689d6837b09a401189c1010a287c2ef8183145217bc2f8832d037a275c094842100ce0efc5fe82590a6e147441e8ae907ab426401c41bd810a287c2ef81831c8605b60b68a2083071fac8758b5d1dbd05b61ff8085143e0364512802313820cb41c9809f02da131426180ba82db0e4c31c859b020a0adc11b869d030606f41ec86c3150902ee6be8d3507ae0f540b682ab1ccd027e31c841b0502312c6a74085944202ec21e809f144e02141ff80231382288c1b589fd01b22894472833713d510f604f8a27010a0ffc6a68a2088130ffc3f584310ef61f745458eb283cf19fc341862b0971021604f8a270cea008c0f3808513f9079e0f38a1d13d60364512862513ae008c4e088e5158e084420486af101d10263128ac7041e1244204804d073e4cf45e788cc8813189456382090422296c24884d909aa13e425680df0ba623342b64337892218942a18ac7182a083c10884d90eda1abc8bd43018fd62d6458b888e84d3008c19b41e7813e289c93189eb0046275c0c08259145202ec04f8a271442483c3568c4302fe1bb4511808b0e42150c4338ec68177027c5138675004602160428a20813f008c4e083670046270447280bb1452175c376809f143a40d46b8889e813f02ec51481e70be2036404f8a230ba227f437680231382175c51288e5158609a43e5841b05c626a43568a2105cb062431986f315c2127424f8d350a56059c9bb42e38a6e193415ec5d5060509ce336878b064e08b2134c02313820cb406c8a250e3e1f1c93b8a21135218cc37983270d5a07e66b086d283cf02ec51486ed004627042eb862d11ca19dc2ea86b1065a14dc5c783028177027c51184310fe23ce4510409f9eca008c4e0832d0046270406c862d013e096405d85d711ca14e40f383590f6e0d5c2ea86df120e0c1c16d87991062213c56541e78bae1c943da8023138214e412c88e50baa20045f989ea8177027c12c80231382326c0f185390bae02ea0f1c541188902ee31688e510020b8c1728c62813f0ee44d480d9144a)) (q (ReplayFast.packedGroup 6 0x7de05189c681db16746a0803183ee09c4011817b03f62c1c9c186a501da1fe4018878f23ca14846ad403182f6405c0fd86a501da0c7c221844d11b600c42db8f9a84e316b40fb87f30026028c70941f784e2515c0518271088e07dc01780ab1c861f22138c01304e209ce057836a84e307dc00981f1014600bc1e341d3867a074a119c5a3282e36020fbc1f7004605ec9c180a303f616745f88d1d1d22165c26192550ae107dea2984ba81db1aa40bd80a327020ec468f8b2701da18c497b83050f3a13a40a440ed81464e0400980ed06d506765098c85132905ee080813d8ba2514c00941019406028e051831519a21fd408040c983e6348c1ec40c58f3609ca051cf8f018a028c0b984c0818b028c6fc863f07a6031436c847b05d6028c6fc83d30c7e031436c847b067e09c2062cdf9067e028c06285770ae2065475b40c58932127409e8a6b1f1e0314064830503f63acc548413d8192028c03881630ee233dc38e40a38192028c1ee8df9067e04f436183d902f6126412a417b8aee15c40ce8eb6827b028c06483dd1bf204f40bd857709320b5c03b417b814603241ee813d1bf20cfc72b85a302f60a9415586cf00ee12644bd81330a5e360473a87730d121d720bdc63f0db211ec2b8413d814603241ee863f1f1e0314119819d01ea06641ec81f70f821f5415586cf06ce12742b7813d002605ec38f83c78f9202aa1b3c0a301920f746fc80c512f614bc26580170e8e0f3a119c0a301920f74119847b0aed08ce05180c907ba18fc7c786d90466008c6fc83c70f8212ea09ec1771ec21cdc3e98cb6818b03240518f8f018a04f40b383dc827b16742b88073093a11e49ae856a818b04f47c780c901460d9c03b8d1d018a0f441eecd35187e31221e8cf8f027a0d9c03b8d1d018a16740648df90c7e1264271833f12f612fc99185bf1cae130c00b8119157e12240dd882b221e01549b440c5818a37e431f84e31c490d9e09e8f8f0b3a028c15285711a3a0d9c16bc79b1a6a11ec94e413d8b3a032405186bf08a61b0c8608ca318920f641e8807705ae16742b88d1d08f20cf42cb813d26e10f4603880b0879f183c0e440c999ee0322182c36b0025032600980a3110e03241b5823385560a940fd90b5002e14a482f823307a637e2064c0a3110e032418283679bf203141ee43058192028c3cd833f1a6a1b6c23d85710b46395c19e843a819315dc5d08e9c81470d9c1e78f8f0f3a18e46fc817309a6032406283d1050210c40518e9d0aed028e67b80ab08361c7c1828739157e028c3e844c1804633dc25dc5c700250d9e67b801306ce0dae2e3802286cf46e414041fd8c8207f2172c533002d09de776895084e718fc363816707b509c62b88eb70aed09a621f89e0838f02ac52841ad841e429c3c28357031a21ca0c4c7231915036632088688177175c41082da80132d2419a80a9001216c2042c7930c9501e627d849480b718d4566404186661592011ca21004627040208a2701b2021450f805b000a275c472863902da28a42eb807914461cd40d681c70f6e0f7c1f5835d060622bc0c4881704de09a455982ab04e214dc30187c30a1e2d5c092841b0176005c0e5816303920ca407f8279076d09c60428a1f00b6008c4e08041144e18b400289d702da1ad45144269810a01045138a1f00b6008c4e0800513ae05b45148079035a23942eb81c70f6e0fac1ae88af04de288c0c486f7060e220c66887350c72337c13480890cee390c2f586190b261a4c4f5859f0d4e263c41489a884df17c47f287c884d306243648085143e016c01189c10082289c00289d702da01e451186f711ca06b42eb8a29038e1edc1f5830319a214dc30187c30a1e049420d90c71dde09520c4c8e5035a0104513862d010a287c02d8023138200144eb816d0bae28a40e387b707d60c0c1ef8cd1031201e451187350c7240ac36986d500fa1ac41968bfd0a6e1f0c2878b570836399c05d81cb039211fc0828d190d39071e0208cd10312008c4e08a27010a287c02d800513ae05b403c8a230e6a18e409186dd0da6071c81a8a1d0d3e319c13941c7804627040208a270c5a021450f805b000a275c0b68a290c7201e451187350dba1b4c66881890daa1ac403e902b0f6a06b42eb88e5060e0c0c47f8ae9038e14dc3e1850f16ae106c73381cb18a207241078209020a092415b41c7804627040208a270c5a021450f805b000a275c31c816d00f2288c39a86d314523d0c4d4820f1e2506b602085d5144d01e60208a270baa01e451485f10082289c01189c10a7242e42eb88e50e1501e65148d710082289c01189c10a72175c47282bd00f105b62188d8e80f328a485c807880b703640208a27010a287c01189c1144a23942ef816d013206840e081c700b606b4514860d141a00144eb8cb1144609a44d4864d14422ad43a39189095234ec4f58f911702175447942699442021450f805b0d4606b401189c10082289c316816d1452183400289d7141a06ec0e381c10132177c55a8747231245cc25482371f4e1aac4fe83af1b7220545d9904b224106b60208a27004627041b3804102da06842ef8a270046270447281ad1446175c29c867704cb42e415e8536835b288402d8085143e1a7c318816d038e070401186f3156a0b9439a86d324923d0c5a6867280b705b40e3809b0bbe) (ReplayFast.packedGroup 6 0x3132061d3c50b3502ae3798c4e814734d40e240378daa01f4369403581ce033a018cd09143100be50c91d30b05006e52180138146006c01b803100260f3401786390f3a4bec09e8ebc805f02bc055803501da00bca0640138026030c01140138026171c13840c3802600d4508801b006e00c421f80af079a02ac4c980c304c64d7c4d640c3802603b405780ab006a284400d803101f62fe438f8dff0202030c7ca8e9d26320522080c03700360e9c03a93d107823af43d340c3806e006c9cd803121664ef201ac0ed003600dc1d38031087e1674593927b096e02ac01a80c3054e1a346ff8d1d0126298c38f8d168187006c01b859d096e0c1201ac01b023a00da009c0ed003619d4061825902521adc01a8175006e03b406182590cea04a435b801b00260a9c051c02302a212ea009c0ed006a004ca2440358026030c33a80370f3e028c0e3401381da04cc06182590cea04a435b80350026098401185572099004e2bd80ed0cea054400981f102010546692801a8253006c01b829100260e9c59381f111e219d405580ed020300c471f4035806a0404055867502a100d60768675020202ac01a81290026311c4c6815906d504a601b83cd0035030e33a801b006e030c08081291e9212dc1e680ed006e006c4c182631c8d0566076803700360f341538e468253030c08080ab01da311c01a40c38cea00dc09480c30cea04a4055815102b2049433a8d77006d056607680370036269c1318bc882a303b4018843f19ee04d621092ac825300c421f8101172602aa080c0af004612ec5ef801a81db006c01b8031087e1fe40ac8c0901da02bc0558421020204a45b089a6820303b40578037015600c421f842100360f340ac8100825304a412080ed015e00c4055843f08420e54720412981da02bc01b80ab0036373c1e687f918120564018843f132626b49af8a1082032d844c640f1884225ba076c0370036056407680ab0fe60b3a076c0230036373c01b8133079a1e8c078855701da0abc4c840f1806e006c6e780c281db1fcc009803700360f340ac8dcf03e22bcc0188e63087d00de00d8133006e03b43f987f91b9e004c61e821f0ba207c460c89fb17862802076c01b1a4a1e7c0768423038d03b600985d101da27ec018815081db00dc009801b006210fc81280ab14c600bc14e8f64806f095c00d879f01da071c93d80370b4d03b601880ed002603c409a40ed9ad6006c0d1829d1405006e09480ed00364e04080412985aa00c421f80130ba200144de401b85aa02bc66880ed05aa0bac0c185df00360ecc09488cb140504a6076818305d62cb43f786390e8e41ec87b81f5270a1f7a00dc0ed030643ac1758b2d0fde006c16a8ce90b4e04a421a81f50fbe14b485b82d5015e3d3a094c7ef1aa20c540ea8eb2803703b416a901719ce0ecc2d3801b05aa1fcc00985d101da1fe44de80ab02521a943d88f770b4d04a60188129087d0b5616b80ed05aa2cb49c082cf01550c561cd846685ab0b5c16a80f119ee0c5c0ce802285ab00c43cf801305aa09cc0e342d781da00c421f82d7002635ec0c082eba106060a16bc27301da00c421f837f03010b3e00981a383e200c463f843e81db03b40d18d1f015e04020d1c0ed05ae0b3c0d180ed006202bc0788013087e102c62b42d781da02bc055897701e2004c018840b087d0b3e07680af0156087c0188b53122503b607682cf1cbe0b5a01bc03714050b5e07682cf1ad6004a167c02300621e7c16781c7060a33dc9318d131846259406142cf804612ec16b80230fe633dc18b908107120b3c50942d7804635dc18b84ba84e3471400941338266279c12bc5d1002603c4076413384ae27a4099803713e104ce12b89e90b3a02ac1388159096e004c0998cc906d60a9e2ce83a717d905d62ef85e502ea008a099c25713d202ac138811d874e2c9c2ce896b0d5204cc08e427f8bde211a138c031087e26ec13887f5000a004a138c031087e26ec12b89e9164a04a61d88128826700c421f8133079a060212bc257006210fc13f813304e109fe018843f04ae26240878d09004602bc138cc7f015508ce0ae81ec83f702bc01141f786d214ea0f6c5c5124507862c9893f0b2d074e3cd82a6827b13b44448348820300c483640c38186028c509859d19d20ec44d740a38146030e0578cf7006e37ba051c0a30026284c3f982590fce3b0c93186b68147284c2ce8031087e49ec00289c68063028c0618a130202028c4d78031014604f451b417b871e0cb415b818708ba08e448d413da8a6004c2e880a3140604f43fc80a31cea2654051916713e104f6a29801302f6028c0618031015607c497e4101820204f413a410182020d2c06180a303c2168ca298d1f060a07ec1a191bf24ae15dc0e98f3e83c3078400983b115f90786061803101461ecc1d88a991a3e33a48e841018202028c4e387f3002600c40518d9f0f4607fc689808308b104060518101070a271a080c1f702f6030c01880a323a2004c2e8827f0201063e0f68afe82f7030c01880a30fde10c43ac40c382f6030c3fc80311cc235da061d45304e2030c01880130ba208cc5028bad140226944ff818f03c226f2119c0c301461c4c25d8023046600c46bb42719a3e05ec6bd80130186028c1a1836a81db170c01140c3827a04042ce8f3b237e167407680c30ae5))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1428f8268813b0274262837f0b25026604c81190b2a0dfe2e385a28553005c154844286a70d4c7834113822604441bf435188ce00941e8821f052244dc8568d3908ce00941e882dd0816071410f83510ce61a36092801b14d605f42f68687871e1882339c46704c2150c148435185221b741318d39226e19cc1a887b68ce70a4485686dd0caa098c13086dd091e40d428482a705b60fb43db402588ce07ec01286138b8e098a012c4670036009423b430185d6056c180801a8b83174413140e783ae05ac638819f01ce11a6276802288cf0e341cd82590726234416e81250626273c2058b990846119c36e89c7004a183c2a18b611ae21f3421a88ab0f5220341ee804d09221362233c423072623441cd8313139e2e6436e8259139a0e462a18bd30ed61ca42eb85d510020ca616087b685bb0b741c9831306521bcc5cc86fb08023f3c0eb86dd071a19ec2114329a64a0b7218dc71503ae0ff419442dd8c2607141c881a305ba075c33942dd8b821a34138826307a20714343839b071a0b7418d801708ce118c23484210d4a09a2234c7cd0036177c2f28fcf02cb059429944678dba0a0420cc62f04d10b76234846705ba106c14087cd0832177c2f281970a651a961fe86728d1b1a3434d46a18ea65112343c6870d1a0c4c1c9869b84e6098a346cb31082611da343c6870c260e340098fcf0df6098c138868c8d3313ac1d9468d8b8e13ac2df80230fb22092343c6130dba0e342008393173219cc0eb84230b8219ee2a189cd04e21dac1848c1c8ce73f3c009465788260f12325cb611726106c4dc904b08bd18b620d842108be412c1344615871e1f32309c6f30025184679783b309ca19e2307c41b0a860fdc5c081cb0316069c22f83090ed61da437186e10e5210f21fbc5f10bde1f1c3b482c31fbe0fdc0dc460d80fa004a305c16b1285181640b80128c0313941d945fb89d61b4a2e0c6fb00250386200812517320f740d2854f0e423cac39488d901c116fe0b5802281c33e9c73b854f0a3a0e4c088883111064f4c07041a58b9e17ac2a18f9117022d948568e77034a23cc7b585ec878f155c8658677203a442c7958966873b0d2c1ce83c68b7b10040e28391034516ee14083d68b7305cc29945b78c76130c24145b180a60a4a23fc47f1e59055e0ab85328b5f1ab41938ab10cd50f3669a8686863b1a8c3188741049e0c7434d878b079a19aa217c9490d3e16ac8258ef30b5e10bc2168b0718263e6c8868d3708921e1a2d7c69f0b5634d47798dd10b5634d4318876f07ae059c60b45ad8c6e34b22d5c635093a19aa2d4c6310d4621522d3c0fd0b4d05a600f816901d1169e7398e81031d16965a485368b47148427c8016868f167c2cd833d09860d1a2cec3b3259e008a2cbcee91a1a4d8c29941318262266a277c1f304a61b5436d80210e0214a427745858b5e2e022c1c63f09051606088858886270c4c13989cc86271fac73d41d38c62074a055c793015506e60dc831280bb017c02e40018662000226fc4c309bd15d6259888a806f036401b456fa88a34822b5c0711ef105a62d68168803f16b400f44ef8b5a13ba0bcc5ad02f114ee2d6860e804716fc01145338b76008a295d30f004505ce0b980228a4f386401144e789ce008a0b2c165004505ae0b5802282e305c401144e189c2008a290c605004513ae275802289f3180401144dd89ba008a276c4ed00451396272802289eb18ec01084c31bc502ae3ca80aa80bb017443b404f95b2013a1dec761263d003600683bc8003000442c44e987261ad213cc63b04f1137e31f8584899b2b84384428fa1be0a3a265c09d16f113062ea87d6897f0ee471f41318262098a24bc49704c512ee35688e081bf00a406f44b7805a20b225ac02b103511f63188ac888f718ec8a4445d8f363a7a22cc50308f911361d18be6888f18e487944438c7233c221fc73d14dd0f8e37f83e2864701f4191443b8c6222ca21ad075043d108e6bc826088174a840a843dd9ad207c21e9d1d704d10f4691781c6879f36a415343cd88f2469a1e3ce45055d0ede5c085d70baa14e433b89030c050ece2dc80228763170401143a781f20472106cab7019d00d69e280348027004c106439b80261d421c7c01312490e26009894683d7004c0f541178026045a12dc01304b50e160098d6286ff004c4844109802604221b5c01312d90d9e0098a9e8693004ca19434380262bea18fc01323bd0c5e0099208862b004c92343058026195a16bc0131ba50b560098e86859f004c2d242af802626ca153c01311f10a7600983b68523004c524427180261fea131c013149d098600989f484af004c2d4421f8026285a0fac0130b5507c60098a06838b004c4e541a3802626620bac0130d75056e0098a3a82b3004c3594151802628c20a4c0130d7904f62e389cc82674a5405740ed896a03b46614129848a36245b3851b0e61003e0078838823b435c2bb40fb8026324c07385aa815f3ec450c407d80fa1fa48a7407d9a9602bc01187e3014a02bc011807d0aae414a03ec0fb00fa09cc080ca3d1cc628ca07dc0a50fe21cdc6828a8321ee1842076c15b0e6102ae3138629103101f607680ab0e6e1bcc06c86330da601f405784310fe22dec58c8c79169a2c12076c0ed0e6e336a076c0a50c661cdc37986d3015602bc2948979218e) (ReplayFast.packedGroup 6 0x106631e8cae813b131404e43dd89ca3ee217dc79b0c7e05cc1ed41c185be13946ea802307660704154426788320bec04480250b7a119c0f883dd0f8219e400d87a90c721394369802304ce0eca1eec3dd07a2022417d8025150a1226756826888cf170c20c82fb004a0e6c00985630c722a1416f854b0f8219e420884e50a1a375422c9187094910661ee83d105f60224148802508322a14134443589d60a02211c5d30b9e0fd41c5886e883302241f9ced502b50fc63188c9087bb0bec0128ae6878b0aac3a786d487270d542448bdc85f7022434d82fa861344dc3e487570f9507f610e824d03f90bee1e880890522071417d85f10bde0c2489b85368613009404481c504c60f4417d8309052209842a182a70bae175418186e70ec50366815863901b21b4c27584ed09ca0a0400b904b01450c262f885e50bbe0a4438f892f0e420ba40ad863906110c3e69a937686130a9c2eb85d50a660c0c01b86e708310bee1488263054e175c2ea82fb0a720c0a17dc2a505210ba63948774854b44dc6b887750f91055e89b8d710f921c9c2f6409d8a462ed2044c39302ae26e404e82810112273415280250b8e271c16fc6390e9217ea04ec39307360c4c04489cd054a02741ef80250b7a0e3416f846108be32f413881cb160e1a9c3c58f430a6a171c31085df07650b7e2118393073602244e6809d06120c9c5cc85430f6a1daa16ed13704fd055e0ab83dd07260224616415787260c4c4e7842102ae16f41cd82a50d4e0e4c18989cf0f9a177c728859f05d1055e5cc83930112273418989cf11a2025e89b827f18fd022604e83930626273c2de8097173202240ab8b93138e1ea421a4157939e1ecc16f886f226e35c485c83e481130e4c1cd85bd013a0f7404b8b990626273c3d982a50cea049412c84230a860694044871f138e18e416e83b902ae1a4c90784a914cd0b761cd83930626273c04b8b9904b216f4092809d054a19d43d983dd0a86069404487270e520b741f2886f05bf0fc402f83f285bb0e4c1898d71139d022653182c30ed20fc4435887110de22044098865009a0c3c26c84d701123e7204bc39b0b7a02741ef838d012d0a961c98313139e271416e8b991e520a9420582fb16c50a961c98313139e0b74794809d07be16f41c682a505be01dc0eb83c50f96106c1388462878b004c04e837987be3cba16fc0130c660e4c18989cf05ba2e6479489c5013a0f7c4688d891daa2b0c3e589b908360de42148d7d0cfe1a0c2be851d0c5612a42b280b30936138c24142a587360e4c18989cf05ba3ca404e83df004a0c8411382df00260a9453189b885bb0e4c4e2801307360e4c18989cf013a0f7c1c685bd004a049412c82dd08161ab404b89cd0dda35c45618509101a01342e883dd0b562b842d6842301d6121426a84b31f7e10d216ec3930626273c04e85bd11a2049438689cd2752320c6b887b505b90bee1bc87ca85bb2b142eb82c50c050386369812309ca01da04ec39311a20c4c4e780e105ba102c04e89c5078a3ca204ec2dd0816038404e839b07260c4c4e785bd04b2108c2338b99138e1ca439382fa88cf0e6c01280e10e3e3d0c6158012878b1cac38689cd0f6e35c4375837f8bae227a17dc1250a860dfc3d489bf1ca234e417d437f91a227341b5c6df07210b76070839b07260c4c4e782dd0d5a1a8c79442dd813a03841c988d107360c4c4e780250b7a04941c682dd1732271c794872911ce18cc2d489cd0cd6108c24f807702fa075c33d86e50dce35c430142dd8b7a027401285ab073616b407580e10e3e0e4c18989cf071a0c9c3c585350aee3efc24f89bf1ca2359432541978b5616b42dc40e187260c4c4e7802514c626e40708a85139903861c9839b0626273c53189b911a200942de812504b21ecc3db87cb0f9235c427f813d0bae109c2ef86190c060fdc37585331392004c20581710ee218cc01b409d872602745cc83dd0626273c01280e1032e1c7c4e38f290c721b4c5949249095219ac533419787260dac4e68313139e298c4dc80251509038604e83dd01c215ec0abcb9907360e4c18989cf226e16f40928259217235c428e808b1022220c433804d02ae271479487cb1e620de40f3415787361a8c2058bf50845038604e8393137e0c4c4e78e5101c21f2204ec3dd07360e4c2de838d013a025c616409d87260c4c4e7836b139a0ffc4dc84210f9a177c2f281571a8d00960cb839b072616f4012809d139a0b7420586dd04b21edc2ea85d10bae0f741bf84850c0a03d42bb437f8c9e195431482c50969065e2de80250c1a0e6c2de8025013a098c0cb836b8ba20f720cbc39b0b7a00941e88197071a0b7419380130dee205c0eb80f50c5a1f342ef85e507663e542bc4353884e10a43014197873616f4012809d04c60c9c0cb87f107a217440f8859f00260e3437b881703ae18b430a4197873616f4012809d04c60c9c1c6801300fa1bdc40b83d103ae0f140cb862d0f9a171c1a8c5df0a650ba674680430b2902761938b550fee195a04cc07d003500961a882dd08ce102c36e809d0f26009400987a906d6193a012c351004a0b742338099073502761a8802505ba119c1cd809d0133098c04c85d10b3e07c204ec46706a20b7413081c508161b7400d87a907ba0dac1a94099838a098c38983170132027400b824f05d2)) (q (ReplayFast.packedGroup 6 0xcde27684df09050c1608683b0803b027c11882f3003a0c12016c57b18fe298c21085df00590c1635e81f5019a177c25f8c6913b2277c4dc89d3066e2742066c3b30a661054948401d9cba027c11882f303ea18e4244879d0cf250f40f087c1198212a430480c7003a17ec0378384818f033406385330046067c2d186c90d82112c85542f387fe1f0466085bf09da13ac3648d3505023802118c5c304ea072e78c8b148333385c0e5933082430484067413b8bca385a04fc13b023e18e411882f30f3a0cac04f928f04f2066413b811f0c7219ec17285212422168c4869299215509e64ef81cb884206520ccc013193a44dc46f85370a12179435e8c7f13b226e44e885c50b92150c18188730ed608441608926813f04ec08f863904620bcc62483ff0f3a0cac00986bd150a330436e83bd08a6327431c8c4909860cac12c9137013e237c29b85e50f9a1f2438f847b04f20c1411b81cb03320e1c2bb84850a761374083860f131114ee5c089ec89bb1a443274453802619d44e48997030e027c2748c990e9a1c7c5ab81cb04f10ef61ff84dd0cf50bce12b80ff05ca326458a87c718fe1852172c5710cfe15ca07fc257023e18e41ff82f319322c5429d871f08363aec3e080b10ae215cc660845321ae0f647ca81990a9a11e407f81c905c90bce1ff84dd0c7908c609d818f9232047a09dc2f3031e095c2b982310276165a118ca850ae208c42b942f3831e29041798e170bbe179433d42f387fe096454286dd1d564c7c0ca83f70c421c7c926841b039609e408e8d351b39063e0c7825905e6385c0ca8eab07ed0bce54289190dba49341de418f8746103c0ca841b0842277c0b088c1167a063c17992bc8e13103c64440d781ae15b2380c9c921a628e237cc4911876035e45b80d70f211bd63d980d71cb60d6416283f488af154422b46eb822239c236bcc7f1302177c7fd83b2827704ec70b4617848a44c2202cc290c2e1e62042c0df010a0d6a10dc40518e2086c37c431d8c723d143ce425d8ace0c7412e46d18e6a29ba367c5df0c011b361ef8e808d8f18943768f6f0f321b2c29b46c38b4604642cd46bf8d961e62016c3bf00120414092838480571bec36a86d3123a492447b4029805a00a4015912511a11af61e788d08d7708443fe46b791be2ff43e146b597fa1d32249c5370a120c0c43984931829001e2a780068d6740ac31988872312137c624448b87061e64420848b04b20522358c6910f311aae44680fd10451aa67f189da8a0b05d456843318c661bec3e083df206e127c2bb80d10a090106198804084070cbc3af815d10ba080c18346a59a261e6234dd0b70e8e0934349c1490d25140e2e486210606140a341c2090ca511ce3708bea8017002c23987668cff3e542ce467b8c7a14cc1d9859f067a3cda339c4e50046022604481710ee1195e12b833d0c1a15c2325c16b0c1a15dc2b880f504ad18fe2bb8f9500450b9636182ab05c918f67db83b285b315c416c849f0cc6410a118cd450461181631686050ae517ce64e89f9143612bc2f98dca8c5b165c2b94615930e32144ea460d80463ba429945978b3a165c2b846078bc2179450d460589ca16721bacdf914e20dd22fdc10d183e2ef22ded3c70f390d861b093c70aed16e612b85728b53150c31081cb0aee052c2428ad28b2b18943918aec836706cc8a045838e1a065436e8a85258914a61f8849f23cd141633881ff06bd140e2f38536868f0d1c00d848980ea01cc6608a6b0c720ffc0e0434780e6006c660927f07fe12240e34195962a065433c83ff08261f343e58b610bbe0ecc299850309ca2f342b88577249a0d1c5094195832a1f32273c02315560f6226ec7c119821c040b585bf0a5213b41408d0a832b2c543e085df0bd60ecc299850509ba11fc50984e7166206542bb92ad06c2343497186630ade253a273c533076635147ca8aab0ae215dc2cf8277067a35d45e68347255913766608f2f212d09de20d87c504ee1f342ef83b30a6606fc90a85770a063e5433c8f2f0fb2343213bca85050210b46df844509ba095c2b9845304ee0cf42998529004513762d183b30a661374273816b04ee16e45988bef023915e675485928a3f27fc48b865089ab3af484e809289431e6c320863f0941126e8fa859d06ed102e27286d887a308a45d2897282ab05541b8426786de1e6c33892490b3903061fc82df20560a0400b8171168902260b584ad1c4605ca012c71f052224bc39080d902b5004e044849b071e13540fd83d11872004c1338089004a0e6c060815b1e8630aa060c4d503f60224133807b04c6126c1e8821f038a0a9c01285bd024a0e6c1c6867501821ab420585d50bae40d41a98b6089c73d0c36944d58112099c2e3826300f6004a24dc2670c1a126a25ac27d0a3a318441b8114893702241c6839b0b7a009413380131bae056c03d826307a20714153849b01821ab420586ed0baa175c5618d710a6e40d418144ad89da18fc36944a596d2362425484ad0a7a02cc2768a570b05030619380c10f15126e03d82630ee21ce400281d5023209a4140849b0392171c0b8449b84c6119e2e38520818301ec1318327038a319c233807300ea151c060828d800a09a2060c32705020a343b8877901810a3636b8e21266a18cc303828c88cf319c29287790dae4cd41468783117d) (ReplayFast.packedGroup 6 0x17c42f78279212a281400483971362063c48c8a38831f0cd43128c430f3223bc2a984b4818b013c5208033009e004ca0289df018a0052027c04f145a013c01989d908420054092818f0f9a17ac2f894091daa0024515891917a9063e027803313b2005400993f9018b1ea463f85f10059013e0198015009e03140c790b91c2e280c6b891370bbe17ac4ee851d14263b54441921d146e12a425e92fb0b3611ac9e2418f818a00540198e170bca01aa062c033009e00540c790b9018a04941cb8d71226e1424406804d05ea3b545c9821b1232052418e89a68437086c5fa89ee831f0e9420791dd01ee09ec250811f031e3af46f993970292387c38186d91e8a3fea062c015009e00cc11c8125018a0d0412c803c877b00245314341a17235c489b85370a12147441e880d15d206ac02682f593a62fd44e84239874a103c8ee827b0942047c0c781ef068205249cb8c071bc63fec36c404f806600540098c23009e385c2f2806b047247da035c1990b3e18b2027c04f002a04940198013184600a43d982f5030248c493289a1137242f45ff8e5b0b9e174c3cc86f900d50bd601980131846013c062823984b200a485c913711be142429b851d10d620f457481ab137208e44e940c5962a170c78c404f802600a40198015024a42e406281811342013c4dc40c5832a10841d78259024a1ea40098195018a00a49988e3f091219e430789d0818b004c0148c230bca0a9421089d50aae1bac358403380660314520426d908a2852062c033145e005406283a501de0cfc81389f3140a2e9c0ff849101a2421c56340c5806628bc00a826d018a1ea475240c59392285464c85570e0234e45a0867509d21d32019c033018a28b20d6c54307ed03160198015024a031417a83a5067e409c9498ba703fe03444f88a03035a2b1a17ac01300520ee44d789c72172013a062c033002a0ebc062833f204e4a4c5d381ff04ea03444f88aa1035b1e4c61d40c58066005400983b90052031413a8029217244dc6b885090a6e21ac11c89c6818b0ebc12c83ff024a065430789f0806700cc00a826d175e17943d48a0f1932314c39487271a720312019c015006606b401e8012835b00cc00a803d002a00cc0d6826d84da0bd2118c231133d0bd65358a8484db0ffc0734239865a3dbc36585d30f321bd434841ad80520ee40928c9d1932170c89b8d710e4203144d2804f137903162f2912707fe04943d487c114d605f40eb894302ce17b42358b81078e27a2027d1370f660cb4805820f0f0a142485e818d10d60fd4160887300c209b43b58e83099e013a019c2f30066004c077809f8b8609d2019c2f3002a170c13a80ef005200ca02ec5a3003900ce1d7825907fe049417981950f52179430787c118a6449c53581d71286059c4f4846b078d0056019805d002a38cc70b85f10bd627745098421032a00b202ec033002a01744d889df066a10840c0940524ee03fc51c405d80660054062805d13b2108457b8a2b18fe03fc8e7405d802a38cc01980c505ea009c02e814314c6019c1df833508422e4c0bf800905d2364408389a70d2208e435f405d9c66009c2bd81ad0be217bc07f809f00ba3fcc76a8067077e0cd42108a63001214dc4d68239020e1b2c35843a78f3a05247a242f5802a38cc01980c5226e065485c8d71084214dc46a89a1130e0d0499889d51a7630346d785590ab60bd21a0c40f035a177c2f287c119820ecc27683a6835b38fc07fc149063903167198c230302276446a89b91342261c6078187176242e489b850901fe14da019c033018a00541a081ad067e0ffc5bb8d4525f61aac6038cee86830054019833f018a065420d88c1272e33bc2de81ac85eb08e42c441ada49a3b5a019c0c51482005406281ad140628b44e389af006626520d6c015018a38cc516819508360ffc01481ad0f821b746a284e7135e271c741833d17c906b621484270bca271c64e82a5065a14244ca89af0f0a0d040d640c5818a179417940c5818a0bca118cf2918622712064c8db05ea4af406440c5802a031489387cd08360ef42e1823114090ef619f8a65214203f420342319c66327433b87cd004e170c4ff89bd134a262c81182a508520cb45d8850901ff1a440d640c587fe449c3e08a6b018a03fc00a8149023e13d4624421b93a63b5450041ab9daa019c1df833508420f5202ecb8513b2276c390851522ca01742e9849282e317c404f40db8d7a004c3d98995138e0cb406d8c35058a108a04fc02d13a5007634c853302e2005a00ac09f03ea005400e83a302b2385c2ef85e50bd6284c48c80cc82b3103c19f8b8b0b4e2e9a00ec09f002a07d4009801d1c2e177c2f885eb1426164c01684a90c11007604f801504ea271c35e801d148228b43b68994803b28b44f88db311d5005604f801d002a05648f5814314c61c8448c91cd097d05660ac8015003a027c0fa8919019a177c71f4159802a027c7568fe8802b00741d1809f00a60cfc10d8ba701fa2dc4532841b0892056400a8b15018105660ac940f0525050e998923c803b096404f805304620bcc00e91eb02861b741de81590355112e53184bf0f8e48020d5c4511cb9050e0d587211daa050a1dec09f003a47ac11882f304b219d40d586dd0f820a1e24486788357308c0098287239e4cc42898ff300ce237c28e8d550355))) (q (q (ReplayFast.packedGroup 6 0x540398049136e29340238a6913f2291c2a18ef5007a2672039c0150092011c20787c1015a267436e8109136e29344fc814906c2150c5e9871f00e502b613d91dd03de301a039c04b1b26135a024c015008e103c48c87c10dba0422023c015148e011c00a86fb00922a1491b404980e6011c00a80c5075e282c2e186fb0f760bcc00a80c50c6629344fc8049241d01ce0238013002a273c4ce80fb141603141989236808f00545238015146a011c0568a0b00e629344e7832d0026240417989e51a2203244fc40db8b4225143b240c9919a1e642e786f8815b01cc00a8a4d139e004c3d482f3246e09641d7890113f2047c2a184890cf21f0466086dd02fa075c07a819f005646842478ad3029501ce00a80730b86282a039c125002a273c1968013149a1ea450d855711b2181c48089f90be6150c7e88f91170217144a282c311e5011e00a804700e60bcc91b4073808e00544ce89cf00260bcc4f28bcf00e602b2063c521180102b65058a35120229a44fc88cd267901ce00a80471cda01ae179811f05ca18e424482570cf219ec3e08cc10b46162c3ce928f018e1d2c3dc4047802a26744e78013190a170c50d8a0b008e48dc027c149023e13d431c8c48808f00545268259146a1714196890113f2047c31c85c90f3a00ac36e811f0c721f047e38f9526460a0a015c543065a2f4c3b58d731b4a200200ac015009e00ac0358073148202b470b840f0bd6284c023924d044e2f8c5e94047874a103c0b78f45008e1f02056c3a528461c3c5424073809e00ac20780150452350c82e406b81b600ae0158a41015a00ac8fb83ff002601ac35e80ad030200ac039804f002a1ecc54286dd1662075c0b589c7135e280c755819f065a1dac068830d08460d62056c259005601ac0398015015a385c2ef80c9021b385c11381ad2559032631886a3230e14cc1d992491eaa149ca1e816e815b01ac13a83ff0772004c35e802b00e6013c00a87b3150a1b7459881d702d6271c755819f065a1dac06883590582108a015c01300e6013c09282f30056277ca0284210af631fc2f88009212900ae00a807305e601ac02780ad030249941798633024a00ac4e8920f034a05d44ea874b0d121b0c48640ad875e0bcc37d87bb0c66483c35182270093150c02480ad1e5d012602482850fc21362035c073002a0324027806b150a0b64598859f0c9503260628f2f0cf2127c272825080e703240398ea481930434039813b002a18cc064413b821a179400a86330df601cc3e4871f0da6492447b83f103fe073c7944073827627240c3839d00e5061e027813b02b2179400a80c518fe277c3e484ab0e3e18c43518b37043505662cf826c827704ec086c04f024a17940868c98827704ec00a86fb0c66326438f86d5123a1e8447b413b8bca0054062804f024a1f24086c7290e4e27c45c087cd034e062c2f640ad8cf2104422a840b09ca15a48fa828a809f013c52080ad009e265c502801501f64e744e440fb86f20d8a056c04f132e0e64039c0151482031459d89c906624b9a027c01500e6013c07d813b015a385c2f58a13021a490a056c40f015a056419f844507ae05ac5988a84821b05bc06a810c827704ec19f816f095503ee02780db881e3cbc00a404f80e6013c0c080db01f504360fa81e081b701cc0278181002a036c79782f307be225a06dc0150c6601cc02780c98bca1f2438f802a80e7005459d80c900e6095c0ce86570ae50326039818700e6013c14e801501b609dc0648e170bbe14cc1d9833d021a15dc2cd84c51a1903260b783ff237e34d454280c90dba514423d40db809e0054039829d032a179464c841b1c2e1c7c1ff91bf02de032423d8d3480e7013c039811f002a095c06d82f30c0a25d206dc6330df6326438f80cd8daa1b4c0f98ffb0d3901ce08f804f002a1bec2b181810d7a065420d8073050e3cba039c6451932179438f86b3130e26844e882a50096150c2e28da11b0d013e00a804f081e21243848229233232ec75e80cd249a036c88d80730022426c11340db882e016a066c7091d7a103c8cc80c51d96446a027c04f019a06648de80da8333033402782570332061c10dc0150a521c44598870f0162192c79d8cfb162903360278015018a033410d82f30896050a10dc5e508ae314c57940cd818a1a8c06682f3241d033664c871f102a25d2062c6fb0a52047a027c04f0436036c2ef80c509560332113c9ef1daa274210ec445061503360fa80cc8437013c0628187a49a160c98f40c5809e03140c385e501b7385c63f80db04e9061e0628013002a1a8c02789c7002a061c0ff816f065618c41ab835b07be03443e08b310e1e17ec1c285df0a42300470b847f0b7d061e318866d17662cc4306810d02d64bd41c240fb81b6280a062c0150d4618c402781950836031410e822705fe08740b78529166219a420985710aee0cf407d83d928790316318866d17661c3c24e84f11b72385c2ef85e50765013e00a804f023e03140c381ff039d03164de8f2914c603120e7c013065a00541bc8356830f005408f86330df623dc0fa92491f721b4c38f85310a5e32641828598809f1bec3518529285a07fc0b7832b009e004c4c289bd018a061c01640c58b860bcc4dc404f86f2249a019c40f039d005600a81250066013c47a8a2f13be108406287cd0bd6) (ReplayFast.packedGroup 6 0x1c7c0368a19154e106405985c5030617240a541838022292c353871f083219d4108903b148a1d341ef84470a1e057e051801682970a3c1c582db0a6e20fc3c8851702be194410481ec80db2c542f285571f6201b45a0800b078d04f603580110bca0cb447e8c7f0b8a00642e486ba81af035c08fc011023b171c51941138f6a0d5a06bc5c70022035c03589b525720f2432a8795090a1e1406885770079035e03585c7002200a495c832d030213fc00c406b802219d401e8563139a23444e189cf023a096406b86df0f6e064489b83910baa35c408f806b058a36846a440d7823a273c06b89c90d4e096419381128277146c3a64113802227244e188d1139a19d408987b7032217546b8811f056a0b147e586511372271c3ca873519d62ff406c80770f8605ac2df841b025b1b2412a411f86060fbc42983350842019c5fe8141049104764e1803d0ac6047400889cd133e1b7c3db819111a2273c89b85d5217235c40c0851d07de21f41628d571a91047600880d71392267c4e788d1139a19d408987b707be06440c089b90baa35c41f782c51e26271c3e187350836036440b816b1cfa16fa089c0111392273433a86dd01061cd406c89b9184603be21086b681af004409e40d385560172036c5571a36432c80e806d05e21d3201ec03d008f004402340858ba207c2035c53705d204b46de404f9f3e079a01ec011009e28244ff89bd007a281446e85d50b8e175c0fd8a0b206a42e418184e90379013e02780112795013e009804f00d603ba027c0130b8607ec008803d01de3dbc52588fd064a42e41968d71226e14dc3658de901a500f6008803d008f17040f8403d802200f44de8a09000a274c06b803d13fe279c3b08a0300fa282c0088a09137a40d42eb88dd0baa0c0c4548863060e00144e98275134a408c7ed8f131d9a012c301804104de0d5c3da8c40807b004c00893cb01de011c0fd807d0aa2005401e8085009e1a92042c6a70e7a1fc419391e50f1e148c3ed404781de0214077806b002203bc52985c3008e1a9c6b88007005a278c0088a45088e0172003c01114a635c447e91d3000e2862077c0111859021604281fb00fa172c00a404f80fa013c00a408581de01ae81a804f15c60214035404f8f2a1e5c02740ef802223f45298a3d0c4a3dbc641832d0d8e1e647c285f112061b1441085d305b5037e0248014810b18a404240db8e6a0362042c6270bb20212027cf6f0f3240d42ed804e81af09d41ce40c98ab2156c03182db10fe14f424a8682818b01f4522408982d6205c044407b8c4a22f4805889e80d73dbc81a85db11260b6c3628799009f0ccc25b834f0ca5012600289dc808f004451989f71bd23dbc00889b525723bfc7418ac71d9a40e427f82c901bd00f6041944f090e1d52019c4ed0b6d00565228011808e00f45ef806b0e1a005459d81c700921794367838900660044276811c8093011c01e8bdf00d61c3400a81c701de032201ec047081e00f4797806a807b013c0f8804702a201ac03d80c504b609a406d8cb302b6035c1c78047009e07c4035807b081e11dc06282690092036c0f5803d034603fc606821e81b7103c03d8477038e0a442a7821f07e6035e02480fe818b01ac179804f01b501ae00d804f8e1a0052023c047009e1fac16a404f808e0124027806b0df62a1418a404f808e071c0e2804902a201ac03d8291009e0c5410f82f30aae44dc73486270c52087c85681131ce101ce2e181fa80d7006c023c70d008d012638680150036005403581f1009219143d9807302b61a8c06b834880e701cc00a838f00d607c410f912f04c101ae0248015018a006a024c01500360124039801502b6087c130811f03e20e3c8974049802a006c00a8073043e01240e3806b068e19e409d8015052201cc10f82610a8644dc8568d1b0d0e069c34687c082770bcc084cb9304d101ae0248919002a071c039821f0346043c0848e5d1a1201aa084c01500e6087c73c81f080e71c340398109002a056c148840f08ee071c390826108722f4a084c91900e70054180807281f705ac12a4073802a006c027c01500e60c5402786fb1509013e00a8073062a013c0f880d78b860bca039c01500e607c40e3829101ae056c2e182f31daa09a206bc01300e600540e280d70d46111c06d85a30c21036e2e181f081af005419681f105220a9c0a883670b860bcc1348f6f01a634443c986c510e6193a069c7990b9e174c06b4073802a1ea400981a3018a054416a81c500d600540e385e500e61e4c2af80c9002a071c14883ff150a330436e817d054a23ec1474073802a071c2f2832d0f3201cc064cc7f04d101ce1968015038e0a4415387b307720ffc660817d054a21b43488073203201841fa40738d220c0c069821106b5005600a8bdf008f00549318073145a011c03980150626032457386dd1a260eb2064c0150626011c0fd87c50cea0bac0648e2d1482284c2ab832d145a054c1ce875509f626bc509831f0f0a429c46c818d01560c3406d40c9830643ac3f581fb0e8e18e487b84ef270a005a023c047148201ce93f80148093060c17590eb0fd61d1c31c840921ee005c296869b1209011e12c801515ce1b743f58e9706261fac0fd80130d7a150c5e985c50ed617241738dbf0f7e200461183df057e0d5a00ac049008e103c00a8f588093)) (q (ReplayFast.packedGroup 6 0x476122803a8053157401440fb8022434c51e402f8022294c6418625117a23f450c802f0ab2156c69c827d01af36bc5b3402f8c4a1e6481983330022294c47e8a19005e407438340c58e021b7c654407980220312035c5f908521f32015c4211f0500a6008862511fa140428e88a500821e647c2875f04120864562401980220064035811d03f5006603581fb0b8e004403c802900d60c4c0fd803d01f6096400a801901ae27dc1968113095231ec2e4802a822718e485b9305046e0d5466e40d7802209640fd8a190bc227dc2e28f910055006600887470c721d840fd85630dba1b8437181770daa136c14b80d713ee341c19680190f2615742c281130406278c815835502d9044e1049077000207a4097823718d6135a00cc32d20661e64313864921b6191c58d801909a20634119815d0a320c0c3de83c281af004436e817709b607ec50c80d70aae192473440fb802201e43b0806b062607ec01e89b52572291431c874701f60f247418795090a1e1406881310292234c089413180221d8450c8fb109521a4a07dc011148a1d1c31c87610dba1b540f982d681af004450c85570bc23ec481985b50b923cf4439879108da14f203cc07904e601aa03cc01100d60314525406d8e7a1fc449c406b80da01ac0088761064901ae036806b00f203ec0988259028204f447480050a72175c4ec90b913da150c58080d717e61754400413d80d601b407d813104b21b7c09e414180221d849018259027b17542eb81530a720d74181886703721dac30c82a4826303ec036806b0a7204f44d585d7217227b42a18e8b0baa04c453640d78dba1b9453681a101ad04f6035806d01f614e401e85630dbe175486f87b707da0c1c181887d03160e445e9878d05d217c41db41318a8617c49d040fb802201e4036876100d628cc00a80fb13ee341c0088259217223f4196913711be022c1f2885710ce20fc0d589e302621dac0dc805f00c200aa098c6dd0dc603640dc941281f700440368a33217201e400a86390ec200f40358563030226d495c89f70292341c74580fb1432044c2cf8579095231ec096c0111d1623f419688df217a2c6c29b818d060600647eb4113802227dc4da8131155a45a207dc011217223f42f58f911702240c1f28509112a21cc7dd85dc80f3171c008806d00d623f45198c99193a1794394807904b227dc5c085c90b8a240c2848873005501e600885e511fa1d8433a89b513ee341c5c085c9120617b403c896881cf0c243b440db884222843e640798bea3f342ab90cb1a3640cc0d98e710b020ba2036c01100d601b403c8a53149a27e400285d713ca052c0088a53146a40d44808a4d136e291c10788d706ba219c7ed80e720a1035e16f833880f30044036806b00f2035c5198a2f0d4e0c9c06d813d0c5e044c4ec40db802228bc51988e90cea283c5fc80fb0f6e34e42eb83eb16c213a43a685d506a6146c82340d780f201b403580d701b604b433a800513be35c427487c31482106c02e874b055642aa096c8f512a628545fc85d7206a17543e6867705b634e41a985090a3634ea06dc6a7064e036c09e803d0af61a9c2b190350baa175c1968d7109d22b8c16d85090bde1f2438f8aa7083202cc3c88799228e209a06dc6bd000a40d407d87b707da175416d8d7109d2180c28485ef16921f2420d851b208e275450980db0dee205c2df816b025903ee19386a70dba020c67582df0a92164206bc01100d601b403c82591496060c06b801109d235c433a814113c603ec00a41418842019c5a48141028d035e036806b002235c436e8a4b0cea061c06b89e2830f13a421087c28307004435391d318fe278c3e4871f01c60054073c0db0dee205c82580e681c7004450c899b092e2e3469d408f89da1b6a03cc03d00da01ac03c89ab030227640088a33145e023c2b185d50bae1edc1f580e3022703ec51640e391d20e2c419835d10ce0b6c50791cf0cee0c4408988090ab6080434b80e31fb604bc5ab8e310a89044e80e8b4114d9023e36e80db010501e6008806d00d619d401e856300f2292c47a94111362083c81a85d50bae3c4c52082db06ba0c1c453886710fa09bc7ed85090bde1f2438f80d90dba061c6a44079830201b40358079030600f408981950caa19442428795011d06561078c0f135e03ee06d805d0dee205c21682ab01f5062e2278d4882271b74041863901b648c43ce832b0225060e0088181007a01b403589b503060f247418795090a3f0c3c241838022278c36e80d781b6291203cc18100da01ac33a803d0ac6035c81a81830f6e064403c80290baa0b6c1ae808d114e219c4d3820f1fb63c4c13781878096180a046c7b7032240d416d83070bd63f3402082350ca202341ad40798f6e064481a802900f2269c10788d712c6352203cc7b7032240d403c86550c9e08241a687930c4e175480e881880f3064427d83070bd621f47da8078830740d433a86dd01061ba439a80d913aa48c499889a115ca175c5fc867706ba219c4578fdb04de1cbc3018b57025e2c6a06bc011030201b433a8a1923a61f2433b80d707921e4c80e8b410e99035e008871f13c61b7406c8a4480db004408e80d700da29340a5c323148d01b62e3806c827b1b74698808280db004452580d700d613a4805813d0d4e23f433a85e5162a326463f841b258e) (ReplayFast.packedGroup 6 0x449c20d871f024600dc116805b1c5234d41fe83d683f323544ed89a1032f175c3768d7115860b8a08ec6ad0de6134c2d58d34806b08643568327006a273c08e89bf17f21c7c0cb89c6823b00d44e28127139e171c3768ac31ae2022c1f2885f107e047401789c6823b271409389b91846108403383bf1f020472075c245053100d619382190d5a03ac06480ed006a06843e480150e3e1bcc570878b090a14d4062820909a100d607580c9064e086435681f9031600d400a41f98f96005438f81978c66059e37981f881d7086411a80eb093e127469a84d3032d03ae0b382190d5a2b8452380eb04ae15c2075c3af0d5a2b8411a8403083646fc18d85ab01d615da0b3c219046a00d40b3849d093e08d40cbc1970e2a171c0b5860c832f34d482583270d5a16b429285c702e60f6c74083d7266a0874158416784321ab411a81670f3618d431b84cd03fe197c2e381730aee065c06885a30d9a0d7a0b3c2190cde07fc2bb80d1163500d619386ad0c661bcc570821b0b5a16ac24f868b1a6a412c25d8167006a0f5c0298445052508d6356800511aa276c4f289d113ba2b8411a848513aa4cc421b42358d5a18cc3798ae1043619b42d685ab093e07fc25d8c93064e42f42e383df0a4e067c3458fbf08b616c210dc6330de616ba10cc0010052013e02781fa8053000401481c502a208641c781c7027a0a4481a82a70baa175c18182a48433000409e8219033209a210cc2190389066600d85c7004500a60008151005206640e2801b027a086c13482338c72171c11382ab088613b462442278b8e017210dc13d261a0a4210cc005027900a6000801b000204f402b800100510846146813c80230044751420f80224942099c011026502be00880ae820300440804031802200c2103c011040d0826008929484070044192420180223fc20f7c0111c8d07b600883b483d700446834065802201920f4c0111bd1078600891da839f00445e4419b8022066a0dec01125ed06ce0088bac834f004466c41a580224cea0d0c01123a5067600893288333004418b419580224a0a0c6c0112405062e00892c6830f00448d74183802247ca0b6c01122d10246008809082bb004438d414b80221c620a3c01111f905060088270827b004413141278022273208fc011133504560088a0881f7004452540ed802228f2064c01114a5031600889f68173004450c408d802228ca043c011136901ee00889e280af171c017404f8022184a017c02f01120a0427c8114805300440e2828d04c500060008029023e07ea020c3071fbe0bb4441804e807b02843cc4023811200bc21a8022805f04c4044904b07ae11a469a4029800228d400880011466006451589c3289a32e40088a330dda2b0c46f85d70baa29b2000c011003200a40fd80010b8e28f2000c02f008200640148313007a00042e481fa800300445259435170a18940fd856300ae0cbc3cc855f0002150437093c300f500061978c290c4a1e64a1a83070606080c43e82090486000432984950b2a16140e6853680af50d431281fb065a14543cc855f00ae1504370807ba14e0a3c817876a80af0cb4312830706ba1d7c42f82090c2d010600c802f170a00a418981fb0b9a189414f80050baa0c1c1ae885f018a1e5c3af8209048a36241c181e905e20a6a017c011005201f481440298022006401e856300520c9462b8b85008228f451c85d5000a40d42eb86df0b8e42e49288a3700ae01748e683ab0cee023401787930191015e170900b129901060088029064a00646418625117a315c020931314961f2425885f10a1214044308885065a30c43cc8f3105a101060088325170a40d42eb807a8053006401e8029017218945c2829f01f6049c2eb85d5010e286c1ae88af05b60c1c31287610ac60104064880900ae0002020c79915be03b40204087970a0cb404380bd9ae6091c44c40878c4a0a7c2eb85d506ba22bc43a830705b6001452386250f3215ec4f28761010e106c140838317a2143c12280bd0e6236dc2b24087810e10ac1c18bd1048a02f43af8565011204c4235830e810f220c31287610342021c3b88731110e19f46c4847509721d7c29e84a50166205c27685be824f00645c2812682631bdc33941278c4a0a7c1968d5300f503ee05c8019170a00a42eb80fa822b13ac1d840fb939e189414f8d710a2102e60148019147e00f42b18019138a02e407d857b0ec213a481a88ed0baa175c18188a904de40d447685d50bae0e2c18185c71e6a214c0988249106a1e5c3c9894d070e02f408a85610aaa2d5c32781270f6a0d62098c793041e429c3da90bc81f700f42b18019138a02e44768761000a17542eb903513b60c0c16d88a90b8e0cb43cc86231a261e44044826f01f617bc274894c81f71f24893871f016613b436d83b10556168a05cc8ed239a28442eb85d5206a19dc01787970bae40d42ea82db101208241ab879301921ed4046402fa03a4dd2014c0110ec2006401e8563139a28f45298625117a320c017857b01f61e5c098802911be0f9400a8089027a30542378561017202f41ac8bd107be106c63883d901660aac27685a3076104f631288bd19061e5c46f8501114a3e1487e86ee8053320c31288bd1ae200a2098c011147a03ec3cb8f851906189445e89e302fe0f94045883f10be4b1c03383bf162a)))) (q (q (q (ReplayFast.packedGroup 6 0x18cc065839281230cb41cf83e1217a40641638205057206242c487bd077501460fd85c903f6096432280fb01da051c05180511b1217141ae830710a20242028c1fb01f603b40a382ef0b8a0c0a020c02301da03ec093839f040608040f680d318a610a421386ed07ee17ac28e861d1022220c028804103cd02d61cf8bcf028e1a5417786f10cb1028e2f381cd1702031201ec03d001e100401180a311a20c4c4e289851392273c4cf8c53046209042f885ef0f261e540e88776814700f4007827301461004011820301ce1c846298af70d7a0cb42f885ef084e354c29b853903c60c0a051c401004628e447a89b1132e0cb432680a304e6080a051c241070e041c08592770afa109c3bb85090f9e040c6e380ba812308545d88564807b09cc12c800f0802008c101803d1e5227144c289c917f21f2457b8429084e17bc284851d101a220c0d683f700a2079c30e8041870204da01ec0230406096435e85d7007a14e485c81230e422bdc0f1842701c100f601185d70d7a28e456186ed065a35c429b82bd07d61edc1638926801f02440208147024e03b4043839d065a090493b8387035e037c0fd800f0172155c56a803c801f0104093832d004602441ce80ed01be07ec6148001010e03ec00a80cb04820e1c93b81af028e04942bd811d0772028c16683df1b120d6405a800f1f8104760fd81af024e0004322802301f6049403d8eaf0b92171420e81470de20c0c21e85130f79037e093839d0002021c01180ed01f600540658633065a09041c39277035e051c10182010dda44dc6c48c310a6e18ac2c480b5163605d475a4041824a02441398040814718cc1e284311afa0d543f291151ec2075408c80a3039238ec20a854b16fe14340b1856b00ed01060118203004601044688f29138a27244cf87c915ee17c42f784270a6e3ecc0f185d7060501061cd80df01ce1c845fc804081cf26b419691371aa619346b890b9023901063908af70f9217c42f785d70a72078c35e80410c05037e0118a3911ea065c4d8409f80460672048c0130002037c0fd831301ce03b4048809f03f604cc2cf80f5a37e03d2048c1fb012201ec02a8001028e07ec12c859f065a191476785c51f7e03d406881db06b22c6c1f084c681eb377c7df40e784e6037e12c80df01a6031206fc0230406096406f8f29138a27243e48af7035a26ea070c3031002039a06fc12501be092c0118203024a037c07086bd01ea28e44a98a1513e62114807843681c31af409280f50ba2038413a40f58bae14e485c80f5024744dc6b8811d8baa253207ac72115ee078c1a940e18026008c35e8a390dda0cb46b88ac30a121ccc1f58da31f7d037e011820301c2037c0c580ed15ee03ea070c023138a272476a89b881bf308c01182030026001435e89db13be1c8457b8d5303c614e41a940918122036609980ec81a703b401180fb040607ac0f683f70021008e0098022818f175c0bf85108047031c03c8022818f09cc01140a186aa44aa048c0050d51016e127901e8093062c3e540358cba2efa011c049006a008c02ac5c30229008e02480c9006a179410c80230d3e18c458a87c90e3e016c02a80b91b263ec202ac055010e03144a4869f0c622e6c53785ff177612a416980771c9e2ecc2428f8d023e167c0eb80f50086053202dc41b12921a7c31883270976062c825805b01c60ebc09c405b929218c425d869f154e10641e6403580920864011803500b6024400a405b8142005201ac0490192008c10c803503020244063807a806b08644a4869f0c620c9c25d803500b602e45c9864b00f5016e5cd88c30b46059400b40498432008c02d8091235a016c10c8023012201242e380c7818e10bc3258714818f1a7c27a8bbe80930864011805b0122012462c40918ace2474778405b8046024410c85c70142092c02d40a18e6a1bcc06c825d1de102461938219004618c44a484bb0432252434f86310b8e00d402d816b0b7e192c299847f018d016e02489c6806b1a7c318873502cd008e011804700460784011803500b608640488183024e03b404380150c661bcc2e18089065a49dc20d80a10e3e0d443e44091804600d42e8805b937a045446e8a01032e269201ac02303c2008c02d803504ea2c2c2e880ed017206840488b610cee0df440e405b806a008c02d82748143022455a86d50da6038425682ab09d60ff40af405b8432174400a86330de6170c04483510f921c7c06986d4806f02241d884ed09d634d42dd4035806a037c4e340358046086437986330d5a4c445704023804608640e28035030209a40e3805b071e00dc00d405b84d2006c02b813c806f1bcc31987c9006e1f3201ac211023a006a011c03500b6008c51f8a1b136e24042ba89f8804700d40c0805b043202cc01189c7146e1bb44d783cf1ae222b40508a128047048c01140b391aa276c4ea89a10aea274202dc0350302016c4e789b90412271a02dc03500b648dc52380570191016e01a818100b6060c104801480b707e4104805b079e1b742eb8a370f6e1bb41f585d51ae22b0c487405b843207e41048761146e1bb46b88ac300b6171c059405b9a6a13cc02d83eb03fe1f3c84589ae816728dc3768ac31ae2147419682190af6158c3ce86230c6a18dc3cc80b3103e11d42c64209805e0864091c5e50de618cc58a87c9006f) (ReplayFast.packedGroup 6 0x6600089db0dda01044c389d100322bdc3e587cd13be1cb42f881450a122684430802d809609047b840198082261c46a89db0032277c2a18c53035a00b474585f1012100b6390803c803300044ed86ed0ec205144d0804b003208fc120826a8013002401680ed00f6032404680b90c4a0cd42bf8798805b0024a038013001200d451f890114362794312833516de37145058799136e0a7c2ad85570ab2035c12288090aca212c42e8c81158a2d0c36e80830dd2293401682db07be06142404035801200d40268051a39a31a2026cfcb15f2031a011c00109ca167419d83728013008c2bd8008807702a412280668047008c8f18023007628fc50582031202279431287610bae175419a829f00c60b6c05e8799116204a4362403b8046470c011862515f20a7c0638194804715ec004803b0b8e2e140268023147e0d144db8e090c4a0cd42ea85d7122a30c454683030a361ef2011cb85004628ac97789aa80473f2c0118c690baa175c0bf833517fa17bc487404d970a276c4f289a113b224546b886ed06fd00260a380ed00f60324046818b0c4a0cd45618b150f962d240bf8067077e022c1f280090d72217c41f855500723d4c329403b806a171c2bd803b004b2e146898025145900ee0008013170a0e8c12c8563007628fc10183450c4a0cd42ea85d7053e1e641c5830706ba0b6c79a884f10be084c56286530dba1554016882707be02fc240403b970a01345158c430dda05fc19a8067077e108429b82451f0220f442d803a809b00047e5804d07be0fa4250879d0656014463485d502fe17bc5fe894c80a33f2c46f8510809b3f2c3db84ff0dbe175c063835d18d222bc2f7833517fa1cbc5314041973a000201ac9db11aa27944ec8625053e22f46b8837e805b00041d184a1064e1e746ff8ebd0d1613b48fa827b22c500a62d18600804b28dc523829f018d008e7e580c680270d2c000c013000100161fd87fe800300040278001027a021400081c7006a087c5fc8001000a008c014802d038e00d400d83150c621c7c028804104ae04f42e38025009a1bfc0588c7080a30ff48258a7d1f9e127c4a04035800200a40168005062a04f400d85c701c100160008023005200b40e381c5006a087c5fc8001038a008c014802d006a04f40e3800504d21a8c38f892f03fa2054825804104ae0136497813d0b8e15cc79d802519263f3a020c001038a008c09e81c7000a09a4497813d0b8e00947e781d70c1500d609e800504d2171c35180e1037a00d2016c001005a0c54014813d010a008c000817515a2006a016c00100460a440ad82610a8609640e387210f920fdc3e5401992062952000c02300a2049c07d8013065a00b40fd8001017217842ab8dcb190a236406281eb17023e4425780590bd9000601681fb0002004c00c864500a2049c196802301f6051c020811f0b86028c06281eb0b920164026808702da012c2e2809f8e8a21e443f85091b5a018a026c32d03f6170c0628059014615ec3e281470cea09643508355009a178c28e8ae9110611c404f812b025e0adc58d81dd0491027e2f1832d00b2171428189450585013619680c500b207ec2e485c5009a2e0202ccd731bd90136062814700b2143c0d3804c80b3191428e853710fa0c0c3a282c302561c7c74a82b6808300b40fd8051024e00040098019004603ec02a80c503f6051c2cf805905c21a8421980870082177c026cd8f00290106092832d0b8a2e042e488431f7e10f40688af4805b0004009801900a2008c07d8127028e080c01680b9034242e43e4871f018a2e047e68f9102ae04940878c0d01c6156c351817b010d00b6011820300a2049c19680010026006407d86750af600b408f90b9226e35c428e85091106218406281eb105211c404380410e3e45cc11b82b7070604ac0d68b80805b15ec01182030002004c00c805101f6049c33a8125018a07ac85c91371ae21474408888308e201346b890b9226e14dc04f8115005a42e40a386af0b9e082c096409f8b3e036c07a807a80a309cc00980510046080c04f88d1139239442eb867713762e0448182650dce1edc1608bf2813f0144000809f0046009c1018675016a008c4cb8953142a0cb45fe900b1a7604ec3e4409f8046080c09280bb0046080c58e80b50046000400c8005013e277c0ac8a4103fa3782028c01300a2008c10180d3133e008c4e488d1137644dc6b88d570121034e06980230406009c05a80de81c336ac276865c81bf01440118001282208cc52040d380a2008c101812501772c7405a80231362175c196864d1ae22ff42ea860280a3004c12c80010046080c00c805111a227246b890b9226e14244308717137226ec2a180410e3e271ca22822680a3008c1018b1d00a202d689b900b0a7202462eb826480a3000400c80050d46008c4ef8a41088e089a024c20100920322020c2c303721da201ec6e706521d92007c5fd084a1f32000c023001e00f40a3812701da047c07d839f000219141968041010e090415b80150216041c02880c903f6170c08a80b500f63abc04840b580461412048c32d028e0e7c12082b70216041c02880c903f6171405a405198a61bb40818776808300f4093832d004603b407d800f023e0e7c000814704b201040fd8c85185202e4028809100f610c405d82c30a86031205dc0151b1a)) (q (ReplayFast.packedGroup 6 0x11405b402784e602ac01a82030b8e009c36e87b7032a06741f38ff318fe298c03383bf08420cd428981b10a3a0ba4574883d10b606ac1b68038804f02ac01a85c7040600f40018071032a06747f98c7f077e061c28981b100c21424013871680e300d48d680ab006a080c001803d0c621ed404b406180020e9421d8141040618c404b83df00c201c40eb82f680c3000416f83a50876018c03a806109ca0bdc0ea82a8812f06545318421066a1c7c78b4049800215dc2b98667093a24da01dc1770e8e1b5402481f31ff642da01ac5c7000202ac01e800308fa158c0fd820301ae1edc1ef8191007600d433186650aee09ec07c8fcf1c2e175430d809707ce0b044ef8bf313a1025e0138096806b000401d80ab007a000c23e80d70f6e06441ef81fb0406158c01a822305122ecc13d80f90a16009c4af814b01a6385a01ac00101b6142c24e86690069036e000847d0aee0d0c27a8092817f00047e780f90aee127429f403b800202ac01e800308fa035c3db819107be07ec1018563018e02fc01d822304420a2413d849f01f2009c70b807701a7175430d82b5012f0c1c41880968077000401d857701a60d0a06bc00103f6080c36e80c7017e035c010822304423af45608e170bd6284c06d89dc81af1b740fd82030076385c2f58a130aee034e00080930efe138432e40bf800211f4318866d0cd616ac60b822b0446127c75e80930a4e43d40678573017e095a063c0010176031c069940b0075034e000877f0aed031e00086310cd60f8c22e816e8167032c34f8631018d02ae0598003007a02ac0c340cb80021a7c318843b016e08a412f8d430e29031e3f8843f0996094a059c001000600f44a490cf0d3e02cc03b80f9051211f43188577093a46346f140bf8b1e378a055c69f0166159c2b486d0807b09cc01e4097802627c44ca8781135d01b6000809500d900f601e8083015627740a98203012e01a2056c08314820e444f840ab8ec200f44ee8a4700d3000c33a80be807b171c01e4049800218e497d86d50a7e07cc23d403d83f602ac06380690002032c0fd80ab007a1b743db83df018e02b402440cb800207ec055803d018e000c04a8068807b031c0fd80ab007a01a65888203032a2e4c034403d8026000c0fd80ab0196034c38f9409176e1b7c6de803d0f6e13dc0c8937d14c6080a065c0010196000a063c0010156000c31c80d7018e000404a80fe81af000400180ab0c720e9c0008003015618e406680d70f59037e775800081af07ec19b8459094d033600080cb8746006631c80bb219e00641e040c798ba00cc3d640ab83f6000c06580d701be033436e8817018e05f458887b701c2279451a8a0b13f226dc4ce8a1b07ce176452d804b182206a405540e18ec2000c33a80bf02850336065800301be1cd431c80cc81bf032c00180d70c720c8c00186d70329035e000873501a2034c40b80f91d8216e2069c0010c7202ec36a84ad272e3af492280f90546024a068c0010e6a18e404a84e28197013400140c79d82000205fc33501dd02f600087350c721a9c46184191dc22a9c88e8ebd023614ac106404d80021cd431c8dff0a7e11ec55384ed0d4e07cc55940498406501401380bd0f6e06440268987266227542ea8c0d0f260122026c027009a419403440bd97b61b7c9fc40bb8c7201d40e040b3800218c4a1c40699436283c4638fcb02fe17542eb842117fa0c0c2d2404d933a2e4c4c6400380d2000c059804d00f6047c0fd8055017a005400080cb017502f607680fb028e07ec04686250202157c2ae80c503d6165423985850b92073440286e317b2340205dc0a909a605d42d58ebc813f027c26b40b3809a000c0fd805500020134076800303f62e740994069800601f400a804d84e6000a024c01313b20a7c1f7400980021bcc31984ad0f59000e0018049000601ec004800101da051404392ef0191000e02680030405013600189e50012078400081450ec228fc4db8241066a240493b841d083e01a40268a1b0222161c6e2404d947e26dc1208041133a27e408b84a300960afc71387ce80330004276849a80070134001844b0031013600c8ead009900ee000849f093a199c01a402b80021c5460b85ab0f3618dc687895b0aee198456040038af6006401d80bb005602f471f85f7066a298c5fe83bf01663d74284851d0006041c2a885e9080a1d3205ec001017600ec00481450b96280478c9308817700ec0268e3f0ba205c205ac4ed0f59018603a86331f9e13946ea404d80321d840268001001200640a28c430bae0182059c4210779024631984e52646168c1d940638002433c03b822b0002099c1bb404d98d205fc026406182fe1bb429b883d10b64bbc031403b8b8e010400c803b004e264c4f7806114723f4c7f990b904fe1c12030c019007605fc3b08c69009b17bc19a86b514c500ee00480410ac615ec00c8645004e0244058803b009a228c03040b1826a02a600083a3045237c407c8fcf07a102460008041004e158c2bd86450ec2051401d804d00c3004c62185d702fe1bb429b8509107a20bc426885b1b422184031804b1ee2039411d809100c2187c6c340918026085c7ed4063a0de3dcc19a842100ce0f0c7c080ea809b4bbc4d140198012006400089db2662314c4ef8145016500660ca8019001100d675e80932489) (ReplayFast.packedGroup 6 0x2d4416e4019872e26c2008c203039e06cc2f585d10021005e00780031c66003c00180390006003c004804104060f4c0bf93fd0bae3fcc7e9880704c9003e000800900060e340a08017003218c423e86a30876325c1148abb001e00d4032850b08f201dc867856f0642440c230401984b2008401980590086005c001838d0b8e0062019c00900b2080c0ca8b1118fe254c1e5836b239d006600080950031008600b8259000600cc01580430b8e0084024c001012a0332021c009040606340a980ac806700241018259024a01040ca80330316045406281e901f607ac0bf8b491fe6077c26c40338002002400b80410b8e46b401980bb0dba357c0224033894e00cc06f40178006005c01580210012080c00180170086096405480b1021a277a021c39903dd00f60f680ec804b17942e38010802f00241018017240201442108024802f00040048203002e490c01e80651f9d00f60008009002e0ea410180430b8e490c71f85df0452000c1c6848d0ce2492401e80910d0a0ec490a926e808703b40c581ec807b002410186d32485005e2bd8009024a080c10784210f9a17bc2f8804103662e140d287cb031e3a22004c00900060f4c00b823d072e4faa004c00900060e3402483270d4e005c02c803d00a6095c14a80430043174401040438002196c000819306d215ca01ec00900060e3400b803d059e061c00083270d4e375c40b80f303ae300c0a78447178900f600080170012032c02c83270d4e0254068803d0f16010c58340598192062c0d087cc8087010c000808300b212641a1405980023af46af91dc808700040ea80f7219e113465e81bf033d00f600080f7007a11342a481d70fb2300a01ec0010a0e0d0a00bc0010006005c01c8e3300120e340e9823d07a600f463f85c70bbe46b405a83b2807b00040018b9d1c6500e61cb8086802f000c01c802b00120e3402483270d4e014c8ca805b052a00f40fa80210086005c02c811b01ba3382021c4c50086164a02cc3850087172c2d1403d8002010c01e8365177a070c0db8b5a80870004353803d0f363af41b28b9b0986005c2cd84fd03762d6a01ec001012a0c9c3538193007a1a3c3ce403d800200f4553878b0126488c2bb403d8e7e151c3c540398012010400086a700060e34024804301960c9c01c803d0f363af446184c3002e166c10385208087046402193c5160e37da01ec003071a012401e81150b8602f400a404980020934830403d8002032c19386a70072000c1c6803d160e005c55391e5088e093c07481d906e2089422082b3215500f601e84c308ce166a01ec00101d2033c2e3852a80730004353809b0e7e13145cd809d15462a9c5948bb50f361e2c9e280e9019e13e40ae8178804f021c1d0811e8013000c004802700570e6408f402780020024064807b01da000c0c58397010e051404681250192051c37687cd034217ac2f88041031e0452010c399131500262e380210072009c0018e33047a0f4c531871f071a00ac00491ac8057000407b800100920554206802a804f000c11e80271c6500e60008021028a00e401389f9170a28fc4f28a1b146a12cc2eb83350c4a1a043cc829f21e2091453a40398006019c1cc8986804f01440928b85004a175c621817f0baa180c19a889c804b000c99889d513a21f341bd8d3e8043000c012823d0b8e00940018e330082009c0108c7f0bbe4b2400080031c660e3437986330122018c867914b044601648fa4021804a000c7198b85071a010401381e118fe177c8d680390e3e008201cd409007a1f2a010c0010072018401084c90766164c2cd84e5023204fc86792ed06ee1b740ff85d10a3d009600080270006051403380250b9601040e581e080cf468c1cc817f0bae264c46489910dda200a012c025235a00940f0802718fe177c0308001004200e41d984c909ca164c2cd90cf027e456a030c3b300b313b420a80c2807313e434c4025800205140138003071a01048d18053004a00e46ff9315007500f62f784c08077000475e84ed0f360c9c70e808f0da6248465082fd0dee066c3be8292807300040c9806f0c01009e0018399130e01040ca400f80021a8c05b4003804e01ec001800f007a018405c803900ce000419a863108fa005406280fb03f6155c3e2867500761b740f58fb111b22f4c02c84af10750186007802700c2019e039811480c3009c033808700c2003c01e807b066a158c06280fb0c8a07ec0a3804103d6047c02c85c90096028c2e2809e80cf00040138003001e00f40fd843b192e142c2428067022a154463b856c80cf11f400040618006009c007803d0c621a7c5cd80b3034e2ee4050403d801e009c03d8335007200f40fd80c50172155c07d80af03d632142f08f9111b212bc02c85ed170100f600080270072000c01e81491e8a017e5438014807b000c013800f00f60cd400a80010226460c5434039804e01e4007c02700f6000c064803d01f6017c0c5800f162a0322007c0c900c202e48568ff3001e019c1df83e5011620fc42f803880c3000431880c901aa260202fc027007a03ec064807b028e000c0468ff303160cd463f8a6300ce0efc46f8b490e3e0f94045851d107e215c42f8039091616cc3af81e5078500e619a803903ca0a6415d805f1efd00f601380c90ec201a403d403580023f3c20686310d46))) (q (q (ReplayFast.packedGroup 5 0x254000806d0c7605cc31f400f8022003c0098003001200bc0158063086203f4002c0051afa01d2009c0170006003c017802b086235f4002822f0121003e0078011945a2e14689808300060ee43db829f21fa0644009400f801e004401282028023003c02b80550021015e00b8003006f00bc015809501224e5c049400f801e015c01b80090b96262c505906913f500de00180890012015c00b802b006e00c42ef841b0f9a26dc51f899d1436090403f400f80ae171c001802f1bf200ac0048089001e00dc03b812080af015c0014017802e092c0014055800600fe02e801d885a0aac0344017807e008400e8d13000600bc00b403f80aa000a00fc02f0f3a07ec015802100e2029401f8063011e190c17c801e80ab01c4032807900a9005e00b8a2c803b09cc00e405580aa01d200ec5c700390146001805100e2019403c8074803b020c36e8003012e00bc015802100e2016402a8075011e022c1ee9109003a126470d4097800600bc0988058812b00bc3ce40938c820bea000c5bd000102461ba8000811f1284000408b89aa000203dc53f000101e60fb800080ef29c40004075880e0002039cb2f000101c6165800080df0a84000406da5f60002034c8c10001019e144800080cb0584000406396320002030cf450001016e75e800080b3064c0004055a5b20002009c01307dd014618c8000808b4a4c0004043a19e000201fce35000100f66ff8000807332ec000403596b60002019c0f9000100c65328000805f0cfc000402b87f20002010c3a3000100666558000801f000404482ad18e2190477686f708150026000800900060fe419f8aa5074a508c1b8807506de029c3ce400980020024001801925260152004c00100060024007802100324a4c08a808d074a0fe419f814124720054003c05d000d008600083a507f207ec58c843111824e5c040837708be03cc0ea816880330004004800f00064a4c2e8801300060ee446e89a513fe279c5028d570dbe17542eb83ef0f6d003e0008003252609d403980190012023400a80010192000c94980c501f6051c12c83a507f20494103860f001e00f200cc00100064a4c125400f80020fe402280c0801300040019293007e00240468115040e0054001802f000d00260008003007e4a4c8d685c70002000c1fc808914ca394c20d87cd0bbe00da001c0090006003c01c4009803200240fd800f00a9006601080010012006403681fb00060e3407b8041001e03ec05c80c50062178408285a880330064010c003001e00aa00cc00903f601042e380d8802f00043db91610ca1003e1398009802e003c004800307a6006401c823d18fe) (ReplayFast.packedGroup 4 0xbc02c81310035001e003800b8006011a003c00304b609a40e3815b000e0abc07881a3001301040044007800609a40e3800700132e4c10f40078006006c02080530042001c02d803d09da00ec3b8873b0a4200a41d88043036a06fc01a4007800600840a880590dee008a002c13d0007000c13980068007001400180190029001e00380050006002401c8e32800f001c0018005005e05ba003c0070016291a003c005000e002c956841b00060024015803900d200c404081412561001e005876113e2001c5238a370006001401c86ed158635c42848861005a26ba005c0050032000a003c00913290016007800b000e0024001806301fa10c4015802f000a0052003c00f002a003c00581150006007404685c3000d002e00780110006002c2188069001e0034015802f00264e5c04880148027000c004811f003e321405c400b801e003400580c904023262006c00f00160034008c003005e017a006c0ed03f6000c0158009028207b420d80690062359c232846300420202005c00f002a000c0178a87001e014404380ed000609040048027002201f40648761011a047c0a383b915862d9c2be806b20d21474284888310c23dc402585e5162a003425c875f001500460018097006d003e00891ad001e01cc0014011801e000c2e38001805e)) (q (ReplayFast.packedGroup 3 0xc084821e802300240058061150d002e007800900e6002c0248009801209cc0024009801e000c00d80090006056c0e38011188e087a008c0090006056c0e38721007e000c53182688013001c0018290800f000c00280850006026400180050332000c00882af04d2071c00481a3072a3ab40039065043d001e0018007009a006a004c00900fa0032004c003008a09a400481c68023000c00380d10035001e0018099001e000c00d80110032001a008c0030036002c00386f30c6600f403d849d09da01bc6ea400f8b8e0012003c0050b8e000c002800701090036001801a800f000c003800d006e006a006c003000e) (q (ReplayFast.packedGroup 1 0x171c0028003010a00240008639018e1bf47e780430066019c05f40018006013c00780090006001400385d1000207c2003c0070006002c0a481c70022) (ReplayFast.packedGroup 0 0x340048073000a))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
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
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1503 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1504 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1507 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h27 h44 h46 h48 h52 h53 h58 h59 h61 h64 h91 h96 h100 h105 h112 h122 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u32 := (R u96 Z1587 96)
  have u110 := (R u46 Z2329 46)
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
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3319,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z847,Z4117,Z847,Z847⟩,Z1512,Z2419⟩,⟨⟨(R u7 Z293 7),Z3642,(R u7 Z293 7),(R u7 Z293 7)⟩,Z990,(R u65 Z1682 65),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z472,Z3937,Z472,Z472⟩,(R u71 Z1153 71),(R u70 Z1935 70),Z2787⟩,⟨⟨(R u6 Z638 6),Z4014,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u27 Z1339 27),Z2185,Z2900⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3382,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z878,(R Z4135 u53 53),Z878,Z878⟩,(R u27 Z1547 27),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z315,Z3811,Z315,Z315⟩,Z1035,(R Z1741 u100 100),Z2675⟩,⟨⟨(R Z525 u91 91),Z3958,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u96 Z1200 96),(R u71 Z1991 71),Z2811⟩,⟨⟨Z686,Z4034,Z686,Z686⟩,Z1395,Z2259,Z3095⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3469,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z907 27),(R Z4158 u53 53),(R u27 Z907 27),(R u27 Z907 27)⟩,(R u96 Z1617 96),(R u121 Z2532 121)⟩,⟨⟨(R Z391 u137 137),Z3899,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u6 Z1071 6),Z1784,Z2729⟩,⟨⟨Z560,Z3976,Z560,Z560⟩,(R u121 Z1251 121),(R u48 Z2025 48),Z2839⟩,⟨⟨(R u71 Z727 71),Z4054,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1453 u61 61) u157 157),(R (R Z2328 u105 105) u125 125),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3545,(R u6 Z263 6),(R u6 Z263 6)⟩,Z963,(R u96 Z1635 96),Z2577⟩,⟨⟨Z442,Z3919,Z442,Z442⟩,Z1110,Z1883,Z2765⟩,⟨⟨(R Z602 u5 5),Z3996,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1297,Z2086,Z2859⟩,⟨⟨(R u1 Z800 1),Z4087,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1486,(R u48 Z2383 48),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3323,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z854,Z4121,Z854,Z854⟩,Z1517,Z2424⟩,⟨⟨(R u7 Z297 7),Z3697,(R u7 Z297 7),(R u7 Z297 7)⟩,Z996,Z1696,Z2626⟩,⟨⟨Z478,Z3942,Z478,Z478⟩,Z1163,(R u70 Z1947 70),Z2792⟩,⟨⟨(R u6 Z647 6),(R Z4020 u100 100),(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),(R (R (R Z2195 u44 44) u59 59) u171 171),Z2907⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3388,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z886,Z4139,Z886,Z886⟩,(R u27 Z1553 27),(R u57 Z2497 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3820,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1043,Z1746,Z2682⟩,⟨⟨Z529,Z3962,Z529,Z529⟩,Z1212,(R u71 Z1999 71),Z2815⟩,⟨⟨(R u7 Z695 7),Z4039,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1415,(R (R Z2274 u100 100) u112 112),(R (R Z3099 u122 122) u123 123)⟩⟩,⟨⟨⟨Z141,Z3473,Z141,Z141⟩,⟨Z921,Z4162,Z921,Z921⟩,(R u96 Z1622 96),Z2548⟩,⟨⟨(R u65 Z405 65),Z3903,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u6 Z1077 6),(R Z1795 u100 100),Z2736⟩,⟨⟨Z569,Z3980,Z569,Z569⟩,(R Z1263 u91 91),(R (R Z2059 u100 100) u112 112),Z2844⟩,⟨⟨Z735,Z4059,Z735,Z735⟩,Z1460,(R u48 (R u46 Z2333 46) 48),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3551,(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R Z975 u52 52) u148 148),(R u96 Z1639 96),Z2586⟩,⟨⟨Z450,Z3925,Z450,Z450⟩,(R u7 Z1124 7),Z1890,Z2770⟩,⟨⟨Z613,Z4002,Z613,Z613⟩,Z1303,Z2126,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z814 u145 145),(R Z4103 u100 100),(R Z814 u145 145),(R Z814 u145 145)⟩,Z1491,(R u48 Z2387 48),Z3292⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3353,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z863,Z4126,Z863,Z863⟩,(R u96 Z1522 96),(R Z2430 u112 112)⟩,⟨⟨(R u71 Z303 71),Z3742,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1001,Z1707,Z2639⟩,⟨⟨(R u27 Z490 27),Z3946,(R u27 Z490 27),(R u27 Z490 27)⟩,(R Z1187 u32 32),(R u7 Z1965 7),Z2797⟩,⟨⟨(R u46 (R u6 Z653 6) 46),Z4025,(R u46 (R u6 Z653 6) 46),(R u46 (R u6 Z653 6) 46)⟩,(R u27 Z1378 27),Z2214,Z2911⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3415,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z895,Z4150,Z895,Z895⟩,(R u96 Z1564 96),(R u121 Z2516 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3825,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1053 u69 69),Z1752,Z2691⟩,⟨⟨Z544,Z3968,Z544,Z544⟩,(R u57 Z1225 57),(R u71 Z2004 71),(R Z2830 u53 53)⟩,⟨⟨(R u7 Z704 7),Z4044,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u96 Z1419 96),(R u46 Z2283 46),(R Z3104 u122 122)⟩⟩,⟨⟨⟨Z164,Z3495,Z164,Z164⟩,⟨Z937,Z4166,Z937,Z937⟩,(R u96 Z1626 96),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z421,Z3907,Z421,Z421⟩,(R u70 Z1093 70),(R (R (R Z1820 u44 44) u52 52) u164 164),Z2745⟩,⟨⟨Z577,Z3984,Z577,Z577⟩,Z1280,(R u57 Z2070 57),Z2849⟩,⟨⟨(R Z760 u32 32),(R Z4078 u100 100),(R Z760 u32 32),(R Z760 u32 32)⟩,Z1468,(R u48 (R u46 Z2341 46) 48),(R (R (R Z3237 u59 59) u61 61) u191 191)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3603,(R u70 Z277 70),(R u70 Z277 70)⟩,Z979,(R u1 Z1650 1),(R Z2592 u122 122)⟩,⟨⟨Z457,(R Z3929 u53 53),Z457,Z457⟩,(R u7 Z1130 7),(R Z1901 u69 69),(R Z2778 u53 53)⟩,⟨⟨Z622,(R Z4006 u53 53),Z622,Z622⟩,(R Z1318 u122 122),(R (R (R Z2164 u105 105) u110 110) u122 122),Z2889⟩,⟨⟨(R u65 Z828 65),(R (R Z4108 u53 53) u100 100),(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1503 u32 32),(R u48 Z2392 48),(R u96 Z3299 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3375,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z872,Z4130,Z872,Z872⟩,Z1532,(R u48 (R u46 Z2437 46) 48)⟩,⟨⟨(R u71 Z311 71),Z3756,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1027 u5 5) u53 53),Z1724,(R Z2644 u123 123)⟩,⟨⟨Z507,Z3952,Z507,Z507⟩,Z1193,(R u7 Z1976 7),Z2803⟩,⟨⟨(R u70 Z670 70),Z4029,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u27 Z1385 27),(R Z2221 u123 123),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3427,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u27 Z900 27),Z4154,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1576,(R u121 Z2525 121)⟩,⟨⟨(R u1 Z377 1),Z3895,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u6 Z1063 6),Z1768,(R Z2697 u100 100)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3972,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u57 (R u27 Z1232 27) 57),Z2017,Z2835⟩,⟨⟨(R u71 Z720 71),Z4049,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1428,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3199⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3517,(R u6 Z256 6),(R u6 Z256 6)⟩,Z951,(R u96 Z1631 96),Z2570⟩,⟨⟨Z433,(R Z3915 u100 100),Z433,Z433⟩,(R u70 Z1100 70),(R (R (R Z1825 u44 44) u52 52) u164 164),(R Z2751 u125 125)⟩,⟨⟨Z590,(R Z3992 u100 100),Z590,Z590⟩,(R (R Z1292 u58 58) u154 154),(R u57 Z2078 57),Z2855⟩,⟨⟨(R Z787 u112 112),Z4083,(R Z787 u112 112),(R Z787 u112 112)⟩,(R Z1478 u125 125),(R u46 Z2346 46),Z3257⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3632,(R u7 Z285 7),(R u7 Z285 7)⟩,Z986,(R u65 Z1670 65),Z2610⟩,⟨⟨Z466,Z3933,Z466,Z466⟩,(R u71 Z1146 71),(R u6 Z1921 6),Z2783⟩,⟨⟨(R Z630 u69 69),Z4010,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u27 Z1327 27),(R (R Z2169 u110 110) u122 122),Z2893⟩,⟨⟨(R u65 Z835 65),(R Z4112 u100 100),(R u65 Z835 65),(R u65 Z835 65)⟩,(R u96 Z1508 96),Z2398,(R u96 Z3308 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3320,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z849,(R Z4118 u53 53),Z849,Z849⟩,Z1513,Z2420⟩,⟨⟨(R u7 Z294 7),Z3645,(R u7 Z294 7),(R u7 Z294 7)⟩,Z992,(R Z1687 u105 105),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z473,Z3938,Z473,Z473⟩,(R u71 Z1155 71),(R u70 Z1938 70),Z2788⟩,⟨⟨(R u6 Z641 6),Z4015,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),(R (R (R Z2191 u44 44) u59 59) u171 171),Z2902⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3384,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z880,Z4136,Z880,Z880⟩,Z1549,Z2488⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3816,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1037,(R Z1742 u100 100),Z2677⟩,⟨⟨(R Z526 u91 91),Z3959,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1202,(R u71 Z1993 71),Z2812⟩,⟨⟨(R u7 Z688 7),(R Z4036 u100 100),(R u7 Z688 7),(R u7 Z688 7)⟩,(R u96 Z1412 96),Z2265,Z3096⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3470,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z911,(R Z4159 u53 53),Z911,Z911⟩,(R u96 Z1618 96),Z2537⟩,⟨⟨(R u65 Z396 65),Z3900,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u6 Z1073 6),Z1786,Z2730⟩,⟨⟨Z563,Z3977,Z563,Z563⟩,(R u121 Z1252 121),(R u48 Z2028 48),Z2840⟩,⟨⟨(R u71 Z729 71),Z4056,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1454 u61 61) u157 157),(R u48 (R u46 Z2330 46) 48),(R (R Z3210 u110 110) u122 122)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3546,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R Z972 u148 148),(R u96 Z1636 96),Z2579⟩,⟨⟨Z443,Z3920,Z443,Z443⟩,(R u7 Z1116 7),Z1884,Z2766⟩,⟨⟨Z609,Z3997,Z609,Z609⟩,Z1298,Z2117,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u1 Z802 1),Z4088,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1487,(R u48 Z2384 48),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3328,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z856,Z4122,Z856,Z856⟩,(R u96 Z1518 96),Z2425⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3699,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z998,Z1699,Z2627⟩,⟨⟨(R u27 Z480 27),Z3943,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1170,(R u70 Z1950 70),Z2793⟩,⟨⟨(R u46 (R u6 Z648 6) 46),Z4021,(R u46 (R u6 Z648 6) 46),(R u46 (R u6 Z648 6) 46)⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),Z2201,Z2908⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3390,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z889,Z4147,Z889,Z889⟩,(R Z1558 u32 32),(R u57 Z2502 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3821,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1045,Z1748,Z2684⟩,⟨⟨Z532,Z3965,Z532,Z532⟩,Z1216,(R u71 Z2000 71),Z2823⟩,⟨⟨(R u7 Z697 7),Z4041,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1416,(R (R Z2275 u100 100) u112 112),(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨Z161,Z3488,Z161,Z161⟩,⟨Z925,Z4163,Z925,Z925⟩,(R u96 Z1623 96),Z2551⟩,⟨⟨(R u65 Z408 65),Z3904,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u70 Z1086 70),(R Z1797 u100 100),Z2738⟩,⟨⟨Z574,Z3981,Z574,Z574⟩,Z1269,(R (R Z2062 u100 100) u112 112),Z2845⟩,⟨⟨Z739,Z4060,Z739,Z739⟩,Z1462,(R u46 Z2335 46),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3598,(R u70 Z274 70),(R u70 Z274 70)⟩,(R (R Z976 u52 52) u148 148),Z1640,(R Z2588 u122 122)⟩,⟨⟨Z451,Z3926,Z451,Z451⟩,(R u7 Z1126 7),Z1892,Z2771⟩,⟨⟨Z616,Z4003,Z616,Z616⟩,Z1312,(R u46 Z2135 46),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u65 Z821 65),(R Z4104 u100 100),(R u65 Z821 65),(R u65 Z821 65)⟩,Z1499,(R u48 Z2388 48),(R u96 Z3294 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3357,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z866,(R Z4127 u53 53),Z866,Z866⟩,(R u96 Z1523 96),(R Z2431 u112 112)⟩,⟨⟨(R u71 Z308 71),Z3743,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1002,Z1710,(R Z2641 u123 123)⟩,⟨⟨(R u27 Z493 27),Z3947,(R u27 Z493 27),(R u27 Z493 27)⟩,(R Z1189 u32 32),(R u7 Z1967 7),Z2800⟩,⟨⟨(R u70 Z661 70),Z4026,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u27 Z1379 27),(R (R Z2217 u105 105) u123 123),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3417,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z896,Z4151,Z896,Z896⟩,(R u96 Z1569 96),(R u121 Z2519 121)⟩,⟨⟨Z368,Z3854,Z368,Z368⟩,(R Z1055 u69 69),Z1754,(R Z2694 u100 100)⟩,⟨⟨(R (R Z550 u44 44) u140 140),(R Z3969 u53 53),(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u57 Z1226 57),Z2005,(R Z2832 u53 53)⟩,⟨⟨(R u7 Z706 7),Z4045,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1420 96),Z2289,Z3158⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3500,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z945 u91 91),Z4167,(R Z945 u91 91),(R Z945 u91 91)⟩,(R u96 Z1627 96),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z424,Z3908,Z424,Z424⟩,(R u70 Z1095 70),(R (R Z1821 u44 44) u164 164),(R Z2747 u125 125)⟩,⟨⟨Z578,Z3987,Z578,Z578⟩,Z1283,(R u57 Z2072 57),Z2850⟩,⟨⟨(R u96 Z768 96),Z4079,(R u96 Z768 96),(R u96 Z768 96)⟩,Z1471,(R u48 (R u46 Z2342 46) 48),Z3245⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3610,(R u70 Z278 70),(R u70 Z278 70)⟩,Z981,(R u1 Z1653 1),(R Z2593 u122 122)⟩,⟨⟨Z459,(R Z3930 u53 53),Z459,Z459⟩,(R u71 Z1139 71),(R Z1902 u69 69),Z2780⟩,⟨⟨Z625,Z4007,Z625,Z625⟩,(R Z1319 u122 122),(R (R (R Z2166 u105 105) u110 110) u122 122),Z2890⟩,⟨⟨(R u65 Z830 65),(R Z4109 u100 100),(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1504 u32 32),Z2393,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3376,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z873,Z4131,Z873,Z873⟩,Z1534,(R u48 (R u46 Z2439 46) 48)⟩,⟨⟨(R u71 Z312 71),Z3767,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R Z1028 u5 5) u53 53),Z1725,(R Z2645 u123 123)⟩,⟨⟨Z513,(R Z3955 u100 100),Z513,Z513⟩,(R u96 Z1194 96),(R u7 Z1977 7),Z2804⟩,⟨⟨(R u70 Z673 70),Z4030,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1389,(R (R Z2222 u105 105) u123 123),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3441,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z902,Z4155,Z902,Z902⟩,(R Z1586 u91 91),(R u121 Z2528 121)⟩,⟨⟨(R u1 Z379 1),Z3896,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u6 Z1065 6),Z1769,(R Z2698 u100 100)⟩,⟨⟨Z554,Z3973,Z554,Z554⟩,(R u57 Z1234 57),(R u48 Z2019 48),Z2836⟩,⟨⟨(R u71 Z721 71),(R Z4051 u100 100),(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1450 u61 61) u157 157),(R (R (R Z2325 u105 105) u110 110) u125 125),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3519,(R u6 Z257 6),(R u6 Z257 6)⟩,Z952,(R u96 Z1632 96),Z2571⟩,⟨⟨Z434,(R Z3916 u100 100),Z434,Z434⟩,(R u70 Z1102 70),Z1852,(R Z2752 u125 125)⟩,⟨⟨Z596,Z3993,Z596,Z596⟩,(R (R Z1293 u58 58) u154 154),(R u57 Z2080 57),Z2856⟩,⟨⟨Z792,Z4084,Z792,Z792⟩,(R Z1479 u125 125),(R u46 Z2348 46),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3633,(R u7 Z286 7),(R u7 Z286 7)⟩,Z987,(R u65 Z1673 65),Z2613⟩,⟨⟨Z468,Z3934,Z468,Z468⟩,(R u71 Z1148 71),(R u46 (R u6 Z1923 6) 46),Z2784⟩,⟨⟨(R Z632 u69 69),Z4011,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u27 Z1328 27),Z2170,Z2894⟩,⟨⟨(R u65 Z837 65),Z4113,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u96 Z1509 96),Z2399,(R Z3311 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3321,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z850,Z4119,Z850,Z850⟩,Z1514,Z2421⟩,⟨⟨(R u7 Z295 7),Z3651,(R u7 Z295 7),(R u7 Z295 7)⟩,Z993,Z1693,Z2621⟩,⟨⟨Z474,Z3940,Z474,Z474⟩,(R u71 Z1156 71),(R u70 Z1941 70),Z2790⟩,⟨⟨(R u46 (R u6 Z642 6) 46),Z4016,(R u46 (R u6 Z642 6) 46),(R u46 (R u6 Z642 6) 46)⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R (R (R Z2193 u44 44) u59 59) u171 171),Z2903⟩⟩,⟨⟨⟨Z35,Z3385,Z35,Z35⟩,⟨Z882,Z4137,Z882,Z882⟩,Z1550,(R u57 Z2490 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3817,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1039,(R Z1743 u100 100),Z2678⟩,⟨⟨Z527,Z3960,Z527,Z527⟩,(R u96 Z1204 96),(R u71 Z1994 71),Z2813⟩,⟨⟨(R u7 Z691 7),Z4037,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u96 Z1413 96),(R (R Z2270 u100 100) u112 112),Z3097⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3471,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z913 27),(R Z4160 u53 53),(R u27 Z913 27),(R u27 Z913 27)⟩,(R u96 Z1620 96),Z2541⟩,⟨⟨(R u65 Z399 65),Z3901,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u6 Z1074 6),Z1789,Z2732⟩,⟨⟨Z564,Z3978,Z564,Z564⟩,(R u121 Z1260 121),Z2034,Z2841⟩,⟨⟨(R u71 Z730 71),Z4057,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1456,(R u48 (R u46 Z2331 46) 48),Z3211⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3548,(R u70 Z271 70),(R u70 Z271 70)⟩,(R (R Z973 u52 52) u148 148),(R u96 Z1637 96),Z2580⟩,⟨⟨Z446,Z3921,Z446,Z446⟩,(R u7 Z1118 7),Z1886,Z2767⟩,⟨⟨Z610,Z3998,Z610,Z610⟩,Z1300,(R u46 Z2122 46),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u1 Z804 1),Z4089,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1488,(R u48 Z2385 48),(R (R Z3263 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3351,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z858,Z4123,Z858,Z858⟩,(R u96 Z1519 96),Z2427⟩,⟨⟨(R u71 Z301 71),Z3701,(R u71 Z301 71),(R u71 Z301 71)⟩,Z999,Z1701,Z2630⟩,⟨⟨Z481,Z3944,Z481,Z481⟩,Z1176,(R Z1952 u110 110),Z2794⟩,⟨⟨(R u6 Z650 6),Z4022,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1375,Z2203,Z2909⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3412,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z892,(R Z4148 u53 53),Z892,Z892⟩,(R u96 Z1562 96),(R u57 Z2503 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3823,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1048,Z1749,Z2686⟩,⟨⟨Z533,Z3966,Z533,Z533⟩,(R u57 (R u27 Z1220 27) 57),(R u71 Z2002 71),Z2824⟩,⟨⟨(R u7 Z700 7),Z4042,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1417,Z2276,(R (R Z3101 u122 122) u123 123)⟩⟩,⟨⟨⟨Z162,Z3489,Z162,Z162⟩,⟨Z928,Z4164,Z928,Z928⟩,(R u96 Z1624 96),Z2560⟩,⟨⟨(R u65 Z411 65),Z3905,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u70 Z1089 70),Z1806,Z2739⟩,⟨⟨Z575,Z3982,Z575,Z575⟩,Z1274,(R (R Z2063 u100 100) u112 112),Z2846⟩,⟨⟨(R u48 Z746 48),Z4061,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1465,(R u46 Z2339 46),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3599,(R u70 Z275 70),(R u70 Z275 70)⟩,(R (R Z977 u52 52) u148 148),(R u1 Z1644 1),(R Z2589 u122 122)⟩,⟨⟨Z453,Z3927,Z453,Z453⟩,(R u7 Z1127 7),Z1895,(R Z2776 u53 53)⟩,⟨⟨Z618,Z4004,Z618,Z618⟩,Z1316,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2886⟩,⟨⟨(R u65 Z824 65),(R Z4106 u100 100),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1500,(R u48 Z2389 48),Z3295⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3372,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z868,Z4128,Z868,Z868⟩,Z1525,(R Z2432 u112 112)⟩,⟨⟨(R u71 Z309 71),Z3746,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1003,Z1715,(R Z2642 u123 123)⟩,⟨⟨Z496,Z3948,Z496,Z496⟩,Z1190,(R u7 Z1968 7),Z2801⟩,⟨⟨(R u70 Z664 70),(R Z4027 u53 53),(R u70 Z664 70),(R u70 Z664 70)⟩,(R u27 Z1383 27),(R (R Z2219 u105 105) u123 123),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3424,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z897,Z4152,Z897,Z897⟩,(R u96 Z1570 96),(R u121 Z2522 121)⟩,⟨⟨(R u1 Z370 1),Z3866,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1057,Z1760,Z2695⟩,⟨⟨(R (R Z551 u44 44) u140 140),(R Z3970 u53 53),(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u57 (R u27 Z1229 27) 57),Z2011,Z2833⟩,⟨⟨(R u71 Z714 71),Z4046,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1421,(R (R Z2302 u61 61) u173 173),(R u46 Z3178 46)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3501,(R Z190 u100 100),(R Z190 u100 100)⟩,(R Z949 u91 91),(R u96 Z1628 96),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z425,Z3911,Z425,Z425⟩,(R u70 Z1097 70),(R (R (R Z1823 u44 44) u52 52) u164 164),(R Z2748 u125 125)⟩,⟨⟨Z579,Z3988,Z579,Z579⟩,Z1286,(R u57 Z2074 57),Z2853⟩,⟨⟨(R u96 Z771 96),Z4080,(R u96 Z771 96),(R u96 Z771 96)⟩,(R Z1476 u125 125),(R u48 (R u46 Z2343 46) 48),Z3246⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3611,(R u70 Z279 70),(R u70 Z279 70)⟩,Z982,(R u1 Z1655 1),Z2594⟩,⟨⟨Z460,Z3931,Z460,Z460⟩,(R u71 Z1142 71),Z1905,Z2781⟩,⟨⟨(R Z627 u69 69),Z4008,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1320 u122 122),(R (R Z2167 u105 105) u122 122),Z2891⟩,⟨⟨(R u65 Z832 65),(R Z4110 u100 100),(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1505 u32 32),Z2394,(R u96 Z3303 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3378,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z875,Z4133,Z875,Z875⟩,(R u27 Z1545 27),(R u48 Z2444 48)⟩,⟨⟨(R u71 Z313 71),Z3773,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1032,Z1727,(R Z2646 u123 123)⟩,⟨⟨(R Z521 u91 91),(R Z3956 u100 100),(R Z521 u91 91),(R Z521 u91 91)⟩,Z1196,(R u7 Z1978 7),Z2805⟩,⟨⟨(R u70 Z676 70),Z4031,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1390,Z2252,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3443,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z903 27),Z4156,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u96 Z1614 96),(R u121 Z2529 121)⟩,⟨⟨(R u1 Z383 1),Z3897,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u6 Z1067 6),Z1772,(R Z2699 u100 100)⟩,⟨⟨Z556,Z3974,Z556,Z556⟩,(R u57 Z1235 57),(R u48 Z2022 48),Z2837⟩,⟨⟨(R u71 Z723 71),Z4052,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1451 u61 61) u157 157),(R (R Z2326 u110 110) u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3521,(R u6 Z259 6),(R u6 Z259 6)⟩,Z954,(R u96 Z1633 96),Z2573⟩,⟨⟨Z437,Z3917,Z437,Z437⟩,(R u70 Z1103 70),Z1880,Z2753⟩,⟨⟨Z599,Z3994,Z599,Z599⟩,(R (R Z1294 u58 58) u154 154),(R u57 Z2081 57),Z2857⟩,⟨⟨(R u1 Z795 1),(R Z4085 u53 53),(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1480 u125 125),(R u46 Z2354 46),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3635,(R u7 Z287 7),(R u7 Z287 7)⟩,Z988,(R u65 Z1676 65),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z469,Z3935,Z469,Z469⟩,(R u71 Z1150 71),(R u6 Z1924 6),Z2785⟩,⟨⟨Z633,Z4012,Z633,Z633⟩,(R u27 Z1334 27),Z2181,Z2896⟩,⟨⟨Z840,Z4114,Z840,Z840⟩,(R u96 Z1510 96),Z2401,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3322,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z852,Z4120,Z852,Z852⟩,Z1516,Z2422⟩,⟨⟨(R u7 Z296 7),Z3696,(R u7 Z296 7),(R u7 Z296 7)⟩,Z995,Z1695,Z2623⟩,⟨⟨(R u27 Z477 27),Z3941,(R u27 Z477 27),(R u27 Z477 27)⟩,Z1158,(R u70 Z1944 70),Z2791⟩,⟨⟨(R u6 Z644 6),Z4018,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),(R (R (R Z2194 u44 44) u59 59) u171 171),Z2906⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3386,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z884,Z4138,Z884,Z884⟩,(R u27 Z1552 27),(R u57 Z2496 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3818,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1041,(R Z1745 u100 100),Z2680⟩,⟨⟨Z528,Z3961,Z528,Z528⟩,(R u96 Z1207 96),(R u71 Z1997 71),Z2814⟩,⟨⟨(R u7 Z694 7),Z4038,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u96 Z1414 96),(R (R Z2271 u100 100) u112 112),Z3098⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3472,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u27 Z916 27),(R Z4161 u53 53),(R u27 Z916 27),(R u27 Z916 27)⟩,(R u96 Z1621 96),Z2547⟩,⟨⟨(R u65 Z402 65),Z3902,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u6 Z1076 6),(R Z1794 u100 100),Z2733⟩,⟨⟨Z566,Z3979,Z566,Z566⟩,(R u121 Z1261 121),Z2040,Z2843⟩,⟨⟨(R u71 Z732 71),(R Z4058 u53 53),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1459,(R u48 (R u46 Z2332 46) 48),Z3231⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3550,(R u70 Z272 70),(R u70 Z272 70)⟩,(R (R Z974 u52 52) u148 148),(R u96 Z1638 96),Z2583⟩,⟨⟨Z448,Z3922,Z448,Z448⟩,(R u7 Z1120 7),Z1889,Z2768⟩,⟨⟨Z612,Z4001,Z612,Z612⟩,Z1301,(R u46 Z2124 46),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u1 Z811 1),(R Z4102 u100 100),(R u1 Z811 1),(R u1 Z811 1)⟩,Z1490,(R u48 Z2386 48),Z3291⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3352,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z860,Z4125,Z860,Z860⟩,(R u96 Z1520 96),(R Z2429 u112 112)⟩,⟨⟨(R u71 Z302 71),Z3703,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1000,Z1705,Z2633⟩,⟨⟨(R u27 Z484 27),Z3945,(R u27 Z484 27),(R u27 Z484 27)⟩,(R Z1184 u32 32),Z1958,Z2796⟩,⟨⟨(R u46 (R u6 Z651 6) 46),Z4023,(R u46 (R u6 Z651 6) 46),(R u46 (R u6 Z651 6) 46)⟩,(R u27 Z1377 27),Z2205,Z2910⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3413,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z894,Z4149,Z894,Z894⟩,(R u96 Z1563 96),(R Z2511 u53 53)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3824,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1051 u69 69),Z1751,Z2688⟩,⟨⟨Z538,Z3967,Z538,Z538⟩,(R u57 Z1223 57),(R u71 Z2003 71),(R Z2829 u53 53)⟩,⟨⟨(R u7 Z703 7),(R Z4043 u53 53),(R u7 Z703 7),(R u7 Z703 7)⟩,(R u96 Z1418 96),(R u46 Z2277 46),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨⟨Z163,Z3491,Z163,Z163⟩,⟨Z931,Z4165,Z931,Z931⟩,(R u96 Z1625 96),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z417 u105 105),Z3906,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u70 Z1091 70),Z1812,Z2742⟩,⟨⟨Z576,Z3983,Z576,Z576⟩,Z1277,(R u57 Z2067 57),Z2847⟩,⟨⟨(R u48 Z752 48),Z4062,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1466,(R u48 (R u46 Z2340 46) 48),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3602,(R u70 Z276 70),(R u70 Z276 70)⟩,Z978,(R u1 Z1649 1),(R Z2591 u122 122)⟩,⟨⟨Z454,Z3928,Z454,Z454⟩,(R u7 Z1129 7),(R Z1900 u69 69),(R Z2777 u53 53)⟩,⟨⟨Z619,(R Z4005 u53 53),Z619,Z619⟩,(R Z1317 u122 122),Z2158,Z2887⟩,⟨⟨(R u65 Z826 65),(R Z4107 u100 100),(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1502 u32 32),(R u48 Z2390 48),(R u96 Z3297 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3373,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z870,Z4129,Z870,Z870⟩,Z1526,(R Z2433 u112 112)⟩,⟨⟨(R u71 Z310 71),Z3750,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1004,Z1718,Z2643⟩,⟨⟨Z504,Z3951,Z504,Z504⟩,(R u96 Z1191 96),(R u7 Z1974 7),Z2802⟩,⟨⟨(R u70 Z667 70),Z4028,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u27 Z1384 27),(R (R Z2220 u105 105) u123 123),(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z88,Z3425,Z88,Z88⟩,⟨Z898,(R Z4153 u53 53),Z898,Z898⟩,Z1575,(R u121 Z2523 121)⟩,⟨⟨(R u1 Z373 1),Z3868,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u6 Z1060 6),Z1763,(R Z2696 u100 100)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3971,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u57 (R u27 Z1231 27) 57),(R u48 Z2016 48),Z2834⟩,⟨⟨(R u71 Z717 71),Z4047,(R u71 Z717 71),(R u71 Z717 71)⟩,(R Z1425 u91 91),Z2317,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3505,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z950 u91 91),(R u96 Z1629 96),Z2568⟩,⟨⟨Z431,Z3912,Z431,Z431⟩,(R u70 Z1099 70),(R (R (R Z1824 u44 44) u52 52) u164 164),(R Z2750 u125 125)⟩,⟨⟨Z580,(R Z3991 u100 100),Z580,Z580⟩,(R (R Z1291 u58 58) u154 154),(R u57 Z2076 57),Z2854⟩,⟨⟨(R u96 Z777 96),Z4081,(R u96 Z777 96),(R u96 Z777 96)⟩,(R Z1477 u125 125),(R u48 (R u46 Z2345 46) 48),Z3247⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3613,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z984,(R u1 Z1656 1),Z2607⟩,⟨⟨Z463,Z3932,Z463,Z463⟩,(R u71 Z1144 71),(R u46 (R u6 Z1920 6) 46),Z2782⟩,⟨⟨(R Z628 u69 69),Z4009,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1321 u122 122),(R (R (R Z2168 u105 105) u110 110) u122 122),Z2892⟩,⟨⟨(R u65 Z834 65),(R Z4111 u100 100),(R u65 Z834 65),(R u65 Z834 65)⟩,(R Z1507 u32 32),Z2396,(R u96 Z3305 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3380,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z876,Z4134,Z876,Z876⟩,(R u27 Z1546 27),(R u48 (R u46 Z2450 46) 48)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3810,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1034,Z1736,Z2674⟩,⟨⟨(R Z524 u91 91),Z3957,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u96 Z1198 96),(R u71 Z1988 71),Z2806⟩,⟨⟨(R Z682 u110 110),Z4032,(R Z682 u110 110),(R Z682 u110 110)⟩,Z1391,Z2253,Z3052⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3446,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z905,Z4157,Z905,Z905⟩,(R u96 Z1615 96),(R u121 Z2531 121)⟩,⟨⟨(R u1 Z386 1),Z3898,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u6 Z1069 6),Z1783,Z2727⟩,⟨⟨Z557,Z3975,Z557,Z557⟩,(R u121 Z1249 121),Z2023,Z2838⟩,⟨⟨(R u71 Z726 71),Z4053,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1452 u61 61) u157 157),(R (R (R Z2327 u105 105) u110 110) u125 125),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3524,(R u6 Z261 6),(R u6 Z261 6)⟩,Z957,(R u96 Z1634 96),Z2574⟩,⟨⟨Z440,Z3918,Z440,Z440⟩,Z1105,Z1881,Z2764⟩,⟨⟨(R Z601 u5 5),Z3995,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1295 u58 58) u154 154),(R u57 Z2083 57),Z2858⟩,⟨⟨(R u1 Z798 1),Z4086,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1481,Z2382,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3641,(R u7 Z292 7),(R u7 Z292 7)⟩,Z989,(R u65 Z1679 65),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z471,Z3936,Z471,Z471⟩,(R u71 Z1152 71),(R u46 (R u6 Z1925 6) 46),Z2786⟩,⟨⟨(R u6 Z635 6),Z4013,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u27 Z1336 27),Z2183,Z2898⟩,⟨⟨Z845,Z4116,Z845,Z845⟩,(R u96 Z1511 96),Z2408,Z3318⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
