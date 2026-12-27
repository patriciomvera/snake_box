import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2313934 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3408215) (lf 286725) (lf 286725)) (lf 8707709976289488486564) (lf 13758980293) (lf 131407546245291)) (node (node (lf 270353) (lf 3375485) (lf 270353) (lf 270353)) (lf 33539064487963) (lf 121510330785989) (lf 140203773452463)) (node (node (lf 14832345237) (lf 15301640209) (lf 14832345237) (lf 14832345237)) (lf 4094042145) (lf 14832803997) (lf 141304358756543)) (node (node (lf 15503515811) (lf 138555109113976) (lf 15503515811) (lf 15503515811)) (lf 127007486189767) (lf 1603340847750594596) (lf 3457321))) (node (node (node (lf 172037) (lf 3514795) (lf 172037) (lf 172037)) (lf 16040468655) (lf 6375989323) (lf 7315742797)) (node (node (lf 696341) (lf 1187845) (lf 696341) (lf 696341)) (lf 105015911276699) (lf 16711885001) (lf 811059)) (node (node (lf 2885984291) (lf 125355600674856) (lf 2885984291) (lf 2885984291)) (lf 13624713411) (lf 17114587295) (lf 3227907)) (node (lf 128105521160357) (lf 119310502125765) (lf 1892455) (lf 3359035))) (node (node (node (lf 630801) (lf 3391851) (lf 630801) (lf 630801)) (lf 97318457409680) (lf 1712209) (lf 130307900350637)) (node (node (lf 120407194837147) (lf 15436128358) (lf 120407194837147) (lf 120407194837147)) (lf 68723570860077) (lf 121510733439131) (lf 141303956054201)) (node (node (lf 8338730055520019054755) (lf 119860189937736) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 46734412161093) (lf 999920078052524192) (lf 3244301)) (node (lf 129204227498147) (lf 58829979623499) (lf 131407143297191) (lf 3178821))) (node (node (node (lf 385041) (lf 3359091) (lf 385041) (lf 385041)) (lf 169328146415636) (lf 14698586323) (lf 7449927759)) (node (node (lf 6241361947) (lf 15301927012) (lf 6241361947) (lf 6241361947)) (lf 4228341807) (lf 68725718605853) (lf 141304224522429)) (node (node (lf 1026915284316102788) (lf 128657491050586) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 8412634141899923931268) (lf 15504023779) (lf 3162395)) (node (lf 3288703013) (lf 981897982156300482) (lf 1117020816129425608) (lf 3293515)))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (lf 4228259887) (lf 14832771277) (lf 131407411962059)) (node (node (lf 1319057) (lf 3473789) (lf 1319057) (lf 1319057)) (lf 11584834534455804051498) (lf 990910679573217476) (lf 1144045712696787118)) (node (node (lf 12819112095) (lf 15704342545) (lf 12819112095) (lf 12819112095)) (lf 175926021586976) (lf 139103053717661) (lf 140754602934462)) (node (lf 26940786663461) (lf 1035941177349128326) (lf 130307766132963) (lf 3195179))) (node (node (node (lf 1220741) (lf 3391845) (lf 1220741) (lf 1220741)) (lf 12819226791) (lf 100949364644900102929465414) (lf 59930565189677)) (node (node (lf 116558232961156) (lf 11275378728) (lf 116558232961156) (lf 116558232961156)) (lf 855787295844221082) (lf 52233044189211) (lf 1859763)) (node (node (lf 3422871587) (lf 138549740404776) (lf 3422871587) (lf 3422871587)) (lf 14161600707) (lf 14967087321) (lf 3350935)) (node (lf 8560118009301034123400) (lf 128107132035269) (lf 1612349146651181126) (lf 3522875))) (node (node (node (lf 630829) (lf 3195245) (lf 630829) (lf 630829)) (lf 483379) (lf 12396576851988690042896) (lf 139104127590573)) (node (node (lf 102815008776339) (lf 16644087928) (lf 102815008776339) (lf 102815008776339)) (lf 1024061) (lf 122610245001371) (lf 140754200232120)) (node (node (lf 6778298403) (lf 136352864600136) (lf 6778298403) (lf 6778298403)) (lf 97926090784102505085681668) (lf 1153042465383121056) (lf 3162383)) (node (lf 129205167055019) (lf 12175256455500821782594) (lf 1071984270166769830) (lf 3162439))) (node (node (node (lf 1302673) (lf 3506547) (lf 1302673) (lf 1302673)) (lf 12416606375) (lf 14698569875) (lf 69826438324327)) (node (node (lf 4093878293) (lf 16912539772) (lf 4093878293) (lf 4093878293)) (lf 1432213954964701230) (lf 12839492372788972978204) (lf 1153060608667254972)) (node (node (lf 56628003282983) (lf 126459138850916) (lf 56628003282983) (lf 56628003282983)) (lf 1630279) (lf 15772475619) (lf 3375389)) (node (lf 7315234853) (lf 1679437) (lf 1117020815994978472) (lf 3457359)))) (node (node (node (node (lf 1335431) (lf 3178845) (lf 1335431) (lf 1335431)) (lf 7449468971) (lf 15906611405) (lf 1071986469458690250)) (node (node (lf 12013707411) (lf 3383707) (lf 12013707411) (lf 12013707411)) (lf 11584834533905444192282) (lf 990909030104334484) (lf 7315529777)) (node (node (lf 14966841503) (lf 16912449553) (lf 14966841503) (lf 14966841503)) (lf 5033730115) (lf 8523604059) (lf 17249067261)) (node (lf 1333088032240467976) (lf 44535120437257) (lf 130307766132901) (lf 3522861))) (node (node (node (lf 1368199) (lf 3539301) (lf 1368199) (lf 1368199)) (lf 1450033) (lf 16040730831) (lf 7315693613)) (node (node (lf 270345) (lf 13422862408) (lf 270345) (lf 270345)) (lf 1548349) (lf 12765570287955625001034) (lf 3080313)) (node (node (lf 11476967587) (lf 119859250413626) (lf 11476967587) (lf 11476967587)) (lf 8338874188302428700867) (lf 14967054497) (lf 3514795)) (node (lf 58827831894059) (lf 8560262142083443769540) (lf 128108608643271) (lf 3350935))) (node (node (node (lf 1679505) (lf 3342703) (lf 1679505) (lf 1679505)) (lf 1466531) (lf 941365585509941392) (lf 1135037413930401964)) (node (node (lf 837756402579759250) (lf 17046741118) (lf 837756402579759250) (lf 837756402579759250)) (lf 8389107741) (lf 999920078253801626) (lf 68726792364093)) (node (node (lf 6778363941) (lf 125358553464916) (lf 6778363941) (lf 6778363941)) (lf 117111747289283) (lf 6778806339) (lf 3293455)) (node (lf 1053944579064430763) (lf 129206509478091) (lf 128108608659625) (lf 3408201))) (node (node (node (lf 1433735) (lf 3408249) (lf 1433735) (lf 1433735)) (lf 12752191666) (lf 46734814781461) (lf 69826438291503)) (node (node (lf 10805813403) (lf 12482723857) (lf 10805813403) (lf 10805813403)) (lf 140200551866543) (lf 14832853149) (lf 210015244632158)) (node (node (lf 96218610196643) (lf 139653278580836) (lf 96218610196643) (lf 96218610196643)) (lf 5302198343) (lf 15772442787) (lf 3309861)) (node (lf 11611234469) (lf 7315497035) (lf 59930565173291) (lf 3342673)))) (node (node (node (node (lf 1597603) (lf 3162463) (lf 1597603) (lf 1597603)) (lf 91277957943850287122169894) (lf 5436465223) (lf 1071985919098699946)) (node (node (lf 945853788618653843) (lf 3539327) (lf 945853788618653843) (lf 945853788618653843)) (lf 103916399648939) (lf 188022797254726) (lf 1657385143260282928)) (node (node (lf 10805829789) (lf 102265856147496) (lf 10805829789) (lf 10805829789)) (lf 5570617411) (lf 14967070927) (lf 3162371)) (node (lf 128104447402149) (lf 1477220814650114056) (lf 1062977070778040484) (lf 3424565))) (node (node (node (lf 756683911430455428) (lf 3457383) (lf 756683911430455428) (lf 756683911430455428)) (lf 3288703017) (lf 14966972615) (lf 68726792429613)) (node (node (lf 155035032059931) (lf 14630821978) (lf 155035032059931) (lf 155035032059931)) (lf 8389107771) (lf 122610379350227) (lf 3080313)) (node (node (lf 12013854883) (lf 136351925076026) (lf 12013854883) (lf 12013854883)) (lf 55530236715075) (lf 17248788689) (lf 3211529)) (node (lf 10994736881380318601250) (lf 8560262142083443769480) (lf 128108608413863) (lf 3473729))) (node (node (node (lf 1417373) (lf 3457393) (lf 1417373) (lf 1417373)) (lf 4094058533) (lf 5704933443) (lf 8523735147)) (node (node (lf 1286173) (lf 12483354682) (lf 1286173) (lf 1286173)) (lf 138551150198956) (lf 51133398294605) (lf 1711436585126035516)) (node (node (lf 125905692598437) (lf 138552693194836) (lf 125905692598437) (lf 125905692598437)) (lf 125907840344261) (lf 6913024035) (lf 3424537)) (node (lf 3288703019) (lf 120410416439491) (lf 136904835899593) (lf 3539273))) (node (node (node (lf 1695919) (lf 3506553) (lf 1695919) (lf 1695919)) (lf 16711622825) (lf 1531270608053633044) (lf 131407411994799)) (node (node (lf 10805813397) (lf 14227767313) (lf 10805813397) (lf 10805813397)) (lf 1144019321196232862) (lf 139103053766861) (lf 1720444884026638398)) (node (node (lf 127005338443943) (lf 139653412798566) (lf 127005338443943) (lf 127005338443943)) (lf 6912860231) (lf 59930162520101) (lf 3326247)) (node (lf 12685025453) (lf 6241755205) (lf 109411845445267746617638954) (lf 3473749))))) (node (node (node (node (node (lf 548869) (lf 3424599) (lf 548869) (lf 548869)) (lf 1433647) (lf 14832738507) (lf 130307900334283)) (node (node (lf 401425) (lf 3391869) (lf 401425) (lf 401425)) (lf 34638576115755) (lf 121510330785941) (lf 1144045712696983758)) (node (node (lf 14832607389) (lf 15302008932) (lf 14832607389) (lf 14832607389)) (lf 175926021685296) (lf 16980353229) (lf 140203773386943)) (node (node (lf 15503581351) (lf 139654620758136) (lf 15503581351) (lf 15503581351)) (lf 127007486173379) (lf 1603336999258325028) (lf 3506473))) (node (node (node (lf 303109) (lf 3195235) (lf 303109) (lf 303109)) (lf 11745452199) (lf 6375989319) (lf 7315742765)) (node (node (lf 5704491029) (lf 1089553) (lf 5704491029) (lf 5704491029)) (lf 105015911211163) (lf 136354006204616) (lf 679987)) (node (node (lf 3422855203) (lf 126455112319016) (lf 3422855203) (lf 3422855203)) (lf 14161584323) (lf 140202699612367) (lf 3260675)) (node (lf 6789194545579406164104) (lf 128106595147973) (lf 61029808365639) (lf 3391803))) (node (node (node (lf 237573) (lf 3441003) (lf 237573) (lf 237573)) (lf 97318457376912) (lf 5436465229) (lf 139104127639757)) (node (node (lf 102814874558611) (lf 15704342533) (lf 102814874558611) (lf 102814874558611)) (lf 68723570860061) (lf 121510733373595) (lf 136904835801273)) (node (node (lf 1351717) (lf 125357748158536) (lf 1351717) (lf 1351717)) (lf 55530505183301) (lf 1153043565163249824) (lf 3260685)) (node (lf 129205167038635) (lf 50033081278531) (lf 1071984270166999238) (lf 3195205))) (node (node (node (lf 647185) (lf 3391859) (lf 647185) (lf 647185)) (lf 1387141673934684180) (lf 14295916739) (lf 7449927727)) (node (node (lf 2214830101) (lf 15436144742) (lf 2214830101) (lf 2214830101)) (lf 8523341883) (lf 68725718556749) (lf 140754468831452)) (node (node (lf 1368103) (lf 136354072559706) (lf 1368103) (lf 1368103)) (lf 8412670170696942895236) (lf 15772459235) (lf 3195163)) (node (lf 4094042157) (lf 1053955576194228418) (lf 1117020816129425576) (lf 3342667)))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 1335429) (lf 1335429)) (lf 7449485359) (lf 15906513101) (lf 131407411962027)) (node (node (lf 1450129) (lf 3506557) (lf 1450129) (lf 1450129)) (lf 11584834534455804051482) (lf 8117540287063797563540) (lf 1144045712428351662)) (node (node (lf 14966595743) (lf 15704662122) (lf 14966595743) (lf 14966595743)) (lf 175925887369248) (lf 9298154428528259072156) (lf 1153061708313116862)) (node (lf 10920688686960707141640) (lf 1646665) (lf 128108474425541) (lf 3244331))) (node (node (node (lf 1351813) (lf 3424613) (lf 1351813) (lf 1351813)) (lf 16040452263) (lf 14027448523) (lf 68726792478765)) (node (node (lf 116558702747780) (lf 12482723845) (lf 116558702747780) (lf 116558702747780)) (lf 855787295844155546) (lf 51133398278171) (lf 1728691)) (node (node (lf 3422904355) (lf 139649252048936) (lf 3422904355) (lf 3422904355)) (lf 15235342531) (lf 17248805085) (lf 3416479)) (node (lf 8560118009301034107016) (lf 128107668906181) (lf 1612349146651181094) (lf 3162431))) (node (node (node (lf 9887797121271134814212) (lf 3309933) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 417827) (lf 14027448525) (lf 1135037413930598604)) (node (node (lf 120407194820755) (lf 16912449541) (lf 120407194820755) (lf 120407194820755)) (lf 8389107757) (lf 120410684874907) (lf 136904768684216)) (node (node (lf 3020234789) (lf 138551887888456) (lf 3020234789) (lf 3020234789)) (lf 97926681079912863791333380) (lf 1859683) (lf 3211535)) (node (lf 129205167022243) (lf 12175328513094859710530) (lf 1071983720075411622) (lf 3211591))) (node (node (node (lf 1433745) (lf 3539315) (lf 1433745) (lf 1433745)) (lf 12819308711) (lf 981901281160872082) (lf 61030076833871)) (node (node (lf 6241361941) (lf 17046757502) (lf 6241361941) (lf 6241361941)) (lf 12819325103) (lf 14832853205) (lf 139104060407996)) (node (node (lf 56628003266595) (lf 128658162139236) (lf 56628003266595) (lf 56628003266595)) (lf 43435608825923) (lf 15504007363) (lf 3178789)) (node (lf 7315365933) (lf 5436448843) (lf 1925227) (lf 3178833)))) (node (node (node (node (lf 1597575) (lf 3195229) (lf 1597575) (lf 1597575)) (lf 4228243495) (lf 8707854109071898132676) (lf 1071986469458690218)) (node (node (lf 14161191059) (lf 3408255) (lf 14161191059) (lf 14161191059)) (lf 105016045559987) (lf 990910679573102740) (lf 202317522370640)) (node (node (lf 999903581619609754) (lf 16912621692) (lf 999903581619609754) (lf 999903581619609754)) (lf 5570601027) (lf 69825364451407) (lf 17249067257)) (node (lf 1333091880732508168) (lf 1477224663142154308) (lf 128108474179749) (lf 3457327))) (node (node (node (lf 1630343) (lf 3359079) (lf 1630343) (lf 1630343)) (lf 3288719401) (lf 13893198023) (lf 8389501005)) (node (node (lf 153933775536136) (lf 14227767301) (lf 153933775536136) (lf 153933775536136)) (lf 499771) (lf 12765570287955625000986) (lf 3080313)) (node (node (lf 12013838499) (lf 125356808634426) (lf 12013838499) (lf 12013838499)) (lf 1613893) (lf 17248805073) (lf 3547567)) (node (lf 58827831861283) (lf 7969930299079227113608) (lf 128108608643239) (lf 3375425))) (node (node (node (lf 1286277) (lf 3375473) (lf 1286277) (lf 1286277)) (lf 1466515) (lf 1728595) (lf 1135037413527748780)) (node (node (lf 981871590655615122) (lf 1105937) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100906021037) (lf 990912328639266970) (lf 208915598770268)) (node (node (lf 88255274378863047984037892) (lf 126458065109076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 125907840311491) (lf 6778806307) (lf 3326223)) (node (lf 1053944578930204834) (lf 120410282221763) (lf 136904835915977) (lf 3424585))) (node (node (node (lf 1695879) (lf 3424633) (lf 1695879) (lf 1695879)) (lf 12349489318) (lf 51132995510293) (lf 110621361574202983892762670)) (node (node (lf 10537361557) (lf 12483436602) (lf 10537361557) (lf 10537361557)) (lf 140200551866527) (lf 121510733455565) (lf 210015244632126)) (node (node (lf 11342766243) (lf 128658296356966) (lf 11342766243) (lf 11342766243)) (lf 56630151028807) (lf 8634112179769926238370) (lf 3211559)) (node (lf 12684992683) (lf 5436448837) (lf 61030076801099) (lf 3375445)))) (node (node (node (node (lf 873787397950718084) (lf 3211615) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702699) (lf 6376005711) (lf 1941613)) (node (node (lf 1220629) (lf 1105925) (lf 1220629) (lf 1220629)) (lf 103916399648923) (lf 14564368585) (lf 202317522141232)) (node (node (lf 88521290514576) (lf 109962437656616) (lf 88521290514576) (lf 88521290514576)) (lf 6644359235) (lf 17114587355) (lf 3187075)) (node (lf 128105521160359) (lf 1477224663142154248) (lf 1044961022799544484) (lf 3473717))) (node (node (node (lf 900799099506311300) (lf 3506535) (lf 900799099506311300) (lf 900799099506311300)) (lf 401453) (lf 16040714439) (lf 110016824868412175078228012)) (node (node (lf 155037179543579) (lf 15301640197) (lf 155037179543579) (lf 155037179543579)) (lf 4094124077) (lf 122610379350219) (lf 3080313)) (node (node (lf 15235080355) (lf 138550948364346) (lf 15235080355) (lf 15235080355)) (lf 46734412128323) (lf 17248755921) (lf 3227913)) (node (lf 102816082665643) (lf 8560262142083443753096) (lf 131407143526599) (lf 3522881))) (node (node (node (lf 1679517) (lf 3482023) (lf 1679517) (lf 1679517)) (lf 3422855189) (lf 745555) (lf 7449960527)) (node (node (lf 2214830107) (lf 13422878792) (lf 2214830107) (lf 2214830107)) (lf 138551150198940) (lf 68725718605909) (lf 1711436585126035516)) (node (node (lf 774711505958748292) (lf 139652204838996) (lf 774711505958748292) (lf 774711505958748292)) (lf 125908377215173) (lf 7181459523) (lf 3473689)) (node (lf 3020251173) (lf 129206509461699) (lf 136904835899561) (lf 3162443))) (node (node (node (lf 927837191354318982) (lf 3539321) (lf 927837191354318982) (lf 927837191354318982)) (lf 16644513960) (lf 12544200348022960848916) (lf 140203773485263)) (node (node (lf 12684894365) (lf 14228267092) (lf 12684894365) (lf 12684894365)) (lf 4228358193) (lf 139103053766813) (lf 1720444884026638398)) (node (node (lf 15503532199) (lf 136355146301546) (lf 15503532199) (lf 15503532199)) (lf 12027736546106405347394) (lf 55531981545509) (lf 3375401)) (node (lf 12684992677) (lf 7315497029) (lf 13355929156955920744490) (lf 3490133))))) (node (node (node (node (node (lf 548899) (lf 3473751) (lf 548899) (lf 548899)) (lf 3288719403) (lf 15906480331) (lf 130307900334251)) (node (node (lf 663569) (lf 3416479) (lf 663569) (lf 663569)) (lf 34638576115739) (lf 119311307415701) (lf 1144045712696983726)) (node (node (lf 8117414157133615939732) (lf 15435874321) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 175926021685280) (lf 16980353181) (lf 140754603065566)) (node (node (lf 8486285992611741450374) (lf 139654889193596) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 927851487757353094) (lf 13134568224772871192612) (lf 3522857))) (node (node (node (lf 565253) (lf 3228003) (lf 565253) (lf 565253)) (lf 12819226795) (lf 7449731143) (lf 68726792478821)) (node (node (lf 117108525670547) (lf 1187973) (lf 117108525670547) (lf 117108525670547)) (lf 102816351084699) (lf 1794139) (lf 203416228479026)) (node (node (lf 6644080675) (lf 128654135607336) (lf 6644080675) (lf 6644080675)) (lf 15235326147) (lf 140202699612319) (lf 3293443)) (node (lf 8560081976655523119240) (lf 110514274869385) (lf 61029808365607) (lf 3440955))) (node (node (node (lf 368669) (lf 3457387) (lf 368669) (lf 368669)) (lf 97318323159184) (lf 5436465225) (lf 139104127639725)) (node (node (lf 120407060603027) (lf 15704563818) (lf 120407060603027) (lf 120407060603027)) (lf 499757) (lf 122610245066955) (lf 140754200363224)) (node (node (lf 2751766563) (lf 126457259802696) (lf 2751766563) (lf 2751766563)) (lf 55531042054213) (lf 1153043565163184288) (lf 3293453)) (node (lf 102816082649251) (lf 58829979639883) (lf 1071984270166999206) (lf 3227973))) (node (node (node (lf 647215) (lf 3424627) (lf 647215) (lf 647215)) (lf 169328817504276) (lf 14295916691) (lf 8523735119)) (node (node (lf 4093911069) (lf 15704580202) (lf 4093911069) (lf 4093911069)) (lf 8523341871) (lf 68725718556701) (lf 140754468831420)) (node (node (lf 25841275035683) (lf 138553095848026) (lf 25841275035683) (lf 25841275035683)) (lf 8412670172895966150788) (lf 15369789635) (lf 3244315)) (node (lf 7315267629) (lf 1053962173398221003) (lf 1049465172316979368) (lf 3359055)))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 1597573) (lf 1597573)) (lf 3154468903) (lf 14832738501) (lf 131407411765419)) (node (node (lf 1712273) (lf 3539325) (lf 1712273) (lf 1712273)) (lf 11584834534455803985946) (lf 990910679573217428) (lf 7449976913)) (node (node (lf 12819095707) (lf 16643981329) (lf 12819095707) (lf 12819095707)) (lf 1597507) (lf 1826911) (lf 140203706269886)) (node (lf 1333091880732508196) (lf 44535120453701) (lf 130307497681093) (lf 3260715))) (node (node (node (lf 1613957) (lf 3457381) (lf 1613957) (lf 1613957)) (lf 16040583343) (lf 14027448519) (lf 8389501029)) (node (node (lf 270357) (lf 12483338298) (lf 270357) (lf 270357)) (lf 846779546229620890) (lf 51133398212635) (lf 15168323762)) (node (node (lf 6644129827) (lf 109963645616186) (lf 6644129827) (lf 6644129827)) (lf 14161633475) (lf 14967054545) (lf 3449251)) (node (lf 1400875) (lf 128106595131529) (lf 1612345298024710182) (lf 3309887))) (node (node (node (lf 1286289) (lf 3342701) (lf 1286289) (lf 1286289)) (lf 3959840803) (lf 14027448521) (lf 1135037413930598572)) (node (node (lf 120409073901723) (lf 16912523388) (lf 120409073901723) (lf 120409073901723)) (lf 8389107741) (lf 999920078253867210) (lf 1153058409375531192)) (node (node (lf 55528357437477) (lf 139651399532616) (lf 55528357437477) (lf 55528357437477)) (lf 117111478853827) (lf 6913040483) (lf 3244303)) (node (lf 837765199746654370) (lf 12175328519692063703115) (lf 136904835916005) (lf 3342663))) (node (node (node (lf 1695889) (lf 3252619) (lf 1695889) (lf 1695889)) (lf 12819259559) (lf 1744981) (lf 61030076833839)) (node (node (lf 6241624093) (lf 11274616849) (lf 6241624093) (lf 6241624093)) (lf 12819325087) (lf 14832853197) (lf 2089087)) (node (node (lf 1324083581899038754) (lf 136354743648356) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 4899528771) (lf 15504007331) (lf 3195173)) (node (lf 90673421238059478307651620) (lf 5167996997) (lf 61030211084331) (lf 3211601)))) (node (node (node (node (lf 1335443) (lf 3277149) (lf 1335443) (lf 1335443)) (lf 7449468967) (lf 1695823) (lf 1071986469458493610)) (node (node (lf 12013756563) (lf 3441023) (lf 12013756563) (lf 12013756563)) (lf 105016045559979) (lf 6376022087) (lf 202317522370608)) (node (node (lf 1318945) (lf 17046683665) (lf 1318945) (lf 1318945)) (lf 6644342851) (lf 8523604047) (lf 17249050873)) (node (lf 1333091880732491784) (lf 12101424440460528091144) (lf 130307497435301) (lf 3375413))) (node (node (node (lf 4899282953) (lf 3408231) (lf 4899282953) (lf 4899282953)) (lf 3288719401) (lf 14966972619) (lf 8389500973)) (node (node (lf 1269787) (lf 14228168788) (lf 1269787) (lf 1269787)) (lf 4094124077) (lf 12765561280206010400794) (lf 3080313)) (node (node (lf 15235063971) (lf 126456320278586) (lf 15235063971) (lf 15235063971)) (lf 42336097181763) (lf 17248805025) (lf 3383707)) (node (lf 10994520702001000833058) (lf 8560226109437932765320) (lf 131407277777095) (lf 3408193))) (node (node (node (lf 1417349) (lf 3408241) (lf 1417349) (lf 1417349)) (lf 12550824099) (lf 696403) (lf 1957999)) (node (node (lf 981886983818403986) (lf 1187975) (lf 981886983818403986) (lf 981886983818403986)) (lf 139100906021021) (lf 999919527894007962) (lf 208915598770236)) (node (node (lf 125905424130211) (lf 128657088397396) (lf 125905424130211) (lf 125905424130211)) (lf 125908377182403) (lf 7181492323) (lf 3375385)) (node (lf 1053944579064422562) (lf 129206375243971) (lf 136904835915945) (lf 3457353))) (node (node (node (lf 1433759) (lf 3449251) (lf 1433759) (lf 1433759)) (lf 12752191654) (lf 1531274456545771588) (lf 140203773485287)) (node (node (lf 12684861595) (lf 13422362641) (lf 12684861595) (lf 12684861595)) (lf 17114325167) (lf 139103053766869) (lf 210015244501054)) (node (node (lf 127004935774371) (lf 136354877866086) (lf 127004935774371) (lf 127004935774371)) (lf 6912811079) (lf 1876069) (lf 3227943)) (node (lf 15906218155) (lf 6241787981) (lf 13355938164705535475786) (lf 3391829)))) (node (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (lf 11879702695) (lf 7449747535) (lf 7315742821)) (node (node (lf 237589) (lf 1106053) (lf 237589) (lf 237589)) (lf 103916399583387) (lf 16711885013) (lf 202317387923504)) (node (node (lf 1335331) (lf 116559507521576) (lf 1335331) (lf 1335331)) (lf 97322144410151951708749891) (lf 14967070879) (lf 3195139)) (node (lf 128104984289445) (lf 1477224663142137864) (lf 1062975421309026468) (lf 3506485))) (node (node (node (lf 237585) (lf 3539303) (lf 237585) (lf 237585)) (lf 401449) (lf 16040845519) (lf 139104127639781)) (node (node (lf 87421711769747) (lf 15301910628) (lf 87421711769747) (lf 87421711769747)) (lf 4094124061) (lf 122610379350171) (lf 141303956185305)) (node (node (lf 12013887651) (lf 139650460008506) (lf 12013887651) (lf 12013887651)) (lf 55530505150531) (lf 17248755873) (lf 3178765)) (node (lf 129204361732267) (lf 1663051) (lf 131407143526567) (lf 3547567))) (node (node (node (lf 1679533) (lf 3506545) (lf 1679533) (lf 1679533)) (lf 169328817618980) (lf 680003) (lf 7449960495)) (node (node (lf 1946378261) (lf 14228185172) (lf 1946378261) (lf 1946378261)) (lf 138551150084252) (lf 51133398294557) (lf 141304224653533)) (node (node (lf 1026913085091496068) (lf 125358956118106) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 125908377247941) (lf 7181459491) (lf 3490073)) (node (lf 4094009387) (lf 129207314800843) (lf 128108474212521) (lf 3195211))) (node (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (lf 1531963) (lf 1531274456545656852) (lf 140203773485231)) (node (node (lf 14832378013) (lf 14630469649) (lf 14832378013) (lf 14832378013)) (lf 4228358177) (lf 14832804045) (lf 141304358887647)) (node (node (lf 11745419427) (lf 138554169589866) (lf 11745419427) (lf 11745419427)) (lf 113812943986883) (lf 59930162274341) (lf 3408169)) (node (lf 15906218149) (lf 7315628109) (lf 13355938164155175485482) (lf 3539285))))) (node (node (node (node (node (lf 141841429446660) (lf 3490135) (lf 141841429446660) (lf 141841429446660)) (lf 3288719399) (lf 14027432133) (lf 130307900137643)) (node (node (lf 1187977) (lf 3441021) (lf 1187977) (lf 1187977)) (lf 94902964506261946789871642) (lf 121510330671253) (lf 1076488969238724782)) (node (node (lf 10805829787) (lf 15436226662) (lf 10805829787) (lf 10805829787)) (lf 1441185969645944864) (lf 139103053717709) (lf 140754603065534)) (node (lf 1384489) (lf 1035937878814244998) (lf 1603340847750348836) (lf 3162411))) (node (node (node (lf 1122437) (lf 3375461) (lf 1122437) (lf 1122437)) (lf 16040452267) (lf 7449862223) (lf 59930565189709)) (node (node (lf 85771907383428) (lf 11274616837) (lf 85771907383428) (lf 85771907383428)) (lf 855787295844221098) (lf 52233044189259) (lf 1859795)) (node (node (lf 2886000675) (lf 136350717116456) (lf 2886000675) (lf 2886000675)) (lf 13624729795) (lf 1144036915530023070) (lf 3326211)) (node (lf 8560118005452542083208) (lf 128107668906183) (lf 56631493189671) (lf 3506491))) (node (node (node (lf 630813) (lf 3539307) (lf 630813) (lf 630813)) (lf 1466419) (lf 5436448841) (lf 139104127590605)) (node (node (lf 120409073885339) (lf 16643981317) (lf 120409073885339) (lf 120409073885339)) (lf 499741) (lf 122610245066907) (lf 140754200363192)) (node (node (lf 55528088969251) (lf 128656283091016) (lf 55528088969251) (lf 55528088969251)) (lf 55531042086981) (lf 1153043564894748832) (lf 3326221)) (node (lf 129204361715875) (lf 58829979607107) (lf 1044962122311188646) (lf 3342661))) (node (node (node (lf 148439304618000) (lf 3473779) (lf 148439304618000) (lf 148439304618000)) (lf 12819308723) (lf 14698569923) (lf 8523735087)) (node (node (lf 6241394717) (lf 16644104312) (lf 6241394717) (lf 6241394717)) (lf 69823216705583) (lf 12839352759550854397980) (lf 140754468700348)) (node (node (lf 56627600613411) (lf 139652607492186) (lf 56627600613411) (lf 56627600613411)) (lf 8412670172896167501956) (lf 15369789603) (lf 3277083)) (node (lf 4094009381) (lf 1053962173398212802) (lf 1117020816129196200) (lf 3440975)))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 1204359) (lf 1204359)) (lf 4228243499) (lf 15906480325) (lf 129207851638955)) (node (node (lf 10403094675) (lf 3359103) (lf 10403094675) (lf 10403094675)) (lf 11584825526706189451290) (lf 972894631594852500) (lf 7449976881)) (node (node (lf 14966579355) (lf 16644186232) (lf 14966579355) (lf 14966579355)) (lf 4765294659) (lf 6376087631) (lf 141304359002361)) (node (lf 10920688686960707141640) (lf 44535120453641) (lf 130307766132933) (lf 3309867))) (node (node (node (lf 1122439) (lf 3506533) (lf 1122439) (lf 1122439)) (lf 8781505959783715651750) (lf 14966989007) (lf 7315693645)) (node (node (lf 172041) (lf 13422362629) (lf 172041) (lf 172041)) (lf 855786745484361882) (lf 52232909905995) (lf 2039929)) (node (node (lf 11208532131) (lf 116560715481146) (lf 11208532131) (lf 11208532131)) (lf 15235375299) (lf 17248805081) (lf 3482023)) (node (lf 58827831877675) (lf 128107668971721) (lf 1612349146650951718) (lf 3326271))) (node (node (node (lf 1417361) (lf 3285391) (lf 1417361) (lf 1417361)) (lf 1532083) (lf 14027432137) (lf 1067481769849749676)) (node (node (lf 120409073868947) (lf 17046683653) (lf 120409073868947) (lf 120409073868947)) (lf 8389107757) (lf 999920078253867162) (lf 2072701)) (node (node (lf 6778331173) (lf 119860995244116) (lf 6778331173) (lf 6778331173)) (lf 125907571876035) (lf 7181475939) (lf 3260687)) (node (lf 1053937981860438178) (lf 120410416455883) (lf 128108608659657) (lf 3375433))) (node (node (node (lf 1302663) (lf 3375481) (lf 1302663) (lf 1302663)) (lf 104465954128038) (lf 51132995624981) (lf 69826438291535)) (node (node (lf 85837127663781805736280084) (lf 11275477032) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 17114325179) (lf 16980353243) (lf 69826438225983)) (node (node (lf 1324114368627269666) (lf 138553766936676) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 56629748359235) (lf 15772442819) (lf 3227941)) (node (lf 11879686315) (lf 6241755211) (lf 59930565173323) (lf 3244369)))) (node (node (node (node (lf 1597587) (lf 3342685) (lf 1597587) (lf 1597587)) (lf 7449600047) (lf 5436465227) (lf 1062978719843958954)) (node (node (lf 14161240211) (lf 3473791) (lf 14161240211) (lf 14161240211)) (lf 105016045559963) (lf 778311) (lf 1657385143260282928)) (node (node (lf 270365) (lf 17046839422) (lf 270365) (lf 270365)) (lf 5033746499) (lf 1576329145188302926) (lf 141304291885304)) (node (lf 101716168335525) (lf 12101424440460528091144) (lf 1062977070778040516) (lf 3391797))) (node (node (node (lf 9740205152083120300036) (lf 3424615) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 401455) (lf 16040714443) (lf 68726792429645)) (node (node (lf 50031738724379) (lf 14630469637) (lf 50031738724379) (lf 50031738724379)) (lf 4094124061) (lf 12765570287405265141786) (lf 3080313)) (node (node (lf 11476983971) (lf 128655343566906) (lf 11476983971) (lf 11476983971)) (lf 46734143692867) (lf 17248788697) (lf 3178761)) (node (lf 10994736874783114616866) (lf 8560262138234951729288) (lf 131407277777063) (lf 3440961))) (node (node (node (lf 1679493) (lf 3441009) (lf 1679493) (lf 1679493)) (lf 12550824083) (lf 6107603027) (lf 7449960551)) (node (node (lf 981886983952621714) (lf 11275395112) (lf 981886983952621714) (lf 981886983952621714)) (lf 103916332482716) (lf 1810525) (lf 208915598639164)) (node (node (lf 125905692565667) (lf 136353669906516) (lf 125905692565667) (lf 125905692565667)) (lf 117111747322053) (lf 6913024067) (lf 3408153)) (node (lf 1417261) (lf 129207314784459) (lf 128108608430249) (lf 3490121))) (node (node (node (lf 1695903) (lf 3473785) (lf 1695903) (lf 1695903)) (lf 12752142502) (lf 1531274456545771540) (lf 131407411994831)) (node (node (lf 14832345243) (lf 13422960712) (lf 14832345243) (lf 14832345243)) (lf 17114325151) (lf 121510733455517) (lf 1720444884026638398)) (node (node (lf 11745435815) (lf 138553901154406) (lf 11745435815) (lf 11745435815)) (lf 6912794691) (lf 59930162520133) (lf 3309863)) (node (lf 11879686309) (lf 7315529805) (lf 13355938164705535475754) (lf 3424597)))) (node (node (node (node (lf 73733) (lf 3342687) (lf 73733) (lf 73733)) (lf 12819243183) (lf 5302214727) (lf 8389501035)) (node (node (lf 5704491029) (lf 139269) (lf 5704491029) (lf 5704491029)) (lf 105015911276715) (lf 136903762026697) (lf 811091)) (node (node (lf 2617548835) (lf 119858042454056) (lf 2617548835) (lf 2617548835)) (lf 13356277955) (lf 17114587343) (lf 3219847)) (node (lf 101716168319113) (lf 114912455614661) (lf 1062977070777794724) (lf 3522869))) (node (node (node (lf 368657) (lf 3359083) (lf 368657) (lf 368657)) (lf 97318524526761) (lf 8781650092566125297862) (lf 130307900350669)) (node (node (lf 102815008792731) (lf 15435874309) (lf 102815008792731) (lf 102815008792731)) (lf 8389107771) (lf 121510733439179) (lf 141303956185273)) (node (node (lf 15235113123) (lf 116561655005256) (lf 15235113123) (lf 15235113123)) (lf 55531042021443) (lf 1153043565163249872) (lf 3195149)) (node (lf 102815948431523) (lf 50032947060803) (lf 127008828350631) (lf 3391811))) (node (node (node (lf 918828892453732484) (lf 3539313) (lf 918828892453732484) (lf 918828892453732484)) (lf 169328817618964) (lf 6107586627) (lf 8523735143)) (node (node (lf 4093878299) (lf 14630838362) (lf 4093878299) (lf 4093878299)) (lf 1564735) (lf 68725718605901) (lf 141304224653501)) (node (node (lf 1026915284114751620) (lf 126458467762266) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 7822338331541218279556) (lf 106993846205060452603936802) (lf 3522841)) (node (lf 7315234859) (lf 129207314768067) (lf 136904835670185) (lf 3244363))) (node (node (node (lf 139273) (lf 3219847) (lf 139273) (lf 139273)) (lf 33539064487979) (lf 119311307530437) (lf 140203773452495)) (node (node (lf 12684861589) (lf 14630920282) (lf 12684861589) (lf 12684861589)) (lf 4228259873) (lf 16980353237) (lf 141304358887615)) (node (node (lf 127005338427555) (lf 139653681234026) (lf 127005338427555) (lf 127005338427555)) (lf 127007083520195) (lf 1603340847750594628) (lf 3424553)) (node (lf 15906349229) (lf 14027432139) (lf 131407546245323) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p2313934 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6cc25984b1016e0f1c1e089b08def0b8c37b4b0f90fa1f6a16dc32108020d9216cc2db00b20b62586c461099d2c2e0bd81a8961327c41f04b07881a0d7a582c40d06c92c0e2b0859a960300d405949c589f6271257fc3810b852b96572879695fb1adc57b8a968fab216c3ea4afb8c36165a57cc4ff06b6124a57bca5f10e12bd60fd805e95e7197c3984af18ad2170a577c8270cbe1cd444786fa95db058c1394aeb8e6a1ffc24c4ae98da62b9e528888095cb22143be4abd94b60992559ca250931200e43a8802952b273c24c4a3d91221ffa50dca13104d0bf645f8ad7117508ce22085448003000446382fd119e008c01086b510e21cac3cb882904c2099451e82470d420ac416488ab11961c44119475d8aaa1cc61ba85a885fb000446380230042007c35a886f10e221e439a872b0e62223c3cb87f50eba2a5c05988b304c2099412382fd0dea1bcc28888b708c2197c32c86ad117e15a446149f788c21ab240cc5630d591f5e11e81948f03106c559475390fa2062394c0670e521d4a17fc2bf0515062e41988910f9d00060c580010046008424e88b3152e1fe43fd872f0e6220b43ce826504c20ac416482b3048e1a8446588ab046722840128023003a27dc37286e701ee186c208805f0b0a192445d40018002045401280230042007c3648ac304f222bc453823d032a1df43c1872b0e621e5c3fa87d704ca0e7416484411196152426b84ff08fa22ca000c01f004202cc3ad872f0faa1e0401280230d922b0c13c88af114e286c1cc8191032a08cc1ba800083171c5438988cb119e2af40118021003e0b241328a950f2e0b7c17182ff0e5622ac3be824f04e209dc13c816303152af638a88cb05922af2571c6a90c252b86351847895bf19bc3784add819e0aba3c2c7330f091dfe43a877e95b729444134ad994ce284256bc0250046291256ac35b0b2d2b4e4c6879895a326343fb4acf86ea2b3632f8acb8a9a16a2564c54d0b592b1e2a6865f0b552b160bd85c493c3093c4f04ac3804a008c00f86c90d8a09e42e985d9114e22fc45d823d0a9a06542c18ac1955e1df255fc67f0e092af60118021003e02cc1328abb95621d5a55cc22900f52ade1b485a8956b2ac43da4ab3883a1bc2558c8850f2d2abe4428828955b20843ae4aab8d662aa639688728ec321f43b04aa780ce02ec3a58aa590fe1d8a551c62d141d2a8635a8a530de92a7e24c84250de12a7633286f095371cd444786f48317062c4534a958046008416482650f2a1e5c54a879895331e04181872f0f712a5e012802115192a5639a872b0e5a223c3da88870de60c0c34786d493ef228400e89f695271ad44388a918e561e5c1324a8f8d6a155443b89e70b552a3622a847895170ae436b4a898f360644543c72f0f012a16324805e95071b5c540c87114ff22144414a7d94a21e524f9c9f3111d287e0128021143d29ee32f86f29487290c3c04a798caa1712537c46114dd29de3958a7590e21ad2539c2b3051129c61ef84d494df13ac267479f8e661e7a536c6b710e222143cb826094d711e4534c7310ff5299e23c8a65905a216c3fc4a638ff62986410879c94bf22143fa4a5d94a21f3a52dc9dd0f35296632f8a578d7629563798a5390de2946448888e949f16a4526ca1310dd292e4f586b6949321cc523c87510ad29162a685829487216c43b49f78dce0ab43728505082227da520c9a7111d28fe44d801d113f094c128801a8003227c000806702de1d343bac86d0ee928f601180210492098251dc2890f431cd43d04a399142226c17682eb00f528de1ad83ba946b0e64519ca2d0f0528c62e686c4945f19943794a2d8e621f5a515c63d0dc928a624f86c4944f0de424c84270b51289640188751129288e22d850f06f21262510c4d70961287e22b8478943b1adc4f4c9e90f2d286e012801f073210641ce4a1986f2155433585a88f1b1d9c427878c942f092415f825c942b1e54509c891106528461a28582941f15342c04a0d8c6618d402549f1880627c2505c2050369282618883ed07920d2c3e0c7db10fa1f02503c59b0b32103c1af49fd887627f2502c1cb0c31280e2a7861d0bed28062a786250be927fe440883f912220fa4fec22d00f527ee2b6801a93f310144fbc1f500bd27d60e282ae93e722443bd49f1880a1b8a4f7c6ab0536133a4f6c5670d5927ae41489e9910a21c24f3c85b1071264e4c9800693cb050c2ce49e3819e133a4f0c2ef0551277e1b4843e93bb1cbc41649cf939e1ffa4edc149135d2766177870c93af093c15449d58c161c1a4e9c5690d591c7638e800693a31cac3fa8476939f1cd43f949cd8b3a165c2ed815a9397028412f49c98b56271e0b18276935f001c0a889ae938b13e402f49c385aa26724e0c6130c3207fc202805e937f1c3c38449bd8e9626ee025871f0e7d26e632b85aa936f1c6c38c8006936b15bc1ef8616936715bc2b8801a9363001c4d7c04b0e3221f439e49ad800e1fac43e87189347019c22489a30e9126ae12782a693531c3c38349a78e6a269643786b0934721f43f549a186d212624cfc2ef054d2676322864300bd266e1ee8523099926663548986932f18b44cac2c90da90df61be83d90661264e033871d10fe1d2a4c8c74b00cd263e369898d8e5a221a4c5c861112221ba4c4c325064218424c3c17b0b8d) (q (ReplayFast.packedGroup 6 0xbbc479865500fa228435b887110ee21cc442885b10ea20a43fa879710c6216441c87b716f211d45068907149e240c2a68347067e1a942d5824d000e1c845ae886d056a1d34181820700cd293e035804f009a01b4343863d05ae1b92506c6550cea1d8c4818a0d11de08f434a8be10605283604580870ba205ec0d287db82862d023b1c90b0c3a29dc5bf474b8ba2165a39fc74d00cd1cf626b84ff1786244a2f9c3750503293c35840df91fe116c03e88a109ae0a0448b86b710e221cc437888510ea22443fa88831016218c44a87ff096212cc37886f50932085c212831700ce1d2c43f87630e7e1f742f988fb09fe244c36986d701be28322f9cb7908ea03741f680b907960a142f986a48503135c35b8871110a1fd414084ff11f62e8c5bc428191fe116c43788910ffe1264438888510c6202c441807d1142135c48986d30dae12c425983f10562037c0f5841f062e02d4025873d13c221f447987190fb60a0400383cb0aba1a925ffc37517f312644028bf590b620e42d4460b85de182a5f9c61f0da52dee00b80cf16f527ee1d988f693ab093c356472d93fe17da305c9d50e5601ac034804f009a1c3412782a705521cb40698bad002a182c356472d8982033c39686ac8b6b0d542cb85b50661275637089b3809e013416e472f8c5a15fa396c06d00d6235445289fb13661a1a305c60b039d1cae5f98bf500d2013c02682dd0e5623cc4f0824f05de12f40698bad002a14ac035804f0d5a0a9c4ea81ce8e572fd448982c917f2243c39784d71516092444188870e561cb43da8799093a14ac364827904be23bc11e80ad06152ff6316890297f7186c2cc4bf9962a2fd44898bf789ae2c6a541ca830d6d2fd627f872e97e71cbc036806909d6149a59ac6b30c5a2cd25f8ca1311012fbe3498bed911e2fae448885297d32b9c36b4be795ce1bc25f2c2b911e52f8e32b85550b512f86158861b0dc92f7e16f86950caa1c1a5eecbbd0d592f6e0a78a0e97b3290437849d793ae23ca5ebc2a911e52f562e6868a97a7186c2bf4bd1814209825e7c895106f21d441b4bcd81422c7658e86b697972024430888f09621a9437883bd0a9617cc32a861112152f2632f8659178f241c4858bc58ad218425e1c6b710e22f06395888316352efe02788a50266056a5dec015002e15ca5ddc801110a218a5dcc45506ea0d144e7c499139e11d25d7c08d010e01b446a8051114a0e241b283b493f72354452856b13f51cbe47d84d70a521cbc5d74bb390e21cac3fa8b328e5f14ac36488fb0a1a135c295872e8e6b11542ec85cd11ee241c1ba8a9516f11cbe22a80a116f21fcc3fa87f90e6a1cac39787ff0efa20b413c88ef0d8a2ecc24c4bb7829e09925d9cbb3120e174c2e688f712062ed601a814f0fad2ece1b4808d010e0dd447b85d90766240c199814f14892ec651e886e975f243c0508b2396462de25d6c069009a2eae04b80d29753013c02682ef05ad2e9e0568304974b08f434a4ad995b212745d1c0a111f52e8626b86e2973f128447b4b9d8a3615125cdc61d0b012e6622a847495b3128456c4b978dc6244a5cac08b010e2e4e13c8b0a972319643784b8f8caa1bc256cc8f712161c7c56c8b56971b0b7c37a4b8b8a1a19543824b8984f209ca56cc54f08aa0d1456c474985621baa38dc71b0e92019a4c5c6a513161ada5c3c1810b952e160c085c6970713bc3734b7d96fa2e0638f890b16ff153c2c04b7d8c3a242a5bdc3e309a91616485861d0b092de622a84768b0b1614487871f1216153c5bbca4b0b012dd6597834514cd1616485861d0b092dc62b986ac8b0b026c38f890b0a9e16123ddc899060a1cce39987ba96ab19a42d445858942127447b88fb08aa0d1453385848e3f242c38f872b106a29dc4878b7116a92dbe32c86f296ab153c0a18b6f16a92dce11e819296e329dc487814f04f223ba5b7c08b010e068c0d581630baa26e4483498d931a20aa5a2c08b010e2d1253bca770e3d2db633485aa96d708f4185418983120c0a5b4c3430afd2d9e22e89b696cb193c3754b638b6e09da5b0c61b0dd52d7e31286d48c4f153c31383470afd2d76450807d013e26c238fc71f16ab053c4774b5385de23ca523ca470eb11c7e0a1808b010e2d4c483871f121e17545aa471f9052242c38f8b5b8a9e2d6630e857e8e3f2d4c48387970286022c043817b034a175c47b86bb06860ce4439814902a21cb43db88a100fa001c38c871b0e7a012c08b809d058e097c182824716751c7638f833f0e3926f64de806696ab05ec0d24b539216153c30e86571052050c2bf8b55121e1ac44378735106616ac08f8b5296ab2d5447b834516af127447d4b558116021c2ef8b4496a72284358886f10e61cd4396883310ae16ac2d486930d2a0c3c20c8b47040e01f44c84b518bfa17dc1f883c8934f269c4194b4f813a097a5a6c0a115192d2e0b68b498ee62d1e38f871c968b09e40d54b4385de09da5a0c2490566097259fc1430c36283a59ec37511ed2cee16f8276967302841324b378e7a012a59ac98f10e52cce22a8b31814211da597c3450afd2cb616f82a696570284594ca670afd2c9e1ba8498964b18943694b2394ee1fd258ecb1d10f12c860508b1f91162c76534847696370b2436b4b198c3e2c5e3698b1594ee220a589c3450afe299423a4b11835e) (ReplayFast.packedGroup 6 0x2dea38cc0230e31315e2a68c569923195c3ae4c6180663182631c5cf18c530ce1288c3282a7008c0a9434b804a0d2a504c02514110d260128348889302142244037803e00da5cac1f1192107be04581ee960f00b45834b058baa2e52505c02d16090e260198388870b00cc1c2438780660e1a1b1c02d06c511460468450814f00a405340a9805202a2121c08b0485091604582448237022408d4039805e00e201dc02f007507660ec8a0a93fb00cc4fe435f805a0d7a055c02901550906045824082c300ac0b04185806206121b2c02d06c90d86016836086cf00b41b3415f8056057a0aec02b02b9056e015815a9883100462042db805a0b6a66bc5db0d951c662a685570ab2001c0a9871910fa1daa0f7c1ef048133561278c6a99a7017416e4cd187ba1332667c3dd0c2d3336251853e99972fb43794cc987ba1842663c3dd0ad219dc3084cc587ba10fa422c85b108932ee65d86b49987058c1b485c6998321bc5288b908f3321d43cc4cbf88b62aca65ec511129d210644288409977220c4384cb9821e0aa265bc61b0d2932d60e182a6996703ac36b4cb183ea073a657c1e904b932b616886d699570274168825e995303ac12f4745809620743a24ca78a22329622d84989947186c2ce4ca18c3e1b5264fc2b118e932765c88c9b95ce2fca64cc54d12a12b8e57182a68f8b21b43e24c978136097a64ac7ed0f8721fc3e14c938c3a2552648c13102bd323e09c8137054d32361b485c299172fb434a4c8995ce1b52643c2b11107221444186d4990b19d43864c838caa1c32640c44f0a8131fe33486f098fb072c1534c7b8a1a1bc263cc61f12a92fae2ed86c690672fac4194c7788b6253a63ac6950daa29fc42a4c7386b2165a638c2af054e03d44e04c6f8c361a72326c63d0c25192e325805d0c992f7604b8bdc8f9321f43e44c6d8b02161c2a8834898d705ec1374c6980b601643274c6788c213d43738b0d18cb13340ff80f513e2017a631c5610702171a5c2c56d17092fd63508bf50de52eae12786ad054e0ab41768baa98c30bb44fe4c5f8a12141c02f4c5d8a06141402f4c5b8832126262cc05b00ba0b5a62bc6b3149a16b262ac2b9126d281e503802d0b352c4e2a68b1298a7091c356486390c61a92628c1550b312ae60188ab8989f0bbc61a4c4d805200b42474c4b85ee1c22621c14f18862f6a624c8e700f50cb626784d1065a0f8a623c54d0a9e25ca622c0f509a5310e52d825c98830c841f14a1b8b52286c2bf4bbb8d4a2eec24c4c3f805200b42484c3d84920972532c47514ca160a61dc70f0e09263e11e869c905715fc4c7882a93f70234043836906ea27ea61cc54d0e5d30de545888b8142222c5348b789663115461747f588aa20d444287f5166130d612782769867060413b4c3181be13bc48984eb11f6115426b8c2f96621fde3fb8875185b221c58d4c258c5a3092615c8750fed30a615286ac984f1c4c60f4c25868a308e23a8c21931e1fda60fc6750e09307643a882a983713bc06f4c19900612623acc8750eb12fd65fa8896982f18b45668bf10da5305644387d390ea1f4a307c60f055d300e32f8659120e15a4485489f8cae16a23ffc8a511aa227a36ec069009a093c305c25301a1142e2a6862d165d0a1632a861281bf1cac0468089009a014426b88ff01be182c28585470ffe300c37086dd122e0a144874c138cbe2f62305c4ff0c15304648386691215303e47785df07712f2632a8bc8911f2f3c378460b8c16037c47f872b011a022426b8547181e223c4874c0f8c16240c4898bc789ae2cd2447c45b1226240c02780510e26194c48b862d0a221b4c44088911012223c25886f117220ef432a865f178d303632a86f290e70b7c137482d8b9a1712305c72b011a037c044882d0a8e244c26b8873122e1c4c305890f11e626ce58a8a8a90e720b44d9887298132834483487391fe1444416891309ae21cc5e0889297af1ad448749d785be0b8c4eb487380d601a4027804d0dea0b7c17188f3049e0a9c15480d3175a005440c81ce850b1ac4288845b10e221cc437888510ea2244405889505092f2e5d886ba905b037c395882d1812243c60686dd0dc223fc26b891709fe23ec22b86b110e221cc437888510ea224440588950a220a165e584b30dea091c05a82df050a2f5a606c0df0e56302e04680890a8d28de0468087146d302606f872b011a02246014c07847a1a6a602c8970d36216642d885898071c542a34c018e2a1b125d1c693171f2aac42b4b5d86662b663588af708e929861c88194905b022404687ff8e22151a3fdc7fb14c2097a39ac2e30de5037e29b88ff0e56135c22d80df121e127425088fb11ee1cd4481834508ea1fcc3fc889110b61ffc4048833111e20b45ae89170a2212642588bb906d20ef44838b8f15b215a42e185d511de184430d8b7d829e161a5aec7050caa29dc4838b5386ea2b2a53bc67516f9293e30e8b7e941b197c1ba882995661bc239ac0df121e127425088f711f623fc22d84d71052245c28880a116f21cd43f988910ffe223c24c836906ea241c2b08839971e170a414c53701be243c24e872b0e1223ec3a68b528f2f005400c846a8e9b135c0508b790ff620843ce82b30e7b092412f40df91fe116c29b872b009a014426b80df0a22143c48b873d11f6142c382870905be))) (q (ReplayFast.packedGroup 6 0x1ad4438887715621f5412f809b09220ccc1ad8dc5873a23d26e1c5690b8937061ad84889b7f30f415d8dbd828a26c26ddc355091136e615d8db78e4e1d9c05d4db5943a0aea6d7c249057e36cc517889511261e6453f87a31ad20aec545828b09c636bc3b08b369b67092415f87430e361d9c6d98a8b0daa138c2728b3714770aec0ef8a3b0f2936ce124888711021e643d08daf051536c605182629b5f35a405d4dad93ce1da254fc515153d2ace28a8ab315bd36ae0db828e9b53092415f89ca86771c6c19d89909b4f2cdc19f89b69b4b15a42e54da3813e02ca6d0c7331a21367e37386e50c92271219dcb3706762d1a6cec7dd1321366e21284989b33154c2a88b4688b311645a34d978666166a6cac5630b31364e09b81cc9b231fec5bc4d8f84a2094c4304d8d8cb225ea6c5c07f010606526c4c0b5099d361e10582150319361618a88069b0702d4145433b88b20cec23a4d8195521e926bfc3330b3935f615886e6954f0a2c55382889af715a43094d79868a161a3c6c0bb0f1a06da6bbc8bd0c7a19644624d758cb225aa6b9c34508f935c622c855b0f2535be2b881c10c2535b60518b789ad711543c94d6984920af46b3c0a304bd3596009800f0061358e01a81929ac317dc1f885fc9a6f166c2cb812f1a6d357e5528789036e357605d828e9ab71e244c84d598ac619042ce4d57806a0e726aac2530131354e2a885531aa319944c94d4f829e287461e4d4d955e2df2553c211154d319637386e318ca133a633c99d0dc9311627a86e70dc607fc2308c3f18ce311431e864700be03d407f84d30922352e21a8c40988b13d437386e303fe118461f8c67188a03fc02f89f109a6023c4754c4583fe118427a8c3f091a124424f840f06c2017c1908c449a9307ec0ad4d478ab2264a15dc249057511c6130869f08e2160a6a2c1310b39350e2e68b029a8311644db4d3f920a26f269ec45f100d34ee3348bd89a73166c2cb8d3783fa056a69acd11124d0aee15d8d3382960972698c1950326047c0b74d2f8c7a34bc62f86e29a5f19242b186e503f607cc2ce86130c2e0d5421b8b089a5b0084011826095d72bac4374d2b8666050c5814d298e662262693c55517fd34962aa8669100e224c3784d23825e2e142e28d2188760e1268fc5610b9a170a68ec2351379346e2318355066134662b085969a2f0b9c4de4d15943a21f2689c54f100d344611e83029a1f0ac461e4d0d85c2264a685c5d30d8934260b48167132523fe47f8013001e004440e47c78696001c3e34d078d4a1e7c43e4d058d6625b2681c249100d3406359896299ff1ef441f8b110bed33ce67980b899fb058c0c94cfb84a2061267cc807112533de3df8a69166533d61a384748fbf1c843ef4cf18aa233c2679caa5132133c62a9899299df0b8c37a487d856621f2676c1bd0c2933ae0e58c7099d3043c0694ce7806a0652672c22704560502671c17f0b95338603c843519bf186443581cc99bb10e41c44b6d8aaa2db2474c8e919b725fc312897099b325fc4bc8b958cae17d2475c10f01a123a64bf88e112e1239e2c2890291cb311c312857e91c7216c41288e18a9e15fa46fc4630ade1ab246ec56b0b85236e30f862d12d52366493893911a625b246bc48f0202122246ac2bf0da9234e15f862d110a233656986d4917300c413a48a580b6034244ec0330062172a44dc61110d6194a434c13110d122462b186130b3204f44344885829e285a43fc46107be0f5c25d8361091121f6124814f04b921d61ef833090db1764365486b8c2207d430c486983e2056a433c9890ac60d741f08610803722d400d4865919a2192431c8c910c52186468886090b7231442d484f9162213a424c8c11091209645e8824904722a44114821915a208240ec8b9103901ee452807a90272294409480f9146203a017c027005d1ec600e87b0843700ac5ca41ef843607ba01cc027007100ee013803a806f01fc01b407b913a01ea009c01300f50046008807a801f003c03d401b91ba006a432c8e90035218e473801a90c323ac00d485b91ca006a427c8db00352126471801a904b238400d482391ae006a410c8d90035207646f801a9027235400d480f91a6006a038c071003501be037801a806700cc00d40318062006a017c02f00351ec644d801a80e701cc00d404b8f62012a003c7b1000d1ebe3d887ae8ef31ec43bc4067903a019a392c81d0e491f8640e87e08e87213c3a14727909e1c9a391c84f0e451d4643687508e4321b4390476f90da1dba39dc86d0e75157e43f855e901721fc424480990fe204a3eec87f0fb91e2643f87888edb21fc3b647ab90fa1eaa3c3c87d0f0d1e4e43a8792900f2214431431d910a0c723f4c88510151e8e44287a28f2322443c8474f91221d3a3dec891101107b63de81ec8f531ef43d4475f8f7a1d7a3f3c821101d1f9641088068853216c214421990b60862352c86b0d491efe43486a48f272194352479190c21a923b4c8670d49157e411855e8ea320942af44298fd210a23a7c7e508511d1e3f38428863b1efc18e42198f2608620f6c79103d903be3b480ee80cf1d4403347438e9e019a025c74700951d063a0804a8e4f1d0c02540078e4e001a392c725000d1c8e39180068e431c840034a058ae228122dac56b0b69286e2a68a1a97bb02545ee4b7b88d2) (q (ReplayFast.packedGroup 6 0x2232519c249057e29fc3d18a8b1952357a46cc2bf049209f43ca879f0f422944446887b0dea1bc45c88a8b0daa37b435986550cca25ec30d8633118e243446c85631a2e03846f8436b857e092413e8d2d04be026c749836b0dea22544498aa914fe1e8c3598a8b0daa0a24145890d11b2258c26b8ca909be186c30f81ad09561234249897b1b7e1e4c353846306ba155c30b861312ea19dc1f0436b84920afc12f809b057634b4236827d146622544498897155229fc3598a8b121a23644b184d709be124c1ad836b1291379e03f8083121a32ae3598a43032528ce378866517220b9c50b81450576092415f8d2d1956390422d8a33110e220455487bd0d66243439f8d170e42137c6f34a33849232ac332865f0caa0b9c15f825f01360aec6968a8b09ae137c24684931a7e1a9c2328463005a227415d82e7049234b469f82df18650e5e51983969c830b9c4b188fd0d6637bc43887a31abd360613e8d811c8224a438a8ea10a1a3a6c25085111d4a247a754c47914d21efa74dc50d0e2a09f474d8511123d3a9e11b83029d43092417182b30dea22543cc8ea1093a272c48e4ea185660b8c12486f511321ccc44a879904be0c1404d8115085e028448e442f8e2a13fc24985490a8610bc20386c50752114274fc455123939066c082491cb63a7c48882e30566390274fc50d04fa1c5475084a11d3e3a9627786e30dce31640ff82d701ea03ec26885451d4710ac2284ea18e2a143413e8e9b1d3f092428a851111fa0b8c1598e2b0f6e1ed43d987990f46294461e825f05760a2c74186f3028a03744c886591abd3a762ab88069d3713bc2a186e30dce3a6607d8e9783fe0b5a74ac3a3063e0d82749c46109d61232748c32708660e12733c8371006399a747c5d90d89293e0a78a4e9c03298c23c4df98de22e4432f89729b030924700892911da249c17182b314823a0c3798a2f0caa196432f8925124615a46fc89210c7a184c0d682891b021aca6fcc2b304921acc4388ab10f462d04144814902a237e2746c7eb08913a2e5ad8e7195b62e42700ce011ce139067208e2a9d1327743b44e8790b21a4a742c08501061a6a741c2e71d03199c3794a858c8e2a1273fc34516b539f66c5814f120139ee1a083929817158c31e802b005a1672395c72b181539be014802d116a13fc249472b8112023439585489c0338047378e1a9c03380472d4e7989fe1b9a73bc555100d39d6224804b0fe136c612482bd1b6139ce6b489b09ce30924738890d12920b8c159823d006a39a43db87b50f661dfc3cc87a314a206540c982bb051228bc3798145042a37da738c6b31cdf21ec3998e2c9cb70b8c7158d290de9380612482e31c021acc4868e6905663902700c50d10e221bc5588a510de6195432c865f0a22092413e8e5b1cde3804727887d12a139be43e895c9cb7092413e8e6f1c02393c4aa8e5b12a539be4b08e5b12bd380624d8e0095f3126c57c4e6d814211e2735c49b09d611846e04e69856634d2733c3751ccb16a434f8498980b199c11a8c049c1309447044e63841608540c94e618c561b52602cc050de5397e2e685989cbb15640b385aa9cb715a431e85cf1c42184a72cc32118db10041b047c38f8626ec0a68c6c9caf38142484de58b9e379272ac9cb12b535fe0a18d7e9ca71acc4388ab11ca30924727c2b3139539361b68e3a9c9715344bc4e4988c213d42464e478cb62642722c4db09c613946db4dcd825a3732721c79904bd36e63a2878f057e09246dc436b85ce09247178cab142e37bc40a8741028a1114390836b078539063db87b50f661e643d18a51057630f41448a2f0de605141088df7932219646fb4e3f8802134a71ac5990b3a17641af4ad395a62a2a6dcca171b7238d271ec35b091d38ee22e84989c7308e431a86949c6f008401182629af706b432a8667036e1e3c3a289091af624123e7ca3d0f9d38d61478145036d38ce22d88069c63115424c4e2f969e0aec4dd4e2d85c638ae1598d109c5323ac2694e27893e3702707ce0f099938965408a8a9c47167443486169c4321a42cc4e1f88d210a612986ac878726ec59b8991136e19941e184289c3b25ec2a7896c9c371acc4c04e19888e18843494e1784a238562b886ac9c2712cc1f784b69c2300d41cc4e0f821e134a706c1830b95382e18d84989c1305f41374e0792d22bc44b54e0581e6023c0534e038f461ed2700c46109ea30fc244848d161a133404d80f3011e0344190840104be01dc03482b107c626743754ca9849232a26ffc3fd13612a9e1248aa69bfb18f43754ca9857a32a26fdc3fd137537e64c88df78f1206da6fac63d0b392d3e12482bd169d37ce43b89e70b5d37c614781ad0c250b0616086d503be0a226f7c2e7132137b61608deb8c6a1b526f4c0a50209224644886ac9bcf0efc2584ddd84920afc26d8ddc9bcb158456a4de38a2619945ec4de195ce1bd26efc65f12a5377654588871bb71e644e54ae5842608240c94a3b84920afc54586d507fa28ec40a80e101d60a2c12f87990f492aee12482bf15161b541fe8ae5102a039c0758cab157602ca40ac4e70e4e2052572c14b0576079457281949bb303ac6ebca1d04bd375600888229ba700444314a3b849228ea6e8c98d0da9373e33489749b9b17c40db4dcb86b6167a6e4c95708c212326e3c07f010a) (ReplayFast.packedGroup 6 0x3afe0fd8ebe9d87115405087fb08f13b0618f83889d7f03d416e4ebd83ea0ab275dc14f12553ae615481f3055d3ade08385409d6b083409381b49d670b240a78e409d63152c3538dab0afd3abe2a786590afe3ab65d28eab955e2152744c54f1d12293a3e1c4490f861fb2752c2cd022e0c2a750c0b9096d391636a86d3059a0b2c1fa8e749c8330743cc8e378b023896350825c90ff118474984eb1c0a133c43f84d2885f13fc37186e703fe10bc02f840b021714fc2a4810b023510be07d80ff085d0d261f683489c43154c12587929bef2bb42d64639859e18e436a4dc98aa6092c4034c178c5a153432f8df70de6372471085a91436305c41a8837004a0fe45578a7f10ae283c36a8e850d2603b40f38b370f021c6a710c65f1bee1bc42a6862d1c42215c42a8c1d14fe283c36a849504b21e4a710c65f1bee1bc421183750de637242a6862d1d0a1a4c38d87eb1c4215fc4ee88890da60fd42244e2188460fcc2244df78c5a37be4498de794fe26526e4c65f0c5a084c1048ac7106720cc34a4a6394c611da6e3c67f0e1937162b5856d10b536e621189909b6b05ec13c81a6937315544dc4db38b22164c2094cdf8d52337a6d8c51315bd36be014802d092536ae1998488982b1e4460a4d81810a01fc6e24d7b8a2a2b7a68bc51112b9301622b84b297f714444b24abb89fe13ac4b2412d9b020cd4171812c912328ec144412d91da0afc124812d1576249c44886f51d061bcc51786550cb2197c492892317f6221c44087990f420a24145874300ce1d9c3c78a3b1b62144405d4bfb8ad20afc36a861b0c5a248430985cd1c41224645388ed057e09244484abb825a2c5445388ed151637b427184e513762aac44a8e83145e2642519c0a11bad23664f4825e9123224c53f87a3151637b4722828a825b229c47682bf049224745198927025a23644498e830de628bc32a86590cbe24944918891110e22043cc87a10512019c3c78a17147704840ed81b6912315a445388ed057e1b546d5861b0c5a247c49084610b9a2242096c8a711da0afc124812d0de928ce45388ed14661bd446c8a7494670afc124812d912a224c3cc8a7f0f462a2c36a8ded05120a2c319862d01c21d1440a877109561e4c096815304b920a6332837110510f0e0928152866b360419a8e5b05c60f0a46cc2bf049229fc3d18a8b0daa37b46d5828b0c6617b60708814878717b41e18001057e092446c8db30786000451d8795146528ee54584db180928ce6d483c291b301942898dae878700041e185ed91a60afc48085ed120a173471687b70f6a15843cc8a7f142e1b540a18bfa8bdb197c6658e8487870afc12485ed1b660f0a2f6c513145e2b9c51d43bf8f4a22541df43c38a2228ea1b5c62d0d390cd66c0836b11b214441e185ed121a231c519888711021e645288c05142e3a0c5178957028a0cd44c84a338786345c2f6c511057e092455d88870f32285c0a285ed0a2a28ca55dc90d118e2aec28a8e409577243446389570936252401a8aba91b323641e1890d118e0afc1248d7b0a2636ac6d9c88711021e643d08a51142e0aec1448e830de605146fb4dab8a260afc1248a8b1bda12a426f84e1051626ec3d4899111323a0a6bdc3c3121a231c15f824912c635ec44388810f32301412f895701363a4a6bdc3c31a2f243446382bf049228ec6028c158f2a272a602ca511d0628bc6d94a5d8c5a1a4a46cc3c3121a231c46c879f111a2a2c6f68a5d12c6144c6f34a5d89ae2434463850d14ba14547124a5d92ae37247028b0c91b30f0c15f85110492097c04d89631d2617b64e5895687870afc12486b310e221dc4378a7f15621e8c42c8a5115161b546f68e3704ba3a0c654861b0c66187c0a283c305121bcc32f8d7a878732a412482bf1c6e1bbc7428b371b721e1c2548daa877f0a242f686f286d7360415f824906d60efc37a889511261dfc3cc8aa914fe1e8c54586d51bda0a2414586330c3e30121dfc3c311b2285c0a283bf0936252401a8a330cca11141b886f114ba0e6a519c2e7121a37bc19ac73f121a231c15f849b129238bc3908633088e0cd436a8c151aad0f0e15f82490d66353c6da88d910e221bc71b8a1714fe29440a18a8b0daa1bd43788b911d06135c654861b0c66197c3328d171a7e24244808a330ad20f0c2ce847f1b8d30160708249057e38dc50b86b3028a24344dd8b370fda1e1c0db8065046a30141068e9b9ac6112268bc6650576092469682bf0d6621c453f8a8b0daa32a43198d1686d70dac6c04e41951637b4712c4e509c6345a6f3c4df09c2345a1b5c2bf0492236469682bb06d60efc37a889511262aa453f87a30d662a2c145890d1c8a255a1dfcde708b60f0c1df889511262aa453f86b31516136c4ab43c3921a23e435984db1c490efe3788665142e051415d82491a5a234c6f783c30d66255c6b484db1a2e2d1c54583bf0abf22043de84b087871bc43328def0cbe2e441738249057e34b4438887714fe201c54586d50abe0c6c65484df0d1a0f0a6f3c2e70576092469682bf1bce22544498aa914fe1e8c3598a8b0daa24344ab84e509c6187c6dc4de785ce1bc45c88e410cbe28ca575c45515d528ce50b8145057624346f386b302de21c451987729c831bc43328b9105ce285c0a282bb1bde28cc43886b31be336a44ab4d5f8f52)))) (q (q (ReplayFast.packedGroup 6 0x3bc430d859d0a96158c46286570b56058c0c482769de3003400580091e2e208c359887710b221c453f823d1ea21a5432b885b18163bc27a8c00d0016002478b8823047a0b24359886510ee302c42c8f509ebb0b244324f5b830a09da0c4c87b0e6621bc528887115620b7c37988d105de22b4159818916813d4646286570d293c5e006800900163c5c42486b510e221dc437884113ce3d4415882c9058a0b1c1598865181623142aa86570b560034004800b109223142aa882114a2228c00e85a91eba3d6c0938d610bfa2cdc20f871a9eb7061c7ad877302d93d7610880550016080c10981cf0de6267c4684f5b914600743c489bb1d6a35827a8c6b510f61ccc43b89e710e22ac4006800900163c5c4248187005a00740158f510c3616742cf854b0ac6177446288b10cae16a42d5836f1eae2d2c7aac2131ea93d66451801d13613d5e094811f04b93d5610383029ea708345a54f518d6a21dc4f3885910e22104558800d0012002c78b8849030e228c00e8cbb10ca302c46286570aaa2e8c34a85f50bee16ac11b823b024e05b43ba83eb0f161d045a78eb49e2f00b40158f169beb158c6fa4f4f866e26c276bc00d0016002476b407b8a3e01ea76bc61f0c5a3b5c42d856311790cee28f833a9e9b042408d4f4b89b61b5a7a4c45709b611da699c2c51a650786162825d03c20c0a7a3c1c9055d3d163b781529e87108c2d44bc197821ed27a0c2230c2535de016802b1aed3cfe0e482f1055d3cf626b85429e770b241814f39839e0ab26dec14b1b79359e1638d669e6f14541b8849897632ec45934f358a9a2122799c5d50d953cc619f87209e5f2d1c6dc4ecf859228ca737c46d00aa014c27f8e6f0e221b9c38282d71d9e1c242a282f105e610c403d4f2d84be1e646164d9181423642795c00d0016002415882c910ca3ca638a86e68ff7053c3fd4f278cb2280a792c63716fa3c8e1fc86d29e43088c0e74deb859e37aa78fc34307ea0e4a78ec447137900a6016802909ea3c6e23084909e3315ec4034f178ba22c0a78ac4a111620d147614f11801a002c004801b093a39ba787c4e30da53b86106871a8d230c441e44211801a002c004869110c63b841238f0f116a3c4410886e71e270ac451942119e1e22d412788ad1dc21c4410888d09e233c3c45a800d0016002434888631dc2028435d8af71e193c3e77086ab005a00a427f84909e1b0034005800909ae13bc40e845708ed039618480e506053c2e38887049e130fcc1fa8b989e0f3c1418280e701c62de2782c0ed01d22de26bbc8bd1aee167277fc29903993b86006800b0012219477f8ee0905314544144f038a361c2277fc00d001600243488863162a3bfc46a4f01857e32ea77fc6a91daf00b40158ed684230acc1084efd82a20b1412e4efb85c63b8277cc1c90c253bde72e81691d913bd62bd84789de71ad44314ef18daa2192777c14f16ed3bb6088810f05550cee290807a84230b8c006800b00121a4443182471146007435a887110de21ec52f8ab10f462944399825d1ad20a2414586f30dea28bc181812103c2084455384a9067538062a88553136d087602a80270056069c0d5821d04811fee1a28a1104c21a7c700447d8ff611f2775c23d03193ba6006800b00121c4c4688c170c5a265446088870baa3b46759882299ef197c63a4c4d8aa2154c4d846918d223b4445e4691801600240068c4d116a1a4443282470d5200b4015859b0bb217342ed88b11092208c5808cf713952c061ba8035014211543cd87950f3a1f5451e8a69155a0e6c59384771602110428684d7022a3b9e2a286bd0a813b460058009001a313445a80a10d222194123862d1da22336466825e9dbb221c36a4ed180120034005869110ca33de15f8ee0989b1aac613c49d18992ee627189b08d23015402987150d223b42532c14f047a39043db83028d231c54006800b0012135c27f84ef116a207467b8eed117a1a4442784a11a163ba4424469189fe22d438a8009001a002c277881d19ee3bb445e845509ae0d1423a87f3147a1a4436285291dd63b9a348c4ff116a1c54004800d001613bc40e8cf71dda22f426b8a650a1a1a42532ccf709ae13fc45a84550e2a0024006800b09de207477688bd068a2ee446085d5104629942a7885b184e23442888690977311541a284750fe6284c2a68375177216a42888edc9ddb22d422a86a9005a00340058057001200ac71a859b0bb2173431e88b1109223141ba85550cae2fe42868eeb8a222344133870899ef13fc45a84550012003400584d70e2a091c354805700561b1c36484a111623bac45e8e350b9a18f442488c50aaa33da775c247068a093c45682b31d851a4622a834508ea1fe43ea8a8713ba00340058009177223042ea8823006a355c0a78b7d0d220652774c54d1dd13b9e593849911820da47734ee988aa091c67b4a65829e2992773c6a904d21b0c2e34ee58b8a172c771c5d307093b8612788209dbf0bd43834edd8caa1c144684edb8bbe1b2a76cc3471b4d3b5e30d862d0b3a22f276ac79111013b4e21a84d29da31b9c12782d69d9f046c29881090e112dfe0a88b7e9d9b190431f805e8317062c1cd4ecb865210b41c44ec986ee0de44c94af58dca1b8c2cc810315e93b1e16982d518be017c20786e29d8b311427a86e70dc60b4c16a840f00bd) (q (ReplayFast.packedGroup 6 0x3c1c08b830b168e08244c848c980ae22f44588a0f04ca3d8c13048b1858a0544132402980ae22f4006800b001200ac029827910c61ac44378a3d10ee279c4388ab114fe061c2a688a3003a23246d7849b11620dd462b85a9042a234440e802910ca0b247ab816d0ee61ddc5a3845d144e019a468c00b00120034451845b14462c9c286851111a21cfc737877510ca3dac0b648c9801a002c00484d709fe3db2029c057117a0034005800910462324029801b093a3c446d7886509ae2c6c0c4c8870c5a3aca029c00d00120624236805308d5232613d802a831300ac006800b0012062440e88c90036309c13d48c980ae22f4006800b0012208c66e8c3f105e20c44ee8a690f3e21dc35d88c9029e0284599826509ae3caa66ec77d01423d9261fc057117a003400580091046053c00680090016015c45e845b10461534451801d148a0cfc0508f65100220d411e8a271a1206320c4cc3f116a014e00680090016208c0158057117a09ec0508f650fa2062442784a100a506261ba83451c21014e006800b0012208c0508f6510aa00ac13d8057117a168411e805308821a6c34e86550cbe18b446888650a3630ea029c053005a009c00683bb07661afc1c48cdd00ee062261fc4eb187d3d9602b88bd029e2abc5588bdb148a099413081eb1ec70b1c7b14055806a0152621c2b30492310a7b1c057117a228c00e83fb1ebb0cfc4568b369e830b4404e82649e2b06141158f409dd3136c56c47fb829e1fec3508a109bef19a43794bb5867215442c148ad803a092c4db433b84620c0a02ac36f073100ae006800b00120cec43186bb10ee2a1c02b88bd0056208c0a7823d031a058c7b1402b801a002c004833b10c61aec77488b51eba0034004800b176a212443b89e700ae22f402a8027005623140d18163158e23441778e53115931ae1598a32976b084402a8027005631aa19dc057117a3ba445a8211001a002c004833b10ca1c5436484a1116202841a2845508f21fcc3fc8a13150e2ed44548f65109215341ba8df686773ba445a833b11a2015c45e800d0016002460b862d132e23044438ed19eca3b4219dc00b001200341648057117a1c4c19d88ad04923c5436688d3132e22a44438f65183a21242858f6886770844177870704de1c24115833a9dd33dc47ba800b001200342368057117a3c4424e88651dd21b2a7bbc2df04e13dd624e86c89ee7127438986c89ee30034004800b10c61adc4388a7f1ee2219402b899711793dc6006800b0012218c35b886f14a20844138807b801200340058029103a0b7c7b788d105ee39bc17a807a9edf144437a4f6d963621927b5c2c91ead3da62ef884e9ecf12841db4f65804e00ac6dac5d51b693d76108827098d705ec63588c503453d6e2ac87209ea31334786c43d0c21302e33d85230e19231610f8240843b02847a441898236151a02bc00d0012002c0c488c91eba212402b8c0b118a00b401586571e1a167c30d8f5b043a3d427adc02b005a3c342cf861b00ae302c462800d0012002c0c488c91eba212432b82791ea3208c11e8f510d293c360c488c91eba3d6c16f80571816231400680090016212432b85db10463d9435f823d1ea21a5430d8f110dc61b9405082b11e1a0c0c39987fc9ecb002c0c488c91eba3d6c2ed8f611ec708441394f5180160024006818911923d747ad82df00ae302c46288490cae214c42f8a510e6638ac41082ef1ea13d8611481849ebb00b40158d429eb7015c60588c503122324016802b1eb6167c30d8f611eba09e410e4f5d82c60034004800b1092195c4118185047a08ac34a8857106e2db44d488d09eb7015c60588c5001a002400588490312232410885db0bb2208c7ad88b1042209dc11e816304561c5401a81930ef6284c5b6870711a1015e0058009001a0624464886500ae23447b18ed70bb6173441188491e2f197c2c44c878a9616ac1538c871069015e02b82df1eb9015e0068009001606244648f630b9a212478b882310ca3b5c016802b00ae16742b188c51ebf195c2c4c23d059231d202bcf630b9a3c5c108805500ae162432886ad04ee00340058057030a01e411582230e1a3d7c30c4f6380aa00b402b802b0b3e166c2b186509ebb0024005800d10ca3b5c0c488c905de22b44ca888d0e6638ac4548f1784f2176c10e4ef1847a0c0c6d0c6d519d329fc3da418983120b7c778800d0016002478b882316c71aec6d0887a831300b4015818911822c0c1088b63001a002c0048ce91eb93d7e26283e099d306244608f5f19d222b460588c50d7621bc5288f6306761c327b1cd7711a13d8610882769ebf08440c1827699d333a4016802b031223042b08b030b9e084402a800d00160abc7af81cf00f2088c1c285ca9ebf0034005800918163d764328ef1005a00ac0c488c10ac2167430d8cba99d306244608561042233a43564d778cb21cd2674c00b001200340158ef1005a062446085610b3a186c78b88230aea33a438688d10d6621c443b8a7f10b21b544328d7717493bc60c488c1005600b4006800b001215842ce8f1710463bc442d8c0b1eb933a60298009098e33a2778c61b00aa015c2f586510d7621dc42c8ef09ea31bcc4684ef1801a002c004823d05661a5441086550cb2234417787110e0d0626006800b00123c5c4118211005a00ac359887713ce) (ReplayFast.packedGroup 6 0x3b4c5864ec78d5609ca054c3bb1d960eda049c09301513b161d58b069cdf058c2ed89030baa241c2ef88f70d8639bc61886bd009e01442ed86530dce2ea43834e6f8c36153432a85ab106a2abc2bf83451ee623ea71dc08b010e069436181a294fb1c4453e4d9f847626f26bec30f1c7500260048ec49acb00247634a8580122a12697c0091d99319e0048c6695eb002457a442f801210ba632c00918c9344e0048d9e99d700246b24c71801234ba62fc00919d501c6004807080df002403748b9801222e2039c00900e500c6004803080670024019489d8012227262ec00918bd30fe0048c5c973b002463849c5801227124fcc00913f1273600489cc80bf002402f49c1801227024cec0091339270e00489c2943b21bc51e887114be1154046808900d601a40368b3309ae29f42a288ff0a1a287253ec08d01122e7250ec49901420e2c22d86b7179a21c426c84dd14be2ac423c830f1afa01f4450825f04ca092c45a87c6903b040c07b82aa83f300246898825006630fc76b881d093e218c53e861b005e07e43588871155e287476883b4903b3b5c7378ed709fe3bec40e86e69df71aac27f8a7d1a263c4261fced71a2613fc53e86ab187e127c35e8eff151a1b9a61fc0091dae344c27f8a7d0d56204c77d86e71e560eac24880ff133a30fa795c4ff1df61b9c6898a7d0d563c4677f8a8d951a124277fc40f06c13bee76b8863103b344c412852f10393b5e27f86ab091a3b5c0534ef994962d6a76bc00914fa1aac27f8489081e344c1b08333091a209430d8033005e03fc3738ed107723b5c4ee88770d621c544314ed78afe2df42a688230bae2122768cd13104a1c54299881d10c5344e00484ff14fa1aac0398813150a191c68988631c4e114476b848d1da203e42a04ef38cae349a76bcd131cdf12744314d139a263b4424d8e6e9da300240398a7d0c7a191c1f18813150a13fc355806f091a03cc07f84d30dce1c442934e6f8012213c27f8a7d0c7a216c35586a9006200cc358887713ce39bc248858f0b8e32444244e6f801213fc53e8d1310262a1407f852f0dcd344e00484ff14fa18f442d8813150a1aac35480310066344c42786b110ee279c64888490b8e163c7374d138d56337624d8dc0903b002435584ff14fa186c03988130aea337422d881d099e133420283e3133a03cc248848d06c2292c50e4cdd801215d435584ff14fa204c66e86b110e2344c4ce864306c239be24886ab0d6221bc52884ff0d5203fc07986e7099e1c4440e88611182370e28886f09a27091c689885a9b5f153c4c54cdd80121aac01984ff14fa186c35480310936122419986b710e22abc2bf8b7d0a9a208c42485d70b8d287600486a9006200cc19983ab0afe171c79a41f9801215d427f8a7d0d5600c4038802f10261b9c15881ff187e26744e1815f03f203fc4108a1d0922353c1d581a5104530fe0ff86ab0c9e31a41ab80a7092129f627f86e30e2a29f2613ca8d091929f600480710dd62b4c53e86ab0d5200c4019807310c62a3424883330d6221c443b8aaf13ce2bdc30b885b16b620941ad884f192221242e588bd0d112bde20083e095a707cc77f41f983f20902546c0ff014d2876355848d143a2b4a53ec0090dc61bac354806f151a143445e852f10c23a4c4608efb15a629f437c4ad38562091c64b4a8d8d56133c4f78a6781ea03424edc1d5040126be0f881cc9183002446048c988362642460c6550cbe227442448bd8e221b8a45ac347067e276a456c2131e5d22a60a681471361228e0048031048e09245a1882084230284558807b08aa297c23c833f068e28cc1308f05135d01ee0a4824b04c1015e2508d0a80a72bdc23c402b88aa00a605087fa804f2b4c50b401d8ad219e477c400d8cea1c1a005c6bb10f61ccc5b5400980120034005801d004e21940148aa91e223bca014c89500120034005801d0036009c4328211005201ec13b40298012002c006801d004e219401488c1005605ec788827a805b14445c840279dae009c4438994804f00a44608ed7001a002c0048aa91de6015c45e800d00160024768401d8142015c45e8029118200ac0168027001a002c004801d11621e6c55889dd10b22a1c43888b5104609ec22a87fb109e12842e98a8c803b028402b88bd11460074029814f115a1fe43fe89dd0f3e098413286a1058e22a402b8583117922b60508455115a11e23fdc34514ce1fea456c057117a014c015818704f600340058009068a213c25080a100ae22f4029814f00522304015818704f60d1c19f800d0012002c1a2884f0ba622b4130879b13ba232442a877d005a009c546c3bb0882015c45e814f00522304006800b001208f4527869b031a216c32a81631b8522b6451800d0016007400486a3115a11dc59b84e510ca234638a84a10d89232602b88bd1146007452f8ab104c2099435182c708f222a61a38f5c80a722a445a887110f22ab402948b5801a002c004802b04f23bca029c0a100ae22f452f8ab100a609846b38149116a0d1c19f8f58916b297c54640538142015c45e88a3003a1a8c23c8347068a0cfc4568737166e00dc08b80b28053015c45e800b00120034015805304f2218c3588871156200a445a80a1116221ec399886f147a21dc4f38a5f155e1534451801d08aa289c23c8347067e23240a48f59058e))) (q (q (ReplayFast.packedGroup 6 0x240c11a890f0666152c454c62d149615fa2dfc235121e0ccc286854b00d601a403685610ac6241c48586570a3623fc22d8bff11ee0d6c77488fa846b08d42df8b9e8c07187c61145bf8b7e240c2b089070ac6242c32b805100da15941f1823518621a9c2a5806b00d2127447d84550c060dd45fc852f0e2613344548916957b136c3694603986202340448d510a8916fe11a854b0b7e2af42b48602957b242c38f8b9a8c07241c2df8575046a01442b78abd11ee3dec3018b451226142c5ab4b4598623e343714603920e0dd42b8804f0aea057c11a8c310d521a9c2a5806b00d201b430d86030afe2f6c1a288ef11f638ec24881631c0a16b45a2827904e2134c4f38e6f05be23fc44b8f6f122d2af64838575046a30c424f8baf0bbe1af44778bdb0c3618b45cb45bf846a2e7c0288c31046a15d42df8abd11f60d14601c82f179729a45a64abd8d4e127c7bd84908b7f08d424e804d015508d661886a7011a022c043804f00a23e0c47d8489091a0c9404d8bcb12060d8460185690ada174c48583b902be16fc11a81a511de293c0a78abc980701443538c311f0623ec244832517960d84481848d01360ccc395854b011a021c4838f89122e3de46018895183a1e6441b8f6d159a053c6074f898e1e244c316857f1f0b27744448996981f0da46074bcb8d4e30c47c188fb09120c94246854b011a0224035806900da01442b085630ace389c483890b07c6204c47b8657011e134c47f845b17962ffa7c1c72b1f0a240c7c18f8911ee152c1a2857f13ba222438a899512253e3638a87131226305c48b4f8980a211b47c28f8b12061cac6188f890e26245a7c4cf791f12279c44b8c029f170c941b24f89811a021c1dd83b30b620da456689069807300c3784f839f0a240c395862d1f053e162b3856510260144036856307c6242c3958c310d4e0234044806b00d23e14489861f0a821c4c28689171722224c53f86d30daa136c15c88ff11e63e1e06784d29f0b1c543954f838e2a244a7c0c6571eff187c2c44f7d86ea286a7bdc32506c13dd64ee888913292d9624e84a111f623dc22a837516c935462868c8d88aa2ffa5b2c345093215fc557880093f70c9477f48a98a2223fa11ac04f0ac215a461882b100a20b245b289128323116c67c8f6e82cb187c485414789b623ea06fc14711ee1aec43c87e501be08d472640df81be27ec48381910ba223bc35d8877150e051c47b816511512e3612788df0d5a119440948a98d7621bc45482358dda01ac034806d0d5e14447bc88ff0e5613bc38b41658eea228401a872102ca08f46984165846a05940c948a9828e23dc4fd890701be064441c8a510ba223bc03e86bb10ee2a1c01a873f0cce08d437c8213032520e65288a9c832320e422e869f08a6240c358886f14a230c47bc814710e22abc47b8a5f032223ec37a86f1042e2ac4332807d114226445a381490b060ccc03d809b091520e648186b110de29446188f79028e21c447b8a3d0dea1bc410b807d11423cdc24c873f06da37243904191868a2d3206fc9fb120e1ad44378a5101be15a44858c311ef22e4206fc14711ee27ec48386b510de294451e88770faa2a1c4388a5f00da037c4818c311ef2064447d86f10caa170c1c28463063e12220c8c07d114211541a2849908ea11e41b4836d01d602bc1ce83f50b8e058c0bd88ef1152064206fc14713f6241c35a886f14a228f406f8f790de2195441c88fb08aa323424c4839907228de2318dba907301b43a4c3850b85037e3a489130d6a21bc528887114fe297c03e88a109ae1b4c36b81eb01be1bd437882170cca28dc319899111f63c144dd40df8e92244c35a886f10e229fc26b86d30c36037c51e849709d623ec7ba83330b2d1d2635a886f14a201ac034806d0e9218f44858b910a223de427788fe8e93051c4fd89070d6a21bc52888711562297c03685970b320ccc0a18b4d11f60d541c288390136121c3a48264907301ac034806d1c9223fc2888838946f13ac06f414793f628dc0a386b110de29444388aaf120e30c47bc8903011a021c5c68d5107652e362dc837f0ffe2e3413b4d518bae23bc19986f100fa22843338665132236640a78582828f27ec51b8c311ef2240c483808d010e01f445083b907760da418f83330d6a21c44378aaf14a228f424c869f08ba1bc437a82df042e1ffc13b817b11de160c0a38d509ef302340448bcb8a1a150251bc9fb120e023404385cf146e0ee41dd88fb06d20ccc5e58f7588aa023404484990a1a150426b8ad893f7304c358886f14262944034806b00da144447f80890a1a02342a084eb11f61154277891309ae145403e88a10d622b64438833314be29fc4fd84770da61b5c07483fb03d626ec4c886710b5e084c3794f71899a23fa7b6c5830d420982760c3b91d820eea7b5c0671ed31ddc0b64f6584f21b1a7b1c61d0be931b64c48c6c9ec309cc7b082709c07380c1444f5d8396185a428c72910a13d66178867d0e193cd60e482a7045a184a740c2ad0992185a104c2091d010b0e36986d70c660b0c59b4e65942628f47324f2f847a1ae452486949e57159c2ce4f118822040c02f445f88be1c8277dc2d30dc933ce25b84b101c233ca76bc1790b89082e3798a2f04162642769c0250046161a768c5c50b860dfc0c080329d9b15e47124ecb88c2) (ReplayFast.packedGroup 6 0x22460d85450a1a01a403685271706275c4818345180615fc15886a11d85275e48b88f7028e01ac036863d0d12242c32c89d71a4e241c68f85c5070a1b1c233831f0d5a166c0cb8bbe93af173469389068e3f306c371419b8b96170c0cd85e8851b306c37542359836037c2868917028e08d447d8b0d08c202d426686b510e221bc3d18a510e3e18f46fe83df0562275c32a86ef0c2606b414e828d11e5275e48b814700d601b439a88f3052e033c14e88130c2630cc345471f88c21334026806d00a231041f184910dbb005c0534235922e1c7c4858659046a186c36f86b5121601ac027887110de210452886f30e6a0b7c4eb88f30dba0a9c0d681cf0bee15546198906846b306c0a386eb056208d238fcc1b1bfa0ac431e8147046b1acc4388a5f15621c7a06fc9171836037c481823505c623cc5208b91121618f46fe82b10d6621c452f8ab11722242c0a3871f11f61bc40a386550c26072c5c6471f81420e246bf8264846b2a8448b40df81be1ac44378a510dea0b8c47982df0d6221dc4f3823512161abc38f88f709462cf45678906967b051c6198b8c8e3f0b8c479824f05be1ac44378a3d14a21abc0a3849b11f6115424c83690de2195432f89070b9605ec2d8c27b04e116160e58812846b17ac5c88895183a1d8c06f4147846a243c2c288fb167a240c2d888f7028e241c2b4890b0a9618745258b2e8b631c7c0a3890700a22cf42c28f8b011a021c1dd85b107651c7e0a389070ad22cf4481871f046a243c2a58b77028e241c2b4890b167a18744814ae1868a2eba1c4ca3301422b820a3cb3d120608d4487858511f6152c03e88a108aa1ac4438887710de2abc52f87d513ce28f4513814711ee2844597834506ea07a45cc84790b5216b478f80eb042a26f20a3c06d0b420cac59e858500a23e2c0468087028e0ed2195c32b0711051e5fe8c23028e244c59e8c1b0c361bac1588903046a243c2c288fb0d6221ec399887115621154354854b00fa228462b8baf04ca0d1c19f8dc901461c8413b874105be32ce0f2830298af2cf44818235121e161447d86b110e2297c22a857d1cd9308e59e8903046a243c358887b0e6621c452f8aaf0d52152c2bf8a0f04ee0b7c2c288fb167a240c03e88a11e0e22d2608c7110dcd2ff62a58b3d120608d4487858511f61ac443b89e710f61ccc4388a5f155e16840a3891318361aa403e806b1142058c09d85ab030a066c13882df1e0e2ff450788b50afd2ff630d868f0dd62e7e15883028b0b08d44878b3d1206051c4898c1b0d521a9c2a5808d010e01442c283331ef62e7c246809b0d6621c45578ab10afe160c30d814f0dd623bc158825f049223cc5fe83b901be245c1778c0f84ee066c1384bfd967a240c2c28bfd0ae2152c11a890f0ad2241c19986b310e22abc2c1814f11de013c0af80511ef6022c04383690746315c0b181a497fb242c59e8903046a243c2c28bb186663be25d7c6b113d6160a5cfcb3d0b0a014424d8f7a8b0b2e7c59e8903046a243c35381471226306c24484910b0a15a448386b110ee279c027857102be1aa42a5808b010e126c47b83750b5a058c0d2827b04e52e7e59e8903028e244c60d86a7092212242c28569046a126c2f04b3d80da158c2b2890b0ac2241c0a38913046a243c0468087173e22545d784d7167a0e245e388f7076a16345d886e2978f269c6484bb1846a243c028806d0ac615941f1890b028e244c353806b00d21c4448b8b9101be143428885371ee12ebe2b0856500da0e242b18b3d046a243c483890b011a021c358887110ee297c4f38c9111ee0ed4199835b173223ea59ec54b0ac2241c11a890f0d6221dc4f385631216195c2d48baf11de177459e4baf8a9615844838235121e1ac443b89e70ac6242c32b85ab0b5201f44508ef6973f2aa411a8bd6828f051c5cf89030ac6242c11a890f09ae2c625cfc235121e2f1c0a34b45819e0ab20a3c147011202345a2854096af18942c04b4580d201ac03686a7028e01445a285630aca0f8c26688ff08b608d44878561120e159c409804f039e242c36786a9009a1ad45ab887110ee23ec73b89e7173e1244047824911e60b741564b9f8ac2241c2b1890b06b6324447b4b5789b6158c48582351632243a5a2c903168a23ec11a890f0d6221c453f86391562297c050845500fa228403d8b7908f213942718da6968b01b4035806916ae15c45a28235121e15a448386b110e221bc51e887713ce15bc40981470d4e152c248808f161a23fc22d8807049223cc354854b08b62e7c2d6849902c6144413b82ef122d2e7e1ba849b11ed2e5e5588a7f05a232cc1324b57920608d4487854b175d051e11a890f0a96051c5ab8b9712062e7c2b48baf92161c7c3128b76973f051c48b8b971206305c4834b97846a243c48b850d17b215842b18c1096af08d4487814701be245a2dfcbb10d61051e2df86a7028e122447d8b5711cf01ac034806d09b6146c47f41478a1a08d448786a700d601a4036814711ee2d5c358886f147a146c47f845b09b62c9c47d8907092215a42b088e696af08d44878b1517e6242c2b18bfd0da5051e11a890f00d601a403681471206158c48586b10a36126c43888ff11f629fc26d8bf2828f08d4487806b00d201b431686b110e229fc369851b0936051c47f482b8c5a20aa2dfc5bf168b)) (q (ReplayFast.packedGroup 6 0x1cac24e890f093623dc046808918621514286806b00d201b447f845b0d6221dc4378a87147a2c9c4838ad1009a23ec395808d011230c42a2806d00d2149c03588ff08b6143406f849d121e1ac44378a3d09320da424d88f7164e241c4388aaf028e013c02885cb0e0619d453b82770ca20f9448186ab0b6a1ffa568c16302f623bc01a8b72942b0b7c37949c988aa2b624c3c2cd09ca1b5a473c4e3068211d2450c2371b3d222e31a823b0d291fee1388cfb04e901f62cb859d0342179a026c07d122e013406f8913011a0224618854511ce2cc22c2c5cd0d8d022e16f8c0c80fb115406f89130116243c358886f14fa29444388a7f14be0134046808900fa22845998deb09ae139427189bb0a8a264428683018cce1bc2045c0df12260134395808d011230c4250854508aa23dc2868a0d120e1bb403680690a4e30c423680a1160a23bc11e80350ff6161448185cd011506ae09b82ae810f119c356404d8602243c389891700d201ac03680df1226222c26d88ff09ae11540438907160a23bc050812d11e6093c2c280df12261c4c48b812d11e60b24026804f05ba23bc11e8147011a022430d862d120617340d5861f0b321b0448588691d0215022c2c2c9132a221c61587991d6611e413289030666050c6a141ab81be244c23681470b9a1b2c25088f7006a022c63a86d50caa221c2e2877f19f9022e0a3861b15f6166444a81430efe0652043c0df12260c044878713122e01a4035806d1116136c47f85a10cbe305c3458903010e23bc48b8147025a1624479861b0c3e093c48586ad0c2611a42338584810f037c489808b010e09e42ed8cd7035606a4250814302c623dc1ba80a1059216bc50a82648e731ca440f85168603037c48986b710f61ccc4378a3d10ee279c357806900d601b444584db11fe138c27284d708aa11b4046808900fa228456882470d422e0453e8a9f122e146c2a08b8d094626ec3a0873906020b2465d83030c3e0b7c4e4890a86030e2c35086b710ee279c0a3823d11de00dc1808cbb0c5a2ecc4818b3d06d217744c3430186022ea25d9c1470c5a187c481890b0b521774483867515892ea635b8879155a02840594b8181be244c35b887b0e6621dc42c86af00d201ac036888b09b623fc27184e509ae11b4046808900fa22845b2851b0a82128c1c58b8d13762e025c6c2cb0c6a32ea5c0c06900d601b447f851b01be244c03e87ed1322112411b8b810d35261e4c389069703195410b870d06060bbc5f24b6581be1abc38b4b3d8d4221dc4f388a10b5216ac1bb81290e412b4606f8ecf12252a7e2138d9a94fb28f45288a9e93c711a44f149c98e1a195433a89c9120d273e17286710de5222e5d9888b122e1c4c5eb488b9766222c47b89cf0d62243c2ec85d312063e3448349cf88aa023404386b1121e30c42508f7907760ee41998369139d222e5d9806900d601b453e88ff08aa037c489846d028e0e2c3588c25121e240c6188ad1134a2bec44586d28faf00d43eb4afb828e014430d861f1216165c1af846707be13345e48c7a95a330c435e85cd1ef2302253ec0df0b7e244a4d2c895112630ac53f84750da61d8e1998afa8b7f136c0508b1b051b2b447a442358c36037c65d89128423106c213869281bf022460d808d0b7e1c54487871101be14342a0891700d601a403680510a2223fc11a89030d6221c45578763042223ec586849b08c213341ef83611cad08462df8715121e01b403580690e22037c48b851111fe08d4108828d0112306c046850d0a82240c35882b108da128c1c58b3c913f3bd45e842118b7e1c54487871101be245c034806b00da144447f82351206186c3588871156208445bb86a117a108462df8715121e022460d808d0e22037c2868541122e01a4035806d0a2223fc11a8903113e0e2c358887100fa228410882591679227e23684a28e3f0f7c26645bf934a227c48785bf122e1c7c046808918361514286863d121629045c849a5913e243c481808d0112306c2a285bf0dce0ac448b871f0c36143439589a514fa23ec24d88f70d6e21c45578ab11c6e28f47268a5100fa22840a48b4710721bc4333899094fb227c48786b70b7e245c04680891836151428686e705621c7c30d8871155e2cf453e8b2e967b21e455688711562297c22a807d11420284599847904ca01ec19f88b5029e2d1c0738739006e02ca53eca5100fa228437886671aa516fe60d86e7113e243c38f861b0e5616fc53e89030d6e21c45578b3d170129f62df871f056201a4035806d183629f447f845b113e243c30d808d0112151428681470d7621dc437887b10b228f4399849913ae0da411e88ef143b17444c349d797be0c0a2dfc89f121e241c034806b00da306c53e88ff08b6023404485450a1a1cac4eb849b0b7e23da4ebc8fb113e243c39584a3143a1ada44fc71f0c3602340448c1b0a8a1434395849d094223ec47b845513ae29f43738b8d1752241c593880513ce227c5b28902913f0dd431e889f12152ea615888fb08aa23dc30d80a117522dd44814ba991f6051c2e68ba90b36281c199832318a63b0a5d4c5cd0b2a2ea25c6c2b111f61a845c689030c7a242c2aa89070b9a3b0c1998b0317532c140a38d39177e1e5c4f64b8d8a9e15344858907167b2ea400649d78e56127447d8455094223dc38f861b011a) (ReplayFast.packedGroup 6 0x3ffe07d811a9d0321dc30f8e809ffb0c341e54b6189ae2d826c4c4d71b11090630d8d94834f06a40d381f704813fee02f835d09113e0e28e8f829ff311545dd4e7b9e1239ea693c6691a4d3fde03c807700be034c1ee82430c960802105c20b099d37ee2308b0d0417133406383d700bd079616487b7110e225479d8305132a2c6c0f2820b01ce37ea79ec2c90f6e221c1828b1b022a3cf27fac6a70c3221ac5694ff388ce11a44244ab586062ad412e4ff184f200e265ac2d31969304627f8c109fdf177c24f8fed84f21b2a7f5cec702e600c2442ca4f14b622127f4c1f303a13f9e17a8f709fcb05542cd488f8cd2223c5b64fe38c7e173468f85c51f1a04dc30c4d218b8a34842e34fe1838e00427efc4ff11793f762eb83849fb715544c54fd9826e074403c8ce51faf172c2e285cf07093f5634087069fa715547db4fd1830205cc2f34fcf8b9e2bfa240c6a70b3a0d742408fcd8dd63f2e16a8fc985a6017a7e3c6e70dc60b54542464d8d4e19327e2c3c113793f0e2a78b5f0c4a1cb26e3c6a70cfe1c3421c85ca9967147c6e341eb83d632ca7e0c0d300be04341698fbf837e0a9a788ca530e6901360268f10801301340044d65809a3592542c04d150934be0268d2e98cf01346334af5809a2bd2217c04d085d31960268c649a2701346894c45809a3112638c04d18e1317e0268c5e80230134008400f809a003a009c04d002531760268c5c98c301346304c3f809a30fa5cec04d1739271602689c493f301344fc4039809a00e201dc04d007527f602689fc80bf013402f49c1809a27024cec04d1339270e02689c29f7b11544c54381870217227ddc9651ede26127dcc04d15a2003c00980110066172227bc04d09ee13cc02f4fb78492262a5abc54f16ad3ed62b6856b10c53ece2b2856710c5374e02680131ba5312602685230a4a31227d8cb471376092c6994faf8e0e3eb660182768813150c2a3840908a13eae3f587ef0e3605ac3904fa98ad615b44114fa785be1c327d2c04d133a184a7d1c04d05aa0b4c14b805f138a0f5c2684dd5809a004c6ea4cb9822232e27d0c48d0922126c1b04f9f809a13f4280805e811b02345634f9d89e6134a7cdc6170c22089c0e64f998cf63e5e17b8f95809a0044007801310413e4e30886150ae23e4611281cc9f1f01341ad8dc10b2e166c46b841103fa017a7c6c433064e0f827c4c01907b6073a7c1c04d07ae017c27880c1099d3de62ea85c49ee31a043864f6381f2046a7aec5cf0b893d260e186129e3f044408684ce9def0ae47a54ef5859608ec18146db90f61ccc4388a7f059a013c36d4ee99d6a1e1c59b4ed182020262757c45518493a0642c86949cdf06b42fb4e3b820e046a6e6c73515ce23526e2c88718562e626d3c1830b89367e0fd82a69b370ef430c4d9391aa35fe5738cee9aa729fc46a4d51868a3df2589c4551625350e20183e29a7f3b543694d1b9266053c48c4cfd89aa133407b80d099f718b44994ceb8a9a15fa671c1c5054d33866d68be2999705dc1374c5781fe0b72629c279055e04dc0c24c2385ea308a618c67b0e09308e33e8706983708b43434c0d809a0044009800f10c9302630d861111b5300e1158ad1809a2b425fec03104ed0cd60c3833496ff187475748e58bd62392314c62916fd1a1602680f300bd1a0e34180790d091f0e04287c297cb18b463a48b5804622d25efc8bf1a7d2f5e2a78f62979310f46704b558aaa2d52464c08511912efe2b68ce2976715c47ae4bad8cea36921a4c3110691267e127899e83bf077c6e64ba98aca346a569c2231b2527ee2c689fa827b04f456949af826226ba5c0c5691b892d960268011001e004c4244aff95fe2cf6026800f0026004444e4b05924e05ec4ba4ab9809a2ae2568c01119d52ade0ad859c95131a247684a7982860ccc2cf4a778aae0ddc2d449178aae26c2489c2550d59243e2ac89b69217093c177826e920f00540534903806a2a245e848fb93762322479c2bf119923be35b8de710e1214612788189027058c53c47ff8b9a1b2a1d9cab7076519ce0e5861287cb2abc5588e36846b154c08f858082cb214433941478a9e18745bb40df8ce21bcc1098088811b2f3c37c40898a9a16aa036c161028101a63188b3680a319646658ba4809b037c489806911e60ae40b2890f00a2245c35b8235197621c4558804c80a3059453b890e809f039c182404d81be244c03488f3057230c402688fb028e0234044861f0c5a242c481804f0a8201442ce806b828630f2028c14708fe0d543ff86ac809f014402688fb028e01ac027806d0dfa146c30988671a8a07320b2c06911e60144389891705c60224618808d009a23ec24e85410a1a037c48982b90dea226439981651a2223ba0b2c051009a23ec24e8b0504f2241c66b8ad080d30f940288069122e1c4c48786b110e229fc17780df1226013447d846108ca118c4098bad0d560aa415782b10396059436a4069811230c4046804d11f629dc487849d0a821bb40a3806900da149c57dc46113a92b467c6890294ef01443768b6491ef116c2888b2687cb093c1f2472b8d16184a2dac01501a10f960a386ac80a302340448c310a8a014428d8917009a23ec395849d121e126c47b850d0d6221dc4378a8714a21bc437a865f05be241c17188f315a230d2028c04d11f6))))) (q (q (q (ReplayFast.packedGroup 6 0x411443050c985de0b6c84883332192143428c90092197004c007885b1d162092864c9e3099a119c863c86310b63be441250c585d62d6285bc97f11d225e44a68827142632425acc06d16b20b6c84882f905b6430c45290b6a187148c26690bd88ce11a403950b78a361342452c013001e22941b24b5985b601b485984d3216e01d48558b590ba62f7485cca670dd52d6616d806d216642dc26690b90a1a08a411682df066642f462390c10dea225460e8aa90d6225b45ac897aa183260c85fca4b217542f609a85cb15b63e2a85dc97116b625fa85cc7010dc542de03690b6a11f023c84750b785b642cc26984cd05ea01d4855850d05be0ccc85b85d30bbe311c84b86f5112a307485090b0a16f0b6c26990ab0756426c38b8549216b03c408d50b388ce11a403850b192de2d644be50af91b61b52856c98d11a923a64748984a1570d8c1b380171149426e1d4840706cd04d61d1831f06c501b684d806d026a429c71450a191b63e146f786f49f0b25c47c288e8a13701b409a90a70022089455c90a10ace164c84d50a9929625f45e38976a14f04440868b0ca14b0e145df509391b6424c4b750a38daa0afc49950a1a14215c484c50a180ea04d42308019002a40ec068908f213b016c825d08b06c104d60368019026a412c2b38593213a428400880cd0222134462083d703960d7c30985cf0d15428612a8229213f07140a0509d85e20bcc008504b826a01b416d904b022238a2849c61d12f9423635386eb052e134a825c4d1019a38a61758010826b006400a81350d4e162c1b282db00b638a4266413580da424c1d483ab026a164c8468c412132412c0085099845a0894309508da11a426408880111572089484dc2510281426626880c100222ae411281410d56133209ac06d21260e8c00c833306ca0b6c848805b211a0174008822d0c2241cc5df81350bbe058284bc92b130a25c44bc893d12fe08f432b82b917c904d609a8adb98b21baa09ac14305be311c56d8baf02692b6e56d8982a12b187c6c94135826a25c2849c01906c60d7c2b3859300b61004846d08d2123044408684d0a11b00540088ab901a2089426986ab028141ce17b82f5002101b60369073211a0eac03b8461002a3b2c246908f81e60342846d073211a118483b508d80ee01b48398019002a0d8402d80d11d95422e1d5848ca11342244b742ff84920bfa844cb5b12f941de2b382510d5941ce036807900ee006483985670b2641dc1e783dd085610d471a835f0756173c2ee82f905be150445e811504a21ab42299011a112404449c82b921094046358887b0e664042844c981127625f47e98976a10f248c7158934a10b25d4493897b1302420e11e86570c3e31d2029c0530d6142062aa85aaa0ff25542aa8952a0ef01b403c807720ee0be283ec455125d41e6128801906be3f4483c507b98562d3283cc14100ba074283bc06d00ee006400a852320e241d6068805b01e20d7c1d583a90a8141ce036807900ee006400a836505b6016c06882f920e3148c268506f92d625a44a1837516a92b6e4bd896d12ea26046fb8adb11c9373e4c189850d6227ac4744135988e04d48368baf1b9e25ea836c96b0cd225a24f6c6b112e904d63798895183a2aa42c18d0480db095409a846113da01b2835c0a7091941a61218200a0cf16bc1ba8946a0ab25ac447896896ff2dfc4b94c47988e25ac2aa8968826b146403682ef20aa0eac1d183a90b9e04d4832cbb30d0610fa82ac5930ace0bbc12a801906be41542008bb309a21a0c15185b7028101b6177801900da3b2c83283cf099210ac1b083ab026b04d429f506580da118482e50638ada1ab2830c6f515b615fa036c51900d93fde0b9814080db0bbc16d801906c60d9402e905d0d4e2ecc12a84d11fee0a8c34185d70b6e01b282fc7170a7d417628c84cca0b715b44895059930a25f4745896ea0af134414b86eaa0ab164c2b3825500320d7c200840709a210fc151838720a716e40a04de791b6379a828c11b0a813fde266846106ca0d8c20383a3087d04d61e782550032005482784cf05460a5c06386eb0e2e17642ef86ad026a3fda827c46106ca17647e68716a09b0b5402f504b8a3a04242a05049880e0d7a460c8c10cbe19645c08848a08f1a5434986d50da6111c07681e3102928ce519801aa08b305c412504392ee136c4af5041934e022238fc4670e3d40fe2fb903d908220d2336c1690cda16aa804c011201133862aa8ce0a07711847658c4109a540e6248809b1bad40de27a84611a261b8c31e8a8501ea03fc76584d31882124281acb15132d40362b08175201940ce2b085d102aa281a3d6c7ad05d140c62e585c90ac217a2817c5610ba21712816c0b713613f3e2b08fcea057094c12881f8a0530bdc290870ca04f15842e78f8ea04b293c30e8eac9973043c12782af197207cc0e75023857e23546af828aa0430944037501f8ec202e280ec2bf1941406e0bb8276a0330bd417b8012a02f123c46b80a6a02b14bc80a49998bae0dfc4cc50158a5612221c0c5d70701404e28f8f0a870319fc1c04f4f86823d3a808c2c90609402e803900aa01f300c2e34a1d8ac22872806c5d10b8d402e088843d045a4026007801310c1401e21e8111045a00426d1c1171b4540163b78740a0070f7c7cd4e6f9cde0a9a800c23d18e9) (q (ReplayFast.packedGroup 6 0x37f416982d5052a017c20086168e0310a4454858b2132057403682df1f261c04088910711a617641a7910a91a71c04088815d085222a42c590991f2601b416f90e919da10f40098bd519a11c067c984291152162c84c859302ba01b416f871f13c61c04452807310c20f5c8748e350b9e374c52c8b6491530574469846111521bac16982d5052e38fc02f48a99f26234c853815d1bf6422c883842900da0b7c871834d104a01cc43088651152174c86a48a990c201cc28688a8a1c7429c883850d08c20b7c72c8ced09a6195421e900b0546004c30b884f0a9615a45b286fb112a20dc398508b85d605726fdc8d3214e11840ae842900da1c7c4f18dfb161a1334038882500e6070c14b8e590dd630347c988612116184c2b490d5982e2d92845c86100e201cc16f86551f22295c6e94f9385de0572469c15d085201b416f82db21223e1c38088d319da1c0c21e80130a1a0d8c03991051f23174c3454ced8c22185435382a309a5234e116898900e11c0626684d10d4e0a8c30b415d82ba1c0485384290b16426446982f899a3003c88548d38e02429c214815d0b1601b41ad835d0a36118484c8b0d11a6034402c80f11f22184c17c84cd07ba1bfc636c4510a892d8e38d8633166d1c06214815d0b164264036870102222f2400982290bb2044400780130a1a0b7c28d91048e0310a40ae858b213201b416f871f04520eac1d485dd0bb22294469882310c61c046fe82b116c5234e2348cd1001d2296086806f08d2133a380c2df10ca208443186b110f61ccc2a0811505720c12114d0e919da0d7a0aec42900da2294853815d04521b8c10f870105f108a60ae806d08522294853822905f122a65508dd2845305740368429114a429c230899b181a01b421488a5214e0574230899b0026003c4128ab900662eb45b2854d1f2a0ccc10f8703045222a443185df11a6208a114cc6d1f260d8210fc461099a133c72c908f211505760368429114a429c230822d044a087c84c8b59131231b435483d700e20eac1d4848d211e0294586850d05ea08a42ef815d02161c54871422988c2123404d82df04521bac15890d521b724e44c18cef0492390c44a50d59542236649e86b30492236282bc96d1306260460b89748453087c112822904e6438c0d0827a914b0b6c8488b59114a42f42668bc9087a3e2c7c9c05d1f25229616d88a50026134c1b286a719db01747cd4b59845a33b47c9442980da2d642c990db0852435487e86e30dd60a5c16982d52076017c200835906a6415c2868701220143f65ac84290b1643f4230903b05421ab2885c8610a1a2a8443150fd80da2d64214858b21fa17342ed85d921d23e1c177910aa21b2f3c6fb510b849e1ab42338ff310ca218442d8823221319a47bf4833847a195c30f8832a1fb01b45ac90fd085144164318aa110c1440e4f190d10999435603c8225043e42cc6208f8709a601c414b80c706a6435287ec2ef21fa436c16f82eb2206173c1a79105220f003c21a8f86a20b218c4308a591091440e2c5824f0a1a021c880c58b21d23e1c03990ed1a4d43fe12780869f0f11a47c34d2790c2006c42d884f1a4e212287ec2df13c64344266846710ca218487dc8630f62203c3588aa903c943e649c897b203a260287bc97f129a2f1c4bc50f5927a43ce4c290611e0143c635890e0877f37dc49a8249057e0efc46a50238492408a877c87110de29fc52886f5209724f482589849a4f115469350ed8d122cf2875c12d127543a6200832106bd439e32f8934949b29344dc5087927204b44c1504ba03a25fa214d0db16b2162c036904b05f201e48598c41210e1bac26980f508520342872c93904920a2a843d0db20960be403690b316b2162c8438355085201c2871c0a505b24356100805ea10f438c286904b16b20b7c86a85cd0bb617648439095927604b44c25087a12a435c37a88951132115440187330932421c1ba812d125942564aa892f212a256a86bc97f129a25e41ba84550aaa195c5fc50d5a1c6143486d904b05f208a4116807916b2162c16f90cf0b96435455090d6a1c7436c82582f900f2310403690b3099943864c1897b129225d486fcdf706ea2f3c5aa50dd8c3e24da830c61f12fd412e5ac858b00da4184230851b2095418628d9060a1b701dc6209090a1b30924159828aa1af255c49c897b12ea092422a8cf98aaa33e46fb50d592b624f44bf89791306434e12485551f7941865ac85930b1601b417b904b0d56119c234803121a209cc26880d100b60d7c71a85dd04f5412e35684cf099a02548684b5996b21184825806d2076033c86884cd052e1bac853850d05be0ccc17582ef0a3240240099060a1a331041908072a0972d648538461209640ec371908f1c920eac72c852f0999433623084cca0c33034412885b0a9e189483050a19efa25e2825d04b16b2429c16f82f9219a143419990a120b1433e1d190c8a19b2d6423080792197310426650c9863e0e1284ec88911a9412e5ac846120760434847904b0a460bd4009800f213a0342532c2c914c9431649b89331df224e2825cb59207604348478461099a1004190904a96b34324371871516b20b6c86490c500da0ccc82b86e30e021434848851921964302864d0c516b201b417790c9049e433423383250d5943361b185d30ae627542348ff310ca) (ReplayFast.packedGroup 6 0x449c26684cf07560ea416d8541020e087a822c6a9181d1cbe438886f155e2944378872e9c97003c822472f92e2392c3975045981a2d9400890452011292e5258c38a2b705c40a04c39801e30345b28011187220928accb4d12b135be03a868b1add455e3ba816ca2ab19f40de8612a12f25b44c0909712e940861299020a2a718b446a514d8bae331c2b48de11cb20d8489386111f3a016c33c810f223900366428569198e003429286fd175a184c1118b3c9bc315a46638a0b06ca0b6c02e86171c1e3f847cd4d0580da0ccc8498de108c211a4505836506c6426c16d805b075645342eb8c472262143428d8d04a29b11a435385e32262146c28e851921da42cc0bf9138a263134475b80d0a25f406c89741798d0205e42e5511b8e1a453c2664de180da0ccc8a68de122a6446c81d9151021e0eac1b085e100b644c271dc7171c7615128a9d15306ca0d8c84d805b07561c5c0854d05a18205743788895183a2aa42bf8d04a2a70ccc8a98de189ae10341b085d7188e37828a9d1530a36446a8a9ca0b05b6146c266514d80da17a41d5914d2232454688d903b226a12328a7c437188145362f18a0b06ca0b6c02d84d31c1e44c63059130850f1e8c143514b8a3a44b28a4c93d130a451e15f828ea28b15c47f08612a28715c40e086169adf03040658d6f00bd45060658277026e01ba89fc05f039a0294038513d899a44d42694d6f9ade01ba89dc977164e252a89cc6ab04ed44de81d8e49226b043c8475133833209d2898c6ad0b6609da897cad104ed23a64b8897f130a23a44c68b24a25b0eac1d4853ea257133488d82daa2530b8c49951279cb20d8420684cca24b0b8c49d512385c624da890c6ab02fa09da88fc4f51415312629185251891447600780d0a237133410f807718812bee84586d7164a31520aec65f0cb225ca036c15d222a01b2214c519087d01b6036840d0852057488d858b0b262bec71a511b80da446620684eb06c910a6214911502b9443e4ab897b221e260279cc2eb049e3ce2380c701223225445ad8954a2331c0457789c916b625ea5eac96d12f6153c5ea5117a1261c042bf8aeea22b119c889c32513a9442e0e18616885301b427584288e5f25c43978984a1df162c3564cc597e23242243c5230cf63312214c06d02ba10341998a0b160e162c2e785dd085213c402f848721ab42640e18d558c26185c674c3dd0d15121e27784d705be121c667c2a11301121e359886f14a2272486a442985de0572150c97b124e3e044ba415d80da1034214858b0b260a8484c8ce902ba43bc71a848709ee11842ed90991aaa1ab46678d8f1793094c096882082bb00640ae8bc90222004a877c06d09d601b4674842909ae0ccc58385dd1bf73d344e4908699d30a84214858b2132164c036840d09ae442c0ae90ef0bb638d423084f50d5a0b7c17b8dfb04a2094c7ca8c0d0572208c7158ce90dad442e25d87030c2143be15084290b1601b420684d70666057427884eb00be43bc2298469097e185c0e0801b15b2218a87eca8b127143be84c90ee82bb119c0ae50ef85ee1ab46fd825104a6374c1dfc9c90035057600b83df02b90a86214806d09ae0b7c19990ef06aa0a8487e85cd0bb613bc1df50fd854210a48778355069e01b419990fd09de135c16f910aa1fb0a8421490ef06aa01b426b83330ba213bc87e4b5989e2017a150d0ef05422d62877c06d09d643ba86eca8b21ba1b4a877cb5900da10a42c9858b081a2c1c71a85dd0a3613bc28682df21de444635890869f2711544ac4b5980da2d6400b84671f250efe84a8f4d22222e643f98c2b14a2221c54583bf126d44464bf910f88aa180a86ac95521aa256a885d0e122032c548588a8b21c543f684390f5025a42c223ec95712720284124847ca1c727244ac50d59bee254a5acc06d09d62d62762c97d129632444bb4ced8c1613525acc4290b26162c036840d160e3b1471a83a30752173c2ee8b5909de33b2858c92f20fa2b62853c14100e133b62788cec9e9b24bc096895a99db1c5c7a6854696b313bc2068e3509ae0ccc17a8b5908a611a425f8ceca0233dfc4934ced99da219400d860310b533b616f9073087e1bfc2a3811520212d6667688a99bf61ab2214c42900da22a425d8b59022213ac2068a0b1f1600645e480129aab385c6aa4ccf838200442b88cce9aab04346aa806e915301b427588a8a12f1534415508b951624ca214c06d09d610a2624cc0d189241b60098011001e216c4128625149623827c9c32102b938fe16c82009bf7094412980729bc32f5453a829fa1260a7a676cced1882003c0aec15d09a933b603b810d188213525eac96d10562602214c06d09de10a2577c951139225b2380c82f13ba29a443b86b11732255a214c06d081a0d9c50582db066610a45ea850d09ae0b7c67685df0ba6425c623870121622bbc4bb4701a1260b7c3804b7f92462dfc4b44ced8a1a416428684d705be424c3698de121812f5603688a985b6282c00b815d08ce1352380cc470da6221c4408c1d14a223a42bf906d0de510a600b815d08ce1354150c52320310a7e5578a7f0da642c20aec0f7021a0342036c2df00da10a40ae88a90b164264380835508c2429c5ea82a1220e01cc66885cd0d16184c14f881897ab118415087030c260a7c35642a188c22c34150881891a7))) (q (ReplayFast.packedGroup 6 0x2e64615888721f933b626b9100837b002c39785930b1601b419984eb160e17740de84eb12ae260449c84d71b8a2a2a0dec40d09e2017c19982d909ae13ac87184f10a3606f458a90dc837b4554121820103823c5438682770c1a1aac8108cec80171cbc00581bd0dd645fc2c591832309462e6948734a31300d469851878d56303a8c2cc5906bd460e230902ba0561ab28c0c8f1125a24d47ca865f0d6e0dd4101887710de39944f385150e6216bc7b4c0670ab23da2057c0af073145fe199835b0bba421c7a6917d8d6621c452f8b4ca2f70b8c496517981ce0c2a8bac4d122ea0342693c011001e349a786c6f51e1a448a8bac469099945c656882749e1b19a48a54ea38c3e1a52454c15d17b106f6397806d001606f47869171115217448ba835d1d4545de00090a6a28324dc5b689349d4743ec0ae916908c21ac44378a510de214348a08ea3099945d6874835f080e43ec0ae83870d0645a45ec850d087e45cc266850d17b145ce2348db6999b04b449b48a98e5e01b42c5800b037a3c348b88ccd0bce11848b988a921d92176516885c999b1c5c1af84070bce45cc8768519199945ce619818300e2094c13b5171801606f439783ab0752173c2ee87170a7e1434879815d0de222545549110a10b421449c82b9130143ce49e90f3130545a649c82e321c1458e2518540a2bb0b8c49c514b85c624d2786c1bd00ee3104005872f1e1a1184707513f90ee1f546ab50fba1ee260a83cc45512b53c3603b8c4100ea164c2c58f0d20f201bc0658f518a3a1342786c717229537ce4c18979129a1ac41ba8df29793147426881070a8922e61ee8f508ff73f843fd423f88c23f62114c3dd1e1906f65e4872f0b1601b40de85d104521184356825104a609ec45c4229986608a20dec00b0e2e2f2416c872f0b26162c2f3905d08c20d7451f8d6f08a244fc24291410a6206f40088c0d001e3e5480482e321f506f68b284c9020a017c0de823f0401450638b8b0d0a8a03c471d513f891a3d8c2a44bc980161cbc2c5833307560ea41ad85cf0bba1c5c29f851d0a323d3484a8bc9210e272427184550a1a1ac4438886f14be2ac45288a3d152e12640298eb70136450449e82b9227d45062868bd90caa18448a284c5099202646778820a27f245449e897912560ddc6df50a79952205282ed0e906be08a4308861722ca016c00a913f00ee1a2a7eccbc90d5935be51f851d1ade133a5e4cd8f04a22f2251fc3dd20b91fee3098c03214e1a2a005c72f0b1601b400586eb0ff628fc7ec86ad04a2094c8688a6709a528fe3fd872f00161bac371858b133628fc29286fd0d5a4514309813d04a601c251fc7fb13361cbc00586eb0b16133c26680f50802017c8aa907522391fee00586eb00da11a43fd8a3f14ce353c2918db78d5609dc56891210061353e386914f09a128fe397858b00da302c6a78611098a1c323fdc72f08c21aac2c5806d0a4a3f64642914100da17743fd491784923b0a3fdc07504f61fea005c72f0b26162c03684a5147e01d42928fd90bd632148ae86ab08c211a4386806f0caa04748b183ab075217741ac8541048645a408a81190282017c0b181d704020ac448b8981001624a248bcdb7118e2434493897512ae08f463a830b0c661edc3da883714fe16ac4c389169b6f1ac443d8733000236dc5b589189b6f1ac443d873310ee279c42c88710f4629fc65d86d707fa3a146db916f0b5616bc3508379051e0a2c8b6820f1ab545be5b58922a2db0a3c145820f036d36de0708db6a2d70b2444587191c4945a630681c109a2030402f516787fa36fa8b1c72f0b1601b48a0d0e92282185a8aeca3f0e5e162c83ad0210d593f66292807500ee164c2c58c41099a1aac23084690e1a01bc34385cf0b6e0d7c0a0805d1fb128fe397858b00da41d4230851b147e45728b0c00f018a455402f4a3f88c2266c586846d094a1ab4386860b012a19f406c8dd300223e546068a3f0d62203c15c887119762e3453f8633102a1b5a8aec51b223545367d88990a0eb01b428d914d0d5611a4386907509a23eb621b8faca29b146c26684cf21d20eac1d49139a16a150289bd08112f944ae3558ce52165436e05080529d6f014c0758ad89bc31a54682c23d12411cbe3978d0508c2447c89b4d4f980644e25dfcb3d177e2272682c72f223e34147078e5907560ea428e8eb7099d3416397911f00da34148ae8de10dd61b8c10f82b10a5e1434749809b227a03fc1eb805f03e6353c2f1912b0caa436c5ec88d89a9f1cbc88f8de10dd6341410f86e30a5e3a4c89e83d70a320ac48a69161001e00447ca8dd31baa353c4124de19a0a1cbc88f806d06ca0b6c6f0805b099a134c2f1860b22bf1464897512ba08a3e92682c72f223e44ac682913795b60d92682d1370a5e1b8a397c06d1a0a1cbc353846106ca0b6c02e86171f3604dc89c51318a3a44c28a0d14109a144fe0688fe1087a1342397d1190e5e147489384cf07560ea475b472f9a0a4574036915f0a1a14648b185e10bc6392c1d5872f0d52406a397ce4b22320ccc8b282db1c96415c246913f0caa1cbc359513fa2ca0f5c8a28613037a44fa8b2c611044e185a8b1cd0522ba457c28c91191bc245342f483ab06ae45847ca812d201145862b48679228a184c0de913f0919457e88c84cd043e0b6a8aed1190a36) (q (ReplayFast.packedGroup 6 0x4d2203c4690d5600c4137413588c2067410d890b080e0d9402e83630bbe058402d813505b6426c23486ab001601b478182dd05520334659490ba0d20672203c461033a11a4355800b00da1764874898d033a1aac03684070b73417437144078d4e067423085931c6a101c02e805b043617641c390e9001601b42dc890b0d062daa659c6ab0d4e0aa464784c720ca427a5b5c6ab0d4e3d44214917e9217164c35586a716d61afc16e8c8f12151cb630f872d19412dae38487070a46339434345b988d21aac5fe421b8b9a174c1b1419d8016353437586e316d611842dc82db08d21a9c0ce86110c2e447c37e903e833b2dac2dc85e30016118409a82db213611a40368333218e32cc3418f510852413c008821b033a06641174cb386661aac23485b916d6002c6a690c70bc61bac23082db0d4e01b46598dc7028206844854dc782e6178a6a7c14f125135365b584610b720d8c1d5813505b6426c23486a7001601b42f18d4d1e06447c3418f510852392c82781c502e206741174d4d88c20b6c23486a7066635345d99165090e466c4314d4d88c20d9402e805b1a9e327c6a6904f0a4641426a6c6ab04360b741534c9f88d2114c4318ff311463f6c42d4b6b88c216e41b2805d026a0b6c84d836308d21aac005806d0bae05845b586eb193e26347a884690d4e2f24895851920a5327e230836500ba0d8c2eb8161026a0b6c23486a7001601b40068dc7104a2274411885b0caa40925b5c5b908c20d9402e83630bae05841d5813505b6426c234800b00da0ccc5b58c9f1766218c412886510461ac43168d4d10e1327e23486ab0d4e2f248cf912b0a32417a5e4c07100e601bc8764b6b8b7211841b2805d06c6175c16d800b00da1aac64f49f595fa22ca2dcc5b90756118425145b988d21184229833316d627d42dc84610b9e0d7c20390e90b26002c0368bb31b8e2f22829d16b0d561a9c268843f053a414a8b5c6ab0d4e16dc21e8141207f0a742684dc78d561a9c6a7903f191e371c84f45b988c211a4229833316d6002c37584610b9e0d7c20390e90b2611a435586a700da2ecc81f8f51230a1464268829d028216e42db8428a07f1aac3538cb3055e050426385b70e1927d62c984690d5601b44fa91a917fa1184874800b17663d441af840700ba016c1c386ab00da179c0c3904f0852195416e82a7035a45ac4c0894912ea25ec2aa8c910c3e40fa8d6c8410bed45ae358887110ee29fc558885913ce3b148d5894712e645ac39851ab859232828d4c46113ea0d7c203838721d2164c23486a7001622f47a885e7223e1a0c214904f10c6213c7f991a5978e216a827c6ab0d4e46924fac46100160d647e6846908a60ccc4fa8b6b90c6436c00d49f586b217741d486ab0b26162c005806d16d6413c28c851d098e27d4008504f8752002c827853e96d71aac28d85410e1a04548d48bb309a2031c02f81bf054e0504158816316d626044bb897d149b29343584b6b85421acc438887b14fe1ccc6508b6b124946a6355914f0996469e0e582aea34b00440b8909ea347195c5d24d4f819a14946a751a1848a05f4117519f8ada01dc03a80cd0d120abc09b85ca931b2ecc5fe48e591ca26345af519d90c601c4039919b80de292a8ccc13b04ed465e06f89bc9ea303347a84cb3853a07146a790711965465685981cea3272fc46505191930a463e4bc892b12fe41848c6c657200146162c9858b219e44aa5e4c5930e2e162c0058f870a7e2f242868519219e461489589d4a13f427c008512b977e44ac87651858c22459432a8dd323072f648044cb38a4a004264fcf870a3632cc2688c850e1a3dc4066865500223754606885b039e08f430f8c9f054d45fe00881c502fa050288fcbb300e611f630891650d15002e005823f08fa447c898c7150dc5435e32c90249fb3118489e848c9e0701c4039806f1c9535be60b893288fb002c23e8461047e446424e8e931ade174c7044d6f801611f424e8e93047e44642308d6f1c13396489e4d6f80160ea423e849d1d2608fc88c8f0300da35bc05280f90a92150435f85190a3a392c70480709adf08fc005847d093a3a4c88c917f1e0608fc00585df08fa0d5c1d4911908c201b46b78a3f1c9612748988fd91c121aa47b04fd39fa624aa23ec00b047e0d8c1d5836500b60b6c84d8a0b00da44c423e82708e5f435c4ad423f8e5e002c2ed858b1e0608fa8bfc461227a40ec6208077211d442648c8935127a442449b505d8d7e09c2397c00b0bb217342c9858b1e0601b471a8b0720ba1cba898c6bf02151cbe20385d921d22c1c2c5805b08fa1ab423e85cd0d061764234838708521cbc8988db68c131824356515592d221f4491506980da06f2306c4bb0e1a453c33e860d20d142c648e8fd38c5a310a781c06d037a002a397c6c304e111f635584d31c1e182a0dec7131e05002e397800b037a13d458385cf09ae162c1998fd312720acc23e4fd3938a13d426b90b10d6221c452f8fd30d5a09441298b9900353f4e26b845308d212fc56c801b12a6450c7e98954837b002c39781bd0b9e4552880c7331c552c6658c885a9aff35fc54541bd837a002c26b910112ea260c32f898112722b9e5458ae70e694406005872f220245562758b06a203135c199835b220126ce4d990b0a1fb43747624ced89ae0ccc676898112ae) (ReplayFast.packedGroup 6 0x70c26183dd03a63ae414c82aa93df13540e98eb904ae4342485c4f70c2e130c4f745b98b9a174c1b3429b83e6185a0bcc17900da06f414d4325923a2554812895085370034277829b02f2003425d850d081a135c199911909d60c94671836722ca174c4748c471bf20a7c449429b82f217642e6858b001a12ec25c850d081a135c275851906be11f43978df9112a224c41b8a7f222643f20bcc00d09de0ccc00684d702f223ac485910f1366003420684f100be12f403689ee82f3242c14d8325063e003426b833306aa0d3427a85e10bd214342dc8179189116e68498dcf20b22c5c2dc49ef849e3ae2485c29b064a003425d916519c523ae871898085370034005840d09721434275836506be43bc2e7825704aa146c88d41d384aa06fc157400d801a005c2338321064a0a6c0e984cc85371bac2698e0f0d5a0a6c53341d3921601b40de81d28dfb2e9449441d38dfa00341908325026a242c0368c2719c60c84233833303a623ac2ef85d30a1a27bc6608df891d701d45b541d3984e338c19084670032005c1a785db0a1a1734397850d1bf2225441b868309a623ac02c81d3048a08bc0b1812d2281309e1aa8467184d34ee21e868899c7146428e80129983424c44a8893183a29fc61c8c8d92de46ac4b54c3991c22df44924c29928e24940158954984f12748a84b6ba156134a485c00d0642119c48584cc91f711448b141e38d2a1a4c10481e311f52b8e891914b16da279c43b86b322b9242e006832108ce005c37e890b09a6383c85c4a4b87fa1b52485c51b001a0c8437e8325026a242c199850d20b2424c7c285b90d6221c44378aaf14fe294436a86f518aa238489449ef927a261415c905c921714341a7890b0ba243cc8888cc11999242e28690fb22d2290478686f091c732344ab48b98d0238323fdc14f123916e64bd896d0c3a16e21a8c6eb06a23f2237ed115001916e64bd896d1ce223821b1c455164d086e6a7896e826b119c70788b922ca004a006c1350016086c00689e3099a16e489387fb05b500361b191310016086c09a800d1a96134c14d80c71f0e43bc37e8cd306c91bf637e87fb8756309a37eccd306c1086e0068363026a002c03686eb0436440c82f82551f7d086e1998d4b1f0e383c10d85230dfa095467180108dfb216c432861f0dfa3dd447146fd90b6187c2e685db10923d7c411421b8dfa352c7c38333094a216c3d8880f10ca218432c861f0b723c0c47185d304362774557884f08da222442a90468dfb0954153813f13a915ce2b989d4801b0d8c09a800b00da1bf400689e3099a133c1058b6b13de033414e81fb0ff6182438647fb87ba002c48585711a9a1fea485c3dd00e2242c309858b185100361b1913100da002c8b586fd056204d41998a4b001a41a442488650b7220942a6862d1ba215fa525c06d001645ac09a8a4b15c63e1c8678c298ad23c0a571ca4b00da002c8b58363026a10d43078e590ba60a643564a4b80da002c8b58363026a162c2e688b90532206237ec363026a002c0368c7d0dd61bf44f184cd041601c403981c315c606f4485c68b1f22173472c46fd80da002c63e81350dfa41a401890ed09a6457c52546fd80da002c63e8363026a242c37e8f8709a63c0c2b48a4b9852185a37ec4c91cb20aa42e982571e050d8e69d8363026a002c03683331496414c8b591852336183c7c384d31c1e218c0388073053a1acc30a88710d162abc37e86e31871466e19990cf08023f2c8b5912b20d246728c2c36320a601b40058d3b149645ac19991850c1e1bac7c3919ca30b0d8c829806d001634ec525916b026a0ccc45c91851f0e11f430886fd0dd246728c2cd3b06c6414c036800b149645ac19984c90dd60aa412b919ca2d72ecc26490c68c1f1aa4264860ea2bf1aa413b4c7d84aa31f2895d0cf0992431c45c850d05320abc0e1805f01fe026488dc8631092304c430429984ae0a64395c0710e5532ce286847d09920aa412b8cb2a1db13244f050cf89a60a7430b50538b16292c69d8363026a002c03688b90a3611f42649053218f09548d350538a1a414a834c52504ae033c79f9106949734ec1b18135001601b419989e3099a133c1058b6b07ba03340e19069218e433c153825510c601c452550cf93de033489750c7a0d20d8c2f150699a76002c09a820b038601b44d589ef103141764b8897f11ca261269dc00b026a01b41b1905d1a7641a46a58e0f0bc609548af506b82e609bc0d08140a0d3133426782db018e17841d5801520d541964bd898111ca25b282fc4cd099e1004063805ea0bb002c09a858b122634ee00581352206352c7c3886310b60d8c424850d20ba34ec430505d826a002c28d9102a0b703341574b6b826a002c5b5820aa0a732cc828c2570d5932ce4318cb310c10036663806d001a0e8c1c24363826a0d8c005903f8ad22752659c8c117b12e1e2b68b8686c7242c09a800b00da0d8c81d80cd019e40fc82d8cb299172e4432c8c8aa09f10e421e85ca99670ccc881850d196540fe199911b0a46433c863856d00221a045df4363921604d4005833306ca0d8c16d805d0bae3e1c70784cd02c2143428d8cb30a32371e12a8d4d8ada427c0bf80109967209442d8e8b10c12dae16986ea931b06fc0a0490b801604d42dcc58b13a9067612a8bc8826b0674355806d0b72)))) (q (q (ReplayFast.packedGroup 6 0x162e233858b07a614cc6d94a158452002c2ce815d0d06179c4348b0702ae04bc4e286eb05aa091402f86b3089e21bc2098a51079e28541174b078b3a056c0fd89b389de1baa40ec2af1e4209da25dc2eb201108be12a82af045e033400843a384ae2d12114c00b0746158c4d98b07103a0cc4430846916b208a425d909902224022198c46706612c1e58382290976426408883649367158c12a8bb3039626cc1eb83dd0c26055c02f868b018e42648634b07960e119c5bfc46910c52c1e1988b5910c52ba616f9104903b0e8c2b1881d045211f41ef84bb05be4264088801119a112ee114847d07be132426284bb07ae431c8958cb2903b1ac41d18563001621bc5288ae916fe0cc45ac8b0710ca447c4bb81cb02ae0f5c32f820b00be1bcc16f881c96ff119c234911f07ba132c5bf81cb218e184c84c868a96ff119c234911f07ba1aac03888490d16197c30986f310d22dae16f8c0e960f002c1d18ae910e229fc2b1833116b2447c58383d707ba072c0ab86130416017c345909910392d6612b80cf0c1a278c26a90d507ae3b4402f4b0780160cc403980710d16184c0e18bf704152ba62b1859c86630f7c1988611087611f24d9cbb3039605041ee861304561a2a1d1c3a3130a26cc4c14a0b92fe25e432b855520c2233c48a887110ee29fc420885913ce2fcc6508cd90bee38e42d580ed07de3ba24d9c97f11d329d453f91aa8fc32ba437943ab8fc21e3a1d1c3ab0bba0e8c47486a902ba26cc4c0897b1f6618344f182df09ae326c37949b38d5205744d9860d13df0b7c52b49b38ace15944d943a3875617740ae83a305be276e3798895155243c24dfc6e10be923a62868df9112a20dc55486b112ea2524648897a8747093c1d1458b899e133406383d300bd0e8e1d588e9074605542c581cf21661ab24d9c84f234a2122485cbe312f923a61d5800b02b21672370c4d7077a13321d5c15d033a0eac2a586a90b72033c30682af055214340d682b117b22604396897a8c1b033c4f18eb9048516e62b385650d522ff22c5c2af054e121e063817887570eac0cec19d199d0eae1d183ab02b6095443482a71d7e0aba1d7c24306cd0eae43481fb199e06744d5437d86fa01ca1d1c00b0b390d9e2a283af0a85067616f819c86cb003c6e942a18caa295214fc20b048713b45ac423f9b3e056a118c4eb091108061678e6083ab3ae427b419d8d6621bc5548a51033a37dc48288bf03ca25da0cec909118607944be417983f60b72006c97516aa25ea005c1bb0016003420684eb0b7101b6369862d2115002e0dd8179001a135c0368333033a321400584f50e0206740bc806d03761c24005800d0dc213d44e28c850e1a453c33f8f710b26173c2e88b07048600640e989da801701b40dd8179033a3214386914f0cfe3dc400684d700160754275833305422f520eac40d06662dec0e98a0b08c213540668b6b1819002e03681bb02f20674642870d229e19fc7b8800d09ae0ccc0ea800b06aa0a8488741d58b9e103426b8b7b03a62c1c23084d521de033412a8c0d1632374a0e9c4670026033426a419d801a13bc0bc800d081a06740e9800b002e119c19084d501ee034408384eb21360d9c1d587170a8d074e613819d001a103426b833305b63e2c47584f100be442c5ea9093162d06760bc800d00da162c0e9846109ee0d54005819d098627bc0e1890a833b00340e981bb06aa002c230858b09ee05e426a910b019e067487741d3837617442e7858b001a103426b833306be43fc6fd41bb801a13bc03681d5037a06ec613800d081a074c1b381d50bbe0d942338019002e0eac84d82db02f201b426a84f101a201d408381850a8e1afc13a41bb984e003420681d306ce07542ef836508ce426c7c582db1d2a05e426b806d0666135427880cd00be442c341843f002606ec3419093188e23a414f815d16fe20d442a85ab02c608bc118869483ab309c0e9800d09ae0ccc0ea88eb1366425a0eac00d081a309c0e984f100be0b6c7c584d70666442c623911683a705e403683a3090e26fc0068487184e074c11f817908ce0e8c27d832109aa176c00b80d100ea090c00c8077138a164c2c5833308fa075410082b121de091c7618f4c890f0e8c03681bd001a10340bc859303a608fc23383210746176c00c80170b16135407b80d100be01dc03a847d03aa090c71f43a3801a13bc0e98c2719da0032150c9b311d5074e0368d4d037a35342c9858b001a01b40e989c505a60a842ee83a30c1a442a1d1c06d001a074c4e283bf02f227bc26183a2877f1aac2608eb887473534150834f02f201b426a80cf21de0954386807300e21a1a150c00d0b16309c20690ff06bd074e6a6858b184e05e4006840d00da0ccc66083a307520d3c2ee82a1090e3d6426b84f100be442c26181d31d72095c1df42a189ae0a82660c58b184e05e4006840d09ae0ccc874835f08ce135407b8cc100bd35362c9858b184e00342068d4d21fe38d26a6c00d09de309c0bc800d081a135c03683331a9a017c0638103103a0aa4355825504ae135486883df07ba07241dfc06f077d3536036800d0b1635341a782990bba309c26b833305430a8447543bf9ba600441df42a197860a826a6cc27001a162c26b833321d23306885910f178623aa624d08120cd309e275800c96d741b46e94299a216) (q (ReplayFast.packedGroup 6 0x21c453f82cd009e1b5a31bca7f155e18dc7918cea95df0b9437949e987ae104a4d1ca7f14be254448088bb1346138c57783fb0da508c6230849b046106ee1998bd3037526ce4c389bc934726444dd84e51e0a1b5a370c3470c6e15fa2f9c4210d210cc633486b3208221c443b886f13ce29445aa8df708460b94033877702da1254094880685cf210453f8b250dc22802122c1072169067635989e510e106661738983033a162c12285630c7a06642ce893d02861adc4f48b40848b0b9c1228330880f10644d1433185ce24ac11e89830bce0e2c4bc897f0aaa195c46789150d6e21dc42c89e7180e1a545f189b907ee106430d8199127a3edc18c8fab08910b9e0ce858b05ce17cc2b1863d0662167420389751272197c4d985dd02aa05644a488631f36271423483d71bfa017c07f80f50e6a3c6c267889512ae1434576c80306c526ce49389390e6a0b8c8808898880f162c0ce85f30c7a158c2ce814306620b9c4d981870bba05540ac81a11f3627141eb8dfd00be03d45208f9b07ba101c32a8613039a1acc03a887115622d048c044078de21bcc28682df080e133a4d9c58b033a17cc31e85630b3a0b9c2f381430c7a158c4d982b103f639ac434815b1e9a184c30b811d0d6619541ee887110ee21bc345917d156221644f38a51040600947428735126a389476485a88be717cc173893902ba0b8c39a8897113221643998aed0bba4382576c19d124e08f434a861b173e26ca571c735125d17ce555889515c60b9c25d9123229615542ee917b02ba17ca571c2e70bce0e2c0ae8ccd0d662f6443b886f10b2279c5288e8509761cd4571914b042624642aa85a9047a301c211869507ee268a4f7c4611cad207603b851d06590b9e0ce8199150a0b54063863d02ba186c173897512f6155412782ad055206b416f85f71bee11be422889685cf057412789ef05510676173846f0bba26140ce893d130625e446789150b1643d412485630d6221c453f87a31bda2354545861b0c6601f41988d8f15da195433186610c2606b440e914895db2bb46f9446f85ce06744bc85e71256261449e8983119e245412482bf1bae39ac3598f4d10e2028c53f8ab10daa2a2c319846f1d3a36fa64dc719100d2fde27284e3166d0b9e1738bf70ac625d432f819d127226042c5873513ca224a613c4d501ee34ba5fbc2e7033a2fdc2ee8c2698db464c6484c27929225ec4ba8cc521f12fde1738981033a24e4493897b0c3e25d432f8bd5857240025accce90c252c1e32f91250de52956108842310ae20dc5aa42e7833a295417385dd212a04b42ee858b160d282e78a8a0b02fa3552583c9350d6621bc528887114fe23c44558d7b160e2d1630d8994960f29fc6f585630b3a050c4348b970c26185c1ee868b040626444dd863313290b9e358819d0bce2c1c0c38b4510de294448889771296197c6bd82e6968b162c0ce8a550bce2c1c438856313cb2ac453f88d5142e186c4f24b07830e24b435889350cbe23c443b886f13ce294437986f106ea1cc428a85af0ab2084c7b54a55833a29542ee8ae90d6205747884ae9925a24d45e3893694ab42544748ccc942b1e9444a82890de606b414242e786ea21dc4f38a550e6216bc1738f68941704dc78a49ab857e092414448e387fa45da40ec0e11379162e2c781ba833b066430d819d0c7e34bc32080c7049e162c2ee8243103a0ac44d5897513062604471892693571acc4388a7f1356276e36a8984935721dc42c887114fe1b544bb8929047a197c34a48e3847a33da2c5c24f01b2186c121858b118e24344ba898313022524164865f132a33dc4448881047608dc42c8a510d2635ec78e458b8c36162c47789848b171c5c2c589771296197c35b837510de399428688e28b17031c30d88e30a1a162c1588cba8b170ab4303858a91c7031c26884c907ba03ec636481d855a1324303850d0b173e1c26986ab08ce0ab415481cb15d1132610584d10d56181c15644bb82ba1bca0cec1990c3606742ee90fb0992194402d84050822102c16e84bb0b1614346fc85b9912a224c41b8a7f132a3b122c5c24f0d06134426680cd08ce0a8c1c38429225d13260fa81ff0977093c15390fb05be05744ed419d84fa12ec0ae819d0ca2016c20284110816333c5ec850d1c7613420cec27d097606740fa81ff135512ee4c189851256282c359429989ee2c32117d10713c508a61ba894a8333002c11481990ac61674198822f138a37f416a805f07ae3e1c88f422f8ac607ec86a82991bf9066611785670332159443080cf0d5208a427786eb13c60b4c28c851d09762072117c199045e09162ee90fa833308a40cc86a9048a3ecc4bd897509de278c28685190a3a223c007816305d609da122c2450bba06642b286a70452002c27786e30dd60b54169805f208a0a5c8468f1f099e0f3c286901505d6349a122c1990452002c2f385670d52057427786eb05aa0b4c359805f10de113c5288413048a143426486f905be2072122c6a713c6133c14b85b883330574114800b0b3a06644ba897b0aaa08bc2ee815502b225244e286e30dd60b5402f858b10c611a44f190150a1a238a117c2290016167434185e710d213bc37582d505a6091402f815b089e04bc20983cf045e0a4e1768e28833308a4005859d142a05640cc81a1138a1bac13a829304e5) (ReplayFast.packedGroup 6 0x16c2089174998b0b7c353899b09ae1ac44388a5f198a3efa36dcfab07ba03e433d86110d4e1c344cd82df09ae1ac44388aaf14be29fc7df8a8b19f61b6c6ea4fbf96662562662c87114fe2abc5458cfb0db7422c478892f0db633127d5c0f908c213ac4cd4f9185e618340374b0d820e03c488e49ef93de2c327b5c40309a93ac615f8f949ce32c3478d810d211d37de2b190991b07184c4d7859c98f70bd41b24bb1920a39c447a4b678022004c4124afb849e3eba4f4c9e91285075625e81d493d325a41b18950935b24fc22a8f14934724d4496907d164d23664b48731128522b64a98b53127d227e58a8afa90eb0bdc606484796ce201a3efc2f118be01c210fc21f0f771184267908f092104d62b783df02691be630986a9055d13ee23388748993279c42c86630112081c34a44238c5e2cdc03d8261033335042be847881f3066400685e101f225fc4b8898308462ec41184423894a256c4b8897f0c3a25e42a68983119e41e486086b1068e0cfc438887710de051c420880713ce28f466c8123144e1f7c1e443b39556210a07cc00d033225c44bc854d130624544d185e101f2186c4ce80d90d6e21c455781bb046233144ad40f9801608c44ad80f9075b028418cc93d05662362188d13d1e3500360cc85e3134600344b685e112d2197c48081870622311c4b586b317b221c443b886f13ce29445aa842313710c46359886f14a213bc4b4865f0e6a24cc07c899d0c8a270c0638c7b099103e6277800b13d23f32006c311134606642f084ef1ed603e44ab80a1134613bc0cc831112f618744ba854d121a231c36785e3030e129422a831916520b1c08b833f07660b7c8c3800d07590ece3dd8df6875b11544478c8b1a4a081c1258b4a801b11544bd89750cbe2434463850d099a0ef45eb8843108e30ac41b8e210e663c1c0068fab158d0cc64ce84fb13861b9a188c0f912ea197c4d181990bc20c4430d899d0662126c74982311c0a02941d6834d14de218c1d9850d0e6a1be449c82df218d0cc64ce80d90c36243446386cf094a255c18cc0a10a9a115459483470cbe0c6441a8855158e1a54103823b166e33b438d43198142297c5588b331162205a188c9a309de03e44ba81990bc6061c2f0800b13d21bac1588fcb063103e60cc84a50622186c19886b310e221dc4378aaf1082216452880f9188e05744b9857f17461a545eb8b9107e61e0410486910fba232207cc331033217844d1831109de267406c86b310e22abc482861b113e254c230849b1d2608c475880ff01f202941a68d831226212244fc6b310e22ac452f80a1115a1a7c350889e915b1acc4388aaf16ee22d42bf4331833217841c583110c3622b4358815d10e221dc1988aaf10b2279c0218047141e33ac3498acd02921064224830f13593dae24d8e9304622b5e702903a915b06642f0838b13460c4430d899d01b21ac4198c65f10e221dc557885913ce2b5c5078ceb1d0a1a4c566815107e6106473a4311934606642f181870bc212940058f6b188e05747c88331117e25cc30e86b31df22e8c5bb8bd910e20fcc20d814910822f5c34883110fbd0cc611886eb05621adc0ae887110ee21bc5578a5f156221644f38a5115ae3a145668ac71eae0cc41c4833f1bf222b425d4331866225527b5c00b134606642f08f6b0d6621c42778ab114be27a41188953169a11547e689350492340c2bd8bd09ed706642f085e3030e268c0058f911ed53eae1098ec89ed727a42a682310d6221c443b886f10b2279c52886eb1f96197c5638e850e6a41f46768f6a9f2313bc4d14423884612547b543a383860e8a27cc4f91f961b927a9c0cf00e50c6632f854d118e24e417182490e6a225444988370f261e8c5638acd06320a240938f529f1713e437143b3912a225c60e883710b20eca6c1d14b126a0acc12486b31bae21c404d87a31b0604121d9c6930882153432f81bb0765285617182b3049228524f4c44f13d10cc61988c7e9b9f15c40e58dce9347268c0cc8971130a18b447790569f0b096c2c148178096205c2744f7588ce11a47f54f6b8de6201c10981291ed53da60e581409ebf15c40a049a38e2e066482b85e113463da42868c131ebd3da6275912d0461268e0cc905713463d7e4b48db9a06a25da4d1c19920ae268c0cc90571eb21ac443b89e710e22abc56b886f14a2115460b89110cbe2b346e486f30de20ddc5a382e51b71268e4b7865f12a21154358887110ee21bc42c8a5114fa222c37982e513453d6660b8958931b09544c64d5d849a04846ae4f2384aa0ab2790c22505513c5612487909e230ef42684f0d84923642238caaf156211c44034bbd977a4142774ca410e693b461248d6a9d3b3e1c00d4e9585660c0a738c08500fe0dd41cd4e6188c21222576caed112938fe12d84789c7702ec8b64e2989ee0a6426683d70d0a3c6a6fdc0190ade400a6f9c56f07be21aa6eaca8b1269374e54588209ba3095c04c4dcf84aa3fda6cfc6a7097e442a6c7c0cd1d720a626aac00b0461317e2b8825518bd183612b860c9a9b221c0f28d2785ca26ca676c66f06f216a2674c2ed05d60d92668c08101060c22667c00f1ba9331667588b5141d330620c85a8996732cc65a904c99670aa415380c7173d21d62b7887491d725641a388eb17a70ff42bf4b9f8386017a027c87b0e66))) (q (q (ReplayFast.packedGroup 6 0x195c486898111aa0ae444490650cda216442286930ef20fcc20b8d9d0d212f965f28f0b01f12f9603685e101f22f9435383a7874e31ea5f2c06d01f22f946fbc99b18f740a463d870c97cb01b449c84d7212e26044b689750c5a135c3698887066615342f08249046235ac4ab466d846e198c5f2406d80da03e43368bdc9b1319240ab859c994710dc1f14c9f950a1bac2ce81fb05ad2f7638884ef1e162aac64f846917061c245338bdd1835327e277871118c92f7621b84d0961b133c5868bdd14ce034463486ea97a70bd43864b0d85ee1c324dac077002e0f6406884d48cdb01b407c866d0bc618f427788bc8f1b37f426781fb01ea017a37fcb411f2919b6036866d0b1618f42b18d830b3a27146fd814302aa37f435882d710e203d455884cf08d22d04410466d80da03e42f0871109de0d9c785867b0cfa2c34268860b8bfe22f2203c67b080e26742ff84d1018203d489786ff0dcd101e37186ff181d022618182050f1901f61fc8bd280db022403e85e7071601b44888977125225f432b8555047a1acc43b885913ce301c34a8be30cda0fdc20341d1980e2492036c9b500da01f4044858b03a21acc30588710d4e2792305caab0d6621c453f90dd11aa135c30d84cd099e10dc60d8c0322be1ab42ce82510c1601640ad49b580fa022407c870d05be26d4358887110f629fc399901d18aa344449249b5926a246449b86570d6208f474041d1926a24647c0893680fb01b404485dd2152022403685dd0b1603e403e8ae908ce1a9c64f8f0102aa328a03ec9b5011201b42ee858b15d2074478082df0c36167403e9132999324d449b861f0ef12aae03b80750d0d26d603680890bba2ba43548b6b03a10ebe0aa814083a32aac15c87a5110e1b5c6c482fe833b14dc266408980da074407c85630112179c1d3867d033a30344d1858b0b3a26bc4da83af20e9067607c81d10cfa01b42b180890bce0e9c2c5819d19920ebc4d1cd2f0bfe13c44d143af88ce11a4037867d0ac616744d781570c2e0f5c265805f02320ebc37f81129993158c3568b950c8235640f889b52041074607c806d0ac602242f383a703a203e403680890b161c3416f8df70c361acc438887b14fe1ccc46a8919059234421d3c67b07ba122c12183a6850f19ec664408980da177480185630b1603e46c182430e3e0a1c044897712961ac41ba887713ce074432a867d0b5e30340b18b950d5611a44328155028218042ce4b9584863e0c266408981f201b42b1858b1b061774121871f20060a1c5ca8469011219f47d5806f02aa167469785ff13470304268408981f201b42c58d830bba090c80182870e1a40a404480d913452e5607c806d0b16360c2ee824320060a1c26684cf07ae114402f80f122c5268e35888770faa2ec443d873310de28f442c887114fe297c16f8df70c362354455892d125e41f47ca89a311ce080c1088ef513790a1e38f85630b1601dc03c84150cf628fc1ee8b9508a6186426891750e1a186c1c381ad016a036416f843f0882408c49d86b1049221c41598286a0471ac4438887710f6297c53f88590e66235445588f1125a24bc34e88e71dea08dc4de50038b1639ac71485e6a003155478a4ff78b3a04bc13b4c2788c2309c3208d591fd707c44da4fab8ac606760ce8f94984f0f7c38f8c271bf538a62308e291b0705646ac4b958ac6360a475d14522c201c23bcc5551729122e1ee886a811334bc6fb406d81f2178c2f0818700da122c3bc897712de153438286b110e221dc557884111d602223bcc0f90bc201b43bc8fab0d6221c46aaca7f1aa926fe4df86d29aab1c24116901905ee35527d5c0770cf610dc84986b110e229fc36984d706ce41c407891748ef303e40368704891713ac537912d06ce041c245408990ea25bc2a689e70caa022425284150cf6424c4be9089099208d42fa816d0ef21a4243ac709045a21d26eac693077a0da4220843e8db70f7444d406d80da25bc36d895908aa25dc2a68fb71275074638681bba0520bd4606406d81f207442f181bb00da424c3588c47037621c453f8dd521ba0ef426b84cd0d56119c7d58c1b0d0e01d48974faba0523eac38641bb92d224d43168f0080db03e40e885e300da1bfc358867d10e221dc5578a7f13ce06ec84584d70e3e3faa0ddc67d0caa15340dd85a906d213ec7f5cd551f934084607406d81f20744358870d10e229fc03684d70e3e0bdc7d5c2f51aab3e544ef88d4998b119c8b949df801e004431688248db71b6c2f0489f88c213ac26685ff1aa91b6e24d8a6f09d61b6c0838541075208c236dc4eb043d07462f18187094a105436d8c47212633144ef86550d6221c443b8aaf1082279c0e8897712de25f484489b9140613244758bd70d22049c0b687798ef21f8a0e8c5e30db603e44ef84370dfe01e403b889f1f92430c8ba86a70d5601640e8906a93bf03e42f0844d0db6424c62389df113e3eac1d3c44d00ee10fc8389175074e03c42a049df92ee25bc4be86b10cae21c443b884113ce2f5c5f183bd13bd3f268498c47113e13347d5c3bd0d6221c453f8dd50daa0ae449a4dd594fe210436a8b9518a9227e26b889e998b1b6c325800b0bc201dc245c46109d629bc24d908f09151b6e07c83dd0cf601dc36d841111361a9c26a80b50e1a0b7c30d8fab198a25dc81189348823) (ReplayFast.packedGroup 6 0x307441b8859094215fc2d4869306660da422083b0a007251401589228bdb0b042f6828a9fef09e47e94fa79ad622527cccf5912a13a7e0508e439c86079274cc4551ccb33bc683cd0311250d9e0a78ab4843f24cc48c9025126d01b6036821f06ce1c542778b830f521b8c31e8a8518cb03d407d832d09a210ac2a248e59cca214c34d436780da087c1b3827911c90d9e036821f0bca1c542778b8306ce3a643714c4d8a9a341a472c71509de3dd463243a9847a187464540518c3a014210fc06d0752087c2c58f10843f0ea403684eb1e22087c72c90cc87530ea44bb893500da313412482bf11ca162c2ed8923037a1c4c16f87050caa08b474f8eb19efe25ca74fc5630cf62d944d1859d028608f455a48e5875224d44bb82bf189a01b44a98969037a1c4c3828e9f0bbe25141a28eb10cf623944b94eb18e261c1411682f716c93a7e626806d0e261c1432a83a912ee25a43168e298b12248a626c3a912a60ea44bc893500da31344b485db025931361d48977126a241445f806d0c5a23544438c1d185604b42ef8945068a35e42bf815108aa3abc47384e518992c065ea89228bc336642bf43a980da0ea42c58f1100da0ea42ec8b010bb6162c2f0893b12b2252c49482491ab30acc6ac45e18e261c1432a81bd05be3ac42f08d9d92323dfc49b45e198f209242f08e9f1236367449245e1857e092422a8d59128e15542f04c7998f238a2758c7130e0a06f417b89fd045a19ec6d684fb20e63ac400782490036213c6ac88229f171c1433d88749b5b1c243828c231f312c0603683a90b163c4403683a90bb6425403683a90b162c026cec5551aa92c062ec85db1e9a11546ce8b01115623c449e9109123224b432f856310520b246aa85890c3618d4319859d1a9a050c3cc8e249603176c2ec8b009b3b11543508249115623c449e8919125a197c41485890e6218d431988371a992c0615f812d13962534580892a90bb21741cd4d559b5a1cc2621cf7717e90ea60368c431aaa087e275823107523b9c5378107043d3556621806d08c213ac788821f1cb2383a621cd9d00da12940de871305be1c144d685df1aaa24ec4b7892910ea310c33d90929aab1954586893312422f5471588db0f6a30c46aa4b0d9f1618b45868a651231341e1248d06935b19547d382f705ea26b44a8893312860dd4124845519c225ac33d901920e6003c41249ad8caa22b431689ad1aa224b2586c62d11aa2c344434f8ba16224ba4d6c62d0a9a23544438881183a142c4d64d9d9fa601b42ef84a51f162fc66fb8d9d12a2250c4b8845517e13f4e84a8df7025a3f4c4b84e819d0225c27bec8cb12223df44b74fc98cbe26127d5c65f12e13e9e465891112de25647cdc3a712953e2e465891112de25647bec94b130a197c1d34f1f82ba195c4bf4f1188c213ac24e84888317062c2d44ee188560ffc2284ed1868a25321d3c455068a2d4c7be88350c6218bc1d34e8192b625341a290b697e30dd4573c8290cbe24cc48088bb22520ae46e6873515ce2fd431a8633112a224c27288370f462cdc2d78ee1051122b6316892f115a2fc446a4d9d8c5a305c4ad8d9d129938a65ea891c9bef35bc49e4b67801e2d9a6ced0ad0a15356658089ca986f04bc01843a794be11d41d38478984f2554334895a93ff27fc46a47f588c213d463247a98c8e3e2a203c1fb0b390e9e075881681f30dd4670406d80da101c1d3893912f603e43d485dd1292260430f89750cae15543ae8375106a29fc42085f50bee0ef43fa846117cb13ac26647f59302255c22a8ca104fe33823d4c06d074e421407cc0f9074e2f72352c3750bc7092467045e1849238ac39986a4874f101c2c5806d01f2158c1d3863d050e16742f088690c2619f41b282f70e221c222f0c5630c7a16746c18155138a37ec4318f9b08d20f5c3c643a7880e158c2c5806d01f226042f086ab08ce11a443185e3074e195433d867d06ca249c49c8bd505ee186c7fb43a7874e178e203858b0bc2158c036846708d2218c0aa859d1a5e036430d85dd129211844ab8453127225d407c86ed094a260448688c7213a235442c88871856200c4738b270422145c40d881f13761ca4331888a8bc3101c2c5806d01f2178c33d867d06ca178438f84cf099a032c06083d710c6017c0ab8d588bc303e403684070b1626042f1867b0cfa0d942f08563184e41d22f1c06d01f237dc203858b074e38a403685e113010e9e03684070ac603e41d385e68bc3255c26b8c371271101e03680f9080e129449c8bdd1b39101e03687a90bc603e42f087f50d56119c2348863080e227e4e284bf0c8a450a3fac5e100da1ea407c897512da15342f187f50cfa19ec44f83648feb2714322800b0fe9227e38f8f1f1f911fd627a895709ae19f433d83650caa0bdc82286ad204213ec1b487f50b51178603687a912da178449c89810c5a2354443889f1272255c4ba896d161b153476847a980da25b45f2897b0c3a25d449c854d01f23e9c586845308c23a0412486a50ed21ea442290d90ef202d47884e8192ae25b44bd861d0a9a243426b87011e2a209c3f98a0f08ee375605188b4961b03e40368939094a2f946ce8b0d00da03e463d806d094a24e45f28d9d09ea255c124896d12f618744ba86570a9a35ac22a884310ae33846ea87789b3b25b44bd861d12ea)) (q (ReplayFast.packedGroup 6 0x24ec49e892f11e222ac32f86f1112629fc2f646f789de1c5431e86e28bdb26544c38b1b1bd637fa2d1c4a11d1d077e350851b0a1a077c277871517061b8c15885a312a625e46d68cee8b471a8434f854d0aaa11f42d185ed0dee18f45bf46f78a9a1a7c50689428bdb11f438a84a11d1e3eac6d686f68b4741fc31e895088fb25c431e897e83bf1a8428d85190a3a143425285ed08fa22fc4828b6512f225dc101914b1afe364c37a84e309ca224c53f87a3058226ac3a2878f03bd11f6252850d0a3617b434f854b0a3215342aa87630b4633bc0968a79112a176c401847d06c6252a23eccef112629fc46a861b0b2e43a423e8b7f941a251a2d1c5ed119e24544c2894d06c6168c4008a7f130d29e6894894315da1bd23b1c54d094a143428d85ed0d42152c3b18cef112a1e647274763930a25c415985d90ec5206e40d8953126a115412487910f2a0924727895290371e3428d85190a3a143440d907d1f2a24f449784a514f213bc38a86e30dce07fc16b80fb16fe24b4579c363100a279c5794b7f8c361c5449e84a10a92110432f8bef0de129e610188f1115624ec53c892d06ea0d8c7fc8ab31002200c1258a5f112a239c63f872913221f8c5a383cd066e0c7253cc93b059235bc32f85d90de222544498a7f235624dc2b188ac90371e3428d850d14f21c5427786e705621c545bf845510352ee62ef86c490372dfc12487910f2a206a5bfc95b05c6197c37d8895113220dc3998e2d123a2ee4398893e94f31e3428d850d094a17b422a824914f22dfa2f6c24911f222cc4ad8959056635fc1718d9319de0ff44498a7f0f4617b263dc00f002631ea74cc00f002600444274c27984e394263dc0110035305632b89549773177c7b24b7f9d32261253cc7910f2a36a240dc2491395098e0508b4d14f2098a3c6c6cd12ea01b440d84ef182a15342aa896d12f618f46ce8dfd0e3e22f462c90870f1a05545bf4b1f91261cd240dc6cd182a206c4c0481f98f619f41b2481b8d9a25d449c895708aa243446384a50b46028c2728b1f130d168e2ac85570aaa11545dc8635047637b444388891102200c42c87a10b46126440f881b1b9b197c6e6481f884e106c34c481b8a2e206c40f8aa50e5202ec17090d88b47168c4454bb997720acc1248b1b11021e8439087650f1638ea60ac6cd12720acc124895708aa3052507c63102a2283a161cded0585234e31e88d281ab005406a442f8e2a10ba65cc111197131c681b8c70844b19d438987050a3615a428f870702222ae42e58b3d044a186484c84051f19108e3188422954f109c5534c878d52321a3e1ced30f8539160428e449ba3033c6e84fa78ada3f8a06acfc101a920e628a8838885f12742174ab386f22aca7cec25120d5392e0098e4a997301d465c49df8026277a4d1c51d13450df685e837c914b04444524f9b84a245fa7c4c255213d3dd600c903291e7092447947df8cfa1f7a78fc5a11e3d3d7612491469eb315847ae4f3d88c23e726c4c5671b11398628d8f0a8be713d473043ed87da17ca786c0791f111a461f686908e071c0c8054af786422bda026c1ff009905ae4dd8b37132205ac4db4e9f8102020c1854d9d8c7a36520b5c66302d616aa6cbc6631eaa16aa664c66113211b3603686cd19921c542778b830dc631644ce80f501f61b14268854509420f7422849af8ac618f42cb89af0b3133263668715199135ee1248fa70e6933263668c6589de2e0c37181ff18b2319416b4c279e2a1e525f8c4050b2d243e2ab890e8d9b1b344bb8959127601b412482b313961e6c3ca89e714a22fc4583898497e31c4c7c586c509423b124d9c4490d351b36366857500da12945f88c27115623c449a892f20fa24f41648cc90ac622b4443889503ca2c6c6f58d7b05ca138c4d948ad814230ac3cc8b4d115a0992683c2c904be23343ca87990c6618d453e8d4c999324d449b8ca1110e22244408c2b106e211453e8b4d192228246644c2785722fc403686cd184e158c70f82490ec604b413c8f750d961b1c356853704a21c7c683476384921d8c4ad4c278572309c22a82491b2e36740ae87351b5b376c44a4d9792f225cc0ae8d969b3b412c4bf90011101309e4a9895b12aa309c6cbc61f1b992fc638986cd00da1b1c13c81bd17e21c1432a8dad1b392fc617b870500da0ae45f885630cf6387c80c90730492341e3b1801a97e30ae432a8c1b086210dc63c8bf109ae3c325f8c545216a1342586c2e31d3d1d8e0508ec30ec623ca573c78510bd26be87489ada2ca26bc30b48ad8286365a366c6cd12b211544bb896f0a9a24ec45689851a0e2c1a456c6cd12ee25bc4ac8911119601b425287130e0a195436284a11f351b364568b0d12d2115436684a112860dd44d6871315ce25c2366c96900da3d6449982b912d201b43668ff7037a09244e582df0f323cf2586c8ad17e224d467d8df70e261c1432a8d51125a12845864bf1915a3f4c5f889450c5a0d1446a907b110d2fc67e989ad0e262fc24d6cbf1094a06f44d687049fa71284456806d1fa622fc482862d05721b544438799203a1c4c4bc914b1d3f0ae41248e9ea03b1b3413c91549fa712840368b0d1eb31c4c7fb86ca961b01b436682791fa606f416f8b0c915b01b4497895312a23d642a6862d12b60ae438987050daa19544438889115a) (ReplayFast.packedGroup 6 0x131c614c44d0a812ff61528bbd89423b6a56ec5650ace01ca51ccc5106f9223e7c8900086fb0df41a780729093090c1f1884890db095c56e4849838a0a748ca84d28f5330a44b5472f848a151237ccc890de9162e0e48b9c805725644b7894b005624a225ecccf16ce3a640158c7a890f01d403c822718060abc1538487034912e600c8d3887ff183466284c2854b1abc0ef82a50a320ffc25e84ef048612e412790231d7112e61ff82a509e212f425c858a8b73158c0e18d2f0c2d162e12788190156026451c43ff87fe0a9428684a50b721cbc2c5826321261be47be458b8b720a941ff87150dce1b8c7e584050a1a1cbc0ae824f0a3a14642c584d3052e09dc8978163064a4154614888f200516e612783ff054a1464043872b204616e430785711f0e3c0a395c7151ff11be66f78df887ff1cac152851d0a321ea41ff858b88ce11a466282df05261be21ffc2a50a321cac3d4886d177a14343978df9112a20dc762889314fe265430d858b049e1ab442485650d8628e47c383e307fe016c085458b849e162c3634bbd854a14bc39587a90a1a21b43978df9112a20dc762889314fe30ac28e8519132a186c5de86bf10921a9c2338597198a0d7c1498bfc90930a94286886d0e5e37e444a8c2b049e146448986ad0aca2ff41f18f871092130a5fec05d02b6167c1998b4d1d392ef612786cb0b17162c5de86a708ce11a4763859d025e3fda5dec24f12263d82436c27917d614bc66b47a98ac616e2395c7150f521b9a2dcc2a50a3a146412789d51c3e021c395442983fa165c202805e870f40f42fa432f8e3e278c2b1911f1fc61342152c4a509f20a941318f7d1ea22ff434190931d020cbc23384691e0616e421484cb09820e1a214c24f1b3e0aba1c3c467070e11a40ae824f09a2031c6db84290882112c02f81bf054e0ac48578e8711110cbe5fe84f9054a3a04849832f0b730b7c2dc432f93aa2ff41528bbd09f23a0412784a504c63df419791991e050cbe0ae9093065e133426b86d3110e222441b885910da2e948378c1712452ff612784a509f20a941318f7d010e213c35384691e06072c5fe82df20460f7488f86190c36195466c8979129a35444b84cd99bde1bca5fec4691e061a9c8638c7d018e132c800911e909f093c0438e151e06033c30684d507ba408a152c2a519f20b7c5fe824309da093c66c86a708ce11a4260884f037e055c156804d1c69336667c82df17fa135c27c82a5122627542a585650df2033c26a83bd1bb612ec4bc894d12fe26148308cd9207a32426edc895112620dc53f8b1b1d8933e65fe82430c1a0efc2614bfd854a2ff46ed84f913c60b7c4278467070e1aac3538683052633e406384cb0852112c1af805f02ae07f471a85db0c3616e48c882c9130916e60ae85b90de533e627c84d121d210ac1e78cf900b206fc0ab82ad200238d267cc05f0ca2165c2ce8ee7026203ec156484f88ce114c7f9885b109e218478f8cf906ea2fd26edcbfd054a1a0c7a88467070e1aac4f18ddb018e132c8338db70852112c02f835f037e055c15381ff1e55419e23390bd1b6d376e3558eb9055e46546cfc1c510352ff64f182a51473244c4ea84c30aca212616f86f990b6213c42490df10c1130e489824f13aa15945fe42a58ac60a9427882431a5e367c88581c321aa244c1ee84c307be1be430680710d150a962b189e30e3e0a9451c80c7099634bc88f4a39854a1c7c4f18f5109f213441ee872b9b6e0b7c1498a39109e006c4248865101e21844608375059207945fa8dda854b1c7c4f18563147e133c105891310320a94320872a83fb166c0fe85969efb3df44bb506583a6033430690c700dd074e03a807703a53d46066807505da206a27cc71509de2e0c27c82d51f96102c4f885451ea2046a7e0d0931f81417e02d80590ca541761158618a0b3230c48489bca0a722ec48089bc85f30be48b8504d92ee25bc2a68a109227159c4894f219e420ab270ac2551c29411e56881a69db709e476d4beb84f22faa6a1c4d51a86133a822c97d204a24a281bc97912e224ac4bf8f1f204939be30d86df1cdd332e12782eb19952d568868b54a0671bac2098fcaa0470bac1768e4aa03b07ec0b04a0b8396282c5d986131b260f74116868aa01707f40b041a9844206a2800c1ff05b93fe619884f89fef00c41394fe3818e34ba7e9cd7f1d1d3f064b4892112de46344b54f9992a2256c4aa80511239098e13189529f23016c02c86509d3b10041a9840d1d393d967c388609e7f187c11e8c8a9d5b167400585989d1f2b446274e659d72073a6ffc27919ad364e127826e9aff149417987088f531ea47e54d6f9cfa23b2629cead17b52f9e2d58163189d2dfe11b869489f313e43714a7985e629e23efc7df04ae033c79f4a79819a431c03a85251f22074e1ef81d28fbf19f40e487df0ade0f7c30c4a1597ce2c6a436c27904e1206e127827118a609da3c6c6f50de20b7c32a8c5e810f15bc04347639baa09722f6c4a110d9098e7cc895a801b077c3c6851b1306003449c824912ae11544ba850d056617b42a5854d0aaa155c2ac896d12f61d8c31e8a1518561e64131476393060b8c124890d118e26046c98d7f19de0ff4272889314fe1e8c16089b08bdb39944c141df8f1a143428d881b03be24d42a685550aae156449989370dee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7142b5856d0ad200bc0668111098100be08581c5005e17542b4856b0d5202ac2868519044e033c0078f21019e003c16d82eb19a621b475c884885b71c542778fcb045f27c47c342278ac215b42b58b811f5221841d48824805f042c0e285690ada15ac0558519005e0e141138ab91bb61722113c2271f721724038822310d9089e69d822710da01c2017c10b01560714219822f0a3215842b4856d0ad61aa425086c50e2a00bc2dd80331f72033c7c38f2119a60f8a017c3b9076200bc16d8f86898301d40378257091510e65f486f0843710e421e85c2838b02ac085821b1b3e130400c825520c6131c0e280750222431c3448a0b1dc6213a260c10b0982367c4ea84670e562f22260c21b0156042c4ea86ab08ce131c26081c500ea044415790c7026e1a2477241c5802207141578e29045a174c85244c193aa086c055810b2166392c2ea85cd0a3a2cf46068ccf0caa277c2c4448b9cca0aba219c52d0a661b121dfc95b12fe25c473f894c85cf088c11385c4845f14a429586c4843702ac085904f13aa060485e41bf96761bca055c10b015615a42b084f9212615b42b586a7037e2dec5c0807100de219443088250d1223047dc82e70baa21545d28cce837f13e408580ab0ad21584849856d0ad61a9c03980cf0c1a278c26a82df09ae10dc21981bf0baa174c117848b077e1b4c10d448b845e077c5fe8eba877f2204528888910b2424c24541bf8b9209ac36385370d95067e1df82428157042c0558a89187206fc66b85d30b9a175412a819f09f2060466c84d118660b7c1518141028608be117898d03be424c2608a651255130684984c1132a221c60e8c86931b26346e3d04512dd2636849898d0b1224aa4c6c6f31bce224a260d0931bdd06fe12a8243098206fc15681fb1319335e544810b199602aa61ccec715112ff60ef8f99212608bc3698887110230745288c39190e0d140a7891a89171bcc2454a89815642f44ea448b974a24aa243cb3312b5067e76083dd0cee122c85e8243099902ae5fe80190216067c2e983850156121c6e380750d122e1a243cbfd0032042c0cf85d3070a02ac09785cb1bb630ca0cfcbfd04aa02ac085819f090e371c03a80cd0d120ab409b85c4890f095409781310b8a376c153419f82162ff400c80ab186e0e1425086cb09f2335c00c8c37070a00540cf901d1b8e01d4544419f84aa05d47bc8689044233946ed819f090d335e25084f9111e16642cb815702f20e7c12180fb0a81321e7cc86f303be2d5c66b4bfd8156042c74089d4913b19644a341df9aea25c2055c10b01560a4c0ef43a3873e15020efd06517f902ae27c810b190e17542e680ab08ce11a444e88650caa119c2348823104a18b42c440ab8216321c2e985cd0baa13e40ef829f01560e8c773867909790e8e4f183a3001e013400e4ee7913a0f7c44d40ab853e01640554c8789f2042c72581df053e016464380ab83a601bc0558dd0990f38a43068c87006219041ef80130cf2226a5bdc0cf16f6278a669c05b19a53b061ee8ec09d8f0954831810a9b6f153c32c8db69d8319dc5024e9d837e0ab25bdcf6b16f53a1e688892a9d03119c2348bc89c97119c23480309c531b3455c89fd0b89376e11686889b6f17d423786f29b3f11a48284031806200cc2e34cf9844e1a2266cc43708662e1a4c6c1811319335e6bc89469997060421d4cc592b62534495802912e1321e3069065003a004c008803317e130de2e385c304561a225fecc5f0cf200425f8d00f177d2d6632c8954941717140bf813720b63ee2427c5cb177e04dc82d481b84f23352366c5c71806170a261c561070a130c5034595886e10cc2e1443b8b8a10ec2e3457386b23f2a261cc370b8d0ffe268832d08022fc2085c10b0a361b3417781bc865f0bcc1788e8e841709e466541df80ba13b4105410b8d5e042c0ef42a58aaa17da117c98512de24a4028897c82170ffc16f82a509420bb41758edb021608bc7258519065e130c81b432f85da0bac725824f05be021c42783dd0ae61a9c23490bd04d6447c0e5900b028108be152810b09423b6c01c83ff05d60bb416f85d90bda09ac1978595045e25e449590611e3e1622117c0390976224c53f881b0da6135c1178a0b0a3211341dc8541086609142684a0b8026282a40dc89314fe2254615881b089a0eec199861f169a255240dc0130022003c8d5885a8b2b25dc4c2897d181a11341dc836916a90cbe12785631032021c70f80a90b2a206c30d864104860cbc5059008865f14641ee832e9417004466788c10b11206e2b18599223e21a45ac45958ac6303443283dd039605042ca8bb28987424c0ae8cd9098515ce42783dd0d4e42f45028a0b0caa186c2618cd912f225c4629892a898725dc4b78c5312510ffe1ff82a509423b6c261810b103640dc0ae881b212601d403c84a11db6093c662827713aa058c11182a7056215cc7e0481b80ea01e412781c9010e0abc0678db71c2a01c2085c4a10e2a13bc37382d51f96113c0854573a08a321c71444c389423b6c12784c31ea2392c28c844d103609dc0638245030a323c16e854102760efc4ea44c38e2a13e47fc85190a3a338c66280110ae50ffe15284a10bb22ff401c86c5098601e403a8ec10a660ffa261c2a51ea2130c3068519001d130e7a884a10986206c66282450982) (q (ReplayFast.packedGroup 6 0x263436d8fd2874b1c441d2800792fa25dc32b8555119624440188959094a1ac422a828110e221dc437887b06f20ddc42089e70e6616ac2fc8007127517e64be89770cae1554358887713ce2f9a1d2c3a50e2224ec124803118d625621d2c6db0e2225f428d82ef13b2093c30686550cfe303406683a5014e0abc12181ad07fe134435a909301960ef443888410bf1343628d871107fe07140cf84d499fb424c4b78b2f1295312e28d8e61045a1c2236dc51b0db60bd43844bd38d021c1236dc0310e221b6c5e9800d0062312c47489551186242449b8c5512e611545e18fb719760ff42728b8d0aae331e2ac89b0989725644be893b21a625da5e9c51b17a608ac17a8c348db7146c7f345258a4a312a208c569190a319417b83dd198e104436d4c7998f2256266bc8590df90c9e193838481a3003c6a18cfd001e03441f14cd181423cb2643c0cd1a852fde5a089368ec7297c558876308e90b0e6f68bf705852d7658a8dd2903f058c1b48b5d103d319664286750ad20bdc59e4b5d8e3e13ec26b8b5c98170bbc60590651d1d2a360098a8c87ff133c1ff84d1065a1aac45c840509163514157427f957e09fc3844c41819a0bcc154427f85ee31ea003c791049a34341268b47000e1dcc3f18b51036209fc688816c987307c40e74bfd8476188c34a4be99d0a2a5c34a86931e1222825f2c2f30e192f26159824905c206c47018e2a972b05ec817438182f60e025c4c62304721a5256dca8515b627fa5a1cb43126d2e061a280528e8f0dc43a34b7b92920d144b64b43925a39fc4994b1999a222844dd82b506052bae15a89ba957315847eb46cd8b9a15843664a8d801e004458c4a7985ea3eba0bbc1771685299657586b691bb1b9c46e86e294b724fc6488952941703146f44231839e267a0bec2f502fa094413b40318a36118411884eb006229bc73584cd07ae1c7c7028fa0940319f45e949ef92de2b2c4bb48638bba3f92118c03108c213ac28d849b14de13341188c4100ee113489c4231846200c240fd02104ed1f062e7856103f91b06555810d0e19034602d83d300de03421d2c2f3019a3ae20d2c3a503490d261a487c10d210e1e17a901a819725f42a7896e812b00e41da406d8ad615b4038403189d6025428d8a0b00da1b041c3803108c2207c06589ee903f0e1c28d846109d6266c01886c1103d032e38f84cd099e0f5c06080cb00be34bc500886291c729e41b246c193de0e1c28d84eb0e3e29bc04a8461141601b43608b9501961904500806e8d83025428d8a0b00da0e1c4f7856308c213ac266899b0d82238c33e85ff181a3e542cc86b7028621c4475cab1142d238e230851b09d613345058a6f13de0254360838713360f5c38f846d094a296c358887110ee29fc55887d5176223ac7ca8ded1516238c46a48eb8ac623ac69780c520ee01c252dc563181a23ac69780c520ee2192505c51b070e13ac230899b14de1f7c0668e8e93df146c230838709d61c7c89389ee93bf03fc4ff438788c2146c27584cd077a1b0404a803113be25244bd89751302155432b861f070e32424efc51b0d82282c04a846d094a296c57490a912121adc5c68f0110e2277c3198ab122ed296e47490a89417118428d84eb14de1334066824f13b20bbc7d64a018ace055c2cc49ff950a017c37581fb0b3127e614e89f90dd527ae35889eb19d5277e438887714fe279c87e48dd98d23a5a3facd650dcd1eee648896a885325bc7778928812b118404a84eb0a3629bc4cd871f190a04341c28ab917590256230851b012a1fd427586c1099a07162b085951882165c7c88428814f15ac2b6806e812b13ac3fa88b908c21584356851b038a133c04a87bb1e36030405348b98b1e002a3fac4eb0062146c0e28461099a0ef472c86c121261fd432a88b910e21ac44bd896d130224e44ff8bd69173424c53f8841117242bc62a8a01214522e64be8bd712dd1fd6738870c8d831c443fa46098c3a2e8a0e2c51b0389148e2b089d4838b07144ec82ef049e19fc6c78e8e84cf21f452d8a4e806300c424f82670ba613ce38986c481ef0c9c46e403188c2099c5328f7304f203dc2b085cd1c3e277c01840f79ee6099c2308f111cb22a3407b85230a4a4324304805b09e63cf47ec911d0d822a22304c3611ef622e450540f79cb21824893856b01ee4064356870904d21afc2e34a8d9cb211841338a6513aa15ac7bd912709e6148c2928f8700e23a3a544c2f51fa929961289062945305ec0d342678e26099a505c5230a4a004a304c31f224d17ce1648fc085b7158c7c741a9a08e300c0d442678be6308c16d84610be606f461182f70a361c14036867b0d8e003c133860919f90b6e6bf82db18163a3a16dc7df1afe282c16d8704941719ec19749fb9cb2185472c89fb0c3117ce2f9852308c21c1421b8be48be711842758f110a36432a004c0090be5277e1aa8d390d86405a4dac46109ea1b9c0048a8c931b148c55f486d8bb228a2427c6791dad1b6e33b86da90930e14366472b940e34e42ddc15b00ba0d7a29bc17b171114b638a8c6489f3246449b8f7f1275131e2ca83270d9910ce2ea817b04f23de42e389fd04e90ee6363852f0d950ea633c861881ef135426680f713690b6e2918e8e844f0bc47ea41c585e23dc2055c02f037a042c28d8713157e0cba017c10b0156) (ReplayFast.packedGroup 6 0x1cc7dc498d8d4e119c72581811a41243e83c8007111523a666d898491c7252c1a2896e9117115463b48759d72315c154486184aa3a72034c62f00d1216e615895b071600c483c8e6c903f1b9c3228c3e903b08f43cd87df950e339a3d5c49d18011d4e1ad849f1c4e124c353809b0b361ba60a182648db7174c2ec897912e21a460a78aa286e71e64615895b139602841248265127a00bc4b384a10d2224ac0a789710bb20dca348c4a1005e259c4ad85df06e730044c284db090d0dbe1b78373132518a638a860d8dca1b8c1698c3e8c1709944db82c7166d14b61648e428a4b1754363451b8b2a0f8a28bcad320b910464ad907908f10ebe02f8a8518e50eae4ba89b912f50e965578b57029218a453f854f164a2d7c03e825905a2201c3a0845f10290e062b085cf0b2d0df64b8907912b600c45944331886210f42a3432d88c61194430429f88ae259a14bc2791e66042a143c5610b9a10ec55c427f859208f45e08302837b0b2426d8d90827304e435586a90876171433c85ff1c1e0042068cfeb1bf500c64ad8ed112e100365bd8956800f001c28d87130e0a1954018810b131a2f4c05582250a5a06f4292887504fe17e40688c031f2a27f430f86a70b8e1b3421985d311aa2f5444389251242246c60e8e7e800f00c40038297065a0a7c0068007052e0cb414f89390cf639844c0851b00f20a1c44687330e1a0b7c2088b951cd10cb614b832d0062001c28d838100190cb614b80070fbe238a14bc0070a360a5c6188007052e0cc41be83ab0a36307c01884a5184614941d28c7b16ca0cb422a86a1075d0eae28d8f8a8663146c01884ef18961c7c384833107563e5463d800f002213564518c6a875713bc730860b21210cc61988fa30dd10a5e003829707561354358887114fe0a1e46a8a8b0c36135c14386a7133513560038297053e0eac358887114fe265430d8cfb0ac60a1a1d5c29f0e2224ec12480310e220a7c3588871156224ec7278958853f0f7433d851b140a42f414f84d51be63d4a14bc51b000e1c441be8031094a0e9414b83ab04920cb21d7c2b90d6621c443b886f10f629fc4f38a3d0e6637b41ff89871d3e365c57e8a2713790cb61d782b90d6621c443d87331d3e29fc52f8455152e0cb416143af806223e445984a50d6621c453f8ab1151623546f683fd214d0eae28d83810062254c1248ece852f1294018851b0e220df41d28a01070225dc4ac8c0d0d6240a443b89e707561a8414b43ab80621c441d78958852f1954358887713ce29dc42c88711562297c14b83aa875f40a432a82f708aa146c2d5881f05010eae32a88cb12221564159825d1ce608ec0f48694852f3c2414b8ba2874b28041c0892f115623c449d907d126a3e541d290290d621954438887710de21ec52f8a7f10b2279c51e873311163c1c1d586a107fe289c39889bb11421fb44d943ab8d6221dc4f38a7710b2222c43d873310e2297c78386b110e229fc47888ab07fe331c4c543a591e222ac37682df0e1a1954358887710b2222c4378a3d10e229fc1ff8987166e26ec3d587530fda0ba403282370a2e26ca1c0cc8505ea31921bec51b0fbe302a196c90f100d0a5e1fd83fd1391001e0038297065a00c44c6851b033e0032196c00712f61c444c0861f070225d432b832d124e08f45d28bd518ea215449c82b11082267c0d682a4865b001c0188381001a001c463890d0062255c4bd82970e2226041c08975065a187c32b83a511122114152812b035a221c41b8c9112921de460e8247082a146c252827d05de18341d5896d1f660df40b983ae8757216467584c911161a441d581b4874b001c3888981235625ea196c6570aaa115430f84151cee1e4c69f883510aa210c44384e509c632441528ca111aa0cb472282cb217a1a6459b811d0f0e07621c0c00712f61c444c0861f00620a5c4ab851b0cfe1c3416f82ef12720ae446a8887111a30743998d350cfe0e045ca83a4852f001c36d83650a4a001c388898112f6187c01882971272235444387991be10a5e018800712ae115414b86db000e0d94179851b0d0e1c3214bc0070e22260401886db06ca25ec14b8889108a221c28d82f30c1a033430f89571f6a1c3432a881d1a1a25b42a78a030f2606b412382ae903b222442c8887183a2e9449385d10bae0e964b68e7f1291034628d801300220342196c51b137d067e1778708800f001c0cf83a5065917e6009800f0022216a196c937118624240188955094a1adc5c6887114fe2ac43d1898705861d843c38c55126e2fdc6ae82491c7507462248692833f001c0cf832d074a25cc01889550d6221bc51e887710b221c453f890911861054367851b0dda12944c38b8d07fe2cdc4dd87530fda0bbc4ec860d0caa17e430d909315ba145c4a3844903a2177451c45178a2e0d8a2fcc6b110e229fc4c3887710b2297c5f443ff8c663c3a1d2c8e9000d0cb60cf867f0a3627620cfc6db0a36067c3438be51d1d067e36d80071d1e1b3c28d82f30c1a029c06689e113aa0ac40cf83ff212632ea14bc0cd0a3632845f982b109ae310435584ce800f0e9414b80070a36263443a8704852f146c1968bdd103a1b6c747851b0e1213bc730843720e20a5c5c1432d903a13bc36d851b131a17e40078b8314ce13444f8832c903b146c38484ef021a42444f8881c8bf3))) (q (ReplayFast.packedGroup 6 0x2d960e58f2296bb155c69e4b5b95d224e20d4c1a700ea06a259ec46508c601bc353835b10c52c267cf8ffa95bb3b4c45d4ad18cee19e400740738b8a10ec344407188d2119c037c06f00e601c40074a8d8182134a211c0ed084529ee4ab84db12c514fe1fa898e81fb03f429f4a338f7a2202472cdc31183144465f431189ee0c42451c9910cc22e92432c45b1aa92096007851f1861208e3068a850a0a0b543734821950e1f545b98cc30731207e2b1863d0dc6165c408c40d15e9203e13c89248f631a3c18546ff85ee003a366c6e70a0a319a2fcc90f0f221e54159825d0bf239443fd45f993962542203c45b09650d96244848d081e1a1217cc4f5005d099e69083290b8d00ce0ed8e2b1d2a08dc51d878f0f161c943b7855102a5006e4a1861d128d004e6498950801f003c008801300660be4667801b16ca0a8480486cd16ce15845df8bf10caa173c1b2886504ce21dc42c8ba50c3622f438884ff187e140c372835f080d0d963668b6700362d9400982a12012003c00880330ac22fc42e78e99177e19545688bad0bf20be4667813d06ca203c3d886b10c3e2a345d18cbb10ee03b41fa844510b238e468e8ea28d9b0be466780110026003c019801b16ca2b441509009175a17e430e854f027a0d9435b8871155e16040a68b5b10f61ccc43b8859101e1ec411e8ba5131e195432d83f3167a40c4354838b0d9a039473a46cd95a22cea00dc13d06ca004c00780110d9a006c80487b105f2333c35d887713ce1bfc72e8a7705ca203c40885151325204637f813d06ca006c8c146ff8036197c80446cd827a0d9400d8a592011139e350824b0e42342439f86710b55006e09e8365000e23fc35b887108b6004c008800f003620942a688a3100d006e747801a83f318f42b18e2280370044009800f027a0d9417c8ccf03f2006c35888711562297c00388ff08ae203c3d888210dfe139c45182bb028a0ccc40384750aae136473944e78022004c00781f9003604f41b286b110e2139c432800711fe2ac422b86ff1146050c403854b0aaa167431e85f889cf0044009800f03f2006c00388ff09b63a3c36641f983f23034747813d06ca1ac4438800711fe116c36684df0026003c008882105720be466787a3156229fc00388ff101e1ec437f88a309ce0aec0a28e77100e1e1c2ab902d22d91b36009800f002204f45ae836483f3004c008800f03f22b4413b82df0e220be4667813d06ca1aec43d873310ee216463885f909ab344432b8be117490be60088013001e00cc56884d516ce1b345b282f9054240240098011001e228c09e83650d6e21ec39988711562078400388ff030e116c7478c9b0dfd1b362e885610b8d135617c82a12012001c47f813d06ca004c008800f09aa3034358887b0e6621c45588a7f101e1ec445181e117860b244ca804f09be097476687410292117c40344d58022004c00784d500360a848048c11054240240098011001e228c09e83650d6221ec399887115620be41588ba704bd13561509009027a0d940098011001e3a3c26a882085f30a8480480110026003c17c8e8f104106fe0df860c85f30a8480480130022003c451813d06ca0be443282df15a20acc13b81f914650be61509009000e23fc22d8187027a0d940098011001e1ac44388a7f15621b3441088d50dfe228c0f4880705f21c645b246cd85423a3c80444e7901e1ec458d88a30592265427084df04ba07a459b44bd90220ff459b84e703d22ce21e5c45b0a2233cc24c831707950a86009801115a2003c15082df05c630d441042a18022003c009826710de29440198ad105422dbc2fc8da514f62d92150c2a104cd11ae4ce86ea85f3152c0088013001e00cc5688bad0b8e17e42e8854f1049099e09e86b106c906fe4e1881e827b099c09e9009037e1c546068011001e004c5688ccf025a08f4410824f04ee230416f86f31a523cea0dfc13d20120044007801315a2099c66788c105f21cd4410824f037d0be611e8895113230ac3998e2d1042093c13b82df1e760c0c43282b10dce10bc26b8b330035099e09e827905f104f60098011001e001c38988ff04ce1274250801b08d6228c0de8865161204f425e8b6504f2149225ec0110026003c00d80a11d32116c1ba8ce10bf212f441283450a9a3b0c5f08b28897b176c31e8629135d04f674c845b0022003c0098033097a1b345b2837519c217e42b18a2b0c7a1ab409e861684cf1c4c0098011001e099c41185a584f21b22133c00711fe116c3898011001e004c40787b104ce2d947478821049231345b385a31d320dd401a8add0b4a2eec5c58d548b4b08f42ab85a51a120dd4287844511c92b765b9877b142628f42d68a230aae2b72133c0130022003c01986cd104a2b445d685f91d1e099c4104a0d88b6144450642f9802600440078ff7049e0be25e9c45b1d112f0660884ff03fe22f25c6c4ff09192e0e24d84ff1b812c9602c81c31f492bf63208f4888bb11742ad880683771c14383851f03752bae286913a95bb16bc2d686631a8d299e27e8c808a8f14fc2a380fd81fa046a335c3c50cd617d214dc04d020615bc2ce840d06420a6c02f4135826a3d9251cc8fd000e2452500c8b91e2127f67208edc937f127474949bd856e2baa4d9c0ab12cd266e0c082728e9303dc05385950e91029e2b680a700da) (q (ReplayFast.packedGroup 6 0x17fc143801102fe0c42143c1c70bfe0f7414380c10032024432082431a5e18fc2b181190a3a2ae409782e7140e2c0c2e1839f07421502173c5cf11f5071e14380c10122190412181011a5e158c0e382e70c322b4c18880770a32134407885cb1f9e10b48b1431180322ae2173c0c10cee268c00841c7838e0ea2143c0c10c82090c697856308c228fc1438a8d19460042143c6410486118451f80c100323e0c2ff801102fe2ae2060c641048604046978563018211847358a3f027201bc06280a509a63c6c7c188b9109104e623083df06aa0c42060c0070122190412181010ac60304037871f07be338c28685170cf204e41b48b95210e29947a6413989f622e42e440c18ac6387a048c64104860404697863d0ac6030400a801708d203142678a3f1716147408585cd10921ab402b80910a6a0b6408240c18c82090c2b180c100de119c38f83df19c62e2c08585cd05ce0ea2060c2870c82090c0808d2f0c7e158c34280c1137e042c2e681390d5a132c66586771fea10ea143c641048634bc2b1907708c2042c2e68d1309a20f742ff8749105a347c14384a1025e004458181190745344e28e8519098a332e09e8ca39fc20ea2143c01902fe0a1a080c1011a5e031c28e851918cf003c5eec24f17b931168639007140929c621a8292820334bc0638101218e2d9408184d107ba0a4a080cd2f018e29c44f1806f020211a46e84b3f88aa29f225ec2c910e22ac438d84bc8dd31bac2cf82b10dd12bb6007867715fd2b6e2868df895370d3c03745498a222bb47b745438a86152428f8450936b118c2838c5d0c8a450c0e08be107c1193659f81408adb0b7c54d456b8a360b4c4e18c5d0dc5146e373850918cd131e21a8a048987050c6da40a7814e00bc32584c30017002c78844c384f2029c24e86ca886701b424f803b0baa10ca0afc5d504f236d40af8b0a886709e40bd8db5161619340afc1f702bd029e053810b04a614da053c10b014e17540038433158a01dc03a868881ef128401d402f89de1c54017406d84f23cca017c06d05f2042c01785611c3d00be17c8007005e2372036c2f90216029c003802f01ee173456d82f9021603dc2e680a700da131c665806d05f2042c07b84c70032042c2e6871500ae130a263c5cd014e392c26980f50e2a344a07bc2f9000e00bc38a88dc814f15ac2b6806e80db44c417c810b000e101403685cd0c9e07fc794406d80da03dc053851a80db10dc3448ca300ea01b426342f985f21c5462242f98e2a08be00382f901561b9c7e5822f136934fe40785249a7b3f1c62e86491df534ee12782ef033e1c1c21e8aab1f5d34a638a88229987072c35586a7028216445f041898312265a519ca3309651026661895286632564694894a81fb0cc421880fc8213042420449d18f6a38b23abcda309ba27443ab4d358c6a0b2c67b4d1da12a3d3468e8c2e9a5324a4014896e9a3b136c45b88fd12ce2c344984d0d8cf619f40074ce7847a1bcc44a88990efe1e4c39987d704b20c0a66dc8590ed1333e4a982a512a9331e1e28fc48f7f09243df4cc392d2251401489229983257422b8950997f247c22b891c9937116c4b34c4d92e224f44958c4d12f1324e4a8892f123a31344a94c8188b6257263dc92f12662464014892c98ef092448c4c7585c624c204cc09900dd31ae38381110e0917e649982490bf13196124893c853f0a7c4ad4c578a22257a408c8110dc5312e2108d5b03691e9e2ac8807025216b2305c07b1162182a25ac9191aee249214dc94722f62dba148c2910f4e12d20fcc1f9053531061b486551a3d30c637286e70c9230fa54cc39f20911f9e28f87e694571e5c48949df9de624fa4edc4a10e2624fc506895a881b08f415c82e315321f5a14dc5630c7a28ac371810300be07ec14d8e3483f3190c37189f1081a07e23f3c521001d1e9e3f387a69147318413b464d803215b4690447d8c9a24f412485750bd6228c30d847d0c82261415f88d5110e1e6464b8f9f0919228e6ff85630b2e0d744518985186213d472489df1bf9228e49e82bf0ac616640a18dff1256193416d894d0492207412e42db893e0b6a326c563065a19340aa859b08fe37fa326c93d08c209242b1864d130a0afc618861b1146166c0a189db110e1e6412e48a39a5e036430d82bf125611841968249122a233c1ad894d132a221c444888d047a16243cc88590e661a7432a8d331d0e111c7d382e11376228c4bc4c318ac6165c2cc89ad10d2307e57b84370c2519362b1863d1b3a165c4d6886915ee10dc3264c0b8bd625c413c825708c20cb46058c0d08fa2612606c25708c20cb45fb8c0b8396158c2cb8be115ee2eca5fbc2c90c3634bc4ca888d0e663a1c16f8c7d01ea431a12bc5631c2a206469c825706aa01ba25cc43b0b8e348486484b897e33e0c7074423916201ec13282c71db10e2635b88711562297c050863117e2014c1c486a308452fc6050807b0afa09940768ed897cf042413b455f8abe1b4a5f2c5d704f2128436546618cc23304349433d968e0cf44dd4be18d4e184c21b861696730b2459c4bdd85d63d1a5eac5df11a10df64b8897f0c3a0df25dfc94b1286305c4a24bbb9e720aa2512ca2511ed2e9e32f8dc28807100c7c64b8b893a2c242468dbb16cf029403749e38e3e278c0374abd851a2af2538c46714e1) (ReplayFast.packedGroup 6 0x298a387c70f050f0a1c499470f83c60532285c5110a9a2bca02ac10b126a01543878beb03f2053202ac0550e2a2faa02ac93d1262246449788ab11e21c540fc893700aa24b426ac5d911a101562aa823d0cbe115c01a8ce70e3e0b9402a8341066e13543cd88971b62453226ac85913ce1a6c1c68be280ab028422b84790fe61fe45288a130f221f546d8805509cd0a1e49d818912322ef449a85751276265c4438c1d1bee24b4285892f04f23dca0b5c149050e37220a6c14d126e10c449c87e70e2205ac4da893482d7001c498845b115623c42aa86570d6e3f6c438887710f6092c420885913ce1ccc5fe8be3137229dc3848379168e1c8416f87730f1613540b68eb5046e3584072816a829b10c449c8937029a080c003893108b61c4445582f51faa24d432b86b71fb621dc12589e7137229dc5a5414d80ea01e42188939126e27b4003893108b60e2c388814d0d7221c45058fdb100e24d42a585cf1c523f52505c07500f21c441238a78829b08f449c8937115623c449990c50d7618742a78b7710ee21ec797814d10b21ccc32b865b131e24d41f984491faa1fb416f80e5137527b621889390e222ba44daca890fce2afc7cb87088863001c4988711126e26d449985a308b624b44f688bd0dce2a1432382b101f6150c24e8a0b126a3bcc2868c3b0e1215142188c1a941724bc49685cd0b0a282c76189cb06661e6c5818a8702861f5c13c8918941717342b08007048e1ab429b83a3081927b638889b51266168c496893709ae141428184ff150a24bc59987f31426324449a85610b9a2bd24dac5750e22237427f892f09ae15d449b8b330ff227745278b43177a24624d1c17b04a609da4ccce010afd23ee318814d1af123be0c4893a91af056461f46378c6e465a466c631058a054471b44718cce2bba143c69f0d4611c20f1c711050e078a45cc7e70e110cf66cc85810afe052419e489f91aa357c4d54849871a11d2412c7f3110211dc36c89588b6716cc0c0875781a61ab23a4cd69154d1c7e04f87568dfb030c13b440d81a61032330c54d0cc104d600381348be71b3c2f946f781a62e2a360c10f0d8119ae2aa866a89830324260463f80e2440a232c4651369181e33a8bc48b931bdc0174465913e01c2129c9990185034e231825281870944069406f818601ba05ec0bd00dd0326064806e819f033c0374097812e01ba129c46500dd023e047806e81a7094c0374017802e034a06bc01701ad005600a80d28b1f248c3eb89448a67254c4978c1518f114c648f84db12390a361468f4a87631c4407e8f0a8377115c26c834115b100ce31e84c71c3621bc51e863d098e2604008896512ee386c43d873310de294443887a31562116c46585eb03760b7c7dd82ef12760acc7db824916820a242ac8032837718f426389810d6218f4008896512ee288c22d89111196186c438887710de1fa442c89e714a22e9c4c281bb0d261a5453b823713222d1c2ac87310b52125c39487f10a6106ee4bb8a2308b6244432a8663190606ec394850d0fce2bac29785330fe22c9c24c817d06d214c44c789290bba0e1c1d88253153514c622483eb07ea12c2263c0110c7a186c2b180f108ce131c298897712ca25644c28fc90a22370c44a880306c6252c29ac4a11bfd14c62ed8beb1bfe14c44a989db129d14c61648995115a221a263c0f10e262faa233c0f1062312746ff42db981611f2078c46705b618f431f8d2f0622119c19680110c36158c07884c712ee3f245838bed0df9131e2b1863f1a5e0044188846701e20cb430d84c70a2214060968930898f0b24644842b8de233bc87340f1893a140412789d511be119403780f1098e1504228842b08622812263c1cb049e14c407a80bf054e149c80384c68a63431c5388c4481e303ec0788b6488cf0cb431e80110622186c233897712ca3f2437e851790a613ee5288dc288cf0cb430d846712a63c5c48e44678c36004419680a1157a247c78b895e865b18f400883110c3626144b384670c7a2614697861b09f6163c24e88d7065a140424982c9013623345fb8c6489f718f44c28c0d093a11f2243c01112ce18f44c2861b0bb2121c24f8c0d08f9121e4c2846792b6136c233446986e6221a233cc21090d103639583231a710e8e3cb907685b7176424f835b007202a416d43118e260b9e121828798460bdc41242438e26078e38487070cfa1f9a0d4c98512ee2594506894a82ff247c4b38931081a250209cd04312a5040670f8e1700dd03164278aec814b10ec0d440118c82090c008863d1a5e040409c817f00de03140528a6f1d2614c416c8a0a82ff09446978641048600442308a3f03c60a1c0078563018205fa143c24317e1078e3038a8d1fc100460488007002218f4080861b05ce024400380110c7a040469780d903c624d44a9897712f227b4438886f14fe294459f828683c7186c0f18007127a3c044c241e3962a078c358886f14a22c1a0f1c65f01b2186c36a8311115623c449786b107fe21dc4378c1310b229440f143118c361b4c32f8ded06220fd45d143118cbe036430d89f506220e7e5c78e84862326ec358887710de216452886931d06232437842e79302260c49c8dcd12e90a1e74183ff1bda2f7a0e3c0c500dd05fe04880070c7a040430d909511de421a060c15522b5004606081c707ba)))) (q (q (ReplayFast.packedGroup 6 0x1c3e888351d8a0ae40d9894512a604e453c41b385721bb436188af11ea250c4a3866d17c6195c7e1873f06ee06cc39046c3988e0dd43dd8b53182a2ec44738a630e7114a61a28b2a84eb0bbc113424394b62552113c713048609d411387070e122aac1d1c51f15f509d612186ed093a243c250800700aa09d4540852881f303e43678249057e0e8c4a3893f0aaa187c26d80a10f2220921d1c37519c20e8a07cc0f9128114a629486c306ea26a46ee80f9849203e24d4c5e312a91b0e4af8ddd12a503e64af80f912c114a64a08ddd127d0e8e4b08ddd12a909d602a82430dda127448784a115022a7413a8ec512fa20d41248e7684eb2a745408243093a128438989a90e121f9c28f852904561b9c37181ff05621c2428689a915561bb4487800711ba0e8c5f5815b04ea1b0c7d786a9048e166c1998ec313be255254eca8100aa090c376849d121e12843898977128a254c38485290dce1b8c158861b01422a745448b7512d12a26124849d12a6241445f84a1128a2a145f580d91246272c761879b066e2a2254ec249093a254c48288bf094225144b98c470ab62a145f580d91246272c7618a9b8f362a261a08a871b7a163a540c713117129e64b488db068a371436c4a718142253a531c8db09b62c4a45ccfd51171089e389819f044e1f9a4cccc1d1331294e0968054946b17545624a0b8ad227540698bb319b226d61498c32934b145c5d248ef8496054a473c5ad042a16a2391c4e1195919be22d898a8c57060c8af8e0c8c4b0bb426045c98d72294c6e144f985be268a261c62b0c4a414a218cb3700d205442c3422595be19bc7a1421f868a1a7c5d78b2f02a205246a08b3704030ff45cc41d78d622a044c341bd9c023bba080c54d155e29fc4038aa304b21b52052c2c91e95015627c81011276075c0de8cfb0da6221c02a80a50ba624bc2508edb043d015e38a8056837b06f4080c715020202920dec93b014a01542e984f9125e075c1648b1b0142221c7968c2b0f321a8c23d8d2b1671029627c907d00aa02944108a0a814b0294112893b09f241f402a85cd17d6130a052c4f9125e24b483e81d700aa1c5449d8c25126617342b0803b037a09e40bd80a5158906f60de893d09f241f4497892d03ae015461289330b9a20a445588f11232119c3fc88890402239c2e486d2844b13e4497892d20fa075c02a8c25126617345f5821f185906f602a87131369040602b8054813f015404f893d000e24c435084f9125e06f411284311275027e080809f1261040651a88ef126601542e6854b131a0344080409f80aa23bc49985cd146a24b427c892f0d3e152c0eb88ab013e144449b89af1276269437886551a3e2b141b489190932119c402409f8a22156c2ae869f005a22544498c2b0fd21c8c23b84b30ece027c05c4101926e13e4497869f03ae00bc49d8b2117e50346008810101a2166251ac8ef126601542e686a109f224bc0eb84a1180224ec1648cd091df01542ba8821123228d42e984a1180223ba51ac0550aea208434f8a0b89f231ea410c53717ca094401d815e89f3015427c85cd03ae1eac49d8b1b0592221c3cc882106b61d4c4f6c7c11f3d20864f6891900aa13e42e687ab1276075c58d8821111127b602a84f90fc315842e68fef02f62e5413c803b01491e1659e8f8e89f3015427c877b893a01b2080c569020113e668d8919126613e4446842f03ae2c6c49d44f991de1e1402a87d7125a174c24f8c00840308f4100877d0ef62a1c53f8a510f721b4c2388a2f03d63a945b14201806a15842e687d716e6050c0b18599105a186c32a87e083af0154100892f093a01b448c81d7040210bc49741d7840224bc49d82c900aa127426b88ab11e2061c0c489330b9a158451b84f3127a27b423881d71262118408089370cb213e20ebc56109ae138426f8dc30caa19944168991030226ec0eb86f693db01542e68201125e135c44a88970f321d4c410c46712591c3e097815a8b9318d46934467806a158454388211a561f5a100c46d00aa08042e685d50ba641f463d420188ce1154236820112761c54363827909871c544968055123231ec0fc8035047a15842e48937029a12e4498893d02c600b44f98192840300ec496845500aa22ac47884db09c624c4003893d131a130c44381e5040220a46934201932a186c0eb8639040224cc49b85611bf60402261c0550f32087c2618b3888cf01542508c011276136c4988007127a138c45588f11db6087c443889503ca37ac69382878a2a2a7210fcc2b0f322d3459c833302862c0c68d4055850e042c498892f043e119c26d80551275119e143892f021624c422b821f00aa30bc49d4287843e1c3c2338563050e142e2ec8ad4850f087c28589350e2624f414389190e1e158c233892d06ea282c51a8ead13d928d61998143006a28d43eb4a0b925a142c38a893b0592087c387856308ce24d4389893d0cbe3c442ce893102862e9c44a8799106e389439849ed941a24c2387c9350a161c4c49e865f0e2a0a1c27c450b926a0a1c285893d085e0b9c49b865709f1142e10f849d0d8a2804498886d125a283449a42878622087e10f842f050d087e085870f127a24d4498892f1266087c285892c843f115c250893d126637dc32f893b1db61c5448c8d1b043e314c36680a10c360ac4371826509ae) (q (ReplayFast.packedGroup 6 0x1f5c01a83968bf3002c3d585f88e0b0da465345f98e2a19640ae800b0d8e015c13c8ccd10461ea2005c5f90e0a10bc00545f9801600bc2fc845b0e2719644b047058bf22d6438285f90dda05742e681df0ba6251c2ea802912491c1632c85f9813a002c01787070baa17342e9842f053e3312005c713000e17e432c86c30b9a1c4c00381df2126192c38285d512fa25fc333866500162d640558055128e249448488c3068a3abc27184e50e3e221c60e899911f62cda38fc71b05851c4e36185cd013a1c142ea87130cb217e2389c09d03be424c4be892512c225fc33286670e261b4c31c84e109be4162389c887111230744018859131e1c4c2bf8909118633c2389c09d12fe251c1c68ca68e0f3c7c4bc46c382ba1b0c04e8f1e8e0b174c0ae8705013a25fa382c5d302ba195c361c09d12f11a964bb865712f917e678f89790b9a175407e4087849e021c2fc460f9f9225da2fcc46113aa385c4f180cf17ba134c765800f114a183a0dfc715037d17962e68d188b1f0cfc2c1417180f205c47c4455b8cb22f5a2a3c6ab091114ce7028874862b0db418a80ae8a43143c39f44f3974e2f3c56344398bae2b12204c9f701550cbe1aa859c85cf01743238ab683670b240d982e7194106ce2d082c912aa25840d9832f1e3e463c1bbc51108710cbe4aa81b305922a0c04e897a85cf221c55486b711122114440861f0aaa3e043bc88a711da247c65f8927078a0f1c173809d12550b9e52884710f22092c4c941b38a62136c7c089608213305c0c4892281fb26144b880f9831224aa077cf2712f9027e4838492813b1c4c173871301f203f4518809d12e603f407c84f30bb61c4c5188923047a17644a2800712be241445f837700aa027c3be87b510aa163c0a5814501de10bc4bb861f1602263c5e48ea50cb63c72077c2b3049200d422d8905117e254c761871f1e9d027e1bb80550e2603e407e8a310566092453f8ab12356272c4bb842f12a5027604e80fd01f213cc2ed85d9000e03bc48d891f124a324441a8a7f06ee31dc8d5809f125103be04e80fd01f213cc2ec87131462001c07781091282116c32b8f81129634a42178055184e06ca084c533013a03bc08485210d4a03ba084c833192103be07e80f909e617640038909118625844a3845b06ea00d41bb80550492027c4be87690f2221943ea88810f2a089c1cc8a8b07f238ba04fc71305ee1954432409d81fa03e427985db0bb21c4c51886a1013a027c2aa8947124a25f41bb842f00aa356483f409f813a1a8434f871301f203f427985db0bb228c400388bf120a257c4a2897312ee248c01a855b1a5210bc02a89530566272c761871f1535027638980f901fa13cc2ed8a31000e02741bb809e813b1a8415c81090aaa155c2ac8909118625844928b470e4a26dc3c782270b1218cc31a902d166e45b408b809d09c21e8407742278cc63322084c8bf120a25cc491855b0aba187c2c48b471792391a07ec0fd081203e438982270d0219fc54087e7001e01dc084422781fa1c4c07c86c909e609e42f240fd86ee001c2a3888b0e262ef4204832f0fce19f434080fd00aa089c27f88dc8a8f151c3898bbd08120cbc3f3867d0d0203f4003837700aa092411388dd09fe053c623879119261e545e845478bf2210c406854701fa2ef4204832f0fce19f428686550e26001c45388ed123e249422d91ab140624a41bb805511ba135c58845f981fa1c4c5de8409065e1f9c33e8681188e001c2fc814f123e116c3c9837718ed151e3898bbd08120cbc3f3867d0d02311c07e8007110e17e40a7891f08b6151a2fcc799183a160430d90930c1a1b9468780548a8f2204204832f0fce19f43408c471e2a14ce1bb80548763025c5b8432f881214cc07c87131a160cbc17380f918362aac1d8432f81f21c4c29985f9065e0bcc22685468bf31c4c07c8bbd1a1603f400382e7044e0152299c7130e11089e12482268a43001c445842f08b62592113d093188e148422d8227123d14863c88827110216044cb8d4e85e31c1c38282f10fcd102638983a38e0a3b7c3f342f7a02631ac76f800e844f2594442896081fb1c4c11382f50fce1c1411382f505ee003c3f3871301f203f2113c71305ce25ac07c82270e122a0428689691de6250c5dc871305ce311c1bb86ed0be617e4217896e86ef1c4c177819f0a420e8a113c007190103e607c82270e260bd417b87e7157e003a13ac54d068a29ac3df40f984ea0154113849d09421c4c00382e705ea1f9c07c87050caa0ddc5f588dd0e9a06ca1bbc22705ea1f9c38987050caa0bdc007841505ce09d402a86ed093a243c2508007036610241bb89470aaa309a1bbc3770d4215542ab890911862584492803505663b0c38f8d911a120fe46de89028813001c24e84a104ea015438982e7044e0bd43f380f90e0a19540d986ed121e102412482b31b222a245d04377849235520d9c953127e253c83f824910c903e611382f505ee003c38982e704ea0b7c24e84a103660154376890f000e14cc07c897712961a944be40f981f229fc15c8ef71942258207cc7b5057203e468889228367105402a86ed121e001c5f58c4721260ddc3e88801106a06cc76289e9048623544438881183a30ac54b8bb10afe0d144a08945128e136c32b8cfe86ef424c6238055155e354c67e89588367) (ReplayFast.packedGroup 6 0xccc1b48f6685b3144450a41b3859206cc16c8955129e254c30f802d0ac217e216cc2c905b2221c61588ad1666158482142d9859246ac7a589608127294c013401189aa17642b184c7021602ac00880d105b23ab41c0809300e221a40ab89ad06b2184c02f84cb097e19e4082811915d9131e0138a5309aa158c2ec89d5049e1e5c1968d390c36131c6978333069e01bc5ee8aed05da0abc1548601056203ec68f811306d2143444586bd11161a3a35ec9590daa3064443468f952a2d322fcc895112629fc36a88ad12b10cb62b18599065a165a27ec96109b6255223ec44f06b20eea196c86906b20d3c36d41fb85be39ba0e0c5631b3a18f44348597183e185a099c09b092503f625c818104d2103435640f98c361b62013c0fd129a24ac13f80f912e2158c0fc80270266127435e895b0d1e17e2099c27f01f225c419681330382006413f80f912e207e42b180fd03f602ac12a81cb1766184c36d90e9086e334c2f28f350d1507ee0e0827f01f225c42b180fd03f617342cc812f097107ee13f80f912e207e4099810b053e3472099c27f01f225c40fc8985004e0b2449581c1047a158c16d832d03f6050c434812f026613f4632847d156a1afc43944fd82662ecc30984370d1608b479a8ebf218d0b6e4b885cd05b61ffa0fdc0f912e209fc2b1859d06ba009c2cc86bf1d5a070400c82510db604dc13941c184fe03e44b8832d04fe03e44b881f9130a0b24495823d0ac603f44a681c1139a16740fd81f102861f5c3be8a87156227943dc825d00aa0c0c1238b2c838309fc07c897103f22614164856303820a3406989d4851b256c05580a1051a259a0e0c33304fe03e44b881f9130a0b2463281c11d86256a0e0c02704fe03e44b8835508fa173435f80c31ec1009e13f80f912e207e44c2856301fa25344958915119e1c7c24e8a3112f20cb41ba86c514020b2401a89670d86015463281c101a6009c19983990fa229fc5588b5d163626545a79166804f1674244814309ae009a0e0c27f01f225c40fc89850e3e12743628a0112ce158c518832d0d86015407e894d125600d44bc8375003213f436d8c650592158c4958915119e21a40e0859d00be0ccc06c83990fa229fc5588b5d1636459c4ca44fd893a016c1ae84fd013d1b0e4ea824f11be034c0e586db17c21b0a38fc0fd04fe03e44b881f9129a256c13f8563125617e42e6868f8972119c69b87f90d1d17e6487895b130a042c4b384db185d07e638a8c7103f103e613f80fd129a24ac07c8985037e01540a7881d10f9142e069903e890f0ccc2ba894d039227ec32a8679214103f628584870e2a03f22d1c10d0029121e243850b01fa09fc0df84a1001210bc2fc450b8b46121c38a898504fe158c196850b0216256c4b384db059211a458d4487890e12842e98c0101f9121e13f85690942174c6008985090e0e0428585990666256c0a18b3917961e7236dc6130c2e10dc1f046c399a60dca305c7f1089117e614f8c4c8a2f3394345437d8a2e1a6a004c00902150dce15382ed05d6003a13fc97f04fe221c60e837306fa25345ea892b149e13544b8437d84fe221c60e897f0c1624ac52789710bf217341be45f992fe09fc44388370bf1182e305837304fe221c217885a8c17176c1bec373005e0df43d5895a86e709fc443883712fe2614305895b06e6216c64889790ac2173416488ac8d1f0ccc5a64373929a182c4c2827f110e0b241b9460b92fe09fc4438799183a1274305894d1db62614164892b01fa1b6c7c0835b0ea627b44bc460b92fe09fc4438837192225e424e89850c3e222442c800b174a01b449545f9992225e213fc27f130a46ac4bf427f84fe10bc4ad427f88da25fc00585f904fe26144b3829f06fa182c69485cd0bb225e44a6855518ca2192305c97f12e218742a7860b0a522532305c00b12fe187448a88cf0ba6177c4bc892b17b6053c4138831107e1e7c0508bd7078e0f04305437d92ce23441be8d2900aa23444a6871518ca24544678beb12560acc6c88ec3047a272c26e84d9066e1e6c6de87de86fb25fc4b8854f08da02841be45f992fe187c367846d0d1e1b4a005c09d0296101c4bf86c3001619542fc468fa096136c4d945f9813a1b3c8d582c9110e22242fc8be501fa07dc1b945f9813a2534347849d00da17e407e468f813a253442d8b950bf3119c495440782960274361800b0caa09fc4c28c9b0f56015c01d81ed198a158468f84b91a6e060418f872a83ef07dc7ac4397849e0bbc4e38eea84ff001c017898483ef127c813835b01a604bc58141ed9b6a28d40bd827916161aa413781f7118906e612784088297052c5ac86590bf225f433286670372136c4b080ab00aa315412480a1139623cc55887b50d1d06e60a58b590cb217e4598897c82971964005849d0d96203c33286670cb224242fc897d02ba052c58d888d0e661d0c3b388810f7a08f40c4827f1c5a3a946ba91230dde02e42b0824f0812101c389414b89ae002c32c849d0d9617e44be89091186199433382c9072e221c44687990e661a3c38f871309be138482c88a100ce264477a878f05c6203c7d8814b000a06e40f6471f9e222b5c4df468f8d1e18cc31a8ea520b10e5e32c85f912fa0b240ae800b0caa2654857861b0d1a347c2b08de50bca0da44168599113a0ccc0cb8143124a))) (q (q (ReplayFast.packedGroup 6 0x171c1b4885d1d090b0e161819286372b9c74242bf8326050c0c382bf06260a7c4864313813a004215fcde50c36064c0a18083010a362c3bf88570d390a3632a85c883270a34486803f00c60104030803d04ea41640c3808300fe021415f83130ac2173c47a86bb10ee216454387d50326058c1cd8d8106d20ccc2ce861b0d2e195481842bf807e018c0208061007a09d482c82bf0627018c0308041007a00fc8298e7d1582293a15fc561057d0a3601f80630082018401e827520b20a3430d861d06262402146c27506362444005808300fe0204042836b0f5623e4050828c86d700fc031804100c200f413a9059010602142e6869706d6414a18dc275007e018c0208061007a0c6a1b5ceab149d0c6e82c831b0592368474f431b80c60184020803d0c36130c189c5611cbd0b0e0a1829e857f020c042829f0d72050c43b859910b231ba13fc08300fe32aa13ac2751222020c04082c904fe0c2a14fc6b31486362a13ac18704ea0a7c48085690c7a165c6ce81c110d2129430b8a3908020cd447884ef049e234c659427f84ea15a4041807f0f6e1ee43bf885904fd0a7e13a85750ad2061c04180851ade1df4543877f15621ee442b887d1d3e1a7474288f10562186c32a8b250dd6170c30889c5080509fe7428813032509d613f890d007e01040308063007a09d482981871ade1df43bf8ab110ae0a7c488887d037e23c214fc083010a0daa14bc7150d990a3634b8a47016509fe13a81870d7221dc5438d6e84eb17342e788f5121a15a4041807f010a1adc43b8859150e1f546c5839d02860ccc637859c826b329c4b2409181c229d2013c091004e04d45ea8985059212844ad829712ce11a47a54135804e3fbc048c13504ea2614164809112b60284146893d18ca37744798ec312ce186c19985e5021509d601385db0e2a207c13f413d8e2a1b1a09ac027104225e44a6809112b6042c14f896712e209fc09a8985037e24f40508274826b136c3168b128123009c24e8fed026a1c544c28091129a009c2ed85d512e225e43168c9b027904d624e81350d9104f62a68375004e061c4678715130a04044ca82c9106a221c3368ac9183a38842bf8339169504d613c8026812304d44b8813d012209fa09ec02709d604f4161827e827b05540ac86f6826b3c4423084eb093a009c2ba80a71cb228fc7ec8e0f027a121c30d8bb302690a2e01d8a28831744fc35d40f98666124a070cab1057e30f425687a314fe0afc18384a9194237ac36b88d507fa062c27080230e8a1e3c14584ab0ee2050c070862d1562092413e88070786061c19a908712e236fc12f86b906360c4c04d887701f21f54708894c895b03842368a7f057e1b5c46a83fd1bd6062c55888eb0046429a161c5631d5903862568a7f095223543168deb057e328436b87a311d60b0c4ad83350e7203847ae828b02423d143c54739804629fc46a82bf0dae0ff46f58ca103161e8c39387450ece1e3c39c42c391d6008c53f82bf1942062c3d1898705861d843c3873981760a2a256ca7f057e12a436b88d507fa37ac0c58ab11e9613844ad88b30e820cd461e8a7f057e1b5c27088d507fa062c3d182490e721e72254c18b0f462ac453f82bf0492235436b83fd1a5a285c65481e90e4e1d143b3878f19420a2c25480ba85170afc124828b1eba083c51d44a9857e2ac453f84ad0dae32a446a83fd031609246968a1703d21d143c787710f46116c35c880710de0f0c0928a3d22da12a47058dbe895b29fc15f86cf060e1b5c46a83fd118e001c4b184e1031637ac4dd879b05c2264420a8a7b0c5a25b413e90f90ac61d143c791ab0c361e8c5588249142e279451d835b15ee219c14789490c0e195425684a9088a25d473387468f3b1854403479b94fe1b3c183800711aa18b44b6827d21f2158c30d87a3135606b430986170cf62bdc4f24769918e264a3a6c90f100d1ce6255845f02423d72395ca7f132d0c1e04e83068c2b07a480283c2886b10d430a430785fe0b044b88a7f22a50bfe183800705820bfc55882bf0492127472a430785fe0b0453f82bf013a259c7a5849d12b50bfe1608dff013a009a160ca7f132a2c6c1fe87a305c60bfc07082490582062c15f8ab11356097c01087450ee22cdc50b8121066a0f0c423418b831624341838669813a2452183c72b11f2062c486808301022ac415f824905c60c1c3d98a51192e3dbc4df88fc83172ac415f8249192e29fc33488fd1562010401e806100c600fc0c590530492285c719857911a919a639588f914fe0afc23086d709ae123478d83330d6e21dc3ea849b1b01062e39588f90e9a23f473588f5147201fc0318061008200f4042803f0e72152c2b0856317be41641ba866903151d3622d8249100e152c39cc72b11f22794199835b0d7221dc3ea8d808e572ac46d443c38af20f0a07cc35b0936123c24986a709ae03e42ce431386263612392c4e115051c7e50e817b11451b6630d8b168d8b0074007463f80e218fc6a584d28ca31ac4524869c83fb165c0fe86508d7b154c12687908d1f196c30444758d46092c76c84748bf340e42298790820701c408180ff151a0f7c04c44d58e6a132e4f987d6898f030c35644bf9a2e315c2888c1712c906ce60b895e802300e426a85d9004e004404980ab036625944be802d112a30ac4019159194e) (ReplayFast.packedGroup 6 0xc444a785351282176c0c98965116e00ec538827911161b1c2e4824700aa082c514895f0cbe0dd462141938e2a03f604e8beb0e72064c4af85610b9a03f42c24193813a009c5f5819312ca1ce44a083750f5231d45aa81f912c11ea60c98d2912c9064e5f5809d0e722504013891f0d9e22dc280824f032626548d58deb0c3618cc4b0856310321b0c2298797129e20a420684ab095a1734538852d185620dc4af8b4d066e139a0c9c88114a211c444388370efe08f445b883900ce1ddc01a8b731a62064c32f8a768f3b1c2455f83c88e7321b40084219825204ac10c442da2ae0e721dbc5611a4616620d7c1b1035e1ce2195c25104e502a61ad83b7077610b419580a91f1d107e17c884b0c750fae32f8dc3112a225c41b8acd083e216432f84c90d260fac10347498cbe269237fc569094f19dc30c448f8926123c62e8d8901a50fbe069818104cd0b6e32a8b9483ef409c230896503ee1954355856115aa15d4697867505b603fc0798dc3055a2264892910112750f2617a86fe876702dc39c420999ae21da103c39b1d19000e00181dd8aaa197c52a86f1112a224c41b88410b52107c3bc400394822e441d98207072a1f8c1cf865f0ef20a9458a86d50da603b40ee83ef094e07b400183c8840f155432f8207112e2dbc104820f0e923a8a103c65f10b2279c34a820716d91e6e32f887710de216452882090d2918fe067863e8f0f002c6c647698caa2e540ae476387f2074a27bc1e703a703b41e141038ec6040c23081d307be15bc70784f70386442c0ff8eec8ec7040c00c80cd07c701d412782ed09150a6646d86d283ab260c4b8904112f1040e06681030532093c1768eb882070f8c1278461022207540818e0e87c711841278077190e04440ea8e0f07c6016c06684c12076241c2484103819a0aa475c83d7218e040c02f476188c2214481d408d84e609c40b1808c8ebf198c5bf475583963d7a3a4d1ad10a91d1e1ca87e28e8b32644a9408d85be02321d3c8b7074e25723a1c39b034d1d0648f8923141a246a01ec03d0ed1185601e861488eb00f423a421f807a087a290c03d0a411cfe01e8992886300f42184227807a089a25ec03d09791ce601e8cc6867b00f419e4637807a18da394c03d18951c9e01e89bc871300f41c44069807a01a238dc03d1b790dbe01e836e884700f421144e7807a139a0b2c03d02c90f2e01e83ca8def00f476c452d807a14b21d2c03d07491b3601e87628d9300f44d846c7807a341a334c03d1141172601e8b0c874f00f41d34547807a3752261c03d102d12b601e8d4c895700f469344a9807a40b20f2c03d03c9121e01e8cf288d300f445a4403807a3b221eac03d0e910f0e01e8814873f00f44c8439d807a1cfa1cdc03d0e350e5601e872886d700f43a14067807a019a1b3c03d0e4d0be601e8744809700f40254221807a1d020f6c03d1375069e01e8b36832700f468440c5887a149a05ec4eb021502ce2eb8569018902163e6837a81072d9c05e810481030d5406140098216127438a800880ff072c0e180c9017e0f5402f406380ee0dca030cf8d113501062cd831f140d00fe2718cf4807b00fc01e804100c2018c041890d034e2f7c1108911032623f451c810b00fe23d473581ec80ff064c47e8083121a069c0858f11066626fc04d8061007e018c01e804117be01fc040808506ea0e543ec875f01650886041890d032623f417c82208327020c48686690442020c4868061007e018c01e8041034e2f7c0c988ed141a3fbc47a422191f20284041890d034e042c47e8061007e018c01e804117be01fc04080b30eaa02745288ba7122907b660b9052834f064c4768083121a175413c806d02f6128401d8b93034e08840f6434d8cae2e8a196c67f2025099e353826685d31c44408838085872cf46e042bf80de017a14fc7110c19020e04180810d6e21ec3998e9f06120acc16f88f1049e09dc030803f00c600f4020819311da05ec5ef81630d6e21ec399832d122221dc4f382bf13720a7a15fc8590faa3a1432a819311da01fc04286590cbe2424482817b0ad2172c56283690bae0e6c47a429f9212078c48a427f81860d342a3419384fe018401f8063007a01040c98bdf057e243432f839e84ff245415f890d053e244413f809102c6313c478429f8d9e0afc4868061007e018c01e804103262f7c0418081010a1adc43b887b053e2164399814f0d36263c74f83090cae0acc31d82e90f5e213215fc669057e24440c98061007e018c01e804117be197c1618e851202214c52887351a5223c218dc24906cd0b0e030803f00c600f4020819317be197c74288570efe061c2ba8d6e857f018401f8063007a01040c98bdf0106021415f88570d36197c33442bf83260afc3e98bb0857f0afc48085d90586050c18d885f0e660cb61648e9e8637020c042869d0d36186c6ca800a85870afc48085d900c200fc031803d0082064c5ef8187010602146c5877f10ae1a7434d861b0016197c48a800706590afe030803f00c600f4020819317be020c042814f0c5a2a8c755869c84eb0d34244419383260b0c486419384ea00fc020806100c600f415f90530326050c01f80630082018401e9059010602146c5877f10ae002c30e8696857f064c0a18275010601fc0428561057e23d4161890d0b9a002c18d818f02c6)) (q (ReplayFast.packedGroup 6 0x280c1e283c7078202f65a387210fda1e2c22481d90d2d02a604e8027094230042ef8057001201445e98a53013a009c2508c010bb2015c2f58c470cb20024314842f0c36330466d8ba480c315344038791106a224c3ca8225158e11c403d842c805702f4015809d130a02a4055816714a500ae04e898517f6034404e8051130a00ac0548cef1b861bd449d86550c1e101c16f824f0f1a174c2b481a91b4e0dfc0308aff19a6032415440d1813a261444a88971006216409a80d10cca0de420c89770346301c49441a397ca00aa068c0a912de02f44ac809d00a22254615819d1f2626145fd815f100604d41b4889710b23074015838b119603440f686310476283c4bb85d303460dec3e487eb0352112434c41a98caa2bc420341a3983a02f44ac80a9034625ba068c0a912de02f44ac809d00a22254615819d1f2626145fd815f100604d460e802b07161f2c0688631141e0dec0d1c33f0aa215fa0cec34709b22e620afc8930fd2225461584dd08ee037425940d1813a261444a88990e66225c05e8f9312b202a44b788cb034e30ac334839f1c02199c172879304321bdc23c80ad061100ee180839e805702f44ac809d0056014422b80a911c6252c4b78985119600ec19880a108f21fcc3fc87fd14262774399815f12ee0344826854d048e092c0a18259033a058c56485ab0ce20dba0cec27904de068c16f833a82d305cc3aa415f8a6e09440af402b815202f401581679042042a068c09d017a2564054896f12ee042c2a6805108ae3aa205ec167017a03420b3c49d00da0346054896f013a261446589770c1e15340688051033a24a45d384f3112a05a40b3883719da29dc39f404b8892012c3f8419d9fde034404e81a881a302744c280a901a22efc3078fef1b8e02744c280a901a22efc7f784eb010e4252068c0a912de25dc04e860f07163c4411483331436127443f9092817b02a404e898514a6123c1278a0b0ad2417c80087570812072c5d540a9817a034424e87ff0ac21734054894b013a26140ce892908ce1ee444b83ef097238b4134893b0372206402881c58016370a0cec0bd0fc2034605e85610b9a02744c280a9129607dc0fe80ab131a03440e2800b0de6225c233892904f201b45f583b9033907f6054894b12b202744c28bfb03ee3eec44a88031c620da444b80bd0b9a2874233892883ef02a44a58959017a15842e6809d130a0b7c892881b037224a40288bfb08ce201444b81f71c6102f604e80bd03fa12746ff909483fb02744c280bd224a02a44bb894b12b2042c2a48050817b027405e898517f607f205ec10b1e2202f42308355010e41dc31f41fd849e25dc04e898503fa225463f897d103202740548313021606a2189c0a9013a11840d441fd92ee02a44a58803106e2c9c22988191d8907de6208dc2815302a42b085d90bda09e47f889290626127c1ad87c1160611f47cf886903fa07dc24943138bda09e418940a9813a17b413c8ff10151141e06989d2897b0bbc62f448f8016371a04ac0950945120e4c0897b12ea155432b872c88d301d4179848a86431594190859687771e241cf43a781461b2218dc6ab0d4e2d4c1ba86551592184c0b1864c852f123c04d86a709061674375814305622a4a06ac50718ba13d47e580d510c109060a78a6c83f31a9c246417f8d6e21bc4388a7f130e115453e8aa9178607944ca82e5097904f604e8051848205fc02a8027027a247c07e895d18ea01444b0829712ca0ae40fc4241856205fc0138c7500aa04f448f80fd12ba08f418d417f82fe259409e891f01fa06244ae41f98c5a3bc20bfc1bf02fd064e332839e82ff04f448f80fd12ba25840059024827b064c2ea817f04f204f20c9c17f0d9e064c4a780fd12be090404e8c010942009c0fc89408483257c2ef894102fe1b3c0c9894f01fa027401381f98cbe0e9a0bfc0fd12ba25940c9817f132e221c3cc8c2b129e139459c84691699064e07e895d013a127401381f90e2a259460b806d12bd05fe0c9894f02fe07e624e85a482ff05fc38a896482ff064c4a7817f0ef6257a0bfc0fd12ba305c0bf4193814203f44ae8193128235cc3fc87fd13ba1e7c3fb89651cfe25840df829700aa0ac439e419396622f544b240fd81fa05fe04e802681fb07e448f819312ca22dc11e817f12be197c1dd84710de203f4543877f0f72215c7528ba50d3638e431981ed119103f60fc891f01fa1bb401c817f0152250401a895f0cbe064c1dd86f305be1cd402a89650fae2dcc0a181631b261afc7c0858904822582054c0110bb2127c05443bb8dda064c0fc891f02fe257c32f823d12ca22dc44b889910b21ccc5d2869b1c723a8c752861b0c6625840d385631e76140417286c307360044222894082ff1bb40c9817f129e25942e681f9123e00444a0846711120ffc01a875b1b46225c40288b70776186c36a82cb034e222c79b847107350eee376819302fe253c4b285cd03f2247c008894108ce22241ff88970ac222dc2f285990666050c3eb87830efe28b442b8e111aae0da42228d1f0caa1bcc71c84aa82ff17342b081f90326259437685350b3237940a1817f07761b0c30f89608a6b186c1ddc49d0b9a07e448f80fd0072064c4b282c9132a221c44687990e6638b402a852307de0d6c3a98539077508fe434823e81e3158c07886c283f3) (ReplayFast.packedGroup 6 0x1ae46eb821510e221dc43d896515622164399871116820c2c0f180e312c2275c310861b0c2a3f7c7de894e84771a6c34a81e907ee07b2117c62d059204f465d8962843b21bc51e887710b22a7c1088c5b1745086609e8d00842b001c09e809112c5056615c813d12c622dc11e8a830d72007c438887710f611b453f88590e6637b40ac8167078507f64ae800712e107de12a8f68838b15840fb81c504a61ab20fbc5cf0ac20d6c0fb82511a7107de2b086ad038b1aac0e281f7167a07f424f827a83fb0d6c3e08f9f092507de35585cf0ac22b5459e835b0f822c0c3878f59038a21a406989071c0a03fc15681f7085e09ea0fbcf910cea024c13d41c584e60d6c3e085cf160605ec38741bf8592120a0dcc0d3091212341ab8b6700bd06a603387ac83472a7c32e839e82ff153456488e70859052e5a38d99067215fa09cc91f000e24aa09ac13d12c6007c4a784e509c622dc36786d10c6a04d40a581ed02721dcc11386b310f61ccc43b89e710e22ac412e8e250496365c0b685aa8297253c30f84fd027a258c00f891f0c5a25742e88563027a258c45b8ac50cea05fc4b34135929e139445b84e30c6a08843b7862d027a258c00f861502a6092c7de401f8d7208f443b887b10b22a1c399801f02b2059c09a83031dea1b440f68ba5131e1fb420e814b089104d611e86b910f61ccc0b3887710b20564543801f026a38e460381ed03461fb4464841b04263a6a0d1c23d0d7221ec399887710b2059c09a8ba50da20c2c0ac8a87003e38e40d38c0710de28f44458499083202c4572839a82cf0b348bc41358d7221dc42c8159047a2a1c00f813482b318cc29f401f803e008c0ca4135842e1ae44378a3d10ee21644388a7f026a263c31a81a70736109c212888b0931052e35c8877150e21c453f823d026a08546b141358d1a107436a839b0596069a085c5530aa21b22084c0a7001103f67e58dfd11ae3672078c3c109b212c2062c1591b95029e05480c512d2042c24e809d004e029c76d8108814f031405480a7013a009c08580f1027a04d402a914b01f904d608580a9014e03c406289690592027401386cf049e04d413c862d097e3ddc37c4135815203144b4809d0212009a07ec30711263dba062c0a7013a009c07e812d00aa02a408586cf018a1a9c23080d30d86072c82f90011755031608580a7013a009c07e812d00aa093c46f86cf0152127470a89d5026a059c28680c502962efc078848d06ea04f443a82df11821bd20b3c09d02161274054802701fa04b402a80a7049e237c70a89d5026a1b3c0b38a6f177e04f425f837502961d042448333194e1f3c7084135804e1b3c06784bf0269059e12786cf14de2f7425f814b091a2d9c43a82ed001e046c61440c593aa385412788df013a009c164849d0d9e143409a8bdd02961234244808716ce21d41ab82df05da017c37c800f018a070c30d84348297135c7cf8b1b1d7215b44404135816a033c047813d03f2116c26b8a33163503f6085849d1db6042c24e809d004e029c05486cf177e09e436580f1027a12fc07e824f026a2dac7b74135944a04f207ec05508560c1c44940f189d63c444df8461010e3822053c0a90d9e236c4ca888114a203c4053809d004e12fc6fc40f181e2027401380a9182e17ca078c0a911b62654443896901e23acc49140f18152029c09e809d004e236c4ca888114a20712054c10b093a37fc08582c9013a009c3678167025a015409a80fd01e2052c05488c3124a08f40648cf70c66370c4498897113229fc3f488590e662c6c34d8f3b09c20b941b3822120b21d9c2898417112a20dc72e845f1d4102a605491aa82cf042c04e80270d9e248c0d18055026a03c40b341a385fe27420b3c14b1d6104d624e84eb1e2211843b08a371226033a085c08d0216254c09a8167011a253c046809d004e0044506893e82cf02344a78beb13b637fa09ac09d011a1b3c13140dd9b620e6a068c595064d032611d8d34815313ec440408d811a0b2402a809d004e09242e480251d85023623680ab027a136c58d88871856087409e406198fa072c2d182ac80af15645a3405181ba02e2014c66906050026014802b0012027401380550e2a2fac0964009805200ac02b842f013a009c02a80610012208409640098566092404e802705c600240288dad1edd018604e8027127e04b4410809d004e00244a98a0d00a100a604e802b0e2a08bc0288d29037e015c013824f00c200a404e8715045e01440df800b085e34a4013832504f21494506895280c3002c4a38943204a246c13c8525128a14440464029813a00ac38a822f00a234a4314861b037e002c013802900c22694490406184f2149450689688053027438a822f00a2115c314861b037e34a401485290a9e311c69f892480af00ac2508c010bbe176404e8057001201441c58027019202a44928921124618740ee842f123a32fc0508061049603442ad8db710860b9441b842d16d9034630e83ea815300ac064800b094230042ef85d900ae027401380a912e625ac6668c530c3618a2064c4a11802177c04e8027037e294a054c71509422b0c60085df0bb2027402b800900a20e2c01385eb0cb2311c054824b04920154314861b019234144b4869503ba215c42a88371082139c2d483170be9032632c8a4f104e2abc41f88550ab6))))) (q (q (q (ReplayFast.packedGroup 6 0x29dc5a34161923e020c09e8963009e25744a780890d6624c443b886f13ce29440b4816112bd05a62b089d50ba20fba0b0c4710106250408dc65f050e0dd4398809f8b5e1564216404f809e06cc04f404f811224c404f857502c2093c4a7856913a6034c0e58181009e0ac41b98cd9094d013e0448931027a258c04f86b310e229fc12788b70dae2cec027409f811224c4041813d12c615d44a7896515761ae4438886f155e2ac44208a51119a027c1588fcb0236257c0ab89610e26081430e8bd90ab6153c2fb847104961ca20abc24f0c8615a44e980d307de2ecc0e585e919b20a4c7ce411b827a258c04189410d7221dc4f38ace813f04f44b1808312821ae443b8a8710b221c455780891262253c4b28abb049e1bac30d809f123e046c0a181571df233ac4b0895f02d2141a0abc13d12c602244988965129e2aec08d81430106250435c8871155e21dc42c8a870dd6186c04f891f1cf221bc52889e71082093c2bd815702d2034c4e98acf12bd055e4b0871303f62dba08dc6eb0c3604f44b1808312821ae44388ab1155e233445b83e5176a2ddc2c382c70aa60d0c364409f847a2df40a78a61131d013e438887b009e29fc39981eb0da9013e438804f14fe292c1e140838106257c4a7815712ba153408d809f045a13fc7ef813d12c625744b0861d12ce077432b86eb204a0ac435b820520821e6c122c24b085908b61168964813f04f44b1895d12be044404f824512c9027e24d895f12ba046c1348f9f1fbe06e44b386eb053224c47e582d506ae027a14cc13d12c60b8c52c426980b209a44b28abb08d609d616982ca84d304f44b18111048b305c4b382151262093c4ec82ef0caa09a208dc95d0236091432281ff03ea259460b8298848b046c4ae849b02223e7c13f824512ca194c60b8a6712ce085449889d905de34343008107055d09167cf861b0936190c4ce82450373034c13a81b8848b04f44b1824509260ccc4f542458d0a03fc5b282ca8237186c09e8963093604444b0864b18d2195c27f827f048a193c533835709123cbc069891f02e62f9c08d4245827a258c0ff81f51782259c1228c7514b1091609e8963054e0b7c52c41578106257c09e8963129e055c30d82450c9219040ff81f512ca2584001829992ce08544cf8930848b253c04181570c36257c24d8f9f0586337448f80d3027a258c04486b7126221dc42c91a3174a258432a865f097a259a0abc35b027a258c24d81571f3e337424986a7013616740a186b7052e21c4122896482af0d6c09e80c502ae1674354856704f63d820abc49b027a258c0a1815701a62e0c71e86b712ca026c438824585922a42062c5dd018908b609e89630d7221c453f8aaf0aea22dc4b0829916ae2d7c03e84f682c304f44b1895d0d7221c45578a7f0c72257445b896111b60a645af876311c1020e4a781c512ba126c09e8963045a0afc27f827f0106247c35c8871155e091448f895d0a02293c4b0856913a6034c0fb81cb203a058402c8baa848b04f44b181c512ba1ae443b8a8702c60a82041c2cb02f6126c27f827f0222020c7e58a6717ce3ffa041c11109fe091404186ea848b05ec2eb849b00ee113421d85411ec607e2041c17b093609fc0e2811106e607d41228a670c9e017c05988df0396020a122cbe7048a3c8447f42bf827a258c0e2895d206a2592116c13d12c6044445b8967045a259410a86b9126221c44ec8675074a2582116c7110f39044615f89670fce04f44b18111045a0bc44af82f50e22259435b887114fe210410a8931049e0c1c17f822f845e2572183c965027a258c45b89610c3e0d345e38779082e391217fc1c90ac62e7217acedf12cd0bc615f89670fce147c09e8963045a14340c182f10ac22ae47ac8e0d06d243241948a65129e405476f42f182220afc4b387e7030604f44b1895d0d7221c453f82f10e2225948a98c3512610bc615f89670fce08b476f42bf857e257c286813d1826258a15fc111045a143415f86a70d560bc417f82f5129d0bfe35380d308c605d42e285cb209e3f7217ac13d12c629941b48c0f0b850bc63558111027a16c215fc50d043221bc5288cef172224c481f89608543053c775411185420bd415080790222149a150c2df0a1a1f9c09e89631542259a116c43d057e08b408882a10e050afe32a813d12c622dc15f89670fce1a0433e895f12c20bc44b2861f178e1ae45d1887110ee29fc4f38a191c890bc604480bb12610b2e0448930857f195428686f1112a2aa410c4269938e41020cfc19f126109665cf86da840b258409e896312ba153c30e8ef90d72375c5bb833310de151c2fc894e80ff07240e1807f001e0f4478682be82b3039c1e141458bba158c3c2411f8e3216ac2d4811f080502ee38881e305e234ec38486810fcd022613e821910e221dc55880e113ce2d044b2808905be31d4170896703c61c444b083a30e121f9c0a28681047a257c5f189b906f2047c2164089856604f44b1821910f61ccc182824910e22ac412f80e31c560c0c0f08b410f4622dc14490d90242081404480bb0eca1d9c3b7836706d6054c221868e828b09f463a89670566092409e8963116e096435c81591bae21c443b887b12ca2ac442c87330e222d04699830b03c6275c0a280e312c2117431086c884b309f463a89670566092409e8963116e) (q (ReplayFast.packedGroup 6 0x13602687e713b1013602680090caa2604177824f04ee058c601867f12ee269c89b4095854e0584157404d85de093c13b804d13b232e408781aa809b002412782ef04ee058c4c0897d0caa01342608c33151e25da026c009049e0bbc13b8075003215940888469017e041c55585c10b6e287449480a90b2e32c4153804d03fe017c20584050a822ea404a40a9800e00a412782ef04ee058c11e800908b60c344c088cb06660d3c1aa894b12b21ac40dd8eb710ee2a1c38d818c80ff184c03f8610813b1f9c38640938fce3212046c007005101562fb81af0be9009e1aa8b02801738b432f918a8013002404680930016015404e802705821ed417182b9060a092445980ad0a59024e04980a908660422054c311012702740058092810f04c461c402f877606d2008c6a90415002e008800b005e13ac043402f801600bc1278011015214cc4df40a98016004408182eb001e02a470289be815313ac76540a780b203d4118400b813a002c004406d8ae207da030c78d1bf100ae21f800e8017009c01480a700160184015400b80221b3c24e806d004e07142e685610ffe0fbc12b800b0972060c0c0826b1a6e0d54054848d09ae0b62054ce0501562d9c0548598815732c444782aa815321a40bc82aa80c3004430d8a0b11b500ae36780290022093c357802b0f0e282c4e9905f01a64004030402b9bde370a008c0f70022029c0154011813a03dc055825904a202a412789d30ad200ac046891d04c60624008895084c7023448e818912a217342064259813a02ac05480f7005602340138cbd12aa3cfc48e42518f2e385a117c8c11edd082e2b7860500de0ab2054c0a901ef1b3c00440a9815200ac046820b04f20274131806d0baa03dc51440a9841600ac2ed8dff04f2128414580a8845b00840118264843f015449c4219804e260a0dccc5d0371085630b8613086e0dca102c65d16fd07ee0a78eef048209740748068824f15c4339400582da049c0028b5083831a7c2bd8052833f159419740d58a1203520b0c0f50029056e53b89b6827b19545c3413584a2266a088c10f08d1011635c887b0e6621c45588045058e359c0518a930d46092c0298b1d068a0cdc07389b706161dac11e81528113197c350824b08e20dbc2d4404f8d7221c452f8aaf068a087c86d402983f62594088813d12c6013c45b80890d6e24c4438886f10f6297c52887331e0e056c0b0895d026a208c28186470e221bac4b382b1145e00a20b0c15b027a258c02781110d6e21c452f887b0e663c1c5588aaf03f622dc466819e82b704f44b1804f08aa0fa409a895d068e436a09ac13d12c6022449881fb12ca3f2c12786b710de29440888c310e22259c5b789611bfa18f42b18505187e09640e185b907b60dca088c15b12ca08bc2ba813d12c6013c0b086b702b61c5c4b2887713ce21644388a5f08aa11b40888215038224c40328237042e084c34d8ea30d2a27647848961026a19d44e4895f14ee16bc424834b192a11220e0c1c102b625940b0813d0e2e0854376804f12c61adc22a846d026a08740d441c182b6259409e8bc312c5056e027813d12c61adc4388a5f08da056c26b8a7116f1067e2618b3282b70584388896718ea0b94367804f027a258c35b88711562297c5578455116e081415886df05a63f2c16a83e902b625740cf88cd04d2130c14c415b87d21b3c027813d12c61adc437845508da07042b08a2b13aa056c2e882e7066620e456c8eb7073e202427441c18aea0fa409e89630d6e21dc4f3887112be197c53b8219030e3974116838b0eba179c0e08960845b297c02788b70f8e2d3210cc04f027a258c35b8871156211b448f811b12820d642ee8a710dd1046e4378a5110ee279c08d415b8ac216641d7815b02f6099a102c1610e22259c027813d12c61adc43b885910e2297c43786eb0c36067c6fe8a850e26036459f8be8833f0584388896705ca013c09e89630d6e21c45588a5f155e115445b895d119a0874116839f1e0a0bec0f68f090ca105860fd89650432058413a8c3e82c30b7c08881610e12259a0b0c219040a07ec4b2804f027a258c35b88711562297c5578455116e0b9463a8fc71f9625741f488cd045a3b341348161033e0a665bc84750d9909a675b80a30afa108a116c13d12c6013c35b887114be115423688b7043a0f94116839c843307ec4b282190dcd08b60a48a71010508660fd8965027a258c35b887110820b7c0888c3f0e120862102c1fb12ca04f44b186b710ee2164438884105be044415882fb040a30fc10c870b0dca195465b421985be259c63a824f054e32d461881ad12c21c4c501895c840b0ac40fd86e712c907ee164813d12c61adc4388a7f0dae013c23681350da906ce7c28052833f11cc45884c282c32b642c181510985020e7988478809f05844b2813d12c6020c4a086b910e229fc8d5896110ee279c0448931009e259c088824f13b20bbc32a867512be0dd44e385ae82c3013c4b381110e2202240cf404f843221dc54381b30b42058411e80831282253c027895d10de294423881fb05be31d412782050caa1c4c62f80d310310816041894102c208f40d985a1150e21bc528847110b2301c22281ea83f728bc0f5c39d0eea46220d9c95f0cbe086443b886f14a21bc44f386f312be197c0b08e5d05ca22dc42c8c071192) (ReplayFast.packedGroup 6 0x2dc22684550c36087c30681b109ae0b0c29585111b86225444988030fd212c41de8705087d06c610f8455021e186c3758fcb06b240cc1de82ab0a22370c44987e9096212dc26e901f074d02de08480a90aaa01dc10c87871af501de20a81090c42188c1a68107021e186c046829f117a147c0a687110e12135c16f824905660a443d290d9051202dc0d883b0803f0d34083861b003e0cb430d8373069a01e4083801f0772158403b846d021208643c383dd04ce006466c81810186413c1ed83df06521ab21efc2c302ae1bac07a85b487b715840c0904f0032030c66c89d506520b0c0ab86eb053a3f2c0a0844b1b65099e10c810302221584310819b13aa0f6c038836d1b86144444a8045047a1dfc1be838f04ce06521eec2190f0e040c03c801f077204442b0846d04f616642cb814307ba087c26a821887bb275419185ba876f0b0c1db43db93aa239403843b98ac20ee42e88072803f040c03b845508da042405485550cae32441ba883b13ce2fe43f288970a1a0f6c10c88f705861bac00f8fff0e6a150410f844b1f950f6e084829f0bc605321ecc103006a368a151c2a304ed0f5e067831087a703ac261437b9ffe1512165c45705c61bec44987e901e20dea160c2c10596017a1e7c55508b614445ff810287830aa4355831087771434188429188ae35c43c9855d0be217bc2548290877315842e88b9502f628742cb867f063e0f2437e43b780e20c4a039c17b00e50ed62b38c50805f083c01743b187360e9a1d7c2b105921bac08343ab851627520aac0d3090204be097815502c209ca1d4c007043d0e9e3118621034d0e960cf80ce84df01d4043806283330584137407b8142359c5e8807b0332069a1d1c313226a00a21c3c45f04410dee3f4837b078e12c21bdc7e9100e301412684a886e7042430e80a686df1c4445c43679fd205021a6c61f02110946128809285d3173c2b082e8867b165c2ce85dd10d10cee358887114be3c22093c69507ee1a6a03fc12700fd000e30f800281770bbc05d433180b216e2197c4a50a4d00562528014802f129400b40d7894a035a194c4a50f2d0c9e25283e0864b12941f3402989a600a2189c4cd00510c462678028819f033c01441c7838e00a2183c3d90051031e0638028819b033401442f7898a00a217ac4f500510bc61e9802885bb147401442d98a3200a2165c4f100510b0e2778028858313b401442bf89d600a215cc3dd00510aae1e7802885430f7c014429987ae00a2038c07100510a2e23080288477008c11d427b80320eda0afced30679011622b815e8087010c02242798852041a078c45701e109d601083a684d7000439f426780461c6a131c0250ded0966011861484af093c1b9417180ea05c2060c567018109562b3886284a315a4427423f8ad20ea206ac25501a908c638882f684571194069422393ea043a10dc31f1531055e2688028801300240ab41d58012075201ec0090079082e0048e1c841300245ad41ff80120eaa006c009001907e60048b7a83ef002467441cf80121c020dfc00920ad06be00490e48357002487c419b8012421a0cbc00921f506160048fd083070024582417d8012066a0b0c00904f504ee004871682230024493410f8012231a084c00912f5041e0048980820700244a440f78012255a068c0090bcd02a60048974814f00244b64095801217a2047c009130224ec4b78d151251013606885c280731544254401f8012128a003c01f05de093c003803900ea09dc0be822303060a9c15783b101ea005a01cc01f05de093c0038277007205ec0b9848b0d820ec405380168073093c177827700721ab409d81850b7a027201cc24f05de09dc0038039030a04dc04a86c1055d00e6229824f05de09dc00f80071866122c069809706460ca402681cf054e0ac407a801700be04444ec86550b6e424c01c80a9011e1ae465d8208811f00244c0800d011d02a622783b4809b0bbc619824f003e001c0148059002e04444ec86552126371c19280ad09b62c5a00fc2ef049e09dc00f8c8f133e27841118cb1010e01340c285610d5a16741918096809b002412782ef04ee007c647899f044632c404381ad02c601340bd8c0f0b3e02740df865501520d6c1648106803f093c1778277003e04dc111829d0915007e12782ef055e03d4800801f01ee093c17782770b6e060c04e40f78012093c177801f181e0abc07a80b5056209dc02680070dda1b042f38095002e061404b807904563ebc4ec850d0a56337407b401f849e0bbc15780f5056209c413b8163009a007c1c3817b032e0b7404e859f0caa0ccc08180c5020f0024083897b12ea31b44a441078d6e21c443b8a7f13ce328462489728207001c376890f011e1adc4388a7f0dae328427e408f801225ec53d860312ad007e004824f05de0abc07a82b104ee01340038103020e1b0404a801718063ebc11f808f13b214ac297859903f2007c4bd8927210625d207bc90f003e03da083c24f05de30cc2b0823f0b31040e177824f000e01dc03c8095030a19fc2b0821b13b1007e35c887114fe1b5c00f853081ef0024003802912f60b2453d8a33194102b6004901112f502ae2b283230b3902a600386b710e202a427e8bc28153210453f800700522c6c26d861f199d0136004824f05de09dc0b1898112fa01340c18a4d12ed))) (q (q (ReplayFast.packedGroup 6 0xd4c18241198d7621bc51e8de3129a0dc42878ca480031aec000886f14a20a544a68297127904361b18327047e0464082810d18650d8e66c86fe860f00a46a58310852f116c4bf86bb10ee21644378971217e187435e821d0672081439f42959ede00b4891422b82ba370a0d8c307036107be4b889eb12f106963038675009905d66328dae81ab25c42a7821908a61ae44388807155e21bc51e887710b2210453f85eb02ea0354527892a81ab31944b8854f01aa050c5cd40d581a605cc4b886ab0d4e05040d680d5052a09da0bac8e9132a261206ac54f051617ac069811d08a6233c06a86eb0c3617dc2fd8655078e1c843838205170e14844d0413d893613fc06986ab0d4e08644bf813d12e21ae44388aaf034a1bac30d8ceb0b0e2df44bc8143125605d42eb81410c0217120d2cab101a61aac22986a7056208ac04d849306ae3f2c49e8c65168221f44038143125615344bc81750bae05042e381ef034908ae10c8dd704ca2edc63281431b9e24aa09ec97f043218f409e894d09360d6c14b413d92fe08ac6fe82b10c7a086435c887b0e6621dc3ea80d30d56114c09e839901620c1418582df047a24ac60783b4827b15d410c86b910f61ccc43b8a8710e225fc08e836906ea0dc41b68979201a24ac11e8d11027a0e3c5b9819502c6084c0a1806d073a31943a88806827b25e410c86b910ee216409e869a86bf24ac4348285850a301a0b4c2190bd6196c0cb86091746301c4b8861b064624aa055c219129a1ac44378877150e21640cb897f04fa02ac0d4865b078a143c1b884450e9d02ae16f856112fe080c10282370426186c1dc824f13aa24ac0c68143090202ac1948097091504d60b480d302c204d21a9c1170cd10cde14583371c0a00a4188840120290cde145848d092214bc200831285eb193c02f8c5d091a03fc37540f385ea0a2c2358dfd01e60cb672c849085730ae41894145854215bc30840c5828a0312191c5610e950c860e4867d0c250ba68b28bb3001e01c416e831285970ae41988bb304cd064e3338192852315a433b8290855f184414c805e847f003c7f0823e853f11143328bef050d0a4615c861084df18cc0f64267858201c40fbc2b903630b64189415b818e00a2091c2bf05163372062cb3d17062cf466e8123018a261415f81c50246056c06289770a22304a062c12302b6135c7cf86d90189056e26b8109020e086464e8511057d048e04681c5024607dc0ad845b0361056e0e28b3d02b625ca0d8c1f7038a048c59e800704ce06c47ed4267812224da0fbc1c50246023400381c508b602a40848555167a06c476a81aa8363092410f815b8c3e2c5c26b8cdc82470234083897d12ee116c7ed82490183001c49d407797b2041a00ac61b06e60d34083801501ee13fc7ef82190dd601dc09180a90f0e042427f815b1706040c3ae837513ce2d5444b82e31bf2370c10f850d049e3f2c16a831306220aac17880cd13f2033c060800e82b72cf41e7828a8247186c1b9834d020e005407b810900ee02a427f86eb05623f7c10c87870222048c355800b02aa087a091c111047a02a430d8fdf0432043c5c181030eba0dd441e89e716aa1ccc44b82e506160a1c1cd8117074d01de7ef84ff04321e1c0e285610b42086403b81110306174421d80b680ef07143758187047a007c069828b07de0064288837d1cb6110410f84811f9636cc66c8324803f158481590771a92067a00ac61b069a041c084862308aa007c00a80770432048c0fb815b043d048e30d8373069a041c084862308aa007c00a807704321a0c05486570aaa048c16186eb02b6087c7e582d30362040c64883751052095641a8b551aaa297c172824b169a0cdc01e41b186b2113c20983bd05e2063c0d6833d0bfa1a9c2b3884507ae225c56d418f849e0abc06680cf001e09548d0415b8152195c2aa8d7a8247186c1b9834d020e04243118455003e005403b82190152195c2aa810f0a22370c69288951126091c40188370fd20d8c08181230dd6063c10f82cb049a13740ad83a6831f3f2c1ac844f08260c9400c8565064217741734123821e135c28182cb180a087c05a8fcb055101de08480a90aaa043c046829f117a08c40a687110792135c3438709040609242868793101a30141d984b0802b007c1a68107002a0f241b740158c360dcc1a68107003e005405b80770246063c1338019070a06c2133c56105cd06c65c390770d12376c890418f8ac243241a98c370186164c356807103022e1c67c814082470d3408382190f0e186c1b9801f002a02dc0888103021208642888455021e08f46e1837d112a01143bf8803074e329c726838f136e15743c981290246063a05bc561143a1744864859680ef08643c3861b06e60d34083801f002a040c2b080770b3a165c0a185d10222086405b82c30dd63f2c0cd40b78996370a03bc61b06e60d34083801f002a158423690c906be287419189d5033500562b082e90b9e0e0461b859906b20d3c1b480c3002a01dc05b80710d5902de174821f04320b8c1174077876a066a00ac0c313aa07dc7e586eb055209bc1618505002a025a00fc373069a041c30d8079003e01dc05b856118c6173c1c083b9030216641ac834f010e030c0d8821f13aa3f2c04b82ac836309f40cd40b780ee08643c38109003e0dcc1a681070d06) (ReplayFast.packedGroup 6 0x24f46d78b411e3204f202dc00901a60a2c27f8001093609fc02d81b101aa06e41cc405b8d7221bc52885110f1a22a400bc6a7030209cc0b085d700e60bac619400989fe000424d8b8d0012005c10f821904920acc171809b1c0a097c3ca8a511ede0eec37a40178002002427f849b171a026c13f8319002e00ac4e980118a220042015ca410529005e5c68e0509fe0c1c18889d30a1a0046520842a801313fc24d8b8d170612241ab81b91c0a0bd2000c0010432004435386ab0516034c2888009043e092415982e319de396c44a889302221e643d18173051206b403581408013005c08181350011007e2888dc30f1a1e1a00bc0d30516144435586a70206283405483ef0302025413981a11b9e050400a810904161e1c0d685f708de2e42008c001043213fc0088017043e0b8c081801f0a2228341178e5b01520da450e8110803f087c17182b30206007c44a889311321e8c39981af1c5a02d4088802906223a442868a1d0152197c733401f85c61cd437a87870cbe143431e8dfd01520ae405b801e802f029c10f82e305660924081801708b608bc7b7819110520db444c8553007a1ccc753401780c2018c18340118432040c0088523001302a450680088023029c10c810300222834288845b015220a481f801502122e447458c8b112a0ce411b8e210079004627f833700ba1bac634801680030044069811d0516000435a887710f61f54399802b00ea233c4a68c65127a04641598dd700f219ba015c28b0d5604d40aa863d00b5004601586b510e221dc43d8ab10faa1ccc0088075119e2534632893d08b60acc5a08119100e375c0928079862a2d1c1cf823705c23a5203ac6b510de294400084ff052a370c31e8dfd0ac6195430886131d2207cc5698da508561bbc7b74011800201d42b184ff005631c400882a1205501d6015800100ea43dc5208209097501d627f856120560d5464f849106e638141a986e68057000429184ff0012016c31e8dfd05a63f2c16a835d161200ac248405b948208ac0cb40099a7a13fc19b8dfd0dd60d4c0638a8480031ac4438886f1562294451e800900020a2c0698059119e25344b88c65127a3bf408c8b4f168219bc70085791b32069c1cf8447046e194202ccdc3194e144432a8369170e10aa000c00900021ac44378a5110e22ac427f806100b20ac462c805b09223e8418680750caa370c467894d12e2319449e825d1dfa05245a78721136e01a41c7822080eb00647bd8e5913f6262443581cd0dbe01e403a8451065e0dea02dc00900b2316407f86dd06c2022a02cc00100120184358886f14a221dc42c8871155e13fc28d846b0dd6016c06c80590c362b7404c809b092212347d0853d0032041406b8075039a27ec32a8dc3129a04645d18695088e19a204cc00100120184358886f14a2022c72c8eff063e006418c80990a2210aa04cc9d31ede370c16f86550c56337a045c00909fe0264632808b12790266004800100c21ac44378a3d14a221c47b78ca7013245ec1ba914a813329444e985692056091c186845b1ede144453e880722520c042a9826a81170acc81c406189fe01840458c5905ae26740f986e3074e124480a8304811703fc07a84911cb200a2030c4ff0a36004472c80f3070900461d183130a5e1232004c0010d6221bc528887713ce21c4557827d00ba004435380d3039601841588fcb05aa27041f480090caa370c0454061839631f412b82df06c63dbc4a68971063625e2008c00100ba09f4358886f10e21fa455884ff207e004437582b11f960fa40458061013617ac12f86a3147a29442888dc314fa0c0414b402b8ad613fc29e853b0a5e00aa030c27d0002017481f84ff00221bac1588fcb07d2022c16a849106a20182045c6b110e22abc17e887b0e6621dc4f3897112f204642a68d97035208fa030ce5917661ac44378a51049e026414e89fb0caa370a015c6eb1f9638142428bdd20660f4400782ed02250046000903f0ad6093c358886f14a213fc30d8645133a270c32180111c0a02fc2488fa10666396418f81ef00c20d9430081c90a7614bc015406193f6022c1534011849e2d9400886ac80bb15ac27f833702b611aa000c6b110de28f4528887109fe0174183800103ea01846d5405d80ba0004145806389fe2374297832d06a50176358887b0e6621bc51e8a5110e22abc27f824f00c2018c30686eb0a760cdc0fa80250666017424841f5955e42ec2888dc3194e116c18081df113a2a7c1b68dc904d501763758fcb07d20b541588e05090a1b74483903300ba0c92031c61b15ba018a030c28b01a606c47b7851105be30cc03041b181aa25fa031cc69049e13fc00b82b1066e1b7c7e587f507d2102c2488e05120e0f8c7b18545065e017603c841509160b7c11f4017849e005c02e840f092238144838bba802f093c02f81f5055a095c0318e051f42005c0d843a79cb23dec30b42f59f96093c17a8ebd0dd50e662498333027906e6702839901fe0b4c48381b8873311ac5b2805903710c1e27f828b09122e347028306852f0a5c0c9438f888e2e8a196c3131c0a0cb20adc28b02b6031c72c8385a02a0c421b9c28b01fe03d4183849086a70a2c188830720290cde14584ff1f960cdc4f88d651cae00a2182ce05062100be0178a02852f1f741e54209832e0b8c104423f8606)) (q (ReplayFast.packedGroup 6 0x152c2b482fd12d225141a28b2f08aa3adc034411385be17ac04c8113128604760ce83ca8227115c1278c5f0376044c30883bd1d2212dc06c80511701044e2f5899d13860aa405a806f1ffa12da020c3451d6e0102086c92f12a6093c2b48099194e0da40be8270802f0034000801714ae18f42b186550c2618448748df503e230fc09886b110de294437a850d1ede158c31e814501aa01c40e38310802f005c52b410597d219a431880ff80961a6a079c2c30ad202ac5928072815719e433b800f019a055c14c85ff1f9901e603484490cd21a7200bc001001a005c332865f0caa1ac4438887710de21ec52f87d514a21ccc05588bb128625a42b48f6f013224cc0c9807919dd03664b485eb1c0e36940bd80948157003400080170002199c332865f0caa064c055839b0d6221ec399887114be2abc1118f0700d2013c49680d796320d1c2f040ab80020e6c358887b0e6621bc528887114be2abc1118f6f1e0e0264034854b0ad22cbc4a2401792a2197c4a98569127e22cc33286550d6221c4437887b14a21ccc7b78099125e064c05580d501b22abc6cc8017163103564ce82ae815715a44358e911e9a026e0bd8da481332c94127807305ba0b6400781c905d62e72039c2c300e60a641508fcb00be01ac0638b6480e728141db40198ac618f416582c301120ba414c8fca801b000400c800d021225fc4a3893712aa448c358886f10f6294439986f308e228bc0398769124a08f468880e5056a41641a0833b031501e678384971cf62c62039c1090d6221bc5288871155e230c4b58345145e11c422a8eb7073e0e6c020c0691b322cba006c073129a086400c800d0002256c3588877150e21644388ab1127a233c48781970b4201e45fe8e19008224ac11e8c07088a0264170839d073e1dd40f68d3107223ada04cc6b1220221ea044c2c30dd501062b08a1d0ba21f6c02040798b42000448782190d6221bc51e8877150e195454f865d172a24ac11e81ea80e70064006865900e6005410f8735112e216403c8ba5022101e60818659043e1cd444a8837192202a4401800101ee0b8c7ba8a1d06d23a44718822f0a1a0eda039c00100321964358886f14a20a6c57186590d6221bc5288b6f10ee216470c82e320fa22ac4148098801b0064000800d0d6221c455783bf10de29444388aaf053619645b791291cfe2b8a00dc01312a2153c35c8b7710e221dc43781510292210442c8a51005d006600d8019002a042408182190cb201cc506802d015222544018ca706d228744d2811080e7006410c8103000203dc08484551052196403c80a90aaa1d741ba82548033006c0008073119e25fc487895b129a1adc021887710b21f540448019015606ec35b887b0e6621bc51e887710b221c452f866906060ac416281ed03462fa45b08bcc803325fc35b887710b21f5400c8089929a0dc42228393066605a200cc2c30d6e21ec399819704fa148c03a80710dd600647ba827b03020f6c1588139157234443448203035101ce000801b104601cc16180790d6221dc4f38243044621bc528815d10ee279c42c8871156237e425d8471050e143416f808b0dd63f2c1f480d5128e25cc02180890136046a06ac28708e20e741cf8bfd013207b44a28d6714ee0172039c6b110de28f452888711562297c0398a1f0232370c2888f6f005a22743b482171c9a010c0dd8925073a017404dcd3320b1026632c809881172a1436f80c7078101e600d80010a4601c403a827b07b626d203ac52300e2093c1618823150a1b7c06382a905260b6466c8156803709f400086cf001a1ac4438807510de29445588a5f0136022c0398a1f08ae006c350819d0a222cfc01d8efd1ace07b200dc6b110de294443b885910e2210455780791316006c570825b1701022e35888711562022c350854f1a5a251c4aa8043009d026e00686b100ea21bc528887710b222ec4b5894312a2077c70c8b3f013311c40218bfd0e85022e358886f14a221dc42c887110822ac455780790036004c5708345004607a40e7845507fa09a426140798b0205440a4802f128e2cbc4aa402f97222dbc32c8211005d01d601890be801b029c00a81090206086410580f7001a39fc3c3829f08aa073c4178aaf16ea03ac534885517d101ce016895480d701c41eb406384920af4071825e80c3158c33a86130c0e069474885d1175a21a40cf80c30b650176125872080b70b84753405982f62eb200fc2c700d1005e3178b68801737242014009862e121a000c4ff0002304405d8bc1117a08c438881e318b2017c32780ff01f6002457c80d30d561a9c62c854308fe04bc2cd8ce5030a0d9a004c49106aa163426340018002126c27f801706b6124c06281c50012034c13f81611c0a241c19580ff026e37f4156801f043202a4088800b043d007e1458453003e31944bc8fdb12fd007e28888a8802f0164004828b04321444053810f01a6047400b821f04920acc1718cef0322225444988990a9e15443cc87a30e661c8412e828906061e2c11b8a3a802f016405382190012034c00c828b09fe000424d827f003e225460e80170372072c249833306ae3f2c375846b0c36043467580a8802f086400f88931082029c1c580150212005c2ad83eb0151016602d800901a60a2c22980010d7221c44378ab114a228f402c897118ca) (ReplayFast.packedGroup 6 0x8644bf8971121e05d200dc01b01ee1e1c1058d7b043d006e00d81df00df3ba4499401b8036255449b91230d620acc550887110de144455887a314a20f5439a401b8c3a006a021c24d1695006e00d912914822dba00dc38b0cb21ae45ec8ef9174621c4437841b07e611244208a510fd6156c14a8b0f07d9004e3178631071201ec3518bcc800b00340008005002625fc30e897080270004006800500260e2c00d80150d6e21bc528887710b221c45588a5f12d6077c3118621167e11c4829839f07363c146b380a30eda1fac132824b0892301c0a9401b802a1adc4388a5f152e2ac443784550c3a18c4317826914a22cfc2389058800b09f41c58043188e006c0878109043203dc3c380a70152435c0ee8455000a22544498897183a01bc42c86270fde0742002c10908aa1e1c05481dd021e370c238839f00ce0e743ee877700de20d40ff842d000a3884421406f955e201c470833f00b9006e00d88cf12fe256c4b8890f12f21ac485f821d10ee1324037401b82ba311c11186b110e221dc4378ab110b2279c5288695003625ac4b4820516de0a042d5840305f63d5a021c27d0086042410c8787014e082c86b811101ee115408780a116520cfc03988951126225c3c98e211082216402e8a030d2a1e2c0ec407389f22dba021c043119e25fc4ad8971121e42fc35c8877043a2164102806f9b5e013e19f805d0739010e1c5801b12d6077c35b887710de21645288b6f05be268c6f0401b809e006c22a86b110e221dc52f88590d2a1a4c11b8f090085006e00d8954809f088c5ac804d8d6221c45578ab1119a297c22a86670cca05ac0c9839d0106028c0af4043843a081a00bc7eb00f10036000800d002e0864021804d0152197c081863d01ee11545068375003202244d7821f056220a406882e30e6a061c5fa8895112620dc3d187a70b5e0a24106842c809b003402185630c7a005c10c8001009a0b7c171821f003240fc1278329196a30fc6fe8fcb009e43a4308867704ee02dc2db870f1b39013e19182e6809b03dc0818219009a26bc2e8819a809b18f400c8f6f045e225444b889906d230ac42c8733009a2e6426b83af143a3444088404d8ac618f4199838d1bea0c8c43482850221010e00b80a7000203dc0fc82190206043c006845500860b7c17182e5043e0134054865f0a9a2d4c41a8aaf14be201c71f8a10809b11542b480310a2220a41cd806f00e6370c32a86111d22013c0264073912a011460e8c2b033a10c2037c569049e26744e18c7d05520a9c05f806f0c02072400783830b86013e0be8cd50129010e000801701ee040c22a80a703f2086408786cf008602a432f854916a6354441a86310c5e297c5cc83d308f1010e00b8001001a03dc0fc80a70002040c10c80f70086087c15989168087115408780311ede14441178895008a0db460e8c2b1c4206744db8430806315a416180f301560b7416c8b2501aa003c16a80c7049e3c8200bc0310002005c4a686b110ee1f544388a5f001a01cc4bc8375009e010c16f8017001a00c403985630c7a0ccc6fa859701a206848994043802e00044a686b110e2297c43b87d5001a00c4039897906ea010c199804f815e1042021c0170002256c4a686b110e2297c43b87d5001a00c4039897906ea39ec2b1863d10f61ccc55888cf1bea165c0a180d11b0630fc0218b411bfa24f4158804f003101ce000890f12b625343588877150e21644388ab10bd61684039810d135e24f42e882e1125608f408d8ad91d6e04c409a8119073e059411d87d6826b00044d785d1125624f446786cf0576130a098c44707fa1a7208dc10d127a1ac44388ab106661f6c6fa410d8002256c358807310e2297c00c8b4d129a1ac42d0863d10ee2a1c42c85eb066637d419181431256046411e818d032a084c1c881650d3501ce00086b110f61ccc03989af127a1744715892a80e70004487895b129a1ac443d873310ee2a1c42c88cf003206ec0398ad91d6e135c6fe82b1009f013c18140738ac618f41998df50646050c495823d032a0e441af404f823219a2018c0170061010610b895b119e243c75b8165073601a46754031929a25c4000895b121e00c475b88cf009d005e0068041002e0b9417180010d6221c443b886f0fd22a1c5288a3d00e626bc4968839073a1dd408685a10236061c068410d926a174448c823d231101ce17282e30032370c00c85630bd619543328193164a1f7461f8dfd1f960fa41e54041802e003417282e305be0004358887110ee21bc52f885913ce294451e8041021a01cc49988ab013224b2039c86f147a294443b89e700e604c4457894308aa370c16180ab128a15345138a77073a01747de413190de21c45578a5f10ee21640398a5113ce1f5455885eb0d9e093c65a8c3f026220e46e18067109602ac4b488d902360dd43508ba51cf6044e699863a815719e433b8113015504c65288345026a1bc428680f305fa02661a28455026101ce5288c5f1b86093c04c8cb50ade01cc13380cf05ba319a09ac457143e06743788eb70a260e6c33480690d2904c641c8eb7073604be0348be8821b000449f895115c62d4c6e1810d12a603cc33c867702270b7400740418d6221bc51e88710fd2297c55782df0caa197c33286ef03260e6c55287dd021a04bc0898933115624b483e8040825f)))) (q (q (ReplayFast.packedGroup 6 0xed452c807112a6094c4e94043800a00ac0068019051a00da015c043005600140218001001a012422a86b710e221dc437884110b2279c5288b3f08e20e6c1cf87eb0f121f74027815d09761cd4891914b0aaa3f6c53b85ab17fa2d4409481b4809f013c66689370ed21cd2027c38b0cb22dbc16f89a3096a08f46038127089101265ac8a4115c5010e13e8005001a0e2c0218009001a001400586830d6e21bc528804780160b0c4118df90976143416f808b01120b4c7e5844f06b2104c17882ab00d6063c09f833c808700044aa804300162904016404392aa2d64459907f12a61acc52c8bd910ee0b9428a89e7073a16a453b805d092a3f6a005c07500150106227835900f500de2b1863d164a184c61f833d0ae637f200bc0050ac618f400685cf070236741ac8fcb01fa093c43482148013115c35b8511182621c44378a650fd2294459f84710011002e0448573070100160058219000225c44ad86b110e22ac452f890f000a005c10e40318832106c53240178432233c0094005800a002c4b88031002e24f410c800112b61ac443d873310f22ab443b885910e2297c0068219119e0e2c01b8f0700820b8411e839d0e76014201bc1050c5e2fa200bc93d043200044ad86b110f61ccc4378a3d10ee21644388aaf121e233c006838b153e010c4bc8663006e24ac11e801700830adc18580e301ce2c8a00bc39b012a012400b4037927a061c02189790cc608644ad86b110de28f44878a9f10f61ccc43c8aad10ee21644388a5f155e233c2f5838b044e0e741cd873b008e00dc02083471b46005a021c2190d6221bc51e890f153e19542f585a10ad210e4495816504321ac411e887b0e6621dc54382e11cc602c41844031801600044b8890f000a0034021803112f2075410c895b0d6221dc42c8871155e283c4378a3d13ce15344878a2704fa21ec3998a5f119e0e2c0278065846e3d5416380aa809f06a4783809480630864000895b0d6221dc42c887114be233c006838b0062013c0ce8105082a143c10e8a650c36106400e8c07001e24ac17689a2809f00c4000895b008b13746b6404384321ac44378a3d10ee2a1c4878a9f008625e4331854d04321ac44378a3d121e2a7c10c895b0d6221c452f8aaf119e3ef40278f850821010e32a85eb0b4215a421c892b02ca053c6c3400b808a002c10f80690e6a2264399889710b2000407b8455014e043c002800d071601bc0218065016d01be10f873511321ccc44b885911261fa417180a7021e044411e8ba50d360c0c072861b0c620ac405580890dd6145420b8a2080871cd444c8733112a20dc44980f708aa029c087818700de02a42a68ac714ee010c403406f900630ac60e82e301ee043c2b485d702f6171c1b48e310a2a0e7c1cd804680d30114005865f0caa00140548569001a10e40cd40479e0e01a406b404580160034022806f000229041c58ae30e6a1bc437988ab0a2a0b941cd86b10e6e1fac438887710f2297c42c8aad025e011c2248c0700a300dc6d14045801600140068001008a25447d589690ad224cc8948655032625a445d86b110f61ccc02887271a2210e449040518d6221c452f896901060cec32884391a09011600580450d6221bc52880011bbe088c21585150cce0e6c37786b110f61ccc4388a5f1e0e01a402640458016000411180050ad2195400686650cce0e6c35c88711562011422a804d04d201a2022c4391e99002e002800d0002002c07b80a708aa014404288951126225c44c88590e660284022800101ee17ac1c5810f106e02a42a68ced016e01e2050c00b00a20214449800101ee11540538005006201166e48511112a1e6461580f7008a02845a688b104c502de172823701ca1a5431880aa810b000407b80a7000a17ac0878dc30062021405440ab824e03fa04ac39f073607b4034834719d502162a68dc308aa11c4143839b073a01e441a885514ee01743c887f30f2a359c0974079873e1f741ce854d08aa2abc6e488070806017419f831d0afe0fc41e640518002002c053827d000a003432a865f0cca199c054803100f2225c42c88930fd22254615851101ee1154087838b008a199c332819307362a9400b834709b2384c028847a80f314440548569000203dc22a80a71ede00ec16f824f087204440a780790efa3bac0b1819880f3043c5578dc91b32163c01e401b829e21c443b8dc9150e05bc775400b800a006c005807911761adc4378a511b8600c402b896881070fec10040578d6e21dc4f38a7710de294422a8b3f08e20e7c1ce805d00ae262a03cc00b00361ac4438887710de2164006838b0002088c03c407b8532104a03cca5108aa297c59f847107360e743f5812f008e3adc224833f0d2615dc02e880680e704a40b6400b8036001400088b312a21ae4438887710de279c5288dc300621d144a9800b0b51007e35c887115622abc1cd81fb085a08d400f8f5680171bc423884950015006e13e8005001a0e2c32a865f0cca199c00d807312d2115401886b70a2221c453287e900130e54004808480e7199c332865f00e622fc22a86b1009a21c41cd8069156209a2039c6670cca09f42f5803103261f74358887110de297c3f48a3d0239006e000895112a615a401886b908b621c443b8dc9150e019c3bb816f087224743fd8eea800b001400680010036) (q (ReplayFast.packedGroup 6 0x156c5c88b6f041e10843a383ec80ab00040098011000a0afc35c886f14a221c442087a315622abc145846d12960a1c02a85eb08e2019c3c7800d00d3002c059400d800224ec892800c80ab00044b7897d21120d242ad40138002004400282bf12de1ae44388aaf10de232c145846d1252353c8758a4f001625f4026861b04f22df41f280550d3e1a8424d824114fa252c07483430026042a02ac001125225bc008827916fa1a841998133048101462b48438800b001481a80510009014e31984df162d006e35c8871155e3b4c0de40058d7221bc00d8005147a294422d85111b86126432a836901350016000896f10de2944438884112fa156c5c884af0009014616488bb0d7200ee288887110de29fc52887231bd61b54143826f0075006e00086b910de29444388ab11bc61684465896f125211c41ce839b073e1dd46cc81fb0d46006a027c00b009b0a44362404b8002023a024c0eb01da0992009c6b910ee2a1c42c8871155e079c11c85870d3a06541c887c28023000400880a7002606fc000810701ee023426d80a90a9a18b441586d3067e221c4448c1d106e216455181490ebe198401e40138002004408380a70c5a03dc009808d09b61b4c4408457007e15a433a818902220004083808d09b610e47578102807f082c0248790802700040088219014e041c31680f7021e004c42a88930592265c4fe88870292054460e8c2b007e008e2388022807f11640af84e501461c7423d4025859e05447204023873e064c3c08a5c8027000400880a70e56041a008c01112a2000481a895880230044000896f002607f400cc4db1785004e35b800112de22ec438886f155229fc52881e51bd60ffc14384aa802300940088001130a004c00086b910de2944238887710b221c452f88cb009a2cfc04c8ba3072a0cec305401380021ae44388ab114be232c00940118d6e21c452f8ab114fe18e40118aaf00220062011c6a10045006635b887102d60062011c69f0aa6154401f80228093000412483a8808f0b3c0a889fc80431ac443b89e710de2944112887114fe18e401086a3006218da01bc40302fd00c61688dd915050086358887713ce21bc52880df044a21c453f863915623724201863702fe053c7a040198d6221c453f8639155e075c37081a71a82262c1318031175d005e0008c8c802b0ae418880cd001d001632c81470ab62dbc5c88a031b5e048410781db05061ca2000c005011a000401b80f700321c4441180170462078c10f80a90caa005408485550041010e6cb824b04921a845118403073a06a42d687751a2201ca01bc00503c600dc00287110032208c0a682491e2630c201bc0050e22006441181e3029a092401b86ed0002254c4aa890f1fb50106041841f058a32ba01bc0170009009604686b710e22ac45578457119a1adc4388a5f008a2abc0128dc91316098c0d9403184b6014a015cb5d1eb6201a012c6a10d6e21c45588a5f033a3bf46e48551004709d40e08260803300140468001003203dc05d823103c6087c32a80150212082c010c24908ae043c6b5879110861fcc022805480331adc00281e3017605341248017188e1bb4000874d10e1005e118836f0cfe0f22008c0250042008c7b6400d84920acc4488b408017033416e8310800b001400680010022086407b84550016087c1718017005602a432f8735112a224c44c87990e660acc1248335187a340c0f08718802f086410f82e302122dbc44a8799000203dc728821e8017000400880f708aa086408780050aea00341c586cf001617ac00c8017006214440548111006e197c5d3823d0e922254449837d0f3220dc3f483f714ee010c2248415082e1a2c25b80b517b9002e13e8001002203dc22a8219021e0014006838b002a04243c3800b0d0602a402085111b86349444988970fd2210442c80f10ef20a9433583c7025602f2020c1090002002c054801501ee15d40238895112630ac420877908aa0e2c5598a091699002e12785cf0ac2002c291832900a201a469c8359069e3f2c04b82ad1e42021c65885988057013c0204011802200ac00083ad12b500ae000801112b61adc4378a3d10ee279c42c88711562243c46780050aea00341c586cf009600ac2f5801712f200dc511865514ee00c4495823d174a301c093844900871fb43f7880b00ba044a018c5630c7a177463980fc8057256c487804b0d6e21bc51e887713ce216443888cf071625fc018870712f239dc53b89b914462ff40158042806325fc4ad86b710ee21644388a5f121e233c1c585cf0ac2148c19480510caa01a44958d39180e2e2419980311d6e0122034ca1d18c2268a028cda70b862bfc1bf862480971adc4378a3d10ee279c42c88cf07160064005897f0e0e25e42aa8a771372289c5fe804300563f6a024cf090095010e35b887b0e6621dc42c887114be049c34d80ab08923c1c3f58213073500ae09488cf046e08f45a4807280230014006802b00860124008804f8ac618f42e783811b3a0d641a789ad0b2a0c9a024c043000a00ac31e800d00020224158804900821adc438886f15621e8c528842b009e1adc4378a510e6a22ac02b8934809f197c37783d512690106161863d008202242b185cf070236744ff834f135a03ec06189d300e20bdc5c283a104361502024c63d000224bc7a682e30bba) (ReplayFast.packedGroup 6 0x48c18983111dc21cba005c46d009629fc55889951636186c1a684d70ac600ac391804905160b2c007814300163e6c1d28bdc8057012c53f89950c662c6c064865f021e0f0c110845b174e225441b8014800300040108979119e40d435b82c910e221dc43d8a8314fe2ac44f387331bd62654319801d0056256c2728a7701663974364402b919e00841648a830d6e21ec399887114fe37ac4ca8633003a21dc4f38ab10056059c024823d046e047a015c6b710ee279c467802105922a0c43d873310e229fc6f589950c66007453b846d04420f0c02e845b005500763d8822701ce07b2000c001003a0194014809500ae00da00ec0010d7221c44378aa914fe37ac00e88bf12a60ffc023401d90e229fc6f5887b0e6621bc528887713ce21645588aa90cbe1bc41648b1b132a273c11683fd003a261c05884ad1192089460382591c49000601d8029012a000c3598a59000221dc037850d13ce093c288828b057e048c03c83130622158c01981f7001e0a84063807f1e6a01ac03e8516807711b405582c90d7221c443b886f10f629fc55889e714a21ccc6f58b1b132a08b41fe801d22de00ec0ac401d88e2197c00e80bf078608f40b340ab800615d423681870d7221c443b886f10f62aa453f8ab113ce294439982c91636265411683fd03ca0b946f580ab017e20e41cf8bdf0eda00c44778b96817f00741e180310d42092c2d58225085902ae0c987b1022e07b204fc2190152197c03d804b0336087c0c380ab01c2040c41a889306ea1cc47418287013d02f6286806a817715841d540b79bc6014c3a140b587f6107a059c2f904421dc402e8fbd0ab209d40a98260816337ac1ff898703d902460488934801f002c0fb800e8157126c06240a390a2001a02fc33100bd01de048807681430234028802908b61554009409b9bba03da040c1c50ac20fbc83b86ad010234e200cc01912b5026600c895280ef00142df892e808f2cfc256402fa18e01c2011c93d043202440104011806e0384497400d8006086403d80110006029c02582c90c5a27f40a48997110e30744408a5111122164011809b008e21143c48099005e04242b4821f00ee003204dc10f0936052c081407789ae0afc7cf83770a22116c2af81c30caa366a006c0030022012c053862d008e0b244fe8149132e2204528888910b2008c3c48099043e21140178109031204441278887183a043c5a38d990bc20ce403b81030a22003204cc47105c6227c5b781b680ef265437c888705be307404c80f90afd00060008076800f00040034099800214ca04bc00104510256000860e811f0004352408b8002242a044c001226d021e0008cd2810b0004875408380023efa03ec00102f101ee00081be80f300047624075800206aa039c00122b101be000912480d3000444d40658002232a02cc00102750146000897c80970004083403780022562014c00112ed00860008984803f00044a54017800224a2002c0011275000e0008005002e22ec4b789690d6621c443b8a7f13ce37ac001808d00a61c8c11081ed044e006e22d801594ee017401540038002005c4b7800512d21acc43880e1126629fc6f5887b0e6621bc5288ab11176004423689711f56000c378896b0a1a2c6c238899509ae18cc00e828b00360f0c00a83110542059c02480cf1a0a050c2b8817080370a2c15f8312802f0014008846d00421ae44388aaf05fa007c002801700421ae443b8a87005200040c386b910e22abc55888cd05fa21ec399887713ce21642a6808d08b63edc4038dc91276091c17781770fce320c5a985ab13de0de4032801a805300044948d4f072e012a010c0011b71005e81a8016803f153435c887114fe18e4557862d166a040455186d500fa0524076838703a5005e000800512ee15344c288cb002e061c35c887710de279c52880df044a2b1c122801e80371ae443b89e7006d005e00b80050d7221c4557801b12f21a44495401b800a005c35c8871155e29fc55882fd004218e4491862d166a053c79280490036069a010caaf05fa1534010401d8d6621bc52880dd034e0b343924017800200144bb854d130a353c49488cb0d7221c443b886f155e279c5288a4501be08943078acb158e0c3c273801e800b0004014896f000a005c164801d0d6e00044b782c90cea15a42d0887114fe038436a89331812014474880d8803b00044b789210d720244438887b126629fc39986d51a22186c16f801d0125005e0148a7514fe005a014d035005101560bd8c4e80a3175c05982f304a100a635c8871155e0014014805500b20144033c00106d219d42b4886f147a21c43d1808d1d22186465281ad0a1a321416f806713b224ea033c24914e5014633a805080ab000404680cb08b6004e0008012805300044948a4f12fa15a433a804b049e0bbc2c58092802721bc78a80c0800b00040028985206a25c2006c011057e0a2c0344005805201540088005057e003414586b910e229fc070801280ab00442368005001a40d445d81df0002424c35c8b17174621c41fa8a7f1bd6074c8574029a06a0032009c93300162d14026400d800a1ae44378a510022004c02a828707160afc35c8871155e21044378a5100de15a42f587a315620a2c23880670f1e00340058ad102f6093c6d28e910c320a8c014406f800225bc4be908901de))) (q (q (ReplayFast.packedGroup 5 0xb7c0288c5f0a1500560008005010a0b6c39a401180060004008801d002a008c1278019000f0bbc00386750035008e0088077003b004400082c90006158400a801d049e002c65d861b20c240fc46f80d303962ecc66c8215003f021c193401d802a29d40018001038a0b2453f80e1110646ac49e861b00c224da00ac01105921ae4541887110de138453f8ab114a237ac1168471016d004600a808d0592000435c8a8310e2135c53f89950c36004400e9061009a013c06682ed005d007604680110d7221c453f91ab1bd60b24541899507fa186c558822d10de135c554800103ca0b7c0238955009a013c066802e80231ae44388a7f1bd60b24541899507fa2ac41168aa910de008c0238010802b0a2c0008003017611b404682c90d722a0c4388aa915620384441822d127a18cc31a861f03ca448c4e983c3048e00c2009c71f17290006009804b0002023400a85bf01ed006e17f809c802b0004046801308b602a402582c9021e0054177824f0016029c3168189132e19b40808111110e20d40bb8e41004a027432a811e802b0004046801308b602a402582c9043e092407087b5100220d402d8015110e1e4c2ab8559144600f200ac0130152012c164810f000202346f5899516361c8c319801d03da069c53b839f136e0de42ac85a88027000404680030aea006c00a8065005200dc35b845710e221dc4378a5f10b228f400985eb0ac600cc5118045003e0acc162800505de0c8404e865500e602d45f4401f802a000401486b710e2297c046801b006e01144378a3d1446115c00980030066158c2f5887b0e6621dc4f38859156201942ba86ed003e00141778321013a19545f480410d42010a00fc0010d6e21ec3998871011a115c1248fb700b62d742ac873e802721dc4f380290002023c04580890b4e004a00ac01b0002023404c8001011a1bb448782c90d6e014c541887110ee21ec26d84e114fe279c39988b31bd62654110801d0029006e0008003011a002c00d8029000a1adc159824908b6375c43888770142201c55887d50ac600cc71281430b3a0ccc1ad801f012e02ba00dc0010006002c04880010592023435b8053150621c443b887b09c229fc558888313ce1ccc6f5822d003a006c110400b849e001c177808d11be028c06984bd18fa431c33d808701ea0c9c02f40018002002c07b8001043202a432f810f0056221c440883714a229dc2388287073a01747ad8d6a8057000402580a90432032432f810f130e0ffc05882210056225441b8a7700ba35ac2ac86c8805711c4143839e8017000410c80a90cbe01ec02c809f0056002c449402b8de2370c286828b057e) (ReplayFast.packedGroup 4 0xb7411940098006012c16486ed00160034002819b002203dc088823d025a043c1438471072a0e6c1cf87f10162221c4448881111a1d6442c87bd0e663cec18582df001e144426d800901b63012007c24f000608f40008561021e012c00786551c72049c34d81a708920e2c1ec400f95fa0bfc62f82c100e2003a008c24f0002158405d80810d5a237c2d980d300da072c661859104ae007c30b400d800600042b085d1158a1954006821f049e1c7a006c0030096038458f400b8dda0032004c00300960b247a588810f7a221c3cc84db08ae0dac1cf8767017212cc377823b16710016001804b0f0e02b2001c011001600dc0018001001200847298005000f093c003400980221adc4378a5110ee2a1c00180010b420a1c2388015073a1dd40098017047a34c401a80010006004400580370d6e21bc51e8a51002a004c2388287073a1f14127827d10e2297c2ba800901062d340b084d707f2266c1a5830d017a35f2009c24f0025002e00880030d7221ec399886f14a221c43d18ab100ca0064010808d0016116c00282b30492016c5a0866f024a006c028845d003a087439f401d824a18840f485f109520a3a00dc011000600040e286b910de294400c80210ac219d40338e0d1b4a170c049826d0b65006600080150176370c7b7802d0caa)) (q (ReplayFast.packedGroup 3 0x21540048001021e0714081800b069a042403a88870f32285c0a1800d022202b411e898f0576196c1858447073e018c0f6400d838a15842e8817b004e3482005c00900020714001804b059203843da805b10aa001410c85a10bd619d40308b950c3604442c4898f083a0592004c0030096029c4cb88810f42221c00085a10312060c088862d000a0864046810f08b600fc71085690cea2eb421c8e91004a01a430c83e9035a015410f82491eba00e43c9400580161bb402c800300960b240878001001a0444002819b047a004407b80091126225c44c8a7f10b21ccc4ca8b1b014a02c4185861b09ae064c08a804d0d36) (ReplayFast.packedGroup 1 0x3000a0864004800b000e0002005c003000a0864046804b043e026c001804b0592087c07087b500b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2313934 : (runProg 6 (evenMask 217) (s2313934,get4 s2313934 0) p2313934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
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
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h11 h12 h26 h32 h43 h44 h52 h56 h58 h59 h61 h64 h90 h91 h112 h122 h123 h125
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u28 := (R u32 (R u26 (R u12 Z1387 12) 26) 32)
  have u96 := (R u32 Z1587 32)
  have u107 := (R u43 Z2170 43)
  have u48 := (R u112 Z2435 112)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have good : Claims4 f s2313934 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3718,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1105,(R u70 Z1938 70),Z2730⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3873,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1434,Z2148,Z2850⟩,⟨⟨(R u70 Z677 70),Z4001,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1601 32),(R u112 Z2368 112),Z3247⟩,⟨⟨(R u91 Z939 91),Z4165,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1778,(R (R Z2563 u52 52) u58 58),Z3512⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3763,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u71 Z1146 71),(R u7 Z1973 7),(R u56 Z2756 56)⟩,⟨⟨(R u26 (R u12 Z437 12) 26),Z3900,(R u26 (R u12 Z437 12) 26),(R u26 (R u12 Z437 12) 26)⟩,Z1466,(R u112 Z2266 112),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z798 1),Z4041,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u65 Z1673 65),(R u112 Z2418 112),Z3321⟩,⟨Z992,Z1827,Z2594,Z3589⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3803,(R u6 Z257 6),(R u6 Z257 6)⟩,(R (R Z1213 u96 96) u120 120),Z2011,Z2786⟩,⟨⟨Z610,Z3928,Z610,Z610⟩,Z1490,Z2309,Z3097⟩,⟨⟨Z840,Z4104,Z840,Z840⟩,Z1704,(R u112 Z2483 112),Z3375⟩,⟨Z1037,Z1860,Z2639,Z3632⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3833,(R u7 Z286 7),(R u7 Z286 7)⟩,(R (R (R u26 Z1293 26) u28 28) u58 58),(R u121 Z2096 121),(R u56 Z2812 56)⟩,⟨⟨(R u6 Z642 6),Z3966,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 Z1536 32),Z2339,Z3200⟩,⟨⟨(R Z897 u90 90),Z4135,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1742,(R u121 Z2516 121),Z3441⟩,⟨(R u6 Z1069 6),(R Z1900 u69 69),(R Z2694 u120 120),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1118 7),(R u70 Z1946 70),Z2738⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3877,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1450 u61 61),(R Z2164 u122 122),(R Z2856 u120 120)⟩,⟨⟨(R u71 Z720 71),Z4005,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),Z2374,(R (R Z3260 u123 123) u125 125)⟩,⟨Z952,(R Z1798 u107 107),Z2568,Z3519⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3776,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u71 Z1153 71),Z1979,Z2760⟩,⟨⟨(R (R Z471 u76 76) u90 90),Z3906,(R (R Z471 u76 76) u90 90),(R (R Z471 u76 76) u90 90)⟩,(R Z1477 u125 125),Z2280,(R u121 Z2943 121)⟩,⟨⟨(R u1 Z806 1),Z4046,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u65 Z1681 65),(R u112 Z2462 112),Z3328⟩,⟨Z1002,Z1837,(R (R Z2615 u52 52) u59 59),Z3596⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3811,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u57 (R u26 Z1223 26) 57),(R Z2033 u48 48),Z2797⟩,⟨⟨Z618,Z3934,Z618,Z618⟩,(R u32 (R u26 Z1494 26) 32),Z2317,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u26 Z854 26),Z4110,(R u26 Z854 26),(R u26 Z854 26)⟩,Z1715,(R u112 Z2487 112),Z3382⟩,⟨Z1045,(R Z1874 u5 5),(R Z2645 u123 123),Z3642⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3840,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u91 Z1350 91),(R u121 Z2109 121),Z2817⟩,⟨⟨(R u6 Z650 6),Z3976,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1560 u15 15) u27 27),(R Z2353 u48 48),(R Z3208 u125 125)⟩,⟨⟨Z905,Z4147,Z905,Z905⟩,Z1746,(R u121 Z2525 121),Z3451⟩,⟨(R u6 Z1076 6),Z1905,(R Z2699 u120 120),Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3742,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1126 7),(R u70 Z1951 70),(R Z2747 u125 125)⟩,⟨⟨(R u65 Z402 65),Z3881,(R u65 Z402 65),(R u65 Z402 65)⟩,(R Z1454 u61 61),(R Z2168 u122 122),(R u56 Z2875 56)⟩,⟨⟨(R u71 Z732 71),Z4011,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u1 Z1647 1),(R u43 Z2394 43),(R u112 Z3293 112)⟩,⟨(R (R Z975 u28 28) u52 52),Z1812,Z2580,Z3534⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3783,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1163,(R u71 Z1994 71),(R u56 Z2766 56)⟩,⟨⟨(R u12 (R u11 Z532 11) 12),Z3916,(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,Z1481,(R Z2297 u61 61),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z824 65),Z4081,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1687,(R u112 Z2468 112),Z3337⟩,⟨Z1019,Z1846,Z2623,Z3613⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3825,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u121 (R u91 Z1257 91) 121),(R Z2060 u120 120),(R Z2803 u120 120)⟩,⟨⟨(R Z627 u69 69),Z3938,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u26 Z1500 26),(R Z2326 u125 125),Z3178⟩,⟨⟨(R u26 Z863 26),Z4116,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1724,(R u57 Z2496 57),Z3388⟩,⟨(R Z1054 u69 69),Z1881,Z2677,Z3653⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3859,(R u71 Z309 71),(R u71 Z309 71)⟩,(R (R u91 (R Z1371 u75 75) 91) u123 123),Z2126,Z2824⟩,⟨⟨(R u70 Z661 70),Z3987,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1575,(R u112 Z2359 112),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z925,Z4152,Z925,Z925⟩,(R u43 Z1751 43),(R u121 Z2532 121),Z3495⟩,⟨(R u70 Z1089 70),(R u6 Z1915 6),Z2707,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3750,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1132,(R u7 Z1965 7),(R Z2752 u125 125)⟩,⟨⟨(R Z417 u75 75),Z3886,(R Z417 u75 75),(R Z417 u75 75)⟩,Z1459,(R (R (R u43 Z2191 43) u44 44) u59 59),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u112 Z769 112),Z4034,(R u112 Z769 112),(R u112 Z769 112)⟩,(R u1 Z1655 1),(R u112 Z2410 112),Z3317⟩,⟨Z981,(R (R Z1823 u44 44) u52 52),(R Z2589 u122 122),Z3566⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3789,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u56 Z1176 56),(R u71 Z2002 71),Z2771⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3922,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,(R u32 Z1485 32),Z2303,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u65 Z832 65),Z4087,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1696,(R u112 Z2475 112),Z3352⟩,⟨(R Z1030 u5 5),Z1850,Z2630,Z3617⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3829,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u26 Z1274 26),(R u57 Z2072 57),(R u56 Z2808 56)⟩,⟨⟨Z633,Z3952,Z633,Z633⟩,(R (R Z1529 u90 90) u96 96),Z2334,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z884,Z4121,Z884,Z884⟩,Z1731,(R u57 Z2503 57),Z3434⟩,⟨(R u6 Z1060 6),Z1889,Z2687,Z3660⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3863,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u91 Z1410 91),(R (R Z2141 u44 44) u58 58),Z2845⟩,⟨⟨(R u70 Z670 70),Z3993,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1584 u96 96),Z2363,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z931,Z4157,Z931,Z931⟩,(R u43 Z1763 43),Z2548,Z3506⟩,⟨(R u70 Z1097 70),(R u6 Z1923 6),Z2723,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3719,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1110,(R u70 Z1940 70),Z2732⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3874,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1439,Z2150,(R Z2853 u120 120)⟩,⟨⟨(R u70 Z679 70),Z4002,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R u112 Z2369 112),Z3257⟩,⟨⟨(R u91 Z942 91),Z4166,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1784,(R (R Z2565 u52 52) u58 58),Z3514⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3767,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1148 71),(R u7 Z1976 7),(R u56 Z2757 56)⟩,⟨⟨(R u26 Z440 26),Z3901,(R u26 Z440 26),(R u26 Z440 26)⟩,Z1468,(R (R Z2273 u76 76) u107 107),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z800 1),Z4042,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u65 Z1675 65),Z2422,Z3323⟩,⟨Z998,Z1828,Z2606,Z3591⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3805,(R u6 Z258 6),(R u6 Z258 6)⟩,(R (R Z1214 u96 96) u120 120),(R u56 Z2014 56),Z2787⟩,⟨⟨Z612,Z3929,Z612,Z612⟩,Z1491,Z2311,Z3098⟩,⟨⟨Z845,Z4106,Z845,Z845⟩,Z1705,(R u112 Z2484 112),Z3376⟩,⟨Z1039,Z1863,(R Z2641 u123 123),Z3633⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3835,(R u7 Z287 7),(R u7 Z287 7)⟩,(R (R u26 Z1294 26) u58 58),(R u121 Z2098 121),(R u56 Z2813 56)⟩,⟨⟨(R u6 Z644 6),Z3968,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1538 32),Z2346,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z898,Z4137,Z898,Z898⟩,Z1743,(R u121 Z2519 121),Z3443⟩,⟨(R u6 Z1071 6),(R Z1901 u69 69),(R Z2695 u120 120),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1120 7),(R u70 Z1947 70),Z2739⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3878,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1451 u61 61),Z2165,(R Z2857 u120 120)⟩,⟨⟨(R u71 Z721 71),Z4006,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),Z2380,(R Z3261 u125 125)⟩,⟨(R Z972 u28 28),Z1799,Z2570,Z3521⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3778,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u71 Z1155 71),(R u71 Z1988 71),Z2762⟩,⟨⟨(R (R Z473 u76 76) u90 90),Z3911,(R (R Z473 u76 76) u90 90),(R (R Z473 u76 76) u90 90)⟩,(R Z1478 u125 125),Z2283,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z809 1),Z4047,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u65 Z1682 65),(R u112 Z2464 112),Z3331⟩,⟨Z1003,Z1839,(R (R Z2616 u52 52) u59 59),Z3606⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3816,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u57 (R u26 Z1225 26) 57),(R u112 Z2039 112),(R Z2800 u120 120)⟩,⟨⟨Z619,Z3935,Z619,Z619⟩,(R u32 Z1496 32),Z2320,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u26 Z856 26),Z4111,(R u26 Z856 26),(R u26 Z856 26)⟩,Z1716,Z2488,Z3384⟩,⟨Z1048,(R Z1875 u5 5),(R Z2646 u123 123),Z3644⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3841,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u91 Z1353 91),(R Z2112 u107 107),Z2818⟩,⟨⟨(R u6 Z651 6),Z3978,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1571 91),(R u112 Z2356 112),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z911,Z4148,Z911,Z911⟩,Z1747,(R u121 Z2528 121),Z3488⟩,⟨(R u6 Z1077 6),(R u6 Z1909 6),Z2700,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3743,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1127 7),Z1952,(R Z2748 u125 125)⟩,⟨⟨(R u65 Z403 65),Z3882,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1455,(R Z2169 u122 122),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R Z735 u75 75),Z4012,(R Z735 u75 75),(R Z735 u75 75)⟩,(R u1 Z1649 1),Z2396,(R u112 Z3296 112)⟩,⟨(R (R Z976 u28 28) u52 52),(R (R Z1820 u44 44) u52 52),Z2583,Z3540⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3784,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u32 Z1168 32),(R u71 Z1997 71),(R u56 Z2767 56)⟩,⟨⟨(R (R (R u12 Z553 12) u28 28) u44 44),Z3917,(R (R (R u12 Z553 12) u28 28) u44 44),(R (R (R u12 Z553 12) u28 28) u44 44)⟩,(R u32 (R u26 Z1482 26) 32),(R Z2299 u61 61),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z826 65),Z4083,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1693,(R u112 Z2469 112),Z3339⟩,⟨Z1022,Z1847,Z2624,Z3614⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3826,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u121 (R u91 Z1258 91) 121),Z2064,(R Z2805 u120 120)⟩,⟨⟨(R Z628 u69 69),Z3941,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1516,(R Z2327 u125 125),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z868,Z4117,Z868,Z868⟩,Z1725,(R u57 Z2497 57),Z3390⟩,⟨(R Z1055 u69 69),Z1883,Z2681,Z3654⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3860,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R u91 (R Z1372 u75 75) 91) u123 123),Z2135,Z2832⟩,⟨⟨(R u70 Z664 70),Z3988,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1576,Z2360,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u91 Z926 91),Z4153,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1752,Z2537,Z3500⟩,⟨(R u70 Z1091 70),(R u6 Z1918 6),Z2712,Z3707⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3752,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1139 71),(R u7 Z1967 7),Z2753⟩,⟨⟨Z421,Z3896,Z421,Z421⟩,Z1460,(R u112 Z2260 112),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R (R Z786 u76 76) u96 96),Z4036,(R (R Z786 u76 76) u96 96),(R (R Z786 u76 76) u96 96)⟩,(R u1 Z1656 1),(R u112 Z2411 112),Z3318⟩,⟨Z986,(R (R Z1824 u44 44) u52 52),(R Z2591 u122 122),Z3568⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3791,(R Z189 u76 76),(R Z189 u76 76)⟩,(R u56 (R u32 Z1178 32) 56),(R u71 Z2003 71),Z2778⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3925,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,(R u26 Z1486 26),Z2304,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z834 65),Z4088,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1698,(R u112 Z2478 112),Z3353⟩,⟨Z1032,Z1851,Z2632,Z3619⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3830,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u26 Z1277 26),(R u57 (R u43 Z2076 43) 57),(R u56 Z2809 56)⟩,⟨⟨(R u6 Z635 6),Z3956,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1530 u90 90) u96 96),Z2335,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z892 u90 90),Z4122,(R Z892 u90 90),(R Z892 u90 90)⟩,Z1733,(R u57 Z2505 57),Z3436⟩,⟨(R u6 Z1063 6),Z1890,Z2688,Z3661⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3864,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R (R Z1427 u76 76) u90 90) u96 96),(R Z2142 u58 58),Z2846⟩,⟨⟨(R u70 Z673 70),Z3994,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1589 32),Z2365,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u91 Z933 91),Z4159,(R u91 Z933 91),(R u91 Z933 91)⟩,(R Z1769 u3 3),Z2551,Z3508⟩,⟨(R u70 Z1100 70),(R u6 Z1924 6),(R Z2725 u61 61),Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3721,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1113 7),(R u70 Z1941 70),Z2733⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3875,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1440,Z2158,(R Z2854 u120 120)⟩,⟨⟨Z682,Z4003,Z682,Z682⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R u112 Z2371 112),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z947,Z4167,Z947,Z947⟩,(R Z1794 u107 107),(R Z2566 u58 58),Z3515⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3769,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1150 71),(R u7 Z1977 7),Z2758⟩,⟨⟨Z454,Z3902,Z454,Z454⟩,Z1471,Z2276,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u1 Z802 1),Z4043,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u65 Z1676 65),Z2424,Z3325⟩,⟨Z1000,Z1829,Z2607,Z3593⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3806,(R u6 Z261 6),(R u6 Z261 6)⟩,(R (R Z1215 u96 96) u120 120),(R u56 Z2017 56),Z2788⟩,⟨⟨Z613,Z3930,Z613,Z613⟩,(R u32 (R u26 Z1492 26) 32),Z2313,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u26 Z847 26),Z4107,(R u26 Z847 26),(R u26 Z847 26)⟩,Z1707,(R u112 Z2485 112),Z3378⟩,⟨Z1041,Z1866,(R Z2642 u123 123),Z3635⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3837,(R u7 Z297 7),(R u7 Z297 7)⟩,(R (R (R u26 Z1295 26) u28 28) u58 58),(R u121 Z2100 121),(R u56 Z2814 56)⟩,⟨⟨(R u6 Z647 6),Z3970,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1543 32),Z2348,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z899,Z4138,Z899,Z899⟩,Z1744,(R u121 Z2522 121),Z3445⟩,⟨(R u6 Z1073 6),(R Z1902 u69 69),(R Z2696 u120 120),Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1122 7),(R u70 Z1949 70),Z2742⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3879,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1452 u61 61),(R Z2166 u122 122),(R u56 Z2862 56)⟩,⟨⟨(R u71 Z726 71),Z4009,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1640,Z2382,(R (R Z3263 u123 123) u125 125)⟩,⟨(R (R Z973 u28 28) u52 52),Z1800,Z2573,Z3522⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3780,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u71 Z1156 71),(R u71 Z1991 71),(R u56 Z2764 56)⟩,⟨⟨(R u12 (R u11 Z528 11) 12),Z3912,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,(R Z1479 u125 125),Z2285,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u1 Z811 1),Z4078,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u65 Z1684 65),(R u112 Z2466 112),Z3333⟩,⟨Z1004,Z1841,(R (R Z2618 u52 52) u59 59),Z3611⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3817,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u57 Z1234 57),(R u112 Z2042 112),(R Z2801 u120 120)⟩,⟨⟨Z622,Z3936,Z622,Z622⟩,(R u32 Z1497 32),(R Z2323 u125 125),(R Z3104 u122 122)⟩,⟨⟨Z858,Z4112,Z858,Z858⟩,Z1721,(R u57 Z2490 57),Z3385⟩,⟨(R Z1051 u69 69),(R Z1876 u5 5),Z2675,Z3651⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3854,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u91 Z1359 91),Z2117,Z2819⟩,⟨⟨(R u6 Z653 6),Z3981,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1572 91),(R u112 Z2357 112),Z3211⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z4150,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,(R u43 Z1748 43),(R u121 Z2529 121),Z3489⟩,⟨Z1079,(R u6 Z1912 6),Z2704,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3746,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1129 7),Z1958,(R Z2750 u125 125)⟩,⟨⟨(R u65 Z411 65),Z3883,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1456,(R u43 Z2181 43),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨Z739,Z4013,Z739,Z739⟩,(R u1 Z1650 1),(R u43 Z2399 43),(R u112 Z3302 112)⟩,⟨(R (R Z977 u28 28) u52 52),(R Z1821 u44 44),Z2586,Z3563⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3786,(R u12 Z161 12),(R u12 Z161 12)⟩,(R u56 Z1170 56),(R u71 Z1999 71),(R u56 Z2768 56)⟩,⟨⟨Z580,Z3918,Z580,Z580⟩,(R u32 Z1483 32),(R Z2301 u61 61),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z828 65),Z4084,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1694,(R u112 Z2471 112),Z3341⟩,⟨(R Z1025 u5 5),Z1848,Z2626,Z3615⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3827,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u121 Z1260 121),(R u57 (R u43 Z2067 43) 57),Z2806⟩,⟨⟨(R Z631 u69 69),Z3942,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1517,(R Z2328 u125 125),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z875,Z4118,Z875,Z875⟩,Z1727,(R u57 Z2499 57),Z3432⟩,⟨(R Z1056 u69 69),Z1884,Z2682,Z3656⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3861,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R u91 (R Z1373 u75 75) 91) u123 123),(R (R Z2138 u44 44) u58 58),Z2843⟩,⟨⟨(R u70 Z667 70),Z3991,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1578 91),Z2361,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z928,Z4155,Z928,Z928⟩,(R u43 Z1754 43),Z2541,Z3501⟩,⟨(R u70 Z1093 70),(R u6 Z1920 6),(R Z2721 u61 61),Z3708⟩⟩⟩,⟨⟨⟨⟨Z35,Z3756,Z35,Z35⟩,(R u71 Z1142 71),(R u7 Z1968 7),(R u56 Z2754 56)⟩,⟨⟨(R u26 (R u12 Z433 12) 26),Z3898,(R u26 (R u12 Z433 12) 26),(R u26 (R u12 Z433 12) 26)⟩,Z1462,(R u112 Z2261 112),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨Z792,Z4037,Z792,Z792⟩,Z1661,(R u112 Z2412 112),Z3319⟩,⟨Z990,(R (R Z1825 u44 44) u52 52),(R Z2592 u122 122),Z3569⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3792,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u56 (R u32 Z1181 32) 56),(R u71 Z2004 71),Z2784⟩,⟨⟨Z607,Z3926,Z607,Z607⟩,(R u26 Z1487 26),Z2306,Z3095⟩,⟨⟨(R u65 Z835 65),Z4089,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1699,(R u112 Z2480 112),Z3372⟩,⟨Z1034,Z1852,Z2633,Z3620⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3831,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R (R u26 Z1291 26) u28 28) u58 58),(R u57 (R u43 Z2078 43) 57),(R u56 Z2810 56)⟩,⟨⟨(R u6 Z638 6),Z3958,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1533 u90 90) u96 96),Z2336,Z3198⟩,⟨⟨(R Z895 u90 90),Z4133,(R Z895 u90 90),(R Z895 u90 90)⟩,Z1736,(R u57 Z2506 57),Z3437⟩,⟨(R u6 Z1065 6),Z1892,Z2689,Z3663⟩⟩,⟨⟨⟨Z315,Z3866,Z315,Z315⟩,Z1428,(R (R Z2143 u44 44) u58 58),Z2847⟩,⟨⟨(R u70 Z674 70),Z3997,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1590 32),(R u112 Z2366 112),Z3245⟩,⟨⟨(R u91 Z935 91),Z4160,(R u91 Z935 91),(R u91 Z935 91)⟩,Z1773,Z2560,Z3509⟩,⟨(R u70 Z1102 70),(R u6 Z1925 6),(R Z2726 u61 61),Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z3722,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,(R u7 Z1116 7),(R u70 Z1944 70),Z2736⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3876,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1449,Z2161,(R Z2855 u120 120)⟩,⟨⟨(R u71 Z714 71),Z4004,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R u32 Z1611 32) u64 64),Z2372,(R (R Z3259 u123 123) u125 125)⟩,⟨Z951,(R Z1796 u107 107),(R (R Z2567 u52 52) u58 58),Z3517⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3775,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u71 Z1152 71),(R u7 Z1978 7),Z2759⟩,⟨⟨(R (R Z468 u76 76) u90 90),Z3905,(R (R Z468 u76 76) u90 90),(R (R Z468 u76 76) u90 90)⟩,(R Z1476 u125 125),Z2278,(R u121 Z2942 121)⟩,⟨⟨(R u1 Z804 1),Z4045,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u65 Z1679 65),(R Z2434 u107 107),Z3327⟩,⟨Z1001,Z1833,Z2610,Z3595⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3809,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1216,(R u56 Z2023 56),Z2796⟩,⟨⟨Z616,Z3933,Z616,Z616⟩,(R u32 (R u26 Z1493 26) 32),Z2315,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z849,Z4108,Z849,Z849⟩,Z1710,(R u112 Z2486 112),Z3380⟩,⟨Z1043,Z1869,(R Z2644 u123 123),Z3641⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),Z3839,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15)⟩,(R u91 Z1349 91),(R u121 Z2107 121),(R u56 Z2815 56)⟩,⟨⟨(R u6 Z648 6),Z3974,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1549,(R Z2351 u48 48),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z902,Z4139,Z902,Z902⟩,Z1745,(R u121 Z2523 121),Z3446⟩,⟨(R u6 Z1074 6),(R Z1904 u69 69),(R Z2698 u120 120),Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1124 7),(R u70 Z1950 70),Z2745⟩,⟨⟨(R u65 Z399 65),Z3880,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1453 u61 61),(R Z2167 u122 122),(R u56 Z2863 56)⟩,⟨⟨(R u71 Z727 71),Z4010,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u1 Z1644 1),(R u43 Z2393 43),Z3291⟩,⟨(R Z974 u52 52),Z1806,Z2579,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3782,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1158,(R u71 Z1993 71),(R u56 Z2765 56)⟩,⟨⟨(R u12 (R u11 Z529 11) 12),Z3915,(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,(R Z1480 u125 125),Z2287,Z3052⟩,⟨⟨(R u65 Z821 65),Z4079,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u65 Z1685 65),(R u112 Z2467 112),Z3335⟩,⟨Z1013,Z1842,(R (R Z2619 u52 52) u59 59),Z3612⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3823,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u121 (R u91 Z1255 91) 121),(R u112 Z2048 112),(R Z2802 u120 120)⟩,⟨⟨Z625,Z3937,Z625,Z625⟩,(R u26 Z1499 26),(R Z2325 u125 125),Z3158⟩,⟨⟨(R u26 Z860 26),Z4114,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1722,(R u57 Z2493 57),Z3386⟩,⟨(R Z1053 u69 69),Z1880,Z2676,Z3652⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3858,(R u71 Z308 71),(R u71 Z308 71)⟩,(R (R u91 Z1370 91) u123 123),Z2124,Z2823⟩,⟨⟨Z656,Z3982,Z656,Z656⟩,(R u91 Z1573 91),(R u112 Z2358 112),Z3231⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z4151,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1749,(R u121 Z2531 121),Z3491⟩,⟨(R u70 Z1086 70),(R u6 Z1914 6),Z2706,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3749,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1130 7),(R u7 Z1962 7),(R Z2751 u125 125)⟩,⟨⟨(R u65 Z412 65),Z3884,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1457,(R u43 (R u11 Z2188 11) 43),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨(R u32 (R u12 Z751 12) 32),Z4014,(R u32 (R u12 Z751 12) 32),(R u32 (R u12 Z751 12) 32)⟩,(R u1 Z1653 1),(R (R Z2406 u15 15) u48 48),(R (R Z3312 u96 96) u120 120)⟩,⟨Z979,(R Z1822 u52 52),(R Z2588 u122 122),Z3564⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3787,(R Z164 u3 3),(R Z164 u3 3)⟩,(R u56 (R u32 Z1172 32) 56),(R u71 Z2000 71),Z2770⟩,⟨⟨Z590,Z3921,Z590,Z590⟩,(R u32 Z1484 32),(R Z2302 u61 61),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u65 Z830 65),Z4085,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1695,(R u112 Z2473 112),Z3351⟩,⟨(R Z1027 u5 5),Z1849,Z2627,Z3616⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3828,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u121 Z1261 121),(R u57 Z2070 57),(R u56 Z2807 56)⟩,⟨⟨(R Z632 u69 69),Z3946,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R Z1528 u90 90) u96 96),Z2329,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z878,Z4120,Z878,Z878⟩,Z1730,(R u57 Z2502 57),Z3433⟩,⟨Z1057,Z1886,Z2683,Z3658⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3862,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R u91 (R Z1374 u75 75) 91) u123 123),(R (R Z2140 u44 44) u58 58),Z2844⟩,⟨⟨(R u70 Z668 70),Z3992,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u91 Z1579 91),Z2362,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u91 Z929 91),Z4156,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u43 Z1760 43),Z2547,Z3505⟩,⟨(R u70 Z1095 70),(R u6 Z1921 6),(R Z2722 u61 61),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3757,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u71 Z1144 71),(R u7 Z1971 7),(R u56 Z2755 56)⟩,⟨⟨(R u12 Z434 12),Z3899,(R u12 Z434 12),(R u12 Z434 12)⟩,Z1465,Z2263,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z795 1),Z4039,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u65 Z1670 65),(R u112 Z2416 112),Z3320⟩,⟨Z991,Z1826,(R Z2593 u122 122),Z3570⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3801,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1190,Z2005,Z2785⟩,⟨⟨Z609,Z3927,Z609,Z609⟩,(R u26 Z1488 26),Z2307,Z3096⟩,⟨⟨(R u65 Z837 65),Z4102,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1701,(R u112 Z2482 112),Z3373⟩,⟨Z1035,Z1857,Z2636,Z3623⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3832,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R (R (R u26 Z1292 26) u28 28) u58 58),(R u57 Z2081 57),(R u56 Z2811 56)⟩,⟨⟨(R u6 Z641 6),Z3962,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1534,Z2337,Z3199⟩,⟨⟨(R Z896 u90 90),Z4134,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1741,Z2511,Z3439⟩,⟨(R u6 Z1067 6),Z1895,Z2693,Z3665⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3868,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1433,Z2145,Z2849⟩,⟨⟨(R u70 Z676 70),Z3998,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1595 32),(R u112 Z2367 112),Z3246⟩,⟨⟨Z937,Z4161,Z937,Z937⟩,Z1775,(R (R Z2562 u52 52) u58 58),Z3510⟩,⟨(R u70 Z1103 70),(R u70 Z1935 70),Z2729,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2313934 ok2313934)
