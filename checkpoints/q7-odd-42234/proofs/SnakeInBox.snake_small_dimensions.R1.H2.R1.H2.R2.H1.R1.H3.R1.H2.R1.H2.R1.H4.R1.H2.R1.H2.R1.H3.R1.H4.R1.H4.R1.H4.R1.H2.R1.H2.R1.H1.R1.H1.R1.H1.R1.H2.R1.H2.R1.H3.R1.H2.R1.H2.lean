import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2307197 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3326223) (lf 286739) (lf 286739)) (lf 26940786647049) (lf 106115691405495) (lf 2072781)) (node (node (lf 1433735) (lf 3309933) (lf 1433735) (lf 1433735)) (lf 7449468971) (lf 55531042054213) (lf 134705543946405)) (node (node (lf 3246879176145877778452) (lf 12886089792) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 4093943829) (lf 5167996997) (lf 139104127639757)) (node (node (lf 14966579351) (lf 131954281152576) (lf 14966579351) (lf 14966579351)) (lf 270248416591036442) (lf 48384216547348) (lf 679987))) (node (node (node (lf 1351813) (lf 3277089) (lf 1351813) (lf 1351813)) (lf 1400875) (lf 7084410014100092207262) (lf 14967070879)) (node (node (lf 1543675923) (lf 12885991488) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 4899528771) (lf 132506789388457)) (node (node (lf 50031738740763) (lf 17046839422) (lf 50031738740763) (lf 50031738740763)) (lf 105015777091763) (lf 5302214727) (lf 62129856929839)) (node (node (lf 2885984291) (lf 125358956118106) (lf 2885984291) (lf 2885984291)) (lf 35738222026781) (lf 51682952658966) (lf 138554908639444))) (node (node (node (lf 110512261243017) (lf 3244337) (lf 110512261243017) (lf 110512261243017)) (lf 129205167022243) (lf 869299194305118384) (lf 1859683)) (node (node (lf 46730922074131) (lf 11275395112) (lf 46730922074131) (lf 46730922074131)) (lf 132504104607919) (lf 396360752573235268) (lf 1071986469458690250)) (node (node (lf 1286173) (lf 109962437656616) (lf 1286173) (lf 1286173)) (lf 466999) (lf 8781650092566125297862) (lf 140203907735759)) (node (lf 6778298403) (lf 106115557187741) (lf 14564270233) (lf 69826371108926))) (node (node (node (lf 1679493) (lf 3342661) (lf 1679493) (lf 1679493)) (lf 12684992683) (lf 13356277955) (lf 59930162520133)) (node (node (lf 3691192343) (lf 15704580202) (lf 3691192343) (lf 3691192343)) (lf 3691405331) (lf 58829979639883) (lf 62129722662989)) (node (node (lf 2214846487) (lf 138550679928886) (lf 2214846487) (lf 2214846487)) (lf 106115288719529) (lf 696403) (lf 132507192107241)) (node (lf 3154452519) (lf 35738356211759) (lf 122610245066907) (lf 3326211)))) (node (node (node (node (lf 1204357) (lf 3277077) (lf 1204357) (lf 1204357)) (lf 252227970163572744) (lf 106115691372719) (lf 1135026967093543068)) (node (node (lf 1695919) (lf 3309935) (lf 1695919) (lf 1695919)) (lf 4058562945784431853606) (lf 117111478853827) (lf 9003056068993060733092)) (node (node (lf 119309428007063) (lf 14228267092) (lf 119309428007063) (lf 119309428007063)) (lf 32988704571412) (lf 7315497029) (lf 132507057823917)) (node (node (lf 35736342732825) (lf 119860189937736) (lf 35736342732825) (lf 35736342732825)) (lf 103916399648939) (lf 14564368581) (lf 2007251))) (node (node (node (lf 188423) (lf 3309861) (lf 188423) (lf 188423)) (lf 10994520702001000833058) (lf 35738356260913) (lf 140202699612319)) (node (node (lf 1812127763) (lf 15301910628) (lf 1812127763) (lf 1812127763)) (lf 35737416605737) (lf 598087) (lf 131957033566376)) (node (node (lf 10404369013426501156891) (lf 105563317338136) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 105015642742935) (lf 7449731143) (lf 69826572574799)) (node (node (lf 6644097059) (lf 139652607492186) (lf 6644097059) (lf 6644097059)) (lf 8389107771) (lf 729173) (lf 1024108))) (node (node (node (lf 237585) (lf 3277117) (lf 237585) (lf 237585)) (lf 1417261) (lf 869298094524989600) (lf 6778806307)) (node (node (lf 46731190542357) (lf 12483354682) (lf 46731190542357) (lf 46731190542357)) (lf 132504104607913) (lf 396360752573218824) (lf 1071985919098699946)) (node (node (lf 4093911069) (lf 128654135607336) (lf 4093911069) (lf 4093911069)) (lf 3825655849) (lf 62127843434569) (lf 1144046262788374734)) (node (lf 6778363941) (lf 139101174472877) (lf 52232909905947) (lf 140203773386943))) (node (node (node (lf 918828892453732484) (lf 3293515) (lf 918828892453732484) (lf 918828892453732484)) (lf 15906250925) (lf 15235342531) (lf 59380406698052)) (node (node (lf 100615582834835) (lf 16912539772) (lf 100615582834835) (lf 100615582834835)) (lf 12282388643) (lf 12175328519692063703115) (lf 68726792429645)) (node (node (lf 4228112411) (lf 116560715481146) (lf 4228112411) (lf 4228112411)) (lf 105565532897448) (lf 745555) (lf 132507191877809)) (node (lf 3691307043) (lf 69823350956063) (lf 1794261) (lf 3227913)))) (node (node (node (node (lf 1335431) (lf 3277079) (lf 1335431) (lf 1335431)) (lf 128105521160357) (lf 140200686117023) (lf 6376087583)) (node (node (lf 270353) (lf 1089543) (lf 270353) (lf 270353)) (lf 16040468655) (lf 117111747322053) (lf 6644359207)) (node (node (lf 7969822186296669536392) (lf 15302008932) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638307680279) (lf 14027432133) (lf 139104127590573)) (node (node (lf 106113677910169) (lf 138551887888456) (lf 106113677910169) (lf 106113677910169)) (lf 855787295844221098) (lf 5973270551) (lf 2023603))) (node (node (node (lf 1237127) (lf 3326247) (lf 1237127) (lf 1237127)) (lf 102816082665643) (lf 292768064398032928) (lf 1826977)) (node (node (lf 3025491222364862709779) (lf 17046741118) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 91880723694654925561987088) (lf 109964519030918) (lf 61030211084363)) (node (node (lf 120407060603027) (lf 125354526933016) (lf 120407060603027) (lf 120407060603027)) (lf 9076653869361651925142) (lf 14966989007) (lf 7449960495)) (node (node (lf 11476983971) (lf 139653278580836) (lf 11476983971) (lf 11476983971)) (lf 4362575901) (lf 729113) (lf 8389492796))) (node (node (node (lf 630813) (lf 3244351) (lf 630813) (lf 630813)) (lf 3288703013) (lf 5570601027) (lf 7181459523)) (node (node (lf 117108257235091) (lf 13422878792) (lf 117108257235091) (lf 117108257235091)) (lf 8855301943827497287824) (lf 8560262142083443769540) (lf 62129722712141)) (node (node (lf 1286299) (lf 102266795671606) (lf 1286299) (lf 1286299)) (lf 532537) (lf 114912858317001) (lf 1144045712696787118)) (node (lf 125905692565667) (lf 1135012671898730652) (lf 50033282596890) (lf 140203706269886))) (node (node (node (lf 385055) (lf 3244369) (lf 385055) (lf 385055)) (lf 8707709976289488486564) (lf 1613893) (lf 130307766132963)) (node (node (lf 819738705199775878) (lf 10201735192) (lf 819738705199775878) (lf 819738705199775878)) (lf 837769598262853778) (lf 120410416439491) (lf 110016824868412175078228012)) (node (node (lf 6375858207) (lf 131953878499386) (lf 6375858207) (lf 6375858207)) (lf 34638710399003) (lf 6107586579) (lf 1085498367919587536)) (node (lf 100617059377319) (lf 69823216705583) (lf 14698586317) (lf 3260685)))) (node (node (node (node (lf 1597603) (lf 3277083) (lf 1597603) (lf 1597603)) (lf 8560081976655523119240) (lf 140200551866543) (lf 8523603999)) (node (node (lf 1319057) (lf 10201636888) (lf 1319057) (lf 1319057)) (lf 12819226791) (lf 7822338331541218279556) (lf 6577242150)) (node (node (lf 32437539397651) (lf 16107315312) (lf 32437539397651) (lf 32437539397651)) (lf 279253966913945622) (lf 1695823) (lf 1957999)) (node (node (lf 10805813401) (lf 128657088397396) (lf 10805813401) (lf 10805813401)) (lf 855786745484361882) (lf 6375923735) (lf 1108019663920054450))) (node (node (node (lf 40134926082057) (lf 3260715) (lf 40134926082057) (lf 40134926082057)) (lf 129205167038635) (lf 106115691323553) (lf 1777873)) (node (node (lf 12013756563) (lf 1187975) (lf 12013756563) (lf 12013756563)) (lf 106114751783085) (lf 44535120453701) (lf 495455339820105770)) (node (node (lf 120409073901723) (lf 139648178307096) (lf 120409073901723) (lf 120409073901723)) (lf 1515577) (lf 16040714443) (lf 110621361578709332567638062)) (node (node (lf 1351717) (lf 138554572243056) (lf 1351717) (lf 1351717)) (lf 8389107757) (lf 5973286937) (lf 69826438225983))) (node (node (node (lf 1417361) (lf 3350935) (lf 1417361) (lf 1417361)) (lf 7315234853) (lf 6644359235) (lf 15369789603)) (node (node (lf 30238247673875) (lf 14630838362) (lf 30238247673875) (lf 30238247673875)) (lf 417827) (lf 8560262142083443769480) (lf 59930565189677)) (node (node (lf 1286293) (lf 119858981978166) (lf 1286293) (lf 1286293)) (lf 35737953443865) (lf 14027432137) (lf 62129789829168)) (node (lf 1026915284114751620) (lf 35738356244535) (lf 14967070875) (lf 3195139))) (node (node (node (lf 1302673) (lf 3342687) (lf 1302673) (lf 1302673)) (lf 4228259887) (lf 55530505150531) (lf 134705812644037)) (node (node (lf 13745439023113) (lf 12215001142) (lf 13745439023113) (lf 13745439023113)) (lf 4094058533) (lf 981897982156300482) (lf 132507057873069)) (node (node (lf 10671579287) (lf 116561118134336) (lf 10671579287) (lf 10671579287)) (lf 34638576115739) (lf 14698569875) (lf 1085498367650955440)) (node (lf 819750800901554310) (lf 96111964126363120197550110) (lf 16980336797) (lf 3211535))))) (node (node (node (node (node (lf 548883) (lf 3178773) (lf 548883) (lf 548883)) (lf 252227970163589156) (lf 106115691405487) (lf 2072733)) (node (node (lf 1695879) (lf 3342701) (lf 1695879) (lf 1695879)) (lf 4228243495) (lf 55531042086981) (lf 9003074085041039229124)) (node (node (lf 3246879172297385738248) (lf 13422362641) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 32989107339300) (lf 7315497035) (lf 139104127639725)) (node (node (lf 14966841503) (lf 138551351017536) (lf 14966841503) (lf 14966841503)) (lf 279255615845777434) (lf 396363501956268052) (lf 6577340466))) (node (node (node (lf 1613957) (lf 3178789) (lf 1613957) (lf 1613957)) (lf 58827831877675) (lf 9371810785588483047582) (lf 17114587343)) (node (node (lf 1812111379) (lf 13422862408) (lf 1812111379) (lf 1812111379)) (lf 35737416622121) (lf 4899528771) (lf 128108474212521)) (node (node (lf 50031738707987) (lf 92369177608216) (lf 50031738707987) (lf 50031738707987)) (lf 101717107957927) (lf 6375989323) (lf 8523751535)) (node (node (lf 6644080675) (lf 128657491050586) (lf 6644080675) (lf 6644080675)) (lf 68723839311931) (lf 51682550005782) (lf 17114783927))) (node (node (node (lf 6198790635083801870468) (lf 3309873) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 837765199746654370) (lf 869299194305118368) (lf 827491)) (node (node (lf 46731190509587) (lf 12214255623) (lf 46731190509587) (lf 46731190509587)) (lf 106114751766697) (lf 360328107062231048) (lf 1071986469458690218)) (node (node (lf 1946378261) (lf 116559507521576) (lf 1946378261) (lf 1946378261)) (lf 35737953558569) (lf 1712209) (lf 140203907735727)) (node (lf 3020234789) (lf 139101174472891) (lf 119311240331416) (lf 69826371108926))) (node (node (node (lf 1417373) (lf 3162443) (lf 1417373) (lf 1417373)) (lf 15906218155) (lf 13624713411) (lf 59930162520101)) (node (node (lf 3691175955) (lf 16107044871) (lf 3691175955) (lf 3691175955)) (lf 3959840803) (lf 58829979607107) (lf 62129722662957)) (node (node (lf 4228128799) (lf 139650191573046) (lf 4228128799) (lf 4228128799)) (lf 106115288719513) (lf 6107603027) (lf 132507192107185)) (node (lf 3691323431) (lf 35738356211743) (lf 122610245001371) (lf 3350935)))) (node (node (node (node (lf 1335429) (lf 3162391) (lf 1335429) (lf 1335429)) (lf 128104984289447) (lf 106115691372703) (lf 1826911)) (node (node (lf 927837191354318982) (lf 3252619) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702699) (lf 125907571876035) (lf 9003074083391570215076)) (node (node (lf 6789122479188201341064) (lf 14630469649) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 32989107224596) (lf 13758980293) (lf 139104396091597)) (node (node (lf 10625473221738958618640) (lf 125357748158536) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105015911276715) (lf 16443449557) (lf 2007219))) (node (node (node (lf 319495) (lf 3211559) (lf 319495) (lf 319495)) (lf 10994736874783114616866) (lf 292768064666533936) (lf 1144036915530023070)) (node (node (lf 3422740499) (lf 15704563818) (lf 3422740499) (lf 3422740499)) (lf 62125695672361) (lf 581699) (lf 128108407095464)) (node (node (lf 102815008792731) (lf 109961363914776) (lf 102815008792731) (lf 102815008792731)) (lf 135801968320663) (lf 7449862223) (lf 69826572574767)) (node (node (lf 3615787041520735256611) (lf 128658162139236) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 68723570860077) (lf 5973385241) (lf 8389492796))) (node (node (node (lf 368657) (lf 3309885) (lf 368657) (lf 368657)) (lf 3288703019) (lf 1597507) (lf 876643)) (node (node (lf 5704458261) (lf 12885426183) (lf 5704458261) (lf 5704458261)) (lf 7084346957107568115856) (lf 128106595147973) (lf 1941613)) (node (node (lf 4093878293) (lf 131952670539816) (lf 4093878293) (lf 4093878293)) (lf 3825655833) (lf 62127843418185) (lf 1144046262788374702)) (node (lf 10773348923201055662114) (lf 139101174472861) (lf 51683154083914) (lf 140204243271902))) (node (node (node (lf 253969) (lf 3342667) (lf 253969) (lf 253969)) (lf 12684992677) (lf 14161633475) (lf 59380406698020)) (node (node (lf 100615985504407) (lf 17046683655) (lf 100615985504407) (lf 100615985504407)) (lf 12282388627) (lf 129206509478091) (lf 68726792429613)) (node (node (lf 6375596059) (lf 119859250413626) (lf 6375596059) (lf 6375596059)) (lf 101717040758936) (lf 680003) (lf 132507057856689)) (node (lf 3691372583) (lf 34638576148527) (lf 1794253) (lf 3178765)))) (node (node (node (node (lf 1597575) (lf 3162395) (lf 1597575) (lf 1597575)) (lf 128105521225897) (lf 105015911309487) (lf 69825364451407)) (node (node (lf 401425) (lf 1106053) (lf 401425) (lf 401425)) (lf 11745452199) (lf 125907840344261) (lf 7449665575)) (node (node (lf 7969822190145161576584) (lf 15704342545) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 30239992635415) (lf 1679557) (lf 9298240007368015970476)) (node (node (lf 10805829785) (lf 139651399532616) (lf 10805829785) (lf 10805829785)) (lf 855787295844221082) (lf 6376022087) (lf 1859795))) (node (node (node (lf 1368199) (lf 3162411) (lf 1368199) (lf 1368199)) (lf 129204361732267) (lf 292766964886405152) (lf 14967054545)) (node (node (lf 10134659219) (lf 139271) (lf 10134659219) (lf 10134659219)) (lf 91882494582086001678942224) (lf 113263121064070) (lf 59930565173323)) (node (node (lf 120409073885339) (lf 128653061865496) (lf 120409073885339) (lf 120409073885339)) (lf 9076626847213796245654) (lf 16040730831) (lf 69826438324271)) (node (node (lf 12013854883) (lf 131957099724906) (lf 12013854883) (lf 12013854883)) (lf 8389140541) (lf 5973385289) (lf 16980549869))) (node (node (node (lf 630829) (lf 3277119) (lf 630829) (lf 630829)) (lf 4094042157) (lf 6644342851) (lf 7181459491)) (node (node (lf 117108525703317) (lf 14227767303) (lf 117108525703317) (lf 117108525703317)) (lf 1466419) (lf 7969930299079227113608) (lf 62129722712109)) (node (node (lf 12684894365) (lf 105565330604086) (lf 12684894365) (lf 12684894365)) (lf 3825541145) (lf 14027448525) (lf 1974385)) (node (lf 125905692598437) (lf 1135011022429847708) (lf 423388398255423514) (lf 1148553160883421374))) (node (node (node (lf 647199) (lf 3342673) (lf 647199) (lf 647199)) (lf 1433647) (lf 46734143692867) (lf 128108474425541)) (node (node (lf 819742003734659206) (lf 11274616849) (lf 819742003734659206) (lf 819742003734659206)) (lf 4094107699) (lf 129206509461699) (lf 132507057873125)) (node (node (lf 10805829787) (lf 138550948364346) (lf 10805829787) (lf 10805829787)) (lf 33539064487979) (lf 14295916739) (lf 1085498367919587504)) (node (lf 100617059360931) (lf 69823216705567) (lf 16980336853) (lf 3293453)))) (node (node (node (node (lf 873787397950718084) (lf 3178785) (lf 873787397950718084) (lf 873787397950718084)) (lf 8560118005452542083208) (lf 140200551866527) (lf 12913288357382577569822)) (node (node (lf 1450129) (lf 11275378728) (lf 1450129) (lf 1450129)) (lf 16040452263) (lf 8412670172895966150788) (lf 7382548518)) (node (node (lf 50031738724379) (lf 16912449553) (lf 50031738724379) (lf 50031738724379)) (lf 252231819058266134) (lf 5436465223) (lf 7584211051)) (node (node (lf 12953329821) (lf 131955623329876) (lf 12953329821) (lf 12953329821)) (lf 1548349) (lf 51682952757318) (lf 16980549861))) (node (node (node (lf 9740061028098951421958) (lf 3309867) (lf 9740061028098951421958) (lf 9740061028098951421958)) (lf 102816082649251) (lf 106115557171377) (lf 1777825)) (node (node (lf 7748434236364146507923) (lf 10200743943) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030849709) (lf 40136939708425) (lf 486447590205374506)) (node (node (lf 120409073868947) (lf 100066832859176) (lf 120409073868947) (lf 120409073868947)) (lf 4362543159) (lf 14966972615) (lf 140203907735787)) (node (node (lf 2751766563) (lf 139654083887216) (lf 2751766563) (lf 2751766563)) (lf 8389107741) (lf 14564368585) (lf 8523726942))) (node (node (node (lf 1679505) (lf 3178821) (lf 1679505) (lf 1679505)) (lf 7315365933) (lf 5570650179) (lf 15772442819)) (node (node (lf 1677910035) (lf 15301640199) (lf 1677910035) (lf 1677910035)) (lf 417811) (lf 8560262142083443753096) (lf 68726792478797)) (node (node (lf 1548445) (lf 125356540198966) (lf 1548445) (lf 1548445)) (lf 4362543145) (lf 16174948557) (lf 508967238280806448)) (node (lf 1368103) (lf 35738356244527) (lf 14698569931) (lf 3219847))) (node (node (node (lf 1433745) (lf 3178861) (lf 1433745) (lf 1433745)) (lf 7449485359) (lf 55531042021443) (lf 134705812644005)) (node (node (lf 18143619768329) (lf 12482723857) (lf 18143619768329) (lf 18143619768329)) (lf 4094058517) (lf 1053955576194228418) (lf 139104127639781)) (node (node (lf 12819095707) (lf 119859653066816) (lf 12819095707) (lf 12819095707)) (lf 2287666513556575436826) (lf 1744981) (lf 1085497268139327664)) (node (lf 1384489) (lf 96114251527134608856891422) (lf 1745101) (lf 3244303))))) (node (node (node (node (node (lf 548899) (lf 3195157) (lf 548899) (lf 548899)) (lf 252224121671548936) (lf 106115691405471) (lf 16980287693)) (node (node (lf 1433759) (lf 3162479) (lf 1433759) (lf 1433759)) (lf 7449468967) (lf 11953868503918762827842) (lf 9003074085041039229092)) (node (node (lf 3246879176145877778440) (lf 13422960712) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 32989107339284) (lf 5436448837) (lf 139104396091621)) (node (node (lf 8191210140627843104918) (lf 139650862661696) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105016045559987) (lf 46734747664404) (lf 2023669))) (node (node (node (lf 1105927) (lf 3195173) (lf 1105927) (lf 1105927)) (lf 58827831894059) (lf 9371806279240076607646) (lf 17114587295)) (node (node (lf 3422724115) (lf 14228168788) (lf 3422724115) (lf 3422724115)) (lf 62125695688745) (lf 5302198343) (lf 132506789159081)) (node (node (lf 10404224882845128286226) (lf 100065759117336) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 105015777091751) (lf 7449731147) (lf 7584211023)) (node (node (lf 2886000675) (lf 131956025983066) (lf 2886000675) (lf 2886000675)) (lf 4094124077) (lf 1777753) (lf 17047675062))) (node (node (node (lf 7379382255801213173892) (lf 3326257) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1053937981860438178) (lf 869299194305052832) (lf 7181475939)) (node (node (lf 5704425491) (lf 12214919222) (lf 5704425491) (lf 5704425491)) (lf 132503030833321) (lf 396356904081195016) (lf 1071986469458493610)) (node (node (lf 4093878299) (lf 119858042454056) (lf 4093878299) (lf 4093878299)) (lf 35737953558553) (lf 44535523156041) (lf 140203773485263)) (node (lf 55528357437477) (lf 139100906021037) (lf 1794139) (lf 140204310388927))) (node (node (node (lf 1679517) (lf 3195211) (lf 1679517) (lf 1679517)) (lf 11879686309) (lf 15235326147) (lf 55531981545509)) (node (node (lf 3691241495) (lf 16107233392) (lf 3691241495) (lf 3691241495)) (lf 3959840787) (lf 12175256455500821782594) (lf 68727060930637)) (node (node (lf 6375612447) (lf 105565599039546) (lf 6375612447) (lf 6375612447)) (lf 101717107875993) (lf 5704933443) (lf 132507192074449)) (node (lf 30239724199971) (lf 69823350956087) (lf 120410684874907) (lf 3178761)))) (node (node (node (node (lf 1597573) (lf 3211543) (lf 1597573) (lf 1597573)) (lf 128105521160359) (lf 140200686117047) (lf 6376087631)) (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (lf 11879702695) (lf 125907840311491) (lf 9003074085041038983332)) (node (node (lf 7969714099905612644488) (lf 14630920282) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1499191) (lf 1679563) (lf 139104396091565)) (node (node (lf 10625612834976808796176) (lf 128656283091016) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 105015911276699) (lf 9002984002601856041108) (lf 2023651))) (node (node (node (lf 581639) (lf 3227943) (lf 581639) (lf 581639)) (lf 10994736881380318609451) (lf 292768064666533920) (lf 1827033)) (node (node (lf 5570224147) (lf 16107217008) (lf 5570224147) (lf 5570224147)) (lf 62126769446957) (lf 647239) (lf 131957033337000)) (node (node (lf 120407194837147) (lf 116558433779736) (lf 120407194837147) (lf 120407194837147)) (lf 7010591510958326464662) (lf 14027448523) (lf 8523735147)) (node (node (lf 11208532131) (lf 131956697071716) (lf 11208532131) (lf 11208532131)) (lf 68723570860061) (lf 729161) (lf 1024060))) (node (node (node (lf 630801) (lf 3162431) (lf 630801) (lf 630801)) (lf 3020251173) (lf 4765294659) (lf 811075)) (node (node (lf 5704491029) (lf 12886007872) (lf 5704491029) (lf 5704491029)) (lf 8855234388183685070992) (lf 128107132035269) (lf 62129722712165)) (node (node (lf 10805813403) (lf 138549740404776) (lf 10805813403) (lf 10805813403)) (lf 4362543145) (lf 12396576851988690042896) (lf 1080995317913600174)) (node (lf 95119098552483) (lf 864795044787617948) (lf 51683154083866) (lf 140204243271870))) (node (node (node (lf 385041) (lf 3178833) (lf 385041) (lf 385041)) (lf 15906218149) (lf 15235375299) (lf 55531914428452)) (node (node (lf 100615985488019) (lf 17046757502) (lf 100615985488019) (lf 100615985488019)) (lf 12550824099) (lf 129206375243971) (lf 110016382146554406048989228)) (node (node (lf 4228112407) (lf 125356808634426) (lf 4228112407) (lf 4228112407)) (lf 105565532782744) (lf 679955) (lf 132507057660081)) (node (lf 88858040197222780681601030) (lf 34638576148511) (lf 2072795) (lf 3195149)))) (node (node (node (node (lf 1335443) (lf 3195163) (lf 1335443) (lf 1335443)) (lf 6789194545579406164104) (lf 105015911309471) (lf 69825364451359)) (node (node (lf 663569) (lf 1089553) (lf 663569) (lf 663569)) (lf 12819226795) (lf 125908377215173) (lf 7382777926)) (node (node (lf 7969822190145161560200) (lf 15704662122) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 34638307581975) (lf 15906480325) (lf 9298226494919463764140)) (node (node (lf 12953329823) (lf 119860995244116) (lf 12953329823) (lf 12953329823)) (lf 855787295844155546) (lf 6376022039) (lf 1859763))) (node (node (node (lf 1630343) (lf 3195179) (lf 1630343) (lf 1630343)) (lf 102815948431523) (lf 106115691421873) (lf 14967054497)) (node (node (lf 10403094675) (lf 1187847) (lf 10403094675) (lf 10403094675)) (lf 91882494649641645491191824) (lf 113263053914246) (lf 61030076801099)) (node (node (lf 102815008776339) (lf 131951596797976) (lf 102815008776339) (lf 102815008776339)) (lf 9076653869361651826838) (lf 13893198023) (lf 8523735119)) (node (node (lf 12013887651) (lf 138554169589866) (lf 12013887651) (lf 12013887651)) (lf 68723839311917) (lf 48933972287513) (lf 139104597409980))) (node (node (node (lf 1207006484530167824) (lf 3309887) (lf 1207006484530167824) (lf 1207006484530167824)) (lf 7315267629) (lf 5033746499) (lf 15772459235)) (node (node (lf 954848892909928580) (lf 14228185172) (lf 954848892909928580) (lf 954848892909928580)) (lf 450611) (lf 8560226109437932765320) (lf 68726792478821)) (node (node (lf 1319069) (lf 109963377180726) (lf 1319069) (lf 1319069)) (lf 466985) (lf 14027448521) (lf 62129856946225)) (node (lf 774711505958748292) (lf 1135012671898615964) (lf 14967070931) (lf 3162371))) (node (node (node (lf 647215) (lf 3162463) (lf 647215) (lf 647215)) (lf 3288719403) (lf 55530236715075) (lf 134706081112293)) (node (node (lf 1253401) (lf 11275477032) (lf 1253401) (lf 1253401)) (lf 3825623077) (lf 129207314800843) (lf 139104396091627)) (node (node (lf 10805829783) (lf 139650460008506) (lf 10805829783) (lf 10805829783)) (lf 33539064487963) (lf 14295916691) (lf 8892402629997261095088)) (node (lf 783718705347707014) (lf 69823216672815) (lf 14698586269) (lf 3326221)))) (node (node (node (node (lf 1122437) (lf 3211553) (lf 1122437) (lf 1122437)) (lf 8560118009301034123400) (lf 140200551833775) (lf 14967070927)) (node (node (lf 1712273) (lf 12214902838) (lf 1712273) (lf 1712273)) (lf 16040583343) (lf 8412670172896167501956) (lf 60479716769830)) (node (node (lf 32437673615379) (lf 16912621692) (lf 32437673615379) (lf 32437673615379)) (lf 279253966913847318) (lf 6376005711) (lf 69826572574827)) (node (node (lf 12953329817) (lf 138552693194836) (lf 12953329817) (lf 12953329817)) (lf 4362575931) (lf 51682952757270) (lf 16980549845))) (node (node (node (lf 9740205143287027277830) (lf 3178801) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 129204361715875) (lf 106115288670369) (lf 1712289)) (node (node (lf 1220629) (lf 10201653272) (lf 1220629) (lf 1220629)) (lf 106114751783081) (lf 48933703852103) (lf 495454789460115498)) (node (node (lf 837756402579759250) (lf 102265856147496) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825655849) (lf 16040714439) (lf 132507192090831)) (node (node (lf 55528088969251) (lf 139654889193596) (lf 55528088969251) (lf 55528088969251)) (lf 95509714830349899919622172) (lf 14564368537) (lf 8523726910))) (node (node (node (lf 1286277) (lf 3195205) (lf 1286277) (lf 1286277)) (lf 11879686315) (lf 6644392003) (lf 15772442787)) (node (node (lf 30238650343447) (lf 15301927012) (lf 30238650343447) (lf 30238650343447)) (lf 3959873587) (lf 1663051) (lf 68726792478765)) (node (node (lf 1302559) (lf 128655075131446) (lf 1302559) (lf 1302559)) (lf 4362543129) (lf 16174948553) (lf 62129789599792)) (node (lf 30239321546787) (lf 35738356244511) (lf 14698569883) (lf 3227907))) (node (node (node (lf 1695889) (lf 3195245) (lf 1695889) (lf 1695889)) (lf 3154468903) (lf 46734412161093) (lf 128108474179749)) (node (node (lf 48930482233367) (lf 12483436602) (lf 48930482233367) (lf 48930482233367)) (lf 3422855189) (lf 1679437) (lf 130307900350669)) (node (node (lf 14966579355) (lf 125357211287616) (lf 14966579355) (lf 14966579355)) (lf 279256166205636650) (lf 46734814781461) (lf 811091)) (node (lf 26940786663461) (lf 96114251527134608856825886) (lf 2072789) (lf 3260687))))) (node (node (node (node (node (lf 1161964990027153414) (lf 3227925) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 252227970163589128) (lf 140200686117051) (lf 16980287645)) (node (node (lf 1695903) (lf 3285391) (lf 1695903) (lf 1695903)) (lf 7449600047) (lf 11953940561512800755778) (lf 8707908163813707907236)) (node (node (lf 3246879176145877762056) (lf 14227767313) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 30789681315860) (lf 7315529805) (lf 132507057823949)) (node (node (lf 1318945) (lf 116561655005256) (lf 1318945) (lf 1318945)) (lf 105016045559963) (lf 48384216432660) (lf 2007267))) (node (node (node (lf 73735) (lf 3227941) (lf 73735) (lf 73735)) (lf 58827831861283) (lf 1581121) (lf 140202699612367)) (node (node (lf 5570207763) (lf 14630821978) (lf 5570207763) (lf 5570207763)) (lf 62126769446959) (lf 5302198343) (lf 131957033566408)) (node (node (lf 10404368998033204142098) (lf 102264782405656) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015642841239) (lf 6375989319) (lf 7584210991)) (node (node (lf 3422871587) (lf 138553095848026) (lf 3422871587) (lf 3422871587)) (lf 4094124061) (lf 5973385289) (lf 2072701))) (node (node (node (lf 7379454313395251101828) (lf 3178813) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1053944579064422562) (lf 869299194036617376) (lf 6778806339)) (node (node (lf 1946361877) (lf 12482723847) (lf 1946361877) (lf 1946361877)) (lf 132504104607917) (lf 396360752573235208) (lf 1062978719843958954)) (node (node (lf 2214830101) (lf 125355600674856) (lf 2214830101) (lf 2214830101)) (lf 4362543159) (lf 62127843434573) (lf 140203773485231)) (node (lf 6778331173) (lf 139100906021021) (lf 52232909905995) (lf 140204310257855))) (node (node (node (lf 1679533) (lf 3244363) (lf 1679533) (lf 1679533)) (lf 12685025453) (lf 14161600707) (lf 59930162274341)) (node (node (lf 84022336846697872777953286) (lf 16912449543) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12550856883) (lf 12175328513094859710530) (lf 68727060930605)) (node (node (lf 2080595991) (lf 109963645616186) (lf 2080595991) (lf 2080595991)) (lf 106115288604825) (lf 5704933395) (lf 132507192074417)) (node (lf 3154436131) (lf 69823350956079) (lf 999919527894007962) (lf 3211529)))) (node (node (node (node (lf 1204359) (lf 3227927) (lf 1204359) (lf 1204359)) (lf 128104984289445) (lf 140200686117039) (lf 8523604059)) (node (node (lf 139273) (lf 3219847) (lf 139273) (lf 139273)) (lf 12819243183) (lf 125908377182403) (lf 7449894983)) (node (node (lf 7969822190145161576596) (lf 15301640209) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34638307680295) (lf 15906480331) (lf 139104127590605)) (node (node (lf 106113677910173) (lf 131954818023496) (lf 106113677910173) (lf 106113677910173)) (lf 105015911211163) (lf 5973368855) (lf 2023635))) (node (node (node (lf 1122439) (lf 3309863) (lf 1122439) (lf 1122439)) (lf 10994736881380184383522) (lf 292768064666468384) (lf 1827025)) (node (node (lf 5570256915) (lf 16912523388) (lf 5570256915) (lf 5570256915)) (lf 62126769446953) (lf 113812943986883) (lf 1925227)) (node (node (lf 102814874558611) (lf 119856968712216) (lf 102814874558611) (lf 102814874558611)) (lf 9076653869361651925158) (lf 14027448519) (lf 7449960527)) (node (node (lf 11476967587) (lf 138553766936676) (lf 11476967587) (lf 11476967587)) (lf 4362575917) (lf 5973286937) (lf 8389492796))) (node (node (node (lf 368669) (lf 3211583) (lf 368669) (lf 368669)) (lf 4094009387) (lf 5033730115) (lf 811043)) (node (node (lf 10182981046451145187346) (lf 13422362631) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 8855301943827497320592) (lf 128107668906181) (lf 68727060930667)) (node (node (lf 12684861595) (lf 139649252048936) (lf 12684861595) (lf 12684861595)) (lf 4362543129) (lf 12396716465226540220432) (lf 1144046262788145326)) (node (lf 125905424130211) (lf 1135012671898730668) (lf 51683154018330) (lf 140204243140798))) (node (node (node (lf 647185) (lf 3211601) (lf 647185) (lf 647185)) (lf 15906349229) (lf 8338874188302428700867) (lf 59380406452260)) (node (node (lf 711652314142883974) (lf 10200743953) (lf 711652314142883974) (lf 711652314142883974)) (lf 12550824083) (lf 129207314784459) (lf 110016824881924623630434348)) (node (node (lf 6375596055) (lf 128655343566906) (lf 6375596055) (lf 6375596055)) (lf 1531963) (lf 6107586627) (lf 132506789224625)) (node (lf 100616656707747) (lf 69823216705591) (lf 1794205) (lf 3244301)))) (node (node (node (node (lf 1597587) (lf 3244315) (lf 1597587) (lf 1597587)) (lf 8560118009301034123428) (lf 140200551866551) (lf 8523604047)) (node (node (lf 1187977) (lf 1187973) (lf 1187977) (lf 1187977)) (lf 16040452267) (lf 125908377247941) (lf 7382777894)) (node (node (lf 1269787) (lf 16107044881) (lf 1269787) (lf 1269787)) (lf 279253966913945638) (lf 1941709) (lf 9298240007367613317292)) (node (node (lf 106113677893785) (lf 125358553464916) (lf 106113677893785) (lf 106113677893785)) (lf 846779546229620890) (lf 5570617367) (lf 1728691))) (node (node (node (lf 1122313) (lf 3244331) (lf 1122313) (lf 1122313)) (lf 129204227498147) (lf 106115691389105) (lf 14966988961)) (node (node (lf 10403111059) (lf 1105937) (lf 10403111059) (lf 10403111059)) (lf 91882494649641645356941328) (lf 1646665) (lf 495455339820105802)) (node (node (lf 120407194820755) (lf 138548666662936) (lf 120407194820755) (lf 120407194820755)) (lf 9076653868811560468630) (lf 14966972619) (lf 8523735087)) (node (node (lf 8338730055520019054755) (lf 139653681234026) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 68723839311901) (lf 5973385241) (lf 2089087))) (node (node (node (lf 1286289) (lf 3326271) (lf 1286289) (lf 1286289)) (lf 4094009381) (lf 5570617411) (lf 15369789635)) (node (node (lf 1237015) (lf 14630469639) (lf 1237015) (lf 1237015)) (lf 483379) (lf 8560262138234951729288) (lf 59930565189709)) (node (node (lf 12684861589) (lf 116560447045686) (lf 12684861589) (lf 12684861589)) (lf 466969) (lf 16174948559) (lf 62129789829200)) (node (lf 1026913085091496068) (lf 1564735) (lf 14967070923) (lf 3187075))) (node (node (node (lf 9961593105864873607174) (lf 3318163) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288719399) (lf 46734412128323) (lf 130307766132933)) (node (node (lf 18143619768341) (lf 12214255633) (lf 18143619768341) (lf 18143619768341)) (lf 3825623061) (lf 129207314768067) (lf 132507057873101)) (node (node (lf 14966595743) (lf 109964048269376) (lf 14966595743) (lf 14966595743)) (lf 34638576115755) (lf 14698569923) (lf 1085498367919390896)) (node (lf 819747502366670982) (lf 69823216672799) (lf 16980336845) (lf 3162383)))) (node (node (node (node (lf 1220741) (lf 3244321) (lf 1220741) (lf 1220741)) (lf 8560118009301034107016) (lf 140200551833759) (lf 17114587355)) (node (node (lf 1204243) (lf 12483338298) (lf 1204243) (lf 1204243)) (lf 8781505959783715651750) (lf 1630279) (lf 132506789388489)) (node (node (lf 50029859659795) (lf 17046683665) (lf 50029859659795) (lf 50029859659795)) (lf 279253416822489110) (lf 7449747535) (lf 62129856929871)) (node (node (lf 2617548835) (lf 139652204838996) (lf 2617548835) (lf 2617548835)) (lf 35738222026797) (lf 48384015122454) (lf 16443547861))) (node (node (node (lf 9740205152083120300038) (lf 3211569) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 129205167055019) (lf 7121298999747529801888) (lf 122060287901856)) (node (node (lf 1677893651) (lf 11274616839) (lf 1677893651) (lf 1677893651)) (lf 132503030849705) (lf 44535120453641) (lf 131407411765419)) (node (node (lf 981871590655615122) (lf 105564391079976) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825655833) (lf 16040845519) (lf 132507192090799)) (node (lf 3020202019) (lf 106115557187757) (lf 119311307448473) (lf 8523595838))) (node (node (node (lf 1417349) (lf 3227973) (lf 1417349) (lf 1417349)) (lf 11611234469) (lf 3615931174303144902723) (lf 1876069)) (node (node (lf 2080579607) (lf 15704342535) (lf 2080579607) (lf 2080579607)) (lf 3691405347) (lf 58829979623499) (lf 68727060930661)) (node (node (lf 2214846491) (lf 131953610063926) (lf 2214846491) (lf 2214846491)) (lf 3825541145) (lf 1728595) (lf 62129655382064)) (node (lf 2751782947) (lf 69823350956091) (lf 14698504347) (lf 3260675))) (node (node (node (lf 1302663) (lf 3244397) (lf 1302663) (lf 1302663)) (lf 4228243499) (lf 55530505183301) (lf 130307497435301)) (node (node (lf 18143619751945) (lf 12885426193) (lf 18143619751945) (lf 18143619751945)) (lf 4094107685) (lf 5436448843) (lf 130307900350637)) (node (node (lf 12819095703) (lf 128655746220096) (lf 12819095703) (lf 12819095703)) (lf 279256166205636634) (lf 48384216547396) (lf 811059)) (node (lf 26940786663433) (lf 96114251522628260181950494) (lf 1745053) (lf 3293455))))))
set_option maxRecDepth 524288 in
private def p2307197 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2474482809d01361ad41bc8b7a8d6b246456189150f521b2c36f89110caa1a0c35a868a902b12a42cf46b58d5a08445aa43798e322ddc4eb4375921a15a42d288b5011a0dd449085cb0b9a1eec3df859b0b3a0a1c294816d08aa02a403b87f9111e20543f6886506f224242fe891d16ea1ea43d68919028a286a1bccb270afe050c280812509ce0de435a878295a70ce4569486381ae042a1bac90d0ad216942cd83750bfa242459388630b822baa431cb4d12110dd648685690b4a16742cd88b5011a015c02d891d0c1216f43d487ad0b96173447885030736051412d852108aa045c0548b3d00aa23e43f58a6f111a23f43ea886306ea001c2738b7f8ca61e0a5bec3ef0f7d2d2600b813b165101e65be890100f22d2448e8adf11fa101c04d809916e52df65a48acb12392dee567877696f3078c18d4b778e76192c48a4b498bfa2d2203ccb4900fa01e42f4862a96eb027404d87bb0f521c64365877696e72b842224b7186361dfc34b4b6f8dbe1ea25aac09b01321eb41cd844916a92db638d864b0d29285632e8a1496d70b541814b6987362d9e36587b495d30f5c574875896cb071c50e4b63838e19b25b0ca9b0eed2d7e39187ba96bb032c1834b5b83c61a5a5acc1c706052d5e2db8ad096ab2b2c4804b53873a0dfa5a8c2d50f052d3e2b08ad89693242404c80970c5a2d242d48b27017a04345a6c0cb11e12d2e15782069693035c4848b3f8ac2182c59f4b478b522d162b0859c96872d044784ae78c8a2b9a5a0c5ab15a92cfe2d4859c967b03842ce4b3b855e1d6259cc5610afd2cde38e87ba966b1914366866a9667191436a866a96630b745714b2f8ac61602596c72d0f752cae322866a965313ec2f34b278ac21602592c72d0d292c8e16e831896431cb434b4b1f86c2085258ec1fd08552c6e23a8b198942131258bc56b0fad2c560708b0c962715b4172878296231b543d54b0f83c61a62586c3d906312c2e32286d71613120c3344b07916a023406080c913b52c163228a0a8fb3223c3ec49e993d201da581c49f0b3d2c06070859e95ff095c128843295fb0b5418d4afb85aa0c6257cc6bd0d72140c2724af78e5a2a5a569c09b01320d441a08ad312012bd60638304948f032c5234af389521a62578c39d08592bbe1a88aed85ae0e741814aeb89522412574c7190f992b9e3668ac095cb1fac02a4ae38ac21e0a570c39b0f592b7e1d487ac95bb0b6c3eb49e187ae0e423ebc7d713c12b6e1eb839b08892b66254859a95af1b543d44ad58ac22b42569cacd11f12b460658580959f1b2c3d44acd881a111a565c3b30f592b263258ac78e32275a562c0cb06092b0e36787a89583120433442238446089c2e685cb0236048c27184df13b52afe446886287a3118c285849a879f0f4403183ce957b2aec3028a3a95771e743da860714d129e62ad8a7895730d841974ab78c02290455ac7b51477180c51d4ab38a1a13e238ac51700d2180c38a4ab18a261262557c51309352aae55587118e2227ba556caab0e1a27ba555c7b5079227ba554c3530072041a4f7c5f913dd2a9e20687ce954b0d9c551c19d02252a862e0863e953f0b242204a9d8e321ef254dc7190f752a661358068952f0f943de4a9583b60cca549c3e50f7d2a4603b83f9151f1ff44438852951b076c34d4a8b8c1e2a261ef87be950f192c4eb4a858caa1e6228fc51d0a3d21d6446887490030af421f47e380ee1f8c4004a838f2a1b0a540c13b0bcd29fe383806894fb1cd43dd4a7b8d961eaa53cc7070ef529a63858a6894ef1c8c53ac6430d2929ce2548a718c861a62527c401149d29be1738417072529b639b87bc94d70a64045451f8a3e1eea534c70d00d1299e396869c94cb0b7418b4813911a204a531c60b0f7d29863df852b0f79297e03b81270ff22976447881494b70b9c1e1839294b30f5c3df4a578b3614a43dd4a558e521eea529c60f0f7d29461648446949f0b9c1984a4d8e82292e2ab87769493192c34b4a478ac2160a522c3a30f59290e27a85e694831c440344a3f8c161eea51ec2d5060d28ee1e4806894731c143da4a378e461ef251ac4a70d2928ce14187bc905b222c4164a3180ee14640454a2f8df61ed2516c4ad0b3614ac34a4a2b893e166a514c64b0f05289e39687bc944b15a430684ad0b3520e640c88871071288e16b83a9060528862b58782943f12043364a1d8c8619aa50dc6e50dce015250cc5630f05285e34486850a2a1c240344a1584821b22509c6450d9a1ae2508c4f70482006a507c6450d7928363a087ca94171b343344a0981ca038c4e64a078d9a1c6c3ab4a0582560e4a501c1b9060528060dc868a93ff038418c49fd83c60c5a4fdc5170d8127e63c287ca93ef18a4313808a93eb031418249f3818a16024ecc007039227624f8c5790aee006a4f7c5f700d1143e36186c904de143c03449ed8e8e1d1404549eb80aa062c3f6888f103927a63fc89e780aa1f6e3ed87ec93cb1c6c34b49e38fae03144f0c7d5000d277e32d84f70d8d277606689db800e276602a87d5111a1faa4ebc4a90d291c06381870100d127561f787bc93a71b7c4e8c3b30f55273e3c4878709e312bc278846e939b07a40f589cb800e01dc3ec888f0ff127263fc8076938f0b743c149c588ca118c36049c386ca044a4e0c5ad12a926fe1a0835112a5) (ReplayFast.packedGroup 6 0xdbc3d282d517bd2176447885c841703b44ab8441088e0e6c0c3803705aa0c0c105831a842f2a043c28217132e300c164899b18120af415080ed12ae109c1b787a505aa0d045efc75913ef1edc46a890711a6242438c87d10c1627dc4ca85690b3a166c072869317e20c5a10bc041114a2f7c10b4c098d961b7c4ce8bed87861ed2540c997180a0b2415e899b11aa2424540899f0f9a1f3c3128bec980b03b44ab8be7125a038422084470736061c16a833f0b620c0c18d8037041706e41054be7980a2f9a603c6cd1331301602088a517bf17040ce811517be110a601c041132e03b44ab842706de241c469844107360b541a083030372087c10a86a503b6266c18d8bcd062e190c0728bf10d2d30060d781d897ff01040854bfd8f6e1a8c1b7890711a62ff43ae8bd50a86127c26c4bfd97e21a4c0b885a0836706cc0d88390806f00dc020892d01c20d2c0824bfb8082136a5efc0b317bd2fe60ed831a97ef1c6451f4bf58f361ed25f9c1e90c9e1a5a346c909114a0e6c1e183c1077e0c0c4ce80690372124c3d586cb0d0f1a1c3c3868c97e31c943938a8f80ee2a3c1fe4a81921222943918a81133a0f0c22082c317792fbe120839097db14fc0454beb8592266a5f2c39b14052a0636f87590f560a841cd84408417076c10a40ed86c203b419681db04161e8c4cf8be5132e2a044c384a90d321a6c32587190e4626644cd86f317d30b24350877295032f944cb836101da0cb40f781f104161e8c4cf878f0d462a0438c872313362f661648a1095030cb40ed88d512121a5c3dd869b0c16183c24f89951502022c0ca813903092a06325899911aa22945ec84f51502006a5f3c041033a17040894be586c203b419681db0c862f94579898697cb082c321836101da0cb40ed87a3133e2f3434b899b17c71c645c742178b4a16c44968041154903b61b08909114a03b410b899b05921a84223844102a60efc53c8068842f03b406b820b0f46267c3c787850e46085c5f38987095216b45ea42178e46235448488a50f76182c307899515562f8c5f2899c81db082c19580d706c21e8c4cf88d5121222944cb80ed13360b24223844102ea054c1df8069042e261c2d68bc90c1e17ac4ca42178d4a087410b804103b2005407740ed8416190c3d1899f0f1e1c8c0768be713ae261a076c72305ce235445287bb0c16183c4ca8be302f203b41cc89990442284a5f1c2e711aa03bc5f180b714b626725f3c361114a03a4020819d0b82110c5ef811497cb03b45f24be391aa24245f18be595862662076c2e701d92f8e07780b70732179c11f84f501152f565ea869497c30be43d549f18dbe1eaa105c36105ce0cbc0f781f1149e235448488a513e216942d685b1130e24b40748041176e067400d8115011612bc2aa84d9041610fc5efc3c101a92f7637986f50f412f6632086430c96265c4cc848b09e611ba4f8c9f1133e0d84173832f03e2076c52780d717b206043e74bd991aa24240458bd90fa61c644f6869717b7192c4cc4bd98c16189c2ce8bd78ad226524f8c36105ce0cbc0ed8a4f01ae27c44c384a90d322f563be859e93e327c45e9c7190e46266c5c7c2c90d4a28462ae877893e30d84173832f03de07c452782e7065e076c46a8909114a1eec305860f132a27c434b869b0c82190c32584a9171e265c4cc898717a6022c076c13901da0e6450885e697a727c427a85e70276006c24589ce97a30e641c8814f0a1d29fe3848a7e979f0d441a089790802255a5e6c6430e461a5a5e5c2dd07de0dfa19ac9d50f7a0f7c4a9432d866a1e441964bc9895216825e3c0e10b412f161fb8bc38c321efa2d7c0e10b5e167a5e0c29704892efe303860500d12ef6300860300d12eee28d859a9773019403383cc976f102c0758330976b25bc1d1897e9767008c3444bb18c862b025d7c2dd175b0f6418b4bab839e1a12535c03314d52ea63a184190f992e9e15f87430ef12e9600f80230b192e8e20f87ce97430b5c16a8950973f22343fb4b9d88c613ea442c88d11092e6e2f68056973301dc07387fd110e20425cbc35108612e5616b83029727105c19b49ff85aa27fa5c8c2af0ebd2e3e4f8879896c7190c5b14b8d8bd224225c5c64b0e5a2d6a5c4c2d506820c625c3cadb0f7902e605c813c970b1b2c5c1c7190d852e06240858696ef0f5c3de4b7587ae10c25b8c1c7060d2c4e17887988b1700e4102405780f2027402b858a960f240452288fc95a715a456c47fb813a162e04c863e86f316cc2bf437586f22412060c4710afd01ee1ef87bc80b30f5c51b4057921a15a403c805700b60dd4307860d0c2224842c589090c12030447c87a30f961f3c55383d7082e2b4c47e89010e32169445a808d164e15fc02c89110c861204241847b0f062c4c34b890505c6170400388f10fba2c1c445839f0ff610ac13b807680b301ec02c805700fa1e6c5b8874d0df60f343da4b71813a026c1bc8705120a2d3634f877a8183243430789210c2218342b485a5164e15fc5698b4d07ae1f4438c80c10b322d5618a869a8183169445a808d0b3e12a425589050b8223c406089cd16e12d362d288b5011a2d342cf831d063212ac17089cc969b22d4046859901c223c42e0890508e6282434c877f062d2bae18c8a09062d1ad63fd80768b1724341ba860f1242162c2c485bb0bfa)) (q (ReplayFast.packedGroup 6 0x1fd402a47ef8fde01523f0c7f100a9001e3f080068fbf1f7c00347dd8fba001a60fc64514312fc63918bf0979316b45e44a09805228224e6c02b13992d262bc8b48842f195410b4c1d8e362a1a533c64b14cd2ede1b18bb6856b024c15a42b381260aca15bc093056d0636048818c831702440c542b181260ac2073c02901cd07b601581ec8a9b02542a6454f812a153a600c25f18012ac60118ab0954f1e8c5534aaf80462aba25ac035096912c601a84b0896700d42594047805e011a06ac01f01a90b3604d82cc8597026c16542d181360b42021c02f00850116017804481df00c407740f1806203c2079c03101e512660118498859f026c16741f7806607da0fcc03303f107d601981f48937008c24d449d804612720ecc02103b1075e01081d683ab00840ea4b9d8a162e721e8c02307a11f56321864d0c9e001c0e587d5111a208a60dc5b116793066020811297a71c743de4bcf89ea1b1a3fcc4a9181d00de3fc80370802255c203899f11aa24242018405011614641eb8557179e30641b3892d0f7a0b54164890711a61c645e987790eee261c35086cb132e190c33487bf062e0c6423a816f01b2273260cc8d5121200dc20184050116155c1648407133e0f5c60c8c1b0f792f3e5e780369837242445287190e5a1ddc37b899898330f0460bc19b08912fd637a87b497cf13d43604a2f8ee614cc3bd4a1b808213624f6c4f50a811fe601b8407133e01644cd47f78f3628ba3edc3f50f79115e0208114862b183c3dd42178dfa1b04285868281db05f41c9403793da03b44ab8037130e235448488a5042e0ce41b3892d0b721f6c4cd82c90fee115c4ce83c3088a061c5f3819b032a1fe43de83f70629115e57080ed12ae00dc4c389ed042e0ce41b3892d0fb6266c16487f70b721ef41fb88d51212229422281870336065418a8acf0ff10c5616a88d5120e234c4848a1b1332192c51486970d2a115c18a84a7139a02fc0804a1b8e7e1cf404547f98eee1dcc2ad8557042201a4045823104e11fde3ed899b0592242445287190fee26741e1844517ce18f43bb47f78e321f6c4cd82c9121222943fb839b07820efc3d580690d96156c3bb47f78e321f6c4cd82c913da2424452844503361cb44cc86f70eee217c2ad823900d11bde37b86f900d11f6e01b8987042e0d9c49680ed12ae0ce44f6842703f6241c4698909114a30643ed899d07861fdc4cc86030ff11fde48388d3166e1ef40b887f70d9a1b2c5fa89968fef0b543ac87570416152403b87f7111a20f4158825304a20c0a3fcc7010f6a1e2c5de87ed84720e423edc2d50fb5085e0768957006e235448488a50fda266c1648441088e0e6c1e183c1077e06744ce8069008a0b541a0855b0f560c0c10b86cb03721a843bb8215132e1c640ed86630d2d1fb64f680ed12ae00dc4c3890711a624244528c1918360a84161875d0eb2152460b87bd07ea0fdc03b87f9111e1fb46018a1a983711041cd83c30f5a26725cfcb9f00ed306639189ec97f31e143e74beb84c60912518c4a90b5d27b601b8987133e27b41b3892d0b7203b44ab833905aa28c407089f789522f524f6c0ed12ae00dc4c383410b5a2fe415082bd05862fac16a8427121222944fb875913da305e5de899c93db1b2c46a8909114a1b7c36789971332305c0ca808b13da188c3e84c178caa110c1cd83c1060601a40dc8c1713da18943e787850a261a2a4fbc36f13ed2fe616a88d512122294220844707360674181892d008a06e40708bf90429305e32a87cd0d821e14285868a982b1a4c18b4c1384b20c0a3f5c287050a0c5a3edc7bd07ea0fdc3ed86e71822286c3f587ed111a223c3fb883f00ee0ac42a4875c9823031c1dd830498070eec3d647db8f561d5c60183bb0772152c3ed47f380aa21dc3f94c0f8c1e30362b4859a98171df43344c098d961a2a602c6cf0f55300e3ac87ab07720ac25fec177088d2a3e16a80e1067e0c6a01bc0ed12ae109c0fd890711a612dc01b833906ce24b416a8a8f133e16c4070831907ea0fdc5fe87bb006e0d9c49680ed12ae07ec21384b706722a3c5e9899e97fb185c03b87fd0fee221c44688210fca00fc0818105018e06325f3c3c314d22f960cd844497bf190c4cb4aab8f362aaa547c2d506de241c46987b7146216c4070831b06320a0c5f98bd5095a12ac5ef8163151d2f7e0828101007e02fc3f387d98fb2001a518c7190fa2182c2d880e114620c6a55bc0bf01612a0e15887db80aa1f6c41f4a318d26168242fca8307211a36445885e841709e413b8316806f03b44ab8909114a082c35182d517ce24b419f8c0505861a343c68785006e0e6c1e0830300d206e42498688806f03b44ab8be7125a0384105833f05aa1a8c60282c30d1a0c6c0ed87910f0a1e3415e8909114a110c1c98391030e053401b80690436124c0e786830dfa0912346c0ed12ae082c5f3892d067e0b543518a31006e061c346844295031e6c55b4a31896e07ec48388d317ce24b410585b101da255c19f80e105aa1a8c18d81db043606e4181839b0886061c082803f0fca22343fb831905063014164899b057a0a8421388d512122a044cf83f7032a28c2540c92d0b621f3c31a8bfc806f16c401b421788822f9410f420b932e2a043c280ed12ae085c49680e10b620d2c10582c91336302415e82a1084e) (q (ReplayFast.packedGroup 6 0x356e0658b709ab3032c2c14d5799360d546aac91b11ce183c4d38d511a1f185c16b8cb30b5227cc6874d538b62183c4d38ad51aa317a44ce4d4f8e4626026a6c1c70dc20c1c33580bf19b5352e34a877d0b3535261d687ac9a8f1a343f74d458756350e37387aa9a8309ec14282069a7f09643d54d3d892a1e7c3414d3b8dba1eaa69cc64f03be1a5a69bc4a9098134d61ed83dd139534ce2b0899e998306e46604d318ca21e0a690c4a11a4134be2b48c549a5b0a0c13c82069a5715bc694c64d0f05349e3468484945715845154d2586a62b12691c4950b1934862b5859a9a3f15842cd4d1d873a31da68dc6f30d0534663ec8d029a2f128422f4d158a961b443ab4d1384420df22e9c4e70ba5116606d87d90ad61e0c22c859a9a23078c5324a5f85ae0c141bf837d018a05ac52f4d0f87e20fcc67085610c9e1e0a686c22b0705342e0dd83069a131bec3454af585ae0e9c57a4d078fca00ec2634d0586aa32ca63ac72b18e9340e1f983f11391340637588c899ff11f42644cfd8e46266a0b3c1670152049a67dc6430cd933e652e812699ef004443e4c6798ce033a67ac0a10ada1672679c4950d0d33c6264890299df2e546408ced8376276a675c56d01521672674c81315c9339e066830894af185c52b4ce58c2e29f2671c6e913b533865cf8ce113911c4638887b499c32b9423b87d899bf20cc4e44cdd8a52166a66dc6490c8e1f62662c7bd0a56158430c87830c92191c6624cd98aca159c3ec4cd78caa1a1262ec3f318b9335606680c515ca1fbc3eb87e903be00f41024cd3930a0f644b14cd18fd200f2667c08f01260822666c4810afe1df450f4ccb84f60a141014cc9912222d455588da998f22540468aab121d33163ef87dd10321ad409382810705330e2c08587192a120c57249f38ace27ca23bc56508ee15fa660c4710d1519be240866e9073049c41c822a997f22a437d870511561c744564cbd935a1c744d54cbb92fe1c744c04cb98c8a32de0e3866a996b197411b86c299670b5c1d38cb1819a0c12657c177088932b6009800f006532ae35c85030d7932a632a86ff0d15329e01c84c89927071c3218b650e6e324a652c1c71729328e0e3866e99431c8c4dc4a5f8502297a64fc7010f69327632687338c9e272a329c6150c26323c32987d90e662722637c5630afe17342e587bf0f760484280852518dd1cce1f887330f79326e1aa8c8185ae320264cc3070afb1df42be866c992f127c53b4c958aca159c3eb4ab58f3a2ad2649c66d139214244f34c918dde01544414c8f8ca215bc3c14c8d85ae192c3c185710ade322434b87310d6a1f741138c8b837606aa644c1e103be272a643c4710d121a0c13681d4990b1c143b84c83855e10aa640c3a518ff070c1814c7d89ce2afc5724c7b8ac228a2111c22306f931e62b48a2898ef0abc1a6842a98eb0a943ae4c73874e31c61f98c6f87e227a2636c5690f0531ae322878298d31b2c5b24c67900e1fba55ac6070c0a1c0455a4c65921a004c007801110d1318e16b8c5698c3121c003886098bf0b5c3c14c5d87e22e6262dc4830afd31662b482d718a9315e2b08c558c861e0a629c35106aa24fa628c355068224ea470c39d11c1313e11986c4989b0f641d1842a989709045e84c4992ba1b544ad4c4786be00e41044c45852e0a6c0db4c4384821bdc3614c418dee1b0261fc0890a6e1b2446c8242987b14ec25a4b218c962c8261dc3df07de254a61acc35187326dc36a89b0986f1c6c35b4c35936e30c44d84c338c861b543344c318c8a19a2615cc2b13661b544d64bb380422eca617c18101dd30b60c080f2808f025c0234c2b8d9e1b7c4d54c298012002c1784c2791ca256a612c92f01c22562611c1590b1930861d487aa98030b341348b5984ba1b0a52dc64303c6165e3c186990b2e0c6a476c6c111b21c5a474c68b11ab06bc46a48e5838e288a470c2d7069a2d6246ec4f708dd236636082630d91235612f81d491a30b741ec834313f923364e28655092e13e436048c9838a2872462c5a7169d006e456801a9183229446248bd9142230245cc89d117922be45788b8916f22c445b488f9156223a446c8a31119222e44c888a910f22a4443487d913621f243bc89f10ed21a64538868912f100452d408b912e022a432c89710c9216644a8858805f0074017402591220092449c0211801011e00e8046808700740214045803a011201ec08f007900ee047803a807f023c01f403d804e00f201dc027007500fe013803e8117224c04540138026022a008c0110115003e007808a8037239400d48c591aa006a460c8cd003522f6462801a917323a400d48b791da006a447c8e100352236468801a911722f400d488791ba006a43ec8c1003521de464801a90d3236400d48659172006a42cc8b700350206040801a80ff01fc00d4035806a006a019c033003500be017801a804b009400d40838106006a018c0310035015642c8054800f2164003485790b2215a422c859108920c642c883080ef21dc03b484d90ee21a23f8c8870fe11f8644387e08fbf221c3ef47dd91161f72413c88b104d203e445880e900f222c40347e991161fa241ac88f10f920ce4478864904b223c41a480b911e2092402c88f10091ffe446884c8ffb223441947f5911a202a03bc7ff00ed1fc63fe807680ab) (ReplayFast.packedGroup 6 0x23fc46589290b8225dc2b084a919ca31742cf48a786aa0b5c1cd8305018a341418181bb19360fc41f983c90bda015c5de8891112a229c637861319c1278e04a808f19e1194e1ef85fd0c0217b402b88a5147625e21e5c3df07de0f5c1e58d9106aa326c57a845909bf2d044ce44599236239c2d285bb132200e425484c7098a147c6b943cb87be0fbc1eb83cb08b2194c3cd8b4109bd194e1f783df0b4a326c68282d707ae18ec2f6860300ae27cc4f1897b114223fc465856318de327c3c1865312fd278e2f68057088a0b1c5de889d114e36042b18b5711310f2e1ef83cb1142240455d897887970f5c2fe863b0bda015c4528445058e2ef21b8c8f507960f7c1f783d705ae0dbc1aa837107362b144f18961130624dc0ce8363088e099c559c15b07a5278e1aa839b194a0f7c559879b13c52ace3fd897d1152359a4f1c7fb05ae0d541cd8ac507be0fbc1b787050c0217b40ad89e312f60f342b1826104d628a43c1897f0c8232a436386c30a7228e62318ab293c728ec00e801f113a22640ce836302290dc61aa83df07de0f5c16b8371194a2b146c884df0f3628e226fc97d12b63604498437187be0fbc1eb8371168236421b8c3ef07be11641eb87fb06e21e6c4be88a912b617b45de89a1058e158c220836316ae24c222cc35505ae0e960e383070afa31521b8c7fb06e20e941d383df08b228e44be88db1152243c4f18aad1342158c30984de88b30dc41ef83d70bda2aac4d0870508b12aae2b185cc88b325ec4538b6087970f7c1aa83cb08b2267448488a512f2180c5558ca51502265a555c99d11a6241c1aa83df07de0f5c16b839b074e0e946c58aab132e071c18380bf0bda35d44ca4aab87be25e4452890911a6241c1f98d6d155626644ca8613191911662fe84589aeb184c6818c7119b619ac284866c88b317a430789a687970f7c47a83cb112a023448d8907157a23fa1e5c35507be0f5c47a8d75194a11644ce8909114a25e44cb870507962d865de82c7088a18f45b0445987be0fbc1eb836f1b0a17f44b0898308b224dc0ce8363088e099c2ff83d288b30d5447382d706061eec0dd85e908b2269a6c2c3df07de0f5c6c68d850bfa36464b089831b0224da6c2c35505ae0c0c3dd81bb08b236126c7c2c70eed11662d885690b3a166c22c85291a05363647385fd11a5362e49689571b0225e26c4c19d088535d61b88d750ad217326bacd851aea26726c2c5fd0bd2269a6c1c37d034209341154d7d849a072a6b4c1a30395357e36f875e91eb2b7c47a4d558b52347a6a9c5691a9b16b456c4d0f854e10aa4f1c8a9198e26aa486c1c7166923d6486894b11ea24fc1ef8a3691eb24344a6894b11ea278a664c86d0a9923d645f889b11ea23cc4a682d70c32185c3078945155617cc4a389430ac216a43c18c73139227cc66d49e393c6252a663c6031991278e44d88f505ae331c4a1856118aa251c6b489e299a311c405e8582998f226c47a8ab513c72cdc4a4490d9aa6278c6af8d55121a2d7a662c09501261d72639c3f114831cac3de470f8e1e2902486c3551936185c3078cc71b0e3314668890d0e3a1ef468a8c730be635345738d8298e70d544d088d718e63292662c3551b0e183c64d82d7112222a445381c7194a17cc18383a7114a343c0628cc4921b0d546638d870c1e24346688d7d1b09361e66781c7121d36162d6861706aa326c39187bd1a9a35fc6c1c8db1a1d35361aa87bd07ae27544cb8957194a35341cd892d1b0306741b184429aff071c6664d7d8be62ad44d14cd18c1e0d5416b88cf120626244c585f3038e261c18380cb19a1331e2f6860f121a35dc38e87bd0cbe331c30b8c9b1312235c68a8c711a0a17f44ca490d8bda24326bbcd6d134622ac5554d7188fa13026b6c79b1ad2358e32a86fb0042008c34547fb80f21fea6b0c5fd1149357e4dc8d6d131e16b46b08ad893c7278c6a9c3551aa626e46af898293c7358c4f18d709aa3192c59249e393c63542664cd67193d137e63884df0ba1278e1aa82d7096e183c6bb85610b521e0c66481c71ad6191c3248ccf13c635ee01680290b3d33262d4860f15aa331c6688cc911ad33461aa8c9b1a1e2f4c6684cc7998e242a668c60f0c2e18641aa8c9b1a1e1ef43958cd09af31f9401e4d778bfa35d62f689949ae714146384d719ada26e26b7c209040a09dc15a4d6d8c1e17b44d24d6396be358a673c2d7074e339a4f1c2d7190232cc18389e315c935ae24186e1194535a63fb83cb87962a026a6c35315ea0b5c64081c7199e0c1c06588d31a0635346384d6393721efc456891907ae0fbc4af8d63126a06741b184431acf0f245de4d65832a11126b1c2d70b621eec6b0859b0d1e1e0a6b0c5610ad2266c2f989a49aa70d546ae8d611902354c6ab860f0bda25ea6b0c35505ae238c48b898107be0e746408aef060a0dfc1be8a610f7a06ec0b580a302860a0403b87f113921f6441d88190456323c0934d5d96be35726afc3df1aad357654489809aab34341aa8c811372355451b4d0d96be26e2668c6b519a234326a9c3df119623fc3078d0f1aa625ea6abc39d1905354e2f989789aa3355c53087bd0e3a1cac6a9891b11ce12dc30c860f0d6a269c3f4803d1aa234364e4882514ba326c1aa82d70ac232cc2d48a5f0f062c9c16b8301018a081409381a91a19)))) (q (q (ReplayFast.packedGroup 6 0x2c0bb876b11420c8c19c82d30f16007401083e515ee0c5c44781e311360864150842b07360ecc5fa88ae81fb061c06b801f003a169407e810d11310c8e19c82d303b60c8c44e8bb387ca0c5a190c76b114200340058009064222c438c807b10ee0b9c54b889c8c6b0b4c1f283190b321f02190c71902ee0ce43c882d3112a22443a187410e76022c455864b02ba1a5c34a86350f9e0f5c190889d17e607ac18c80e31b3d18d6006800b001218d23b5c00d001600243c882d30ed622c45d987430e821cec04588ab0c96104431a87ce97671e445d987cc9bbf19843d44dd38cca160a3b5c76b0f2e1e2c59fc023003e16942c685a911491dae006800b00120b4c3b588a51bba22a459f88af0f521584330c7830cc215fa59fc00d001600240bb83390ed62294169878b1ba61ed41cd8da506c62cfa6eec78b0f2a008c006800b0012376e0108dd98d16375e36587051b971ea4457476b801a002c0048dcb0ed537363228c6c9b971e2c006800b00121e5401180210f521b2c34588a90daa223c6e58dcd1ba31d8c3dd4dcd8f2a1c643dc86c109ba003400580090bd221a42b485ca9b97003400580090f7e1d8e2f4860f10d105de006800b00121e5c3c58795004600840bb88c1174a1d8c4588ce3117a372c45787a90f5a2b7c365839b10ee1a2c45486d5111e37341eb838b17072e0c3de4dcd8c76110a6e5c00b001a00240bb8dc98bfa2302671c00d001600245fecacb0ed717f445747638f22372c6e48dd10f161e5c004800d001605dc4608ba50f221d0431687ca8c6b18a4636886882ef1e4431a876b116205dc5d987cd0f9e1d0c3a0876317fa022a5d9c407081a30a20bbc6350ed622c40bb878b0f6a36942068dca82ef05dc3ca80230f16008434588a90ed622c431a800b0012003402f805d115e2ecc1aa8341113622e416482e7081a0f4c2204bb385a62254448801d00420c0c18281c70382072406280cd11360b246e186a5042a228c0ed84810c861a6433484a319c505de3b588b10c6a002c004800d0f221e2c1cd87b5115e0ea443b840717521f343e784430e8205dc0454b85833a111a3b5c00d0016002431a879500be0074010876b06aa0d0444d88b90592370c35282e7042a1a8445181db03e222a4240864316421a5c1218669170a223a3b5c00b0012003431a879500be00740108bb30ed61a8416486a51152085445181db0902190c59086970cd2223c38c86cb0d860a4c12182e703f11dae0058009001a0b4c3c587950046008443e876b07360c0c0e388a90d161b2c666c70515531eac457476b801600240068635176621f43b582d30892061c666888b019616dc5548307111a071c34f88a8999b18d40058009001a2ecc43e8dd50ed70b4c3c587951122008c01082a10ed61a2c45481c7060e082406580c50afa1e0c66d87e7007a16cc6664bb380160024006863505a61e2c3ca801f003a2ecc4548dc310fa071c18183070736032c44c819d0886042c6e6832701e537560ce84489b8700740108dc28c6b003400580090f16228431a839b076622bc3da8dd38dea1c1445588a90c8a0b4c5714dd181162ea420e8c289b9f188c5064dcd803e00740c9817f0215372e3c887cd0f9e1d0c3a086250115372620d841f185118d60058009001a22841a882d30c6a2cfe562888a8c6b22846e488b106a22cfc450879105a6007c00e86350216035c5a3860b0f9e0f5c1938319113918d63c88187085a0f5c31a87ce967f00243c8801f003a0454088817501ae03cc1938b3f0f9d3726006800b00120d441698ac51132372445c82e7113e16a4140c3df06a20b4c44a8891060a0c0c659837d06fe1ef43df8a61085603140d08251050205ac6704dc985a6007c00e83e5063210b406b8dc7830e042a6e2c1870859370e164821e9b831bcc3454dbf8e861d040454dbd81c20d2c18c4dbb8c8e19243eb4db980be0074010821b043e0a341674db7855e080a6dacd67003536ce3e788b09b63183c4584daf8dbe006a6d6c0cd1b57120c23d89da9b531b2c36f8da78d1622a26d2c00b00120f0c1784da38dd60ed43d84b2b83922caa37ec6ff0dfa01a26d0c1e30c9a0c6c07187dc88cf119c29784b49b3f12ac25689ca95331ed4342815b153135662d58d589b3b157426c4d9b88c212d26ccc39304c20e626cbc27d034a08a26cac2af0eb9364e18c8c6f07c62e7a6c8c66b18fb1dfc18146b3882e0e42309c78b17d911763c185cd0ba2117435986130a0631f26c6c7890bce056c286806893b307044ec4d8b8772361637587aa9aeb192416c87829acf190c3918d670d2935ce0168d749acf1c8c3dd85271ae600b43de8d6702e2190c36f8cc50eae2e7c43686690a4e14142a64d7593ce32926b9c7230c861b7c3ab84b90cd1359e1418bcc9a331e0c18c83170c9a0364682c0dd139933c61d48304994b149c646c171139131be18c82830635317605f82db06092d86351804109ad279632589e4914f004400980308ca7067408a44a18c2629f222cc35519490f2e3078d5286e32b7c1ef83ef11ea0b5c1b885a507960e6c32988e7123625844c1835506060c140dd80bd08b2267456280c5126e17040ce8363008e2644085856101ae2d142cf86170942346222ccc9b06aa16f449b8af508b1194e1aa82d7073616941828653018a032c1ef83ef114e) (ReplayFast.packedGroup 6 0x228c254859f0d36035c0f186350215208e1a082d5112a224400f801d16ae27cc44c810d01ae31bc6cf859e8ed71e14316c4110c4a1f3a27dc4a911450f3644e8719064e05743be88950ada15ac34a8697095a2732193c89d0ed602243a182970e8e0f3441183270f3e15844524327801a018427d83270abe003400580090ac223043168ba4879b22743b587430e8e22ac33288a9001a002400583cd00351dae44e805f0016022c3a0853f0a721d14122876b064e208e33288aa901b0f0c1c8432781fa017c02e802300c200240108327027a101c3e783910f1a1e141e187130d151dae04587451156003400580090e82006c45483cd113a199616a8a28879b003400580090ac215a446088690be6378a193c55f001a002c00485e70ad221a2140c2910599088e06b8b4682ef0d5c56240fd9bca22942d48009001a002c07e88b91bca22946f085ed10d2158c2bf876b11320b4c00f801d0f0605dc06b8223117a0d8c0ce810a8447114c004800d001622e4173889f1bc237a416988951122017c02e8427073a2bbc1e681a30cca1f64454880d0fee039c455816d02de088a0bbcde5114a0024006800b1bc217b4434856301fa22e42bf82e7113e0b4c3c184530ed622646148de902ee006c448832711420e7457782810346199445887d71bce208c1eb8d571afa0df2193c009001a002c6f085ed10d237944528791003e00741b1819d021604545a383270c5a183c6d94c299bca22942b1800d0016002400f801d06720d4445e819d0216035c1938b471bce36c23b5cde5114a37843b580cb001a002c00485ed165e21a207ecde101fa16a46b0463586ce226a07ec00b001a002407e88bd1bc20b4c1a08da50632038444c863501ae3794452857f1852369e446801f003a06742e0810c9853003400580091bc205dc00d878b0f2a008c010848111521a2c37d8c1d11552c262d48b2681fb0b4c1a08da5063237944528b091bea0ec421680fd1bfd0526218814908552c26169800d001600240bb801b0682380c7028c291b4a0c640728de5114a37843c58795112a224401180211b4e1d5c70389c9161222a434586fb0e3622aa584cda71bd2224466d8b089b4f0034005800902ee006c3c587950046008436586e11b4d37d6169800d001600240bb801b0682380c7028c291b4a0c640728df5061a37843c8878b112a22445728b9f1c0e1d5c3658e0911621f3c3da838505e138266148e071b4a1ef2703c00d001600240bb801b0f221c6439487cb1161381615387eb0eb9380e1a082d31b4a0c5c0f582d30682369418c80e51bca22946fa8de1112a22442d486351bfe38045728b9f0a3a2eea700c5051671151644c88951122007c00e81870316043440d881d0b822e7c4f38545114537fe6fe842d028e2c9a6fec14b164d37ee1d8842c9beb3694006800b00120d040bb801b055a0ebc2154df3819a16026d2cda5116230a43c883d70f9d36961eb800d001600241fa83e507ee22f46d28de511813696006800b00120d046f0817700361e2c3ca88951122008c0108da50e5227245cf8df3115232fc3454df3801a002c0048de902ee006c1698895112237cc66d86e30dc21e0c5728cd9019a07041834da59bc20c346d2878b0f6a003400580091bc20c340bb801b0d961d641508df50bda0674434888b1bf3158c5ab4df39bd20b4c4488cdb0f0619ac0e08cd89853182c61488b10f7e003400580091bc2182c0bb801b185222c459b888f1be61bec45486cb1bd20b4c44a889107ea0fdc6fc872913921ad466d87830cd619a422881c10fb937e66148a3f116137ce006800b0012182c0bb801b185222c459b888f061a37843c587950f6a36946f988a10d820f9438c87c098530d04006800b001205dc00d878b0f2a017c011802118521b2c34588a90d9a223c6fc8df30d821b1c3a38389048537ce00680611be537e66f0878b0f6937ce29b85d709f130a66f98183061a30a420c8df78c46022a6f9c00d001600240bb801b0f220b4c3e687190eb2082c6f94df59bc236942224df38e32182c006800b001237a444a88911bca187c45288690ac616a42ce859b01ca2fcc6cf4de1801200340058de09be30fdc4e44a558c2e29526f7c791080e187c3e74ded8d86223a6f5ca2911551dae006800b00121e5c3c58023003e16942db876a8ca7007c00e86529bd3379445285a91bca27cc4524de78f221f3c305859c9bcb003400580090bfa37866f088ae9bc72dbc45749f5876627d26f0c7a9001a002c004817700361e2c3ca8da9804600846d44ddd83920ebc1814dd987ea1fac3de48e1912a1c643de87bb07ea35cc53a476b8b1a2302190c23f0d85084e56588ae82ef377445483210f2205dc45887cd0f96060c1698795001a002c03080090c3e188c1094635801a002c00485690ac221a4191c5f31181084e045886909f20a542b486c918d622aa0bbc00d001600243c58795004600840bb8dd9115105de0bb83390ed62284169832311c222741f28317113a0c843b588a102ee0ce41b48ce304261a9445288a30b66120432186690d961ddc2a184c10d2618d2470c33905a60b9c44f8ce3073a2384452889b158a0d9444c432382ee1dac450800d0016002419c82d3112a2244321832311720b9c44f8ce3073a0f7c03d88a50f7e29843c18cb30ac6297a191c00d0012)) (q (ReplayFast.packedGroup 6 0x1b3c36f8da9111e19544544c7f875e31fa5c0c3e103d60c5a5bcc3af06062276128842a908f0314058481f85aa2de2252c39b1701117616a833b1619108e11f8398837f0a4c3614175847e10641cc40ad88ba229444e884711320b5405688a1067605d42e088a315fe0da40df83e1041610c40c5881d103e1fa4211436985aa0cec1f180e5063106fe056845d114a16a4423889902ea17044518561112a224400f801d037e1f9c4e484a50b36167c28e80d7098e00ec0fd83690c76042a645c1c319d906fe05688a1113a0cec16a845d114a16a4423889902ea170457f88a30ac2225444884230fca1fa45cf84a50b36167c28e80e3098211f423987ef0fb20ebc0df830295ff0ec465844238b52225421183af13ce11f459c44238b520c1418180c5112a224457f87d9037606fc01d842295ff11cc59c47b18c2e12942cd442393ce380467f4175815a211c44c817506d207ec22e88a50b52158444e884711320b5405688a106762254448801f003a00243d88423021a035c0798c8b18de0c6c2cf815d07360c1418180c5033e367a211c0ad11422274006800b0012061c578842310ed2bc619d83d915e1108e42388990326061c22e88a50ac2227405688a1067603f402f805d00160024211839b085a0f5c1f288b10bda04fc1cc8aff0fa20a5c045874504892bfe011801d0c1618dc2cd849f09a613ea211c8471132064c0c3845d114a227416a80ad11420cec07e805d0012338c2168319062e37fc21883af01c603941058d61197e02b407e805d0012108c14a8aff072d358607e88951122017400485ed027e0e4c20c808b0a3207a46704ce381fa017400483d7197f0e4c57fc5ed027d1ec605688a1113a0cec22e88a50b521584423889905aa2254448805f00ba007c00e800d0016002445783d507660c1418180cd018a322c0868187085a10cc57f83e107c61f5451689c9173e279c41e82b30dca1ec2645c89d05aa02b4450833b01fa0034005800901ae03cc0bc831902fe0f645c0c39310ed2df616a8c5696cf338c4504ab79ac2084a0bac01f003a0024088811502ea03ca423c45d168222922dac3e5146d1176006800b001202b45fe88a088a30a5c1cc40f18b6a2e02056c89d01e222c45be800d00160024056887d08a222a422e88af108e1e7c452878706820b5444a8891004600846948acf0d0e078c18d831716420fd44478ab70e321cd439186c3139222b4110869f114616cc5b3864f0c9a27cc3ec4b6791221e0c6458cd8956f1eec4f0c5990d35216e28f854c908f008c006800b001200840f18b21111e1954567868a88bb0b54006800b001221f4228845d11521e6c1e18b67078622a43cd80fd0fee1ed44558cbf0d721ef411089e088bb22a43cd8023004219043be868b0df637aa228c36f001a002c0048451115e0f0c22e8847038e0d0416a8427060e0c0c0a583bd04b62d92425c85b0fca00f4065848488bb0024005800d115e071c1a082d511220c1c181845d196e192432387d7018a358222ec14b0012002c00688af084e225444886cb04b60ef442587f30a1219b432486470f6a1f5c3ce80c5114911460e3834105aa0dbc21388951b160c1c18183bb0cc2279c57287ef107e204c3468d2908ba032c05f8125156e1df465b866d0dbe11442428c4704160ad2694c3f7063205bc3df46618dd21ea222ec341038e0b5418183bb060e0dbc409845d0afb028c092445d8682362c16a8303077622543d486e90fde201c183845d0afa16a4330445d912a003400580091182033c053845d0bd221a255bc2d511221e0c6ba86470fae036455b48e18772350a261c3670ca502b66d28b7d06de03c4458889d003a003400580090042130c16480ad111a1a9410c8a11053607e2261c2d5112a2244011800d00160024010801b16de22a426188a30f5a2b0c3d483bb0772223c36586e50caa2b943f7868b0f3e229439185b317e627cc64a8d290fb9130e006800b0012006c5b788a9004600843518acf0d0d02b605688a9159e36ca056c1fb06820b5444a87ad0f52362c1dd86cb0dd21b5457287ef13ce1fa447087770a86190c3c18dbd060e070433380ad0982130c2dc803a815b225444884a709461f5c056831918de37c26dec6430ffa0b5444880a7060219b423a87d703d206ac18b827f045936ce01180210d421a1a6d2c00d001600244578da511160024005800d1b4e22ba6d8c3bd0fc221226d3c00d001600242f688690bfa37e44524da586ce2df41e1801f003a00240ce8443021610140794b7d913a03c444f8635116200340058009115e0034005800916fa35f63078b3f8bda21a23b5c3ef05ba36f231acadf113d03c631a876b01e22cfc6abc7850f9930b622784e498530ea44f84ba595c20e4a59fc009113a03c431a87cd0f1e30b459f860b001a002c004861f10d215a459e8ad91b4e2262411c56918351dae20784111bed18d6078889d003e0074005800900420b543e883d7081e1044079834103f20c5c18c81e301c2226c44c8367042a10e408543cd8f1e1f2a193c1390bce1afc1cc40f1913a0c9c1e6876b001a002c00484110e3218943e7878f167e03c44608ba50b7a16ec4458a31114503c644e834117e6065416a815d112a2244006800b0012208c31a888b01e20384065818518de167c08b80b11b3d18d600f801d0b82) (q (ReplayFast.packedGroup 6 0xf5c006800b001202bc3cd88af0212006c15186bd11420d441d98325190621f2192c05f0a8a02b400e80211b720c9410c4545851e0b3a151c3d7001a002c00480af0f3622bc05682a30c6a22f2151c00d00160024057879b115e042400d8351076610ac157889b0d46228c006800b001202bc3cf88a50b66042400d879b115e0ecc1a8842b055e226c2168187015a007c00e85610952167c06b82a311320d9408542a3815e1e7c45285b315a90426057879f114a003400580090f3622bc3c280ad01fa2254011802117da15842d4810911420ecc55486871b661a7c43e88a309522b642cf816f01ae302419b833307ae0db4215842d1bfe03d415482a30a8a062c260881d08fa279a604c00d0012002c3c381db03ea0a6c34c82930c9637b2084c1090d7b00340058009015e1e6c45780ad0c6b100431a4109801a002400580af1b5221f43cf88a50b522fb42b08785015a03f435e88a30952167c06b8331066e0d8c0ed81f5051a222c34c81090efe349235ec0af001a002c004879b115e017c011801d0042157434f84d50d0e12d436586f301121af25f6c00d001600241a88355117a36a444d4b25911621a40658b2e963b105c3e94aa98012002c00680af0f3622bc36589d08d7b0914290c7ab09ff0024005800d015e1e6c45780fd07360ea41c8887689f7107420f808a897b0a6c0fa41ff86c6067421f41fd82f203ba084c39b015a03f4006800b00123604222888b030e00e408381050602035c10281db066d02be006800b001213fc43e8355015a03f4011801d004207f445080af00360abc25e86cb0d161a1c320878d0caa1ab4455871b0eba1a5434b8543093e076c26981ff065e0cdc084836c897b0034005800909fe21f40fe88a1015e006c15784bd0eb21c6c4478d63155112f60fe88a1001a002c00484ff10fa02bc00d82af076622bc6b18520815f07f4450800d001600240118021015e1a2c3658705097902be006800b001213fc43e83550c8207f445080ad112a224435e88b109f60f5c20b841d083e227c045839d15de0b5c1bf851906fa10b421581bb0f0602bc0af82750ad6272a35ec655115619040fe88a1001a002c00484ff10fa2254448872d0f7a1eec5928b2107d2164c29384ab1912178616d878289f71e3405680fd00161f343e78dbf0e8606040fa8336897b274445741ff815a0f5c3de88b1082e227c1ce8b1d15dd07f6011802103fa22b40ff84bd0c821a542f086870d3e13ea2f0c00d001600246eb44bd801a002c00481fd115a008c6ed41ff83fa22b4056871903fe32fc455872d11620aae3d186bc83ff1c64056878d0caa22ac3968d0883fb37046b0800d00160024011802103fa1a54320864b0d16223c3658d631b9507f60ff81fd093e1694011801d001a002c0048543097a134c44641ff9b8235840568c09081a00246e080fd03fe190434b81db065e0cdc1b18c2f154d07fe0ff8c09001a002c00484ff10fa34e4056840d1b8203f401180210d161b2c3ac82a5184222bc6b188ab0f32192c65841ff98120034005800909fe21f41aa8d39015a10346e080fd00ba21dc5f6875905420aac15281ff0f3232c4325888f1ac622bc3d5839b088a0e4c3e781950bc204fa658c55f015a03f444a889100121a5434b878303b60b6c197833706c603bc0ae8d9e83ff34e405680fd1122003400580090c82195434a86971156076c0ff86b90d6e0cbc19b8d9708aa0d8c06b88370fba222c05f810297db003400580090d9632c45f688ae83fb0034005800909fe21f41aa802300421d5c3ae86cb19621a2c45786410d2e1ed40fe8dbd87360f0c5ca889e981313fc3a98427015a0c3444a889100460084458872311ea28dc3dd8171181236f41fc875710aa1b2c03b868b0a4e190434a4c09801a002c00484ff10fa008c0108283054a1a5c3ac8641181137063a9800b0012003421384ff10fa02b401180210f1a1e8c34588b10d961c8c3ab88f50e4636f415287589b7b02b4186889511221ef428f85c78f7605c454844ff815a008c006800b0012008427f88bd06c236a400d85c70d46228c60e888f0caa358c3458acf115d218e45288a3003e00742e1856109520674431859e9b5302b41b086a11b85358605687190e46342645886bd881a1f322e3c023003a00843438689043e1b2c32a82a10a4322ac38d875889ff0d440068009001613fc1cd83b3075e0ec41ce88af1ac622ac32585c700361c6c29086968b8f1c146d94521801a002400588ab0c9621dc05688951122017434a8d611a1200140d381a50d7232ac35e87830d962b942908db3157e2e7c00d84e502ba17142e3813f16be29bc4584d0983f602b41868d091b4b20ac0f64d61815a03f402f800b04e60a0c12287bd0d6622c2684c895104a279c6cb8caa89ff0034004800b03f6197c056830d1122008c01084ff0d961a2c3438db30c821954351801b1156228c369871b0d2a1a5c2518cff199a07b4415880b0fb2072c16d8302999b0a0c6664cff834e067c1814ccd84ee10aa27fc00d0012002c0fd80ad061a225400e8021199a006c3d588af1ac622ac38d864b0eae1d6435b86b90d2e0a8415382ad034a076c0f68215105a13fc1b288370fde222c57a8d9699db19546844ccd801a002c0048ccd1b65338e17085670f0532fe01180211b8132c6006800b0012) (ReplayFast.packedGroup 6 0x13fc06b8bff167d017e02e88a9038e2d943658dbd0f690086057800d0012002c056802300ba22a43d188b10f1a007c6b388ad003a21f45b281090d96035c045832c803b0174454801d0042017c16488a310c60852084c0ad00461e8c458805d1152339410981fb16ca042435586cb00ba22a40e38d67115a190c34b82030e320a8464b4109804602b402e88a9042623943d188b1003e109c18688951122078408486930b8e1ef2084c0ad0f4622c444a88910b3e16842b58328815f0034004800b015a008c02e88a90f4622c43c6801f042622544488ba510fa071c5b28cfb0d96022c19680d717fe21a405785ed115e042445184a9179210bc2cf8617065318642b68c8882131b2c056805d11521e8c4588d67190622b2057c05d1152071c321800d001600245e68697040613ec456871905422844446408b8016076c0df8b211155008e00f80ad01fa02bc458840d065e008c030c4bd0f99008e02e88a9001a002400580fd003e02b405788b1081a042402f801b0c860cbc0ed833106521e9c538849f00461a5a02fc6a51b85008e38c805d015a07c402f8023003a0034005806100121d4c195871b0e2e230444787d30302022c29884d30b7e30ba057c05d11520ca4084801f001a002c00480af174a1a946da40af801a002c00480af10f9325e2ae8776837f06fc0fa40af8212007c057801f0426017445480ad01fa00340058009192e21dc2008a4f065e076c0e38203054203bc0ca8446992f0ca402e88a904262392194c00d0016002419488ae974b0174454801d001a002c00480210436370c0ed8bcd003529ce51b801a86530ca400680090016369c4454329821202bc00f41098652007c0848329114a017445488a30902003400580090ac2160c065888a837f0a6c0df4329803e0ca4329c5bd0ca50ca6006800b0012007c05680fd14e6325c06b80ef185e0ca40bc8cb1112e2e944574cb1803e02b444f8a95154e22c254ac00d0016002454a8bff8ad22ffa64bc00d0016002400f80ad01fa293c198889f07ae10344588a53152b21a42f98adf115d29ce05680fd00120cbc199840b01dd218e0ed8a7289f729c425d8204885f11d4323866c864b224416d82cf85b21f5a00fc00d00160024450801f064a006c6dc887d09f610bc16788a2885f2284006800b0012007c192801b1b7221f427d8b67114a218c4588561152a0034005800900360abc02e88a90046007426a85430ebe365436586cd0e32223c298842f0f9914c6056805f00160224298852d0fa61b1420b824290c72284006800b0012007c192801b1b7221f44318023003a13542a187231b29218e006800b00120c9400d805d192e22a227dc05d115202b4011801d001a002c00487a311621c8c53b84a91b2a127c446854309a910be27d80ac859f007c5b388a511420174454801d00421204167889b0436087c1508643143e161c0658301113210bc4314a95893e017445480ad01fa167c53880d715290c960058009001a007c5b388a5004600746588cbf111a136c2e08324997f01744548b67114a007c00e8021059e12a444d8a7103b6086a658c05d1152150c2ae88a3090234da641c023003a00342ae84d50ee214f425a4bff8c1e167258cc51f0a9d007e109805d11522d9c45288a11122007c4568bff11361a9445184810c8619a450f82590382161c06280cb019a2c64283847709921f5c604c7e500752c6644a889113ce2b943f387d700762c625ffc05d1152225444881c7059e2d9467d848308f6151416d82d90fae1f74425830b075e0ec43f7484b80ba22a423d8483038e225444880cb1096335412a82088a8b017445481c7112a22441838c7f01963352167c05d1afe22a200fc05d0ea61aa43a98213001a00245b388a500ba02b407e805f0046007401086a7003e13fc195832f042a1e8c15082cf116202240428723096a03bc3ae85430b82134a195c05d1152190c05681db06561a5c5e6871911621f4c3058222803f1d4c02e88a9114202b402f801f003a00841eb8545042a076c1948bcd1162105c44f82d7073a2b142168899030e2ffa5f6c4170f992c963a287ca8987190c34b42a387d227a2109c2a300120034005821311820d5444d8357113216f42614863815a03f419880d70ac2205225ec00b097918d639e86c089ff017445480ad01fa0cb419881db0f462f34458442f815a007c00e83d70652371c21744a58ac2167a109c21305470d4445042138af60ce4006800b001204241ab888a8213194c2e08862815f1704329405d815e1e7c45285a9054600340058009015e1e6c45780fd00ba084c0438109027e2b7c25287ac821302bc006800b00121e6c45787a90016002400680af0f3622bc3c381090036084c04484ff0f5a0eec27a88e10c6a076c3cf88a5112a224436586e50d821fbc4f987190d2e193456ac64f0fb9148629f86c089ff0a8c006800b001202bc3cd88af0212006c02f88ab048a1b3c2904213801600340048213117a18d415180af0f3622bc3cf88a50f0a02b407e8adf0f5a21dc1cd84ff07260a4c0458bb702722c92554c7450c4e1f4a109c0af0f3600340058009042518d6151800d00160024057879b115e1e1405680fd066e0cbc31a80ef06c62b2c45046bd82c605943df4635801a002c00480af0f3e22942d480ad01d60c9656a888a8547))))) (q (q (q (ReplayFast.packedGroup 6 0xd441da87ab04aa10ca4ecc47d0afd245602b892107d21efc02b8619124124461a3831c8a930a9c4ec43758dce0ab43ac40978b522ce202bcb4301ea2e6c48e88b50132025c04687fb0b4a17042b0890506ea24641bc8471090211cc4888581017a12a456c859f0c16035c0b780a1160e042c47c80570e321a6c5f981e3139a1f5c2a48d0680af182c02b87cb0f0a2b3c341868b04221ab23d7c5cb0f52137436586c086eb2d0c3fd85c1120a16945cd891d06ea026c04e87770d9615845d889110de62454514858105f61eba1bacb430ff617041ba4d479bbe121a583c7a30f9e103420b8b069a870f5c54e4d3783620e62692c77f095628ea3edc72b0fb5342e3f188790c3516ae2d580cb020d34261da8d4299e3037c30c859c90b701544f388731392216c520875c99bb14ac66e4cd587ce29b2663c3a30f55330e28e852b0ead32fe16a831695d32ba421548f18e9e1b0a432c64b0d7111a62408b38841b11a425a407d84aa10aa03cca1d015e19a202dc337041a0cc202bc0571736247202bc8f10cb2195c432807900ae016c03e865516922b7c47e48f1996224242b0891100b62e342bf8481120a325c04e809700fa2b5c48a865b096a134c2e08b5711e132c62f48056995b04ec1cb4b8d80ae16a45c64c9f85ae33c264bc465093532361d98304894b16a42524c8385b2342a625c115022602cc0794b7186aa2dc2621c1c7188528ce39b8a330d35310e336877f060d310626c8d9b09b530be03b882f03d92ffe360853d08dd2ff61d1895097a30b243b94bbf8d9a1ada5dec2410d8d2e9617682ef11712d9e20c823f0e8e1f4c3c686c2948309e452043ad8f521eb437283ad15c92cfe3c883930732056c1308068957b15e42bb88b89577145c0ad8068829b053409f4ab785c61e0a55ac603113622441e287b4955b0ea41dc83f90ffe2b9254cc4110f9d2a5647c8011001e004c45c4a818cae196445c4a7f8f7a298435e827b139129a64c18973175a258251dcce305be1f7250bc05511061bb2445c8f10022004c007888a94230b5419d831688cf136c23384d693df133c55849d9855a27a2004c0091b19229e00488a68e1f002438746fd80121bf2472c009193d22c60048ab4915b002454c471180121c42455c009195922a60048c42914b0024625408180120202451c009188101fe004807e8063002401840838012020a019c009006500d60048034914300245df489f801229fa44dc009177922660048bd08def002437b489580122aea38ac0090e2922460048a6890c7002455e484b80122a023e0c00914751c5e0048aac8e0300244f746538012285a034c00900d1143e004850e8b8f002438045458ac22d42298c15b02a20e5227fc6cb065513ee60e888e897b1c8c18a432b8c8619a2194c5bf02190c9636f8a1c8647097c121421386822daa0e2c51d191906f60048cc6821318641f487c0815f120c23d89d8815b190c05780ad01fa04220c4c59f0a4e1672056ca1d119202b2084cc891392080c12a89e681fb07846658696818f037c2ce8165020102be0e280ad837a276a030c5610b06071c011847b060e0c2c3bf82db1bfa19ac3ee825b0fdd0176004803300620b4c16a82d7117221dc3d18b928047070416c8306803b1034006c3610659002e16b8c6a801300742d480090016003400e88c100ba008c450405d815a16c444c83630ca5008e004800d00162ff4460401f8c1e2cda00ec01d0426017445480ad001a002c004801f1142008c0fd83651116018445280cb011602bc1838009001a002c056801d0046007c450836511160184452805d1152084c0fd80cb011602bc57f88951122070466140af8196017445488950f02160c241848108f60c943f28ae5007e0624083408b875e07241854061803e2d9a011c00d0016002400f88a1156e0174454800d0016002443e801f1142190c1098cb7038e008c67d8a1f0a1211ec42583250a89008e02e88a9038e2d9467d830b060e096c1d8802280bf0edc3d6402380ba22a444a850908f60c94572401f801a002c004801d015a0d841b1888b003e22c402f802310d1017e056840d0f46017c31487ce80bf02b420687a3001203f40778061066d008e056840d0f46017445486430ad235d43c182db00be167406f802280bf02b420687a30c161f3a011c0ad01fa2254448800b0b3a166c06b8d9f066e09cc0fa401f80ba22a4006800b0012007405683631116225444880230f7e1eec143801f10d215a45ff8d750b36037c06d8d9e803f0174454800d0016002400e80ad084e0d8c445836110fa071c3218213196e33940118cfb0a12225400f805f01be1af45e485a1168a04042558485018e351a011c00d0016002400e80ad04260d841b1888b084e185c307861910d2007e02e88a9001a002c004864310fa32dc0e380ad061a2254448801f00be008c34b87bd03c22a42011c7230045017e02e88a9001a002c004825b1b160c2c45780cb0645008e44a88910e6e272441a872d00ba22a40e38cfb0a12324c37780218776031c185401f801a002c004805d115221f444a889106e22bd464d8c930f79007602e88a9015a00340058009003e008c3d188b10c8600741eb8401113e0b5c3df87830ac2165454a88c0803b0034004800b015a008c3c287a31162007c1098021115e017c44d801d0036) (ReplayFast.packedGroup 6 0x6e47404ea3853a0a543614ea1929e0d544a789fd12c53a0673c866d1d0226c274fc9751d3b25b46b389709d373a6c74e8c531d3e38f44b24e9f9d3e39044bf4e9f874610b274ec97315b626d274dc971137226041d1894b13020d6c2164e998ac2266a74bc9b9136a25344b08e958e36192c5ad4e938ac225a2748ca3713713a3e59089b49d1b182c3df8c349d1726ac4c58e8989523542743c66d1866071c4a44e859c0630d661a89bc9d0739fc3de4e819cf21ef43368e7f8e5a26aa73ec69b0952263273dc4a9131d39e6321864b135539de4dc89b5166a26ba73ac6450cd939ce4cb8999160a266a738c90d128539be4dc8991183a26d2736c98112ee30744bf4b9b930625845cd894c9cd70b544fe4e69937226d458289ae9a330ce41a083331529327668c878307ea3272733cadf10ed39964e683169cc723040bb888a9b6b36d44434e6180d213bc4514e5f82fe05e41cc40f382f202dc0794e5d8d3e34f272dc3eb07da272272cc3a912e9212e301884a9caf078439886969c6f004471b42bd857a3956204844685971ddc3b8828b04ba1a841654aa18aba2a82729c85507fd3946663895086db03a41b64e4f883e18943e940ed82fa0b9c1cc80ed04c20912726c2e900fd392e1b1832c9c931d0c3e64e47883a107c0094e4386ca390a722c6230f95390e20f80eb065939063678c209c7f16dc2d9892a9c7b0ecc2164e3b88020e4a71cc28f0eed38de0078013116d38d63bc877104d20b2a719c8270fdd38c63678758807f1f9401f458b86be162a717c265059938263cf8e089c5b0d9c0ce810e9c570a341664d719c0235c23f6cba90f9a1d04453435d878a1fb21a5c34b12520d1c492434b86ba0d2c4a94e29839e1a22713c5ff0ded08f611e80109c4b07bc3564e2387820efc0344e21878e0f140344895912a0f144504e1f8952183c4c4407d84b601f244ec25711390d0e1a182df03ba2eca55dc73d0e7e003a02bc05715752cfe02b8b3e956b015c55a41bd80ae06f2004c05700111c3e02b870e9aef015c6bb46fd80ae1bf2472c05711c922c602b88b09adb015c6b648ad80ae22b2388c0570e2122a602b88a8914b015c45248a380ae228a008c0570021003e02b800e8027015c00948a180ae228244fc057113d226e02b889a9133015c44c46f780ae1bda44ac05711291c5602b87149123015c448486380ae218a425c05710951f0602b87c08e2f015c38b465380ae194a021c0570085011602b804480d3015c034450f80ae143a2e3c0570b8d31762b28567139917d60e48a1d04b60c0a2f8c0570bea17c403448158b5a20521a7c34f18b938763ec89e705b231fa70dc7cd1b3e0cda70cc9bb07ca260270bcb0f0efe0c6a40ec78d0f1e3822402c8051039385602b85c70d851c0602b870099ef015c0098cf681db060c0764e1380ae17ec2ff80689c23015c008800f002621da705c6c11c161b12707c78d0f8a1b02706c3d9068e2baa705c65d052a090a704c057092a1a0c3448c230a2e09b40344e078d061a1c26d86590082075208cc01909e60912061c05709de17bc03440b193ce1f640618119016138160e78c449c070f5c5314df784721b0a6d3c6a51b4d37d60b583829be3067431f457d8ba2172c0b5857c9bdb1a943bd4deb858e11226f4c6451581281602b8773058e226a21dc0850f16018c165840508762812193c78b0f120c9a6f3c78b0f0a06040c183309bcb015c31b819b0dee1dda55cc1f1157129ae29d8a6a9bc709ac1c84de18c321efc0b685a29bbf12a453a4ddb92da071c49e4c27984e24ea6ebc17f0841372e2f381510279371e4b886df12d9370e565897c9b832b2c4c048a780ae003c4534dbf80ae1e2c3c3823f113136f620e8db98e8e1f326d9c0570022004c00788ae9b53010410f4da7808208726cfc29b1157015c4554aad87662ab26adc6df16c92cae0fd88f486a70d4c6ad49ff867e27fa3a5c6d916551d263a480890e9528ee3bf8a3a955b0eec556437183f60dc26cdc02d1b3d32260158c88977f19145df4c7f869a31fa61fc53f187d071604a81c4994b00b46524bbd8cba2ef2359c2e70d650c8e0d783229b1b135c29784da9b0b015c008800f002622f20fec0b703f929ae02b8a6a915700444554d7f83aa1a2a6b1c16d168d358632684ab0d29341e5bb832e99630b745144c0b87de29925b5c33b16d52e6e0f18a10971b0e6c1094b43817e0c1a591c8d5072111ae23584f8960f1e8c1738417065d2b6e16b8a28924336843f7491d84821b0a48cc1ef065d24561ec8b229213101c3e64905981615fa04ec64901392406366875691fb103455c48f98e6e1ef414184c287570eac6c248b584aa096c21947fb87d21efa1dac6e315c902760cf866a81371b3c4e8405780ae32c448440998f7e02360b6859c80af015c49083b512022e6c48e89050c2e18640468919013a026c04c87a90f5a1b2c1cd87771a861112046c05712422d0c5c687fb076a24045cd891d116a026c04687a90f5a096c1cd8dfd15ca2e7c3ed8c7311f223f420081fe920b015c49083b512022e6c48e809b01321eb456d87be8ff72e6c48e87a90a121fec2d28b38876b2e6c48e8b430ff616942e089050ac2017c4ec87fb0b4a158402b8921122a0ed445a808d14ae33545cf43b5968624545cd891d01ea023440d8ae50316)) (q (ReplayFast.packedGroup 6 0x1ef2786cf0d0f793d1615c82709e8700c4019800c8a4313d42904f4186a22612764c6c31b3e3b243a74f3f92ce30744b84f3d945226ca2d7c98f126a257c73d85ae99df19346774f3b8eba09543ab438187020dfc13f822a9e7312a434d4f3787520ecc4b24f358e761f42799c88d15e6223a798cad912a93cbe0728d9a9e5b29244da413180c604c404082429e5725e4794ca4512d13c9e61089689e3f3c7c4ab4f259cf23c8e5d087829e43038c6cd4f1f87b225e278ecba115c53c6e36082970d8d3c661a08357124936d60078db3002236d471b4a47933a291c49b4f17839a06da78acadf12e1393609b807e85d70bac7264f139ace2602788c3850f753c3e4b28f0d87ca254211ec65d047a1b0a11bc65d046e1b1a096c12d026e3c34034436d866e0cbc1b680309e1b32d403f4f0b95b22642784c5ad12553c063968e809de725cc1f789609dbb25b41ef897c9d1b25cc1ef89829d0325bc1ef897e9c730b043bb4aaf801e04f2505c5e9155d0e364b9894d12c2260c1a483d91a210e2e1ec897c870f3bdc3d68ad717690e16391872d13650a5630e8540817317b41c58a0b091619f433c80b90aee3a34779846508c6144c1c385ef00d238e474087a50f320e341c285e71dba0a5414782709d03122c1eb84011dc63a445658ec29c73101c73789ef959627ba1c3ca0b0cfa02e41c585771d1a3bcc23084630a2617bc0348f010aee179c1c7838704e21dbc71c4a0b81720e2c74684711d023c242f98a0a9d1b119423185770d8e3a8c4e2838f0bce060c7464f099d0211c4739c0971ce53c161a0895a9d0317a47404e8584721b1a740c5ed0a2602e41c5846308c21444782857707ae11c474285e70bde04e41c7838700d2277c7408e3984e238e43b38f078a82004a742c0b90716118c23085111e0a119423881831d0a3a8c4e2873d00253c1620c841b0026189c3a08540871717a41c54ef383063bca781cea118a2289c4a48e6b12b93a864b182d51d4127b6313874513d93b4639d86c2871702e42898471155e2ac4339869f071617bc0348ed11de33a8c11c8eeb8d861b1c27a874e9da30f5c04b8ef89c7b2574367895e973b1c04388c3c50e210e2e5578ab10d3e1a8c266867d0ce619e417880b90a26106420382d1173a17bc034823907161b0c36387c50bb62a125cec61f0bda2e72705c09711812e7620b840707ae18fc0c38e9718a238f44f7c97f158626021c5c38b070a09c205cce0b0ce62e7475189ef017130fe0f18a8e93df00647738c3f0306004a05cc5e90172382c2388ab10d461a7c2afc0971df90bc62c489ee81732e7470586730172175c3e486c081732e7470586730cf2144c2388ee70bde17a42f68069156227bc26686a30172157c2bc85db0d8e08dc77588c0817301a41eb82f1017210446298d111487290c2d48bcf95be25a2521cef1167229144bc40b99d460f5c2108bcf1be202e43cc8e0f09ea2a544ff888a85e33a8c20f87a31e062f3c3cc82eb1da102e617880b91486003a773c5771dcd3c0e3d1879905d20bac59c88c09ddf0d244fe4ee7802e13dc7734b9d9c162e74247848b08e217b47774f018c3a18bc71c80129d9717bc0344b9d8bd22e7272ccadf1d961ea25cecb9d1c162ac434f861f0bda182c1eb8e589dff15844ce4efd92d223d44cf4ef99332289c4cf4eef9dfa2b7c77c4b9d973a15dc2318eee9dfb25a44b385a71de13be64ce89910b4e2ce2720c0e1124d2e762f48e0b0ce619e455889ef099a1a8c34f8b9d0bda3902778c9691d2615fa764c1b7010139061eb8e911c821ea456f8ed91d912e762f68471173a3a5c3d68ef90b523bc277ac5b10b5224b274dcae104e12e7620e87a3173a157c20683d70c7e061c74d4b9d973a3bd43cc4efb8f5a3be659c8ef1875225a2746c53f0025382e7468ef10bae382c0c185e90a262abc64b8019187e004a778c5e91de12f3e11b80110cba2f3a688c97312c234444a64ef792da29144be4e39853a38e2746c5e91d193bd617482eb0105282e73c8a0a973b3bcc5ce800f1dcd3bce043817b173a179a746c5ed1d193ba659c89969d1b2abc28883d107ae11c47748e8d1de32abc2bb83d11ddf005c773cee70bcd3bb604b899c9dd716a42bf4ee9802e3b9c2bb85e703061f243138013051e39e43bb8a0b9d4e1ea45054ee782a205ec09e4ee580ba27f2531c00f14c5382e14e8c4f1c15298e53188b69dc726dc4c98c1d13753b864da8e8913213b7e39689d69d9f26d44b08b8b12992bce3258af29cb339647674ed18b52230272cced10f7e396276ec61d00253b6e2d685a9130d3b5676a899e8a17142c23184989db31c8c4b84ed792e626f4595894c9c831ef44ba89b71c8226ea76ac5a713253b4e5a789929da31eac3df8ec89d9f26d44de8b3713713b364da8a2713793b2e4b786cf12e13b264db86cf13752d4e16b8b529d8f267c4ba89b71d8b0b5c63d4ec3944e25fa579c1e315e53b065ce846301053afe4b089ff126d3af61a089629d7730844b84eb9816e03ba65cc6d519713ade39689b483af075c1384eb5801e006a759c5770af2020a505c9af136a282c4dc4eb198561eaa757c98d0b662662288c4cd0a221272756c3b312f93a4674889bc9d4f30ac75389ae9d5708ec0db4ea98832106c0084ea7936a1b344dc4ea5936226dc58289ba9d03) (q (ReplayFast.packedGroup 6 0x17ac2f78069093a0db41c4849f096212cc173801901123e240fa84991f120e24186833701ae133c252899e899f1ea436d87ad144e1cb43dd8619094a250c4838bdb1cae2ab21b6c49d0f5a3e241cd838905ce12641b643899f122bcc3968af686db0e246cc83910276177c09c825f06da195c237436d872208d41188461111e020c446887d06da192c2548b0f152912661eb8498899b09ac1ca44cb8cae1964018449d8f1a1e143c8868b11aa09ac1c883d71d9a0f5c7c48499944e1236565898488cb15dc00981390bcd0f467c489b4817317b405c413d8f9e1e143da40b98a2617a405c849b0aee11942f783d10bce005c24e84cf0a22123409e81730c7d123628985e90172325c1e884650bde01a4742849d099e1444238848d1be23bd47768ee9186639f2246c5e90bb111865f781f485e3110c1338446817317b405c42959876334a05cc29505e2118c2bb80170bd2119428980b90bce054409e8069010e02140b9848d0932132c4ef826104ba1114238846089971d343e84499852a0bc42318465091a15dc2f3801702a204f40b985e9091602e42388f930fa21c643b2863f0b4a2ce44cc8a87130d123614a82f108c615dc23285e7002e054409e8085010e144c03485e90916006433e867308e212343568f67048e3bb47b18a451ec20b0c74d448d852a0bc4231857708ca179c00b8151027a05cc2f4851300d2006433e86730cf202e4238848d138a277c3b38261088a1182246c5e702a204f40b980850a2601a4238824708c20b1c223827116260d8c77a8ae1148d11865218eec87131e5c2ee8d98852b17b41c482950ce617a42328513017211c424c84cf0996133424586a3091a27b45b385ef00d23a142ef8f8b1b320bbc230448d891a388c2f780691bde2a9c6f8839106d609742204499852a17a42328513017211c428584990d5a15dc2f3815100d217547118037058611140ce8f64871317b42f484650a2602e4238838900d204cc0ad853107261e5c17682ef0bce3b0427b84f5047e118603f8e0a87130a5433984650172118426584cd09160e243a48f970a82176c2ef8f829f2f02e4339829508c2122c1c480630bd219f4232851308e22d2477689ef1e8a382c09c8f8b00fd382e0088e0a88c317a428982950ce6119405c84710a1612643568e850aee1d247c1813908c212364f78eec88c3118403185131c46123416180130a821c4631e84448b6b26f44dc89830b6a258214ac6790bd21194289869f0a1612642bb85e702a201a438882949f2b250c0f189569e0f0b1c7118445088206741b542958bd219cc34f850b0a26119424c85770bce05440348e850cfa11c477682950e3239f45438097130d39f604b89988577292473e42958a2611942bb85e702a201a409c846105760a5400982311d350a562ab829485771dbc15d8f069f271cec4e24f9181c224ca7c7c64b0d313e364468a87111d0e2674282390bbe13d47c58d9907120e527c4cacb12fd3e0e2f38f8b1b320bbc7604f77858e388c1384ed384c21b1a763ce2307292d3e4b38b4f12d130d64b3894112aa23444bb4bef85263e0a232c5ed08c9176623885d59dda2b2c7b044658bd2119423885d91ce6176423285e90baa122c30f860b1e223b4a2ecc5130bde01a431785d51f12119423882bb0eee1c642ec8bee96271e945894bef8c3e182c3dd8c348bb31754232861f0bd2122c76385130bde01a42ea8f89057618bc3bb86a109161c64232861f0bb2182c05c8d9905ce1eec57944658baa175c2328f1b1f11175605c82f10a26176459f85d50c1617a424d849917de1a7c17782ed0c3e3dda7c5c2ed046a0e627c4c61d0c42004a618cc31194625227bec39105161102246c67d091a3d167118f4500d13b1e3058f7d1d8d0e2e1c5896c9f0f0b042224f85838e250a7c1c28d04e13b563df8ed5166e38627a2c2311e893e064be8a9312b53dfe4c588c5132d3df6596898d13323abc5a74f75838219b27b8c7bb0e5a3b564bf8a9312b93b4e76a8ed297df19e4339879891e30bb45f7438985de0e2404088f09edf0bb47b74e398e8638e2712c2ed046a3dd41c881db1c4a0efc7b883850f7a29247bdc95d07ca25fa7b8c9b7137a3dc45244f798c1638dc54a8a931b093dde00d8b5f116d3dd611a81b69ee7071c4a64f719ee226ec04d89849ee31c746e04e199c32257a57bca8712ee2bdc4aa4f6f84820e62741c95b12fa0f947414ee192fa1b544bf4eab9dc226f227dc88d09f6006a622c0111d56311414687769edb23e44f44eab9d5600427b5c7bb1c6d3da65de80831ecf1b0478d874e9b6b0204041807f1b693b4e769899e941725d44a7898511a2258a178c5ed14160bc434f8f668abf3bec4b942f185e2282c2af8f678bd22ac22afc471092a1a8c2af4f659dea2ce27b1c09712d13d8604b89789ebf06441b54efb9e6e1eb2178c2f10bd22ac426685e90c3e11c47768a431be23bd477d4f5d8f5a1ea45da86cf1eb725c452289809eb325bc7448966970708845c14f5799121a62579c9b7129e264c57989629eab1cb43258d5116421eec01682830a4e05c43f8885307f2275c1b889409e1316c47844f5392ce0f7c4bb4f018f763c043df4f519a66160a7a7c9bb136e253c74a89629e9b23d44b84f4b91ea25ba7a4c0b70061334e66989749e7f3cfc4b74f4786e2) (ReplayFast.packedGroup 6 0xd5447d88c7174225444fe8d29161e0fd455ec6b51503193c6d04a638072273e26284c70a0a153a3a4c9491d122502389c93d0692254233bc6770171144600486a10d3e1444338c97515be26f2288c5b5123625cc4da8ecf0e5a0c3428845b595be3d62288c07b0a2100ce71186268013002401981f78dfe27b2019c0090cee16d40198671139e1a8c0fb82e708021c4c278c3bf04c60e420fbc7491e9e13c41c2871300ce0efc1348263072207dc76345b5939e002453185e9139e1ab401980090d9600dc2da891b137a26d44b089b9070a0b543ab87bb146e28a428e817118ba27922dacacf001100ce4e780090cee19c401986a30b6a298e389826304de298a2dac0090ce219dc4e780330d461b2c2da4a6385ce0e442788ee2947f0e143de45b58b6a274473640338d5a00cc389c5170e2500ce01984f104d2098c137839105ce1d247a784f1070a0e541c881f782720bb40fb49cf80121c244f6462785ce38ea2f2c6a10c4e0f5c20b84070bc9189e32c86570f1a1a7c3e786270c522ea43e6800f0f2f1c647c6467980262a547998cf689330f5c20c841b07132a541c48cf6864f1a8400483270f0a1e2c33d849913d917965cd89bf0bc72b2c49f8e6b12a514863138a0c8933019c30f87cf0f962ea41eb841708361d943a08c451692004c24c44fb89522642265c7410eed0c9e05c868b00121a8446a861f13da099413581d100b61acc628832707ae106420d8a4d19ee2a540098ee4864f0e443c887ce84631e6c5ce40098bda00220dbc79b1569016e1778cac801302e419380090caa06dc02d84cb116e15e411885e2899715dc26541b78caa0bb45de8241036e13bc27a86c303a201a43a781331d463dba02dc0090caa0c9c02d82318a42175c7b3405b8012195419380b9046213ec2bb85791ed213d42f2805b04823dbc3618ea30e9d016e2bb85791ed2179427a87970f1e06e4040803100361d3c39186c30f7a23541eb805b07262e3455e44fb81720c9c00482310caa132c2f18f6909f613bc27a824103a21b0c034874f1d4614c22f1c2ef02760db42f38ef11d4613bc27a806917b6003a27dc0b90996020c040874f164508c632a868b0f121e2c0db823113721c8c3de83d706da22bc265c4f708de1b0429e8f6684631e2c0db8789099608c20dbcbbd048206dc27a86c305361d3a265c78b0f1204ec1b685e707ae3a8c27a87bd001e2b2c2028d4e846308c427a8bff010508c67b384f700fe2c4c7644009864e0024019c9bd136e2b0c4dd4009864e002435180330f2a0e141188b7706d908c632c865709f500ce193838516ee002405c80330f161a2c0e989ec806700cc4f641ff936a2db44dc403380121a8c19380b903a63894345879f00660e6c3d68e6e80671e146cc813907220884118825d1cde00cc02d8eb903fe27ba019c13902760e143dd8033006e0e143de81710996331456188df1d5e223c4ae844b00261f6c5f985190d6a15064f987dc8997245c4c789b30036257c3258b211aa2112c67184a7139900ce1c287bd1c323dec32586cf0d710026193838509e200243ca803306db04ec6cc89ec8067196432b87950f1a1904265803310fa0cdc5ad8a8080130c9c004860b1e21002619384f101720db409c80090d16235426682ed073100263c58d99001113c61c28b7686db0db405c83270d5a27b446a83850e92099413581d103ef2ddc1c8879705de0b9c0fb829f09e2004c67b8541152913c6278808286db0c9c05c868b06da27b2004c78b00120e4a1b6c38516ee1e2c35687490172019c031836d04623d141c88267053e076c2f1436d8f160e145bb8d9902760db411a81b70722076c1df85e393de3a3a1b6c78b0f0a07d41b68013114e33dc44783370c962d6c54a436d939e020a193c0b90d420db432a86350642178c71b86210caa18d41908e37027219e47b784cd0d161e2c19383931b32056c730467987ae105475044cd91aa13340ea45e38cf20db435080b90caa0c845f788d504821a2c0fa87850f16188431a832117de090411c8013114e28fc38c8a630d8239841eb85e307260cdc1e08f7897df2fdc3614bdb82fe056405d4af78ac2205233cc36d0caa0c8431a869f0d4202e457b86790f162e9409c89ed047236646a186c2974b0044009800f0b5a223233cc6550cf21a2a57bc6550cf21a2c3c287890f161e7c57b815d0272179c27b8ba5123625344c8899d1dda12a45938561094a27cc23980bd0f62035c64480bb0d3622bc061871919692e9609c878b0f5a0e6c589839695ef22ac0088013114e003c43e888d09522bdc38c8b238d862c4e11c89ec95ef1ef434d83d703c62bce19b88b88cf323544ef86c30d8e1c643de83d711aa19e446a8011001e075443e888d095209ac34d839103c6290e1738ba486431cfc19049ed8bd63b2a33ecde303a918d627a86348cf304e426680c28ce7100472545dd88063e1a2edc5a715b117661dc8d3a8bab2e7c41e82b486db17a41b645419716223a0d5c1bb05b2077c0d545119eaa289a267c2d516b912c67618a27159626d224ec26b07a90db62f585ef00d21a8405c836d1c46127425883d708023c0a258c2c71c463c1c22282e703fe06546cc83911d7208d412f8461066d12763c687850f221e9434584011645126645c887d07130d24735436d8d3e3aac05c86a10d3e)))) (q (q (ReplayFast.packedGroup 6 0x2e0c2f58b55133a25a43308d010f7629f43df8a930e320f5c1f4895713920b9c4f381410dee01a465a8d99047204ec4ef88c096ab190c5c186af0ea631146808b54988b1d4c61d864317061abc53e87bf16aa0a8e33082a280a317b402840ad99961ef413c828304050146028800909621aac056894d128623cc62288f90cc223cc45f8da31625311649f884713da1c6412489f50f79237632d88dc815b00243558051015a12c261dc1e10e6e130a5ffc99d09063bb2589c9f517fd211e2ae89ed0df2363a38bc23900d102b63218b830d5e1d4c42e8847133a3dcc1aa8717196e03f433687350a1211ec30c80ac908f190c5c18b13108d2e0e016802b0d312c4e68089f514c2190c56e88f917ed27d63218add11f21ee426186950056149c5fb485d86aa361a423c8f90aba190c25b8f85120e32dc330866d0d96217438c8acb12f2363c4f64051801212c435589470bda01422f0c99711b6243c2d48bf71dd204a628487a880a326bc4cb805117b6193c326877f0efa19041aa88db121e12dc2e289f50f720dc40b88ce50bc20784696869b0b3204a43f28b41007904a640987d70252211a4fac35515961ef45c189fd12fa1c644b6895b05ce100458988988bc3193c326877f06e205c403b86b510aa36843ee89f507f101464cb88db121e17843de8a610e6e2b8c16c82db00a20ee43d640518b5218645fb805119c117863dc86970d2a078425585e098672d1c2d48ae30ac205b4055859b062201dc6cd885505c60fe2151c05f05452ffe5308bf78c3216a44e48b8d13cd2f6e2d48b8d9bfa1eb256ec4830dd219a2550c07b12d917ce2918c2c89cb067455044b1801239e43a984b10f4e139448988df1356252465b81c70cda17cc284899908f62b74124870095bb0d54377887b11021fcc0668c8315ba0c1a5aac1c706aa19b423d8cb70a1203f438b8735015a0fa45aa40ad86aa2e7c43d86ef009e17d416d80ac96ab01f4377887b11022e7c3f986bd1bf51c5e0e383550cda11ec07e85e19a721a5434b87bb0f7a149c0b88ca5191233642f044e5801212c473c8b55084e1c5c43187850f162e342e284e5128623cc45f872d1642076c5fb8bdb0f752fde19c8d0718a12f6e6a8852716421d2c5858a2702e20a0c6b98077139232cc066885500460fe466c8b5089cb1cb41aa87bb098635442728a26971b1cb448788db128e1eec6a88e5717162f6a5aac4b1001217cc5908a270e5a1eec6a88c531cf217145aa828302e2149c015874b09ca23cc49f8943173e01dc1f28b0b15ca20bc066802303d913963a582830a4e361c1b88cb7038e13925aace7916a912c600484b1084e2e34473891b135e26d44a68eb70f76130c0f081e317b635425c6c0090bd22e325f7c861090921763dd86950f7a3294226885d09092f6e513852702e20dc45484b8d9cf22e3448988df135625244cc8cb70dd61ba4743847b15c60b6416d8c0313b52ef639a8c92971b39e456b8b558e5a243c4a3899715c615842d487bb05b6295c30c8b211aa212ac6444aad928e2d6c4ad44b1801239e42e284b1155a246c4d789b51d1a260c4a68b2d1d6e2c846a88f7306de0f9c3a58cb70a4e1396652866d0dae2094419844d1b2e13945074aad80123e245aa84b1061a1cb459087bb050605c43d487ad15ae1b6c4878aac96ab12c47418f7b15ae3b3a500c3551401288e71f892d0b72261a4f0c9670b6625a2429c97100f62602288c72d12dd07ce4b4807b12f100262f681f3137a002411ecadf12e903a606d8d9a806303a401841f3801208f42888a230d463b5c47a86a313c23d3432a86770e461eec3de83d702e2214c3c2878b0f3e19d477e81f3065e3bec5a08363124d07ce0df8b9d03e63baa429cf4d0e461ef447d88c713c20c346728acf11c2195434588d518061b0c36384f50e9e09cc4e487f113ce214c37289d107f127867a68ba118a223d449e89510e46078c3dd89e10635288e004823d0d5a2d545c6830d03f6288c473891b13222ef44dc4a23801208f43568b5515be2e32500cc2114461b2c5004b8d83f6259c4b8872311f6231c18687bd0f7605c425489d70c2e1a6c3278283185d2d5611e86ad03f6144432a800917422d545c683ef118623dc4af8955177b2d7c391861717792e363de8ca117070ea461086cb17052d56004823d12ce25c44a887230f7a280e2d684a916aa27da288c009047a14443518f3f0d462b7c73748eb86822552288ced71e962b0c7a6423d8012144411e89bd12ea1a7c4c986a1129e23ac48f86f30caa19dc16b83a906aa280c345879f133e16cc1828cb3018a34cc3c189d919dd280e4a783551405273e3f18873139d2e0e5c1837c847b002428886f30caa18d434f86a10ea619dc11e8b8d15be25325dec4a90f7a275c34d83f107e6193c6174b8d8caa3d1c38c87350e6e1b0c11088d50d161e7c1b887bf05ae0d546408b8d06fa0e0c473891b132226741d3816b095216b46b889e8973b06c40df4b8d8752298e16b837c847b195446388fb12e6259c49e84a90b5a33945c6830d173a1c6439b86c30d82235427b868b0f0a1e2c3cf89691d2612946f087e30fe221cc4088acb12ca298c18680e7124e027c5db823d10ed2e761aa8ce50b5a12a44eb89f70f7a1eec34d877f0c9a05bc0f08c8900ee028442a830507660fe25c6cce50952) (ReplayFast.packedGroup 6 0x2c8c05d82c90bda1cec46e861f149a2a9c3e587d117421e341eb840f0d8638446d983a91a2502ee2f68c2f0d4a002439d8b2303f61abc3a9861f0bd60f343e587d10f1a1e443d18e0f0d863a8c27b812d1bae030c1248cb5071e02ec05e890510fe26ba482cef7161224144b44b2380121cec30f87cb0f1a2c8a617c9ed00121aac39d861f0aba1f2c3bb878d16b10e3e1c788ae91bb104431487d0917b15dc46e438f90ee291445e412d825a0e3c210403f8fae00fa5fbc727098609dc3ac40af818a02ba4fac161031522de426884280f3190c03c46a7868e0f8c57546718b261eea2f0c357124d0cd614981b103f1085609d8082816709ac1338214801b0cd47868964801317b400680b3137600244d88b6f1379095e17e866c8167095c004800d0d521a9c2f080b3126217a45a0899681670d9c2e08041033a045408980b30bd217bc06a4257801a095c68685e9001a175c12b89b90e46246c473864300121aa40fd8a77179a149c2b08619095619c43de87830506069c617467199c6273212bc5e90bc2003412b842711f21efc53e85d71ace238c48b86431865095e00685d71ace245c33088f90ce2190c3de825713e919c66b388e3122e190c39a825717ed17862f4800d0012178400685d70c8627b41248561012e120c23d8b091706190c338878312360b6464b46719ace37022f0c9ad135e25f439189970ac216a452b83750f761ef41f385e08baf266c6b3899c801b17b4006405b86c21004196400d8012003402d861d0c4238dc2eb85ef13da313c45b405b8bda0034338800d137a2b840068009137a016c69048b79a4226f202dc5ef13da1bdc6838239195a1cf439f805b1c6e22dc09c82ed072d348661c87a89a0f08e46568cb500b622da657c183195d3266160873f1bc931c62b08956989f1bdc39f8c4e9627388c2018444957732643c1491980b622ba38bc48113c509364128833039b365c57c400d8bda0032028c39d06a210aa006c00900a21a940e6824d1d56003474543f78ada1e0a006c3f714fa16b42548bc901ae0eac6a88a710f7e348450481db07ae25740068f8887ef2cb44c642578dd619ac12b87aa85d30ba448c43ef82da2f221d5c095011e12a4263424d8bd20932151ce230e2d09360e6800900a21a940fd8753049a3dfc357864307de0eac5e786430b66120450f86611582278c5c182a28757233c4818967130e19841d58bdb18e109363528f7f0d5e1a940fd87530c8609341f7c99115762672126c6430d4a17ac47c8a7d0f7e09345c183ef006e332a1f7c6610c8616cc2408a1f1582278c151c25917b607045728c950f06093e17e8582849b261c1eb8903119e19846c58bdb05462b944bb8b9f1c460fdc38b82e712a9073600480510d4a07ec2e281cd1cf2093448788db1cfe262c4d589af1642354451382830a4e329425181710d6a2094419882d15f206940f683ef1b2e1b7412787aa849b07340048e7900a21a940fd85c51626239c48d89b513223adc5908d51144e0a0c2938ca5094605c435a8825106620b457c81a503da0fbc6cb86d9049a19aa589cb13039a341c0284e0b875225ba683c6a51a0e2b5c69dcadf12dd341e2f88ad7131a198447c88df12260b1412481fb159625fc1df8dfb12660d5c30b86191bbe12a435a8b9f0f7229c44168ae513fe0eec67f81ec9627073400480510d4a3a2c0e680091cf201443528b1311ce246c4da8991133a2c846a88a27143e12042d98d06962734ec56b8add1226237c4c688f9143e2b0412c8b129a772b5c4cc4d078506067c6528cd90afd07360e68ca18df227b255dca1f1942096443f41cd839a27b2482ca451ec234ec2408978839b07340048905135e2b7c4b649058bd209240e686af00a21a940fd8753157621fe4738991133a190c2d98481143e15fc0e085670aca1f7464a890510fe1f942c386ef0196341a55dc2c50c163bec3d6839b1576196c27b8ee70c6a3c6c222819500252aee77d82c51c16065431e8abb0eee399c39e873f0021382e1628efb0f5a0e6c22483611742190c3c18adf1d252aee0ca863d15761dda6fdc3671ba9378e32d84f711b135ce4c8899d1a87120404b4d3b92ce29144bb41cd8012014435281cd0d961be42f88acf135e32864c88bb1133907360048ca100a2182c4d785eb13da32b411c8acb0f5a25f41cd8f7700b607344434ca18bd23282656c65b09ee18d419084649943014435289ed0c8617ac11c82c513be328411c89df195932867118ca1006d32b6656824903f6239c48d8991133a260c2d98a1f090232841a881c10afe0e6c3c08c95120a2bfc0bb87e515ca341e01d8507099132b66568ccb959625e2656cae1194309c402d81b9039a287c44648a58cba0bb44524c9785b627721b6c2ef06d9324e39a84ad0d29320665b893c80a317a40284c45861e1e0a42ec091012610c2028c5ed00a1211e0078cf68963146c34a405180a2002425886ab10ba26bc2f58c45108e25f2622c427151225b43df8f8107ae0b9c570871690bb014442e894d1286190c64088f3117e1eec39a87371889320647988bf0f761cd439b8da305461efa638ca7d18e21efa5aac73f0582100c6f2844490bb002425886ab00a221745aa8c8112f2211e54d8846990330ec3218b8314fa311661987be8e2f0e4c1c881330e2d2d565448c3b0c86)) (q (ReplayFast.packedGroup 6 0x4c708800f002230cc67b88591182009400d8355184201741828ae30dca03140668cee85d700241e886550176027c09b867709661d1c1758db303ee1a2c71785770f461f144f68aeb071915de1e884b30012195404f81370e8e0bac6d981f70cee1a2c19189df0e3215dc46c42eb801212cc3a3871907a2195405d809f026e17a433b82eb0f461f140fb89ed0d1609241328ba10f5a1e5c3ea42eb801212cc3a3871907a2195405d809f026e17a433b88b705d607dc2bbc5770af201fc32a868b03a227b2175c6550f3227b416982490dfe32a412f826513be0bac3d687d508221e5a3eacf15198a1ea437287ad18a23cac1d485a9124112ce1e8867703ee195434586c304be27b209bc7450cf227b204fc3d10bd2195433b800903f61a8c50087890f1619d45f389f90e321d1c4ed88e7123625cc4c8899d1b6616cc4f68249096622f425489d7026e35c434d864f0c9a1afc0ed8f1700fe027c3eb87d519ce2b924edca0113f200241e88675017617a43c2878b0caa2f9c3a389db17fe1f3a11bc5e7046e39325ffc4111df5276e0098d9f114e3844619800f0022346416b830510b22304012801b15c603140668c210c9e193437386e513b527e64fc800897cf1d145f34a0187a219dc43f89ec9243231c49e896912a234e45718dfd124123660ae894d12e6246c3cc82d305d631444b08d1103c62d6c1f5869b0636193c79048b79c22003c5008cf690ff074c65447078c9630da33cc4f511b10f4605d80090d5207ec2f48707135e190c33c8bff07a228841934679935e190c33c87ca8e0f002405d86a90e0e325c2f4887f116e32d44768747195a06544f682c316e532d614e8411195b38440098011001e2a54460888705ba315a43fc7a3154e1f3c14e8e47083e21fa64bc74511db3a9c3d44707801202ec2f487d10f961e8c47688b711ba103c00987070f5123b600487cb0f461e3405d88ed1d4e39e42f48ba10f06308474948ed8bd623b21e8c9af0c861c6426189b90b8a14643a28ea7136a39a41938bf7013a1adc18681ed07a230b2510c7a30f9e0a7451048ed89ea23b2614c4ab14112d9e16e8e0c96632d1c4fdc1890c3522de77b8643116e30a431a48b792e2274c4b2487f9c2236143838cc6906322dc1584761974228a2383c00f002236bc44346798f460c9a31ace99138e257a2f2c4ef13f504de2f38237026e22ba2f1c40f082236ca24cc2c3087d0f46418886a864f25cc4ce8b3112c108c63a1840f0fa102ee05d800907a208c430f80bb07a2179400483890d3e1a842f186350cf20c9c3838761169212643e8467980120e2434f86a10f1a195c32c8ba90be2003c33c4635801202ec350869f07a20e242f285e30e8214843e8878d07ae101c19386cb0f522e6a2f1c6550e761bcc5b38cad0d86178c12085f1174a003c54a8859004a223443e88c10952078c1a48561094a2b640b78b0f0d361dfc3278da10fd614ac35a45f188360db403f45e5846200242f886350bca0c9a2f8c7090be118d632a873b0de61b0c11c85f08bc7195431a43d18012187c2f680bb0d3e1a8433b80090bc61f3c3c687850fa21d843b3868b0fa21cec3a187190f461e3c4f683d110fe2bae1358d6487a330d454383d08f2f0e6c61984451ebe11022f1c0bb0d4219dc00487970bc625cc4da894d15d6192c2cb89608bc7002405d85e90bc521fe4f685ef0bd61c241638a4d10fd178e33b879707ae1a842f18aa71742314464b47978e7627e455645e38d421a7c1eb8c53196a1e143e5873b0f2e178a65ac6a118a619dc34f83d7155a1e5c5d08c97992e31ec65a47978f46107c20e87969a0f14342f34cb592d23e545328956992f34344a4895d0efe27f23cbc5210f96003c00880130f2d30ce1d48e10955b1cec379813d8caa3a8c36183230d1502ee00480bb1cf204f42f48c33132e26ac2b08a290c3e2a9c4ad8c9705ba1a944b68407155930ce2f48009027a02ec73c861f0bda344c2038cb518661a946834cb58fa21c6465a89d712921a944c64d13801204f430f8aa70bd202ec73c8d0d18661a9430f8aa71a2625cc4b085971299344e30f8aa716662e845718f849a1b26644b78b3112b9341e56b8d07129932d655387d1196a2572556caa70fa21c6455645978692078c16e85969a0f2a9c3e88961196b1c645ad4ca18b52267252dc3ab120524162cc8698827b002430f813c870f00440098886827b00241c380bb19421a9409e83d114b60e2620b8904827b0024380870d078a1ed409e878507ae106420b841b0a42003c1c44ca18bd200241c380bb1cf232842f68c3313162a1c64b8719163932864d58999131a120473e48c98db2232252dcc53185e2b5c4b0894d05aa296a64bc98b132e256c254856115ee313e34c83130f052c763d18b1c98672b5c6b94c2f9b8626ba1c3c5ed070d283650687a3155d2ca64eb898a955f021c044874108421f4243fcaaf00262ca21c3c0bb0012187c43f86a5070e0e34575c7a30a422baa43fc0090bd2187c05d8e79185e26bc4c18973133a26442d98561145a377c38c887e985f02ec1c34b23883a1f32575c7a30f961f3c3a18a21883e36ca43fc91b11ce1f2c3e887a307ae21fa482c7a30f9d21fe4b0834705ba288457543cd86ce111a1c7c419114a0202096c7a31b79030e3218c80817732842f48009185e) (q (ReplayFast.packedGroup 6 0x1e8c20b8aa908ca1dd27aac64316a13c7e1a0895e9a6b1fbc57287dd1e8a038c63743d1948a25421b9c9691e3e0f42112c78305ca0b8c69a82e505c61f64003882b10d62be4112837318ee07b27a7c25f048934963258f1c8d3b1a7469283169e9b0ab436987589e9733143ac87571c0215227a3c64b0a893d165cf87d701c60622799c96f07b22572795c02d00521292790c6450a893c6e06b8b8887a3241c4ce8969133225e44ab83a305ba0d1c02f87ab0db61b741bf83d106313c5e56b89ac864f26d432583268ca7194c0e980689e27167c788c3130d313c364bf864b1df915de4b885e90aed2d9e6b08b6686f712ac256826d14121672125c39f0856092c1bd4f0780522e626dec5610f06193c68f8dbd168d3c0e49e8ddb1b6d054e22084471c4609bc0a983d2985330a44b046358c6a25c2591c7a316453bf662f8964962326644cb8b11133930a65168c2913c909b62b68781068e09b466c42218542088277bc00b12e13bc64c78ac113593bb6462898e9dd7041447742bf86ca010415f4d879b0e23ca151c4071bde0a8a613cba10636309c4b04ee994ea26ba547c937151e25826e5c08709ea372a714c6a31c5105ee11b817b0fa530661b38c189c9f1e343e7491983a61a8c72786870cb2195c02b826312313b9602184d4940f26e450389ae9727103c3a387d08eeb2e4c3d18a9484db0f8c4e641d18cb20744342421f858a087c13687749dab076c4f24ecf935e32dc4a64ecd98a60c12765c9b9129a2cec4c14ec992e62d4c4c14c27984e2542760c1fd066d3ae64c183e512c13ad674c859a9b3336641cc4eaf933e26ec4db89b115ce264a755c95b13fe24c22fcc5f913353aa624081c71281388611c86f90d852cce5998e20997b32f44d84b498276341c5a44e3f8e3a2efa710c66f13191c0616a895a8bf31c744cc45f78bee388438085f90b8e08e471f4ea18bd60a8a74dce23088539967328936853f155c3bc82c713d90886110829e9d1f2f9444f4e898f221e3411f88989d0f09b40ec4e8392da25d44b88d6712e50ae615c8b129cd3195411c86fd0d8d399649a8d671261395e35e842c9c9f1a24136868288cb119409c836d1ede01fa232c085010e1192726c4070f9d27a646f891313d1392e46d890f13d10cfe19f8b5c857f0afc0f8821c86a70b541a94afb80aa2184243433b86762bea723c95b12ba1b344af4e3f9c7e3a122f8c17500223aa42f840b98d1602e43424e3f8bbe0e5271dc5211b652e4e4558013114e2a545218b929b3336641224e258fca2b9401e81c30411386e1f08d9a9c2f18a4707c41b0f9d383616a83e506763362702c2a70eb10e3e20d85f082eb0e3c177813b02e917c609c8f6f010a18a42f8846589ee11921c7c747047e0e3c32d84f70d91379620c87471b7d375e05783029b7b039479045d78bae267a6dccf1312f9346e32a8d1a967b24c459e895a9b5f25bc7088da9881e36e26b9c00f002635ca6d0c6551d4522360078013002222326b9c011118135c632a86f31d4535964f980789a432bf468cc6910b3d27764f6858113e609244ee4c378586074c61b4a1b8b82157450d430995ca1fbc3eb8827018a0c14184834d0395344e379873b0f961f443b886c10f0a04f42ae850a9a230f745a94d0d8dc6072450e43ad9a8a0eb2076c18301d91f563a987d499ef18043e04cd9863203940718e6494bf14ac52f40b199b202c2677c7b71da929fe0498a7e8b4f169c6b84ce98f46386a2eac0930ba9339e2018f7c81db02140764cd783c6385a456c79b1159331e3258e56871f1d1c1c741ab8c9e06aa098c133026132d63868d8e992f1e8c72742bd86c20af247ec7a311f9320e32c8e04903b1e1440e4c2d86aa320a454c65d11510a561b782948be714042f94119811204620b9c501185905360b9814c80af09bc02b4bff93ce2b944e48bff0fad30de1b38da8986702440498432962f1bec58b4bff8e4e079c34b4be78e4e333434b4b9d8e4a272246cc7a311b12c5e3cd8cd6962b1cc40f58a4895d7195437d868313bf277c3424a99873a2daa500ce790f0527e62b68b1693d715343ae49df8a16276e78d83230d8d0d1616e8345162924863bd87790df21d422ebc5d7132d23663e5874514410a6614c81f8917b26e439189bc916f26b439189b089bf137c49b4839933e2d0449c47d5870a1c6c4db47c580223ad23ccc48113250e1e00783868f2f263439689928d7f39fc4d8467b93321cb44cf467784ca09ac22246758b52266a2bcc23711b902be06680ae8aef3a6456d89b28a372b8c4bc44b38f4610743e9446f9b0a2bbc708409f8bda027a1e8cce902cd0bae215842d04ea057c41c41379b0a0f6454a409f8176002404f81370d5a12dc17589b911ce246c4b9894d136a3a5c38d864b154e260c1ad82af1b2a1d645b68e570a0e1b4c28d854d10da21bc5cf89e707ba0522175c09f0176396209bc3d10176027c35181371cdd0b4629e853908de020a11bc087010a1d3209bc3d10176027c3518adf1e7d027e1e880bb001219542f4809f026e0bac3c287890f1619d433d89f90e321d1c11b89b9123625cc4ce894d1b6605744f68a9906aa0b5c1248983055e36541ce8aff0eb210cc283817713d508de3a38719096627b41248a9905a20f3c13886bf173a08dc2f38ee702f20cdc5d087d48967) (ReplayFast.packedGroup 6 0x2b9469a82e10fad0bc609683728497187c08e82a30bda17a44ce88d912e632844c189610bc61f4438c87471b6605740ca89ed04960ce4178424b84922fcc6b082dd0ac2239c48d822b196634d208ec5ed0546092c213861f0bd217140588a450239092e213861f0bd21edc2e288d904950a8e3a985ed0c3e05d423282bb0bd60a8a193c55517f50c7e1a88982842b13d43a2861f142a3acc4f685e71bc60852168c0130f8908ae70082d10ead04760c487a3061a25a446388fb12e63a4c70885a9023a057464b871906ea0d446ff822b0efe1a9c51689d713ce152443789ea845716a46b083751bfe16a4708815d11f6231c3db86a70f062b9432788750fae2cc40508c8c83131d1c259411d91f61edc1eb87d30e321d1c708815d06ea1a9c02f8ae513ce1ffc43a886f07fe01d4153832713d502c635787b7049602c44a98951118623dc4ab8c710b520e8c6a283ad00be2e8443a87fd10261e0c326864f0fae0e040b38ceb023a27ea058c22b12ca23fc4bc88cb0ac216a416e87831a8a0eb4353864d0c9e1f5c07184a50162062418f422b9e520db416e822a86db0d1c1b683a307b235145d68b0d00be0df41bf81a501520baa1b6cf290457231c47d822a849725846508983133a246c47389730ac20f641a382dd1bfe29a418c81eb03d203940718d9b1a3e342c66e8cc31ac2092c168c509012d0aee2f481750be20e3c6d98d730026003c6c28a9510b20094115801a853f38042a6422b9a12186a0e6c2d10c3e08ac04f8519039a17a41b6899912de0aec553895d053e0b742b0891311be26cc3c183ad1a8a1a9c326864f0fae038c25280b1063f1a4472d831e86db0b4430f822b013e0aec1b6829f8e820a7a1b6c1cd05a20aec1b6864b0c3e2a9c78e436d8bd2266c3678f2685770b4430f822b039a17a415d87a30a423d7215dc7a7155e18d2115c1cd05a208ac1b6888f12de18a44ae8c290822065446e874d05760ce41a484470592252215dc88f12de18a461488dd0e9a1c644ae82dd0c3e12744a481e305760c6c2728f90893b223c46e874d082225bc314895d05ba17a44cc82c9079a382c562893286db0b44115836d039a0dcc69285e9179d0dce30f8aa70c5236121b6c1cd05a217a4115836d0c5238447628d7286db17a43d384270b8a34941b942d1893a08ac30f85e90af2223c2bb897f080e37bc3e787d106da1e343c789ed077e0e4473e823508e20b422bbc57904561274447861f071225740e68577136634244d985e91332244c46f861b868e1a9c30d469d88e2025a2bcc579039a2b0c30f869d0aee26042038def0f9e3c5c2f589ed1c4613c41c8825f01711a76115849d15cd15e611581cd0bd22b0c30f8389093a1edc2e28ae70a3215dc2bc899a8aef02ec2bb4579922e238c74c895f0b5228a4325834714f628ec25585790b3e21e407283110fc61cc434e4ae78bd235cc7a3877494f7017c3d486db0dba1fba34ec5a90ac228ec34e84ab0626167a503cf4712a5223e009800f0022223a4eec2a5173d24666618bbb0ead0c9e462832715ed1a9e37287a88c37017c2d485610fde1a9c51d877f09563c4a2bcceb50b3e0c9e0b7861a844b16a44cc41cd845617b42f4861f044a0c9c55387a30c5238ec0e64225845617b411280bb093a36cc2bbc5570e821de43b8826913d9127630f841b0272385c59f878f1a0d08962f4899d0ac2328430f81cd080e15e46f787cf0fa20db46d9878d0f1e17ac4f6857f1c4611c41c8823505a107364dc89b50e36192c473891b0bd226744c185c50ac21a5425684ab0d2e07344b98b67044907364dc89b50e36192c2f4869703b6260c7a6899d19421a54255856111ce246c30f85c506de07344b087a3082e2c741738b0706da08dc19b80ef06ca25347658d390da227720e6c64b0d2e12ac25685610f0628ec41b8867039908ae30f822b04a31e8c20e87ce8457094424e861f013e08ac2bb89b30e8608c43e88bb5051e24622bbc5c50bd2187c12887a7093a027c1158a0714f608c42bb4a7b8f4e18d43a187d1051e1dcc3bc86cb0aba2e8c2b0864b14520b744b384a91e222bda503c99b04620dca48cca7b0ee508ae128849d0bd21e9c30f82730ea618d420787d10e3224644cc88df122625bc4ae82dd0b5215846de87831a8a0eb432787fd1e8a08ac1f68df492332b0c128449d8c3e10643e882970f9e1e441c8849d0bd6388a24ec2510c3e10643e882970f9e1e441cc8391029e0e6c3a187a70f561b2c753849d0171094630f82510bda24642f483269233022451084b284a3187c20c87cf0fa21e143c787910f461d0c2f68e9703f626d432589610e8626e447385e9133a1c641398e6f183a1a5425689191d4e2b9c4d78e77140e1d642138b0b04a21534158884510e5246630f80891692320c04089ed0916246231ac3270c6a25bc614ca4512fd18d63258ac30c692b9e2d48e790ac2246c4da8983137226bc5038ee915ce35845168347161630a42a6886d10e228ec6c940b98f0a1e3405c46a78ac216a4571864d0c9e34d403986a6974739444a943cd83220f32314c7a30c522e8a364c743164519e66eb857e848713d43c6878f0cf21b246e5801504853d1616e8bf31ac227e47a287d703d60fac071831e953306e454c4aa983c6081a125c2dd0632038c3ef8d351032049c1254465861a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e92126c7b7003a36144538013002222ac007867f1172168400d86ff07ae0f7c43b8a43066e1d3c39187bb0c1e21a412685e3111d1bfe008800f002629cc2d0c67f003a36144538013002222ac00785a10d0322e41eb83df10ee290c55a8785066d19fe00e8d8507ca16862f684d994a6319210bc55d0d4a136200ec329002600440078859005e009445388ab03b238dc04f801d18ca2a542b48217003601741a087830c9a193c2d085150372223433f888b01c2306c0e6859f18de18446cd467f8b822a922d0c1d91c6e004c008800f00ba027c63285690f06168432188868b43076471b8217114e22ac00e8a950022003c009801b00ba027c63285690f060d041948569002600440078859005e0094455864d0a2a2234351821b06ce222c0708d208a2b28942b48ad90952205430885d689ab175c267c64d189d085e10b80130022003c35088870c86076471b809f18ca126e2b4830f80ba1e0a10bc2c903b238dc04f8c650ad2229c455801d152a0044009800f006a00bc10e821906ce222c0708217102a223210bc55d09aa1dec33f8e8683b30ca40098011001e00bc45581d9111a085c25482c9061e08741b08367152a222c0708b8917aa1ee42d0430f83b22234194822b0e0507660ec80110026003c01a802f1156085c164855d0d4a086426c84d50ef616ec340849a842f004c008800f0036076410b888f0e461e2c0098011001e2d7c3de860f07ae21a47a18a9513aa1cc210bc0130022003c3258b3716423544513859307ae1e0c7a1830f152907663db80130022003c37f81d9115e06f43a88b8f003635f45af41d98dfe1edc0088013001e22ac3d3821703b1126e28a849a83b300bc6da82c90aba1a9410c892103b1085e37f84cf19ca085a267c6a30022004c007888f165a183c43485e91182133c15082c900361c7471842178dfe1a8c10b8c650c1e1eec5af871917b20b4210bc6a3096e1edc0098011001e21642f488c1099e0a8416482c300361d3c39186a70eba085c3ac854d00d21b9c437814113cd1cc675088768dff223419486ff0e071fe463246ff911a12a43db832900260044007802f1156002437f82d1059208741b08367152a222c5e380e113fe1ee44fb46ff99ca12a442c80250e462d7c4fb8d610f7a18642eb83d71e8622e2267c0130022003c01788ab043a086419c836106ce06e454a84cf1115194618d831d05c20b7c70d463581a6066408643298ca2004400780130c6a006c2d28035005e229c5d285a90b62230444587310dfe0674423811306520d8c05e80d3152a1c0c16a84d3060e15640dc81c700d20e1c3cf8ca90e673a5444747319b0a0044009800f0b5223042fe8713959636ca381c471092a310c44346518ca20d446c246518022004c007865110fa1bfe2d280130022003c01788a70b622a944454651867216940088013001e00bc453835f1546222a31ac6350b4a0044009800f006a00bc3288ba50aba134a328c471002600440078ba50d3e1a944438b63108d18d65d285a50022004c0078035005e3672314c62900361c8c6e846298d3e16ec40e461f8026290c00780111172195463288a71156294c3dd83d70e320cdc2f887850e460b4437986c11472346c34586a103a9186e03182391c2917c63c686ff1bed179e2b1800a8bcb15ac698424d801e00440098859004a0fa41f3864b0f76185c7a686971ac209344e445e38f221e341eb88990472178c2f280688bc70f5c0328133167d175e0718a090d361a6439387328af3056c30440c9819216022b8c78106ae0c122b7c2d50f062e2418b85710ade34122bbc05702b6196c345851308c63b4c03442bb9216027c48f42a38ac61eb43d4857f04b6052c2848ae500aa218444185770af20bec15182bb0f0515e600180a51a8d15de2b1857f08e60a8e2bf850913e60a8c3eb45219a66027c1e844b592a62ff44b0429599a60a5478744b398922582253ca651c820c72251cc39137912764d089a70daa268a232c991090226ba1e8c56117ad0f164a983d112c10ed60f184a70e4a1a6a1d6c1f111f90cee70c89810676257a1c7c6e107690e36381889a8703207c4b143758946129c4e5437385aa28621b6c7b5078a226a178c7831aea0c2c16d87d707622b9215dcdbb0ca21bb2151cd7505b22dfc37642439ea2267a0cbc19708ad08ae04f8008842b12942eb41cd86ae0b6c5a141758a6614fc31f40bb8c8a2d4205cc5a912f102c64cf87991361027e0e6861f013e02243a2821504861f2a04fc1cd016205d430f85e9013e2e4c05c873b01763cd43e588dd080e1e346898cac8173187c5c981750bd2266c4af82d1071e18b4208819512e20b744f6811d0cee02e462b89ac813f0734058809f045505d630f87a3025a18a43e5873b05a1027e30f8175013e3d6c39d87cb0f1a27b4125c6f916b21dca115c61f039a17a42f68175013e02c43db85c51372267448d88e711b225cc650898312c20e3439d856105ba0d1c3e587d10f1a3b9c68984b5135e0d145868a690c8624dc07281eb145a286c6858f0a82eb17b430f817508ca0aec39d87cb0f1a38844f6411d84d209bc22240b1839a092c56f861f0b8a17a415185ed023a0bc40588b93049625a446388fb1d262544708815d0822065446e89ed0e3209246b08bf317b608ac19c87130586111a115c5a90456) (ReplayFast.packedGroup 6 0x3a439b87bf146e0b44530803510b200bc0128a530c32167c43487f10156002440880e7061e2234105c039139d06a63bf801d108e017471b86990026003c0088a610f7e216401284ab0c32113a074c01d108e031c6c2835b00ba38dc0f183e5063a2ecc3bf89051525031e10580110026003c06388af035221dc1e1801d108e0d5402e8e37114e22ac0748a3705a22fd43c28e6b074903a6105801d108e003c0098011018e22bc1aa88a711560f5c1b8838701d10e961f188b8870f0b4c16a8af286e3082c0088013001e031c45787850379082e009800f002206a443b801d108e017471b888f17161cb466387bb07c2289a0d4c01d108e003c0098011018e22bc1aa805d1c6e0b5c074888f06e201745138e3681d322c46b688c1074a221a063c20b0022004c007801d108e017471b8859018e1ef43df8a270e321c8c39b888f05a203a41a481e31dde0c741b9877f05c20b7c627816f1b3503a64538013002222ac00788b907c61e3471089ed09b1031e0088013001e06a44608329003a211c02e8e3710b2229c45583870f761cdc23788b90ce6222c1aa80cb185a2d1c2b080c701d2347a237c05d1c6e0ca41c387bb0e6e0044009800f0352230442c8b47062236f21c3c0110026003c00e884700ba38dc42c80250f720e1c12683e182e20dbc21380130022003c42c802507f2215430b8076870f0ca400e88471a720e1c0088013001e06a4460802503c21a5c3268540870f0044009800f0352230400e884700ba38dc2138859004a229c455820b06de0e1c1f087bb02e211bc0f083f50d2e22e43be867316ae222a237c8510d6a0fe40f183ea87c3017471b80110026003c0d488c1070e216401287350e6e1ee46b186b4870f017471b80130022003c42c80250f7a1efc53087370c321ad20d4c38705aa0074423805d1c6e0e1c1a481a9002600440078859004a1e0c77783f507c10fae53e87350a4e1a6a1f0cd291502339435a438783520ca400e884700ba38dc0098011001e216401288a7115622e41f083eb0f1a1e14672820b0ce6222c678844f0f06190c1c38629111a1fe4254803910d213140048c86889f1dfc16c82db0fba322435a87370d2d0fae009800f002222e445388ab1cce0f8e2008a43066d0f860d48013001e004402e8e37065212ac3b1859a86e71e043be8b5b0f723bba0d4c77d003a211c02e8e3700260044007885919ca15b42b581a90c32164c7ab41a980ba003c00880130ad221a4004856b0ada38dc00e884719ca1df401a8859005e2d7c3df82d103522234187c5bb1b3906a62548bc90d3205b4644405d813e31942b480130022003c02e88870c860c3a02ec05d0eea0044009800f06e622bc3cd801d108e2ad41c68733003501760088013001e0ca40d488c1013e31942b180c10022004c00781a911820dcc457884b013e31943cd856308de01740dc87830c82192c34586fb111d0dce10580110026003c0d488c1013e3194194801d108e1eb4597814b0f52096c42c85630afe14243f9888115ca2afc40987ef0d1a197c012836f0eea15f42278a3b090e28a437683b509cd06a62fe8db30352082e009800f0022399a0f2c34903c629941f583ed05ba289455e85968353027c632801d108e004c008800f10b200943ba834903c606a40f2801b0ad2093438c872704160f5c777831d0efe0b7c1708f2f189d09360f183490d2e1dfc18d831702da193434d8d39140603840718d9b0fae35e4696420b83521f342f88e1283cb19543cf809f003a0044379873b119a38846bf41a9813e31940098011001e223c325849a826f31dc38d8b691675007600e8d850e260044009800f026e37220b5c64506e504de1268e37013e31942b18137003a361419480130022003c42c802502d606a43ba887706a201741ce8581019a1e0c33c857f08de2de42e584530346140418441a9849a38dc0098011001e01741268e37003a36141a3816b013e31942b181370652004c008800f10b2009457f857f0f06172c229864f0c862de428081a9061105ae1268e37013e31942b18137003a361419480130022003c01788a702d622e43ba887706a201741ce81770b02222c05e83651b8a042a0b5c0110026003c1268e37013e31942b18137003a36141948859068e16042bf816b10ee245416e8a6502de02843c184530c1a27320b5c329003a36141a3824d1c6e027c63285630b0204dc1b781e5085a10ac0a3816502d622745b5416b849a38dc04f8c650ac60ca42bf801d1b0a0d1c09b80130022003c42c802507c205ac57287ef10262e7c2be820b089e28ea1f0c24d1c6e027c3068c6483cb0dbc0f28329049a38dc04f8c650ac600746c283470b02052c09b80130022003c42c8025035218340b541e5803a0ebc6c2416b8ac615fc23b85010ba215f4051816b102e29743ee89c91476079418b41a98b02052c2bf8859004a2b9402e8a1113e61e0c0d484530fad04de1268e370022004c007801d1b0a04dc43b877507c20f8c398438d871a0db2398c24d1c6e1dd40098011001e017400e8d8506a2027c63285690652216401287830c9a193c51289c90fb21bfe0718d20826f093471b80130022003c02e801d1b0a1bfc45783d7114e22ac09b839d065a0d942fe8e628e0715a430785cb0b361154273424d849a36cc37fc01d0cff2b2c6c245a18f6e)) (q (ReplayFast.packedGroup 6 0x4fa03fc12f00fd04d609a807e81a3034403f413b827601fa09fc57500fd02d605a807e802f005c09f4015802a04fa077c01501dd0ab61ac8db6821b1bec08686fd0bfe137a0f2c39d14c5043637d81f7134e1bcc4dc86fd021a194415681e50b820c5c4b084bd09aa26f218bc9b9132212a42b4891b11ce133c28a41e581ae109c0cc89b91236239c40f8387129a0564087833906c6258407281e305aa093418b81e517e1207e0cc881f02b238b240fc9910952246c473894d008e044c1b1887d12c119462ff8ca0855b1bec15685bd0b82267457b899089ab04b433f42ad8dfa066437d86f3137207dc4d382ad0bfe267426a84bd168a26f43058df10aaa015c063844289ab0ce41b1836712c2207c4a642ad8ad220544c8410d8332050436585ff130603d42b489b91236239c4ce8ca1144a12f44de810d12c213545a388c51e16035c2e08887129a3b2c5c887271c021534328886f02da058415648878082270a156c9e7055a2e5a328cb470ad22e6467a858089ab258451285691236239c30586111e961c643938b1d139225cc26a859f173202842c044d589561a3c3c182e305ca1f62086cca1144a26742b4891b11ce0d1c2fb8f4b0e4e1ad43f4810d09aa1294349865089ab28942b4859909a904361a38ca1133a03d448d8b47118a3c2c2cd80d7007a170424f837b169625340208b6119a204322fbc61101ca2d1a28bc7bb1aba3b62194ceb913790bbe05e80d702210bb6798859d15b2038449540e9825a107c07442e99d7626e2134cd55133909762b085a914ad053617682ee816f100440688970786339c22084430652097413487870f0a293c17480b7048a17dc0a6426987861ed428b844308820554134806890fb0d241268cd7161e03943be877f150233743f586b490f30ee460987aa878f0b9c20b83890f9a14fc11b874d19d20a5c3598399078e02dc09f48779b72260a43ace65127121a63a28747001118ee31d87308fdb06043f648598ad2256200dc26104ce006a426c087010a1d42423cdcf10261b24012483b92f60f7c4b548139c921ffe33c87ce8f8b1f340c187ca836b1044222415182a214c41c981b504891e664b38bb112d11e3e16b8974851b0a6c14687728eeb23ec46380768a47148c114883b109a01dc30a85f28ec71b2433f474f84d2226a39fc9490daa251a278c51700ae13c2399c35718a6314419c873285170b9c21f828b04ba0e42145c2e7059a0a2c1c8473392460674399873f088e110c150873f04ce0b341408e2b0e9e253c3d187cc8e9f1cfc4a588f5127a0b9c1e1832f129a3a243918e3112911cfe2068401129e23d449e47339246067439987318e62226a399c923033a2534399844308022b7c49e473395c2253206ac15701aa00540fa4731879237aa389c2c11ca919fe3d18aa70c5a19fa381c64f0f06069c34c46c5931e26347a98bd28d031a143438657156119fe31180088cf3188c312800885df0bbc03f46298302002230fc73d0e7e00221a6c08b060e008c18582db076236aa178c34d038e190c5b2866d01160c1c284847b0f020bc22f1c79b19d9176e2dd852089631c94258875688f31f6423c89e68afb1b0c29c86c68a830d8452744238826108a287c41b08320022278c39309e20544034433f85aa0cfa26cc73707e21ef2063c411081e031a24dc5750ae601fc3c4879308ef1254714446f8b6224d2236c9350b6e266a1f1c18118950f862028008810705fc625408180d20b0c6fd407f80fe020c0408008874b388c2028444870f06742e08c1886e31f04221432984ba0b3218ecc5512f9085e2e08041042d0c3e0e0800100460c0c0a58c6685a3261404f897a850f1eec14387be83530d9c52841318d4634f2074c0090c462c92055c5630c1e176a032c36d00bb180c3874035862a258a017c6550df61a0c28988ac804b107c004401d8c06239200dc6c50a1e1ddc236855709f1004e4c586cd131900466038996801f0c1c181814b04b636c2004c01d108e004c008800f10b2009445388ab00ba38dc0638d8501d222e400483d707be0fa41f3887714860cdc017831510d200d430b87e310e60194457868100361d3c6ca8b3b0bc6141c4478a870a990196063867e806b00bc02e8f6a805f004c007801101d222ac00488a7018e361402e8e3707be21dc1f383e90652216401287350e5a1c8c3dc89c9111e0b44419802f18ca187c44386810e0619846d9402f9156004c007801101d222e400483d7114e031c6c2805d1c6e0f7c43b8a43066e1e34396888f0e321c8c1688e21113239840328131167d0026009800f0022017471b8035005e28dc3de82d10156294c434800903521a3c2548ae3111a0c3c46041a980ba003c00880131c6e28dc3df87bd14c202ac529886900121cdc42c80250c3227241688035005e06a4446855d061e310446085c115c61294445864f0c9a036c3ec41a980ba38dc00e8847018e361419487bd0e6e29840098011001e009442c87bf146e18643f8882114a621a45cf820b035217a446041a986b637fc2d3818b15ca0aa421840ab8022004c007831d1182007442380c70652017471b87bd03521a4c07487370e3228dc1688a610f7e21640128a530c32129443487f10156002440880e7041622342ae8e34863b0074423832900ba38dc3de81a90d261e04009800f0022) (q (ReplayFast.packedGroup 6 0x274c1928965075a376a0c3c09f12d625a43cf896d0c86052616a8c6c80c30d8c6ea403f807e052449e86a512e21a8c4b6822b12d6061c4ba806112e615a43cc4187807e1a944b8822b097a25aa0a4c03f045625ac1aa8149061a061c34f82a312ea12840ec82f1044718543fd41d9807e0d540c3869f12da2d9432181fb1bb619b4284822b12d6052418682a312ea128447d88c703b225cc007879d0f020b6416d896908f61f7422788670c2a2cb427385ca83b300fc0c3869f12da2d94365822b12d6052418682a312ea32e44b787870ad20c5430787190d8213742e54187829200fc0fd84b70d521e6c364897312ca396426a8836829300fc115896b096e25440a48971067e356c128414986aa25445d089fd03c62bf40b681fb118e1d4c34f896d1bb6190c2fa84c314e20c0c07e82030a5210a42ea40618f3a25a401f822b12d6158c3cd896d0c862d44111403f91f6231c0a489730f361e744b689691d26190c2d481d9007e2b445b281c70cda120c03080cd04a900fe33f8975029225cc3cd896d0f3a25a40ec88f91d26190c2d4878305b60b645a887ff12a2339425b893d007e1dd41938cf10b82249a01fc8c7030e067449380cb1ab2041c23d803e864f0d8415e83271c22379c205863f0ab20dc2193c55502ea18fc5c7860b16be25c20ecc14912e61e744b4879b12da190c7498b510ffe25442d487830cfe25d43c587850bc20d5417b85c1176e067449e8583057a11c419381d882933bec3d3881f0f4216ec4b684b70cfe20dc2ae897515ae15cc4b787190c3e1eec0ca8148903f19fc3cf8e9312ea25a43d388470b521efc3dd859b103e1a3c2a248478cfe12dc41b879f12d21b244b28e930c1613945ab8926906f25d447d88c712e23a7c391879f12d233945af861911c22f6c353885a8cff12dc3c2809f12d620dc4b682510f36254415189731596259472c8da90cfd20de04f896b0ad2197c3218b51044625cc15189710f33371c3b043ad875a19fa3b0c6430f062f84192474d833a06a22b9c55d171e1dc4634893c88a72f743b842d3961215fc4f98dac84a315a447d88c712da1e7c3cd896912e616a42a28581012e033422987ad0f52096c1dc86e515f5088e4a887850b0a01c20a4c60b0c7d04de24d8e0881871dfc348831a813707042eb8d7480e3030c4b780710f3625b4322879d12d204dc186809a826f027c4b585631e45030e4b780710f3625b4322879d0f161e1442389710d9a030c33f8679026e088c3e540c392d209cc20787cf0c16030c1d68c80818716a447d8951174236f2038c071108e25c4425896d029225bc366825105a6254431882bd018514ce0ce8363088d0b4e038809f12d615a4425896d017625ba128c071109625b404f896b0ad225bc3228aa716a225420a4c0710cfe19e44a8813712de211c4b8871b0a32212c4b686cd013e052449382510b82377c4b34251909625b46f885550bfa1e62111c51912a2027c29982231be20524493422392da25bc3668149124e17042de8798829325ac2b4896f0e3623ec50082e113ca35844118611139904de33c80c70fa2211c3a64071844625bc45389710cf225941a8809f12d615a447d88c70c961c6c5148ba105aa0b6c16c87a31e9a2db44f28d610f9e12b43ec87dd07ae20ac41b813703da365c03882a7195605242b9422392de027c4b58569044609443b042238c1625bc04f896b0ad228a4042808905a62e8420e85fd19d2088c4b448ab8d4a2e9a453c82f1742027c63c896a88431e8c2c2401b813e1bd439d860311361804210801b00391086417889b0e761bd43c387850d86204c3e282330841223e66e89188a5714ac13d8b9e911b0b242ae86a50ef61c3637a87050e1a1c52445c1d31135211e4178ba1013e25ac431884b12d225b460f896f037a1cec3c28e450f8a36ba417c7a3108d207e1eb89730ffe25443d68b410736360449341298252025a3ffc965013625d41a887ff0d9225b43218c93025a0bc2364c79b0d910bc60fd88fb118e25b46ed864318762d9433689c90a12207c178865108f6033470e47ff92ca1ffc40fc9690f3a1b223ffc965013625d42b085a90d921e6c4b68643145a190c0968d750f060b6c66a877591f61dd46cd882f03da29c2364cacb12e5107e3308f6c859f1b8c1d781c91b2104b61f48bc2815f1cac1f387bc813725944a8878b054625c40578089010a1074096825119d225bc30580d7168e25a43ce809b12e502be15189510f0a19e43e780e9015e25a43ce855e815f25bc4b888fb118e025c5848f5d12e61e6c4b680af16690a8e4a887850d9219e43e787cb083e1d04708425b85462cba12ac47b090219442eb88fb118e09546ba8daa84ab096c12a8303059e3892328c2db018a0c1a2ebc77d0f022aea2c2c0e9025a1ffa19fc97305aa0d540fd879b1bb625b43ce896911f6231c2c28d6b060e0cfc0a580c50bae19ac651866f0c9236ec6d582531c49175e4b9879d12d207ec3cd8ddb06aa0b5418380c50b0a052c4b68d6b11f6231c00786e3071e3c0c6dd81dd1b5619b22c2c79b1bb6084a23cccdb0cd619a40e084788aeb121c2c2457397062ffa2b7c0e50bad14561a0856e899f16a46de44b19966297a211c5ad0a2909b62b5826c878f027c1e343598efe2a0218bc643096105ee0be817a827f0b9c211412f8ae6) (ReplayFast.packedGroup 6 0x31c35e8a4c8ecb1f343e5840f0cf1162632a8ed08af30654289809f0ece1d940da863f0b1215e23a8c5210f051cfe29b8a390d15198e12c8e330cc5139e3c2862d0c3e36a4273471f86aa0d041ab88f311ee23bc164840d0a651bae51489e88cc7198c6b446d580ce018c30441fd86ca07f2358c649156d19fe38f8900805f1e6c3fb802f0bc615dc3518ab08c6b2514595896a81a303442c64019803219742ce44938ab2124c26d43238646022451c46158caa2c5c37d89db0d0628e4249848b01120c8c2ce45f596a2258a2e7c1950749167636186c70a7213e2209c391082a104c00440df81be036c4e54573934a1c744d145438e36263228ac9b90e3626d226ec47b0cd913261dc8d3f18f90b3652989ba81670cfc004849903e202ca133c40d06c60674299844304ce0b341408b2280bb1e6c02e87b4896712a44bb44a38cf2383c004449d8e4e2e7220cc01702990fbe3e687cb083219e2193ce450f8a2c8c00442fb8902250214ec9c712a90a1e49780cb13290a160648bb08463078c5d741d98ad2184406f859c819303245658ee083531a64142869482d30fa472b414187de1efa088c0d10221032661586cb035205042ae81d9019105060d48169064e30ac26e85b90462050416481a90c1613740b483270b721e9c11884a30f7e0f5c3dd871918561b2c3bb863716e508c630587a7013e2b4c24e41a98f4e032404f849d02d20c9c61586cb03520b1c7098df90ae506a61188a4d050d051616484b2819330ac2138e790d961e9c25181a90e7e2e0c649814109ba15740648d8f0e321eec3de869716b613240f0829d0092352454840c9985606a40a084dd0aba1e9c73c84a319261cfc0b483270d96384c2b985b701920a7426487bb028a0bea264c6cb02e218543de82fb893a1c641158770853b39e45c186eb0cfe17d466389aa8193384c06441418f4e132473c84a319261cfc0b4832718561bac36584b70b7200e4355829d05420b1c1608c47040e07840a08ac70ee1050612c85430ab6155c65380690012199c0a0815d1c950a7673c87a70946324c61586eb0d961dcc364871904e61eec3de8171180619fa0d4c1a9032a0bec14e44b38aba37b217dc3d718560b243d384a30d961ef451387190eee155c00484031a750a760d4819518560b243d384a302d20c9c73c829d0aba155c26e8045001216e45c18c931dbe26ac17d839b077611042fa83610ee90bee3d38c2b096608ac17d849c89670b24365828d043208740dc8361042612ca17dc7a70ff2128a14ecc2b05921e9c25186cb0eee1dec38c822b062a12720d4cc2b05922dcc1eb8c2b05921e9c2518169064e39e436587bd14c21c6473f8bd10eee1b5411585571226127419f8515096505a6615819d02d215cc0d484e51c260b1c17d829d15c237ea14ecc2b0d961aac3d687730d920e6c14e844485f705a42b98c2b035216f46f885571c260b1c118828780122b840da41a9833a30ac36582870cf20b0420781a90b9d0a1e3658c2b0c1605a42b987a709460a1c3dd871905f6363c70942fb8b7a156c2ae85570d56011c3b982c7058201a400481810c690a1e3d384a3185606743058a59035105a6358860b18561b2c3d38751093a0bec2ae85c104a2128c0a2c5630dd61eec3df82871556172c0b48525028a19fa3a8c60b18561b2c3d3809f0456188430e84a300120b0454d87728d63067461586cb0f4e139417d809f094608ac3588067058e1b243b98b130e320a743a8853313aa12ca358c9ed05f713742d987a71cf212743d68563165e0bec3c145cf9c721d0c2ae86ab0ee517365d484e78cf21f2a22dc1950ed2156c1d2414580921eb40a285cf0b9a116c29286b109ce237c66f4775978a12ca3a8c96f0daa25b2064c5730ac20322375c6e90db626aa364c773145e1d4235ec2c71c251aa616f8b7e8cff19fc4d586eb13d119fe36e86d51c9517d636a86eb1226107a04cc6190131132626483550e7d15ce4cc86d5132d13764c686d5131513261aa894c867f10242058008864f24cc36a893085e30b1c03442a38cf21f420bcc2a302f20052151cf4902f2005a0dac195036909466f881d99c7219e20c3c2c51bd903a607487cc807f23ec463803f12ce061c2d981d904a21e6c4b684810afe095624085b30efa19b456081c70392070464a87e515ca141c2c384c9019600ea128c03f12ce061c2d989730f5a0ee44f981d911f6231c2b08b271672276417d84730fde2b54571418d8d7a06320ecc18703b225b43cd8bdb12e507660c3857b007e259c24080cd0b663a4c2c1418792d21e744b98c03007e259c25489690f3a061c4ba8973118e23ec3cf896d1b1600fc4b3864303b2107c5e286610fde20b447c8a7104aa094416c82db03da1f740e3842e84ab25a43ce818712ea25cc47d879f12da362c01f89670cc2359c02a887316321fbc3f4835506ae00ec2d684c684a325a43cf896d0c861e744b9818712ea1e0c01f896714e2076c46388fb1b16076420f8bc512a23a7c56b896f02ba187c3308d6700aa21cc58c87f310861fbc416880711f21e1c12a80a7019e16e426084c708ea00e43ee82b319fe027479b86cb04a2224c3614255860e008c0e381ec84a3259c18080a7019e03d46238045127a0b2458f41d98e6a28d20c3c9690f3e25b43ce89730f16061c4a882a312e2)))) (q (q (ReplayFast.packedGroup 6 0xaf408288f30126024421888ff075a23bc02085c11e362a92314c903020e23dc15e810511e6023c04a85ad0b3223fc1d688ef0e9a245c66284c705aa30522ccc2bd10b903ce155858d01e6230a2c6c8b9055503ce155810711ee16141f288ff0f2217ec7118393020e041447985b101e60e1c47745858b4a041c47b810511e601bc036806b009a012402582bb0b5216b42b4890712060b541ff8c551c950ffe351881c862301fc03442ab8f0a0aac15d83ad11de0ffc1b6891b14b615a408388f7020a23cc037806d00d60134024804b0b0a392c32188d90f06245c18886a51606286a2c2c7850f1a041447981310d46241c060868287ff15a408388f705aa1b2c049809518aa243c1ff875f122d0ffe037806d00d60134024804b0de61baa1d6c10711ee0af448042ab820e23dc1f288ff057a0414479806f00da01ac02680490096077c48d82ab07361eac36582d5060606e41d68e4b0dbe199c48b814513c50eb63c2878d020a23cc342868b0d462332155c10711ee0f9447f810511e607f41b38d8883fb041c47b82bd011e024446588ee83bf1e443c284f106d9041e15e810511e6024c048810711fe16146198431120a0e6c1ce83d7123623ec173839303be07f448f82ab0f0a2ad41ff42ab820a23cc0478091065e0cdc1b283ac83fb1e8c0fe41df83be245c155835b0f46247a0efc06b00da012c0378049009a041447981db020e23fc15e858518660e7447d890512360e6c4178ab5112a017448f89071c96130c59087191226077c229c6a50aba114a155c1db06b6279415541fd865e07f419b45858b52241c08388ff057a24142cc435f87ae2172083c58506be0af408288f3011e024431488ef0dda041c05e80cb120e126c3cf84950b761632376c58514b518a62c2835f020a23cc52d8493833a0d842e086a30082115c61b849302b201a22c2c35f020a23cc2d885a90b5a23bc48389030d4630dc70943ad81ae3baa1afc06f00da01ac02680490096392c1af878b05ce23ec56f891b037a27a43228c5f0ad217b4485435f80960134035806d00de0124725835f075a161448b85a9120e23642ccc5fd1235161608288f30f8a23021d6c35f00960134035806d00de012472583d70802103419f88fb123e190c51b89170aae2b7c62f891b075a18742b4890a875b16946f888fd11dd0d7e1af891f075a100447d8adf12360f5c08288f306c228dc48b82c90b0a1c2c44887c1182d161608288f3028a296a1d6c10511e60d842c283ad1235161615e83ff020a23cc04780910f8a23bc08380cb10c6241a1d6c04b009a01ac036806f0092392c08288f311b22b7c48b88fb05921104223839b1c4606543d5855b0d96219c064435f820a0eb4479433d95be246a15ec2bd068223da15ec2bd06ae23ba180c6a114f10af608288f306a223fc0ce8301122e331438c8723123e103415e82a286030ce41a888ff020a23cc037806d00d60134024804b05921d346ea871f07ae100419f839b123e23ec3ff82d70d4208ac725890b0c86317c1bf85c90f7d0aae4898585123d077e38b8902820b0d541558093011e081c082869303be23bc2d88c0f12160d7c52d872d122607ec6c380cb10b6241a0efc2ab0c520c043df860b0122024c21888ff0c1e077c48543018126023c1558629067a246c10381050d26078c47b81db07ae1ee448288ff06c63554196890701ae168c2b485e9121504161558629067a246c3dd860b0c1e242c08288ef120a23fc0efc5e909ca3b6c52d4105809601341558629067a246c6b087bb0126023c10381df199e1d4c45980910b620d7c08280a10b321f5c34a8d5110f6190c37683010f5518a615583ff922e0d6e3918cc4867b07ec049808f067a081c6c382ab0bda2ad448588fb06b615a4607869118bd0d6e55a88fb0bda242c38282ab0b4a16c44778a8b0b5216b447f8907106e240a19ec06b00da012c0378049009a23d2155c1fb067a246c1ff88ff06b60aac3cd8d8685570ffc47f835b0556245c19e891b03f6361c38288e50f690ffe19e891b0556245c48f81fb105e212c6288d86867b0aac48b891f0126023c1aa8adf067a081c47d88f703b6105c17387a3066e241447f87ed1c990aae48f8093012a0aac48d8d5b118e2b7c473890f03b6078c47d89130caa23dc20b82e70f461d743af83370e321b2c36186c1163a08fc29b86288557247c049809507fe23fc3ae833d0e320aac47b43ff8f4e0d6c035806d009601340498091012a333c0e3875d17220cf461984310e360e7437883ff10ae220a19ec093011e0cf45544919923624161d98c329203023c04888ca91fb16dc2fe890691cf024c04a88e691eb1e6c72581c7199d0d7e047809106be041a473c6cf0ebd23961cd8c3291bb03243d448d9812602546af48cd88e2278a465c0e10209231e049808f06aa081a461c5ad120523062d888ee917316a448348af94820ac2456c9bd1d6e3ba2453c75912322772449c1950c7a219e30f87768207040c0b0810690b719540fb822b1a790ede3d687a9076e1ba43f94847858601a241bc79f0aba1a7c24a877b058e381a40fc7091c25201e085810f0b82011a3ffcdd50ff7015c51747c5859214ca3d0cda90eca18b43a280088f330674299844305862aca3bac7850ec915e63a1867917f2393c3a080090d0a15e434547698fa2) (ReplayFast.packedGroup 6 0x1b6c06847dd880e077a1a4c77f069209341ac87eb03f11f66627859e8faf08ac0fc47c5851a20623c4c20501a11d060e780d08093388c2204027804e012445343b780920eda331c0490cc51c7e0248a1684ab009c024825484b7009c024825a81bf009c02480de85a7012401382d2893b009c024849c88f3012401384788a570124013852a8e2f009c0248a90883f0124013841e8a47009c0248522871f01241c7470b804e01246b2430f80920c3a37ec049004e322a1bac02700920dd21a6c049004e0d32126c02700920932211c049004e108a227c049004e113a2b7c049004e15ba376c027009236aa007c049001d082e01380490415133e02484ce84db0124136437b80920dea375c027009234d235ac0270092342a344c0271e9518a60248cd88c2b012478345d5804e27e2184c02700920c222e6c02718c116ae0248a828b4301246484599809238922c6c0491c19152601380490a9101e6024802700f1161601385d48a63012401389ce8963009c6dd43ad804e012464e43ab809231721afc02714fd071601381c486b3009c1ac433d8092329219ac0491b350cc60138c94857b012401384b0857701240138bbc8557009c0248d028533009c0248ce0800f009c003428d804e1f7a120c0270fb108ae01387dc840b009c3eb41fd804e01244e441f9804e012435a41cf8092009c5cf41bf804e01243f141ad804e01243f84077804e012403b410780921f82082c0490fe50156024805481e701243f740e98092279a068c04915c902560248c888123009c0248bf0811f01244e6402d8b823b92015c7a30e7603a2014c049004e16b4254887c804f3cac46980290b5a233c2d28027005600b4538869911b6190424a808f1c1100a604a8029005a17a425288d2804f00ac01680f301a216a446985ad119e1a7c3518027012103ce53888da81a308ac04ac8d70ad235ea048c22b11ae15a401480910d462054467409191c61e7c11588d70ad21ab424a8d7b0b4a16c445d85ff01221a2c3c980938cb2195c0684091805a1bf45b688de804f06e4013408f8f121e4c46d8689011e04bc2d488d2811f06e446d81cf004f22fc015802706aa0812037c5a912ad01b64988b0112b501ae1208239026a04ac2768068809b0cdc1988365037d012e3018080809303cc0ed804b009a01ac036806f0092024c4f48b210122245c0498095123e023c47f859907ae03cc15e8c33073606cc083833503f20e443c88e48811f247c025804d00d601b40378049011e392c07981db080e130c38c87cd0b0a0aac1d6409580960134035806d00de01240478e4b13d2191407981db020e23dc15e88fb05ba302c3c185690575024e15e804b009a01ac036806f0092023c72580f303b6041c47b84c30e32024c47d8c0b14ca247c15d83d70f9a185419e4093857a03cc0ed810711ee163404988ff00960134035806d00de01240478e4b01e6076c26187190122245c08388a503f236fc0828095123504161e18bf4812b2b84025804d00d601b40378049011e392c07981db09861c6408383350122245c42f85310ded024e025804d00d601b40378049011e392c15e80f303b6130c38c8107066a024448b88f7175e30cc2cc88fb07360f5c42f86f512310246025804d00d601b40378049011e392c04980950ebe1b2c366891300960134035806d00de01240478e4b198a1c6407981db020e2f3448f83350d861e3432e82990f99023e0798107011e245c0488105122619546628719066a1b0a082c08f122e3b5407940918d96023c48b8093012a1d7a047c2bd035a23fc04787051231023e0d688ff011e241c3cf810511e61a840798107057a024c04881fd123e2dd414641fd835a07f2146c28d0cf2393c1d581f8835b023c483810511e61a840798107059217f41af891f0b4229345e8828d1b3e10440fc81ad0af11686047881f120d0d7e0478907020a23cc35082c90bfa246c07981db020e23dc15e835f0d96227c0cd87ab073611142c6c3d7197d116e5c387aa86bf041447982c901e6041c47b8bd1145e1dec38c8d9f08b6275447d408f8af6041447986a101e6076c08388f7057a023c048835f11fe0b2453c858d181623ec7118dfb0b5623ba2c6c10511e615ec1af88ff0592247c15d81b51096240c48d85b3165e1eb41cd8dfb019623ba1afc0f303b6041c47b82bd175e21741af88fb07ae1634251891e875706b434240f381e60cf61d5890283fb0d7c47f41b58d4a15745d38b8f028a0b243a0800900ae06d2079c1fd01e60cf21afc10711ee0af41af433d91fe041c47b82bd067a247c1afc3e510b90cf647f833d057a0d7c40944a38b9a2ea43a084a2867b23fc48b810711ee024c04a859907b20f9447d891f0eba1c641f741fd81e6024c04a833d11f607f448b875d0e321c8c484891e83fb0414479835b11de16c40fe435b85920d6a19ec33d01e6024c04a85a1122e1d7438c87230eca247a2d0c105111a23ca079c0f30756240c2d0891f0576185647d8569013e041c47b82dd0f0a04144798a290f06244c321890f0d46185419e45a1820e16821d5c5ad075505fe0208367033a0e1c625817f1c260b0c1e640f381e60f5c314859911fd18a60798107080e1e921adc3671b4d03ce15e810511e6024c04880f30c520eb42c2835b122e10c447f8be30f790eb6314810711ee)) (q (ReplayFast.packedGroup 6 0x243458195099a0844107843e80d708fc11c806b001213ac08c8310835718bc3e841678f460c9a040c60100971f041b884410336211a00ec01d06120d541ab89a7128a24bc301889b0c020f24040401d803a269c0258167134a155c14781ba8097012c00e89a9035626944d383d715be25ac3df8a610802182c4ac8b89184a06742b8863f0b7a1b520d5c01d134e06ac5bd401d803a059c42d89a482cf012c2ca401d809626a41eb801d067e256416a828f12d60f841cd87c10ab626941828bcb1a5231cc5308b8902861e240b343e1946e269443182d513fa251442b863c851f100c1f0401d8aae15542968553134a26243e08bd3134635dc00e88b113421e1c4ca86c1090213fa025c775081a101c208840f12b225ac004828f037a268c21a89a51d2a2514206895907ae226c30089ff0792012c49744358aae216a0d5c43503561dd4203896b0cfe0a3e56f89a6835726a40d5828f00b22692147c28f0aae1dbc3b68009140a10140dd89a6835710d414783d7035626942a389a10c762dbc4d3463b8c7626a43ba867f8e9e1ed231dc9a517a6268c00e87871802165e161889a8a8f1c142a381ab134a16561eb8a37135115c616a87db1c2626544708bdb1a5215c20d5c1ab051e19e470189a883570b1c21c8437084e18fc31d8e13134e26542a38adf12d610040d589588a8f101c0dd451f96b625121eec20b0e6e34b43de435f83361bda0f7c76b12b104462df86a5022106460c881ee868b1b7c17fc66b05fe1eaa184c33906a225ec1a0895906ae24bc56f896b08021eb40ce839b088506ee56f896a82bf0b246ea4137959607544bd82c90bba0e945178008824f1a8c32a813681471e8c21083c6804b109c1b7802515de028c1ee883b07b20f6c4d489590842268c0dd82af16da2794256819f09ad028e1ce8351085a0b5c1828147004a34742158b7915de0df45a981a102be028c13a82eb024e205c40c8827020e06b40e585470cfd00964d2836f004906ee1b781bb004a26920ddc36f084e20ec4d483d912b21e8c1ce82d706a20d140fd8459148a3b344d38aef18fe10cc2108ae90376051c4d185e50da217f41848994868b0dbc213883b13520f644ac87a3073a0b5c1a8830515be269c57784330842051c4d18ae90da2198c146c5fd15c62652012c28d004a0a661a8896b05ae0e741828427135220ec30c842b085a2d4c0a3835f014633e2012c96b15be269c3058351084e009400d895913462454325859518bd0a364b58adf134e0d4416b839d060a2bbc2138a891352006c41789a312b217945d7891515e20d140cf80e3028e27d41468820804b1e8c3e78a0d004908b6327822a83570b542d4887913520b546ec8bc517b608b40f481ab13e60a620d5c97b135206ac4a282d51bb22f6c39a8c930a3e29843be83d715a224bc3a689a50d4e16ac3ae422d93520b546ec8bc517b60fac2b841ab85aa37645e28bdb15be1f8c0f18b8b07d607f4412822d13e606ac14c43ed9dde0fb42cb824d0e4a0d22424c09f0f421d5656189a28dfb1bf404f897b0e0b212c4d346fd930a212c4de46bb9342027c4d843bd820e1c7c42487a907790c6607283190d7305c45a3468194ae15c60e7812901a111de3cf865908ed159e03b8e528a4b190c53881a909ad024e2df80928007000c23344bb8eaa12740b1c42b02c610ca081cb57132903c64ca80cb01e226841ab877d0f0215942b3857118220c1c1dc8103134a1a0423e84bb0dfa1a844a244bb837211c423e868701e6015436586f3045621ac4d181a10d721aec29281728207265406583570f020c1c2b883b91822159c2b2877d0b661a9c34080e901e608ac0cf86990d2e12ec081849c8d03265406585b307a2160a31ec2c9125e0d5c14389950aba26242ab855b0f821c1431e8445067e256416a8989132a03c45ae89a103721a843cd86808e0b1b2c37a8705134637a44d048b383c62442453c18b08651dae497876b12d522763c284a28997103c2088009086a015c2654895832a384c2fd82c70749222e03b884290fb15742dd8e390cf2384c31f82c7032a293400440438d3e12542dd855d1c26136c0e980428223044415f800890cf1e7c691485d91162c5a42dccb51135215e1648dfa906f01f444e8a1c903b1a841648e8f17a1204e0e98cf2885f10bc22747dd819624ca3c9c0a10631044e0c980eb0225119e2338486824b028c0a181248f1329740fe47619596254a09ac13507251ca62418b388c5306fc43945518a9a015443944638cae118c3414491904a07f2244c14f02f10f3606280cd0f11099620883cc832f34ac31440d381a6065a003c77f05b20b6c336800717dd024e24a8e5d0f26024a0cbc367032d087638c8a7484371b7c3b040938f3e024a0f7c0eb110d04460208365092201a46c68489043607bc01881108437086c132821c892312442a884da8cfb0d9422b45cf9d120a8a0ebc7770aae156c2e780088033019c16382390032075a297c72903f9106646a867c82f7027c3ee8ec7072205ec20c44d783f220b40f6446780aa21820c1c18314d5083624a84d709b614bc10684671c11200608288810de11076366897c804b107401247f3839e33223f8c69f19e51fbe3918a410eb11fb60448361067e20023f1c1c30772084a3f0c5b112611f7e1a0895c8dbb130c4d846db8dba) (q (ReplayFast.packedGroup 6 0x2943c942998efa374a148cd210f050a3616d822a82f7218c3ce83c31162101c3da88a10c0a181c131817a850f0a0c38b425581b20eb20c3c3f514d903c60a78014811f16cc1a88aff019a1e042c04025890209541bc4017811e269c00b897b004a25ac07889a100cb1e6c03240f1802e25ec1a880f1030e16a42b082cf050335d4169427989060caa136c16d0d7108862bf80cd0cce0d320c3c08f030d084619881ef8f0606ee16d86ed04ae160a0c3c9a70376061c4ac89a5105e26a400b80f112f607bc1f383e9107606dc4d085610b5209746ba81f9101e084407a8b09018a039c11584ab0b3d08460788b41125d07be00b89a5030e256441789a912f633540f7801712f626940c38959105e26a409687bd0f7e0a6455a81b71342005c4bd80f1134a16a46ff87190af6289c41b82bb14e2268c4a284531c3d07be00b89a5030e256441789a914c225ec09680f10b5237fc2b087bf0f7a0a640db89a11aea135c41b82ba83bf227455a418785aa005c4bd8347134a03c4012896b011e269c0db89a1030e26242d9848115fe09542bf4187802e25ec012896b156a1e1425189a907ca06dc4d082d5068e03c42ae81df16f2158444d87b305a6061c1a1894483bf16a407841bb802e0d444bd41738e46295425489d70d36193c26b4137839e3024298411d8472384a08cc26d16a1040e351881281e326542fe89a70f5a005c4ca85fd134e0ecc4bd408f802e2b2c4bd405987b20162040c23f0caa226202cc2dd07462ebc626837d03b6088200ec2e7082600662448398802f006400b89a8803301643058019134a007438c87b70f9219e413982910e8e268c047892f0b62352c25680810c621112040c4270736301437e89a1121a0202047c01d00b219e43a389a30c960a443e48719033a14cc223895906ce147a02cc017135201641a08aa712b102063668d0d160a1c1c0b9850110d62afc422886d05621d6c25c854c80b300644d280171352007438c842700b2268432184c314ea01844d184d510d225640ae8d61095a0b541fb808e80c3343448686cd160a1adc3ac831717ee20c40b94059803a005c4d48019134a212c4d38adf12d601643a287470012057438c838912b209344a28bf305aa35844708c0300c226242d689d713ee12a43be859b0ade1bac3728cc280c3005c4d4884b134e00644d2884900c2176c2dd85c1020624ba030c84b134e00644d288e107fe265458486a70799016642589a700321d544d24017803a00644d28081134e1ea436789a30dbe268432a81bb00b21b94373806102322b840788e130bfe17ec3cf82391d0a0e542ce85391472005c43f8ca9010a065471783a481e324bc4ca82870b6e16042b280f10b0e2f6c2334119803a00644d28081134e1ea436789a30dbe26840dd805900c206745708655088a110c1488367050238bc36a8e850f3e14e451c8ca8810302040ce892f0bfa265414385b707a21602040c0610032269400e8081128a18d41b6861310961e1c4d0889b121a268c1ae8e850a720a3a040c01d0e32226c1e482c316ee1112030c6cb0f52269c00c89a5003a1c6421380610336171c38789a31342243459b8bd30e961d64661817104f2222c45740618d961ea44d38019134a180c44d85c7023a268c1eb8bd28033006438689a7159e006603089a7010226240a2855d15be25ac09b81191c260b1c1df87a90ef61a7c00c80c8826f02044c4855d003a1c6427285c104a2182c3dd89a88233265449783d116ad01860408989028a25142ae85fd113626541e482c70ef61a7c4d08643038e0d5400e87190bae2d5c5ad892f00c22562040c0811342190c563801c815b0b2418040818102268c564801c8103197c3a9801d084e1abc6b686550c3e269c0ca8adf12d610143d6839b07760ee41de8443088a23c427e876705920b1c09b806908761a1200ec01d0102269408c89a703be02b440e81ef13461bcc32a8adf12d623c442f86c111aa01ac1c9878b029a271434542038aba1a7c3b841ef83de007404089a503be02b440e89450232269c2138adf12d604ac4d487d1054638e431b85dc8257331c3258c931716289c59681710e2d02b608c89a711ba04644d3801d010226944d080ad15be25ac0ef830903de217c108823f0472155c2ad81d7001201a415082c90256251431381c70406078c4ac42118ee21ddc16486aa83df046456789a6815b077c04089a50232269c184801d0aba2e3c4a281c715be32e44b589a311e207bc4d480ad0cc2362c108828d088a0a841018acf03b623c442f81e312b20b9c313806b0d821e3432d8f49066d0a3608c89a7010226945c7855d061200740ce819b032a24bc37b800900421ddc6c7851901d210f403481f503fa13ac5e288a312b21e343ca832e84230b042ee835f0eed07be3e88b550545077e1cd81190f5a269a08cc01d0102269467b885b023222443b68be4823328143b78710810300743a98119134e02044d181ef06de077c4258765134226a432286cd0ae619ac58287bb0382072451b8bbf142609fc29141ef92d60b5c0408119134e212c73c828c810304644d38753003a06f43ba89a9042218d4040836106ce07ba108c119134e06f43c3820f8c36226a08cc755003a2b7c4b588a50f521b2c36f89a10caa1b04361823f0f5a0e6c03583930f16053423184f3138a) (ReplayFast.packedGroup 6 0x3c424a80b912f21294177858281e303c44be8679043a044216fc77d0f0215a428d834d092a03c60788984859f155426984db0a7a12bc61e86a312fa190c08887810ad208d428d411192fa190c0788985163a3bf2078c97d14ee260204fc9bf06ae24a42e0833918a601040898981093e0b3c17082df09a62d842aa8009013e044407842e18ad2164c5af82d085bf0b3c24a897d08e2190c33682f50f050b3e62983571252127c2e080b912f21584167864312fa03045b042cf8a3602e44bc856105ee1602078c0f1130902263be8088856f22bc15b42cb85b20c3a15fc7a3078d06d620081b485770aec1c942b980c639a214ec5c50c550a4e2e28608802b171400a413b8b8a13e200bc13b002d0a2e2ef8016826704cc00b41398272005a142c621002d092e30e8016848b17bc00b423b8bda005a11bc5eb002d08d62f48016846713d400b423189ee005a0fbc4ef002d02263bf808882ff16fc0bf406d8fc201b20f8c84b0af106d61b1828a81670d8405941b38cbe0a120d8c351059d06be4f08b4e832f1a84329402d805a134205bc2e7016d05f63cd8aea82f3102455c40a383be028a069c5bf01a5059603382b8822310844df4059937e314c1ab89291302027c2e0833900b210844c2405983e226046a7811112f2129434a8b5f01ae190c307832d12fa016400b4111824e03c62fe887681db2db44bf409f92fe2db44df8c5312fe192c0f88273061a0ce40768985013e005c58385691df903b6256864b165a289c30c859318be1c5a035c6a5057e0104089855d1436002429e8771190a087c37a871480bf1a9415f811080b307dc6d0402b9dde254200dc06b0e76027c00b802b010e017c1af801b12ca25f4078895280371cec035802b010e006c02f835f054601644b9896107b20d1c07682310aba22ac4a640598e7601ac015805f06be1abc02c802b0e76017c1af80ef95be254202cc2a304e6027c00b87b70ea60d1c02c896d0ad2190c077855d115624f40f18b5b1a0229c42948739076e222200dc08703be006a044c6470c921baa02fc73b00d600ac04383d70112143c00d80ed0aba027c00b816512e625444b2896d0ad2190c02f878305be0b843d48da30d961ba40688771040a1a94255893d189e22ca0b2c06b0056021c1eb80890a1e006c04f80170ad20f1416e831d05ba291462a89ae82a31a9402085c1188103b604f8017137e03b40a8856901dd05463bf8643131616b40a7ca25032d03be077829d12cd03be2d684a90fb103b607780f512b6254c25a8859138225444aa8643085a12a463680ed102a29c40b282e50c1a333430a40f185ba34ba077c34b0ad23c24077895b12a612d44a8892512aa190c21684a901da31b440a816501f629c4358860d05ca149458d809481df3c240778b3d12da183416e819681df190c3c184a705ba0c4c40a896681db2b6414e4089810e00ac3118aaf03be146404f8017137e02243b0896081130b540cb40878112021c713887c810f021c39d87650f8e0224272840707ae01ac01587b70a422e8462a8eaa8113022404380c70aae1cec3b287c7080e01ac27381bd0f1a00ac3db86ab0ee21de412586f7086e10e431f8e1302b22e8462885a50a42170c40380d7184e34643c14089810e031c2ab873b0eca1f1c0da82c9149a1bdc37c819b0c7e132c70988570b85021e39d82a31e6a3264160844500ae18bc71c40859e120bb2035c73b013e195437980850d82021c5f484e700d63cd429b8a3911d101ae39d80870eca01ac27386550de61b041018aad0f8e1da428540878caa1cec37986c1010a027c16585571472021c6b8867900121f2c20d87851559021e39d86f3010a0b2c2ab86550d82027c2ad846b09f2080c01587cd06be1f4415187850c1618cc1198087064e1a843db85211db62b6461a406b810a1cec37982bb0caa1b04035809f080e2fa479a8d57099a1cfa043c6f30caa1a141918d1a810b1bcc2c4401d810e0214044841705ce027c1b28ce9052e0072043c679071100663d184a301da1acc17384170f46006419b81b3052609140d78beb010e11842a089ee81db0e6c3d680868033105c173809f01da00641c840ed85ce027c20b80ed01de0a5c1b240ef9b320914031817881db105c173809f01de08ec07640ef9cbe03c2076c679154e08d404f841701de03ac07640ef8f46128c33c8b1d046e03ba043c365082e0b9c04383a3029e11446cc414f813e05e4031814f17821aca043c087082e0b9c3d1809f01e206c40a8833681e30e44078839882a30b9c04f841706222c1c0438235052e03bc1b180ed862e054400a8a6e810f021c076818114422c72076c41705ce1e8c19b83a3163a03b40be8d3687471e8c1738417066e076c4da871914910e5620c8686809b03ac0264135829a04d21c9c6c300d61b021b8c16d01210db633c87d286cb1e8c5f6435f8b9e128a0aac7430011044602086a506ca027c2ae85c10cf2044c31f84db02aa144c0888608841b16fc10640138026263a1a6c09f002d06be0d78f4e86871244114432f936626b4195c56901750c9e36089c509da308c034431782b60f52188c1b1003206ca184c3511bb909c6162827086031c8470242d3838e32dc5b8830302960e3a15dc65d12390ac619a82db07ed069628485a0800b07b40d2800515f10a8606580e6814b))))) (q (q (q (ReplayFast.packedGroup 6 0x36400983e507ce0fa439183970bfa3b6c03b898b0ac2190c5168d61074707e41468ae280ef3b6c35787a708d2295403b8881165205cc254877f1676169c1cccc7f0de10e5e2fe89871bbe265a12fc7190d861b0428585e304be226a19dc33b0f790e4e2a8875c870715342a4875e86771c8c06cc5fd01b20cec1bac31504750cee4cd87b91dd90366166823a8027004c06c89b71d0228fa06cc0d91dc505863088161168d03662fe8013061e1c7436281f31cda1c7406c430f93020c3c51f89ba802300444cb86450cd607240e0810080270194009431383fa0314120408f930204b44af833b05aa061c35480e30bca1f5a012c47309c6345a009c36f0bfa3abc18980130c8a25fc4c68999011e0092189ceaf12fa26ac4c589ad132e32f406ccd15025a0974057808f1e9a1d02009c0d9002604f42408e7281b319ac0e481c101b204044c68ac11331040659b8bd30e3a330c0b8831281b33bc44cd40bf817e0364080436595a62632146c2d905190ace5bc82b286bf0484688435187b6343a1a5c2d70225002e4b8800b13650d1e4d5870114510d0e1d8838e866f127c29243339aea0ac200bc0170272187a196c60f1e010c9e3c78a29136d0c8e0b9830e863b183c28b4185882a061202cc35100b10c5e4d889b70656258a189c18914250c461728377141e138c27087d6861f26ec1ef897085ef1e042e842f185e225fc00f898085e3183c5298a891d02007c4b842ef8d7a14ca174c64518be25d2170c78f18a902360b8808c85bf029406742318ac6356200bc133046222a400b42318462196c360429382ea075a0acc34d008206742e084571896056414986250ab237c2093c12701690b462b18d2b0ae90a2e11c8e85051e0a2c76342c5847e1d1c36141eb97e607ac326822a83d72fcc34b869503d60dd2148c7db0f7607143de426f833a098c1478247077e1262131c2330572091a0aac72b0a5d012e1a0804a822b09745e281fc81df0b245e88a2f02a9012e131896118a2012c08a895f137e0b2478c83391baa02b4077426398a204544af89bf05923c6419c8cf71ba9045678c89bf033a012c19c811512c6212c4b08adf12a2101c5708442822b28dc02589bf10960f5c78c89bf067206742218ae112c103be71180ee81070efc709404b9e3226fc19c8115033a012c1eb844280973c644df811518a2012c2cb8dfa8097020c75e87bf01063af430c82631e3e020c75e804b11d63c144b08d8b18a207ec4df84270f7a1cac53081cf107a07f436f82b70ebe152c07483bb0f55027e44582b6810726fc041896104c63c7c08a8f051e320ce40ce8443080e027a041c2631e3e04547828f19137e0ce43d3819d0886101c04183a912a1098e78c8339022a26fc0af8c50822b26fc1cd8cf70f5a258204fcba10c861e0c02588eb137e31c44588c1d0fbd020e4f8896080973c646288041137e0ce40ce85c104c6045404185590096027c22182c302ae388c1e942639e3231444df833900821704552819d07c617046f840838b820ce46288041137e06740418aa482070d5439940b58bfa1a8c24d85bb1c120a4424d85bb10ce11dc3ca8657016a384c081826304de1b2c1cb82e9058a26f4167c4bd04690b167098acf02050a461a6856905a20834162829105be007469d82cf14510a4616a8a29126603842d8829085bf38f43d442d1841a0b141ab8f19126624d400e86cf18421782106c6a300820832167c2d7158625c2162c34d136a15a4514829b85aa0b5c14bc961003a25ca13fc7d5137509f6255820484e32cbc11d4247846e0914034421f913618c4317885b058e14fc19f8444843b08dc12282f1145e1dec1478710843315745a641e78d420b240ca8a790749011642b86a105922fa402286c9053608620e8c569146100163258b2117e6324c0f38004833319645d5418984fe0d0a0b3c79f0cae123c3414141930210744bf413d8022266a089c7830ad20d32088c64b0e5e28d2049c6a1058a07443b9809303a609c2049c297048d010e02185ff113e024a021c0431c261c243f840ed8ac61eba054c0e50691027e19c8b851e3101ae1ab85e115be24da02fc7590a0e1d7202cc9bf18a60d5c4948059013e0d541a08339015225dc3528041042e17042ae8c410a7a01ac10f805f130a03b470980b91a3e25e2076c5191252085c29a853d0c1e08d405c89790ac2186449485c1013e35442cf897f01ae039c44386410332228a054c9bf06aa0d5c02c8c531252027c2d6875301522614076877d192606a409b80f18c320502076c5ad15b220543d8816f146604da073c6990352135c000861481530d343d1801b0ad2128c786409f893e085c259405980b225dc2548339137e0d04629835506ae01644bb80a904e62604076809f1a9a2054305816f031205cc4c240a9930230742d6897f013e353440a80a90012039c30b8a2505a1039e0b7892901ce275c34d864f03b6135c72182830f7a2612054c0d702de146405487e50076131423880e713ae29d434d864f12fa076c26b832d04ee0a0c3ac87bd0d9626143d18745160e0ccc3c5813c81cf1c643918167130902a606b87f5039e039c39382db01521a6c0ed827d05060cb41c187bd12ca105c4c2409f8efa15a434a834d0e46261202cc3571252314c4df8339013e01642e0804102260024167847105be) (ReplayFast.packedGroup 6 0x23e55a87870f7a1c64710889a80fb1c641018796801b004400686f500fa02263cd81b70caa1fdc5dc889b04760984135857d0d8e15dc09d407d809617f403e8295174207cc4c2899f136214844b18b790b520c6462d808880fb17f403e899f13622df44b1407d8022003455a878b0392007e1eb801586ba226a006c011002a012c0db85fd0212004400a81b7052a17f477c87bf001a007c76140158bfa005411d860f1ee1014e4cc8645132d007e288832d073a0af200ac99f1362258c79089b6802700547b7401180b2004400984b70bfa007c4c2899f137616a406c8975011e08ec51280fb129e0abc029814702c22cec6ca805f05a601f42a683db0c5103ee3518b1703722bb2029c7270b522894157814702c2073c40d886d0282014c1cf8383086609640c58209055a03ec34984a4828303440be82811721023e00f80d912ea17f44cf85a90a4226ec4c2808f061a004c25b89b704fe192c4f28a29145a35847a682e305ca050412082a7055e369206cc5fd003e267c2d489bb130a023c008865f002612dc3d3823b01b21abc0d88a250e3235840d3894f055e2cec6ca805f0a9a21bc4388835051a0e620d3c6a310b903664cf8521047616a44dd84b7136e09fc5148d6113ca28947a680d9028105f67008550828316a402f875d05a615346ff886d04da0a0c0e740d9834e0c3415382af03da20ac16d8240803f007c18e823a815f097c3df401f802203642fe817d028202bc65d897f130225942b0825d003e2f4c15588330c9628a46b0837715f102be0be82f102fa17f40a0830f0ac2097409680af03fa20944198385147e01ec740864b1452358434b8f4d15f2069c114417d80ca0042047c04b0022004c047817d041e26144b182430d46282a121c97515322c5a107c17d03e70a540e4ca53047505f6008808f0d5e197c00984b70bfa1e9c11d817d130a267c4dd89630b520b5457f8319170228940e7886d10f606c438c868905021bc42a68f3a83631954107418985aa16a42a28d2b0c9e1bfc115417d847612f470c82cc811f17f40478979140e25fa084c9b70a42258c6588974811f17f404789b7133e26ec29089630b521f543258b6d0d2e28b458a8bf306f604242fb8ce3066904264b183690d69023e2fe838502fa023c0848cef0ac2358430b8a37015e3dec0fc828d145105f61c2817c811f26cc74c8ce5011d05560b88286811325d42d48985052a258c6ff82dd01122b8a0a3c3a10866051c584401180223d0400885fd136226ec4c2801303121b744cf85a91a1a190c2908a2d096e05541538ccd07620b4a0c4c7270c86267c2d4852119ba06c40aac99f0b5214845718d7502aa095c121416184da05842184011831200442fe81c903e625e44c0897d017225942b086b118e602643218a75066a0b9428d41f383e63b743de41f38d5e214c2fe82a103e5072645b8d4f031200442fe8cfd0d5e04b428b860f0c2e1c8c2b089710d621cdc32181fd0f0620cc172833503920902169c05f072509e60fe81cf01d20e3c13c42a182120c540578a5503fa20cc0fc86430ac235d43c182b1051a072623d845f0cd2140c274418986de17f40c4897912fa02e46a786430986324c0cfc5610f7a02642a28286831306240cf822103910a062848b38844316a46b081090ac2097405781fd03f20a343c1864f13e609020f6c1a703d907260cf81890bfa265c0848bdf03921a5204ec1cf05a6135c04e834319fd07263dd80af035b164c199419f8e4606262fe899b135a3a640c481090c861a5466a8332831326b42d48cdd1aea04b439b8643056206b42a28783094a204458482db054105062fc81f28023004400985fd028226dc4d8852105d105060cf84b7044207244bf8141031107260e4899912de3a0402c839d0f7e183c12fc2bd00f5072611084b7039108864d98e991ded07263668188833f25f465e8aa083131c743dd8b050eae1474282854d10da38fc1788abf0be504f616c84d68203191c1e640cd81360402008c0130bfa004406689b713761b344d840cd8bfa004c0088059027a050425b8189033e16a44d58cbd0da61b44084825d015e392c0fe81cf1bfa2bfc066880b10da0c2c16c854d1b2a072a0cfc5610b521b3437186e104420974057812d13d106262b085a9136626b4030c6d9050100461b784b71cf200444c289b7133e26ec4d885210faa3d042d48ea5098619ac447819f03922fdc12f4011870a39e40c48759002225f44d5830102122f4c34a869700b20ac42148cfe80230e1418a8e79002201844bf4189870a39e44d9899b135a33945718a1d0f760b640e4861910ca0624513425f98d6055623d85a905b60a3437681f904da37fa008c155002216a42b087590eae04241538e0104bd0046008899882ab17e40d8812d02aa2c2406680c508f1097e44787f2849f182c515417d952e255a03bc783049e287a009c0770bfa267c4c98521002611c41bc4013802605f432a86fb0f361a0c356887f113505f603b85fd0162267c4c985b30a4215fa03bc01300ee25dc191825f06760a544b283f3130231cc18685fd02fa25dc35681fb02e50cee009807712ee0364191425f8caa1bec2fe825f0f790c8e2fe89791a8625f203bc01300ee0cec1f283e707be0fa42fe80d902fa259c19181fb0d59036611d83150caa1c6410740778676)) (q (ReplayFast.packedGroup 6 0x2544ae40b1810a00340ce80fb0b5202c207dc00d033a06c4058c957012b0d8c398408580f202144a1856300f22d5c491408580f2040c0588085135626644b78933038e0b5c5ae40858162021449689310bce249a042c0b101f601e40818753010a3bd425b88c90c8a071c0d8866d0cd625a436b82d715ea323c69380f2810b01e40818a23119219140068427038e06c404a866d130e2bd423f8084816302c44cc8df9126502c6058892d12623bd40d840b18162256c4ab85b7036102c605880fb932e158c5ab8996816301e4081875301623bd425b800d112e045c322800d06de109c3d381b1038e19ac36b800f01f6001a058c36f00f2040c51180959192191400684270f4e06c40e3866d130e19ac2c58c4708fe11d413b82b5001e0a344204085820a00e44218d6e80f300344258079005e021411d8569012a042418b4095801a2234431808702c202c203cc02f010a20bc03c823b0ad200bc4db81c9012904260ef8f24810b00bc0068109111a058411d85690c1e02120b0c161001904260bd81b7005e0034446823b021215a473c81c9015626344b381a71315072600683610786100454f41b780f200ba0bdc00d02f3218c017416199ee215a0a1c563140102c64cf80b1046224e203cc00d037a1e2c3c286f505920d840bc80710c3e292c0044071832a102c223405d851e1112017c00d109600bc3db805d00f239e415f807105ae050a03cc00d005e135402ec02f069a06dc03c802f036e39e43db817b00ba14845a8806e80f30cbc4af405d805e06dc73c800d069a1edc290807900ba2e840b041b7801a06f43c287750c5a21a20bdc02f001a22c40bd8ba11cf2044a001c0030b99068e74c8f3c82ef195414582330571048606b81db0ce5046e1ab892c81ef0d4c49940cd83b21c5a060c6cd0e96033202ec05d132d005600681bd0f160a3c00a402f801a212c01740b783f2028e4f9822a80cb3d544af405d933200dc738402f8bfa003401781bd0f0a1e2c02e85211362019405182e080cb190c2fa405d805e17f4032800d037a1e143c5805d014626b474c864318be25c2051c00d0786100444b80b7101a23c41b18361047e07d4760405d80ba019625e823a80bb26b44af8e991ea900be2fe8e79005e14844d889b70bea26ec0068c5f121a25d44a78361016d00be1c283748023212c006c011001a1084032800d005e1edc2fe80710a420b5c2d48a291331004603280a30f3600341a6805d1772004400681b7005d019603280a2811f023c4f987c4805f003402c80a3069a17f401789790ac6019402e896507360b5c3c18a2918fa25fc0dc80c081b30b6416b877f144a0ac40fc85670d3220b463b81ec805f003401787a308420364006834d0ac6028c032807105ae01741cd805902ee1e0c0a38303060a0d7c0d180c502420f5c1ed87cf0c160cd468f40d9801a028c032842100e20b5c3db85fd13321484514402f81ee00ba008c6fb0caa004444d874504c2036207bc00d069a158c051805d073601945d0805902ee1e0c0a38303060a068c0dc80c50c9603dc060c0c10bc503de0068059014601741cd834d00ca2e840388f33024100be051800d00ba0e6c1a68065174201642fe895712d22344109830507b2250c0dc802f06fa0dfc22e80a515e22664113811b01ee048209dc28110020ebc609412186fe04841be842d0856062c13a881b0ffa0814647813a803f051c00f4141828e05046ba81ee837734ac116878282831dfc39483091aea191c1e68299060d028e00681410842028c03882d71cf21edc0a1c5fd0ea1050600687b70bfa05040dd81430a4216a45ef8c5f12d106ee0a0800d036f1edc2fe8521029f16a40924141801a01641a687b70bfa05040a18ba10a421e0c321895b0716053a0b0cbdf0f05050e1c687851bca0fbc33c886908362fe20a0ce79001a0d343db85fd0a4205040ef8f22828339e40928079828e1e0c38082d505b6391c03c4125933219944ab40af873a02ba047c563011d04465968a2719aa05c457182d90562354200fc01f0e96191404d83310f060b6c376858305fa39d2047c581024a2aaa044c3ab1889007e585816080231bec3fb815b0caa1b0c36082610a1a01a2006c5fd001a267c2d485fd0022044400680891362267c35787530f4e08ec39481470e161684124889a801b00440068111003e16a404740a789ba113a00fc011001a04440478089003e029c4be8c6312c9029e008800d0222007c04780890d5e08ec1118cd5094207f441280a707be04ee16b839d1b062bba053c56312da35d409d408f811e022637a8088811f17f402c89790d5e265c5ef801f12d20f7c16b839d15de2a2462f883716a60df418281c1014e17240a182ea803f0b9c00f808e822317f40a0899f002206ec11d8563036e0c9a04ac78f14510096088864b0ac612a401288c51f1e184404a41bb828217f44cf85a9028226c44db86450bfa267c7a0874b0476158c5148147013606ea0d8c1c70ac6191463582d905b61d2c33681470dd905060088141047606dc19641a78e5a183c3c186b10f860fc41f98310828308ec2fe81410ac639e43c182d902fa16a42b1813b8e5204ea0bec6bf062905863a580d0828f158c6f941418cf60c5209dc89b04e215fc124847b0799042676d87f9130d03ee27182f681b31b1c09d826b0aed) (q (ReplayFast.packedGroup 6 0x303c11a405580aa326c2d04089801a190c4de88f91d6e22b43dd87bd1a7205c41584085801a1e0c62f82d5052d01ee1a6834b12e600740a4896080ab0e9c22c404f85221d72020c60f104500ee006898312e63a3416b839d00f62a24028816904f614ac41e82b28043013c0e182a918fe0c2c21982db0316201406740118336004200fc2c10011005e2b181ba80070034001801f132e26744cd89d30dbe25e45ef8cb7002e250a00fc00d003e30bc001801f0042016401d800d069a158c4dc89831a1a0102010c00d004237044e98877130900860068059117a26e44de802100f6030415040419942050201dc0590149007e00680030076007c4d789ad0082012c21088ec808300344d7834d0ac61ea43d680c90dca1b9c1dd842101e606244ad401f801a00ec1a68563003e0ce4025810306ae108400e840d1cf21e64055401f800600ec00f8b6f0c8619d404d401f8c86003400f84210a8a258200fc00d003e26d201dc00d084e000c0208055135e262c4d689b10b6622dc5af8bdb15be238435387bd01e6041408380e902e21fa442a8821031a01e41fc833d038a392c0f584c7076a00ec1a080be80f31ef403bc2831e7101560428041801a000c21384b7008201544d789ad13622b7c5ed88e10d4e22dc51b80e90f7605c44278075022a0fe203ac07514820b4a020c00d0006012c081835710ea17040ce8191070e010433e80d7017a15842d482150b06127c23884d30aaa156400480b300d2055c3f64055884e0294010c00d117a26e44de84c30f7a3ba43dd86431a1a23e40b8852704f202246598716802f00dc5e7401584ca03ba001c003132e2f7c00b8015001a26744c38c931b1603c4601841e802f000c5ef8055132e005c00ac99f0036005200bc00d133a00843308d8b002e300c06885b10596175200bcc930f060b5416d800d12ae267456f896915ae26640178acb0f521eb44bc86cb0736005c313402f9aea362c330860f1806034420f85cb040a11546f04021801a267425b86611b160084601856b0ada00ba010c00d0042267202ac0a7023500be02a80d110c208142428f74804323e46498d8b0f0635d404c82d505b60cd420f859f0a4a18540e383550041000e0178003069a006c0a180538e020b5c00e896c805f000c017834d003601dc2b18b5700f22b2c0648bb112ee0674500805305aa0b241b38acd12a901e60d9892a80ef003473c834d0ac6264423285b300ed00be0018079005d02ae62f892680f3006c46e402f801a000c00d89b50aba39e41a68563194200bc455878318be19e416a89730712258200fc00d069a328400f400380f226c400180aa817704cc37b8016815700344d7898b1d161abc6e1800d135e158467284a90e0602c449880ab15be25b405d885701b708dc71140bb801a26bc2d9856119ca12a438180b1013202544ec8bdb0ea6040c264871f0f5102560d48094816316cc2b089d915ee12a45ed83571ab2036c239820501be034426481a8800701e44d8800d096e26bc2b085a917b602c4326864f000624c40538129099201541e68861090e160a001cbdb0ac20d5c6ac81290992000a058c00d0ac226bc2d4809915be33945a0809519aa1cdc0cf8696812b15843c182db05b215141588615094901e603c80859db6025432180850ac235d204ac00d1dfe2644232864300ed01e603c80a7014a0252053c0590206139410b835b03061d3204dc09b0109029604d86430b52021204ac00d00f2025419c831f0206057c02b8144812b00343218eff194226f403c809b0f06324c04c82d5012a07ec19b8216812b0034321894d1ee6029a043c64305fd01e60068ef500f226f449c8357010d01e677a807917b6362c2b08ce50132107a043c09b0c8602166c58bdb15ba08440684079801a2d0449b4061828a0b245c786cb0dee1c6430f818f08b501762b0812904ba02640748acb03fa061c4a9405381922ccc7548c30805f00344d7894d00c232da00ac00d133a03244cb8053196e250c5888c21076625a401b897880230f0402e400d802200340bc802f001a01e404280870dea06f411d8787002a02544a389430ac633dc44d80b116ae0b1c4918893088a3a8c2128caf09ca0bec04b4095801a021404381bd012a005401f878704761bd405289971362158c67b889b01622d5c12482c712b624c444984451d46109465784e5012e2c244c5847d08e60f340ee8c0a814b021400681bd002a00fc11d86f500f202ec0e38cf711360b1c4498449088a0f5c058895706d603d42b482d7172a0c1c1d380a5019e200c2588c5e8163003444d82c719ee1bd444984450162102c31c861f10b5005600681bd0f0e005444d873d0c3502ee00681bd0f0e08ec37a808700f20dbc16b80f70b4a33dc44d82c7112611242228ea3016210941b58caf09ca3b6a058c00d043e18fc2ab833e810b021411d409580f2040a042c079010a02544a3894902d6250a04ac085012a265c2b1830d068d0256042830d0096003421387a7016203d404a836f038e0b542b480bb044a266455d8729028e194418184b1001e0344129866f0b310256042830d174202540a1899881ef071c2b1809b18be1ca464d8101060d02c619580f7133102561868ba11b99021603c800d010a06740588095127502c60068085033a02c404a895a81630034042819d0162) (ReplayFast.packedGroup 6 0x2ec052809b0156192c08840bb99962b2c05c897f0252192c3968ce515c60b6416d8bdb0bb2067c068827d14cd017600286f30076098c32a83210012057402880bb046a1d4c02e80a50136046407d8ce519aa06fc43980cb00da050c57b87030b4e153c26084730b1a037c05380eb0139032e07d80050de6098c32a8321001202ec34f80cb01ee0b9c075841501823dbc23883948197032c07e405d999604fc5ed8edb04c602ec08580eb048e092402e413f84c6332c05d814d021603ac5658bdb017224fc4a987e300b903ae09f8009050a064c0758184829b098c065810b95962d0449440cb8aba0542028c0050076044c057823501960144058c04706de109c0ac874902562634014856109522bdc12e814d0e06035c06a80b112650356200819d06c619cc389810b01aa110a065c0050076044c057815f046a3bd41b7842702b2032c593415f89ca06741258285048e05940044159928604ac4cc41138de608dc0bb8246815f02b43508e23048a227c10e403b8076025611e807a807708d43a980af00763b6c0028095013601b408c80230286169c6598051118a1ec430c802309b205840fe8053193603a204ac0051db61d4c2da8adf025e19543798e93035e259c01f815f0f62205430c809909521a8406b89510e0605641b180b1033a201c04a80bd0efe0c1c6608582815f08d40898efb014a026c01180bf015d044e00281130232008c0b38adb0155059e3798219058e091a089c00515be109c7498969007e16a404c895102ce14440b187bd015a0b240a2836107ae044a0b3c69f0caa1bcc00f8685032a102c33b824682c72b7c49e812b12dd058637986a105922f4400f8719032a1ef41eb80cd06c2111a0afc6f30caa277c68d412d891a01ea028c06d019e2a1c055403b9df602940368023017e00ec0a184d9025a01442d68ce515de080429841599e122b7c4b3893d124e339425480f100720f7200fc6f3003d03de08d80f68197032c3ee812b124504be5e7809a813302645ed81870a8a1324340407f80fe1e94097414d92ba04ac49d412f8d421bcc0978167029904be350879f0de62a140cc812e80ff1a843cf86550de6346c0cc8167092e065c03f803282ab289c59681551641055e200819d0bf60d8c74d400d801a05620a9c00d04d101ae006806a829700347414019801a00620a4c00d0abd050e00684fa8283003445e413d801a1452099c00d1d21046e00683288233003477f4117801a07fa08ac00d1e59044e0068152821300347744101801a2a3a07fc00d1d9103f600684de81f7003465040f7801a2e6a067c00d1d6d03360068ef28193003475f40c1801a291a05fc00d1d1902ce0068ed6815700344da40a7801a2582052c00d130502760068936813700344ce408b801a26e203dc00d137901b6006899080cb00341e74061801a26ba029c00d1299008e0068972800b003400289af004626b44708053069a1a9c60180f3020e03a4410806112fa3ab44e884bb0ad235841468783060606ec331834f055e058c4534061801a014c00289af15be25b400e800d00a60d3400289af004626b42b488e10d4e300c079800312b61c043c18d2b03760d6421180e3128e262c061817f00d9014e0028023000626b416789b080470014011801b1cf2014c0894023801a001461780051362003c0be800d000a26bc56f800f0ad226c430780030f761cd439b8a530796262c03089470046256c3808bc506921e0a011c3d7084e0c3417787170fc20262007c23500050016007800500460d342b48065084200343218ea70cd61e0c17c8eb080cb086c032402f801a0a6a011c0050036003c064834d0c8628745f08c6c801f0014321800d00f500160018005001e2dbc010c02f1375003e0028003001e00bc246400f800608d40458021001e00140018adf12ea008c49c8643059207ec2b485b10f0635d451681d905aa258c2928361095201c44c9861f171d022e045800480ab1ddc0eb855b047e388c42f40238106215a010c8dd000b003432189bd001e07ec00188f9192600140108983004626e445e8a37179a1eec0b883e5027a0272011c00d13061abc3a980230c86324c47c812d00a9008e32182d90382008c1848303143a19b40a581a480ab190c1588a7102321492010c00d0c8626f447c8021137222f453b8a370f7605c40d64021846a0034529860f062a15a41eb87190e9a2e3c7848f0a800b00344de8eb7136a22b43dd87bd02e20cf44198c9303f220b418a80050561003e02a800f0006026c246894f0d5e15ec2138235038e33ec192864301fa19846c5856918061e0c06880e901e6008414688850fce20fc23a87391ade00f42d88a248137000c017800e811700bc001401f8c3e1dc43b98557003d00be3218c93046a190c2b4878305b600ba044c0cd14a5015600780c91cf232dc56b89488043190c4eb8d61000d003e0068643137a3dcc4a680031d9e33ec47c8c930112003c4dc8b2b117a29d451b8bcd16b61eec2268171089e027438b400f801a1abc4a68f7319f614243218c9311f215ec3a9800f130604b40df88830dde0ebc15488b50116008407f8208801f00344a68f7319f61424357875300aa25cc213800f05aa2584200800d0f02190c649894d19f6026c27d89911bc210ba04dc00d05aa25842bd84b705de001c49b844d0b62)))) (q (q (ReplayFast.packedGroup 6 0x25c400281fb09263a644c78ce51cf603c42cf813701ae1cdc546805a8017004400380050b7a049c4c787f90469001e008846f0022001c0818f1506de252c213800b13760d34133895f05aa078c7778d2b15fa09342c880e30b1e05b43f58703045621441fe400b81ea004400381031e2a252c213800b12be078c3f18187178a0fac0fc85850fd2081c2d6803c801706740da80830ce9001e008803f00960d5c49a803b135a001c1a684d50ad200740054007802200fc0258357126a00ec00185ad131e034c2d28191070e26b432189bb001e15a462c8e9d08021e0c17a82f3000615ec00886611d62001c22580130061003e01f804b00220d5c49a803b001d0116008804395be052a01fc011000a00fc33a85ad041a263a01fc5a5126a11b42dc8127131d00ee24985ad131d00e60f18100805b04140798829005900ae08280f301d220a4015802d83960734115402b83d22fcc18d80dd093900a630c86170e2e31d40f08d2d11c21a6c25f8c0300e9007e4f98016803703a42d5804e802b28dc04540118022040c02c80150592012c19c801b015a01ac2008048803700441ab810300b2005402589310c860d5c04e833902060b24038806b15ae0bfc20089330d96187c02a401585920044025874d10ae067419f87fb0aae1a8400185bd02ea015c3bb40118022006c012875300220d3400d801f002a15a4014825b024900a62b4814e802b0054008801d1df5007e00280430f3e004400a8039003e128c3c68e1300ce018c0cb8acb12a625dc014893e803f0014008801500360d340328f37003e010c015802c803f010c00f4039800a010c008801500360d3400e80651e6e00ac00f802d8f562b7c601896f12ce24f436d84a9144a30346638611039d007e56f801e8057207c3cf80931c250096016834c802b004400a834d0ad200bc01f40158056004400d834d002a00e40128569007619944ab8b57124900ee4cc8b57126500961a685690076011451482db05aa255c4aa8025127501160ce855d0b82139412880570c4619e40638f868077006c4cc895d008a0b54272860b0cf209cc2674039802a00ac008801b069a001435080510072011c01d403985921d341b387ff018d0056015801100360d34002875300860054022805d1e12192c2b48a2d14520bb416a8611124a255449d84a90071017600280110b7a207c12885fb0d7a29340ce80c7088a056c034867703e206aa022c95d131a00a44a44015800a010c015801100360d3400a8045008e014635084070946079c3c884f101dd011e5d08c78808b25744c681d11265005616486a1103e005201fc01b01ed00ee4b789990fba327a016c0ab0ad2192c042402b8ec6004200fc5ad12cd004601d8011003e00fc2468acb079625da00fc011007600140968043003e029404d860f14a633940a987bb07ce0fa4255868f0745007e3a98043159602e412d8978802300ac01d80050ea600442b4801f02ba079c4a7802d1326011c25485ad0052258c512881501ae00e449c815701a900b62b4855d0d3e010c4cf85a9012e2d5c2388939005a093c272401f8ad2007c4c985ad144a205456c80d70c2201144cf8b09107202f40ce8051100e253c1b1802912c501164c984a90ea601f40228939129e00e6105803903c2350434d401f808620e4021899f0d3e15742728051053a14ec34e802c802300ac01d8753003e037c00888951db60f2c12d8986802300ec00f802b00fe037c76d800500ba1d4c05886550de6187c00882bb0d8213ac019825b12ae261c014894280ff00ec00f802b000a0114002807d1e12109c1b7807f0e9204ac307836480ff195430f8e211c250116056807f1c4617fc056889f00d2074c022407d8b7a06742fd8e231c26177438482c705260022008c61f00120a3c1608011113e015202ec753006e0144511825a803f00ac1b7803b000a1a7c021805d013603ec307807d0de6007c0a2820302ba014c38c8d391ac2023a03ec0050c1e010c07d809b0ac6033c055807d00a628a460784ad0956113c13687c280fb02b40a280510592388c44f819b089211141b083d701910176002802b00760174202800503ce065434f87ad0f520e6c365844504060b1c42688f1026a0754245868680bb1a7c00f84b70f521b2c03e83148057025402e802b02ba00ec05780bb014a02fc16b8d2b15de079407f84d90942068409187d681772b7c057c14900bb0254015803b000a02bc56f80df01762b7c0ca80fb013601745938b410de602f404e81450406170427280530e320604126810f06c6029a05dc04315be037a057c753004602bc4b485a904b502be0028043019500ae01d80af005600fe06f807a805708f4057803b1df62b7c21380050ea600fc05d85fb0bfe384c3d6889f058e0e6c01580eb0caa187c44981970eee11242228557067e0daa075c09302c500ae0ce8dfb1baa111449e836307ae2e8401540af8076001434f804301d601ec02e801f015d017601182d700b903ae04a800501d63bea07bca29015503ae34f801f084e058c567814481bf0f2c03640cb8796259a05dc96913c2096a057c0bf14a5017604d8c7b015501460568e2310ad00ee01d8235000a014403d848d133e044c4db80af0c96253c29085a9198e28b402e8993118a1ad40b7881480bb057c41c405180760dbc11a805100ba) (q (ReplayFast.packedGroup 6 0xa7c04d400d8a122002001c0110002022c21380030206014c006836f001e00740178027014d003e006836f002200040458003020600140298427028201ec3dd87bd02e2183c52a824d02aa0064053400d80220004045800300a6008c05982d704ce0fb4053400380220004045800f0006004c1a6801d005e0032009c003001e0044000808b028201ec00d80a7146e1eec16a817107ea185c30781f9002635845f9822b015615b4514401b800201ec001800f0022022c249806d183a03c425e813314aa006600480aa80070004008808b00060014007804b003a0b3c03d400f80220004045802305ae003c00c807b069a006c006c0a7001a01b4010cd2b0845006e26a802480330004011800f0022022c00c80cd146d00660fd830d0926001c036400f80020d9c0ce8003000a012c0078acd0586384a007c06105ae00440a0807b18aa19c4084400d86ce004401d800c800f03c426c81728003001c000804b061a0044081835506ae003c00c8021003a24e42b4801b1362124c77189930b5a12a46a98815144a1c0c30880d701ce016c2a0864d03b61a6c38c87270be202dc70980368043001c25e800e8033000400c80210206012c0088adf00d625d424984d51e7d0086000801115be25b46e380868033003c000804b00420062014cf3b056e1d72010c10315be01ac24980ca80331edc022400f80020d5c081804b00220d3400780191272008400984931dc5008600c8001000e1aec00dc64306890066000804b001e040c003830d0e4600843de400f869a08f41a68001000e012c008872300862d7c30c861702060c342138adf00d6124c3de896700ee1c5a004c65507ae0dbc213830d05ce00c438b87ef0d96098c7b3800903ee04e40194001801e0dbc002865f000e109c470801b0d4e300c25e801901a203cc0148abf0ad2358414681bb14521e0c024804700020d6401a895d0f421e44016895700de007a016c407010604741c84001800203cc14681071012041441480e9109e24ec0e5803f005a038c01e8a3c808f0004079828d020e2024082882901d2213c1b7865f084e07ec0e5803f005a0c1c01b80a1102a00f44aa820d124900f616f8c6f07f900a600d800f000e12f438c871b0ad2006460186a711c203a4079849d005200f420383ef05463a244ae894905aa0d643c1403d92c6253c072838080530044003849d0c22354c38d8719001e0014014840707de0a8c744895d0a8617dc05a80368033109c002836f097a300c35388e1061a0b9c20080190ad203a406880f3109e1ff455f803d129e011c6b08d39051a08ac514822f00920fec027860d03fa0a940f08288809f15a46a9804f144a12b42d8869b0b46048449c404f83fa0a9416940498ad201cc308811f0ba5011e38c87d5093a1954308889901da08e4709899e807b300c47086a7000a0064082882901e603a42b4865f03f600a46b0828d037600040e5802d060e24e40508493102a264a014c0110e321f5424e86550c22354c0768993007600da00dc007001e0dbc213834d003600a44a7803d12c60e0416a824d01ca0244777403d869a00a400d894f000e2384007800505ce100411a899f17b61a9c2d480f3007a34e46b080a2807b0d3438c87d50caa226411c82468053006c003800f000a197c3918a37005208d4126803c80531c8c1b7865f084e08d401e872300521eea020c7230f7605c4470804101d21b9467287ef0e2d010639187bb02e2213c1fc82831e7201d201ec8e112862f6c3538d61007d006e1a68007000a003c00d81fb11c2197c11a899f0d4e16a401e8d61171a00fe08280f310520a34571864f079a072c183403d869a1f540098838803707ec47084270e4628dc010818718061a9c00d40218e461eec0b881fb11c20dbc2138235006e008441f884f056e0fe430b85a900f22e34169402b85aa00aa005c8e10015008647086a717b603a2007c007084e008456f893d001e2e844a8802783c63bbc126837115f9003e49e88e1084e0044186800f069a099c26a8c030ad21a9c4938d3b01a216c4367871b03b2009a010c005000e0044010803d0d4e2e8456f8d2b180623844a8842301e615a44b38189007604ba01ec30d000e109c008800f09aa3962010c1fb000e109c0108ba1069a003c6018adf11c225d46728d2900161c8c3ed809f00bd00861a68427061a003e56f88e112ea29543918a370f76186438b8a4105061a6c2548c0305a5002e39187db0035001e2138011000e002c4a58f1506de008449a8c3f12be00644dd8ce5001e004411a8b41133500c61b7827301021c5c54e40218022002c0818f15000e0674010899b1d32096c1a689bb0132257c06d81b4804300444a58235144a15a4010895f05aa3bbc3c1808d069100860ce80830369002e00884270016012c1a08357126a0084249898f15be25c400c89bb19ca0f2c0aa801313650086008800b0096000c4d68ad713661354010400b80222b7c4b8800b126a00c45a080368063002c0088adf12e2001401889bb069a15a400c85af007716ec093401989aa0062018c011001624d40038adf084e339411a8041001f022439b8314801700440038adf12e206741b3800b13760d34203825b0886020c4cd400b8022001c56f8971000a002c01b825b001e257c16a81a300270d9c137400f801603d4008800715be) (ReplayFast.packedGroup 4 0x31f41af835103721a2c238849500da050c2d68815098a289405080f90c29002e56580098002001c0528adf003a2592003c001025a000400980110012003c003801512a6353c4bc824d02522f6c005401580262b2c00440078026001c0044013800204b40088001001e004c052808b0282088404d4013801e0c340038acb146e2b7c00080b912f22e34020400f8022003c0a087bb0c1e08d2007cacb00220004167898080130004008811b0029001e00080111b81000e0f1824d0f061c94054831a80030004001800700a6003c004801d0072029a004c00f0002001c02980110116000c04e8357000a050403d87bb0f7a05c400980a7097a2954004401386ae0b540f1837307d6095457e400f8002001c029801100060274059802509aa30fc0534007802200040458003013a0d5c213800706de16c4007834d003a15a40ec802f014e03243c1809101c2030c5ea400f8002000c04e85b1000e00440458357000a050403d81330f7612f452a81710012029c070818717e62f5406182b0801301ec1b7808b084e0c3400481550155001e0008003013a008c16b8007069a00942d8856909aa1e0c053810101c23462003c001000602741ab80110116008c0fd8005084e050403d87bb0f7a275426c81710b62295400381cf00da20f4436803b0052))) (q (ReplayFast.packedGroup 3 0x15a4010800312ee24fc015820d1251002600387a3069a00440008059000a197c004800f0016022c04d856300261abc32a810d01f628940a3801507360e741d78023082e0b9c162836d11e21c64434804d02ba03040068688802b0044005808b0012001c1a6800f013603ec0a38a250ac6004c0008059000a043432a86af0cbe1e8c18687b7002a008c20b82c506da1c64434815d0d1204ec3bf8be701b10056003834d0ac6000402c82d718be0d7c1a88d2b060a193c1894013800e004409e8117022a1a44042400f801200040038059000a0c341a680110f3e0074005808b00460e7416b8569060a00943c18655021a) (q (ReplayFast.packedGroup 2 0x400489bf000a001c1a68011001a022c05382d5004a15a4010810d0caa000c036813100a50036565800b800200244df80050cbe001c1a68011014a26044a982d50d4e300c47080f30d1a002c4bc801f002e16cc06282d08017001c00080a50022260400489bf11c2254c16a8c03069a34ac35380050cbe) (ReplayFast.packedGroup 1 0x48001137e001c1a6800b0006003404d80a70ac60b545c080fb144a0c640c481f88007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2307197 : (runProg 6 (evenMask 217) (s2307197,get4 s2307197 0) p2307197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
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
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1557 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2012 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h2 h26 h43 h51 h52 h58 h59 h60 h61 h64 h90 h107 h110 h112 h125 h128 h188
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u48 := (R u112 Z2435 112)
  have u115 := (R u51 Z2594 51)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2307197 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3390,(R u1 Z15 1),(R u1 Z15 1)⟩,Z963,Z1561,(R u112 (R u110 Z2369 110) 112)⟩,⟨⟨(R u71 Z309 71),Z3816,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1126 7),Z1707,Z2587⟩,⟨⟨(R Z550 u140 140),Z3990,(R Z550 u140 140),(R Z550 u140 140)⟩,(R u26 Z1286 26),(R u6 Z1912 6),Z2787⟩,⟨⟨(R u71 Z730 71),Z4098,(R u71 Z730 71),(R u71 Z730 71)⟩,(R (R Z1453 u61 61) u157 157),(R (R (R Z2140 u46 46) u58 58) u170 170),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3472,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1004,Z1581,(R u112 Z2412 112)⟩,⟨⟨(R u1 Z370 1),Z3914,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1163,(R u43 Z1748 43),Z2686⟩,⟨⟨Z596,Z4014,Z596,Z596⟩,Z1349,(R u7 Z1971 7),Z2810⟩,⟨⟨(R u1 Z798 1),Z4133,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1484,(R (R (R u43 Z2195 43) u59 59) u171 171),(R (R Z2998 u90 90) u124 124)⟩⟩,⟨⟨⟨Z187,Z3547,Z187,Z187⟩,Z1048,(R Z1635 u128 128),Z2488⟩,⟨⟨Z425,Z3946,Z425,Z425⟩,Z1198,(R (R Z1820 u52 52) u164 164),(R Z2747 u125 125)⟩,⟨⟨Z633,Z4036,Z633,Z633⟩,(R u60 (R u26 Z1379 26) 60),Z2005,Z2840⟩,⟨(R u26 Z854 26),Z1510,(R u112 Z2267 112),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3641,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u70 Z1091 70),(R u65 Z1670 65),Z2547⟩,⟨⟨(R u43 Z484 43),Z3970,(R u43 Z484 43),(R u43 Z484 43)⟩,(R u57 Z1232 57),Z1866,Z2765⟩,⟨⟨(R u7 Z691 7),Z4075,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1406,(R u57 (R u43 Z2067 43) 57),Z2886⟩,⟨(R u51 Z905 51),Z1539,Z2315,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3417,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z977 u52 52) u148 148),Z1565,(R u110 Z2380 110)⟩,⟨⟨(R u71 Z313 71),Z3824,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1132 u151 151),Z1721,Z2591⟩,⟨⟨Z563,Z3994,Z563,Z563⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),(R u6 Z1924 6),Z2792⟩,⟨⟨Z751,Z4104,Z751,Z751⟩,Z1459,(R u110 Z2154 110),(R u121 Z2933 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3495,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1025 u5 5),Z1589,Z2424⟩,⟨⟨(R u1 Z379 1),Z3926,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1174,(R u51 (R u43 Z1754 43) 51),(R (R Z2695 u115 115) u124 124)⟩,⟨⟨(R Z604 u5 5),Z4019,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1365,(R u7 Z1977 7),Z2814⟩,⟨⟨(R u1 Z808 1),Z4139,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u26 Z1488 26),(R u60 (R u43 Z2226 43) 60),(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3602,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1057,(R Z1639 u128 128),(R u57 Z2497 57)⟩,⟨⟨Z434,Z3952,Z434,Z434⟩,Z1207,(R (R Z1825 u52 52) u164 164),(R Z2752 u125 125)⟩,⟨⟨(R u6 Z647 6),Z4043,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u60 Z1384 60),Z2017,(R Z2853 u115 115)⟩,⟨(R u26 Z863 26),Z1522,Z2289,Z3257⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3668,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1099 70),(R u65 Z1682 65),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z503,Z3976,Z503,Z503⟩,(R u121 Z1257 121),(R Z1876 u5 5),Z2770⟩,⟨⟨(R u7 Z700 7),Z4079,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R Z1423 u90 90) u124 124),(R u57 (R u43 Z2076 43) 57),Z2895⟩,⟨(R u51 Z913 51),Z1544,(R u112 (R u110 Z2356 110) 112),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3427,(R u65 Z26 65),(R u65 Z26 65)⟩,Z992,Z1570,(R u43 Z2395 43)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3897,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1146 71),Z1730,(R u51 Z2610 51)⟩,⟨⟨Z577,Z4002,Z577,Z577⟩,Z1334,(R u70 Z1944 70),Z2797⟩,⟨⟨Z771,Z4111,Z771,Z771⟩,(R Z1476 u125 125),(R u43 Z2179 43),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3506,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1032,(R (R Z1612 u64 64) u160 160),(R u112 (R u110 Z2465 110) 112)⟩,⟨⟨(R Z391 u137 137),Z3938,(R Z391 u137 137),(R Z391 u137 137)⟩,Z1184,(R (R Z1796 u107 107) u115 115),Z2703⟩,⟨⟨Z613,Z4025,Z613,Z613⟩,Z1371,(R u71 Z1993 71),(R u51 Z2819 51)⟩,⟨⟨(R u65 Z830 65),Z4152,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u26 Z1493 26),(R u60 (R u43 Z2233 43) 60),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3609,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1069 6),(R u1 Z1649 1),(R u57 Z2505 57)⟩,⟨⟨Z451,Z3956,Z451,Z451⟩,Z1214,Z1846,Z2756⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z4063,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,(R u60 (R u26 Z1388 26) 60),Z2038,(R Z2858 u115 115)⟩,⟨Z878,(R Z1530 u90 90),(R (R (R Z2301 u46 46) u61 61) u173 173),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3691,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1105,Z1693,Z2568⟩,⟨⟨(R Z524 u107 107),Z3980,(R Z524 u107 107),(R Z524 u107 107)⟩,(R Z1263 u90 90),Z1889,Z2778⟩,⟨⟨(R u7 Z706 7),Z4086,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1431,(R u57 Z2083 57),(R Z2906 u128 128)⟩,⟨Z929,Z1549,(R u110 Z2360 110),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3446,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1000,Z1575,(R u43 Z2401 43)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3904,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1153 71),Z1741,(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z586,Z4008,Z586,Z586⟩,(R (R Z1345 u59 59) u155 155),Z1958,Z2806⟩,⟨⟨(R u112 Z778 112),Z4118,(R u112 Z778 112),(R u112 Z778 112)⟩,(R Z1480 u125 125),(R u43 Z2188 43),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨⟨Z161,Z3522,Z161,Z161⟩,Z1039,Z1621,(R u112 (R u110 Z2472 110) 112)⟩,⟨⟨(R u65 Z411 65),Z3942,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1191,Z1800,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z622,Z4031,Z622,Z622⟩,Z1375,(R u71 Z2000 71),Z2830⟩,⟨⟨Z845,Z4163,Z845,Z845⟩,(R u26 Z1499 26),(R u60 Z2243 60),Z3231⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3613,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1076 6),(R u1 Z1656 1),(R u121 Z2523 121)⟩,⟨⟨Z477,Z3962,Z477,Z477⟩,(R u57 (R u26 Z1225 26) 57),Z1850,Z2760⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z4068,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1392,(R u112 Z2048 112),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R Z896 u90 90),Z1535,(R u110 Z2306 110),Z3319⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3757,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1118 7),Z1699,Z2581⟩,⟨⟨Z529,Z3986,Z529,Z529⟩,(R u26 Z1274 26),(R Z1900 u69 69),Z2783⟩,⟨⟨(R u71 Z723 71),Z4091,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1440,(R u121 Z2109 121),(R Z2910 u128 128)⟩,⟨(R Z950 u115 115),Z1555,(R u110 Z2365 110),Z3384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3412,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z973 u52 52) u148 148),Z1562,(R u112 (R u110 Z2371 110) 112)⟩,⟨⟨(R u71 Z310 71),Z3817,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1127 7),Z1710,Z2588⟩,⟨⟨(R Z551 u140 140),Z3991,(R Z551 u140 140),(R Z551 u140 140)⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),(R u6 Z1915 6),Z2788⟩,⟨⟨(R u71 Z732 71),Z4100,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1454 u61 61) u157 157),(R (R Z2141 u58 58) u170 170),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3488,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1013,Z1585,(R u112 Z2416 112)⟩,⟨⟨(R u1 Z373 1),Z3916,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1168,(R u51 Z1749 51),Z2689⟩,⟨⟨Z599,Z4015,Z599,Z599⟩,Z1350,(R u7 Z1973 7),(R u51 Z2811 51)⟩,⟨⟨(R u1 Z802 1),Z4135,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1485,(R (R (R u43 Z2196 43) u59 59) u171 171),(R u121 Z3038 121)⟩⟩,⟨⟨⟨Z188,Z3550,Z188,Z188⟩,(R Z1051 u69 69),(R Z1636 u128 128),(R u57 (R u51 Z2490 51) 57)⟩,⟨⟨Z428,Z3949,Z428,Z428⟩,Z1200,(R (R Z1822 u52 52) u164 164),(R Z2748 u125 125)⟩,⟨⟨(R u6 Z638 6),Z4037,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1380,Z2011,Z2841⟩,⟨(R u26 Z856 26),Z1511,(R (R Z2273 u107 107) u124 124),(R (R (R Z3237 u59 59) u61 61) u191 191)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3661,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1093 70),(R u65 Z1673 65),Z2548⟩,⟨⟨(R u43 Z490 43),Z3971,(R u43 Z490 43),(R u43 Z490 43)⟩,(R u57 Z1234 57),Z1869,Z2766⟩,⟨⟨(R u7 Z694 7),Z4076,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1407,(R u57 Z2070 57),Z2889⟩,⟨(R u51 Z907 51),Z1540,Z2317,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3422,(R u65 Z22 65),(R u65 Z22 65)⟩,Z984,Z1566,Z2382⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3854,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1139 71),Z1722,Z2592⟩,⟨⟨Z574,Z3997,Z574,Z574⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),(R u70 Z1938 70),Z2793⟩,⟨⟨(R Z761 u48 48),Z4106,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1465,(R u110 Z2155 110),(R u121 Z2934 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3500,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1027 u5 5),(R (R Z1609 u64 64) u160 160),(R Z2434 u107 107)⟩,⟨⟨(R u1 Z382 1),Z3930,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1176,(R u51 (R u43 Z1760 43) 51),(R (R Z2697 u115 115) u124 124)⟩,⟨⟨Z609,Z4020,Z609,Z609⟩,Z1368,(R u7 Z1978 7),Z2815⟩,⟨⟨(R Z814 u145 145),Z4148,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1490,(R u43 Z2227 43),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3603,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1060 6),Z1640,(R u57 (R u51 Z2499 51) 57)⟩,⟨⟨(R u26 Z437 26),Z3953,(R u26 Z437 26),(R u26 Z437 26)⟩,Z1210,Z1828,Z2753⟩,⟨⟨(R u6 Z650 6),Z4044,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u60 Z1385 60),Z2023,(R Z2854 u115 115)⟩,⟨(R Z868 u2 2),Z1523,(R (R (R Z2297 u46 46) u61 61) u173 173),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3670,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1100 70),(R u65 Z1684 65),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z506,Z3977,Z506,Z506⟩,(R u121 Z1258 121),Z1881,Z2771⟩,⟨⟨(R u7 Z701 7),Z4081,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1425 u90 90) u124 124),(R u57 (R u43 Z2078 43) 57),Z2898⟩,⟨(R u51 Z916 51),Z1545,(R u112 (R u110 Z2357 110) 112),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3441,(R u65 Z27 65),(R u65 Z27 65)⟩,Z995,Z1571,Z2396⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3898,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1148 71),Z1731,(R u51 Z2613 51)⟩,⟨⟨Z578,Z4005,Z578,Z578⟩,Z1336,(R u110 (R u70 Z1949 70) 110),Z2803⟩,⟨⟨(R u112 Z772 112),Z4112,(R u112 Z772 112),(R u112 Z772 112)⟩,(R Z1477 u125 125),(R u43 Z2181 43),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3517,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1034,(R (R Z1613 u64 64) u160 160),(R u112 Z2466 112)⟩,⟨⟨(R u65 Z396 65),Z3939,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1186,(R (R Z1797 u107 107) u115 115),Z2706⟩,⟨⟨Z616,Z4027,Z616,Z616⟩,Z1372,(R u71 Z1994 71),Z2821⟩,⟨⟨(R u65 Z832 65),Z4158,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u26 Z1494 26),(R u60 Z2237 60),(R u110 Z3201 110)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3610,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1071 6),(R u1 Z1650 1),(R u57 Z2506 57)⟩,⟨⟨Z460,Z3957,Z460,Z460⟩,Z1216,Z1847,Z2757⟩,⟨⟨(R u70 Z673 70),Z4064,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u26 Z1389 26),(R u112 Z2039 112),Z2859⟩,⟨Z884,(R Z1532 u90 90),(R (R Z2302 u61 61) u173 173),(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3696,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1110,Z1695,Z2570⟩,⟨⟨(R Z526 u107 107),Z3981,(R Z526 u107 107),(R Z526 u107 107)⟩,(R u26 Z1270 26),Z1890,Z2780⟩,⟨⟨(R u71 Z714 71),Z4088,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1433,(R u121 Z2098 121),(R Z2907 u128 128)⟩,⟨Z935,Z1550,(R u110 Z2361 110),Z3378⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3469,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1001,Z1576,(R Z2406 u48 48)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3906,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1155 71),Z1744,(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z590,Z4011,Z590,Z590⟩,(R (R Z1346 u59 59) u155 155),(R u7 Z1965 7),(R u51 Z2807 51)⟩,⟨⟨(R u112 Z781 112),Z4119,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1481,(R (R (R u43 Z2191 43) u59 59) u171 171),(R u121 Z2977 121)⟩⟩,⟨⟨⟨(R Z162 u2 2),Z3524,(R Z162 u2 2),(R Z162 u2 2)⟩,Z1041,Z1624,(R u112 (R u110 Z2474 110) 112)⟩,⟨⟨Z417,Z3943,Z417,Z417⟩,Z1193,Z1803,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z625,Z4033,Z625,Z625⟩,(R u26 Z1376 26),(R u71 Z2002 71),Z2834⟩,⟨⟨(R u26 Z847 26),Z4164,(R u26 Z847 26),(R u26 Z847 26)⟩,(R u26 Z1500 26),(R u112 Z2260 112),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3632,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1077 6),(R u1 Z1658 1),(R u121 Z2531 121)⟩,⟨⟨(R u43 Z478 43),Z3965,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u57 (R u26 Z1226 26) 57),Z1851,Z2761⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z4070,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,(R u60 Z1393 60),(R u112 Z2051 112),(R (R Z2882 u52 52) u184 184)⟩,⟨Z898,Z1536,(R u110 Z2307 110),Z3320⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3810,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1120 7),Z1701,Z2582⟩,⟨⟨Z532,Z3987,Z532,Z532⟩,(R u26 Z1275 26),(R Z1901 u69 69),Z2784⟩,⟨⟨(R u71 Z726 71),Z4093,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1449 u157 157),Z2117,(R Z2911 u128 128)⟩,⟨Z951,Z1557,(R u112 (R u110 Z2366 110) 112),Z3385⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3413,(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z975 u52 52) u148 148),Z1563,(R u110 Z2372 110)⟩,⟨⟨(R u71 Z311 71),Z3818,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1129 7),(R Z1715 u2 2),Z2589⟩,⟨⟨(R Z552 u140 140),Z3992,(R Z552 u140 140),(R Z552 u140 140)⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),(R u6 Z1918 6),Z2790⟩,⟨⟨Z735,Z4101,Z735,Z735⟩,Z1455,(R (R (R Z2142 u46 46) u58 58) u170 170),(R u121 Z2930 121)⟩⟩,⟨⟨⟨Z88,Z3489,Z88,Z88⟩,Z1019,Z1586,(R u112 Z2418 112)⟩,⟨⟨(R u1 Z376 1),Z3918,(R u1 Z376 1),(R u1 Z376 1)⟩,Z1170,(R u43 Z1751 43),Z2692⟩,⟨⟨(R Z601 u5 5),Z4017,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1353,(R u7 Z1974 7),(R u51 Z2812 51)⟩,⟨⟨(R u1 Z804 1),Z4136,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u26 Z1486 26),Z2223,(R (R (R Z3050 u107 107) u115 115) u124 124)⟩⟩,⟨⟨⟨Z189,Z3551,Z189,Z189⟩,(R Z1053 u69 69),(R Z1637 u128 128),(R u57 Z2493 57)⟩,⟨⟨(R u26 Z431 26),Z3950,(R u26 Z431 26),(R u26 Z431 26)⟩,Z1202,(R (R Z1823 u52 52) u164 164),(R Z2750 u125 125)⟩,⟨⟨(R u6 Z641 6),Z4039,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1381,Z2012,Z2846⟩,⟨Z858,Z1516,Z2276,Z3255⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3663,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1095 70),(R u65 Z1676 65),Z2551⟩,⟨⟨(R u43 Z493 43),Z3972,(R u43 Z493 43),(R u43 Z493 43)⟩,(R u57 Z1235 57),(R Z1874 u5 5),Z2767⟩,⟨⟨(R u7 Z695 7),Z4077,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1409,(R u57 Z2072 57),Z2891⟩,⟨Z909,Z1541,Z2320,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3424,(R u65 Z23 65),(R u65 Z23 65)⟩,Z986,Z1567,(R u43 Z2393 43)⟩,⟨⟨Z315,Z3866,Z315,Z315⟩,(R u71 Z1142 71),Z1725,Z2593⟩,⟨⟨Z575,Z3998,Z575,Z575⟩,Z1322,(R u110 (R u70 Z1940 70) 110),Z2794⟩,⟨⟨(R Z763 u48 48),Z4108,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1466,Z2167,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3501,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1028 u5 5),(R (R Z1610 u64 64) u160 160),(R u112 (R u110 Z2462 110) 112)⟩,⟨⟨(R u1 Z383 1),Z3932,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1178,(R u51 (R u43 Z1763 43) 51),(R (R Z2698 u115 115) u124 124)⟩,⟨⟨Z610,Z4021,Z610,Z610⟩,Z1369,(R u71 Z1988 71),(R u51 Z2817 51)⟩,⟨⟨(R u65 Z821 65),Z4149,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1491,(R u60 (R u43 Z2231 43) 60),(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3606,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1063 6),(R u1 Z1644 1),(R u57 (R u51 Z2502 51) 57)⟩,⟨⟨(R u26 Z440 26),Z3954,(R u26 Z440 26),(R u26 Z440 26)⟩,Z1212,Z1837,Z2754⟩,⟨⟨(R u70 Z661 70),Z4046,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u26 Z1386 26),(R Z2033 u48 48),(R Z2855 u115 115)⟩,⟨Z872,(R Z1528 u90 90),(R (R (R Z2299 u46 46) u61 61) u173 173),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3689,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1102 70),(R u65 Z1685 65),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨Z512,Z3978,Z512,Z512⟩,(R u121 Z1260 121),Z1884,Z2776⟩,⟨⟨(R u7 Z703 7),Z4083,(R u7 Z703 7),(R u7 Z703 7)⟩,(R (R Z1427 u90 90) u124 124),(R u57 (R u43 Z2080 43) 57),Z2901⟩,⟨Z919,Z1546,(R u112 (R u110 Z2358 110) 112),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3443,(R u65 Z31 65),(R u65 Z31 65)⟩,Z998,Z1572,Z2398⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3901,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1150 71),Z1733,(R (R (R (R u51 Z2615 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z579,Z4006,Z579,Z579⟩,Z1339,(R u70 Z1950 70),Z2804⟩,⟨⟨(R u112 Z775 112),Z4114,(R u112 Z775 112),(R u112 Z775 112)⟩,(R Z1478 u125 125),(R u43 Z2183 43),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3519,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1035,Z1615,(R u112 Z2468 112)⟩,⟨⟨(R u65 Z399 65),Z3940,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1187,(R (R Z1798 u107 107) u115 115),Z2712⟩,⟨⟨Z618,Z4028,Z618,Z618⟩,Z1373,(R u71 Z1997 71),(R u51 Z2823 51)⟩,⟨⟨(R u65 Z835 65),Z4160,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1496,Z2238,(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),Z3611,(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,(R u6 Z1073 6),(R u1 Z1653 1),(R u121 Z2519 121)⟩,⟨⟨(R Z472 u90 90),Z3958,(R Z472 u90 90),(R Z472 u90 90)⟩,(R u57 (R u26 Z1220 26) 57),Z1848,Z2758⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z4065,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,(R u60 (R u26 Z1390 26) 60),(R u112 Z2042 112),Z2863⟩,⟨(R Z892 u90 90),(R Z1533 u90 90),(R u110 Z2303 110),Z3317⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3750,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1113 7),Z1696,Z2578⟩,⟨⟨Z527,Z3982,Z527,Z527⟩,(R u26 Z1271 26),Z1892,Z2781⟩,⟨⟨(R u71 Z717 71),Z4089,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1434,(R u121 Z2100 121),Z2908⟩,⟨(R Z947 u115 115),Z1552,(R u110 Z2362 110),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3470,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1002,Z1578,(R u112 Z2410 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3910,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1156 71),Z1745,(R (R (R u51 Z2620 51) u59 59) u179 179)⟩,⟨⟨Z592,Z4012,Z592,Z592⟩,(R (R Z1347 u59 59) u155 155),(R u7 Z1967 7),Z2808⟩,⟨⟨(R u112 Z784 112),Z4121,(R u112 Z784 112),(R u112 Z784 112)⟩,(R u26 Z1482 26),(R (R (R u43 Z2193 43) u59 59) u171 171),(R u121 Z2978 121)⟩⟩,⟨⟨⟨(R Z163 u2 2),Z3545,(R Z163 u2 2),(R Z163 u2 2)⟩,Z1043,Z1630,(R u112 (R u110 Z2476 110) 112)⟩,⟨⟨Z421,Z3944,Z421,Z421⟩,Z1194,Z1804,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R Z627 u69 69),Z4034,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u26 Z1377 26),(R u71 Z2003 71),Z2835⟩,⟨⟨Z849,Z4167,Z849,Z849⟩,Z1505,(R u112 Z2262 112),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3633,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u70 Z1086 70),(R u1 Z1659 1),(R u121 Z2532 121)⟩,⟨⟨Z480,Z3966,Z480,Z480⟩,(R u57 Z1229 57),Z1852,Z2762⟩,⟨⟨Z686,Z4072,Z686,Z686⟩,(R u60 Z1394 60),(R u112 Z2054 112),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z900,Z1537,(R u110 Z2309 110),Z3321⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3811,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1122 7),Z1704,Z2583⟩,⟨⟨Z534,Z3988,Z534,Z534⟩,(R u26 Z1277 26),Z1905,Z2785⟩,⟨⟨(R u71 Z727 71),Z4095,(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1450 u61 61) u157 157),Z2126,(R u57 Z2926 57)⟩,⟨Z952,Z1558,(R u112 (R u110 Z2367 110) 112),Z3386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3415,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R (R Z976 u52 52) u148 148),Z1564,(R u110 Z2374 110)⟩,⟨⟨(R u71 Z312 71),Z3823,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1130 7),(R Z1716 u2 2),Z2590⟩,⟨⟨(R Z553 u140 140),Z3993,(R Z553 u140 140),(R Z553 u140 140)⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),(R u6 Z1921 6),Z2791⟩,⟨⟨Z739,Z4102,Z739,Z739⟩,Z1457,(R (R (R Z2143 u46 46) u58 58) u170 170),(R u121 Z2932 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3491,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1022,Z1587,Z2422⟩,⟨⟨(R u1 Z377 1),Z3922,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1172,(R u51 Z1752 51),(R (R Z2694 u115 115) u124 124)⟩,⟨⟨(R Z602 u5 5),Z4018,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1360,(R u7 Z1976 7),(R u51 Z2813 51)⟩,⟨⟨(R u1 Z806 1),Z4138,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u26 Z1487 26),(R u43 Z2225 43),Z3158⟩⟩,⟨⟨⟨Z190,Z3598,Z190,Z190⟩,(R Z1056 u69 69),(R Z1638 u128 128),(R u57 Z2496 57)⟩,⟨⟨(R u26 Z433 26),Z3951,(R u26 Z433 26),(R u26 Z433 26)⟩,Z1204,(R (R Z1824 u52 52) u164 164),(R Z2751 u125 125)⟩,⟨⟨(R u6 Z644 6),Z4041,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u60 Z1382 60),Z2014,Z2847⟩,⟨(R u26 Z860 26),Z1517,Z2287,Z3256⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3665,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1097 70),(R u65 Z1681 65),Z2560⟩,⟨⟨Z495,Z3975,Z495,Z495⟩,(R u121 Z1255 121),(R Z1875 u5 5),Z2768⟩,⟨⟨(R u7 Z697 7),Z4078,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1418,(R u57 Z2074 57),Z2892⟩,⟨(R u51 Z911 51),Z1543,(R Z2328 u125 125),Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3425,(R u65 Z25 65),(R u65 Z25 65)⟩,Z990,Z1569,(R u43 Z2394 43)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3868,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1144 71),Z1727,(R u51 Z2606 51)⟩,⟨⟨Z576,Z4001,Z576,Z576⟩,Z1333,(R u70 Z1941 70),Z2796⟩,⟨⟨Z768,Z4109,Z768,Z768⟩,Z1468,(R u43 Z2174 43),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3505,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1029 u5 5),(R (R Z1611 u64 64) u160 160),(R u112 (R u110 Z2463 110) 112)⟩,⟨⟨(R u1 Z386 1),Z3936,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1181,Z1773,Z2700⟩,⟨⟨Z612,Z4023,Z612,Z612⟩,Z1370,(R u71 Z1991 71),(R u51 Z2818 51)⟩,⟨⟨(R u65 Z824 65),Z4151,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u26 Z1492 26),(R u43 Z2232 43),(R (R (R (R Z3183 u46 46) u58 58) u61 61) u190 190)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3608,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1065 6),(R u1 Z1647 1),(R u57 (R u51 Z2503 51) 57)⟩,⟨⟨(R Z443 u2 2),Z3955,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1213,Z1839,Z2755⟩,⟨⟨(R u70 Z667 70),Z4047,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u26 Z1387 26),(R Z2035 u48 48),(R Z2857 u115 115)⟩,⟨Z875,(R Z1529 u90 90),(R (R (R Z2300 u46 46) u61 61) u173 173),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3690,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1103 70),Z1687,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z522 u107 107),Z3979,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u121 Z1261 121),Z1886,Z2777⟩,⟨⟨(R u7 Z704 7),Z4085,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1428,(R u57 Z2081 57),Z2904⟩,⟨Z926,Z1547,(R u112 (R u110 Z2359 110) 112),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3445,(R u65 Z32 65),(R u65 Z32 65)⟩,Z999,Z1573,(R u43 Z2399 43)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3902,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1152 71),Z1736,(R (R (R (R u51 Z2616 51) u52 52) u59 59) u179 179)⟩,⟨⟨Z580,Z4007,Z580,Z580⟩,(R (R Z1344 u59 59) u155 155),(R u110 (R u70 Z1951 70) 110),Z2805⟩,⟨⟨Z777,Z4116,Z777,Z777⟩,(R Z1479 u125 125),(R u43 Z2185 43),(R u121 Z2944 121)⟩⟩,⟨⟨⟨Z141,Z3521,Z141,Z141⟩,Z1037,Z1618,(R u112 Z2470 112)⟩,⟨⟨(R u65 Z405 65),Z3941,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1189,Z1799,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z619,Z4030,Z619,Z619⟩,Z1374,(R u71 Z1999 71),(R u51 Z2824 51)⟩,⟨⟨Z840,Z4161,Z840,Z840⟩,Z1497,(R u60 Z2239 60),Z3211⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3612,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1074 6),(R u1 Z1655 1),(R u121 Z2522 121)⟩,⟨⟨Z474,Z3961,Z474,Z474⟩,(R u57 (R u26 Z1223 26) 57),Z1849,Z2759⟩,⟨⟨(R u70 Z676 70),Z4066,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u60 (R u26 Z1391 26) 60),(R u112 Z2045 112),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R Z895 u90 90),Z1534,(R u110 Z2304 110),Z3318⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3756,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1116 7),Z1698,Z2579⟩,⟨⟨Z528,Z3985,Z528,Z528⟩,(R u26 Z1272 26),Z1895,Z2782⟩,⟨⟨(R u71 Z721 71),Z4090,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1439,(R u121 Z2107 121),(R Z2909 u128 128)⟩,⟨(R Z948 u115 115),Z1553,(R u110 Z2363 110),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3471,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1003,Z1579,(R u112 Z2411 112)⟩,⟨⟨Z368,Z3912,Z368,Z368⟩,Z1158,Z1746,Z2685⟩,⟨⟨Z593,Z4013,Z593,Z593⟩,(R (R Z1348 u59 59) u155 155),(R u7 Z1968 7),Z2809⟩,⟨⟨(R u1 Z795 1),Z4122,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1483,(R (R (R u43 Z2194 43) u59 59) u171 171),(R u121 Z2980 121)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3546,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1045,Z1634,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨(R u26 Z424 26),Z3945,(R u26 Z424 26),(R u26 Z424 26)⟩,Z1196,Z1806,Z2742⟩,⟨⟨(R Z628 u69 69),Z4035,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u26 Z1378 26),(R u71 Z2004 71),Z2836⟩,⟨(R u26 Z850 26),Z1509,Z2264,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3635,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1089 70),(R Z1661 u161 161),Z2541⟩,⟨⟨(R u43 Z481 43),Z3969,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u57 Z1231 57),Z1860,Z2764⟩,⟨⟨(R u7 Z688 7),Z4073,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u60 Z1395 60),Z2064,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u51 Z902 51),Z1538,(R u110 Z2311 110),Z3323⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3813,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1124 7),Z1705,Z2586⟩,⟨⟨Z538,Z3989,Z538,Z538⟩,(R u26 Z1280 26),(R u6 Z1909 6),Z2786⟩,⟨⟨(R u71 Z729 71),Z4097,(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1451 u61 61) u157 157),(R (R (R Z2138 u46 46) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨Z957,Z1560,(R u112 (R u110 Z2368 110) 112),Z3388⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2307197 ok2307197)
