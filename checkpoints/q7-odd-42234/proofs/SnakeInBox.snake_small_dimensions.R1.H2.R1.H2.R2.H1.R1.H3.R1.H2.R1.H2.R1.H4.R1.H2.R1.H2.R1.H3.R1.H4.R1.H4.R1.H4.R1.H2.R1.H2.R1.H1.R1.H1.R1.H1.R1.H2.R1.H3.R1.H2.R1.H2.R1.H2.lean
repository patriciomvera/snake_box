import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s2438095 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 8523726942) (lf 548883) (lf 548883)) (node (lf 11611218085) (lf 109964048269376) (lf 11611218085) (lf 11611218085)) (lf 35738356228145) (lf 8523604059)) (node (node (lf 9961593105864873607174) (lf 3195163) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129204361732267) (lf 6912794691) (lf 59930430972003)) (node (node (lf 18143619751945) (lf 3342703) (lf 18143619751945) (lf 18143619751945)) (lf 797232803100295312) (lf 7315497029) (lf 860233)) (node (node (lf 4228112411) (lf 12214255633) (lf 4228112411) (lf 4228112411)) (lf 32438948806682) (lf 15034163352) (lf 7449960551))) (node (node (node (lf 303109) (lf 1153061708850118878) (lf 303109) (lf 303109)) (node (lf 88858040197222780681601030) (lf 125358956118106) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12953460897) (lf 1144036915530023070)) (node (node (lf 1187977) (lf 3326247) (lf 1187977) (lf 1187977)) (lf 3288703013) (lf 468418346611163204) (lf 1062977070778040516)) (node (node (lf 7969822190145161576596) (lf 12885426181) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 30239992635415) (lf 6376005711) (lf 59930565173291)) (node (node (lf 8191210140627843104918) (lf 15704342545) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1581229) (lf 122610245001371) (lf 110621361574202983892762670))) (node (node (node (lf 40134926082057) (lf 3219847) (lf 40134926082057) (lf 40134926082057)) (node (lf 8486322024707362447494) (lf 139653412798566) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 15235326147) (lf 141302345474257)) (node (node (lf 14161240211) (lf 3277119) (lf 14161240211) (lf 14161240211)) (lf 4228259887) (lf 8560226109437932765320) (lf 135805726957799)) (node (node (lf 120407060603027) (lf 17046741118) (lf 120407060603027) (lf 120407060603027)) (lf 1107989974220062870) (lf 8781650092566125297862) (lf 1071986469458493610)) (node (node (lf 123708011454623) (lf 138548666662936) (lf 123708011454623) (lf 123708011454623)) (lf 69823350956079) (lf 68725718605853) (lf 7449747505))) (node (node (node (lf 1286289) (lf 3211535) (lf 1286289) (lf 1286289)) (lf 128105521160359) (lf 112713432342723) (lf 6913024067)) (node (node (lf 3691192343) (lf 3211601) (lf 3691192343) (lf 3691192343)) (lf 12819226791) (lf 129207314784459) (lf 1908841)) (node (node (lf 414348759850500116) (lf 15033171975) (lf 414348759850500116) (lf 414348759850500116)) (lf 106115288719529) (lf 1008921229322158224) (lf 8389501005)) (node (node (lf 11476967587) (lf 119858981978166) (lf 11476967587) (lf 11476967587)) (lf 140200686117039) (lf 1135030266232520908) (lf 16577781943)))) (node (node (node (node (lf 1335429) (lf 69826371108926) (lf 1335429) (lf 1335429)) (node (lf 8412490009117514285188) (lf 126456722931776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 292768064398032928) (lf 8523604047)) (node (node (lf 1302663) (lf 3211553) (lf 1302663) (lf 1302663)) (lf 102816082649251) (lf 127007083520195) (lf 59930162274341)) (node (node (lf 252219172996694024) (lf 1105925) (lf 252219172996694024) (lf 252219172996694024)) (lf 3691405347) (lf 14832738507) (lf 128108608659657)) (node (node (lf 6375858207) (lf 12885426193) (lf 6375858207) (lf 6375858207)) (lf 12550758555) (lf 51683221266506) (lf 8523735143))) (node (node (node (lf 1351813) (lf 1148553160883421374) (lf 1351813) (lf 1351813)) (node (lf 100616656707747) (lf 139652607492186) (lf 100616656707747) (lf 100616656707747)) (lf 9445602264933327044768) (lf 53332555735073)) (node (node (lf 1204243) (lf 3260715) (lf 1204243) (lf 1204243)) (lf 11611234469) (lf 114912455614661) (lf 1062977070777794724)) (node (node (lf 1269787) (lf 14630821978) (lf 1269787) (lf 1269787)) (lf 252231819058266134) (lf 6375989319) (lf 4058770143806306730026)) (node (node (lf 53328528793625) (lf 17046683665) (lf 53328528793625) (lf 53328528793625)) (lf 16980123805) (lf 999920078253801626) (lf 140203773485263))) (node (node (node (lf 110512261243017) (lf 3326211) (lf 110512261243017) (lf 110512261243017)) (lf 22542605918217) (lf 14161633475) (lf 9445746397716005191888)) (node (node (lf 1946329107) (lf 3195205) (lf 1946329107) (lf 1946329107)) (lf 7449468971) (lf 1663051) (lf 135805324288167)) (node (node (lf 120409073901723) (lf 1187975) (lf 120409073901723) (lf 120409073901723)) (lf 4362543159) (lf 6510223439) (lf 7315742821)) (node (node (lf 123708011454617) (lf 105564391079976) (lf 123708011454617) (lf 123708011454617)) (lf 69823216705591) (lf 68725987057741) (lf 60480388137008))) (node (node (node (lf 1417349) (lf 3326223) (lf 1417349) (lf 1417349)) (lf 8560118009301034123428) (lf 918844288368394372) (lf 106993846205060452603936802)) (node (node (lf 84022336846697872777953286) (lf 3195229) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1450033) (lf 129207314768067) (lf 57731273498665)) (node (node (lf 14832345243) (lf 15435874311) (lf 14832345243) (lf 14832345243)) (lf 12953526425) (lf 6241689621) (lf 110016824868412175078228012)) (node (node (lf 1017906985415508131) (lf 128655075131446) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 140200551866551) (lf 1135030266232406172) (lf 1024108)))) (node (node (node (node (lf 1597575) (lf 141304358953151) (lf 1597575) (lf 1597575)) (node (lf 56627600613411) (lf 119860189937736) (lf 56627600613411) (lf 56627600613411)) (lf 12953575585) (lf 140202833862875)) (node (node (lf 1695903) (lf 3178789) (lf 1695903) (lf 1695903)) (lf 837765199746654370) (lf 1035937878814244998) (lf 486445941139210276)) (node (node (lf 101715094462613) (lf 1089553) (lf 101715094462613) (lf 101715094462613)) (lf 11289668611578869858322) (lf 15906513101) (lf 128108541542600)) (node (node (lf 12819112095) (lf 14630469649) (lf 12819112095) (lf 12819112095)) (lf 12953542829) (lf 51683154018330) (lf 8523735087))) (node (node (node (lf 188423) (lf 141304224555201) (lf 188423) (lf 188423)) (node (lf 127005875314855) (lf 138553498501216) (lf 127005875314855) (lf 127005875314855)) (lf 6644342851) (lf 53332622835744)) (node (node (lf 1812127763) (lf 3326257) (lf 1812127763) (lf 1812127763)) (lf 1450157) (lf 128107668906183) (lf 61029808136231)) (node (node (lf 32437673615379) (lf 15301910628) (lf 32437673615379) (lf 32437673615379)) (lf 105015777091735) (lf 14966989007) (lf 131407546245323)) (node (node (lf 53330676293661) (lf 102264782405656) (lf 53330676293661) (lf 53330676293661)) (lf 1564735) (lf 6510321755) (lf 1144045712696983758))) (node (node (node (lf 237585) (lf 3227913) (lf 237585) (lf 237585)) (lf 3837174995301750325284) (lf 4899512387) (lf 9445746397715736690848)) (node (node (lf 10537312403) (lf 3227975) (lf 10537312403) (lf 10537312403)) (lf 4058562945784431853606) (lf 12175256455500821782594) (lf 131407143297191)) (node (node (lf 981886983818403986) (lf 12214919222) (lf 981886983818403986) (lf 981886983818403986)) (lf 35737953443865) (lf 6510223433) (lf 68726792478821)) (node (node (lf 2617548835) (lf 125355600674856) (lf 2617548835) (lf 2617548835)) (lf 69823216672799) (lf 105181121531399715726917660) (lf 811059))) (node (node (node (lf 1679533) (lf 3277077) (lf 1679533) (lf 1679533)) (lf 8560118009301034107016) (lf 1026932878649892996) (lf 15369789603)) (node (node (lf 100615985488019) (lf 3211615) (lf 100615985488019) (lf 100615985488019)) (lf 35737416605737) (lf 5436448843) (lf 7047274569)) (node (node (lf 14832345237) (lf 16912449543) (lf 14832345237) (lf 14832345237)) (lf 1531963) (lf 6174572564) (lf 139104127639757)) (node (node (lf 55528357437477) (lf 109963645616186) (lf 55528357437477) (lf 55528357437477)) (lf 140200551833759) (lf 69825498701915) (lf 8389492828)))) (node (node (node (node (lf 873787397950718084) (lf 140204310388959) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239724199971) (lf 128656283091016) (lf 30239724199971) (lf 30239724199971)) (lf 106115691323553) (lf 140202699612367)) (node (node (lf 139273) (lf 3162407) (lf 139273) (lf 139273)) (lf 1417261) (lf 44535120453701) (lf 130307497681093)) (node (node (lf 119309428007061) (lf 12214255621) (lf 119309428007061) (lf 119309428007061)) (lf 12349374612) (lf 8707854109071898132676) (lf 1925227)) (node (node (lf 14966579355) (lf 15301640209) (lf 14966579355) (lf 14966579355)) (lf 1532061) (lf 121510733439179) (lf 69826438324303))) (node (node (node (lf 1237127) (lf 141304157438144) (lf 1237127) (lf 1237127)) (node (lf 127005875364007) (lf 138553766936676) (lf 127005875364007) (lf 127005875364007)) (lf 441393450110713923) (lf 141302345490641)) (node (node (lf 10403094675) (lf 3211577) (lf 10403094675) (lf 10403094675)) (lf 1941677) (lf 128106595131529) (lf 495453140528185382)) (node (node (lf 10404368998033204142098) (lf 15704563818) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 855785096552431766) (lf 16040714443) (lf 131407411962059)) (node (node (lf 87046201075363972919820304) (lf 123155503644696) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 69823350956091) (lf 6241869901) (lf 1144045712428351662))) (node (node (node (lf 368669) (lf 3260685) (lf 368669) (lf 368669)) (lf 3837174995301750308872) (lf 55530505183301) (lf 7181475939)) (node (node (lf 30238247673875) (lf 3244363) (lf 30238247673875) (lf 30238247673875)) (lf 16040468655) (lf 120410416455883) (lf 8781695141208057757862)) (node (node (lf 6241361947) (lf 12886007872) (lf 6241361947) (lf 6241361947)) (lf 11511056563710617518104) (lf 123709085573321) (lf 68726792478765)) (node (node (lf 3422871587) (lf 139649252048936) (lf 3422871587) (lf 3422871587)) (lf 140200686117051) (lf 139103053766861) (lf 1859795))) (node (node (node (lf 647185) (lf 3227927) (lf 647185) (lf 647185)) (lf 58827831861283) (lf 5302198343) (lf 15772442819)) (node (node (lf 18143619768341) (lf 3309933) (lf 18143619768341) (lf 18143619768341)) (lf 91880723694654925561987088) (lf 5436448837) (lf 7047258185)) (node (node (lf 2214846487) (lf 10200743953) (lf 2214846487) (lf 2214846487)) (lf 279255615845777434) (lf 573462) (lf 1067481769849749676)) (node (node (lf 125905424130211) (lf 126456320278586) (lf 125905424130211) (lf 125905424130211)) (lf 9371810785588751483038) (lf 6510338079) (lf 16980484317))))) (node (node (node (node (node (lf 548899) (lf 8523726910) (lf 548899) (lf 548899)) (node (lf 125905692598437) (lf 119859653066816) (lf 125905692598437) (lf 125905692598437)) (lf 35738289111088) (lf 6376087583)) (node (node (lf 1302673) (lf 3244315) (lf 1302673) (lf 1302673)) (lf 102815948431523) (lf 6912860231) (lf 59930162520133)) (node (node (lf 31338296188949) (lf 3252619) (lf 31338296188949) (lf 31338296188949)) (lf 864788446912544912) (lf 7315628109) (lf 860201)) (node (node (lf 6375596059) (lf 12215001142) (lf 6375596059) (lf 6375596059)) (lf 279255615845777434) (lf 14564262040) (lf 8523735147))) (node (node (node (lf 565253) (lf 1153061708850118846) (lf 565253) (lf 565253)) (node (lf 88859811084653856798556166) (lf 126458467762266) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 17248559281) (lf 1843297)) (node (node (lf 1319057) (lf 3162411) (lf 1319057) (lf 1319057)) (lf 7315267629) (lf 468414498119122952) (lf 1062977070778040484)) (node (node (lf 7969822186296669536392) (lf 12885991488) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 34638307581975) (lf 7449747535) (lf 61030076801099)) (node (node (lf 1318945) (lf 15704662122) (lf 1318945) (lf 1318945)) (lf 1581213) (lf 120410684874907) (lf 140203773485287))) (node (node (node (lf 79790579942186610048679940) (lf 3227907) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8486322024707295297670) (lf 138554169589866) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13624729795) (lf 141302345474209)) (node (node (lf 945840594210685075) (lf 3309887) (lf 945840594210685075) (lf 945840594210685075)) (lf 7449485359) (lf 8560262138234951729288) (lf 131407277777095)) (node (node (lf 120409073885339) (lf 139271) (lf 120409073885339) (lf 120409073885339)) (lf 1515577) (lf 1712209) (lf 1062978719843958954)) (node (node (lf 106113677893785) (lf 139648178307096) (lf 106113677893785) (lf 106113677893785)) (lf 69823350956063) (lf 6510321741) (lf 7315726385))) (node (node (node (lf 1417361) (lf 3244303) (lf 1417361) (lf 1417361)) (lf 128104447402121) (lf 125907571876035) (lf 6913024035)) (node (node (lf 2080563219) (lf 3244369) (lf 2080563219) (lf 2080563219)) (lf 16040452263) (lf 120410416439491) (lf 7047274597)) (node (node (lf 10805813403) (lf 15033491552) (lf 10805813403) (lf 10805813403)) (lf 106115288719513) (lf 14698569923) (lf 8389500973)) (node (node (lf 11476983971) (lf 123157516910646) (lf 11476983971) (lf 11476983971)) (lf 140200686117023) (lf 1008927827197264028) (lf 139654554501302)))) (node (node (node (node (lf 1597573) (lf 69826371108926) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 128655746220096) (lf 1368103) (lf 1368103)) (lf 35737886392352) (lf 8523603999)) (node (node (lf 1433735) (lf 3244321) (lf 1433735) (lf 1433735)) (lf 129204361715875) (lf 127007486189767) (lf 486445941139456068)) (node (node (lf 252219172996677640) (lf 1089543) (lf 252219172996677640) (lf 252219172996677640)) (lf 3691405331) (lf 15906480331) (lf 128108608659625)) (node (node (lf 3468267126628559306774) (lf 12886089792) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 105015911211163) (lf 423388948615217178) (lf 7449927759))) (node (node (node (lf 1613957) (lf 141304359002337) (lf 1613957) (lf 1613957)) (node (lf 127004935774371) (lf 125359358771296) (lf 127004935774371) (lf 127004935774371)) (lf 1597507) (lf 53332622934096)) (node (node (lf 1543675923) (lf 3309867) (lf 1543675923) (lf 1543675923)) (lf 1417387) (lf 119310502125765) (lf 1892455)) (node (node (lf 17044376608787) (lf 15033171973) (lf 17044376608787) (lf 17044376608787)) (lf 279253966913847318) (lf 7449731143) (lf 495455339819909162)) (node (node (lf 53330676293663) (lf 17046839422) (lf 53330676293663) (lf 53330676293663)) (lf 2072749) (lf 990912328639266970) (lf 140203773485231))) (node (node (node (lf 6198790635083801870468) (lf 3350935) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 26940786663433) (lf 15235375299) (lf 8302034753247350751392)) (node (node (lf 1946361877) (lf 3342661) (lf 1946361877) (lf 1946361877)) (lf 4228243495) (lf 58829979623499) (lf 128108608413863)) (node (node (lf 120409073868947) (lf 10201653272) (lf 120409073868947) (lf 120409073868947)) (lf 31339772715033) (lf 53331750395977) (lf 8389501035)) (node (node (lf 7084274890716363292816) (lf 109962437656616) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 69823216705583) (lf 68725987057693) (lf 60480387940400))) (node (node (node (lf 1679493) (lf 3178773) (lf 1679493) (lf 1679493)) (lf 8560081976655523119240) (lf 8412634141899923931268) (lf 15504023779)) (node (node (lf 87421443301523) (lf 3277149) (lf 87421443301523) (lf 87421443301523)) (lf 35737416622121) (lf 981897982156300482) (lf 860263)) (node (node (lf 10805813397) (lf 15436144742) (lf 10805813397) (lf 10805813397)) (lf 12416524441) (lf 753732) (lf 139104127639781)) (node (node (lf 1351717) (lf 138550679928886) (lf 1351717) (lf 1351717)) (lf 140200551866543) (lf 1826911) (lf 1024092)))) (node (node (node (node (lf 1335443) (lf 141304358887647) (lf 1335443) (lf 1335443)) (node (lf 30239724216359) (lf 123158724870216) (lf 30239724216359) (lf 30239724216359)) (lf 17248559295) (lf 123710025195679)) (node (node (lf 1695919) (lf 3195173) (lf 1695919) (lf 1695919)) (lf 1053937981860438178) (lf 1035941177416278150) (lf 130307766132963)) (node (node (lf 119307280507029) (lf 1187973) (lf 119307280507029) (lf 119307280507029)) (lf 1515685) (lf 14832738501) (lf 128108541542568)) (node (node (lf 14966595743) (lf 14630920282) (lf 14966595743) (lf 14966595743)) (lf 12953542813) (lf 122610379350227) (lf 69826438324327))) (node (node (node (lf 319495) (lf 141304291885280) (lf 319495) (lf 319495)) (node (lf 100617059360931) (lf 139653010145376) (lf 100617059360931) (lf 100617059360931)) (lf 5033746499) (lf 53332488618016)) (node (node (lf 3422740499) (lf 3227955) (lf 3422740499) (lf 3422740499)) (lf 15906250925) (lf 119311039013061) (lf 495453140528414790)) (node (node (lf 50031738740763) (lf 15435874309) (lf 50031738740763) (lf 50031738740763)) (lf 135802505339063) (lf 16040730831) (lf 131407546245291)) (node (node (lf 53330676293657) (lf 105563317338136) (lf 53330676293657) (lf 53330676293657)) (lf 35738356244535) (lf 53332555817037) (lf 1144045712696983726))) (node (node (node (lf 368657) (lf 3178765) (lf 368657) (lf 368657)) (lf 3837138962656239321096) (lf 5167947843) (lf 9445746396616225063072)) (node (node (lf 10537345173) (lf 3342663) (lf 10537345173) (lf 10537345173)) (lf 11879702699) (lf 12175328513094859710530) (lf 135805189808295)) (node (node (lf 1286173) (lf 12482723847) (lf 1286173) (lf 1286173)) (lf 4362543145) (lf 101553310987325458780586000) (lf 59930565189709)) (node (node (lf 2885984291) (lf 126455112319016) (lf 2885984291) (lf 2885984291)) (lf 96111964126363120197550110) (lf 123709890977997) (lf 802866))) (node (node (node (lf 918828892453732484) (lf 3326229) (lf 918828892453732484) (lf 918828892453732484)) (lf 1400875) (lf 1630279) (lf 15772475619)) (node (node (lf 711652314142883974) (lf 3318163) (lf 711652314142883974) (lf 711652314142883974)) (lf 3288703017) (lf 5167996997) (lf 7047274537)) (node (node (lf 1810589) (lf 16912539772) (lf 1810589) (lf 1810589)) (lf 34638576115755) (lf 6375923735) (lf 139104127639725)) (node (node (lf 10773096719422698307588) (lf 119859250413626) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 7084410014100092207262) (lf 53332690034719) (lf 141304224653533)))) (node (node (node (node (lf 1089541) (lf 140204310388927) (lf 1089541) (lf 1089541)) (node (lf 56628003266595) (lf 138551887888456) (lf 56628003266595) (lf 56628003266595)) (lf 141300197744817) (lf 140202699612319)) (node (node (lf 270353) (lf 3211559) (lf 270353) (lf 270353)) (lf 3288703019) (lf 40136939708425) (lf 130307766132933)) (node (node (lf 119309428072601) (lf 12214902838) (lf 119309428072601) (lf 119309428072601)) (lf 1499191) (lf 1695823) (lf 61030211084387)) (node (node (lf 12819095703) (lf 15302008932) (lf 12819095703) (lf 12819095703)) (lf 2072763) (lf 121510733439131) (lf 69826438324271))) (node (node (node (lf 1368199) (lf 3162371) (lf 1368199) (lf 1368199)) (node (lf 6715398561535624495238) (lf 139653278580836) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 13356277955) (lf 123710025113761)) (node (node (lf 14161191059) (lf 3309881) (lf 14161191059) (lf 14161191059)) (lf 1433647) (lf 128107668971721) (lf 495452590436827174)) (node (node (lf 102815008792731) (lf 16912449541) (lf 102815008792731) (lf 102815008792731)) (lf 1107989974287311014) (lf 14966972615) (lf 131407411765419)) (node (node (lf 123705863954589) (lf 125354526933016) (lf 123705863954589) (lf 123705863954589)) (lf 35738356211759) (lf 8389369947) (lf 7449976913))) (node (node (node (lf 630813) (lf 3293453) (lf 630813) (lf 630813)) (lf 97318121824421) (lf 6778593349) (lf 6778806339)) (node (node (lf 1677910035) (lf 3293515) (lf 1677910035) (lf 1677910035)) (lf 11745452199) (lf 129206509478091) (lf 9076843046387410583718)) (node (node (lf 2214830101) (lf 13422878792) (lf 2214830101) (lf 2214830101)) (lf 12953526455) (lf 123709085556937) (lf 8389501029)) (node (node (lf 6644097059) (lf 102266795671606) (lf 6644097059) (lf 6644097059)) (lf 106115691372719) (lf 139103053766813) (lf 16510632146))) (node (node (node (lf 385055) (lf 3277079) (lf 385055) (lf 385055)) (lf 10994520702001000833058) (lf 56630151028807) (lf 15772442787)) (node (node (lf 13745439023113) (lf 3342701) (lf 13745439023113) (lf 13745439023113)) (lf 97318524526761) (lf 6241787981) (lf 7047258153)) (node (node (lf 4228128799) (lf 10201735192) (lf 4228128799) (lf 4228128799)) (lf 34088820293674) (lf 6308806678) (lf 1135037413930401964)) (node (node (lf 11611185315) (lf 128655343566906) (lf 11611185315) (lf 11611185315)) (lf 9371810785588483047582) (lf 69825498701903) (lf 140754468831452))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 8523595838) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15369314469) (lf 123158187999296) (lf 15369314469) (lf 15369314469)) (lf 35738289111072) (lf 69825364451407)) (node (node (lf 1433745) (lf 3277083) (lf 1433745) (lf 1433745)) (lf 129204227498147) (lf 98531217785703672605851654) (lf 55531981545509)) (node (node (lf 252219172996694036) (lf 3187075) (lf 252219172996694036) (lf 252219172996694036)) (lf 864788446778294416) (lf 14027432139) (lf 7047028777)) (node (node (lf 4228112407) (lf 12482723857) (lf 4228112407) (lf 4228112407)) (lf 12819325099) (lf 123159866572952) (lf 7449960527))) (node (node (node (lf 1122437) (lf 1153061708849987774) (lf 1122437) (lf 1122437)) (node (lf 88859811120685952352403462) (lf 128657491050586) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 17248559265) (lf 53332690051153)) (node (node (lf 1450129) (lf 3195179) (lf 1450129) (lf 1450129)) (lf 7315234853) (lf 468418346611163144) (lf 1044961022799544484)) (node (node (lf 7969822190145161576584) (lf 13422862408) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 279253966913945638) (lf 5302214727) (lf 495455339820105802)) (node (node (lf 35736342749213) (lf 16912449553) (lf 35736342749213) (lf 35736342749213)) (lf 2072769) (lf 999920078253867210) (lf 131407411994831))) (node (node (node (lf 79791760533807327459983364) (lf 3260675) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1384489) (lf 139653681234026) (lf 1384489) (lf 1384489)) (lf 14161600707) (lf 141302345441441)) (node (node (lf 1220629) (lf 3350935) (lf 1220629) (lf 1220629)) (lf 3154468903) (lf 8560262142083443769480) (lf 131407277777063)) (node (node (lf 102815008776339) (lf 1187847) (lf 102815008776339) (lf 102815008776339)) (lf 35737953558569) (lf 53331750412361) (lf 1071985919098699946)) (node (node (lf 123705863938201) (lf 100066832859176) (lf 123705863938201) (lf 123705863938201)) (lf 34638576148527) (lf 8389402717) (lf 7315529777))) (node (node (node (lf 1679505) (lf 3260687) (lf 1679505) (lf 1679505)) (lf 128105521160357) (lf 125907840311491) (lf 7181459523)) (node (node (lf 3691175955) (lf 3342673) (lf 3691175955) (lf 3691175955)) (lf 16040583343) (lf 129206509461699) (lf 7047274597)) (node (node (lf 10537361557) (lf 15301640199) (lf 10537361557) (lf 10537361557)) (lf 101717107875993) (lf 14698569875) (lf 68726792429645)) (node (node (lf 15235080355) (lf 125356540198966) (lf 15235080355) (lf 15235080355)) (lf 105015911309487) (lf 1135030266232520860) (lf 2072701)))) (node (node (node (node (lf 1204359) (lf 141304358953199) (lf 1204359) (lf 1204359)) (node (lf 25841275035683) (lf 138551351017536) (lf 25841275035683) (lf 25841275035683)) (lf 12953575609) (lf 105785658228184424664121374)) (node (node (lf 1695879) (lf 3277089) (lf 1695879) (lf 1695879)) (lf 129205167055019) (lf 127007486173379) (lf 486445941139456036)) (node (node (lf 88520954929301) (lf 1106053) (lf 88520954929301) (lf 88520954929301)) (lf 3959840803) (lf 14027432133) (lf 128108608430249)) (node (node (lf 10805829787) (lf 13422362641) (lf 10805829787) (lf 10805829787)) (lf 104466155389082) (lf 51683221266458) (lf 7449927727))) (node (node (node (lf 1105927) (lf 141304359002305) (lf 1105927) (lf 1105927)) (node (lf 100617059377319) (lf 126458870415456) (lf 100617059377319) (lf 100617059377319)) (lf 4765294659) (lf 53332622934048)) (node (node (lf 1812111379) (lf 3211569) (lf 1812111379) (lf 1812111379)) (lf 15906218155) (lf 128106595147973) (lf 61029808365639)) (node (node (lf 32437539397651) (lf 15033475168) (lf 32437539397651) (lf 32437539397651)) (lf 279253416822489110) (lf 7449862223) (lf 486447590205374506)) (node (node (lf 35736342732825) (lf 92369177608216) (lf 35736342732825) (lf 35736342732825)) (lf 2072733) (lf 999919527894007962) (lf 140203773452495))) (node (node (node (lf 7379382255801213173892) (lf 3178761) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 31339370061861) (lf 8338874188302428700867) (lf 9445746397716005191840)) (node (node (lf 10182728842672787832836) (lf 3162439) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 7449468967) (lf 58829979639883) (lf 131407143526567)) (node (node (lf 837756402579759250) (lf 11275395112) (lf 837756402579759250) (lf 837756402579759250)) (lf 3825655849) (lf 5436448841) (lf 7315742797)) (node (node (lf 8265006124671624773776) (lf 119858042454056) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823216705567) (lf 8389369933) (lf 60480119504944))) (node (node (node (lf 1417373) (lf 3195157) (lf 1417373) (lf 1417373)) (lf 8560118005452542083208) (lf 1026930679425286276) (lf 15772459235)) (node (node (lf 100615582834835) (lf 3342685) (lf 100615582834835) (lf 100615582834835)) (lf 3288719401) (lf 1053955576194228418) (lf 7047274569)) (node (node (lf 1319069) (lf 15704342535) (lf 1319069) (lf 1319069)) (lf 106115288604825) (lf 753684) (lf 130307900350669)) (node (node (lf 55528088969251) (lf 139650191573046) (lf 55528088969251) (lf 55528088969251)) (lf 140200551866527) (lf 6510338139) (lf 8389492828)))) (node (node (node (node (lf 1597587) (lf 141304358887615) (lf 1597587) (lf 1597587)) (node (lf 56628003282983) (lf 125357748158536) (lf 56628003282983) (lf 56628003282983)) (lf 106115691389089) (lf 140202833862863)) (node (node (lf 927837191354318982) (lf 3227941) (lf 927837191354318982) (lf 927837191354318982)) (lf 1053944579064430763) (lf 1035941177349128326) (lf 128108474425541)) (node (node (lf 119309428007063) (lf 10201636888) (lf 119309428007063) (lf 119309428007063)) (lf 1515669) (lf 15906480325) (lf 128108541313192)) (node (node (lf 10671579287) (lf 15033171985) (lf 10671579287) (lf 10671579287)) (lf 16980123835) (lf 122610379350219) (lf 61030076833871))) (node (node (node (lf 581639) (lf 141304291885248) (lf 581639) (lf 581639)) (node (lf 127005338427555) (lf 126459138850916) (lf 127005338427555) (lf 127005338427555)) (lf 6644359235) (lf 123710025212121)) (node (node (lf 225194276496244755) (lf 3309875) (lf 225194276496244755) (lf 225194276496244755)) (lf 1417381) (lf 128107132035269) (lf 495453140528414758)) (node (node (lf 50031738707987) (lf 15436128358) (lf 50031738707987) (lf 50031738707987)) (lf 105015642742935) (lf 13893198023) (lf 130307900334283)) (node (node (lf 87045020344130017658339344) (lf 109961363914776) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738356244527) (lf 68725987057755) (lf 1076488969238724782))) (node (node (node (lf 630801) (lf 3195149) (lf 630801) (lf 630801)) (lf 3837174991453258285064) (lf 6778560579) (lf 1859683)) (node (node (lf 702645114753925252) (lf 3162443) (lf 702645114753925252) (lf 702645114753925252)) (lf 11879702695) (lf 12175328519692063703115) (lf 9076870068535266394310)) (node (node (lf 2214830107) (lf 12483354682) (lf 2214830107) (lf 2214830107)) (lf 4362543129) (lf 114912858317001) (lf 59930565189677)) (node (node (lf 3422855203) (lf 128654135607336) (lf 3422855203) (lf 3422855203)) (lf 96114251522628260181950494) (lf 139103322218715) (lf 2023651))) (node (node (node (lf 253969) (lf 3162391) (lf 253969) (lf 253969)) (lf 58827831877675) (lf 4899528771) (lf 15504007363)) (node (node (lf 819742003734659206) (lf 3342687) (lf 819742003734659206) (lf 819742003734659206)) (lf 4362477613) (lf 6241755211) (lf 57731273269289)) (node (node (lf 1302559) (lf 17046683655) (lf 1302559) (lf 1302559)) (lf 34638576115739) (lf 770118) (lf 139104127590605)) (node (node (lf 10773348923200854310916) (lf 123157785346106) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 9371810785588751548590) (lf 6510338127) (lf 17249050861)))) (node (node (node (node (lf 73733) (lf 140204310257855) (lf 73733) (lf 73733)) (node (lf 56628540137507) (lf 139651399532616) (lf 56628540137507) (lf 56628540137507)) (lf 141300197744801) (lf 1008928926708908190)) (node (node (lf 401425) (lf 3227943) (lf 401425) (lf 401425)) (lf 3020251173) (lf 44535120437257) (lf 130307766132901)) (node (node (lf 6789122479188201341064) (lf 12482723845) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34638307680295) (lf 5436465227) (lf 61030211084363)) (node (node (lf 14966579351) (lf 15435874321) (lf 14966579351) (lf 14966579351)) (lf 16980074669) (lf 122610245066955) (lf 69826438291535))) (node (node (node (lf 1630343) (lf 3187075) (lf 1630343) (lf 1630343)) (node (lf 8486285992611741450374) (lf 128658296356966) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13624713411) (lf 141302345490593)) (node (node (lf 10403111059) (lf 3162431) (lf 10403111059) (lf 10403111059)) (lf 3288719403) (lf 8560262142083443769540) (lf 128108608643271)) (node (node (lf 120407194837147) (lf 16912523388) (lf 120407194837147) (lf 120407194837147)) (lf 1107989974287310998) (lf 16040714439) (lf 1071986469458690250)) (node (node (lf 106113677910169) (lf 126454038577176) (lf 106113677910169) (lf 106113677910169)) (lf 35738356211743) (lf 6241869853) (lf 7449976881))) (node (node (node (lf 630829) (lf 3326221) (lf 630829) (lf 630829)) (lf 92919941079177) (lf 6778626117) (lf 6778806307)) (node (node (lf 30238650343447) (lf 3342667) (lf 30238650343447) (lf 30238650343447)) (lf 12819226795) (lf 120410282221763) (lf 9076870068535266164902)) (node (node (lf 6241394717) (lf 14630469639) (lf 6241394717) (lf 6241394717)) (lf 12416639145) (lf 941365585509941392) (lf 7315693645)) (node (node (lf 6644129827) (lf 105565330604086) (lf 6644129827) (lf 6644129827)) (lf 106115691372703) (lf 139103322218701) (lf 17114783975))) (node (node (node (lf 647199) (lf 3326231) (lf 647199) (lf 647199)) (lf 10994736874783114616866) (lf 6912811079) (lf 8634112179769926238370)) (node (node (lf 31337759301653) (lf 3211631) (lf 31337759301653) (lf 31337759301653)) (lf 106114751783081) (lf 7315529805) (lf 7047258185)) (node (node (lf 6375612447) (lf 11274616849) (lf 6375612447) (lf 6375612447)) (lf 34088820293658) (lf 123709622395033) (lf 1135037413527748780)) (node (node (lf 125905692565667) (lf 138550948364346) (lf 125905692565667) (lf 125905692565667)) (lf 9371806279240076607646) (lf 69825498701855) (lf 2089087))))) (node (node (node (node (node (lf 1204357) (lf 69826371108926) (lf 1204357) (lf 1204357)) (node (lf 15369347237) (lf 125357211287616) (lf 15369347237) (lf 15369347237)) (lf 35738289045536) (lf 69825364451359)) (node (node (lf 1695889) (lf 3178785) (lf 1695889) (lf 1695889)) (lf 129205167038635) (lf 113812943986883) (lf 59930430971973)) (node (node (lf 252215324504653832) (lf 3219847) (lf 252215324504653832) (lf 252215324504653832)) (lf 3959873587) (lf 13758980293) (lf 7047028777)) (node (node (lf 6375596055) (lf 12483436602) (lf 6375596055) (lf 6375596055)) (lf 12819325083) (lf 1794139) (lf 7449960495))) (node (node (node (lf 1220741) (lf 1153061708313116862) (lf 1220741) (lf 1220741)) (node (lf 96218610196643) (lf 138553095848026) (lf 96218610196643) (lf 96218610196643)) (lf 141300197630113) (lf 53332689952801)) (node (node (lf 1712273) (lf 3244331) (lf 1712273) (lf 1712273)) (lf 11879686315) (lf 468418346611146760) (lf 1062975421309026468)) (node (node (lf 7969822190145161560200) (lf 14630469637) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 279253966913945622) (lf 6375989323) (lf 495455339820105770)) (node (node (lf 35736342749209) (lf 16912621692) (lf 35736342749209) (lf 35736342749209)) (lf 16980123821) (lf 999920078253867162) (lf 131407411994799))) (node (node (node (lf 79791760605864921497911300) (lf 3293443) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786663461) (lf 139654889193596) (lf 26940786663461) (lf 26940786663461)) (lf 15235342531) (lf 141302345375905)) (node (node (lf 1677893651) (lf 3178821) (lf 1677893651) (lf 1677893651)) (lf 4228243499) (lf 8560262142083443753096) (lf 135805324288199)) (node (node (lf 120407194820755) (lf 1105937) (lf 120407194820755) (lf 120407194820755)) (lf 35737953558553) (lf 5436465225) (lf 1941613)) (node (node (lf 123708011454621) (lf 102265856147496) (lf 123708011454621) (lf 123708011454621)) (lf 34638576148511) (lf 6510321693) (lf 60480388137040))) (node (node (node (lf 1286277) (lf 3293455) (lf 1286277) (lf 1286277)) (lf 6789194545579406164104) (lf 125907840344261) (lf 7181459491)) (node (node (lf 3691241495) (lf 3178845) (lf 3691241495) (lf 3691241495)) (lf 8781505959783715651750) (lf 129207314800843) (lf 57731273498697)) (node (node (lf 1286299) (lf 15301927012) (lf 1286299) (lf 1286299)) (lf 12953526441) (lf 119860928987282) (lf 68726792429613)) (node (node (lf 15235113123) (lf 126456051843126) (lf 15235113123) (lf 15235113123)) (lf 105015911309471) (lf 1135028616763637916) (lf 8389492828)))) (node (node (node (node (lf 1335431) (lf 141304358953183) (lf 1335431) (lf 1335431)) (node (lf 30239321546787) (lf 139650862661696) (lf 30239321546787) (lf 30239321546787)) (lf 12953575601) (lf 123710025195727)) (node (node (lf 1433759) (lf 3326241) (lf 1433759) (lf 1433759)) (lf 129205167022243) (lf 927851487757353094) (lf 468429893160960036)) (node (node (lf 84122774184073) (lf 1187845) (lf 84122774184073) (lf 84122774184073)) (lf 3959840787) (lf 14832771277) (lf 128108474212521)) (node (node (lf 10805829783) (lf 13422960712) (lf 10805829783) (lf 10805829783)) (lf 1581243) (lf 50583642390554) (lf 8523735119))) (node (node (node (lf 73735) (lf 141304358772929) (lf 73735) (lf 73735)) (node (lf 127005338443943) (lf 128657893703776) (lf 127005338443943) (lf 127005338443943)) (lf 5033730115) (lf 436900847076114464)) (node (node (lf 3422724115) (lf 3309873) (lf 3422724115) (lf 3422724115)) (lf 11879686309) (lf 119311039013063) (lf 56631493189671)) (node (node (lf 50031738724379) (lf 15301640197) (lf 50031738724379) (lf 50031738724379)) (lf 105015777091751) (lf 14027448523) (lf 495454789460115498)) (node (node (lf 53328528777241) (lf 100065759117336) (lf 53328528777241) (lf 53328528777241)) (lf 1135012671697289372) (lf 1810525) (lf 140203773452463))) (node (node (node (lf 7379454313395251101828) (lf 3211529) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 26940786647049) (lf 1613893) (lf 9445746397716005126304)) (node (node (lf 10268876947) (lf 3211591) (lf 10268876947) (lf 10268876947)) (lf 7449600047) (lf 58829979607107) (lf 135805726941351)) (node (node (lf 981871590655615122) (lf 12214255623) (lf 981871590655615122) (lf 981871590655615122)) (lf 3825655833) (lf 6510223437) (lf 7315742765)) (node (node (lf 1335331) (lf 123156577386536) (lf 1335331) (lf 1335331)) (lf 69823216672815) (lf 8389369885) (lf 59380607877168))) (node (node (node (lf 1679517) (lf 3227925) (lf 1679517) (lf 1679517)) (lf 8560118009301034123400) (lf 1026932878448541828) (lf 15369789635)) (node (node (lf 100615985504407) (lf 3162463) (lf 100615985504407) (lf 100615985504407)) (lf 4362477615) (lf 1679437) (lf 7047274537)) (node (node (lf 1286293) (lf 15704580202) (lf 1286293) (lf 1286293)) (lf 864792845495894168) (lf 557076) (lf 130307900350637)) (node (node (lf 55528357404707) (lf 105565599039546) (lf 55528357404707) (lf 55528357404707)) (lf 140200551833775) (lf 53332690034767) (lf 8389492828)))) (node (node (node (node (lf 1597603) (lf 141304358756543) (lf 1597603) (lf 1597603)) (node (lf 56628540153895) (lf 126457259802696) (lf 56628540153895) (lf 56628540153895)) (lf 141300197744825) (lf 140202833862815)) (node (node (lf 1187857) (lf 3309861) (lf 1187857) (lf 1187857)) (lf 1053944578930204834) (lf 1646665) (lf 128108474425509)) (node (node (lf 119307817394325) (lf 11275378728) (lf 119307817394325) (lf 119307817394325)) (lf 1351829) (lf 15906611405) (lf 128108407095464)) (node (node (lf 12819095707) (lf 15033573472) (lf 12819095707) (lf 12819095707)) (lf 1532077) (lf 122610379350171) (lf 61030076833839))) (node (node (node (lf 1122439) (lf 141304291655872) (lf 1122439) (lf 1122439)) (node (lf 127005875298467) (lf 128658162139236) (lf 127005875298467) (lf 127005875298467)) (lf 6644392003) (lf 123710025179297)) (node (node (lf 10134659219) (lf 3178809) (lf 10134659219) (lf 10134659219)) (lf 15906218149) (lf 128107668906181) (lf 468430992672604198)) (node (node (lf 10404224882845128286226) (lf 15704342533) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 135801968320663) (lf 14966972619) (lf 130307900137643)) (node (node (lf 87046200935750735069642768) (lf 119856968712216) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738356244511) (lf 53332555816989) (lf 1144045712696787118))) (node (node (node (lf 368645) (lf 3244301) (lf 368645) (lf 368645)) (lf 3837174995301750325256) (lf 5167980613) (lf 6913040483)) (node (node (lf 1237015) (lf 3195211) (lf 1237015) (lf 1237015)) (lf 12819243183) (lf 113813212455107) (lf 9076870068535266394278)) (node (node (lf 1946378261) (lf 12885426183) (lf 1946378261) (lf 1946378261)) (lf 3825541145) (lf 123709085573325) (lf 68726792478797)) (node (node (lf 2886000675) (lf 138549740404776) (lf 2886000675) (lf 2886000675)) (lf 106115691405495) (lf 123709890977949) (lf 2023635))) (node (node (node (lf 385041) (lf 3211543) (lf 385041) (lf 385041)) (lf 58827831894059) (lf 56629748359235) (lf 15504007331)) (node (node (lf 1253401) (lf 3309923) (lf 1253401) (lf 1253401)) (lf 4362477609) (lf 7315497035) (lf 860261)) (node (node (lf 2214846491) (lf 17046757502) (lf 2214846491) (lf 2214846491)) (lf 32439015923739) (lf 770070) (lf 139104127590573)) (node (node (lf 11342749859) (lf 125356808634426) (lf 11342749859) (lf 11342749859)) (lf 9371810785588751548574) (lf 8523620447) (lf 17249050845)))) (node (node (node (node (lf 172037) (lf 140203773386943) (lf 172037) (lf 172037)) (node (lf 56628540203047) (lf 123159932829786) (lf 56628540203047) (lf 56628540203047)) (lf 17248559289) (lf 1144037465621381278)) (node (node (lf 663569) (lf 3309863) (lf 663569) (lf 663569)) (lf 7315234859) (lf 57729796874249) (lf 128108474179749)) (node (node (lf 7969714099905612644488) (lf 12483338298) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 34638307680279) (lf 5436465223) (lf 61030211084331)) (node (node (lf 14966841503) (lf 15436226662) (lf 14966841503) (lf 14966841503)) (lf 16980074653) (lf 122610245066907) (lf 69826438291503))) (node (node (node (lf 1122313) (lf 3195139) (lf 1122313) (lf 1122313)) (node (lf 8486322021408760414342) (lf 138553901154406) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 14161584323) (lf 141302345474265)) (node (node (lf 14161207443) (lf 3211583) (lf 14161207443) (lf 14161207443)) (lf 3288719399) (lf 7969930299079227113608) (lf 128108608643239)) (node (node (lf 102814874558611) (lf 17046683653) (lf 102814874558611) (lf 102814874558611)) (lf 1107986675685179542) (lf 16040845519) (lf 1071986469458690218)) (node (node (lf 123705863954585) (lf 128653061865496) (lf 123705863954585) (lf 123705863954585)) (lf 69823350956087) (lf 68725718605901) (lf 7449944113))) (node (node (node (lf 9887797121271134814212) (lf 3162383) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 128104447402149) (lf 97926681079912863791333380) (lf 7181492323)) (node (node (lf 2080579607) (lf 3178833) (lf 2080579607) (lf 2080579607)) (lf 16040452267) (lf 129206375243971) (lf 9076870067985174806694)) (node (node (lf 6241361941) (lf 14630838362) (lf 6241361941) (lf 6241361941)) (lf 12416639129) (lf 1008921229322190992) (lf 7315693613)) (node (node (lf 11208532131) (lf 109963377180726) (lf 11208532131) (lf 11208532131)) (lf 140200686117047) (lf 139103322218653) (lf 17114783927))) (node (node (node (lf 647215) (lf 3162395) (lf 647215) (lf 647215)) (lf 102816082665643) (lf 5302181955) (lf 1876069)) (node (node (lf 18143619768329) (lf 3285391) (lf 18143619768329) (lf 18143619768329)) (lf 106114751766697) (lf 6241755205) (lf 7047258153)) (node (node (lf 2080595991) (lf 11275477032) (lf 2080595991) (lf 2080595991)) (lf 34088820228122) (lf 15034163400) (lf 1957999)) (node (node (lf 15369281699) (lf 139650460008506) (lf 15369281699) (lf 15369281699)) (lf 1581121) (lf 6376087631) (lf 69826438225983))))))
set_option maxRecDepth 524288 in
private def p2438095 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x260a5f2c2370dbd2f8e11b86da97c316c42b64bdf80ca01842f14bdd83662cba5edc0f70b012f663a489a297af13b42d64bd58b5e15b25e9c67d0fb52f463c986b2979f0c1c1934bcd8aa21f1a5e5c5510f9d2f261a9897f17830294050823104cd2eee3c986b48fdb03845e140dd81ba25fc37f81ed03e207ac4d1806112261d4c3f6899717762efc18c845b018a263c2b6857d12f603541ab80a9178a269c1d28bc113152eee4d180dd12fe07c40f686ff0cb22f144d38bb712f62f243a9856b0ada11545dd4bc9934603744bf86ff0cb21d4c1a18bc5134e0e6c4c387d3061e0e944c58bb712f616145e0c1ed03e22514487809708aa15a4002883b107a214c02f81ad17811fb632c81eb0c4616045e4856b0ada1a240628319176e1fb44d34bc98cb2251448780970b8a171c4d3805f10a620f441d8bb7177e11541cd8005130e2f1e18787d2976f0d7c5db8982978b1d443f44bc387660c9a3a9c6590ea611743454bc18816093c0854bbf8ade2ef60628318977725144878097018e032c53c4bb78736295c4c340dd81ba16144d14ba386860cac1df8ba28b0b19643a486f70d15037606e899f03d6268c05280a10b0a260c118835d04cd2e3e002889b107f241c41f4585971e16144cf412b8362039409585f9077a062a2c2c1eb089e1614070897b06d62eda5dcc1b1150f2a1c0404bb7814a0284138870d0afd16164cb858512f615dc2fb85ed1356264c1b587dd014a02844a4891304ce09c411586bf151f2a3c3ed4bb58fd2269a2c2c0a7014203dc2c2870d09822ece2398578971f1a244cf865917661c345c74a7780be29dc44c4bb3889e029c050845b131e15f4260897b176311cc5d7c0e10af12106150840a81bb268c32c87490f021b8c12281eb128a243c05280a1012e1a2c35a86b30f8e1f2410581d1085a126428f82a104ce0d0c0f9836b06ba2244449897b130620f442080dd1076213c0028047018e041a5d6c72f0e4e13dc2684bab8f262d225d4c1ab077a10225d3c349174b0e944c54ba386ce262a06ec945121e025c06c80dd14bd2e863bf8b9f84161ad25cec74915852e6e5518982973311f44c74b978bee20025cac74917092e4e38686d49723214c02f4b8f970a263a5c6c26f0462260a5c5c997171317143f34b878e1a0d5c4bf4b858dfa2de253fc83d14fd2e0e23e857497031d443f34b7f8e8e1f9a5bec3df08512dee3a587e696f3116c3454b778fb611245b585990ff5201e1dc880691ab241446a4b75887a141c2374b7386c22dc6118826e95cf0ea45734b6f86c20cea5b6c5dd0eea1fea5b5caa909d52d9e289846e96cb2d943ba877716cd2da633586a496cf0ea40394b658ff62d8e1d38a8c96c301040854a8d8bb62a325afc3df10492d761b681c902492d6e24586d496b3089c1364b578efe200a5aac7470d412d4e3bf880096a317b43164b4f88e61b7a5a6c3c916052d2e15a807296930efc4014b478caa082c36b4b458ce61b525a1c20b067d2d063a387ca967f17dc59ec3bf10092cee102826c96730bdc12c486990d224ca460c08107a6219447f88c0966f0ee44024b358cbe1bac5354b338cda1f6a598c875120a221a586c521161923be48288ee965b008c00e8701165921a656f892e909702044258868965f15443184b2d8aa2129a595c14b07192ca63ce8800964f1a9c592c7470fd12c8e3ef83df15d92c863c48b1f8cae1aca58ec47d1637195c35b4b1987ae0cf258bc2310dad2c563d6882096271e7c4014b1185c20252587c5fb0c622c36291880096170c1c192487f920a21fa584c5eb10092c1e402852d10052c164838880960717dc4024b018fc22bb257fc3b110092bf63c7880095f718044024af98dd62bde32f86b495eb1ddc0394af38bd62002578c023003e15ba577c5f110092bb61ad833c95d70ec4574c35d06712b9e1d3807295cb0d7419f4ae38f12200a56fc65715bd2b863ad892e95bf008c010868e95bb16d43f54adb88f61aca44ec90311392b6641687fa95af120c2ba852d0d652b56239857495a7008400e825891a3240c4684ad18cbe1f4a567c79310052b362ff8acb890615d2454c88511fe22a2564c6610fa52b1e2898072958b116c3474ac38cae1a32554c50915512b0615e827a957f1a94351851508d12ad629e8ab4957b1ebc29e809495770a3c3a24ab98cb21d243934ab78cb21d443924ab585ca0252559c67700312ac610581e8955f0a241c64aad8f0228b2555c577137203844f14aa98a161fea553c56b08e6113c2264aa58e921a2a551c0e701ca297a550c749153f1e043e34a9d818a15b254dc14b0b4d2a662398540952f03841934a95842e0c92549c5170e792a463ee86730fb52a3e2b2856300312a362ec807295170e7c5344a898e7e1d1415c850b00e52a1e4308a8580be2a0e420885495031e0435a4a7f9076001253ec67909d21d0a53dc6790cf6006253cc00500be20ec53bc90510a529d637b868c94e702042a98a6d94da217a538ca6d114529be46a8a6d920a237a535c47d0d6529a63b9877100e5299e27386190b4929961e4880294c7116c5094a61890e138c2264a5f843a087c52ec00514b7020441f890710c12966430808094af0c1c3e94a55888210f439e4a5386ca0492528c2310db5293e10286a4949b2774525c3531389292637b86eb1469) (q (ReplayFast.packedGroup 6 0x20b44c54c758f821022639c45b094131c632b875b16f131be3bf873e98db1dfc3e347238762200a2f3c7811345178e08c80a70146018403287230bc6179c3fb865098d72e0c4c74c6987360fca633c99f0f26268a225c77f08953196020825498c701042514c618bda15d262fc47d18bb15442504c578bda164a623c5f11001308e33582050e161a925efc3b910052ede3d189a301ba1be45f648638026005c2b3472393262f7c31f811900c201942d787230c0217fc30189ab0bce2edc4c187df1042209461e83b107d2262c431834318960d4c4bd897f0afa263c2b6856b018a116c614831890c7261c4c5877f128a025c487856b089e308c4cf86eb188e266c32b84550fa62f1c35a830d000a210c481886308060afc0404c479316021404387b50ed619b43538403040a311a611c7a3184631544cd8c5718b725fc62cc2f70805315e05280a10e1608c41ae826e98ab268c3a48c5381ba19643464c238dc21bdc381899b12fe08145b44bb7932618044d586030bfe2e9c2b6856b1846267c3ee8821104a1dfc3d183b118a603845db897b0e0215f44c74c53864e0c1c628c39b130d2ede4d1844f018a251405180a1012e243c06b80e1015625ec2be811d131e116c228899b0cd62edc3e983250cce0014421890310c6020415f82130f9225fc3a38c4f8e161a825dbc7d1176d308e5d386eb189e0ec4413877f184615cc191c3230d71308e4a28097121e15e423e8481131e15f44bd80c714be308a627c945012e243c627857906560c9c240830b14bd313e4a28097121e15cc070897b0afa263c2288aa30d6e1f441924c4d864e2a8c1924c0b90c60202440c47d0af11c8e4c98945012e16bc60589ab0b12163440088050aea15dc167852b030a10cc058808110c2241c44088d70ada15ac0ab84f3026e134c1ba87230fa5312e1aa8ba4981701840328c0b0bce0d0c05180a10b5e2e9c4c18c1d13160d544bd856d0aee031406b811c98172f7c31f8119014602842d785750aee035c2b6856b018a113c605857d023a263c22d870108fa12644cd899f0cd61f7441088250efe1f343e387470d4210343858c471315302e2bb897b17f6302c07c898313161f7c4128c4987621012623c2f712fd311633387d294b700141098a5a988717b45fd4c418f26200261fc3c910092e361ab8b8d12fd30f64168b5e9877029405183b1076610a44c54c398bda15da610cb7b134619b46104c37802a052c5eb4c35897e263a619c44f0ad530c65bd89a2985f1d6c3454c2d934e30ae2d787ea985308144cd4c2783d61a325b9c97f16e6267a612c8190e79308e19487d10d6930864cd8c1f8eb61f9a60ec0a5014620b45be4c1b8f02306632f86b2957719ec55d4c1797ce102260ac3b110452ace1d88ab30f912f9e1d88ab38efe208a553c2050e2920f633e87da9077113c25f47f98cf21f6a31ac7470d1518863c488008b2f085c35a45938aa218aa225c7890f06267c4d183318ce61cf208cc5af010e020c08c861f0c4217545bb411980ca018408c85e90c22179a08cc3310bd616bc04380831292244c31a89970c3a164c2ca859702321f542c0844b0aee15b406b80c50ff2030c0e780188ff303dc4a2890f0aee15d42b5856d015610b4002883b107a21ac066875582b618b2225caa70ae9046619887db0caa020c04386350c3a165c2c985eb0b5e0294051894912261d544168c15089619bc33880190b022f9c08c81150185112e2f58635133e2e0c4c78ab3105a164c05280a30b02304c389836d0852207c1ec87f9089519f600980150cf930563ed8a910cd6304e5ec899a98232ffc06147558eaa1f6a559c0a701422acc5cec44708821302559c0a70142021c4a480651226125423784c08eab265c2bf898b014e02844a489130aee15d42b6856b0c5618b406b80ab08e60314227842d09f206c406184c114f61b844d18ab3133e1d5400c866f133603745ce4755934625144878097039e19c4002899b1076037441e8ac310a61d5402f4ab39292244c33a8ab28c6b0cc42f585af014e028c050863517f215d42b6856b08e60314227811f097e25ec4c78bfb08fa116c4c1899f13361f7c607c66b0fb53036092897a98170e945bbc7eb134d164e5fc85eb0b5e021c04189970c3e2ddc4c5859312f62fec59189828b27028c050859296ef028c0508b77181306cc3164c07842e301617b825697fb11cc25f4bf981ae2fde2f5857696ef25ec2c9ca9d023d0cc62c9806500c2178c31a85e70106021c310882b17ee1f643eb85eb0b5e1fe41988bf912f630045fe8823010e2ddc05380a1010a2524031839b06260a443a189a30aee15d4070847313060d041ae823d0d8a1a8c262899b131e300e32c8b9497fb0cf45fe4c018106252405f80f297f3028c050808312922a7408f8127017e0d7c07a43318bd62fe44bd8a9d06612ffe06b85768663028c05080831292047c0938331017e03d25fcc3b117f2262c1ef8bfd93062fee070857697f30d542bb856d01f210125fbc0170026164c2b3444b8ff6021c042806308960a440f38b770e79112e04380650e821cfc2ca844b09d52fd617b87c897e7116c2b54bf18c22193a5f7c78310012fb632c87490d192f9e21483d907be2f9c4c34beb889e15ba5c6c0a501420d0c1a78b8c97b32f6406e89a317d3196453a4be794ae) (ReplayFast.packedGroup 6 0x6245ec909003102360468018807300e400c405f918a017a002c8c5000922c646288b0911f2314447487d918a21f2450c8c5114121ce4628872810323cc040484791e6211a45ac8f311b5216647f8858909323fc424484591fe2112188c9030621210e4818842912b240c44a4879920621e2437c90310dd214648188509167241c47448a5920e235a451c9071149224e483889290db241c4364899920a22f243ac9051145219e482889890cb241443a466991ee19a2188c8b30621217645a83108103219c040485990ca020202fc85d00bd215e42b805e9093216402f400590920012423c8470009211642280049087210c0024d07869e341a685c6590fa52a8e0188aa294bf00cc52f4bd78aca2f5a638c6ed18e130de2b28c369927195c6494ce58cda3392684c781166932b63718cac99571f846554c8f86c6323a55ec7e1181d154e01e8abc836b026c0da41b9813606e20dbc09b036d0be604e82f883eb00840fa41f3804207ca074c03101d1088e0198222844300cc110422580660892242c0350909117e011845e808b027c2a9401d803a0112021c01d0085011e00e8046819b007c06642a7814a0a9a61ec7df18792d9e0158b668ac3029c2b04495807a1252247c03d091d124601e8490892700f4249446d805611b2027c037009d157e053855e8abb029c2ae40d5804e0352180c0a506010c1605283048397028c0e5404b806e012a026c03700992b0614d8ac0956b00f455a40f3807203ca120c03b048108ee01d823a81eb00e407a4469805611a2181c0a50605073605181cc847f00ec11f42438076090a11ec03b047911be015846e88d700ac2354471805611c2104c02904112186283886096eb00ac5ba4d0781c20cac1058bb30db934163e8830903e61a32153c2a70605340e336876d0d453406024812499ff1e0c4014cfd89ce169267dc47d19ad33e6273873c99ef139c33987a50e7933d6273854099e70f3c4014cf18bee2fba677c049024d33b639986a299d718044004ce98fba208a673c4670d5133963b6873d0a0e1a82671c7470f91217e42f808099c3136c39e4cdf8c2a209a60cc47d1831337616782cd0649336e2fe880499b317dc318485b80be23cc42d4cd78c0215d266ac74b0fd120fe41f800499a716bc2d24a8385f2017c54188ac99a30b0415f8324999f1e245cb4ccd91c2232648388c89997012408e4cc98f92148c3e74cc78f4620a2662c77f1051330e3bf8af29983087433186b494db29b40404cbf8b6a307a65dc473197532f62278cbb8a8612fa65cc75b0fd132de2da87e6996b119c3504cb381ae0ce2658c38d02ce2a22657c7470f9d20f6060883c919b24144664cad8cae1e2435a4cab84620cea654c6fb17e9329e18383c906f93296532880319470ee44ee4ca1846e0d021fbc5a50572059c554807287eb0fdc04783f4962f1f8458b457b88fa15ea2e5c5cb0fd5327e1e88c9d8c1620125f1c6770fc22f8a2efc5dd0bbe01ca64dc5f50c62326628f8574992f107c209833a992b15443c086ed0e961f1a649c6e50d6d324618c816f01a9323e1ee80ef06792afe55f802b0d4931a61d28c68991b0c1c642c3b3064931560fc86a2962300ec5884b9b87e22092547c5a70b521124276487b8cae196451e485f920a217a430c43d09d9214e414882107b220e2363c6c3134e266c2d78c1e8d87266c42986f70232178c2ea8997133e029c05085af0ad62184227845b12f616044c784bf098e11cc36186c70e1a15b42bc857512fe03e407080fd0bee260c4d58c3d1052262c1d88c7c90c3267c2f185d5132e029c05180a10b5e15ac227845b08aa263c2b680c510f617dc4d58861097e047c53dc473191521ee07b8945121e15d42bb862b0c5a02ac28f815b090a323446748618bc604643ee8c550ce61e8c41087f30e7a16643ed48538bc617544cb899b0232251404b890f0b5e1b9432b8c850b0203dc429856b08aa15b43598ad70d6e15e42ba82cd154602ac2fc8855810203a443288ff10f5214e2d785e30baa265c08c8c850b0215fc23983a51316266c372856b08ba0284053844f098215b45cd89ab0902120c32b86ab128a029404b890f0e26315464785770bf2215435a820b10c20dac13381eb0d1a1d7c02f8853120a217c04082ef0f9a189c10586570dca251405280a1012e243c13381eb0d1a1d7c3e2805f10a6241442f80810596101a430c20b018a251405280a30142025c4898949121e032452f836b1306047413387df01da07dc53d8a8e90ab03143728945012e1e340408861120e215464886330f761f0456181eb08160d0c18c4c91812e243c31381b100be1d7c17a87ce991f031405180a101ae0dac08e4b9b818a266c24084830cae1b9435589450146028404b890f0bee15dc06b811d0e261e241b28b9b0d693236483886d019932261a18ba7183a260a642c99b190a32244d54c8b81ae15e2644c6570dca1aac4a280a70142025c04180611292243c043856b089e116c22a8c35131e12fc56b86b70af2125410580d7154600542b18443130616b43ef814d190f0fa41a04c858bee15ac2278c350ae9320e17b87ce986b029c050847308fa30d2640c6e30d1531fe3d1882098fb0bdc2044c7b8cbe1e4c2cb4bd7802a02f45eb4c79840a1a9a63bc7890f06267c33989a298770f2461d83b31356))) (q (ReplayFast.packedGroup 6 0x20045f787891479385e70b873e9ceb237c0224e73889e39c6062856e9cdf027c04e87cc9cdb0f2c735c79110052bd63ba8af49cd3115c2504e678cda1dac014802b0d4d39966e987d28233399405180a70232194a5e8c65f17a1352e6a583a70bbd399605180a70ca1398e01a80310af13986426801c9cbf115c72ec5b90ad5396e72985cb172239662e48e578ec21f9a72ac76305e61f3a729c7630fd1394616182cd04ad393e3ac87e89c9b0c3c1be4e4b86a206cc2044e498cc6084435a4e47887a141c2354e4588fa1282721c3b5076e2972720c54f0a021f1a71fc1eb1b6536d66da87d294ab29542344e3d8cca210a71dc4750ae938e60d8815f0c5938de32b8a409c6b0b0412b4e0f9c1e06da6f5c1dd1bd538ce17987630f9138c604f8d349c5f1d9c542416b824604940b581cc886b10d42424e2d8e7a38ae3f985a49c5302b41c14e279a3616aa709ce130b493896155873e9c47153c3154e218aca1f6a70fc87504f938562db8e149c3b15442c9815d0c61386e23a84389c3315343a687c69c2f09cc1bd4e15825e16325a7c20b169d384e0cc85aa9c2306d4707c8591119383631884fb0c59382e11c86de968b28d451b87e11689382610b8b0a9c0f197432d850314f138163b586a69c0709cc39f4e01813e026c3194dff8fd20a7c1bd4d638f22358a6fec3cd079629626fdc767127935ae1838d6a9287134c46e805f128600120bfc17f016204e26fcc041021137de0c2817b021137d60c485f514b137ce32b86e90d1d37c600788e89bdf21940744ded815615da2a2c5450c6137ae390827c9bd302c42bb4de7844a09426f2c60915f9378e3048b289b6317ec6d84dd790be375c52c4de188ba2a1a6efc0cb0215377642f8a591b1215b42b5845d08aa2e44064883e9bb7217c52c8d890ada376606580c71baf2e44229883e9bab14ac2ba4dd38cba196c41f4dd18ada13fc2b74dcf8f0628ba6e6c66d0d45372e42f8a591816210c5c88d8908a537260f182909b8f210c0bf8883027137162d78c329b87283c1d989ec9b8317dc2bb4dbf88b615ba6dec099013a09626ddc2c3059a09426dcc4310fa5114e229856a9b6f04a41be4db58ad619546d9c44f0d4d36c6586862a9b5f116c3484dad8f122822454c139115209f26d5c783146d36a63c18a0a9b4f1f243e382ed1a69369633d82850e7d368e0d584049b430044006803a9b3f010412b4d9d8e4e13dc3974d9b815a04e26ccc8a314b1365e336876f0d4d365602084a69b271d742a787c687ef1fec1fb85a696c72d8c6a54d918cc629726c7c79b100536363c18a649b171e245164d898b8e170c5424d878f1229926c2c1e10d4d152e2e1854a9b070f344024d81933a25a45434d7f8cca1f4a6bec215042229726bdc85f118d35e62d9854b8a9618aa6bbc1eb0d4535d612c825703a208926b9c8cd118d35c617b89489adf23545c84d6d87922a526b5c3c9064d35a629e848e9acf1c0c6b2c2f71795358e17687cc9ac30f341e58a869abf21144384d5d87722c0a6adc13514f1356604f809b0c61355e32b865913f21e8c4fd4d558bda28824c9c9930022003400788d69aa7117c00288ca9aa3195c32c8a230f4628926a0cd41026d353e421888282ab05e40588155026d353632b865d1a8d352e3fd83a914d12cc60bc812f026a06d459880e89a9306d4424888c9a8f00d42928485000a234a6a2c5c308ba15aa6a1c84311b135065828a589a7f34fc2fb8601143d34fe51985ed145134f614087409a7714c429d84c49a730ecc2014d37851e32c269ac54f0a922a1a699c9fb14160ecc1be4d319a6227141ab89ae9a630d3c1a689ac9a5f27a43a889e49a5b06640a74d2b85be0b8c0f44d29846a1b7a693c0930a6e1d144a582908ac314c42b04d258a7612525ddc65f1775344e6518d129a470ee41e489dc9947201461f8ca29a33346452287511475348661f8bef13d1347e5228a411a3b1e043924d1b8332053268cca451a1e28ea68bc87b1a2b1d443454d1393de2cf44ed4d11920a23cc687c6590d15343629f87b9011e187a650c029004e0c62590c67b0fb52ab604680890c3d25de0ce80f292e719d436a496f955a28ba026c0a1009925ae3a5875b146d259e46b85b51211258e037814c92bf00f401d86de92b7195c3e949598e7a252c3be495586320ad4104495187660d14201494d89d211324a5c73d055a1d124a4c1b306a2102a4a3c30707660d1454a493d83e22b0a494c6e31641006649180189227246c4a5490d927a2522484c92d128d241e4a08908920b24e44834903924a241247fc915120523de49a88fe91e724c447b48e9922e23ca46dc91f11d1235e49488da918b1f8465040959226025245ec91311ad0b4e48888c4806f009401b402d921600b2153c01b1179013e16982a6809b0094027404b804a012a023c0250099007604c801c80870264021402f8132011a00ec02f0039010e0178042808f00bc0234095921a0252008c0110129003e0078094801b003404a401992b200624a5c951003125264b98018928f258c00c490992ee0062483c96f003124164ad80189207252c00c48ff92d6006247bc967003123ce4a6801891d3255400c48db92be006246bc949003123164a380188117022c00c40898112006201ec03d003100ee01d8018806f00dc00c402d805a) (q (ReplayFast.packedGroup 6 0x3cca7adc5bb0ad53d662a184c09ea718042bb4f0d85de38c276ec0d707620cf276dc3e91045399e1e18a8696bf1f7c5af4d658a7a209a696c5c50ad529ee2d28a738a7e1cf249cc7a90c3220a2492c17b02fa2012035c2d7060501a61f4882880cf0d8c079402985c208f2013c00b0012001c03580270762002c00480071ea623a47848095005225041ef8c59124500a67338939004e0ec467f4027805600a453989350cd61a9c3a3800b0012001c7a988e91e1a009c3bf800b0012001c3e482f71eae0062013c00b0012001c0358a73126a19ac014802b16d21c240348067123e1a9c3a389250016002400380950fc23d4c4748f0d004e399c49c8d2d14f60c62696c82910463b6c416892d1aca248a53dc09512821e0c1ad8f5882a329ec1a04069812a1f840058093047234b2033c067005600a453989350cd62da438480950fc201a40058009071a0544149809305b634b624786de82a3002c00480071cce01ae486802b005229cc49a866b164d019e015802914e624d433586a70e8e02543f0800b0012001c7a988e91e1a1f6c69688291282019c76e874700d201ac49c877b0f060e543e482f71245019e4a08009000e01a4033806b123e05440a685a3011e0a443a289390ef61e0c1d28f5997be248a696c067000e167c6964d35832a03ca539c00b0012001c7a988e91e123c3401580290d563d5c49182f71eb21d1c35386a90caa19b438a8939092e1e043a6874f0f9a1acc35a851f042a2444485840b080634d40bd8a729eb3002c00480071ea623a47868f5712460bdc3e48781120a3b767338edc9eaf0254013802906b60c627aac1c10c953d4e04a802700523d3e1ae83189e97226c1104ee585963b9253bca7704413b9615f84029c0b0d7419d491b8cda381248bc30b0fa502560058009000e3b140058009000e02544918f4f12363d2c013802907360c6448f8307064e100c17b891706d63b927a8c5c50fd53d3e0058009000e0254491891b0766236c1cd8ec49e9b1f142054ec5921a002c00480070fd21d2c3ad8ec5120a19b44984edb8c2a3b6a7a5c09512460d2448d4f499222242c00d86b70d6a14ac52c8a851e8f11743458f458a0615aa7a1c5bb0fd53d062dd856c9e7f0bdc79ec5510f993cee15084029e7317b43184f37851a0e3279acae311ed3cce16d873e9e630efc5ab4f2f851a0fac1c64f2d8c1211e42ba4e079222242c00d856b0d22381c3474f2b877e2a5a794c3bf15c515162fa85449e4f0b7c1c64095871e0252792c78315713c8e11d86de9a231d446884f218ae61ae23ccc79910bd3c7e58680449e1b00ac01486e10de63c3278ec3d1064e061c4024f1b815a04da22cc45909f6128204ac00b0012001c04a871f874a243204ac91f123602544a08f0907920c1c488890b100630fc5838327064a33740c3808111561c7a78cc7650b9a1f9a38fc307079237fc013800b0012001c014831906ce23a43f4837b041e1c7c13e4095804e00a404a8f13881a0c62787c42f09a10256787891b012a3c4c4114f178cc61f4a78ac7d710413b5e0738576812b246c04a83e31e1e3c4c41285eb004e002c004800700520c641b48ed69e27009c0058009000e00a43ee8f09063223dc1b38369071e23a447f891f042e038418383289e23171460f4f0f804e00a420f83189e1b2da449a4f0b8c361692783c6550fa5025648d80950f561ebc0058009000e23dc78389389e130d0c6504095812a1ea449c800b0012001c3d688f712363c1e0058009000e2b44183838f11b534d6488890b003606c40d58d3485b30b641804f058bd620a266dc3cd19b53c0e66887cc9e0320ac4104eff8a42326277ec4f909f615aa77dc4051df3057477bc15b0ad93bd62f6862a9de71e3c2fd88009de306c42e3862c9ddf0bbc66e87c89ddb08b41ed83389dd72a140c38a589d8b00ac0148ec49dd30f3c66e88029dcf0a3439f4ee581c223fa689c5eb1a253b8e1df83249dc31f9c76fc7d30d0615aa637cc6f10053b763f4890c9db7185c04a4ed981ae068c08e4ed797f623fa76ac65f14ad3b4e32d865d14fd3b4617b82509d9f1e243e44ecd85ee2542765c47d18353b260938123031e0732763c45d08aa29e2762c7470eb61a9c4984ec3832e0fca3b3c7670fe13b063b7876d00e53afe10b86610652039442146f58dea1ada75ec4810906297275dc3ab075a01ca563c7fb07560eb45634b4b8ff61a8c0b98b4a9d7317ac2ba4eb78876125275ac2ab07193ace0c6864a858b0b140eb827a9d6308143514eaf85ee1c0c3e64ead8df6343a755c1ad08153aa61938e95077a217a0c9c19303953a9e102876f0eda0c640b780729d4b265c007800d12113a8e3b387e89d3f195c37187891d3e1aca750c0351d453a7e3c488010a523a8401a88031d3e062437186570eb639bc3e3885f11be1a2c29484f90bee0112751ca851d313a863c486e30cae1d6c3e384990d153a7e1658cac9d3b1eb44144e9b8cea19dc4824e998a523a5e0c48a589d2b0c9c16583289d271c3c02484c29503197c5404e918d3a1a7c28c4e8f801e004401c4e8d813e0264253898c8c0b18144004e8b8c02289a744c1d3053a09f2743c4850af13a1637b89d09d071d6c3e74e818a9a1f1a38fc37b0e3e200a73fc5bf0b82358273ec2ef080539ee7328a589cf3110c29a848e9cef) (ReplayFast.packedGroup 6 0x260c3f08fa9097e11bc2ba842b133e2fbc4d18673128a025c4878801100a1dfc3c786df04163e427d4c7e10d962bfc1a04fa79f46029c0508065098a131c21d846e9f4b029c05185eb0bee192c4cb4fa39f3a267c05380a10e1213142638473089e029c05185750bd617dc4cb864b1f4316bc2b54f9f868604945c6897a9f3b18847cdc5f7132e020c04280870c02264c05185eb014e192c7ccc5d518593e5e2d289929d6f131475b84c69f2b020444f822087530ea453444f78fba13da7c9c7490e493e4624288cf11a620fc42581ed05820942014c33f00520cf27c7c01501a93e3614787429f0f0c640b78f869f170e5c1cc80729f1319c418c86a30d4a05bc28a8f87857201ca480c84b12013e161608e6a8207100c203815b020606da7c1c38d02e60aac0394b798e922de27c0c6710d4d3dfe2b2856312253df628b817300e5350618687d2830316442c4818102b235027bdc3ad14d13de611786d69eef0f8c4124f75905a1ebc1f088229ee7260c007800d0022244a7b8c66f0ce2244a7b7c803160e24941618a589edb28344fe8c8513d53dae01180210d213da63f086d70daa122411b803c9ecf245c184884292ef02fc4bb48ff92f6003c008800d11fd3d962a785c312293d7e3eb833b067e066c07945678e8a1f6c22480bb0b3a159a7abc319017632425f8c82b17e13d261aa8f0983661012773c2f5150d2b1e2168574800f001c5634ebb800e3aea747c0071d1d2bd60038af49d83001c7604ea7800e3a9a5a5c00716950fde00383f696c7001c5b14da1800e368269bc0071a6d022e003808a955b001c5564089800e022201cc00700710236003808c8077001c01d403d800e00f24afc00712bd177e00385de9963001c6584c91800e32425b2c00716c92b9e0038ae6951b001c5464073800e01ca544c007151129a60038a689517001c5454bf1814e028c5f84ec59a12241274bcd0b120938be28384ea9be70ac41814dd982ce05326a5c75b158532ee15482909247001c4914ca1860e342a649c7dd0f692f9e2908e9692830dcc3e94935800e22f41d68a68926319cc3f086de925b19cc3ee86de92471dfc3c4895f11ed09260038248923f075c11149158bee18aa488c82b0ff5242e24082eb89aa10e2164c5790a5215da127c0df0aee05f408242499062352a04ac1f103da29e2013c36107ae32aa00dc3df00170d8419c4007812a3284003835f1229002633987a71dcd001e04a801b126a1f846508f09004e24c40058009000e0d6c1ae892311d2092412781b3125a0b24175894110560bdc3a48403120a0ec427bc7a310450bae650809506b6248c124839b123e3c240058009000e0d7417588e88593328404a835b124609241cd891f1e12002c004800706ba23a4164894105d70ee462c42c9994202541ad8923049e06cc49682491e12002c0048007004e24c41ae88e9003624d43f0882b05ee32a45f38402849f328404a835b12463c240058009000e0d74474824b85ee102a124c00b0012001c76242118b8a18ca083c60117dd006e650809506ba006a080c47d18c100ae2bc820b004b035c1a0401b8016002400388e91eae248c01389310056009400d892d049623fc2c081b31ec6240c0808575197618c2080c00b000e0024013893111d2092c47f8f631206006c2c0892d0d5600ac01285ed09ee11cc38984c28037002c00480070422235c01389310016002400388e90dd23d5c49186571e122444485801b049623fc12781f103da2b5c6f0810719261ad424081010ada3d042de85b9121a2a145c8839b14b229fc48f82cf05920c3c1bd4101804e24c437489111216006c0638ebd05d60b3c12b81010811041e013893103da07c4488890b003608541248a5910be041c0658dd90b722a12127c623004e24c40058009000e23a46f9845508ba1ba432b8ac5049623fc7ab89231e122444485801b15ae378471786b51c0e093c6dd856d14b216f45424e2f804e24c46f0800b0012001c47486e90cae2b5c7ab89231222242c00d82151afa217c06d88df0af201143588eae9bc3037c6f0418b82660edc0c5424f818e032c12a825101f6093c6f0c6030aed092e650835f01290846650809506be009c49885870c46002c004800711d21ba47ab89230cae3c2447f84f704221ad4125878d1ebe07b4768424b804e24c47848f571246002c004800711d21ba4311858711fe084470386570d6a13dc56b8577049637840d6878d1e91381e17881f104a1378601389310016002400388e90dd23d5c4918f091222242c00d81050212032c063824f0812094416781ed1d79093e01389311222242c00d82f105d6093c6f08e068497069c0c48404842313dc01389310016002400388e90dd2195c56b8f5712463c2410a82111ebe15dc71781a70312042412584089c5f08541088f5f004e24c437489111216006c52c8ebd1166031c2b6856f020e041422e8249035a17447178ac29ebf2444485801b1ebd13de01389310016002400388e90dd2195c56b89111216006c2bc8c930d66037c06d82151afa296422a8439114a1a2c27b871d09a9041e01389310ade115437486571222242c00d81070216037c06d81ad1afa095412b81f105d63d227b1c6e908fa116c6314161825e06b406581609ec3181c4024f5f81be036c75e4f5d9a7e2002799c23d05c6)))) (q (q (ReplayFast.packedGroup 6 0x82c0f28bd9195a19e44d588bd183a262c1aa8c3112f5093e4c1834918ee262a06ec69913361b9436389a70caa025c487824f01ba0e6c1d2898713163ed477d840305463e5c2b5868f0a06215c44a8b9905ee1ad40e881f29f2f037436389a7074a262c1cd89871f6a100c1518efb0caa2f1c7cb4fb58faa0ec41d9834113053e5e34c899b08aa117436389a70736261c32a8945012e243c42b8d41108530c6067811c97470a8c20140dd8d32266c37286ab0faa19543458ac308aa30c41a089830d32266c06e867b0cf222f405481eb0d561c4c32a869913361b9456b86c7134e1b0c05380a50146028404b890f04ce0dac4bd858117f603842f5864f105626ac3058a5f174531de36383a5134d30c634c81eb0e26029405082670d8e269c042808306ba31a2127c6550d32266c3728ad70d561f54042820b03ca1ad411e824304be0984656833d13562f643c683b107be19e44c588bd06323bec4a28097121e03142b6856f09fe033c4bd824f1dce100a5ccc7bd08051d461a0826106791a6603280870cda19bc27689a30cd6267c36389a70fb2029c050808501063ed42d787510b4a264c5cc84951a12263c26086990ff616c47cb899697333ed42d78b988ea33ed42d7866d134619ac4cf8751186234244bf870f131d1d46335866f010e12542f58fb50b5e267c032866d09da19c445e89a30d8e269c3ec8655014e028c05080970106243c3a8878118ee26ac684898f0982131434c89110c3a16042ba85ab0902120c05c80bd0d6a15dc08e8aa306be260a7cbc065010e19b433784ed13461b1c4d387d9010a020c41589ab17de03f42f586010c7e3e5a7dac66b0cde021c24a866d1f6a1d444cf89a3014e0284765898f186613027dac66b133e1b84338866f117a02a433689a30cfe1b1c4d38655128a243c3c086b31732178c2ea8ecb0902265c4c7856b0e1e390422f897f118e392453f4b998caa1b84335899f0cda268c3c086b3186225fc3878b9898cf0ef40d3840498631b1c4d386930ff61954370866b133e19b44d187810d6a082c35986710cde22f405487d5128a025c48785971c9208544c18c9713160bdc1a9840b080605ec75e47518cd61bac4cf46c78d8e1d4433689a30b5e2dea363c7510d8e16bc4cf899b0dca15ac3f386891a951b1e33586c68ea3020c04280870fb21d440328c670cda19bc27685a5132616ec3368c309f6316fc3f34c679972266a610c0b90b4d1d4632a8c211f62319c4cd8fb50ce6268c06e875114e93ed661089ab18ce266c74f899e9f671f541b0833c98cf26ac2f588010cd619b46334fb198423ebe07e89aa984330847d5c0850106021c2e285bb132e18444c94fa58bd617b47cb4f9f8b761f9a7cec5c516f53e6e220846e98ef31dc4004f99829616aa085c0c502153cb63bf87a30f921d2c4d1495185ee25446284c0d8c222f567a1899295ff1d1c5c4420f814602840418fa6841b0294050823106ca09ba07ecf91131e03f47cd8e3a81fb09543708f9901ae3e744cf80fd0e1625fc606820f1f22263c7cd8bd5113a267c4c187e101ae25144878fa912f6036c0208843041a35d417b898b15fe2bb25eacf91131e3e744cf825501fa2bf43708f9901ae1c2c4bf8c0d041e260c4a280971e5a2f547d4897b01be0104605820d85da083412b4f2d81ae251405180a1012e036c071897b181604943c8836310120f044c54bd59f32035c7ce899f04aa03f4385897f181a2514487883f10ee2f52606c0a3014230325eacf91131e3e744cf825501fa2bf4107870b12fe1b847cc8945012e2f5406f804118161e4417688090596095a5eac98301ae028c050897b01d204940c2817906c631f44c5420f9f3a267c12a80fd0e1625fc7cc80d71f22263c4a280a30142025c48780e101ce03944bd8125041e2f5471d8afd1e5a29725eacf9901ae028405180e112f6047c0628bd51f49083e1a6820e9e5b0f3c3c88808841f0c241078ee306d2262a732c3cf0f220bb410982d0985b039418f8e6481fb3e744cf82550dc2266c3638fa51f22263c7cc80d70146028422d8f2d0ad615bc062815f023e25ec07e80e101be03ec4c184a709f61f844a28097121e201440083b1059e0d045768a59041608c44c58a851c0e25fa12acf9d133e0954339866b13461b1c7d28bee84ab3e444c78f9d133e3e6406b8f9f185a266c36386fd1f4a095223ac36d0249095606b89450146028404b890f08b615d42b5856f08e611d4062815f1bda047c4bd80e101f6260c25387e109f61b6c105823112fe025412a4c2d9f223eac4d38c2d1f4a20043bf8b251f4a2fbc4d1806514aa1a82616cfab18593eb622786a09f57021404180871f561dac4d18bef0c0217dc7d289930baa265a7d5cf911f3a267c7cc86a303d61a8422780d71f3e263c05180a100ca3ac44bf870708d215bc21d80c5023e25ec0708041130609543f0820b0db53e7e05180a11f3d3e9e0938125016e03d25aac44f16aa1f9a36ec7d50db93e660428083010e15dc7a98dc11f4a264c7cc89969f471f843ed4f919f461b1c7d285771f3a267c7d18fa70e1a25fc05180a101ae3e44606c34306ae30327c8c0d70d8e3e9405380a301423e444bd811f1ce2113c56a84be9f530284051835f02493e4606b899f0e1a25fc37086c71f4a266c24b80a70142019407080df01b6) (q (ReplayFast.packedGroup 6 0x28c2c18de51ede262c7da8f1f092e03744a28097100a20045fd85770aea0ee41e0877f0f12260c06d8473181602044cf87e10daa234438484851336000c32d885d0fa53dbe4bd8103134e018405380a31ede3ed62f58f979856193a7b7c0a5014620145fd83b113060d6c2144b7383c60e32528c5630fb501864bd806106aa0d3c4c58b731305018608189a716ee17342dd85cf12f6018452889829bab1e446794a5181c20b242bc8bfb0206269c3118097121e1fa4528898b1baa3a5454b87631d41294604b890f14a20a8c02f8a8511ea3dbc633860c9edf251404b83bf1ede10126eac30718030e3c4c34a51928a025c20183bb077e0ef4478c84b0f8723d430640618206269c0418085010e2ddc2dd89930b9a173c2d780a70146025c4878b73131601843e888f11bca2d244d586110c96394c2c1805f10ae232c3e187e908061d2c1d88c0113451f0e24b87df0fa2037417b897f0fd21d6c3e18f9713363754239870f14a13e5e06e875b0e961f0c4cd89a30d661c3c4cf87a3162d31f61ae83e9067923c608189a712f62dcc4c58083010a021c5bb85bb132617342e785af014e028c04b890f1f2e18443258583092e394c542884f11e2037c0d385770212062463e802e91e31f7c3fe862301ba251404b88e111e22964022860d05de15d42398fb51d5e1f344bf86e10dd62946528899e9f6b0b3c2014f9782062dcc41a4dd58fa2251448786b30d6a12040ec845f108602bc2b74b738206269c5bb85cd0b9e25ec4a28097121e20bc4d580fd1bca160c24b8b731baa1e4478f8a591ca62a1278fc0df0c1615da6eac103134e188c400860b1ca6251404b890f00be2a144728a591e3e3e143e64bc986c232aa5b9c0a501421b84375870316e52d262968dd480c3040c1ff806110692a6e2b28a9a8b47251404b83c107862962030c10307fe018c03083af16ee020c04280870206269c2dd899312f63e5c2d189a30e962d222d1c7df01ba1f6c2b28563117a0a3c1c685a317921d0a600c0dd0fbe20a43bf87a3133e1bac35a820b068230043ed4f9787620fa454b898296270f045894c6b8e0a2ce6020835116712dde0818b7698a71d6c7cf4bf181ba1f6a5e4c7471693040c5da444b8c4226aa104c5210a5a1f1a08ac78317bd040e104882b089626ac08a88311316040c5a4469986ba260a2f1c4e90b49082605380a30bc6193c10489ab0bd60e941cd898b166e261a2b3c79114b108262f180a70146193c34c874702322fc45e4899b0dee17ac2ba84730412314c4d142098fba0374042806309ee1e8c4968c6b07d208dc19782311b9208242b3831898d702140418c6898971c2c5284bc98d322fc42f180a70146193c3a385eb0232312c2be898f014602842bb80d718d60d0c5d38c89023a260c4c58317179131ae38087dd014a02841d2898b15660bdc4bf870b040a0dac1384ab39566100a625c7dd0bd6037405380a112f6160c6258709074a262c2bb8bfb0aea260c23984c10db6113c118856f12fe03e41254bf18d32020c04280870bc62fc44c98747014e028c32785eb0232251404b890f133e1bac635899b0ed6268c32f87810aea2e0c4c7857d12f60e6c4c387d30e4e0c3c18687c91bc20af475e4c6b933e178c05380a30c9e17ac08c8f970afa31aa7cbc99f0cae19fc37585e3014e028c32786990e8e17ac08c80dd014225ec2c1868b15862fec2ba844f03d6260c23987df09821c4c3ed835d1ead3d3618986a5157e3bae21f87da8d33178c3fd41038f221ffc29680a30bc6029c2f5864b13361bdc418898b0c46251404b8eeb01ee15f44c7860b0d32116c42f83530ade2134443804302061f042534eeb93361bdc4a28097121e25ec1aa8b990806101417a82f71ede06b44498a851827117434586910cba07ca08ac44b1062262c4d5811513461e0c5a4cbdf18a104564c589ab01ba1dac08a898306920efc20182f712fe2d243c4899f0d7b1c2c75841158bc61dac05180a70bd6192c4c589ab010a020c1cd898707f20ee440180dd010a020c031877f0f121cfc4cf82911b921f8400988c50676045407946998c12182c4a280970ffe1e442028efb1c1d112e418898b1356037404380650d32266c35e83bf0772260c4c38bef13461dac400877f0f12112c39f899f051e1f843ed8b95889213ac2b288bc8bc717542f14afd8e062fd243ccb1712fd1af640289aa8d3320c44c58699167a260a34cc0fd1062262c4a28097063620141e083c30d3203dc2be898f15fa15dc22d8c0b0ade21e46f680e88d33160c4bd898b07720f0c1e0831b128a025c48784970aee15d406d88010f121e3c52c884b0102374c46987d3090a000c42e40dd8d32266c35e898f01ba267c33989a30caa2e5235ecc1301ba267c03286991f36029c05084c70d7a12fa609c0dd133e19cc34c8c128d8f3d343184459863202dc64844478f7a101a06ec69913361b9432a8945012e243c56b80dd131e2b145c2845b08fa2e0c152856b0ade1acc35b857908b2057c1668eea81bb021c355824f0d32266c0328f9b0d8e269c36187d9014e02840428083098212fc06e80d70aee17ac5ec867b088e19e445e899318ef02f42d344478aee17ac36389a70d321b0c05380a30bda3d4c4cb89ab1056193a127c4470929037634c899b0d8e269c3ea80a3014203741a1824f067e) (ReplayFast.packedGroup 6 0x3e94665831901ae07dc78f8c489f4b01844cb80a5014202140418087018a0c5c13382291e3e2f844c94f498d3225ec1b5898700c2265c06e80a5014202140418063010e3d2406280cf062e09c4133870d041637244cf8fb50efe1d142b685b1132613a445e8229191a260a7a4c0a30d3225ec1b58879135601844cb80850106021c66580d71872264c5f8898318d30ecc5e74bf18fbe2fc418c81f71e3d2e2e43c89ab06a60bdc5598ecd17152e9603089970cfe1b0c2a887fb0e8e2e944bf8bc1874a320c4c54ba58d3225ec43c89ab0cfe1b0c3fd874706d6018c0328779010a020c5c28daf0cae07ac4cf84f7178231a25c5c7df13052de63728ac296ef01845c546998d323f323fcc0610b8a265a34cc87913561a641aa8c8913151a6603089970ff2267c37186990efe364c32b86b31f6a21e44d5867f0d86025c4878b770e8e1d7c3fd882d131606cc3638ee51e92102c75087c50b8e18ca5bbc7f9133e1b8c03086570d6611cc07b80a701422e143458ba5131d1a6603087f9133e1b8c32b80f7014e02845bb8b791f4a21e44d5867f0d861fe407b8061132e037405380a1010a018c3a387490ff6268c416839b0e7e1cf44c5898705222dd47a4801303c213041d98c910d321c4a5bcc061132e1fe44cf867f0dc6195c06e80a501420214031898f0e222de45c28ac50aa2116c4d1874703d6365439f897f073637241354fa58d162e962278fce96ef1fe433f86c308e601844cb80850106021c24a8575088a110c7d247f981ee2e944c78fbf0ff21b2c5bb8bb113051fe643c89ab0fba1fe403080a701423f3e2c084be8ff319fc032844f08de161421f87f913453efe5d2898f10f226ac3ee80f70cfe029c0508fcf0f46268c5ec8fbf0b093f3e03080dd014e028403286d50912160423784c6989330e44c94ba59f9a2e9443c89ab00c2265c2a887dd036618c42f58c490e92268c3d1882907623d22624c061132e15440d986fd06aa18c42f5887913561f743e3877f18913f3665c89a69f97224c0f94fc98886123a5c6c65d1719240648087a0989331244144fc78e921f1a7e2c3df1f870d6c19d4fc187be2dba5bbcb7700c2265c43c89ab0fba20ec5d980d706820ec41ef898b0366102417b8ae512fd20ee06e887913561f7405380a10dbe1e8c4d18bd9107616127dfc44f098d2fb637b8bec9f7b1e7c40182cb1f6921e6030899710f23c444d34879974a21e44cf8faf8f123eba703c50309fa18ca5edc5fd170f0f0c402487980c2265c5c38faf0efe19fc2fb80fd1f7a2f6c4c78061132e17dc5c38faf0efe21e43f080dd012e243c7788f650aea11cc36a86df0e1a082c4bf835305ee381c12b8a85109e00727dec7e101ba125c2ba84730daa1b7c7dcc2310e2d21e606e86e10dfe21e27dac6570d693ebe0308b97132d3eae3af8b909e5b1f6c78fc5650ac622f25c3cb8713052e360e8868c970f018459f899696ef2e1c5c6444782ba1012106c5c10b7e2a1208cc0130299040e0208c0480c304644d58103134e01844c58de5041a2ddc2e78e53088e3002735c805030a15da223c90f012e2a144a28d611cda20143058a58841b040c4d385cd0fce040c4d385cd0a0215aa030c103134e0184223857d131e168c22b820c8b47173c3f5420d823226ac08189a71bca08344a28097121e3c7c7298a8510be168c7354f1f8206269c04b890f1f6d2ede3f487c38546102a22bc5cd08ae15aa223c1191f5d083608c89ab0786201408c860b1355046603080f70206269c06e80a701460464417898b16ee16bc2e785bb0b9a3eac325857d131e1c043e1899f0fba08342bb8579059211cc223818902fa101c17b897f1e3e1b6c36f870b176e266a78fc20b0462260c1a4832a888f1f743fe8103134e188c78f860d1e5a23bc41483b11f7108363e1899f0fba046408189a700c22ddc7d585cd0b9e20bc4c580f70c46025c487820d0efe2d2441483b1088e3c7c7298849111a3ed27ddc70b12fd3ee631188871f6b06dc2034f1f928a025c4878ee785de3b9a223c3b102f2111c3f4420d8f86267c3ee81190206269c03080a316ee16bc0538fab0c9615f44c787010b7617342e7882f13161ff407b862301ba025c4878c711722215c42488ef10a2223478f857508e611e47da80e7030a05e44c1840705ee25fc106870b0462266c5db86de9f6b1f7408189a70c46251404b81b710be0bbc79688290762101a78fc701030e15cc3068547094a3abc0214c718ec60bd43e447c38232040c4d3806101462ddc2d780a71f56192c2be898f0e0216ec417898b0ffa188c4a2890f08fa2e0c2bc81871f6a1acc63886630cc215bc25080ab0a4200143e14c7188fa1c042bc80d718e2266c2e685cf128a025c48784511e3e260c0728cc114fe3ede7298b909f6b251404b8b490f1a23c278fc44f0fbe3c7c4bf82f706a63dbc7cbc35f06793dbe1d884029e3f0374606c7e910bb1d1c63c411980c2040c4d380a3014204642be898f10ba2dec2b589a3089e116c4cd856d018a30344cf847d0af2035c08e80dd16fe1a8435382650e29303608189a701ba021404180870fba1e8c41085eb0c22264c2c487e709921d1c39e485d8206269c05380a30b5e3eac327406180c2040c4d380a701463e5c42e89ab0206269c0428083010e303242ec103134e018408c897b014e))) (q (q (ReplayFast.packedGroup 6 0x3842fc85790652302c24086ad1ecd083e34c899b01fa263c06e808500c60e3c14881ff0ace1a9c25b820e92a3029c4c585e70dc21a644cd80fd131e201c384899f0e1e25fc4a28097121e39244a48983042e165c35c87d11d7e120c1948325030a302c1e28c00929301844cb835b183a3d444d348078d32266c07e898f0e12267c7d789aa8ff32ed41d2877a8bcf029c4c583a5172a269a12ac3c91615029e12a898300c2265c34c899b01fa263c06e80a70bce269c5bb8b3f0e8e26ac3ee899f172a1b8438787f912fd179e05387d704aa260c03089970d32266c06e80850106021c4a885e7089e15ac2d785b11326201c3518bb5073621844c385ab07660c1c6db48078d32266c10289488bcf01844cb86991336037435086a5176a08144d1897f19e20bdc38189ab0bce1f744cf40a7900e269c4a88699133603f44c780dd014e02845dc86a5098207fc2398bc10ae92ee6030899704aa260c40389a712a21a644cd80dd010a020c0318087089e15ac2d889930fb63c7c0ff86a3176a0e6c4c38295076607a41058b0a92a309544c18699133603f44c7870f129325444bf480784aa260c34c899b01fa263c06e8b770e8e2e54370870f0e1225fc4cf87f985ee085c12881eb0ff230cc353425580c2265c12a89a7100e1f7c3f089ab199e267a403cb770e8e01844cb85c50d32266c06e8b950ad62ee46d942558d32266c07e898f01ba0954370870f0e1225fc4cf82f70bce201c5dc8949185339cc353480780c2265c3ef89ab0bee1e241cd8807130d179e3a38bb50bce1f225dcc699133603f44c78709133e1c3c4bf82f7010a1a7c0ff823d18520d7c5dc4c2980c2265c4bd85811c9630d41d880250af12ee67b7833a929301844cb831906be25244bd425580c2265c07e898f014e028c05082550fbe26ac7c885f71b8216042ba80d706be11cc62d425580c2265c34c899b01fa263c06e80a701422ee41af835d12f616044bf81b3098e131412a844f08e607fc2b585750d4618943a3870319052ee607e898f0d32266c05380a301422ee461481ff178215d42bb847301ae316e2608e73023930a634c899b01ba1a945fece7306312ee603089970d32266c4bd8567036609525cac699133601844cb80dd16ee17143a38a559f5a15aa2b3c01303fe324212ac061132e03740428083010e2f0431685b11e5903f612a89ab092e018407e425584aa159c4d18a55133e01844cb8551172a113c3808e4494ab2e5424b80650f4629522b3c2550e022ff43a6874f00c2265c34c899b0ace262c2a880dd1a12267c5dc86bd12fd2ee60308997128a025c48782f71d5e0d4c20587870f0a06ac5dc4bfd80c2265c2a88bfd153e267a5fecb95092e0194234843b00c2265c2b3898b0aa21a644cd8bfd19063eea5fec70100c2265c2a880dd1a12267c3ee8c6d0da909563808061132e2ed44d1869913362e5434d8551092e09545fe456780c2265c2b389a7172a113c6964567985226ac03089970aa20e944d38b770ec21d8c2fb856698531a644cd8061132e2e5422780dd0e023e8456c869b18521dfc2a884a108e62ed44d18781133e1f7436a4c2980c2265c3a38bcc972b01844cb80dd0d32266c5ca86a10aa230a44cf84970e02095261dccf113550956030899700c601945da877b0e8e03740428083010e15fc12a89ab0fba1f1c3bf86d508e6123c2ba8445088617ac2f688211c56264a614cb950d32266c06e86a50d4208145da897f13461c147654bc180c2265c0428083010e17b461d8992972b018437084970d32266c614870b18b61a745e089a3172a26ac07ec57f01f92e5634c899b01ba021c03287dd0f461cfc39e81e1172a2cca5e0c97f00c2265c34c899b01ba0214041808703fe2f043a7874d0e96269c67889ab0fba3d242f68f2d9e5a264a7a4c061132e15444a28097121e38743188b91074a262c0d58eaf0f0e1e1442f4bc196ee2f044d34c5b8dc230a434c899b0e1625fc06e806300ca1a9c3a38bb50ef62f0603089970aa22f02614c6e10d32266c06e899f18523b2c4d186a7176b1a644cd87470ed62ed2614c4970e2a1a646144c518fbe0fa419d4c498fbe30ee06e8f2c8acf01844cb8ef3128a025c48785cb0c62200454289250acd2ff6684899e97b30dac18c4ba78bda162243cc7dd0fb520ee75f88568d87035c61c469990f226ac5d389830fbe31243618fcd0d3225ec06e808500c61fd41cd883b063203142b7844f08b6263c5fe8fa9067a0cfc5ec88151b921cfa5fec0a70142035c0898bf197fa15e241dc87913562e9c4c187df01ba1f6c34c897b189219fc0308997014e028c05080850106021c0328317023a049c06b8c390af2264c2398f1f0ac62fc42bf81df08de130441d8712974f21e44d586c31f9a20b44c58ba7076631425d3c87913561b0c7e6882d13160d2462d8c3b174e261a61dc87913561b0c7e6882d13160d24624869912f6029405180a118760c1c19283270416035c13383170239312643c89ab0d863f34416869912f62e9c4c38c491e920dac4bf4f4993063b344c54c498d320d7c4bd4ba787363f325d2c28f0e7d1b0e37b8fcd174a1b0c4c74b8b84520cea361c061132e21e44d5867f0d861a644bd80dd014602140418063010e01941d287fb13161d1c3bc839b130e2e2c4bf836b1e922e9c4c187df0fb6) (ReplayFast.packedGroup 6 0xd6c1ed8c5b067d40f63d387a518b540ee44a8856a07313a47d0503786ba32aa81ac74b17e940ce2d88c08a0630d7480b4cdf847202143d68cdea05f1d2c3e4502d8e06274a815c26f04da0abc18150298f5220a2813c35d1801409661d87eaa04719dc33a803898cb0d5c632502183fe0c6280fc23907de0cea80ec7ad0f5e316a80dc839104140660268123023a19142bf4f1b948227646118a3a8f37184c78d47998f361e62734cefd1cd12c661b18b18a02f08c43f0833ea02b0e8c1d08072a027169c2d2814309c201ca808c7d90e8a252c225500f8ac6159447b500d86ba3e1a805d00b13660d244d7500b86aa0d3c4ee5009937e0d5450541938ca6064c32450079ebe08a401d500584621f847e0500383d2400615582949fff1f841f78e9a9ffb07e43524e4b85ee392a6b4c6d71ad21b6a73fc1ff0d4d08361068e7f0c0b1e3c3024e7f9ca639fc3f5420d9cda394c4028b070c0e296410687ea9ff7012c25f4ff988060bbc17b87bd044209f435a87d106f535f61d98d7c9fef0ecc1bd4ff58516003a577c3b915dd3fce0f18295012634ac7f8c6df0dae1c242474fef8fae3fb63d788229fd708dc114871487270e4c1c880729fd322340db4fe78e1202927f2c39f073a01ca7f1c4cb150d3a763eb86151d393f86411882505be14fc0064fdf87163d221d4ca390dfe275a030c06107513df60308f7c9f0701847c14f8780c23e1a7bdc0611ef53e260308f8884930184124400780c2001a75dc0611d753a3e0308e8e95eb018457a4ec180c23b02753c0611d4d2d2e0308b4a87ef01841fb4b6380c22d8a69bc0611a6d003e030800e801b0184006401180c200422efc0610bbd32c60308cb096cb01845b24ae780c22b9a546c0611519154e030855280970184025404780c2011a55ac061156901ce0308072951301845444a6980c229a2545c06115153f7624586d89fb7289c57d8a469fb30184042800d0022003c01e86d89faf208c7eac99f06813f4e03082051d621a9428a8f869fa31bd43e883289afb0d246be4f8b80c23e2a7e7c3b31af93f360308a690e7d3efe030856300e62a3426e85a49f7701841cf839d070e01cc54684e10b5137c603080111be1269e03087e1067e1b6c4d386d69f5f05a46364fad85c608ea7d4c99710ad3e96030800d002224d27d0c7430e7a0b7c1484f9380c2003c006801111b53d9e39e8f670e813e461d98f8d8692313243bc0e9019a21b443b4f678cf63d2616e82909e5b01842ec8eba9e5701847bd87fa8deb085c37a4f1f802e13941494f1b80c2138403985d7027a169a096ca85107e032409680b49ddb07e46954ebd811e024c2478ead802a03ca74dc7af10513a663c48c4698db06546364dfb833e37ea639c6fd18e5387e38486d69c230ec45844dfb832e169a6afcd5f019937ae10b821d03e537260c183829b6f0bd420147f1888e1fc26d0cb9110ae217c44a8d051ddd360642388968ca307243284d7d860e1fac3f48e5316160df41bd850302b21d2c5c88ee503ae387a6a6c4bd0982352e02485809a8f163c2c481831e3534d607580889a5308b45b74d27845609b268ac6591a291b9e23e86e7163d345e28484ec997716b42d281690299322603685e899031d6c4fb4c6d817a053262ec6f908b6317262dc061001a3a3a624c657190130ee2e285bb143d30d628785e8986314bc282855e983b2dd42d685a502d2144c2f44c01845a0cea5f3c3ef17712f063d4882097731eac4114bb585ca1ed25cac061001e0044006890c96ef12545adc4c3098a14342374b118e8e1cf44b549ab85ae09ba4d3c19b1569268e0248270933f0b8c042c0610109266e3a48eac8f670d1c79547b18e32345a36ec6e31a951b6636e86d88bcb1ec404987b28bc3178403785e4932f1f447b3498f8df22f3204ac0210129262e3798596930f00d475e4983806635f24bfc09b1c2125ee4998d80927b19647c946e98dd224f24a8c4331a8d10de21b8d4c929314fc69349458dd237ea496c09f17cd243e01a8e98917b19dc69448078cf63e323fcc7a312591a661b08eec8bcf0a7c6f5444b85b63722107c1e1197503f63398e9a81bb0184007800d002223da053c061001e00340088018814b2d6c04b40a1817a34d204bc061001a0044007895e810f01845884085801e3682041cdc1148d019622786a880c7198424086b280c3025c043897f00c20d4c4c540618d32266c041806103fe02945ff806480c3018c04b808712fe0d344c1834301fa263c34c899b010a22f423180610e1208f405089ab07be028e3ef833a81431a644cd80fd131e1c244cf80830c41019634c899b01fa263c384899f012e021c4bf834d1306020c591844a80c31a644cd80dd00c21a82031c097010e25fc1ab897b069a260c1a180a3014203b46184061812e01844cb806300ca2ed44d1877b191230ea052c6991336037403180650ff21a8a043c097068603f44c786991336029405082050e1e09c2041c09701fa263c34c899b00c2265c0428083010e17dc2f689ab132632244d38b770e8e029c387897f069a25244c140a7812e1a644cd80dd1d621a8c4bf81ff069a31244c1409792a21dfc053898b0bce01844cb8699133603f44c788070e12267c3c089a301ba2ed439f878d0f161c3c4bf8945012e243c4a48983042e083c1b4897b17f6)) (q (ReplayFast.packedGroup 6 0x43ae5ba90d9089e1b8487c8011001a2e54688c9051a2223ca86dc21715012ab620a8b75081a0ec422783eb21d216942f590da882b2dd486c840d089e43ac55690f107fa0fe420a896321ee16942f590eea1e32dd486c90f912c643d42d44aad96ea436486e83b1089e1b8487883fd07f210544b190f72176169220ac47116ea16ac2d487d70ac615942368039155a00ec25b8415067d43c65ba90f9089e258c87850f98c32169487bc5630aca0232878d0bd0b5616a4008800d010e2e543ec87d7103e241447986df0f61258e008800d12c611ba875cb75081a43a487585a521e243d640b87faa1d72dd420690e90b4a43ac878c5eb21e143ce0f58266a1e3113c877c3b121b5105620b8414a17f02e485f50eb85c20b941f08611103a113c37090eb21db21ec4b5caa512d61a2c5c48a2aa1d7437436f90e51f3543a62b185650115105620a8652954b28e45528a42a1cf25ac3f44471896a143423850e580de01c41d750dd895a10ec236508d85ee281a713c96b21ba28e2206c40d002e389c84686710d3e42b4872800f0292067c2d4886109c20a3c234873f0e121ee2872c2e121c30a240f450ad87d60fb4007508d9c4e103400b844f16ea11b425690ad211943763a48a42a15b067c00783eb073642b286dc80521af28ec2c28a44a15b1b841d888072175423640383b10b5216940a4838b0fb21f5c007808705ca0fac0f488bd03d642b2713c017002642343ec869508de2dd40378e270b49423620690db096a12dc22790dd0d3e1c24387846721ae218486f800f211a067c86f800f032e0ec42d390e121ce0fd457390e4a1cf0ec41ee88370ff6439684b90e3900a200c3c4908ea1c3437c00790c307c609040f4873b1e2a3aec41c50df85ca0b7439f50dd881a436c2568017089e11bc5ba90d900de435c009800f029a0b9439e90dd0b561f5c45e81eb076242b6370887b0d1e42b451d50dd802605342d4800f05ca207445e81f70e25436e00b846d08d219c434f850721af435c86cc19f032e16a286bc00f010e434616e81e8a1870fc41f7800ea17f05940a650018fb607a43ef8240881b10340498091002e113c85f86710d3e430c26c84e70a7214bc29b8469096e12e4384870f200240541fc5001a1a21924325882f07e640040b681e903960cd419790d59ce2048a869c3530809434675d90c90482400a867ca4313ae27ac51f90cd8f02432e32f898aa1931f7c1ef901aa187103485f80910126430c1fe83f90d3e19c4864853f0e7a3fac862c46720293fae00b84691fd64312864c0910026431e6ec85a8a18b07a40388294a157183c85550c3881a024400990c19bb242f285fc40d012602445ba8013002e11bc037814d217a0fe41fe846d095a01c41d8844f0b5216ac307853f0fb21f5c7b38be5216a104e20987faa17b18642d450bb8bd642e640290b0a16f11f45e850b19a32291a856c87b10061a3c51b8793146942ae4029097a166291a84ac68f1471424e52385f71461423e2fb8a2ca10309040f4487b90f628dc32f8a34881b42ac34f909301220ec4227908f0a7614dc307853f100e42b485a87090afe17ac33883b10e16013484a87d70dbe08dc8408411081a0e547d3909713d62fec4e05097900a42ca84ac7db0b561b241c581e8a11f42ac84983b1089e425c84a84b7095a12d438490b109ce423c85ad0b5148e290c6788a30a16b42cc4018b0312dd42ce6968a32a163201c2f28540a12b1a7c3389093002e11a484a8507100e16a42f2838b0d8a07a2847c6490c96107484750af9cee3462855d093089e2dd440390ab0c1e4284856c7fb072a20da855c44f21262dd400b846d08de12dc403850d212e4284324864b083a20d2854ca4317da28e2853c5f7145542963f187daa147171451550a1a12234b45158585145d425e84f84d91fc9424e849869f0ce218641f48093212e2c54850870f048207a41c585a90b4e14e478a50a1802e11a4283909f870e16a284eca1b147e3424521509b940228246848a0aa133277c4f489e7192a278a84bc69f0ce218641f48093102a4254384870f04820e140f450958d3e19c400b84690a0e14342d485410716124436581e8a12718641c38b750b512c563ee8b14a123290c2c28a38a11f13647f28834a11b184c0c8864a896712cc28684689247248c3c4878301fa23da845caf30b4942265d780cca10f297c19250859d3e23ca841c19b032a0e32840c2e107f541fe0ca80bd01e941f651f85bb144541ee3728fb48bc7158c2f15079878a0f1c52c41a9835218b40c38108a0ef08543cb86b4a08f003c82350758eb61a32839c461098214142264d2783ee349a838c66b0daa1b7c385823aa0df08143858abea0db230c1ea506b82b625fa834c6df0db219ac38b4d5b8cd61c2c36b412f825e356a833c35318b141965ba84c09fcf19ac7f3506387e2185c41450618332417e1c682ab0525417638189cea0b708b41a0505987de0fc40085057845a0ce2824c36520914156386904e9e031854780505385fa099a828c3f101e20d02827c7ad1fb941261f880ef0671410e8219048a09b267c36d4c4b8cd6312a825c361202d41260cf853f05ca411e0068011120d411633b823717c61b7c29f9043118a067462d8d2b03fe1c5a821c53f033e0b9400750419e760bc412c4ddf835a377a81fc3dd010e) (ReplayFast.packedGroup 6 0x1844309860f223643a445e8b5321ad34467138d10a317389c2d4814d031a192c6885189a27e461e116833b06820d9487551858f5e08bc36f5183905245f42d251819c4e113c5ba85a50c2234462b590912146343c235cd2d145d103622786e11a2211ac206517f906a193c0c681caa2673a7c4f2440d881a113c370846d16ea1c342d285eb215f42bc8484d159cee435a235c5af0a2611ac3869132881b389c22786e116ce11b45ba870d0b4a21ec308840d154a1a2c8514d118666344468a517d8a72218268ac713089e1b845b3846f16ea01bc2d285ab0bd631b48ab8d14a2f734845564d1186661c4c3ee8717095a113c3708b6708de2dd403885a50c2234443d788bd0fb6208c14b86bf1072108c173517993fe283c4f69177860e0ecc1bc517593de45ce1df89daa2e3184c8a950f18e8243c4148516f8cf63fd439f516d8cf60a143a14da5827a051c6d28072a2d706540a3834103c602228b4ca0f22cf2e5c50251598b4a45642d54da59b4a02228b2cb75082a1d042d582db18da0d028b1ca3f1706286a8b0c3b313d5450e3eb834122860cea8afca2f228a2c0a8aec33d067600e41198c5aa2b727fc52b89eca2b3066485f51578fc21f6c35f8340a17308e41a04d15a16242e468a8d2f93fa0f244f54d159a5e0f2468a515593fa27ac4e08307079234c454b5153896e12d43244d159a2a27da697cd2f13c9345668a89fa9a5f27a46978d0ea2a32d9c8a7cb750b4945364fb83b9140d391e723846b0a2616928a5cc6d0ea145264fe83b91419451e3c98bdea28b27ec1dc8a0aa2870d7c4bb4d118c32186c6885141801a0532855c9fd13ae27ac506834d076642aa89fc08518b60d0289ecf51145d34ce69989e8a2770ecc50351398f121e0c51e51378c1e150289ac74b141530be51d8c2f148d33d630c87a919e944ce43d840ca263437c143912f8e7e1d0c27387b887170e2c2d6512d8e9627a2895c78117e944a601b826687af158c1eb5127869a2a52892c7df0fb50f5e00a84e907ad448e2eb8072a13f022c84f512183d2022a5b2c82d16c919464178650a2230d7c18c50f596f62412869c9fd146227ac5a68a46a15727f44f58a3f1c12275a688cb950022003c0068d109ecf195436f887a8667371419943d787ae16b2209ce270fcd103671387e715490f5e0b4819702990cce19990d30d2a437c1eb840d076242ac7b3819f222643d42318412a1eb3d9c0cf83d70666434c34a90df215610341d8911921e9443657180dca157434c1eb83331ece207c40e90ab0b3a2cca7b3c3d706663d9c87fc4e11f1543d6855853f00223cd2869c3d706660ec45ba8f672156207c5ab9042a1571cf43a087d9071616aa7b3c5a50b521f641c587429e6b003420943d786660f5c34a90df081a113c7b3819f129200441fd846721562e543fd8ae71e6942ae0cf800d002217ac1d890f5213f00448884f6786660f5c34a90df081a0ec422785e307f612dc25a870f08ce3e6c67e88e91ece2b9c833801899fb159467e800c9f37065c04485650b4d3d9e1d8890d011a23a42b585c51d4a192c32481a3083a434c00c43fba2320fec23443f58bc6023422785a50b4e44640a684b7096a058c32583f487af0ccc20683d69e6b205c1fc4bbf93ca0d3c4dd43d796ea43641eb841521ee16944a4853f1f3601c47b3441596ea258c00885ab08de1f641fdc0711f410f5e1728d3d1ecd0cce206841521fe0ccc79a83d70ff60e741cf839500e6141c2338465213e17ac40b910d07f5104e584890687af103420a83331e6a43fc1d88bbf08260f5c85585eb222643d4008860f224143d64028906a1572a6c85587d70ac643dc4838905007a200c567877f20e20372855ca9b21ea1692209cbbf21fe104c1fd4f35812643a443083870b55104e5df841321fe0ec41f290ab0e12118c79a9113801a14dc7cc4f359e6a241a855c5eb089e44348558010a21b1a5488c8f99011a44343f0911a9f3315947cc510d92062e0c47b4bbfa1fe113c1f5910d08272a6c87a909e86670ccc2098bbe9e27291450e8d09148131ee52189eb147e31ec4eb4c95948a291c50e8a41192a28ca5dfd11321fe2efc1fe809310c210348748333082a1a7c2d590bf1e254486402911f948e29147ce8a32a23b1a543ed4bbf8666105434f844f177d446e3db8096977f0d6c5df51198a0e10f423451178f1227e288ad01506b6141c18c90bf0b51444e1998415081a0f8487f869522261f6c40e85a50a0e405286dca2d145e278c86d89cea227158c2b290f721ea243422790c7222318441fa510d8c32184400890fb972a0fd66968ea4866743fc87d83f90126218420690e907ea105434f910d066616ac85f8318a21f290c5f78a46a21b43ec20684150d2a43fc1fc910ba1d21f6a884c74b13f5441e3a58a44a20b158c2b2890d120a3e7448450fba1f6207420a86950c22205c3fd840d089e44043ed510397f626c2880c5630aca24346968908a1ff024443090d8a1f7103487d90ff0ac61594874808907e543fe2d385a5032e218487ec09307e543ee20a8695081a0fc43ef87db0aca431c87ac861087a0232878c0930c3d43be1ad8954887712b421d848ea1d702f407950bb94861e4c51f4aad93f616144fb4415882a0e6c5568415081a43ac5ba83b1089e1b8485d8a9b0b4a158c482858511e5))))) (q (q (q (ReplayFast.packedGroup 6 0x18f64ef8e4513cd0dbe18a869f0d2a0ccc31e861106de1f5c2b28825105220bc60883f50b52446429c87090e1e267c0538df1001e316c7c980dd0682251c7bf43f5829a01bc0b18469096e12d4325436f8c7a184418a8695089e0dbc2d285a70a0e446485f84b7097212d438791530c9620bc0b181cb00e6053463680f702460a6405487db06861f7c1fa90cf0fd617342e7856f003e03344388849013a26044c48d39130918f618a8333089e18f43eb8b67127243ec3d5916f21d12d9e2b287d70d3e1a5422786e11bb617ac30c843b16ce003c69588bd104620e481d870f2132433c2bb80d7211942662bb80d7211a34b486d508d8fae415e1198340a07734cc15d81cf0e2a4274113856f1f822bc42bb85751a5a37b484c80e7130e28b2723cbff0681376e2b287d7104a20a441c917d0b5205340379014984b28bc5408a2c982334ac874463d862a1a54227863d14ce34542338ddb184a0fd42f588190b4245bc5b3800d0502304403943f58d2a299c68a84670b4e0fd4406916f0e7e391c03982812281391e036814101160a426edd11d062934ce6ac8994982305bc60843f594ce0ccc41387ab001a003c1fa8b94984b30942d24d15a2320fec8c6800e96cf186484f890c8c7b0c5431e836f0d3e431488c871522b23aca31ec36f0d2a1f6c3ef86e121ca11a438790cf081b3d4486d436f8d2a21e218ac40d16ce0dbc2b287fb08de11b42388b7500de12dc18a8e47095a0c541b787d916ea18f43a18565011209cc39e8b6708e211bc037846d096e391c0e784ef21ba1f5c199844f0dc2186c5a985a90e2604a48b5824515e234541c087d1060e27944c086bf15b134564c289f713ea355c2b585c715b31a3c345875f0e4340ec0f946bf8ade057c2b5463d881a2d9c1b7856508e22dd4237806f08da12dc18a8e4701121f5c3ec86bf011e01c414a809116ea0ccc22786e10c362b642d48829025206543bf87b50e1a1b1446281e903d62ab4390863d0d221f24651d08d13a11c863e883070d1e279231ec7d307021c84699431586de11bc038806f16ea15943ec8b67062a1cf43a18c2f1f410c56206836f16ea2d9c2b2846f00de05342d485eb08da12e425b87fb21ba1f5c199844f062a184431e88310c1e328c389917b1a1b0d748ae4ca38bd615943eb87d9183a446c4cf90e91a56450c1898fa719450c562068b670ff612b4206836f16ea2d9c2b2846f00de05342d485eb08da12e425b87fb21ba1f5c3ec8333089e186456c8813039a307468680d5062a45747d34d0d8e2615dc06b811f0ea211d443d8a571a29307604b88bd12bd0dbe2068b6706de384c048841510c125ae0728986882b138475d436f86de105460e840d16ce0ccc237846d16ea25ac0378071096e12e42d285ab22b21c4c0a68c6d0bd6183c0098fa10faa1fec12491890c7a047c651c4751946258e4f68bfb138511d688189da882b0dbc20683330dc211d438884b70972105205bc0b7007110565b3844f08de2dd403780710b4a16ac8ac814d18da17ac68681290026186420a8fa105761eac32a87d50e82459456c8273039a047c5788d1512c6440a68ad00b13c6279c4f289dd135e31240d986c692c7402c1c0837f060e0c344f189e713ca26044a789dd135e312456b83b703661f0c6ed447592d60dbe2068b670666453c23a86110c1e21842d5915908de258c1b7806f0e260534636883d0fc60d7482b436f88de11b403784b709721c340a68c6d00261fec8ab88310c7a047c1b7895488eb10345b3914f0bd6113c23a846f16ea01bc2d58d15029a1fec407883ca2f745ec86b515193ca16144f4447588ea10345b386bf8ff612b61d2883688eb10345b3914f0666186443085ab08761f74237846d12c601c43868f750f5e0c1445e829705ce1afc3ed440d8666113c20684ad0fb215945b3846f08da11c45ba806f00e212dc25c873d0e8646347d081e3185e11d4723c613231511d6048820f0aca1f5c72387130f72186c41285a9107206340ca8eb308ea0352878c5c514593ace1b383189c8f1dfc3eb87a31c8e450c8b585a89c8f425c71b8803197234ba617c14d1fea14fc2d444ad895a2d9c61786131c8e169c25b84b51d6530be20684ad183a2d9c19986e122a2183c87887131a3646643ea85eb089e2dd42d59187185d466668d8b75231b1cf416f8742a1e325ac2064e3793ee29944f24c1d96ce18448a744ad881a25ac60e84ad1a1930be71b8c2f212b1e24842c9f9187e279a68dc00d1a3538de4008c2f947638dc6174d1b972a03740079085208d34365b3846f16ea01bc03885ab1c26346c0098d0d21e112b6206918d12d61c442568c1d096a33d419986e1212934f63d58d3ca32f00345ca80dd001e23cc3ad8c48a12b186c2278b6708de2dd403780710b56456468d914100261eac7d087410caa1f547f0883906ce0c640f5868f212a428c3f54ccf947e28c46678a46a32b34bc5715193811e1ee2140c7ab05021cfa8c8d141231f051c044518d881a25ac3894b5396a6331e3ee8cc696a719cc67b84f70c36204c3fc87dd0e7e0b6c04b496b8ce633dc5b3846f16ea01c43a18e131fea3e82206c44f0dc210342b28b6708de11b42388b7521ba01bc25b8b530e1a21ec4b5918b0bd6184468a518b8b52192c0c6814c96a715943eb87d90dc21c4c8c585eb1a22) (q (ReplayFast.packedGroup 6 0x9cc63751a5966e36b440051a381c235aa8a3ca2d13ea451c5024111867604441a0519f93e20ee4500516582ba102a8aac5a9233e053288ac80108d61e4c51f8d2d145911ae2358a42896b44f4521424190022014120914484c7021462d833884831e4c8b8410d84c604340ac8315096a09021fac783205d090612091650482446488a869f192a0fd469085eb0b5204a485f915506310fd664a83f50bd634866908bef13f50fd612091190b520fd48cfc5650b494456120869f222945963859164a2ef26a449f89ff22ee291a88ac4690a1a467c64a88351a2619243278583022e046c18c4b01948a29044ec90cd13d912d618a833302b2043413184b516021c2c88c84690a1a01bc78991390922179440085eb0b521504636908b211b15948464b01821a056418a83330d2a1a7c13184b51601411605e803896031c543f091a316020d6c57691150632187c29d9045016d2c06234806f22321c543f091a51601468e41a919f08d2143403791190e2a1f848d191a598da16a4307843b223608e48348c110b55468e3f091a32236183c324864f067a046c2c151a38fc242e225ac159021a0c54120c44f096e12d43848467202a20d412086490bd639dc64a4dc39b8627fa8d0c9fb177627e28cdc7d71c2545ee4fe85c513e945c64fc83b91411098e0868159062a0ccc13151659e2642d689c8e4514ca343668689fa9fd706748b24f55877e27ba64aca4708eb441c3f4426381222184047869f0d2a113c7f584750e161c3c23480710a1a0a548d08263192a44e485a8e450792466a131c61303823d542d48147032a02240f4858304c2098c738811ca2cb06542d444759fd60244430844f22e211a428691a122f6447c8b285a90bd6201469084751a5d4596419808f00e20c04094818d085245561b491551ea245928bdc6131eaa45f42d4819522f6160a8d0c83522fa467e88f915f0f0645a28b8cfeb089e1b8425b84b50e1245c47aa9097227246765cb90daa2e312d40488861089e46727f5c09110c2023c34f869522e21c3c7f580890aca384a8b8c08f0d3e1a548b890c50e2a3fac3f0808901e22bb28b8c09110c2023c34f869522e23fac04481470b5217ac309911f17de457a8b8c835089e1c248b88240a33b20d48be8240a2d345a45ef919b972e27d28ccce33150d45ce8b98802a2fb184c2d4818d0c9d29ee2738a7a9adb0c1c1a68d6ca2af425440050a58d2a4292005c0390076002a1fdc7e119ee44641fd8d150e8623148b5819d0b5129ce2738a729fe717dc4fa410d82b20c5434a810d1fe6455c384870b22fa113c88c873d0efe425c8cc8af30b51466684b8129172e45928beccf7089e44642348d1500de143430981c11eaa16a4327858318da45ee20f8e712031455e0ac83150d2a455c617516593ea329c4f14c2fa23211a41fd873d0e8646340378013185e02443dc5157a2ae3fce18a90e51fe643948b28468a2ef283c6be89eca2cb056441a810d089e090418a84b5096e056434a91530ca605b43f183af05561d0c2ce87da821b0c5434a8333021a45943f0901506b6141c19d86c50e79459608683150d3e1a5419991650e2a40541d08f4f0a0e45643a18fa10fae078c5b75165821a455e8628314a13f169c800cbf90185019e3eb915d00ce42327aac6131ea9043618a90e5021a3fce3848468821b0564086844f0483425c8718241077227f423acf5113e909065068d2d140904368728159106a0c54234869f0d2a0ccc25b84b522a6194c309860f02da0ebc0c982ab22220d7c39f810d133e0ce20acc3150d2a05643fd82410fb6203c23a4d0d93e234244fc44758b4a141c75d4241862a05643fd869f0d2a0ccc22787d70aca09047f98dd9200217ac30c8813087630741b787151a1a15bc72280c517b211d4183909f0fa6197c8a7cbfb1379427e5fd89bea11b1f5c1a08085211a00ea800c82922fa16a27f9c7d7062a1a54199893906de3452120c31502b224443eb8b650d3e1a5433f8333089e1b8430d8ff310521c64663877f06de11a438a911909de1d0c2d48273025245ac6cc82410c7b39c45ec42418fca2bc4746863d0ad6090415185510c4a2fec4da42418ade1afc424824110e22fec785cded019936664fa8a0522ee278a1b7c4671d750a8e3e682a30f8d090673786bf0ad6170c312805f0f8e23ec3b44159862a1a7c34a8333089e1b842c3836f011e05d430d8ff30e32331c78587d70aca209441480890efe073c800882f220612dc25a870f08ce192c84f81a30376063c0f480730416090414c833d068605644eb824b141905665788159138e092c4f741599cc61fa43f585031cde056488e86b50d721f44241838106fa366c1638d98a23b282412589d29b370e041be82c704f905660ac8b910ade21fc6cd5103a1ca11a2800c31510724314800509f8e760a142d4813d00e5400618a869f089e1c547388eb29e170ccc1b7861b062a3fcc663808f0d3e1a5478585a70a0e051c6d280890e764004387846898bf28c451f8c5f1435426623e86b89fe7186c04780910d3e1a5443085a50fae159441480890f6a1c24362846903d201c47f9503b801a050414080729c8b277c4f38d0913d1376e0078f93172a029c7b982a705a635f231ec9df13c6154431e4d3986fa0e041d983c5078e09e4490895714b92d9e4ef8b8313cd) (ReplayFast.packedGroup 6 0x448c0b985090bd14666338866f0faa195488d88f7007623a41a0898b1ee1465e2f58e76a30b44e439151819146243a8bed12309752986530808c8977193c25d864c82e3066c0b880c2a2c3404c891c5d32245454e3ac8a78a27722746ba44e389c6023289bc4e3002132260388c88a23f16b42848f8aa23719bc3388038a22b081c35351058ac600440a485ac9a47348c6e14bab93f627fc4fc89ef1756276a2cdc59b1d69440604587b4a1f70ac417350eda2c227f286ec65f0d6d266e5068a3f14862eac4f543338666266a086cdc50219435629f87b6a163183c3098010a15f17144f142fb8b8a28ba086c10d087a158c17d85a49fdb1f747f650a5972242865e38a7e8f2744ec4fb42fb821a0bec3c950979c4e1fa2705c7e11c151e4e00a843d0ac616ac7098dd885f70e6c17d4333900220143c9846e85f7043421e84410d92158c37082fb0c220ccc8c050358e2e1f748c243338882113c23188790dc246d217dc10d087a110436485eb0666113c17d9035071e3e2c2308717206e1a5486b503588ca3e2a34acbef13350bee086843d08821b242f5844f0dc242bc086843d08821b242f285630b56050c7098333089e118c23287150d2a01cc00882fb04fe0b9c11690a49e6b281c59e89e49d8b2fec4d94e65946a2e0c50a4ce994322e0c51e4a4d949a2d4e1a4834d1391266e5058b3d13d11b262b18e1314f6463400846c187121d0a34fc9d30f26275234ac5eb0c1e445484b463d93d20efc50544b9a08e3dcc59e80a6896f14ec29f86de85070a0c0f444b38f06291a237ca09077e279a1fac3f512063b1480743f58fb211ba0c9ca0b0496275208dc28f07190436086811b0a263e2a08dc333021a46bc370839b1f32064c25b84b308da11a434a8071071e12e4385857f0b060c14674863d0d3e20d408d890711d2243400c890505ee0fd208dc11b0c9e183c360411b822e046c810469fa06a21e231eccf70e7a1d0c3d183890b5217ac87d44b9832612dc236869f089e160c31e871488e3240c76288f688df003c11390e08327064c08691af1f320e6c227846f08e2201c850447191e62434788890888df064c23684b90e1a11bc038810d073611c419991af1f321b8467486c916a60e3c386844f060a20d48a9860f0d8223a4482899b11e51b0633b800f046a0a24173838d0d82167c3ed4b538c224604324882f20691b260868333235e33a4236870d08de13bc86e8f990736113c3708cf716a619cc40389070e7a1d0c01d88e9005a0a9c169890d0efe1b0413986c90d7e244c6f28e65193e4662747c00f0466438225cc4b9032604341cd91af1f32113c3708e8f100e43b2747c08b011a02248cb46c9a2ba0d041af91ac8973043419991af19d2064c23684b908de01bc1cd90dd08e23e6422786e10e261b248d588071c4e179489b8d1b0512089c17382e9216244e43e44ce98292184c2d446c99f3218442d285a90c9619243ec87d7029220bc41481cb06d61b2431e81f721d243e43da46c999ea463474790d48877291c52089d9141e2914883912a83271a540868333235e0e6c22781930e121c2c234850d071e33a43648f35089e46bc34a870b071e33a488f843b0bd62fbc235443b8e123e6434f84690a1a1a542d285a9220a052421d911b0a821b2c880511b8d8a44061c481e888771a7c34a843b22353cd639e88070d82440459946c98d3e20d434a810d1f3219248be85eb0c1e10ec87d911b0fb63e8c36491b121c200640458f35077e244a870d0e1001d46c648390e1208d446e3eb8c1d1822446a87dc73d231a1dfc7f7c801208d33a637087dd10f240d441c84f719d220947f791050f5a186c00750358fba3e643088e9d0b52331c4148e9b02921dfc0078df1172a029c81a8904832704341cd869f0d2a46bc7cc844f23621c54234838f00de143487d8193236e427466a846aa36f201c04691b2832720d431e8192a3671cf48c687b8a1f704348d78f99073646c4234806f0a1a1a5422786e1092246cc87d91b588d6335462f50fb99ea4634403808921f546ce8d787150d3e0e3c22786110b52192c0a4863d039546c62338f8aa35f141c7c551ad9fd603ca8d5c08b011a022468d51a984720cea8d3c0b70051462e50589e9147a251c4ea50f193fe29044ec8a0f128e27b2689ca090766279a617d0f1147d257e16c8428911f1e245ef44ad942628b460c8a2e87f71fac84e410d9b8a043218ac0ef18b505660448dda821b056408687fb095a0c54617815907f604343fd836f0fca0ccc418870b0d3e1a5422786e1223211a403784ef0a1a188c3558587111e257c4fd856f0f06469c0628801157a44442f585650b06462a4afc5870d56188c447895f157a344c2d2495f8b0e1aac311888f12be282c4c4895717de15ac6f2860b1cda217c8bcc6bf11ce17424afc3b90aca1f5c5ef8b370efe17ac4af85a9025231b44628ca720ce2712447c9ff13b22874507835305ee15ac35f85d111ce23b48338ecd0816219c44783b7076a34566ba8041036d30be0ac83fb062a0434199836f223211a40378f1322721c5485a88010bd616942d487d722950fee61783150e16056408687fb06de1a5419984ad0ff620c467b911907f6345439e87430c261dfc13985a9025245e48d3cca5138e27bc4ed83bf20cd30be18a8159021a0dbc34a8c2e98df))) (q (ReplayFast.packedGroup 6 0x4394806429f86a60d544d64171872e0e941cb846f1bf60a7c87f829f148229143c08a0f0dc2276417b8ce3053e29043c08a0f13b20bdc0b889ff0e2a125c32f897513520e5c3708ebb09de17643fd88370c463abc83b8c1b20ce147c02283b714d905c63708ce302e10a7e2378397053e37ee3b5866d0d4e37fc27ac2b50ed619b427a429fa1d637fc1cb846f074a0a7c1ae820506320eb475d8af50bb21a9c3ea87d90cde19c48ac80b709b21d445728dfb010d0a7e1cb912f1bfe47048a282410e2a44e41cb846f1d7617643fd88370ab6146426491710dc2197c392872f17a22eec14f82c703ae1f4c1b98985230209ea875cdff072e0e94875512f875a2bd2875d1391755427e4e2906713b92eae6528baaa12b02443098a8e9bff0e5c0b8839f15e92c9e353820709eb07fc20a8fa088e317dc8a3439788de13d45238b27072e0d748d08474872f2c9c27a8a47072e27fc5208975127e26a44ec8c9508e21dfc3c6878b1bfe0d0c1ad835f141e270c17b87e91d56100c7298761076e2a1a6ffc66d08de31ec6ff912f0e7e1cf410381ff041e3d24270808f21d2425419c807321d6035c0b98bf70b4d11c64ec89ff148225d449f89a90dc211c41a1835b06be283c4e182f717ea3aac20187cd0ec20ed41db8e5317222a1442f892d159511c6336846f18f611c46ff820703fe3e8448384e10aca01cc068814102e6427a593c4f5072e11bc8bb8b2721fe46561b391a0964f0e5c27a89ff13da0c1c5238a4112ea24fc4d489d9069a2a541e383c51ca62c9c3c5885f18df1fac2e785cd17212c9e5208217069a27fc18386e106522a541e283c7127e26a4660896b0d7113d627a8b2708de31bc1ae9195234308143368ea70d4d46561028f4f0e1e11bc89c91c117be0ec484e909b0fd21d1c353866f0ce202dc7d94c6f89ea2c9c1cb8c6ea12b19b42388dff225e07fc19c8f2181da00e26ffc6a706321f543378671234d31be2378c6f1bfe28fc3c4880310020ec48a4909306b631ec3368471225e1a9c19d8339040e07fc3eb80b7007202f4891909e9bff19b42378dff0efe2c9439e84e11e4240548d24f218cda1a9c103877f0e7a138403981ff08e217ac3ff90e30f12448c807919d11ed37fe336846f10062f7c40083b10bd61fa43a384710d4e081c0ff8fa109c2139c0398019028215948e24c6f8dc244e48e083cb079a37fc49d89a5147e275c6378a429bff44e43708e6f0fd21d2c51e8e530ec21d2c4b689371bc6168c6b04c6f9c922f444c3830f15a113d6593839709ea1c3c8e344f5872e27f44e389f90f1211bc3708587100620042f584f5172e27d4592866d08e21a9c10381ff1f42448c46d84e10aca467403944f593f21e244c291a113f6085432f874b17a22dec392890f041210cc27a88a509a12c9e1cb846f0dc22c9c3878c6f1e4131ee34e876d1f0d31be63d8c6f147e361c4f54c6fa32a425429687ff18de1e244f34c6f860e37fc63787471d821f9c0a987890f22274c1a685cd1e3a25ea637c3070cda31ba8caca65100620044e289e7079638cc72487e913ce260448c894f0cda1d1c3b084710d4e081c0ff8fa112261384054807302a6215c75088430cc21aca790c9f9138e276c2f2878913161f447904c7ba27231ec8ca90b4a32f44b41a6874b13a9465689c8a65219733544f450b593f2271c4fd90cb13b52c9e1cb846f0e2a42d45939195147d2c9e102866d164d44be7999197046644ba790c9f9138e276c3c4821710023c8419451c7848a1b844f889f90f1226144a9831b100620040c4847d14d6182435c866305963e52191c47d064622028e2c1730b4d0066044801901160d6c13151c39efe1f6a8cec1410b4d31be637837aa32f078c799517f981642de3318ebe9c6b085471a480b8c16202a34dc9d5216e272a2f2c9c7069a276a237c69b02190e5e0b8839708771db47c543f5900a20043c4846e872f05c434e87470dc20e5c1fa870f1f1601bc28585170a220e3c21d85e5232e2c068bf85a88bcb1fa48498e7687eb179438a8f13201a142c28b8511232e0fd21cbc1710dc24714387838f072e1dec037850b0a2e144458091c3160244e42d4917f233947160b8869d0e2a0e3c1cb877b0a16145c2888f130bca0fd48e1c5eb0d2912461a0833b06c646b21facf990b5216940a48563092215041fa51c1a272200a4cdc99b148d45fe41a86490afa45fa8dfca1b0b8a284a889d1131535138e27190f8a36f11f450d5131873a2a3287fc70f1e2529ce2d78a9c82e30e6c0b844718ac646fa0b8c4710cda04343538207226205c453990ff236544c62b1856521fe46da0b8c66d237e05c480991b7224613840b985e882e3052c8d78a9b0b5a44c486f84e109ce01cc0b8800ca37f13a4226873d0a7a46ca238cc95237e465c3ec913923821c3c23851c18fb2200c1d891af233146fe8cb810d0d4e44e439191bea23f052c88f8a9aa37f07fc1029139237e1f5c2b18565201e23a448280390076197c1a0898b1efd46fe102871503fe46bc5308207227246fc2d385a50286052403984dd11d223dc482808b0cbe262c489831304c546fe2d791231cee424c3f3913d8e9644f2238c4710e4646ba238c6710cde11c28ded1b50e4946ee2b185a70b4a050c26e8072a373306c52151b58b5e46c626485a4a35f052c54d8eb50b5a) (q (ReplayFast.packedGroup 6 0x389c3f385af214646c417d4ab79c4e21ec3eb87df24462bac3f390a30f022ada91cc83902d21c4c03086e124721dfc3d58815101a492449d8971134a28fc51c89fd14622e5432b8fb51b2605d4359820b16de27ac1838cc1043e120c2408a591546493e096875f0d1a493615087c8a497195c91252498fd632e48515247801a003c9219245a3ae1f9a921c00d001e1d6c4795239907205a40309239147e28e483a8657105249063ef9224a47320e40b48a9922971f5c61585a521e7138480a4aeb95d628d2549c4e115252a6638980610dc22a64414507587c20f8c5ca4a9990720f841f1841b082e004400680dd010a003c47980370cae43cc83a41698e26091437085870a3648e443d8e2702d21dfc54c8a3f1472290c912909115022ae40958f47127a0c6c78781d70442228645088dc953348e484b41698e2205a42ac92391c4e1b843f48a98a1f315640488541217a455425881630c952a6651f8a3914861e0449e8c1b09922a620b4d2391c4e21ec3898061107249040b487e9244905a63ef836110522e2c29c90f70b5a43e40b4914aa48321ec71388152192488c91287e7178a428a91cc4e7012248e491e923f85721df291ec06f0a2e455291dc343067d48e627380610f52024c39e87410cf60aac148523787da02248d7c565235d48d661787eaa28306340b19140a46728fc904c9fd1486197c9045231830e23c2915cad1245548be26c8072a45b14242d6522ba44627544f487d1152948a633690df244f1cfc10786a69c071fa41bd87471c05489690489fca44727ec52b89e8a14b0c34852522196be209c4f5877f0b2d487e4ce91df131948763ef8ae4a43715cc35b5219801e00444794fd78fbe3f5a90bc01509d948568e98988a4271adc19087d285f70bec52140698fbe01a2908c30706f9483e1f78822a41b0fc45ca520b8fd6428c5e282faa413295c4f5520786da10a2901c3eb1a6e022a5f3c7df17cd47ce006801123e548065c18a3e8d9319e427486c89a8700346a151f38fd624327efca1b237e1faa7e5c3e30c36209a4a6c5631299350e48691d70fd5347e3f58b949013205c7ef85ac82e33f2c456412b8f1a3ed415f87c880c301841d2880880c3018468f8a3302e229044048713048a1b84507883723fe29143c08a3b0e9225d449f89a917da435c3a987c90f8e2a0422a82ef05ea15240e881f31122225c4338a7f10be216c09582209a3f05c403088090dc247cc2c3839b13fe28ec52287491482195c4ba893f21ae117422a8bed0fa6347c0ea830f15ae350c268518183d62fb2120c179036d01860b88711101209048c08a3500c228dc1d28acf073645328b9c55b097d01868b98a0700c21754086920115cd45ce51a878917be27dc54585d5021a48047f248af916a22ba626c349077a3132558c2731561329616d81e30485309e0a5808c97571e24238cca522e627ba120c809074a2024120883723fe0e6c8af84711ced090640485d502e21c443898c2723e644e41cd8bab100609041ae9007228a17ac8d8d1b1127947ce0b887111012480c897c06f1d75309e3709205240621ec75d912f1d76156c1cd80490afa175425f92070a321d1c3fa8c2723e634942b1915917b1481e26c84dd0929480e534810d240548162be836b01a6071467752038baa3cac75d87f52403156c8da51ff9e5a3caa404c809148e05c48feccb9147547d602287c6a30328d43c490a710013e563108a3e901305c47ca8a350f1220047ca8171101228e4304838f13ee39b47299180816b031c05a50538ab640527cad1f51f2a1882113c22720a53e5674f8789134a25c449d865702e21c4c1228929195a14a4305848123f63e52476c05f11da1742803c5630aca401a7cac8030fa60b2c0ec8f94a3f7245c52f4b01851e07a22e4c5c90fcd202658081710e2620248fcca35147e2bae6178c1e90131b84404892f1332259451c8a2b140e428c3c487e718e2200c400876107824732404ce9f14621e24656820b0106424c06b83f515d620228fbc67b03d12c060b88b010bd618848fb4b0182e22c048fbca3523eb32e451f4b0182e21b848fa8b011d3e223e506888f13f92c060b886e1160247d651c8a070f123794638880110060f048c04b018cae05c438891f51f160e642ad8b0109921384713913921ce1c9452151f58ba63e2a8f9c5d30ab619228f8c3b714b147be187830d14fd47b606291108c6f18dc0e48ffa9d4b004475251eb86ce080413351e990ea0b12746c45b1d19479e45188a523cb0b145d651e3836603328f0c5f7142515ee0c2857aa3bf027c04c847d09494776295852318e5476e28585a4a073005c33c9038a3b319e4274894aa3af17144844d378cf634da733c3c11ccd47563ce84830d65474e04d809d081147460068df0a39f147c359494d8cf22532108c09f013608444ca51cd8bf617f452c85cb1509140e281868aa2fb01cc0e3917ca397174c28c4447888e1faa8e4c03500661ada8e3ca8d202546d6270851885e30bc4201518192ca266449791811caf173472b46358dc2113c31a810ca34f2a146d18a589ccf168c73351818c1629642d18a848ecb11743b2868aa2ef2f7c4fb51478a4e3c3a897c5150219072e0c68163039543fe1878986956f2e048da8ab6a1d7035c5764dff81ae04226fdd03f0679338e1ab89be872f) (ReplayFast.packedGroup 6 0x2240fc86a71d821cc4249c13d0b5112464cf8c5b232a2b946ed4261881a15943eb806100ce000c336846f237e448c2f183fb225220a4914869d09224364044873703d2098463d4491a4521db43368087201a0fcc16e9120881b019c001846f237e448c2d285a709c2059c03943fb8122024c2738cfd218d019e248840d0efe000c23780610dc20fec2498bb50f6a0b8c03390cf0fbe1cec7e1883880cf023c86f8bd70fae158c2b290e9104a3fec41c806721b52f5e5eb87eaa1bf19543ea87d9233229f41a0922321b62dea5ebc5af185e0bec2d2874b232d29f605e8bd70b5a14242d3449387f61c54248840d0efe000c23780610dc214cc29e849314fa24ec4d28a3f13fa28c44eb8a43219e306c57b865f20ee39243ef820b0fa60c3c4c3835f0bf22ffc19f4a7d8a7211bc75f8a7d21ee3fec66a82fa9ff71f9c3a38e7e9d7f1f6453ecc2b0b490fee24880030e1e0fea249c5811ff5124600184930e1e103403087ab0f521dfc3708a7d127625c44d28a3f13fa2e544eb81751c9212443ef880d103627ac8559221060e0d3410b8a951d7e1ae41e2848318151246206877f14fa28fc00184930e1e275c3708e4900c21ea43d58b9502ea27f44d2893b08de12444f58307069a085c54a83290d720f144b54a7d8006103403087ab0f5219b423792010fae437c90686a7041e29f43a184e103fe081c0448073028e4712900c003081a01843d587a90cda11bc86f920d0d4e083c53e87db0aca3472248c66d07e2209441c8b330ac6159464784950112160402584bf1862157c3b6850f0d4e077c24850df8022003c6a14d97840e365a249c06100061c543708245081a1eac3d4849321be28fc5ca8a1b13d622041f887df01ae1d42249c46f00c21ea43d5871509262534336920118f248363a38ec10e621f9c09e85af0b514806007800d23ae21728dfc2031b2d465e2648aea881b1034030828513d6465c4eb834d147e085c4fe8307146226944b8893b152a0f1c1e2832901ca1f4c3308663107e261c6fa8574a32f1034030828513d6000c37082450e1e437e50d8a3f08fa28c42a889a512e224ec2bc80e701c2039462f84a52402114402185f514be213435b866314fd1036030828500061b848df870f21be103286dc5c521b5452e85a87e7232e44b4183922b16f628f285ad0b513f21e044fd50df80c2000c142920d08de437c913914b1051489e1f183e124520044007800d0e8e491286fc00300c211bc86f520d8cda139c3a2873d04e61d1c760920d076220a43eb817314cd48363f385af22f642bc2d4830702520e0a8dfd20d07f70fec8df8c2f1a120bea42ec85d0fcd4836001846f00c21c548ca90dea37b19b4913503ba2de40ec0455129904220a41f183e10836105c9148087001e003434e9128a1bf20e441390c9964a48a268ec1ff01112bae32f8d1c95331f9c3a39114915f139c4a548a19d8248a2142c7df219220a2001c0610dc21c4c1228003050a28fc51c8657115e3d1c450873b244922be51c865724822082142c0610e22000c14288af21be1dfc54c9251241a20943eb91bd0f562bac0e08c2b097546f643d8e27244646f43f3520d85ca0f8c575cf9301ba00445754a998fbe2094172905907e22a6286fc0910f5214e471387e70b5e12ec85e8e0582c64552457c0610006209c41087df115e48e49288fcb07c200447c98aeb801e00347b988f315b30c1c4ad48af80c2000c41087d51e2a0a148738a670ba62562142c0030e26091403086e1050a24ec4b889a5147e28e44fe8a310cae22bc3bf8d931f6a1acc450873b13d60c1c660821f0906120455185770bf22ade9278a58914328e432b877f1f6a161c28d87a91c4e290c848922502562e34392831b0442228478748af8cae209c86492248e771f7c41282e524190a1603086e1050a1f543eb8ab715d62b643bf87a90f5622bc3f585af2146178c2d385a50dba3ed40a3873b03d6082c0f4808895b3018400182850fae2adc3ea88271856178c53385a70b4a065c2709247247e437a4acc4e712b10a160018061104a2084172920b0f520a1492883e3115f00449234285a0b20fc4923416989022a8a001c285147e28e432b8061115e20bc50689fd134a25c449d81690e2609143708f4715ae2b643ef89eb06920ecc0018f9095b328fc32b882f141a27f44d289711276091456c877f102a1acc35a848104163e4470289ea9f230c1c7c84ad98cae26944b8893b10520ec492989eb060e0d247c680039df6000c22a8ad8a4a7418c1f78b94850b48e41429096a47332e451a428580c222bc41781690e2648e440a880d050923d613180ef0ea10a163d586230ffa161c9288285125e26643f58e530b4617342d7805f0bc623d454c81750ea2035c7f5c5770c6b0b2430642858f561dfc37086571f6a18d4359820b08e6253454c833b0ea2414413280390cf607a439d828522463faa91cc061115e20bc91c87df24a332e4924c92f133227dc5038d7d13c948e603088af105e05a44148cb9125e26644fb8a070fd635f42d789e50bc6418c1f78a98a36332043f44a99a4861fa2457c713048a1b842c3883907fe48e443d8e27153228fc51c89fd14861e0409590910ea61c9439387c70f9214747878275115e0be254cd23902d21c4c0308ab715321ed43bf91b10fb243a40fb8c10a363)))) (q (q (ReplayFast.packedGroup 6 0x3efc26c81ff047e0a5c1739190a00f169c0948b6510520ec47fdcffb2422427a47ac003057a169c03085a511ea31e46ec800d09b23aea7fdc9c720ce27ba593c061057a000c2d38067107612ec1fb846f164e08147fd88290faa400e3fa86a69ff71c3c370812907623b2a796ca97137d3b2e6cc837d060e39126edca2f036626fa6ccc9f913e23b2c4fd4b2791ea42fc41ec2051e9d20ee41585d51152303441e87d7107520f62ea882b07ed12ee38980670006018437084bb074a15943ec8f2d107a303455881f71bb52ac62b2856321ee440241ec5650ac61f5c3ec887b10520ec441e8d99164e1f4c18389e713ca3dfc3c08a81157207dc5584d9993ee27ec4f789db1be216141a48f3b1b3120f63eb8c79107a00e401d8ae4907b1f640fb8229200512ee03386e1107a0af425d85a4907b019c41e8c0d0e2601843ef82bd0b4e169429c8bb5230e1ed26f8cbed13ed20f603380610dc20af42d385a5107a12ee26484ba9bbb282c1a489e88977377443d8b270fa60c1c4f384bb13c9377643d89f713f227ec3a4858517da1e046cc829d0e513666011887b13ee254c4fc898513ea27ec4ed874908aa1e04660812b15022b5c6ee8aa30bf215da41ec7df11ea20f46ec4d57812243f263cc7df07de20a2593c87b244523d63ef871187e220a225dc7811279019e00180670e261dac336846f164d019e001806708de1dac3368c7880cf000c030871100ce20ac2ea84bb11521ea43d591410b521cc448848a98baa20ac78a83f680cf000c0308b6300c237c43d587a90efe000c37080670fb2158c2b288a923fe205447a8d571ff605d404481cf225e29a40868ebb09c246d42d487430a8604a41398d9915e20e043e8830706fe26044ee82a3076a0ecc4f389e5129e2b5c6ee4ffb9d760eb427091549aaf1dfc4fb891d13f226146ab8f9311b6276c7da86b302ea073c10f8917130d23d63eb835d11ea401a454c7d9151a16643b982ab0e850af6796800282ef100c20282bd02ee22a27bbc6b514692d8e4168b629be3000c03387d91ef6334e75d8bd789c21cf2281c4ff0a052a663ec8a8d0b32252a033c0670005217605383b31ee509864fb895b13f107e622a90a480cf019c20a85a480cf1fdc8ff400380c21b84033862304c207e438a8497000625c44d28a3f13fa275c52190cf0f02197c54a8a0d06a60bdc75787c9183641dc27e851f008a237c42f8697876e100a0b1c9d51d5e282a001c00300ce07e4130846f00c22f5c6068697105e058c3ec87d7153220ee4128e091769058e03081f90e2a2f5c033800304c21a5c4178a95181a1dfc23786e11ca639bc42e88250faa2a642d285a7097614e40b181c9029a34c400a8af109da13bc3f58cd5147a25b44ea922313d239242e787d1107521761d88bb5229614e4669469790ba1a5c6f885650ac61f5c60687eb0b5e38245da915d211a3afe1af80f29c13159429c90c68d2f21746f891250cde3afc29c869697af0184001806703f21c542378bd7105e209c41087d51c122a662d78a992245382620884ba97af0184033826103f221745eb87df1be333548c54bd780c209840fc882907621fa43a589d520ce282a42ec6e1216a27e44e389fb152a1e043a582ad97ea27ba0fcc0030e1e098423781f9181a21743ea87d7055a427242ec00304c21c3c84e826103f23034001846f17ae1f642b2820510ba376e6ec8c110b5214e43da4bd797ae1f6a67ec53d0a7211340464c0d8122023c3da4bd784c2000c03081f90cde019c75f8539176a13b4412806f00e220bc1d74a95905e2d7a0fcc0030e1e098484e800308de07e43ea8c0c855b0814353885d0b4a142c2d382ad242e3762156c2050d4e21742d284d905721dea0fcc00304c2019c2378061104220a441782ad152a2f5c0cb8cfd0ac6159404481f90d4e376c86c850b151d376e15c912299fb065c001846f10ba169a5ebc00300ce018441782ad152a021c67e8bd705ba43a40fc81e899fb019c030882f055a2a543ed485d8b5e21725ebc08707e6316c5724a95800609843378ebf0d2f439427642ad80c2000c2378067105e0984048809307e61a5c54a90f703f208a435381e9055a0a5254ac091012644941f946978122000c3ec86971e9e42fc61585a68d3b20bc7bb426180c21a743d5877f00ce000c33682610e2a2f5c23786e119fa1f5c3ef8a95092644541fd4a9580223e4c06e800d001e3dcc6f882d3054e0d34183821714ae2a5433183c5078e1ae44b5832899fb018434e87ab00ce000c33682610e2a2f5c2378cfd1bb6158c2b280891cfe124e76087310bae124a6edcd9707f533f64cf8f9301ba00346f88cfd105e2d7c4128f7307620d347044cfd8022003462d8ddb014e0d0467cc3b120cd1a760308067000619b4130871517ae11bc34e8cf91ff61f5c3ef8cfd21561db43b7882f22f93fee410882924a620bc855469d8cda11bc04791bd0d3a3b043b785d7027a0fec2f185a90fae159439b90632102022267cc06100ce000c33682610e2a2f5c2378cf90fae33f476085d702ce169a67ec66d0d4e1cf439f91bd09c213a4154903b2246169a67cc061000611bc864882897af1ea427388af224643e2248c5ad22da463a206c7a919f10fee891879b0b4909860308067000619b423791bf2246178c1fd840d0fae159413087ab0922) (q (ReplayFast.packedGroup 6 0x2a3c28390dea52f0e4c94ac0710ba6404a949d28313814a463778bf4a51f19bc338808a9d8b3b144ee4c558cde19c40464a6198aa2984231808c84e337cc13842e784e60b9a946c28d19614a2e050838ca377448c8dd5289a5120e327c1c7d71f06169a944ca9b051209fc8dd808aa50f27dc4fc89ff1d3e27f2942c66d050e3b043a142b7856e1a842858072a50726f474f89baa487490c50442b78d4a0adc350513393da44cc4f35281a20a05248d7811b011144160478091220949fe3ad8a3a8efb01bc036877ca4fb0b8c3a24a87926e25b44d08a86a4f724bc4b28999150d145e28b877aa4f31b7451d5277845a09ba91ad235147d157e26284c30a1a157a7aac3271ad63d5293ac65715861a3c3a3844f210149ce5158a13180628ba938c9f11e7e271a68bc5ad1a2e169a937c4c308822d6a5eeca2f14322f744df4c0187ca3002936c9e50e9227a22edc5db151a2bd410186a29f331fdc7f284e11f3149ae01c803b067d49a6617856ca4cf28ec7cd8b96959713448218acaa4cb282c6ed8192a2571bbc8955263953646ec4825237a37a003c85692369e7b01bc036877a9c7b19b40ff8b00821b1a9c08686a28ddb1bb479e41dd8bea17e4605884b11ba3c3c395872503ba38f2930cac70909321e0428c5b190e3dca404c74521ee202292fc3bb05de102292ec5511dce1f3292dca7f118e465a92cc7470e9628bc33691bd081a491c75252578776261a92ac61b07da2092182c3051fc906be0d7862ca4a711f462e467d8cfa3882927c2ef0f91491e1f692369ff73fec91b88f5237b46f40a58f2ea46f052408d92369ff70fac85683ed00223fea91bc08f0c36441491b524587d60fb4053510589d244128dec7ab051a46f433c84e90e89294633c8a50a26744cc4f5496b81ce25aa921ce9f140d2d562e28b551a5949067c48d3ca47f1dac27a912f08de1a9a91cca8d0b4d34f6138826d05aa090a2cac595151a1fcc69e522b8cf2093c5ad51e39de2478c3165229860e278a653c17f194d489e1f79026a4471b8c3a4912aa4432a8c5405219840a116290bc93d0ea61342908c621148d480e3b58dcd041e1cfa5dcc3e1177148060068011001e240a6d2cda5027a3b028f5c2ff04064662830c52d0a421f2a191c6f1064531963838c6497cb067c8304b6d8fc22f92418c83116da2b9a843c32701ce03948434ff997463fe26d0cf6b1b41469e8e991a69b4f39bc6d34d39860e34e2704c0911c1145a63fe91689a0b1f7c929463b9ed6341231bc63b0c6d16661ad859882571b8c0955187811e461a8b5c19722d5346e0088d1aa0c3023c8304fd1842e3f427dec6e51f79086e331821aa38b004492144938c26124a8dfc3dd16dd298687b8a608033023400c50778cbe41da7d2c00f1f493bd62d88ef4a37b1eac901469d8c2e1a728d4c2ff23d514be355852ea28f1f848d443d787ae178a828c7df20a1418e3ef906297cb19dc5f2501f8fbe407a70fc66b1c3d3f063ef8fc09ddb19c47764e9b8fba3a6a691c3711a4522a630888a8a08713cc8a34c118fb23042625c7e118953c7e0498f1e9e1f13cc7874f758fba3dd2717c81f208510f621e8e2e9efb0ae47be51b5950a2e4452c821b14fd46661b689a2a32f390422f484185420a9442086270f9d368e1db8da2a327026c04e840aa3231aa43528af50fb219bc33885db233a24126e6c76b1b9946263ef8b8b04520fbc815517d8bf245b60d5862c84371e3410d86b4a2bb1e3477286b4a2ab1e2c52c514f887215d42fa84d4a0071f7c801514b8f2e087c57b514187e23e4a85ac66d0ed61a8485a86a2a25f19b43b584f50d4544a643d87d2a24344842d291190d521dd47c351218fb2158c55f4f5988e63d62673c7f519ce3aea880d14f13cd263e3a4898ea1fb21fc09c50f99f120814138826d05fa090a86fc50b0d413e260ff8f88a1b701143e650c983fe2afa85ad119214b463410787428fdb355c4144347860e0d1c3f64f5f946228ac5168e9f146532462b285631ebe1dcc64841658172059406a508d860a3aea840d1b51d75401e6e08a2ea00720843d4873a915b20fc45682f89ff700344794fbf85c2090a7d7c789148d3e6e3c48a3a9e2b02448c94ecb8a2e1df271bc6710fb5317e71b8a3a8a5f44e43c08a448a0b14bc282855c964f116c50e43fb80de01c427085d307f64552558ca1b08b6317a47ac00d243120460f58bbc8ee7077c01d4599a07e457225dc09100de174c26c9154860b1dd42ec87fa857b30347e542978b4a3ebc2d6423f8e9a2e420feca8d0b321dcc8b640678bc6463c2d3400380c2000c033883b097611bc11f87d9052e303455881fd151a38240ff8c110f6907f63bb81fd0d4d0a5e11f87d70fb2000c0308067107612ec5b2846f1e2a20a414b82bd0fea15942b187d70fb21a9c0ff83131f3643a401c802907e50af63ec8f15040a400a14bca8d0fe6445211fc00300c2019c41d84bb16ca08fc3bf8c0d052e0af41fb85a70b4a20544068539133e1694264812902ce1f6c6368655068242d47fd918b12821cba156c2ad138d0a5e030800300ce20ec25d823f181a2d94370870f057a0fdc2d385a5102a2034094853923123b2c84d8d990766391211fc00300c2019c41d84bb16ca11bc15e83f70b4e169459388f5200e1f5440887f502ce0eac75d86a7060a) (ReplayFast.packedGroup 6 0x15dc06b8d330aea2bc4281867f0576186c30c8ac5092e303c4f189e713ba3bc459589db07d611b4407830519d33e749924b2b89021e047318af10fa60c3c1868a7f130e21ac46380df019a465c2b7446d8c3611b43ed8f7116560e6c41c8fe0981f15d42bb8af102d2268e24b8a2d141244047788adf0a921e1475787cd13a60ba4102870f06d6268a56fc57701ca039c5fd8e630aea2964605886d11a203342428ac70add2b1673185750aee426c9908e4501ce152c0b4cad702d22a022a5cef1142e152c23c8bcb0e9e25ea281c5eb155e2924699887b057618642818af10aea15dc731847301ae2b145178a0b147a28dc7788ad71a8a07bc4f487df07de0cf4813835f0e261604025855e83df120407380e5236a261c3af81ef0d192b165578a490bd615dc06b857515e234cc43d8ac5146a2b5c2408a811546082c4f287df26152b165578a490bd615dc06b857508e62bc415d85031a6621ec2c387530e9216142278455158a2b2c3ef83ef067a416c1af87130b02012c2614acb9cc629dc3e9830f060e0c3400289e711ba2b2c5754a7793f229dc4ed4ac5955e21ec524861b0c320fac5e2839b01ae28fc9928a7795ae4882281cd3310f649cc84d8e650a0633a456f85750aee3bc43a98ad709021d243c08a8117ea1f245c68aa305ea29da557d327155e1b843d787dd0c321c0438186f7158a4ca496989ca958b1ebc3ee89d113ee08bc36b86550fa60c1c4f283ef206d2abe99387af0fba0aec2f58c0f145e282c4fd8ef10aea15dc23980d7217237744f483070766039c192820b0dbe19543358a371a8a2b1450c8aaf25e73b344ea4ac5958a11e479d8a86981f4c9c2f58d330fba0aec30d861915e215d42bb8e6308e6035c85c8c0f13ba27bc18380e701ca1f4c32a86590cca199c94d8a07107e1c2452c84791401303e99385eb0fba1ebc2ba8473117a43a4699861b0c32303c81a4bcb8aa211e45e592f30c614b7696e89f4a06b15dc06b90b90aea11cc7318af10f5e1f749958ef1265a4cbc81a8aaf266227444f28353266542e63ee90b8a6670c1c3c987d3064a082c7b353318fba19645f685850ea61f4c22a830f060e025485c89c4a06b1f7450a90350cb22fb42c2875325fe1f4c22a80a9060e02544ef89cb04722b92997c4730576125c2a88479206a18c432a92ff035606cc3e980a9060e2152996c2bb13ee37c43a48c030b0a1d4c4f88455155e271c04a8c8303e2038c718532b8fba28ac4fa86590fa60c1c85c89e2a65319ac70f823522154c9e3d787dd07d6208c1cd8838a64b20e47eb89eaa647035c5168c25090612041058aa325e2278a173c7c90e4e0ba41734a6f8b0a11543a98a2d12de2b5c90b8fc714de011296ac7851d5d2abe38692d48b3f1bac3808a1688db167c55790e8888311042365321945a2e0c509531f8462413a135c04904d5415e3ef83ef20ad4c763ad89d6a63728e458f8a3ea6331f7c71053178122139c65d52dfa5be20a27fec70f1ff9416e1f7905aa62b290c5758a3ea627290c9828726a62330340cb88289a030db4680414d80de1374044814c9f0307fc7c0420384061c3c7be86a89d6b0fb40a48eb4a61f2fec4f548798cd621e2986c7810cbe2e7a985c3ef06814ae63ee92b8a613110c692530789fe13e431552b98e1a08bc95c86770dad4c16521865914714c0e244844ca603012c2604aa1947e2a8451c52ff8cea19dc04552fd8e1a09a26f5c78115021f241508dea963b286c58e8a38828f051c2d652ed93f24bb44f34e5b90be396a643cc870fbe3dca97dc9f901ba4bb45f389e680cb081c03252f9947a2e0451a52f795ea01cc97ac2b50d45140e90f887b126625a450b8a3d145a28d42a887490b2638747e387cf0c62140c3c292f383563b9a978c7df06814bbe1b58fd2a5db24cc4ce8a091afa28fa975c3e3012d40d63ee903525353cf6335929910c21a8479e82b6a5d31c0450a45358fba20a497483ef04623f6429a86d8a5d31f741f987ed25a54b9e37b8a38a5cb19d433b8088a5c7275c5fa8a0c9e471f74048819707e2345c2d680170cea110c79152e18fba1ebc74d92df90420f8441c52d38fba1ebc11786d725a61b6296ec9e3191a281296dc7dd0c32186c04b52b38fba19d495952d9845e356a96bca2f0b26286296ac22f0db11fb63d687eca5a719d424750b987de42e2968c3ef1fd923de32a865f1c4223da967c6190c360042966c00d002200da965c3b11989217642e8f929357355c1f9808713554b2630c8b14a58f0f847f64f798f4e3de2962c7a512b14b0e247929aa58301c423452bf8e8e1a8471352bd8f4e1d1294fc03d0076022c94f86d90ce61eda5eecbdd14154aee00b800f091e1ebc45e52b98f5e022c2448972839b05b40e652b787d63a6a95ad29f25664a8c74d8010a5671eb424686d4a563023c82f52af941a0efc4f552ad8a7614fc36a52ab948a28ec6018a1c8b37166c8914dab93b232a451d4c379b5628ea54dc14b186e2a6a954c4e70f4a2aea916c5390a6a2db261bd22d186d4a9e5078c5913b14a962b18565253d4a8e94d8087156a1b5a950c78312794a7e01d803d0db544de04980910ac644dc2d2504da09a30726e7cdcf14651b067f2877109c21b042d4529d9476429c2ba529b8db6267c36a52998a7214d436a50df8dae14f436d45078b52))) (q (q (ReplayFast.packedGroup 6 0x15d466980150aca18649958a2f0ce61cfc7e687f32339334e01a92b71d360b8447b899512c20b743d787dd0d560aec04780930ffa4bfc95186e114f21864247932b257228bc4e7873f05ee1d1c83089010f9129e62b18443197523de3d787dd0ff21b7c517866b265518663358ff084671fe47b387d2806b186c30c80351d4a08cc389cf511729086e06e800f001a0b4c153802d0e2607be37585930ad62b1c983856d0aee15d45fd8ded0c5a039c241815b12fe07bc10d8d528e270374007800d007a0b4c153802d006e15b46968577170615d46f68ef10c5645f42278ac7260e4804241854309821b840f78d5308be086c6bd4233806a186430d8ea50466037453c800f259e003401e803718b602142f58b83240223dc0538b6507be006c131871306c616042af48f78bd6186430d80dd0aea2e0c2bb8a790636321c7c987df001e00349678ef119a623d447b89051c8b19b491f48f781ba1bac007800d05a6316c04288f7165641dc5904cd38c32186c53c87df001e4b3c0068c5b010a334c48291ff102e0d02669cc5b010a488c590cae523a129e630c861b1ee6186430d880f259e186c30c800d001e1bac16982a70bd615dc0728575090612040738a5f150224140168ef11f223e4c0f788f50cda1dac1828fe510262f5a0f7c0e5090612040738a5f0dd6195c6a281ef117b1e347da4233806a186430d8ea5001e4b3c006803d010a1fe41198b9523ae1666006800f21e908ce967861b0c3200343ee8233117a166405348bd8c36186462d88bd1026207c7eb48bda59e186c30c800d001e021401e87f9120a0c6c6438f930fba0b4c153802d18b617ac96d86550cd60d0419f88f507620d0c5f685850fa6117422a830f061a3bc479d8a7884674b3c30d8619001a003c042803d0ff224147b982331f260c1c56f88bd014d2b7e5b28d0b11e922f618392cf0c361864006800f010a00f43fc89050fba0ecc3e986550cb21b6c47a870b20ce4742119c61b0c3208cc407c3a5014d11b638684c08467186c30c8f730bd60d242bb80e71de24b3c006800f010a00f43fc89050fba0b4c01682330efe204c18288f50dee1d243a98fc719521f242a482f51b4108ce7b9857701ca003c7ec90710dc223d45f68c030ea616149008ac70e1a02548e840358bd600d423682330aed11b623691bd117a00d45b185eb101e0ffc15d875512d717142e5856d0aea15dc731862b0c5a147c7224755934a28fc49d89fd0eaa27aa2a5c57509021bac56b857703de152a407c46d237a22f415d85eb145a24ac4ca89e313ea1d5618384418fa6198c2ba896b0aed08ce06b8b22806b17ac23691bd117a08cc30c861b057620e45f392fb0aea00d469985771706120c2408441140a27bc4ee8a0d060e17142e58ee10a9511065788d3308823e442cac9eb215e1faa220caf113ea27f48bd8ef122fa18ac7298e30846711b445e82330cda292433d8679011619543ec875507de2f9c2ca85eb0c321f542bb80d7067a416c389835f0b02012c915856108821fd484047558bd634cc15d880f140a255c49089dd1412281c2ba87550aed203e75c80350bd60aec23691bd1a66294405487ab0c362bc42bb8e2101ae3bc4407848309023e445b38adf06860d4c80581cd138a033c6654adf9b462b7a407c5eb13ce44041d98307019e030c09485a1028229a43a0827306f108ce23691bd117a08cc370912f149108ce23688bd0466203a56fc855181206cc2e18ee70815203e2f5846d237a34cc15d8a511d72203c49089dd141215dc18380e501ce3c5c4c3480f9d7200d42f582bb08da46f46998a510f56186c30c8af11c422b7c24184811f2247fc40791c316423fd42ce874495bf17ac7788af1006a1eac8de82bb13ce48fc51a8cd31a8a1d1c5e58adf0a9214ac3e34e21806a28b44f1848309023e42528c91d13f2276c2ba857701ca039c4c3866306121f4a49ac58100962d6a119c3ef0fbe1eac6698e651c42294411989349ccb450c89248bd88da19cc3ee87ab0bd615d423988bd221511b6732846d07c20aec2f58f7107fe42e44b68a2f147a0bec2b685770aea18b407c848302f241aa85cd11d0dd642e288ec5770aea34cc7f050b9945a3e7451f4fe181ae2bc49918f9d147e197c540816904164bc20b4ca3f02d227aa3aacad71a8a07bc2e387550ad93dc61d2846c9ccb3dc4732846d1eea1ebc3ee861b0c3217ac2bb857501ae11cc7f086d9253608e432a866b21ce48927f0cf750fba0f8438490e7260a2bb49124e6588da3dd41ff85eb1cc93dc61c7846c9ccb399417d92d69ccb1ebc7328f9d0aea11cc73185770576286c70e8c030aa211e451c86310cd605e4705930f12fd399666a8a309c8b05e407c897e985f27d451887eb0fd20c342d185cd22a5303e3ef920e955f30bc97c4503945a1bc4509446d8a062abc2f5846d0dc21bac3808703142e274c4d187df244d268e102910106d60124920446d8a0619fc55782bb0bd611b44b689a1145e282c51e85770aea2e0c77880d7090612042a589e90fbe0fbc19e905b06860d7c932454b97f6039c0728a5910da2324066856f260e117a236c503155e0aec2f58af10aee15d47318d33158a11b432f8a2d1412279c07389a30a952b162bb80d70fbe0fbc19e834120b60d0c1af820b1502309450489bd03664472236caaf0bd6) (ReplayFast.packedGroup 6 0x1bac5374a918dd628b24d5c587006a00c42a591bd07d646bc4d5867f057629dc54884b4955f17e42fa8a86952329bc32f8ad70f02342460d80631cc62bc473786251fc215da53bca3124b21fa2537ca2d147e3e7451e49ab857621ec52489ab050229bc1ff817114863c4451b41718f022a047ce8171147129be1f5808f1072209441387df0efe03d45378a0d1f3a282a537c3eb0576023c0498a4b19d2018c56b8e6315e20d2437691931816265c5684a4b85f6290c60f8a3693572abc51f43218af20c8435b46ed8bf23b5a2a5c031006a4b82127c349149500fe9059305244900c615d8035006200fc1cd80030a9619fc5b2824f141227bc502898912ae248450586eb0cbe1e0468487d3060e018c56b89dd0c4a2b122a5c031073600d45248e6315e2000c01f82bb011e161c37687190f562d8c63c8a0913de28144c48a0713ba195c9298d45060e2b5c5008b670762449c4e4854b0bf2212c46e8a51064e0d0c4d5900a94a317e432b857301ca1adc5288a5e8a97398c578854b0b8e07ba376c6ed074a282a376c2bb006a1bb43c08a8102e20e9450346ed941227e461e89e7060e44a2374ca5713c505c65f6874903a21f2412382a102e20be2140c87b145628bc6018a6e807f00c401a839b00061ba401f824f811e024c3d5866d0ed633948b78281207240ec8749238807f00c41cd86e9152219fc01a800307fe0aec0498d4d0dd629dc5958d7b03d6081410381ff2316275454690e90fbe31e41f7835305ee09643ed85a50efe460c376803f049e30c42608a189af7024c01a9191089e21842b585af0b4a1f643eb90e9182220a417090d09657398c57886eb0cbe1e046848c1b15ae018c73786250aee3bc45954a778062398c57886eb0cfe0aec4c28d9913f6125c32f878115ae018c3128577158a29da6a6c9f9147a25a44ce89330576023c0498c2513ce1f7c63c83ef133e29f2612c34907660c1c64283270fa6039407386650cce20fc44d8a590446152496a4a91806a000c8978a2d0dd627d44ca892b011e024c5178c251836082c71087df07de29f675f83410aca29f2374c0310736292401a8a910f5631e4374809f013a39bc4c089850f9e0d241d98b988dd3161c15d8031073600d40018a4915221eac63c87fd1c5a1c642958e6315e20ffc04786e90bf217d44258c0b11ba09845ac89e51a8a494c4ef8b6707623f541a18353201627144d5c04913552d9e20a8cd296b317d41d98f91000235ea130caf113ee276c32b8d4504c2245c1848997130e294622a914e8dd3161c3fe82bb006200d43d58c791c5a398c57880030aee15d47788a5108e612042418f9113ca2d9c32b8d4516b229647738a850ebe1a2c37487cf089e27142a18d4c96b306ac8be80df01c618c42d789af0a8649d40f58095138a0dac0248b591a7914ae73189f9146a279c6a2834907660c1c1a38c85064e26f410580e701ca35ec2ba8fd50a9211e42958eaf0f9a285c4e982e900920dac1374fd595e23d9a716ce6315e228b44ca89f51456388432b85750af22b5c9184a91806221ec1cd8a491cc60ffc0478093006a161c7f88ad71c5a28bc4fd8a371a8a494c7ea85f915221f7c63c867d133e0fbc75fc33b1d7e0d02548caf107fe37744f483b315213f564d08e6315e20aec04780930aee3bc42a580d713d21f7c63c83ef1fa938b6018839b149221ec2c3803507fe3fc456b8e6315e20aec60d8781150239bc1059035159617e4040884b112e227c46e8e2d13ee37c43a48b8d195237ac1104acb8f0239bc60d8481150221ec57883ff0aee2b14119926d13ca1a2c3a98acaa06b00d44fa8a2b1c422fb43a48aeb0fbe31e41f7834103d6132460882969fe3398c57882bb133a28f451689f9146a16143a49129060e0c3c4f38c79158a1dfc0ee46258bf2212c52c88cb232e15ac31282a31b113f365fa8eaf0e9e38c27bace1924b93dc60318f909c5b1e0460d8063175a1f4c13c90fe99a7209c41487d50fae38b247bcc3120c908ce2408483154615da018c2bb011e024c01a87dd1d364adc3d78f7507de0b8453c86190062281c502898912ae24844f789dd060e08cc23985750af217e42fa80e51cf508ce3ee823280631f743d780351d360b8404792b714f223dc0188cd2952335147b340318bea17e404987dd0f5e0b8430c83ef07623dd415d8587006202a42b28d7b129e24644f28d451ece0d0c80580cf15220c648c089e89ecf3bec75c4d7b8bea17e41a48af11cc63bec8e9885914b2217c44281391af60c1c1bc83471e2e2e421bcc40305360de278bc85910e2170c066856c9d73474c732cee7080535ee4fb86f71a8a374c54288410ebe1a32018c0930fba1ebc170861907de0ec435582bb011e4bfc04586df2546073c95d84730dc2125c95c857915e2427c018834901ca038477d91d301022964605889f10a200746bd8b0b044641046c48dd69af7474c4fb89c71a8a41045424a79802a19d453c86de99a723dc01a8e9b07de0b847ba87af256e1f740498cd3002a186404780931af626044f286f70aea11cc3fc903513d135ee3d787dd15e215d469984730ff21b647b386e10aea11cc2bb8ef11cc6295c99689fa99a73a6c17087af0fba4bfc56a86de91ef00d474d83ef05ba0b841d887af0fba208495b809313c627d41838349064e035c07388f708e6)) (q (ReplayFast.packedGroup 6 0x356a0c9c23f006200d40c9835506a60c741f886e90a8a2752374c54523a22744964858518063aec3fb87f5089e272c26c85550a31151681886e918b50c761a187dd10521eb41319037067a03bc4d64193847e0e6c01a87dd0062151418e83f110521dfc63b819311d228bc81b89d51c9626fc69cc0ef1f2d23a61f8903711d1064e73187dd07e220a43bf8175076a34e449b8a2f146e40dc4ea816319521d7c71881b1032534e673187dd10521dfc6e3903715e234e46fa89d09b8f28ac69cc65912822ae263bc9fb13ee1bdc3a490370559151611f839b006a1f7435580310a361eb441483b10a8a1ba474288e998ba398c76a81f99df62bc48e9865917da16143a987d31e7607e2374d2c920621fdc087913703ee023487b8c768bb708c482a410fa06208c47a7835d08b2043c6f982668a8b474c4fa891d12a627ec4fb8aad1be2351477d8f0d1806115479d805f0bf2234c2428574863b02140068c5b0022003c57288e91d7e093e17b8f6e847f00d4018839b0fba1fb41278db3047e176c526423f806a00c41cd87dd0fda093c6d98175063a1ba44ab8921140a282c4c489dd060e1f4c33286670a8a2c2c193820b01ca371c4218a7f0efe176c4e487030426369c605823f0a9217d42e3862a8a8b282c18387d30cce19944c4892112ae05d433f87dd07620f14414877f0bb627243818e2b118e369c11f85c70d7e15b48cb81570192056c2a28d389b4f1d3c17987c8847f08fc6d34e2b90be29fc07282c88dd30c7401a803107361f743f6824f1b6605d4374830713c6253c48c89e90bb6271484f8df585ee1c0c1d883b51052102c3bf81b11f991ba618e803500620e6c3ee87ed049e36cc6fa86e90bb6427a374c39b049e00d401887dd0fda36cc18e8df50d5632141058af11b8e42342ed88151c560c9c06b8c850066474c3748c2504ee3a5c92f4e2b9d9a273a6fac1750cfe00d43ee87ed07622abc1d983b51052253c48c898113d21dfc3e986650bb627143818f3f17ea3abc3a785491c621894778431d87360c744f74db38cd61f74006800f012e4ad43bf87091c550c76127867f073600d43ee87ed006227d44a989851f26276c79185db138e0c748334841818a034c2b78af51b650c7617b870306120c741dd831f04a215dc4208df51e5b224c0fa4f2380620e6c01a87dd0fda3e4c0ba89db13f6254c48e89f5049e3c8c77d83250416176c4e387030426371c3bf8fcc9b8f1f7430c85631b8d3c8e0ba89fb12a6247433587dd07620eec414877f0bb6271c3818bf51d5e49c43a3874f0e121a84718844f0d7d176e335870b0bb63ac4283813d15e93a5e1c181a3025206826e3c7dd006200d44148d5b1e452cb62fa8574849f0e6c01a87dd0fda00c474b8175049e25b451789fb141627a451b8ddd07660c1c37b8d45064a3cb477d820b04e22cb450c86e900921c344b2c36b20551ba69798a0a84e30ecc5a48fd4849f093c4ee8a07194227ba127c0310dd20d0c805824f069249b44f2865917da07ac5c289df00921c3413846e9806200d43ee87ed1d2e05d4355858720821dfc37489f7133225944f28a2b125e1e4c6e346e98dee19643a48bed0b0a3f1c7378e630dd21f24654854905420bbc605884b112a23740f98f0f03a61caa820c031006a1f743f68e970d56161c41483b123a641044fb896513ca28ac4978dc79df60c1c1938325184a1f4c0728277043219946e38382a0830ec40ba86591cc61ba4786cbed1e761bdc3a48f6b0ea6474c77d8f0d150a1e1c5a48a588dd31ba44fa4e979ee60034008800f1f2623d41838e969e1b1d247e38f0d0f9140ee4fd83b313d11e4e3c989e4a0731c0438189caa06b06cc4da4ff19df6469a7f0ca071dab419c4e84e85a0ce27526a5c00d1a9531763818e84965b39bc5968c5d08f24972236c7ad0efe029c2a98011001e23d496689050e92161465486f70f8e113c8e8854308d938ae33580a71d4a004490092c30aa21c2c75791d094c7298c5154d4b9d4a0044007920111ea263c4824ce993ea27f47ce89fa98632dd461888f71a9612f239ac7351c552abe4fa89e3076628124d5c6f725d122b64f88c0313ed152e76a89dc82e305fc1bc40318b0e00d4018854b135605c40018ce9155e1eac63c8fe10cda0aec3fe8b551cc62bc4375899513ea278c7298d7d060e11043e986610cc622b47f8834d069e273c97789b8915b398c3c5852109060b243e686b901ca085c4564ff1860e421c1e388f09fc319fc15d89a5127625c451889eb0dda1d542fa8a59176a4892770c34d069e275c97789c09af715e43588328976b17d437586610cc620fc07288810af21ab43124aaf806a00c42a589ab000605c4674867f0576024c6bd877f176a36643758ee10fbe209441c83ff19aa28bc23585cb12d639047298aae9dc33b8417d87ea9dc33e74710cad1245227d26ccca43134a24ec4b88a311a121bac88e85f500c618926bdcce918f24b7c3ea92091a9b2d544fa8a2f1daa278a674ca2d147e29bc3368b5496cb0c1c77041718a9600d44d580310b0e29248fc81710f5631e40ee8acb9ea22a964fa8a2b15b2278a0eed1f9249628e20b8d1f921ce21ec3e98e271cc62bc415d8a43134a28c44fe8aa502e21e0418781dd1595218685f85a6856f024c94485a50286218415b49ab806246f42a589ab158b) (ReplayFast.packedGroup 6 0x16643358a43146200c433e877f0f5a2e540ba88cb119f0d0c1a689d70e163f4a465c30712e224ec4d287d30ada1994333856b089e308c4eb87031b4e390435d81570192056c1be883f193641e235dc8571722210c71580e51d2919f64f587dd105220841d883e3082e10747f3857f0ad6113c61189d7009a0d347d38a971381166698287d28a0f141c2d48a8f08de142c82f8d850719145e3ef83f120b20034935403f87e234e2015c67d0a2e00d42cc8065007e48d4731802b0fd616bc6a7828480572bc43ef8031006a1fac17d85c522f62b4432f89951d4a0c3c1f88c2f105212043bf802b0d7519f601f80350b0e00c403285990a2e27f433e8a0c90c30d747e9883d0fb22182388c6f315ed19f65218a3f0cbe25c449d89a506360a143da87810dd6146c57b806316551666032803f006200d42cc867c8bb719dc4aa45358fbe20a41f88b170bb6405c3ec8535052d16663ef8839162a209482c83f10b321714752467d80ca00fc01a8839050a2c5439d4517807e1f7c032803507d212d641c882488d70d2477d86ed15be29644368af10fa6245c184898721110e0e0a1922e850335143b384551092215c4388997064e2a5c07280cc81ab19ac3ee87db157e07fc952403f80ca00d42c3803f158a0354674800325da0e0c904827195e226845058d7d13d10356032803f1072161c1388a6f1cc62bc406a89a1145e0bec50589e91bba11ac56f917d089e0a041d88efb1b6e0ab43c68c0b150e114c4cb8f8c855b018c7208fa91f190a060188035235e209441387d50fae1ed429c8cfd0b4a322428b8e7e81ab035453b4271850229bc7318a4b01ab3e744d189ea807f019441c8031006a1aac3ee8821104a1dfc1d880d507e605d401f86e10e021c0c13889371342290c50589e91afa27ea138c10f04e23e745064271821e00c41388fdf1f3a27ac4eb834706920c1c4e08c850092082c4b242719f3a27f2087c92b132a043a01fc4b515e239bc0878e63007e19fc7ce89fd141a27ac9128c2506920c1c332866700fe0bbc92f8efb1dde3a543e686291eea1d340728d530ad5043e51889f513c635f450240d580ca20e401a87dd10421dfc58a803124aa36cc006846d1a9501961d2810f006a0e6c0018271063600c42c387110dd6233c28d896f1cc62bc40328a0b131227bc32f87811a12018c3e9830f061a210c0028a7f11b2232c90b8bad232e09d42b586bf0b862e42032c10f04e20e6c38880350062000c46787df01aa0ab40328c2110520ec4742908d06ba31da156c271006a043c18d839b00061c4401888cf0a36161c4b780d513f61bac73180910fbe21ec51b867d24a6351450c82ad076223a435a820b15ca0d0c1a9900913aa2cb6024902a95cb35146d18fd491d3146c3ef877f10422cb41a183532012275402487f72312138a156c7df10522e8475f40d58b0e0c6c28d896f15e21bac731803500061f7c32f878118362a0473786e900c611cc1058b2b1a1a03548468c2111d220a44e382ad07620d4c83b874d1fe103563ef89f71be219f43a485851f8e07ac156844f0a863d3c57284bd075a044c06a4b2b8fa60c3c1868e43165531de10288e922412cae187830d107e001444d88dd175a09dc5954c21a11a1fdc6a7496f8dd624ac4b089f5145e25bc502865f0fa60c3c1868a8100c620fc002889b11ba2eb413b83731657419c11048cf8fbe1ed441483f12186416400692cd007a241468489030abe49ac1af85808e2300d40018031145a282438888cf0e021c0c5248a1713a64234474c20519cd233e28d8a3d13f225a44ce893300061f7c2c38b2b18ea308463b86e900ca353c41483b11df62a1442488cf10e239942fc88e90aee15d42a880e301be121406687f3885a15ba032d08d0b5e2a343f980650ad5353e29c8e090b4931de3bf882907622cb2610d08d06860d4c7c489d3201e3f4c3fb820518aa308418c4b2d965a3f5263ac4ef1d752cb60d58c7511d12cae51e8969133a24cc51a91290b0a300c187830d08aa20fc0028843119e237424292170aea1e1c2fc8c0a8e231f7c3da871101b9189e154829284e3043c313893712da26845178a0b13d2377451e86eb0dda2b7c1cd89fb060e0ecc7b883471f22337477d827100023c5a56fc4831659189e08780350b0e0e6c00183838c4e1bac5488933133a25a44fc8a0913ce344c18383490fa619943338c2500f609dc74a8efb070603946a781388c4f398c57889ad0c4e1e0432f806315ae268c4ee89db0fa60c3c186884311b2485c5d682771655268e3c08e6f0cbe2b5c0318a811a122bc4376821f154629642bb88930c4a1d246f58bec8c4f2bc4731899d13f228244f38c251a260c1c1a486ed161601fc3c382ef24be084c77d91290f9a189c4e98f751346285a4d6ce2114591ba617a874f0f9108fe7378af10f921f1c77e8ee68327087c7da410f806200d43ee810f105a30f44128b1507b20f8c7b98f93001e0034008830715be2412087c23f073600c40c98a0514161ba408748e98bf215dc0bc8630821f27bc4c48957140e1bdc32c8bed03d61f4c2c28753061e043c22a89c9012a171c2b680c5019644444d9419383261ba611f866b26320e6c01a8031157a158c37490f7011236ca374c66b046e07fc0f483ab0529154e102810e8a8b1f746258231063a41242a9431d8462)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28c456f86eb13fa27ac183893b134a018c15f908686f3000c1568a3115be1bac0ba89fd13d60c1c4b8893b134a19fc3c68d7b0eaa296406b80e10ae62ed44e086b7037a2a8c0d0842b1b490afe375806314622b7c4f589fd12e224ec4d283c5064618943aa42ad8cda28b45aa8a3e84770c1c66080631c5629fc10f83c501ca0cb20a3c7dd198e1e8c975410f8056025c3368067023600d42c3823b000648d40a38b55021d051e5188a0d13fa27ac1a48146847700ac03380350fba1e8c80d409780ce046c0158031006a025c3ef821b04760f7c414877f149247e4731800300c605c41568f5114922e5451c931b15623ed4239820b04c246fc6478934855b2bc44ca8a3114563a9432b81751ca6307c3b287d315ae173c18791b482e305c44fa423b806a00c4015809703bb1f7c033811b096a0f5c86183f11a85025e04b8067023647e45528f510236019c0ee41fd860e3304096875f249a2b0a0c9c78d032505c64fe8f1113ed051e57885951cc62b7c3768307076632148e98efb064e087c10e8a5901ca2c140b88dca812f019c0158031006a1f7466387a30ce6025c41083e3107104f60f1823a80cf00d4015811b00ce1ea45b184e719a6355c3ef8821027a1f643fb8a66827b139c3d48091115e4c6454690c080cf00ac08d8147055a019c40a91fe80cf00ac01a814702360ab43ef8825057e0de403387df082a04f42d685a90aca07f404443798fbe00c489f40678fb219ec39c873500ce1244546413d827a45ac5348742857f158c33c9124855b00d4018821b00061f7c41483d721860fc424a800d01ba0ab42358ea5001a4b3447988f724a64802156ccbb0fb21d144a58f4884371f7c66387a30ce60fc404b41478056046c722802b16c600ac01a841d0f462924018811b1cc6000c3bf87190ffa161c10d89dd13c6279c4ed8f7313ca2b7c3738fb50cae277c10586b308e6051c1da82bf042a27142018343165a402a0a3c035005609844f189e51a8a05d44c08af11cc62964605889d028e0d4c1564147938a088461881cf01123dfc0a342ad85ee32a4205875f03622a12130c5e31b8a253210dcaf1055a1bb41308307043626245048a0715be33040318fb5043e2a8c32b8d45156d086e57882ad04c20c1c3768349076632148e98efb06f228d46a2852b00fe086410d8af1047e13543af8d6e84c31bb44c289f913de27dc56f80631f6a098452f830b1f1911ae3369202855b0ab4516441d805600d408d841d16c600c41f98ec3082a436454c85ac883b00ac01a8b6687170ecc8e9437986922b7c578826116163dc410f86b116b215d2130c3b30776296460588a504c10ab64fa8a05155e38b41838349043e0c9210dcaf1133a28b450489f913ce344c51a83491df6351409c865b08aa10e4201847f1dcd04e6183832701ca211435d888502720de208dc02b006200d408d821b05030c6c3ef83e912724a04643421b805600d420e85e90faa1f5c40d821b09ce0e2c3a2421b883a0fb41ec83b1023600d4018802b00ca2e547b9800d0022003c75280dd248a475c10d82a7005a0b4c1a485f90bea15b4375856b1df636dc156878d14b211ac1408bb48bd3046c01580350bd21ea442945e9883a0fb41ec83b1023600d4018802b00ca2e547b9800d0022003c75280dd248a0a9c01682d323ae0d2410d85f51a5a3bec429877f0dd636dc156441d805619f43ea87d7083a10347be8a66883b19f408d8035235e00ac940803100ca2e547b98011001e3a9406e82a7005a475c169821b0bd21dfc20e867f0d820e3c05346c18dd63304031856d0ad60d2463886c11df60324191925a8d831bac0318e410bea17e492e82ad077618922f4c7d70faa32c4143901302e62a4c2f4467d823600d4412838f107110765ca8f111ff5046e0158031006a046c33e831b07d224e41ce8fe5190e2a3427081490b51046e01a802b023619b489886c0823700ac20e87a90efe00d401880651492046c1f6880901b9046e01a867d00620194412872b023620260318af11d4a3dcc0068011001e23d456f86ed05a6195c8fd8fb48e57037408dd1050292046c7cc8088883b00d4015841d0cfb1f5c1ce91c6883b00d40158829006a3eea032c7dd198e1e8c33983ed1042025c27392a9115e2022015c02b00ca00c401a841d12de1f7c1ef88290efe1ed460685390cfa29bc4c7872b0cfe00d41ef87df10521dfc52189a31b321bac105907716de275a4c7c98f04160cec1a08363052e159407949a395f2290a4c7c87b14921ad4537496f883a00d433e800300ca23a24b2d19903be090a474d23319d223a44658f9d13d228f41838f071a9923a64d68a2e883b1074395cf510e55233e38592ee9197389c5c4472b99aa28ba33ec38f0055107601a802b0fba01940188a31148610741ef82850efe1eb45ca835b206e34e419d85811922012c36286d10abe2af450d898f1471107603280350056290c518803113d60e3c4fe83070b3219ac33e85af0b86171c20e877f0f5a2e544678175060e25c449d89a50fa6199433386bb04ea1d3c39584c90b5204a41c0441d8cfa16bc032803500560e3c4f589fd060e166433587dd006220a441083b107c641d420b841d1fce44dc2bf88cb069a41bc4eb48cb93d60c1c5858a97041627046ad804d1f4d19f6032803500560e3c4f589fd060e) (q (ReplayFast.packedGroup 6 0x58c2b581a10932322a0a3c00d0022003c66a890481ab046c06a8147032e00ac30882b724662a5410142b7823603540a382b685cf448c2d283830b4d0b86015861107da052492a82bd9f061f5c2e985a6856f065c015861104060f6415e8825104e2e543eb85390b4a174c1c94197805618442c387dd259220844128b950e7641d41f682b6828f00ac30881971076065c01588a902361ed40158611028e20942ea88a90a720e1c85e4197832e00ac2ea811b0c224b24170800d1bb216a45548a8e832f00ac3088147104a17540cb90d915524252170c02b0c224b240a388250baa22a408d9255072a0c1488990ad002223d423689051806240a06ac02b105e20ac06a8203948628fc3c086eb0cbe25c449d89a5141a161c359848309021ad410189fd1ee22caa101ca43147e1e0432f86eb0d6a082c50686e90d6625c449d802b0c22161c1b881f913d61f7c1f48069235e303475f41f98cbe1ad424084830fa6265c45388d923c9035608d80d5005620ac4178a0d0c22161c15b81f90efe20543d68b95206e275c3818bf50e8e389c33591250ac6159404481ff021907e62c3802b0c220adc4fe87dd148625c4506906310522e541d882ad260a4b9c51c81f906860d4c4eb82030a690ab63ee802b0c2220a41d8831d05590ade4fe87dd148625c449d89a5141a27ac3f68349060e0ecc5ca87d302ea1994333834717863bec072813914fe21ac0668dd081ab046c06a802b1056290c30883e900d246bc3bf87ad172a052475a92e5071a448c13985070b52389c98284c90e510356015882b148620bc506811b0c2227ac06a877f102a1eb48d78b9525ca052415b82bf1c4e4b9c5fa86e91472424422a92e7260a389c4b8893b0b32245c31d83091b010afe01586110fba20ac2838f3d0b3616b215bc02b105620bc37082b71c4e4c1410192e2856f00ac308882b172a05248d792e50fba141c2cd87da829b0bdc1098e0f0811035608d802b10561f74308882907da2e54521814d25660adc33b80a501aa286c6018a38856f4acc015861121ee447c04642b58fa62d1c192414d823600ac41587dd0c2220a41f68b950a3620bc50689eb06920ec40a687d104060ab683389d684071c2c3868e2714722e1450d414d948625c449d89a50fa6166419383250cca199c38580e701ca296c4eb411b8056184408d814d0fbe0fbc412414d829a080c3f2802b0c22046c13f82bb02d20f84413877f055a24dc4b689a113f627a451e83070dd611043e98e5306f2198c43a823b04fa0f1c6e442ad99aa0532101c11b029a00ac30883eb104a1f9466a87e90e8e389c15682b503fe448c931414d8056184408d827f029a080c91980930e7631e213fc7dd0f5e2082101c02b0c2222a43d7883a829b046c015861107d64adc41288270faa1f5c3ef8147219e0914521802b0c224adc51f865f13d625c43bf82bb0c4642743758d090d66120c1018e27029a28e48548aa10f920ffc3a982a1008a0be445888e4840700ac308809315360fac776870f01160adc8dd84630405051e3eb802b0c2217541fb411b823600ac3088c7905c60fbc3ef808f012629f208dc11b005620ac417814702d348cc8658af119aa26844fd8d7d1415051e0a3880d0efe00ac415861107d646bc08d882f0c4605a494787db21d207fc60841699492398c0b489eb13d22f144f24169a1ce0536578887b134a290c51f8a0d14722a8498d8c0300c62b5c1a4875302d2011446f88e3132e3aa20a3c14707d600ac30888290fae20ac8d7814d04fe0ab47be82b923b61dea156c7d5021909fe01586110ee60ad48dd414d87d600ac308882b235e053415a91bb03fe022a0fec7d30cc2198c35d807d1899051e0a3802b1056425a0a6c3eb0056184441487d5011e024c870808b237609fc87d4147805620ac08d83eb0c2220a43eb87d5148628fc867909d0dd62a0410581470e1e0adc2d791230ad6113c1014147947e290c3c086eb0cbe389c173411b805620ac04780930c221f7495b87af1d3631e41708a790c32389c08d87e913d5046e87389fd060e1662087c1bd240d025e3ef861b1735019e3398cc704360fc42738cf7247a4b1201ac00d1a2e32ec006814d09d900c61b582688057046c0158031006a019c04b87a903ba24e4410810f07be20e2087c0350056046c0338097021e1ea401881dd104224e420b81470006139c0fe866d115e1d147c48f4883fb00ac08d8067012e00d4087814700621ea40ee89391042105c20d81fd159647e20fec035000600c43d481dd12720ec4273851b0e32161c51f89fd13d60c1c89389d703fa28e433688af0e8a083c225826883fb28c44f58a3f0dda1bac4fe830712e224ec4d28d4503261d544258a5911ba29442bc832d09021ac40fe41dd89ce1f543eb88af0e8a4c5c0098290828f00d4015811b00ce025c08784e70f5202443ee8cc70ce633dc96488af0e8a48f420b844b12b231ec36b410f8f52355c41c8826812f00ac0188097021e1f7c0a383df227e2ccc1ad8d391921051e01a803100560774087c02b0236019c04b810f057e00d4018866d028e000c15684150cda051c0018b54882b24ac4b0899513ea278c7528a91060e05d43e986610cc60de411d878d1c550de67298c6e857f00d4018866d028e000c156867f13d62e5483a8ee1057e1dfc6728378857f) (ReplayFast.packedGroup 6 0x161c01f8215065a1bac10187d1061a0f541a18353082a418c1f8877f173e0cea20acc5b010a2c821eace6306361c643f48e531cae168c8c986eb22ba2bc456b885710b62e4444e88ab10be0edc7fc42039cc600ac38c86230ffa161c1ea83530fa61fa42d186550cae1d1c10189991d6225f21eace6300561c6431187fd0b0e168c8c982039ca62bc41018378865b00ac30882f90436000c3ef80dd0fd21d1c3ad8a3504c319b4196421580561844415821d05f2086c00187df147e2e5483184150056418c3bf83f110561bac4b889a50fbe184435a86b307aa082c239821520a209844eb890d06ba2e2a20ac6550cae28e4249832c87ab00ac831877f07e205d43ef86230ffa161c56b86b511e2082c723432d9666158c2b28d1d0d450afe77e81cf0f8d00fe17c821b0fbe0c6c311891d12a626144fe89f91f261bac15f817520c61dfc638803f1df60cb43e88e5715ae29ac5428ee711c2436a01fc355007d0cb6375806318e23bec7c98175130a254c48e87fd1cae1f4c5c8866311de29fc7f580db007d0be63d58c78857f261448e87fd076220a43bf87ab1f2605d43758c711cae168c5c88a85113223bc47083d500fe0bbc17c90da8437331c1f7821a843b00ac30891bd050105a606a8169005620bc41580650c22000c2c381fd8e32188c3fe813903fa276c4f3894f1232260437587e91ca60de472b85a30e8e1d6c46a89e50cda080c3e8830f061a2b5c53f84d509021a842278438840723bc43a887f0fa619843318a7f1b3605fc6f481310c6907f60fe89ef1312255c4908a09060e1f4c72983791cae19843318a7f01ca15e409682c9065907f6101830703f9080e1a481fd0766394c6428bc3088e0dec1be81d7016205da0fec91d12a6261408d89f8827327ac51f8a0d134a24ec4b889fd0dd60ecc1a483071df63db4193821f043a039c07289870aea23c45a4820900c604e40e7c5011e8905a606a802b105e20ac0328611198e0f5c1d886730c4605a40e787e9213e1d1c3ad86bd13c9073e015862301aa20bc41580650c22331c1d883d702d219cc3d187dd039e27bc0fe8b530fd21d1c3ad86bd140d07f6183892112ae26243e983791616080c10580e50c323b4c50341cf8056184466383b10ce61e8c3ee86230692073c183830b061224744a989851ca6111c72b8203150a2e4442b80e701c2222453f886f036e0334204856f05ee113c22a89c7184627da0e7c3490056184466383d7076219cc3d187dd0c46080c1928a9701ce082c7018e6323a61fe430c8c810fe21b5c239848f0dc215d43868209029a271a0b4c6730f461f744f58a0d134a25c44fe8349060e0d1c7b68bc31df6082c07387f90dae11cc24785750e1a275c0a68b490a423aba032c02b0c2246f40329237248e2e54008800d01ba029c7b982d3054e00b408d41639dfa011208dce5303f903560e7802b0c22058c08d92c90a36035415f89fb147a05a454a89e9060e26844b689370fa60de47298e570cc2198c53f80e50af204b4196c6af20f20cb2138c4bb202905a60e7802b0c22058c08d92c901aa05a43ef8821185614cc29c80910056184485e8e050c9d05a63f28168823703540e78163023600ac15f81f513f6025c138869d19263f2a1c8c9ef0a962822173c02b0c222a5404b80a685c31f5c41241cf82c60b8408d802b0c220afc0fa82e714160f6441287d70722073a173c2bf02c6046c17081f5259200ac308819713d203547298a3d134225b449b81fd8dd60d2472b81fc839f00ac30882e6832f1f7c1f4882482c700ac41780d50236184431187fd0b0e065c15f8937134227ec5058d7d13d21f7c87381cf000628f43f585a31cae0de472985af150a23bc47084150122146c17c8045082e27540b192cb20cd105e015861110c110563da906303eb0044006800f1209073e015882f1416439c4fd8937134235f44f481cf20120d4c2a289d4839f27ec49b802b105e282c4d08d7d0fca1fa47298e270eb61d842d1837910ae219c44a866b0d5627a4015882f14162af42a993190ac62754482870305ee419c0e783b503ea379a1fbc9c906ae26ca1cac2ed10bd00fe7c989b1007e276a1c1c0cd0add0af61048c990f8d065e015882f01aa1f943088197057a0afc51e8a0b0dd60e541a18ddd06a631443ef83e900d227541058229235e1dfc7da90f7011a0e0c51b439580561bac4178a0b134225b449b851b0fca184431187fd0b0e168c7298e5717222a140fe88ef11c227a41f48069235e1dfc3f487471c4e315417c8a19008a058c3878a6085f32e0c17c888083fb168c42b81fd132e1f442408320870719bc3ed42f9830e183215ec1970f5a00ac30887dd10520ec4034851b012220bc06a811b0c460afc49b896d134227a45058ddd1df60be42d783050cd63f9c15e845714310c163f2841285f31eb401586110fba20a41d88efb0a360244311911309c603f40e7820301c2039415e85cd08a6357c2b642bd9b6e2a1444482bc857f335406a42bda3a6080c07380e11dce0ade0db8408840715e45a7832a832f00ac06a811b0c22161c0cb87b504060fb40a482bd1051080e1b8800d0022003c64380dd054e00b4482865f0dd61e043598e5303f1065e06a802b105e046c0a383ed02921f9430891af25ca1f74414877f19aa439c15f85070e121c2c2d786431432))) (q (ReplayFast.packedGroup 6 0xa5a07ac11306da0124067825b016e0b9c261848718b603d417e927685cf02dc230901481d7044c1b680490e1a08bc0758c5b09160cb2075c70d06da0124693811301d6022424482e682270db4024857d02261c3469383f3074a0e4c80a43f380920db4089870d045e316c80a81130e1a01241f983fc845f08bc17e826e8727035c075808920461224839856307250ff624583fb8aaa13021f9c11307ae1c341b680491a4e15f42308513007202fc05e83a516ea035c2d5839287af40542338c22843b28c451385b10bda0872089c113000615f406b83a5072740945188c39144d044e024836d02260f542be80d7074a0e4a1eac83d0e1e43e21c9cf5f1ea2020a19bcf5f0106370493c8a40866730ec2d88a26865b0124173c4c50986143480a42978486024c0478332850300e412dc0f5047707dc114826c842b0db402487d50fae0c6480a81f7047609bc17e8421023a085412d8c5b05021f8c0768039090e41ca140c04906da08ec1378421023a0bf43ea9015063207dc2078423042a096c62d87d7224a03d400a82e71a4a359212dc0d70fae1f540758039176641ca10ac36d009208ec137842119de15f408e82fd063207dc1c790150faa3f4c3eb87dd042a096c62d80eb050200e212dc48b11ee1b643bf853f052e3d7211dc36d063207dc1c79015074a1f547e987d70092096c1c9811d19de0cdc2be832d0fba08bc369907304760b841fe883308510cb61b6831903ee0cb21c9c36d063207dc0f583a307420e3c80a83a50faa3f4c02481c9037a1044212839307aa024c11682e30fc6000c30e882687ab112c3ea8243010a1f7c2aa83d5098214f45448f5f119642a21eac44f16ea14547d08a491a210e4e024836d202a07240de83a3074a1f547e983a1071e112c3ee87e1045e1b3c3698215010a2a2461885550a8213042f5844f22a220141e481708667125400a80f4865b0db41d0838f08960e8c1d287d50092047467783370afa1f8c121800305c62a249198c3b08250b9e1b682e107420e3c1d287d51fa6012417e8421001a0474677855501da15f42608c310fc6113c28a80031f4215ac61d923284770db402480390ee6332c210826e842b0db4024870d1a4e08ec10a89070faa1f5c2449073202908561d28a4706da01243868d270476241c2448675202a1f6c2308563098228a42ad85bb1a7e085211dc36d0e1a08ec51d804905c20e9480a8a4705ce08bc823855509161314260857d089e42ca173ca470e1a09bc17482fd0eb61bdc3e490470efe3f72170c0eb055b06f46654281891241ca130c66b0e121a8211dc205063108762b58c610c56113c7ac4215946630e476c862c8407177475d41fd92ba264472d41f98cda3b04353820703fe3e84284807280cb17ac0018065221d03563358fd2812f0d9c7e9406782f605e41934065874a01940018067133617ac00180970dd60ccc5204097827217ac19986130c1e188c0018587148224fc4ba89ed148a283c32f852f0d66025c1b886e903f101960338a4910f617ac0018065066617ac0018a41127e26a44f6852f0d6608cc83d40678bd6000c0338695148d019e033839b01a9077628e872481ab035438181390c1e184c35585eb1a42000c49f897513da370c5228a0f13fe411c1a483070fa60aec3338665064a0c9c11180e5171d04e60018837211904c633588ce81ab17ac001908d106e188c30786131a42025e00185eb127e25d44d489ed1b86291450789ff208e0d241838bfb0fa60aec77d832701ca039c33386651c56210c4438c0b036e1e1415e87c30271019e2f58003221e0e6c00185eb00ca000c2f580670bd6348432c800322b5019e6908a4480cb28ec61b8800807f2c9c51d402b8cda3ac2001c0d500561844033800301261ea410a81dd1041000e06a806723fe00ac3088169007e080c03280030b0e07f404b813082730afc5c886bb061629fa098c587005618440b48065000647fc01f820303fa04e438c8821104a2ee434e877f07620f5c7c9800d001e03747b982d3054e00b437583070fa619843318e5306f221d411d8a7f00f604c413e837e84072f9c17341398056184401f806523fe283483a8825012f1f5c1fd9014807f47fc032813907fe00ac30881690006161c0fe87df17ce025c01f8825001e037410187d1061a145c1a183d482730ffc015861102d2188c3fe8587200604e2032d1ff005618448de828100ca0e4c1ec82e1252905a63ee8c7e80cf03540b480670fd21fac3a385af081a1f64533406780ce00ac415882f141a085404886110f5212ec273834306aa270413089590fb232ec14b85a5019e190c31f812080cf00ac415882f0126085404886110f52077449c83f3141a019c51f83b11df6098451c86570439098610a802b0c22024c3d481dd09ce02443368b33115e159489190c0843b1bac015882b12e224ec4d28611042a12ec27387a90a36024451c89590fb232ec2d280a90b5e448c320856b053233d422e845508e646d42bc81870ae9019e10a87a9012600ac30882ad00cd085627387a90056184455d90f722c216b48ec8c2682d303540b4802b0c220be4415821d0436000c4178215141a27bc4c489571242282405386eb20c61dfc1bc806323de00ac83187df0c221f4c32b8a07241a098210ac02b0c2203540b482f91056087410d80030fbe) (q (ReplayFast.packedGroup 6 0x21423d83a5172a11fc385866b012e1b6a23fd1c50fd1002e300800f0022003401e82d3054e00b40428de515f620047a983b1030a1dfc167800b0db229647b9870b185a23ca23dd20101ba0044007800d1bc611f437882d3054e00b43c486211102018c401860b08460ec4005891288ef0044007800d006e02141b3826e88db0ca4195830b0612495a235c3df067110e638486d882ab18ac3168a590a9e2c14452815509a6162a213c00d001e0044169802d077e0f0c1e089130fc20374375865f1002182437486b500c6479c52c41438006411c3eb87d5076232c4143814300e61384549908a8287000c82383b100de050c5798f82884b1f7c41088230c2a3412211c0e515461ae435b878d1b21108628685130c9d10762e28a4688373db44fe830713d51066065856c882f289c1138c1e88273eb436d40978faa025a206c4cd0f2a1c921fecf7d0d4d0fee4c8800313510fce2fb85ed13da000c4f043d58c0218821c9ca470be2289a1b6cddb14150cb6506832d13d50cde29b81c2866742bc4f5432d948e424c59e42fd9b86348c8ba42e79e820b862b782ad9436116c51c42978b762832140cd231615098e1168fc0848f1d747d5424388ee11ec52e41af8b6e06ba117cac30f922e3415082470e41089e61d8a270b6228c210ec7fb073a177a10ac8110add07f6225927c8387067408941bd9096234c2bb857510aa000424240f58cd62c5c62583dd156903ae0398af5196900ee01d83a5038607f403980eb01ea01241b6870d045e15f410a80cf05c200341eb8ccb037a122c1fe88f703d61454210826f071e112c11387410439089e02480f50e1a0db41178215019e0b8400681bd03d60f5c1d287a5043b439c8544215874a070c0fe807301ea0db4024870d1a4e08bc01d857d043a308c1fe82150912089a10ec70d08ce11840468226842b0e940e181fd00e603d41b680490e1a349c117803b0afa03ac61183fd044e085410e82ac844f242404482271fb2000c3bf8b97208d087601d81c303fa01cc02480f50e1a130428885430afa308c47b867526061f5c4b9877f062e0e940fe80f506da01243868d2723320e3c1748fa11c4e1f2a0fec0f50e1a0e4a07ac3a501ea03141b680eb007615f400f804907aa332c0d18263037a07ac52481fd147e28e4518821d0cae000c34790930ad218b20fec04906da03d406283d5007615f40fe80031ebe17143f391f90eb6499a0fec04906da03d406283d5007629242be80eb003e332c0d181fd0485098e3708061048607f451385b116a107f661d862d0c6634fc2908b231aaa17b44f08a230bf2064c0fe4227921a23cc4b38c1e842b1184008848707f506f6075836d199610848cc40f5807615f41b6804901ea11cc0de83d50502000c7af856d0aea171484941bd807603d425784ab096211cc1b68049019e06f418b857d06da0124136820b05022924001926916364a720dec2051f121a945ce803c81eb06f407a8215019e089c3878332844f00ec10a857d0092098a10ac1bd01ea024c01d857d01d60db402483d519960cb414b8215044e104457641c381d60db406981c3199506f6075836d009206f438790f907ba3ecc7e941bd81d601241b681bd023a00ec2be8263865a098c14bc32d05d20a0452480031ebe49a42b7844f0ada13042e285431f5e1f32113c36d0092259413740f5807615f4075836d009203d4067800d07aa405417e8699065a0034089826f010e267c16d828111ee46bc474923d0e8103d6024836d01ea089c0018061052e021459d8d1a852f03ac024836d023a0bf4131c3172331089e01d857d05ce01241b6803b0afa03ac140820521f2466434c840f04c503d6024836d044e00ec2be811707aa4054140857d0226012400180611a3623dc8d590e908c2169428784c0807703ac1b6804902462d7406283a5007603d419b829700c2157a19bc0f5007603ac68081bd00920db43868131045e00445ad429785ce157a07ac0eb00920db409180cf052e34040de803b044e0e9406280f516ba00f4244844508860cdc17380eb1a0201241b68123019e2d7407a83a5052e00ec0de8227007a12242228443066e004434c80c521f20a0219bc0610b4a30d475b403b87e601241b680eb0246031407a833700c200ec17f80730aaa2fac263403b87e603ac024836d0246018406780f504de46640ef803b040a080487b848724de41cc03943f381ea0124386848b098a1554039839384020bfc8cc4337874a03ac024836d0246033c0628b5d05ce0a04199cc5525dd0a5e1d280eb00920db409180c516ba0a5c69d870f0e1a0cb60308280852f03ac68081bd00922d74089422783ee089c00741138c3a000c30f40f586da034c0e18cee81d70a5c06283a501d6414c5f580490226035c5f840eb852e031407580f500c20b9e3878280852f03ac07a80610e1e044c06b836d009233bc0d181c9074a090c2bc8c3908e6289c61d8d2d197a18ca030c00300c10a06121825b866615b2121ca31145630ec60f40f581d6044c1b6804901ea024407790f90486005c5bb424382260db407a81bd19de03ac0778049062e34f207ac0eb0226035c1b6804901ea33bc19683d50392096c62d8d3b090e14f4140801301da0e9469e824303d609bc2138419104e0cda12dc113065a03ac1b6804905fa466413781f7045a) (ReplayFast.packedGroup 6 0x3f942fb860b11b60a041a3814c88830034042800f0022316c00c80dd03ea109e3c1824f9006050e1d883bf12261f841a0401980164744008800f001a0b4c0168c5b010a1aac379824f208e00640538427122611041d883b907860f0446d834108a633ac46b84770bee182442588e50f723abc948814309fa07d460c804488ef114c1278fee88a7093c3c490468883093c5719046884f002c8e88019014e0d4c379824f208e085c1df832b1dc61f4490d8b3c80330ffc127904700164744008800f001a109c46d8d6d122600641d88ae2884f093c8238ae3001e004400683ff076210541279047084e20043cf800f0022003416982a70aee0c7c2204427801e0044006800b23a2093c82382d3054e00b43ff8427056606241b883ff0022003c00682d3005a0f4c46186090101109e12790470762003c008800d07fe0f3c20ac01912250e9e594879d0a521ae210cc00b23a2316c008800f010a00341a98219014d093e008800f001a093c47983a7172a1b74008800f001a093c479800313260e9c5ca85bb0ad61a243f743a7801647441d280a7074e1d1c7d2912b03e90e9e3558415074e3a94211c20312210e9e1d283a7014d105600591d1001a004400783a5014e3dcc4a3839b11b50e9e00591d118b6003c04287df0845093e008800f001a1054486839b001e00440068415121a0e9c48987df074a029c00591d106a6316c042824f0681108e1a0802907620d7c72588fe874f000c008800d001e236c20a890d001647444a38307014e1f4c41686550cbe2dac0fa876b074e3e8220ac00317a905563c6815486070d3410b8b0b078a0f1c1838acd22fe295a159c217069a1bcc35a87d106520c940c286610d72392419180e101ca261c53f8e611c6908661a1834d08d6244a0c1c70b0cd61b6a00dc2b30605002e00d9047001e004400680031326002c2dd890d0b623a9441585af03063cac48881f507363aec46d8775060e342c47941838036411c1228011001e003410c400b8036411c1228011001e003410c8011001a003c20a88db060e006c82380031326002c05383490306109c16982a7005a1f4c2b591f30b1a162432a842308622c2c26484f301ba076c32b865f025e23d40fa82990ed63e8220ac39b1a3d060e00d9047048a0044007800d0306086620a89128307003c008800d0036411c0018993084e002c05382d3054e0d242b6856b0306236c63483071616061c05587d3084610c406e85ff14bd060e00580a7069215b42138371080a100c0ad817d05ea006c8238003132615ac00580a70692109c008800f001a0b4c153802d0432060c5c8885710fe217c6a38cd1085e265a10cc01b208e000c2ff8992830715ac22984f30b1e351c056818311062c144218a59132e086419244278036411c00582450022003c0068427121a0e6c42e84158fbe105221cca8b0439109e00d90470016316c0428427243a2172213c00b014e006c82380030762321c1dd83bd084e0e66007800d20be0e640a744278036411c0018993001e0044006803d05a600b404287f901ba2b3442f800d001e004400d90470006264c16982a70fd617042df8fb68037002c0538011001e003462d80850872006a0acc601030215d421984d2803711dc0fa842700363a94005800f0022003440188050bd6248c3c487d701ba1f8457d815911ae12be94a8f8a89232a5c070830b0612261c2bc447799fe002c0538011001e003462d808508730ec41df8ae91225109e3fe800b014e316c008800f010a003421c891308ee0ec41dc88db06821f8406e87b90f12200430088d7084e050c0fa4477801e00340088439122600f40428b5719fe07d4498910c8873002c21c80dd1e52029a21cc00b014e0efc00d8ea508721c349008477092233fc0fa44918022003c00686e10ffa0c6c05383bf06920a9c01686731bca2bec46b848709723f9430588db1ad615cc7348f66890f1dc45eb44779e62029a21cc0a70ffa003c008800d007a021436c929f0efe1edc3eb8bdf1002236c2f58601073a458446b401b8016029c2fb8b970022003c0068c5b010a2cf4402891307620d043f0878901b9002e0058ea5074a1c4a005c00b0036411a211c7dd0caa003c008800d007a02143fc86db03ea1c2c32c88f285d3003c008800d007a021437086f70dd623d406e866b0fba1b6a01bcacd0dd62e0c23e88810c06108a00dc00f001a0044001899318b6021400d8f7305a600dc153802d074a0d9c5ca82e904da1b8421c80dd159a11dc3879201170611f4440860308ff108c23dc661242511de5ca800f001a004462988f28873003c0068011007a02143fc870b21cd0ba60078011001a00f404281eb040a23cc36e8bed01ba1fe40fa400b8022003c006871f08f6125c3fe8623001e0044006803d010a1f9400591ab0e1a1b643bf88010c161824008800f001a23cc169802d0dee471460f87c70f9213ec0228f8514d9002e23d82e9001610e46f180dc85d31c3c3fe800f0022003401e808503ea11dc17487b70f061b6481786eb01b910e623d800b01ba1c3c24b87fd0c460044007800d05a60a9c23b82e905fe1ee437587891cae1f3467287c9008a01cc3b188e102a62a12005c66d08f61c3c0078011001a00f4042800b189610e436d88d71ee61dfc3eb880114ca17ac94b88da88f7003c008800d007a)))) (q (q (ReplayFast.packedGroup 6 0x1ac4236447f959a15cc23f411f869228fc37580f7134a24ec2bb8b8322c615d406b801d0afa11cc1198c0513ae01247498e73023d12a63018ed68927289c2f68a3087270e4c27143239002469488b42f3a55e291a11aca31141a06cc4e040a797ce0fc405341738dde320a007c43b00063b043b6866d046a003c55e87e10aca158c04481ff046e40540b98f8703d20d7c39b8733235a18642848340801f003c3b58003164a333a15fc41d146508d659280030ed6003c21d90d283fb291c7d7880283773de405240d18c4217ec73684ec8067448c29e400f8e8e1dac7608153000610ec00780d10c46161c5788033148e0fec5208e571ca60de43758a8511de23840fe82090c1a061c2bc8881037507f62ba8b83090606ee35891f480672bc40198de5037627e451f899d1cda395c72981fc8377379457880330dd61e2457186211cde0afc3e387c903120b2c42f8c0b11be2e4444e804505e60c8c23e861b044105060a0808881a30344007876b147e10ec4fc8ec102a6395c7298933133a25a40018a411cda06ec3c781fd92f6358464e41bb926626744b480031482200440186091ac103463b5843b0e8e03443a3876b0006188c3f48a4712e226947d786eb0f8e200410486b9100639b41e6885f1dfa11f473a40d18fd227f2007c66d01a207f427387370376003c11a828b83fe07a20ddc1fd0e62139c06880170ede448c0018ec10eda1dac33681bb0c261e6c3eb861903be0a2c55f8b690daa11be25484ab0c950a2e384855d0c9e405441a41fd81a2004c3b79123087619b40fe828b0e8a112c23780910c1e431a237c017001e466c30c428b81a21e94249800e83fb0a2c95e40d18ede448c21d866d01a202242f184e9216217ac0fe87a715aa253423786d881a31dbc7608141224615942d380d120011c4e0e4857d0c95029600587a501490b563ef833b05aa17d20dac5750ad618b43158ac7036a147c44386fb919a121237ac0dd12d51b4e1a682b31fa21bd407387d1216e2d2466e8c0a87e706c4318439f87e6278a05ec3e9032e208c29f8c0d0f6a3f5c16f838d073e02f40a742a38f220a8a360d24314191a9694989c28d331d8c767467d8f521eac005466194561d245174653899a3f8a321c67305ba382c7e492bc803319cc27b87a302d2067c0898019129214ec5b64517a186145a320ca03077227ca061c0c3011103c6411819f104100e60788038810b02143fd463f9c9a20fa31ac52704f622ac45a80810c0e410a312c82d0fbe30f4647861f8aaa208a2fac7df16be1a742fa461d839215f4329461b8cc61f4c0ec86b6822b271c08a89d48c2328648cf8cfe8bf319cc7d1441388261b522fac615001517a600b8671219103b681a8a00802303b488d8011011116fe4318e368b370eac1d68af50b33177c48841f987361dac795800702e607e22cac3bf15f5162e06880888ad31ddc97a454b8c2a152a2aac53f0225154e00b84491f41152e30b800a8a8b005c00987730d8a1a8a29ec79b1c2506460098be31ed214f43db418f8322063c1a045378dc61e2c8e787c68a6b195c32e82228a6719fc6d589d90a461bec64142a79b6e168c153452b8e7e1d1428584ea8a3b082c602450f87ca3cda284c09101260fe2283c5b1145108be371875f045d14061f683eb001513b62fe8e5a89c7484451f44d58cd62da435185151f0d13063cf83cb100512ee33b82351a561b5a25cc5df0c923cac3fd85110ef112d63358709255a4a6a06ac70b01a912c637b8a2085c300ec1d283a31d820b82257cf6b125d0b862578b2505c112be3a389ab018a2c9450d8a391b5e07ac75944878f4a1e9c00544778dae437c3db408d8aca158c044408b8fc240fc81b408981120234045800a88a70d1c4ff4427807e3d6a20acce100150e666fe880b14b10ba627d8c82850320bc963424f86120c2c42184cf03010866540878103ae2ae20faca0f0006280a0a3c7f3107d050e1f783f1263e002a07ec70f25dd037640082cf1009029e0058615178102162898b4a807b1ef4205403587e2002a00ccd57104614fc41240119dd61a82006cd69088a1b6a005c00d001e004401e800b23a2006406e802d208e1f74174803511ea19ac60e904d0efe1c249008085121a03f40538bf51e7e1d1c75289110bbe1774234911481fb003c008800d0e3e021600c80dd002200b4823800d001e00f404287f9028d00d60169047001e00340088003132600f400c80dd010a1fe40fa80fd006a2e5207ec00b23a200b48238219074a029c17b8403001e0044006803d00320374042802d208e1fe43ee800318b60ec41a0839910b900d62dd8b80805b006406e800f0022003401e8c5b010a0a0401a8143049e2014016877f0e2617ac752860111ae10540fa80fd183a1f5c2574415801a0214007801118b6006406e842700690b4e2e687570fcd0a9e72b8a84806b029c1c78011001e003446d802d07620f2420a402d8022003400788db05022e5400c80dd0016474401e82d3054e00b44018b07100a1dfc2f586010c16235c01a8c1d0fc23dcc1a6830719ba110642f8378806b006406e8011001e1f6433980348503203c0068085001e004462d801901ba093c0078011001a006406e84410ce6021462d8143001647441a983ff0ffa00f4169802d0efe24c47b98afb1df61e3c46b84870972) (q (ReplayFast.packedGroup 6 0x215c4558843085e24f4396878704f5206e3f58a46862b1f848a383150679203e2dd8a248a73156c23384c6887b19b46e6876b214a1a8421e846708c6024c1078538901b222c0db45398e7e1d0c29c84ea8287050c81b480b8cd63ac210ac7831449062e10a868e81bf037c0c54809946a1e0451b47f78a5e29023f9ca3f0f02290a3f8c00319721fbe7d78a3e8fdb4a1c8998c5f14ca32e4523430193c628cc6e78a6485b31c345b8426b87be09ac158830105b2303a3e1c3c11b1d07d62f685f703e91ed62ff860318151e763868b1681f317b461c80f90c591e6e3af8a748ef317ac66347779e4a290a3b9c78d22a91d562dd89e08e6f03045e94735904620841f5854a8e672084607854a81e33c040788c0f00151cc69458fd68e57070421483a106010b3635b82cd0d6515ee2bd88048e5303846fc471f876243ac7a947058b06192a37cc30918891bbe3058e6a8dc70f6c1ee800a8d8730e451846af8a96209a356c6c3164518fe31f8195002518fe8228195002918763ea833c8c3720bc5be4607934e0cea2fec607170d17ee27b83df003117d60cd80f28bc71c14641438395ba27f21b1c7d10d5e0ca213fc7cd0932306a135c1c906c610a210cc3a5043217d424b800313e6188c2cd838313f627dc32c87490dee152c4f7882b123a26143ee85e3104220944ed877f07620d2465487c7155a29d427c87d306121ba477d8720843317d400189f3092e20ac311826b04fe27e42cd821884d7023c04989fb0bea125c00189f31056188c2fd89c70b3627dc3a486590bfa0ec440f83ef103a021c16b89db14ea08640f589f90e1a341c13589b08bfb000c4f98fed070727e410cc9fb0f0227dc3a486f7155a1f1c10c84f907062ae43e4804514e22b022fdc82b0b3627bc17b835313f627dc3a48ca90f0227e47b78fec8beb27ec2cd88ac8bc71f74968854b162a450441245b38fbe13ea2b2cb49057914b629682c310bd07c637c875f03e236ba2b1c5cf08310b4e2d182d31722399c3cc88028abb0f0c64e453d8f220f0440145378bfa249431640f58e1603d45e444fb9056029c5f3854b104913c644f822289db1bdc4f240b78cea19dc05b44e3905e1872248c4990ad50d162a88a30829b0d140a6447fa39246d2117c05d045d02f600180bc88f71f4485b446d8cae14da10cc6e3043110960cc9310881b1bdc7e34393800646ca1c1c65f08190cc60a292b083271b8c0c9414f8f460cc209fc0031aa1022609f8088828b051404440cf819e02220a5c14b011103060608088817702ec04440b98172022205fc0bf011102a60548088802b00540a740138026053a079c01301e507be0f789d686a3275c6328a1a852f0d44768425b93ae28340f7cb391435071e2dd89cc838b0a5c50141558b6245b208fc5b909f215aa007c1550ed6047c4e0800f144e28fc37589a512763b043a383d5148e2b340e289eb069e2fec07085eb0c0615e40f78a0d105e071c3bf878d104e0ec424841c7838e1bac3a387c70a863df432741ef938203844d289711276054c23686b1047d07163b58a3f001e289c76083d5148e1f7c0aa86eb134a25c449d81530e8e2b340e285770af217ac3018a95141a08fc3bf878d00d2296423f89fc838b1dac08f89c101b6037c0078a27147e2b3476081530e8e07141d88fdb07be0fa450689fd06aa1bac4d28971127608fc3c68a591d7211fc02e85b90c36375a0e2c76b023e270406d80df01ae003c5138a3f159a055431186eb134a25c449d874707aa291c0f787c70f92018c12d8a59107e198c53586b30ae6071212dc2bb05de152c54a8a0c838b212c47281c483df28fc5668623134a25c43bf878d198a109442585eb0a9620bc4728b83141a07140b9905b13ad071602284f109f616220aac76b023e27040078a27147e1bac4d2897112763b040a987471462124c0aa8839141a08d41aa8c090b660e4c5668c3917f6037c4f58ee70fbe305c3e441558ed6003c2498a31023e2704513839318722fec06b8b2313d5047e3b58a3f001e047c24981c502aa0ffc51889a512e224ec11381ee82ab07143b5811f001e124c5188a27147e1bac4d2897112763b040a987470e3228346308acd18721bb42408f911462289c6308481159a26944b8822702aa08fa0e2c76b023e003c2498a3101ee289c33f89eb038a2834113856b0b264c1c563845f04b630e46f6917d1bde231a0e2c76b023e003c0e241138126023c08982f8838b0d8c5188a27072630e43ef83df01ae0cf208fc76b001e289c51f8ec1023e0e0c0e2857d08f627ac1ea8a47095720bc271447b947e286c23e86eb134a25c449d847b006d071606b81c502de0da409043838ed612ac2be838289c72f9c2fa44ab9d8207143b5800f144e0f542bb8a470bd620bc7be864c8707220450d411f838a054c3a38a0d0c4603dc51f86eb134a25c433f8acd07aa291c08f89eb095615dc5c191630aea035c2be848109da275c97181730f1a3bf402284e311c2038c1c144ed8092294a1c1c8c910da117c1c144e38aee296442a88c91bda15bc2b685b908bd12ae4f587df159a1bac4d28971127617ac301823f0efe1e34662806914b20ec44fe847f0af2186c42a8001026a18fa23fc4810d5a1f4c186830f107d047e51f86eb159a26944b8893b069212a411f878d1816214408f847f0af2) (ReplayFast.packedGroup 6 0x27c029857d0092094c2b7844f04e249ec1ca870d12f61f3c3678e6f0f121d244d289a90b6626821cac05300aa01d403b807900a2081c4be857d009209c493d84c70ab61b3c75d89a484e31c3c29c8205201a1aa2129c6eb0dee267455e89988247081c4be807900ee01d402a805100a620f493d820102464442100c98d0dfa3a32091c20103ee15f40249205024601cc06b8f210ab611845f8420784a601d403b805300f2014402a820712f61bcc3c48e6e84af1f7c7e2425384e226941fd89a9072a262412989950b6a3802129c245105e094c1a68357130209ac4bc425380ea01dc029807900a20154103897b0de6027404c84f5134212ac12b82171301042604c809b0211081e029807900aa01dc0288075040e2a1c26a81eb04a62fb493d425384a6263438384d503d636f43a089a90fba1354335805300f2015403b805100ea081c5438343069a0d4c1ab8981131225e40ff8b23203e0f7c64790151e42002c26b84652566123422686c91d3a18944d2474184a62634383805300f2015403b805100ea081c54387831cdd1ce635084e58b7630ca129c4d50e7207ac384866b0e06094c3f08981069a1392129c09d01321b6c10582528e7313540f5805300f2015403b805100ea081c543809d013e122c38187cd0f0626a43ee809d013236f41298343069a0d4c105898113121b8c19d44f389e6265227ac09d013e1c0c27a44d580a6015403a807700f2014426a927b040e09c44d28bc5150d135613889a500a601e402a807700a201d41038a870cd61b2426a834309c91b2604e809f0dc213d63a587ce842319ac0754207813a02641038271134a1b2438182110fba1f844d48981069a13d412b820b0db211cc66b89910ce6405467284e107272c443f4421184e2269410386c90e0619cc04e8099042220844d4873908e6335c4c887db011a13d436b820b046e0e4c12b47398ce613d436a46cf813a027c741410981c20422364c2070ce626241a986c91332139604e809f0e0613940f58caf0d451b2613889a5013a027c37f8e8289eb1dfc73744e58e0636f221ecdcd09ca1dac35090a5087a4462272c39b09e909c6138839586a6464a1c9c34d1301081e103839306a609c61d28988840f2694029805500ea01dc03c8051040e49ec3ad82708727014c02a807500ee01e4028820724f61b84107c09d013e083a138c6e1013a027c3e7420f9cde1f3c3ad89a501360e9401e8988840f1b84384898d040e1f844c0834d041d081e384898d0dc2083c1ab820712f1083e339809d0132027c6de84a703d6113c65786a6840f083c1a18353069a26244c08c7b191e0af43628237047209c40058319040e0e3c80a829109b61d0215ec6730dbe40f419f42718ce61b1411b8239019e002c272873c841f1c244c686e108e6026404f84a4806700cc33691fc83f71bdc51d410d9e42030a019cc2b164a00cc0468a7b0d921f9415f8861208e43cc8c6403383f62c941c787e503ee0afc019820f04e100ce0fb8367074200cc7ab810d1d6600ec062803f0add09c68b78d2b208d07ee5928c2b071e07ec138885d0fca1f64336867b14760af48799158857b43bc3f887ec84e307ec520838f13b21f9415f8c2b0efe3c5410787b9133e09c415e86550cda19ec39c898b22b243bc4f642bd83f60e3c59287e5057e083c879839284e30b7c3ec808d18220a2c0f59278841f183c13841fb964a30ac36489d90fca0afc3398cf710ce1e9c0058175041e0af4019886103f607a436787da857b1dfc381893f12ea26a40468379057a1d6c51d854505150af63e482bd0729083e59288670f4e19cc1c7820f021a47f2433cb250ce62172430d18f0c26169a42ed0f30e79215633692f484d30d841344853823a04842be804c907700e40054821905e1f743d183e1904620841f0854a8e671f7c39945258e821cf413987d5182a0dea279c09b013e336221bc4310b1215d427984370a4a20ce22f8d730909206e5bf8a548e37002400545ef93da0d344ec447f8a9217bc31541af835e036c23f4533874a0afa297c2bf074a141a217cd470ad610bc2694507800a0afa216c70900c10afe15f881a84ff3e24121c66f019d001641b8a330736001450e82430cfe00fc86b842d23fe28a2121c9ff141e26a449f8975147607e48468a45145214cc283852f0cbe1c042d8842d0d66164c3e985f3061a0c3c13f82ef0485141e5148551135224fc4ba8f1b1ace1d343a78eaf0e361c74283842d0fa6163c228830d025d14ce8468a29089e10b62d8856a800b0e6c4ff8837146600142998a3b03f2141c75d8a451476125c49f897509de1dd4233826114821fdc375865f0d6615ac3e9842d061a0c3c6a94533873627fc0028a29141e28cc49f89750b6215ac22a856d027214cc3e8830f214221ac69f91e282ab17cc0aa4533800a28cc51485b10ada125c3e98a29146624fc69f8c611bda10dc2c441398cba3502002c39b13fe283c41b8a33135224fc4ba8587027247fc51d8a4521ae14cc0028d0a853b15243c2840c800b115437b87490cb21a34186830f0ada00142e388dd1d8e0a74374872d0f0a3c3a299c4550e921bdc32c868d03d6283c4d4893f12ea03146858307061a0c3c18c89ed107e0d0c1ae92a7106614cc8f8483385de3b941da878705a309dc1684269846209a240ec65910b6))) (q (q (ReplayFast.packedGroup 6 0x296472a8a8482470e9419983a50fd627aa07ac03b0e062712052c0a5069a0e944f580f506661faa07ac123014a0d342be81c901ea27840c1d0150ab6174c32540f5830602941a680f50c0227b20c1c0a5069a03d44f680f7092e0422091c0a5069a03d44f680f7092e17ac084c02b1cc618846f280dd0dde06f207ac0a5069a0e944f590150ab630ac27140a5814a405401d83a513ae119c3f487eb0e8e16bc2e281c704c2273c21681c90ab615f48e5864b261212f2052c03b074a275c4e8931d0fd1027e3808bcc813b20bc135409b840a001c3544099805615dc0728de5100a037418f8e7a80f314241fc82e50c8501de4fe8f4313e501d637086a1149101861478287028a04ec26f807280ab0e7c2ba405380e2112a028c75b145500ae029805500ea01dc03c8051013249ec37b805300aa01d403b807900a2026493d809d013e090c3e7877f0e8e1d243ad89a1134a02944ce802b135208744c48249041d00ae015820b00c2260407a809d01361f7408483b108122c2c4c483d913090426411882b041d0296029805500ea01dc03c8051013249ec121877f0056082c03086ab195a26a4652873f0faa19ec7df8823105a20ac09140998056018403c807700ea01540288053013202944bd86eb021226843368e6f0efe329439f410980ea01dc029807900a20154052897b0dd64c3401540a5840e25f433586bd01331d1c04c8989040e25f404e809f0f9e1c04375898d07ae267204cc02b041601844c080f5013232344c24099813210ec4d04099840e25f43a3809f010a267404bcc230a2a3e2a042c6eb153d00363ec800c805700ac03c807700ea01540288053010a080493d40858056263404b8099013e021438084a4810b081c4be847308fa060c4ce402b841e081c4be802b133a1c3404e807900ee01d402a8051013e014c084877f014a02440478243133208ec3358a870f6e1f2c3a3874b134a20ac0428260847704243bf8243133200ac4ce809d013e2d0411d42438dee39ba11dc673040e1af44be40a58212081c4be802b133a1c3404b823b134219cc3d380a48477042411d89890efe027404f840d13321f2c3a58831134908ee103897d0056267438682430016413c11d42438f5e08ee10e89a88213081c4be802b133a1c3404b809d00f201dc03a805500a2027c0298e1f0dae49ec33986f7150e1d243e7402b8212025c015421d80c2260407a83bf23a500ae4c4820712fa027404f86eb0246087401589a4843b1bac0308981013a027c12983b3077e26144d4882b0f9a1dfc39a41238dd626240308981013a027c12983b1077e26a43e6877f105217ac6994109812e027404d809f0212261437587cd0efe1e244d483fb07b2208c414882d105e17ac4d289950b6a18ba084c109134a081c4be809d013e1bac015c7cd0f9e1e043a3875b13422664387802a8213048c0848ae6824720b409189a882132aa40308981060e027404f86eb0f9e39bc3a3877f0f121e044d485251341025e03c807700ea01540288053021208744bd823b131a2614121898900c22604183820712fa1f4c32b89990e1e025a121c061130203d41c5423b80ea01dc029807900a20154131897a843b04244c2823b131a1f744d4806113020f2404d809d01ea10244c48805040e25f404c809f1ad615cc25286e10dfa087211dc061130204244c287dd13520f2407a921502122614103897d0e1a01844c087dd13520f245a6899519fe268412489a50476087604b89988247027404f824282130874107825313120424091897884a703d48e942438f121bac3e64089811201ca10ec07900ee01d402a805100a60b844d483fb0fba25ec1b08243043a26941ca825313190876415821c872b01e403b807500aa01440298395047649ea1cac7d5040e25f4387873886c31d1c04e809f0dd61f3a084c061130203d408442e180c226041df838f1311098e37891de821707241b0857d0e1e012467791eb0a7205bc0394061840e25f41ae810b00c2083e4ca8d590bda17dc1fd410b92f2081c4be80f50132026c1078999021620f2107c97901ea026404d8dff040e25f403c807700ea01540288053206225ec07a86e5041d094e378921e8487265404d809f1e7103d607a89950136027c31882430bda0fea121c0f509e508ee37b86ce81eb03d44c0834f069225e44c48123840e25f401d812313522634380809d013e08ec4cc8831134a1f3c3a589a11042487a11dc09d013e1b3c3e789a50e9209244d04123840e25f401d898d0e0201e403b807500aa014402981230f061e244d0899d04920b8433989a50d7a1b3c93d4123840e25f401d898d0e0239ba07ac09d013e08ec4bc83551312048c07a87cc8247081c4be877f048626a407a8122848720bc1ef82630d5d08ee1a1806082471dfc103897d0132027c3c187891342267411887e10ce61b7c58b84730e1a12944c640f5840e25f437b86eb133203d44ce4061840e25f404e807900ee01d402a8051013e014c12187d90fae048c129857d04e249ec11d86e10e1a25ec03086cf0f9e26444d2874907aa268427d89a88477012411d80cf087e111426142718e1e3f4a129c20712fa08044cc82711fa5090e103897d0246094c100899904e217a41218fd284e3081c4be86e10e16487a129c20712fa048c062809d00f201dc03a805500a2) (ReplayFast.packedGroup 6 0x49676e8f5281df06fc0778124863f033418f88708ae3008c00f8570826f02b40ab8136918f0bd431d48c38b622fca13ac7d30e4a1c9c18684cf099609d419548c188ba397245ac5fd01ba09aa3acc2290eb122c61138bf2915f092447248ad808a017c47248a983d6096a453c83d00511b5e00186730f461b5c36a848b091214ac09ec2db0279077e0ef823c88270fa469b41238246104c69c85829133023c1f6905e8dff059c31f462f857e2242278c36109e10f8e8a58440821f0f8c0874599959218ba20bcc730f762e12157c36504df3c8419f426d84da0abc1374005944200145018215874a06ba002c9cd14421bfc17b8353000a287c20b821514520eac1cd90670b3227cc1d9874713c21f7c5594215939a0d4c17b8214882f28840d7ccb9144d00165108623082e27345108005144a188c1a982f707fe06bc283821588060ee43f841af939a0d4c17b8927035e1d1c3ae875f1d760e6c833840b155227cc1da83b70362053c1c1820714461d0475741af939a0d4c17b86ff124e359c5fa82150fba1f7c51189e10cae2ea40d74215939a1bfc1a982f715650016311835305ee0ffc37f87190e923e748958bf5144e288c3bf8215000a1f747b7882291171e3c13548838efe3c12433c2031e552186131889d0441096e12d89c08f5321843d480348a8300d440a88170a81218678a83f890bf1d24503485d9bc200aa321c1b10356190a42dc6770fb521660fb8f4e90af19cc3d2874490972294135403587de00d2424c2e10ea9211e6308a30908b19b485286a6908728ac60489ba907f310c4f248318b6a102a071c0e3057d207628a90148fe30e6c4f947ed8cde19c4067427f86ba1c3c13f82708f971dfc89c831d8fc20c723dcc00b07ce417a3dbc78d249d1d6614791f68eaf1d643ab8200844b089444e82628f6b06c40d590fd040111ee3e8834d056611ec66e8262835f085c48b87d30f6a0c24240844106060eec728884f035e00723dad2130af1144e170826287fb288c5c18a1086971f5428983fc86570afc10041af81c20d2c19540999cc60262015c02b035d1e660158d488ee700ac731881c8eab398c01587b48e83398c015877281a3398c01580d08ca700ac73186528a5b00ac731852c8e73398c01588c085a7398c01582d28c6b398c0158634845f00ac117424f8056398c12742478056091a153c02b054d0e660158e6307310ace731802b056500de0158e63006d1c860158e63120105660158e6302b106f6731802b03791b4e731802b1d8d1b3e0158720846700ac11946bb9cc600ac35d46c99cc63ae2357ce63005623c20a6c02b1cc60532328c02b1cc62f2a11fce63047d0de60158378823700ac731811a8c87398c0158f748c5f00ac84346259cc600ac92e45f59cc6354a2f4c02b150516d6731802b1dcd14e673190a08a6700ac47645258056398c7c844fb9cc600ac73344f58056398c8e644f38056398c83c412f9cc600ac09744e39cc63b4a26ace6300561e62263c02b1af908360158e630419130e0158fce825b398c015812c897b00ac7318da08303398c0158180894b398c4cb40959cc600ac04a44939cc624b223dce6308f511860158e631d511136015890e888300ac4c3442d80563a821fdc02b1b110f667318dd2879f398c0158dfc872b00ac7318d608717398c4bf43839cc638c21b0ce63108d0c7e73188448607398c41f42e19cc6210a15fce6314fd09ae731802b14b1098e731802b1815094e0158e6310bd0926731802b1095090e731802b10b10206731802b010108ee0158848843b00ac42d405f8056017a107c02b10ad081e0158a84840300ac5c841f58056260a0ddc02b14bd06d64e98e9f13a1051e0fa8a04825332844ee41238afa4c02090c33f0bea0cea07ac02b1cc611f43694077a10a2902032c70d0ce606ea019c3a501ea00cc01d80f7092e019400183ff00ee0e3c09140a5844e1faa03bc371044e01dc3f584930056398c1138a2713ae24ec0908a3080cb00ac73180030076125c2be838f202a156c03b865109c60c1c2f585af0fa61fac51389d712760c0c2c6856b026a10da019c065006603d405284970a660e9409481b505f6051c6bf802b1cc63ba464f87d31bca2bc4333865f1096302c46982011085051e17d8de5040e051c51842078bee2c0c18f8576828f00ac731830b0612327c07b8af10b9e33fc1e7831f10be29642bc886b019a051a0dac1b5060e0e3c3f589fc8253125c80a838f09c204a43f581b5060e27f2094c5af22f60c1c1e48c3f06fa17ac09485a88403039474341b5836a1fac51841b58056398c7748f1d1b62217c46387d3122a2bc42b585f708623bf404c845e8307234c242412393e60e0c4fa4065806603d469f83a500c9048670a86ed060606d2032c2bf187e0e3c03b403381ea02940e4857d00660e941b4838f00c9042600b8fa080cb042403280d7024203145788de5024627cc7a089fc8247398c0158c9f060e30fc77484411d1504265148f43148d01966b58f5313e500ce2be81c9030603d42f5803300ca09245238c3f071e27f2019c5eb01ea00cc61f88010efe40541c787e9190234842168ce4806700cc23a40f5874a27ac3f583a513d61d5409185af074a27ac07a803b138a000c4f685cf0b9a398c015891901ee125c08486090c1617ac38985431ac6)) (q (ReplayFast.packedGroup 6 0x331c1e340258cfe0854501849b04fe149441a8a27000a188c25a802513e601fc1dd82ef059e0b2c4f087cd205e1f240348efd144a22243d1856b1446018c35c849108be3334022427f830a2402012c0250a4a289c24d8215106a12d43fe8a0304fe188c49388890b9a159412986af11ea221c5fd85cf0b6a235a012c525144e2dfc2928a270936085441a84b5140609fc2b5844f16f6289433680050762331c51187fd0d4e07ac10281ff139a3ccc17b8251042e278447a87df004a0b22108c6e10dd61c0451182111421149610a849b10561494514427f842a09fc513882b14520224320449b87fa289c10183fd144e085450183b1000a188c493853f1452209c2cd8911104a1dfc51084b10e8e1f743ef87c9027e159451189e105de1ad435983bd093514fe1fe8a27042a14961cd864087fb0ff43f5449b8d5e08ca1fec21511d2280a169ce4f05a5029e3ef80a7104900b63c48de508fa29ac35c866310c100161fe853f1452152c002802d093620ac51384b513e6149426189348a4b0f1c51344c3851a19b465844b5842a280c482890d1399126e6078a28887317ac72343fd8a7e28a42a580050bd610e45088b8314460ff45108cb9144e20ac7f643fd842a280c2f5802d0a7e28a42a589e1087228441a4870105762fec2ba857707fa11cc23c80e701ca1f7433592d904c61b7c4e6886f0416301424d88fe8873085450189e1069214fc51486170a96001401685eb124e10e451384c313e632e451085250fb21f5c5fd8735136e18e42ba84730ece12d44e68a23219a4a3451245258a7e278421c8a27124e08545018349145200b426189f30bd62fec2ba89b708e6149439a86390ece27340bd8cb916f628845998a248ecf15f410a8a030ece0124510870f098914965138927042a280c29f8a290fba046c5114439842a280c29f8a290a9600142f589271056166c7f68a210962288c32b857515ae12041198525150227cc21c8a248a7f14fc5138215140617ac59b87f08f570d241a989e1206e273229fc215140617ac4938805081b379472b82879ca613ea05ec6ff071900162f583b111c2242440b83ef07d627844f98005139a0a1c05e8a20850f0854501859b120a289a05ec9f3060e32e451388671a162892002c215140609144868a270b360012044c27f0736289a016c53f01120b940cf802d1c5d02263bf85eb198628a42a588190f5e1eac5118a250112335451340898dd6197c10a8a03124e166c510808913e602f44f0907b04661aca044c74919522734375865f124e409c4f086b3081a147c240852480c30a3414380610016136c78f808881e31f7c07849098a96384451448e1900a28a234ec5a311ed085648488e1042a28a434e88050c16085451488e10d3a2c1c493894c8d3b249c1e68de512990f86304894c85031f7441782810d3a0f843d6800a842b238410a83c799aa289210ac21514420f1c48448e1874a289a35ec6ef129909fe49a88e113c20d24501834f136e0d344e68343040a233413f8a230bd3308c40e86bc84ff09fc47089e1069e26dc1a48a030066284472b89f31ca61c041a68925124e361c51483c7144a2dec8a5874b0f02173c2f487c891c324b465c8a2112920d5c4e68cd511c228942279194929326dc49683ff0636249c4a482450fd60d642e685cf1172253e7298206929324b4492827f13e6249c4a4494d9cda094c1bc4949813a28a44a3ce6d12730de46f286ef04a524b63f2827f0686280c1a98355139a26dc496893599722882496c205107a0e5c4668c2884ff0d0c4968cb9144208141c78319140603141a4835513c226dc13f88cd14223f4c385856f1446113c68491a1144924b64e68353071e280a492cf51143d03f610288cd01f9248e2a58838922b2e3418483248b672e3411140bd90561f7c2d98735017a20943d7854a8707287c4938e390705244e02c81b6912f1f343e482a509fa081a342c4550d0a12943e947678dee244c3ad8f19048a249c2b2863b11d21d9a31dc3490dee087425e88970c76240a489c5cf183d24160018927098e278400187fd19aa1fa465c8a250e8e2414102866d121f1a9c739883c921b05ec3f543c78006249c3fe88210956241c4f08307121a23b489383c714ae0acc3c5847a921b0d9c8ca820517f924261c789f2920f29040018a22920b28840018a3a9207039c1938901831215da47fc56f0d7e033247bcde504a6395c10048f5810241b213ac7d3061e09d2479cb4911e31e1c13546319fda152a1c1c3830c61187e3ef861f16bd0fde5828136853f0a7c1fb48ed939a000c4ec48e98fd222260bd89cd124e1f943a3874b0eb622244078a2120fa19b410286a7089e238408d89e091c339c441e48898eb628843a3817b139a202e385880a8f7b1ef43a082e991da100a0bdc35305ee100c1a982f722ca1c0c1748ad30b8a23a47198eaf040e2224205817b036e23c447084930a420b2c467804491e30d4c17b870322ca23a4205817b05d22b4c7198207111217140db82011d5e15d42bb851f01fe094c1658c0491d31c0c1a982e905ee2b4c47488ed82f6102a174c76105d123a61678b4904a6394c10048db9112235e0db840a919f0d5c6cf48cd8fda0c62465c4cb0b721622464c6e517463cec561487185c223622edc6770cea033c2ed469985ea1a620dfc0ab064d) (ReplayFast.packedGroup 6 0x13d627b8923198d12d63ef8eda89370d544e1446d8ad615b406586d28767283c6d68802870704bc2c8432b80060012161c1e10c4d03b6315862d0aa203b2160c5b1140909be07283d8844f315c50a421583c602f2108c4450d9602fc1a041bf899e132c195413f8f0e493a058c90304d5028e33d8ba48113094c04485cb1c1a0802044c4f51c0e1722012c0af037d001610a87f104de280c0448215000a287c1378a03124e0e6c4f98ebb09de089c09f8a21073627cc0128a290146001450f826f140606bc4db81b306aa02c20d7c6710cd61f543f68f2106be229a058c005143e28a409f8a21073627cc05180250ce202a43368a250cd6288c75d84ef07560eb41378a03124e102c20282c104220bd424d8c1b0d8e12d42164025827e28841cd89f31d761dd42778a29000a287c1378a03124e00944db8355036602c44f084050fbe0ec40d789cd040a3ac41ae84590ea10096514813f14420e6c4f980a31d7613bc0028a1f04de280c4938025044f27841a480b1860e0ecc634837b06fa1014201829b01621ed2012c7df004a0d7c8928863017e033c45340a39d761dd41378a030cde119435386a103d6081418986e1139a0d4c17b8ecd20ce09444f083b10416028a0d7c26f140600146b88a1e82ef1c0c12c413f835e001450f826f140604fc4db81b306aa28a4493839b1d76102c20289f309de0b041d883b7076627843ef802514461b9432b8d7105ea27341ae833d0676035c10581050d6e0e0c065842c827f001450f813f1712289c3f8813f000a287c37b826f140628a4493817713c20094511865718922b0c23687b708ba11540f59111018a089c1a9856d02721f4c2e386cf061e0bd418187cf04d618a413f8406844f249c0028a1f04de280c09f86f702ee2784514802514462b0c0f59111018a312422a845d0f6e11b432b835f044e0c34187856d09620c0c2e3820104d60bd41744227945200944ad8a2282ef0d2418383b318d21014201837d06f624540d880b1053605dc3a987b4827f28a4002813f0dca1a1c3408a23004a27843e9856b060e1fc4113413f94521d1c002826f14060b0c32a87d10cae196409f8edf1446289411380250736278439f89f304e63fda25ac005143e09bc50181b10b8e102c3e28632858712d40028a1f04de280c07b8a29124e35143e982c313c2245c184851707761d7c26881b11de2171c35f863308aa0c0c24945179a8a10145d181b109a3083c369886f11fd0b0e1af802514461f7c0028a1f1a8a09bc501892715ae134416183b1067a0cec06b820b0aee220c83d42c388062e8c77d820104a63b94161907a89a306ac13f8404896b001450f826f140603dc5148927068624941a48a2713c200945118657096a15ac2b687d308aa02bc1cd89f3027212c48be8ad7060621ac13580cd076a06c431987c5080d12d6514826f14060d244f080251446195c0028925144e0d0c50f89270b8e0e6c4f982470963062c09c84550a71126e32f86eb0f0202142a7854915d61c9c60d8a81086613440eb887088d71f4c21cc3630af10ff648f837a878f0b2c39c426f874a0852125c0ab0605029606b88c4811300146ae8a1e8027059c009404f83322262012c005014a00941d28a02804b022402780250fba10e2044c005143e09bc1af89b7036608c44e68089049509be02787dd004a17ac5ff833c809f022401283b1006a207c29d8b6d009e26dc1af820304620f1a101c7dd040609ba044c7dd004a00141a18089139a08c41fe8a0306aa1eac4db8035103e14ec1018b6d055d0ff61ef882d08d6067430f4089800a0d4c1ab8a03136e0f7c4168c8f0c3d00960448231139a1f7410a8c3d1406009467c8828842b0014052c0a5144d02260448257140502263ee808906860d4c1aa87ab1ffe145c4e689b70f5a080c157886310b502263ee802510520224101c7dd0cea416424686de81131f7401288290762013c4db835f067e035c7908bb316d9013e0028f09143d00960028a1f0fba1eb43d78035001640dc69c89cd1ae226da002c3fd144e31d41fe8a2709362884027852507fa289c10a8a03093612c40128353139a0d544db8203069227840278747144200143468b8503d62844806857d0fea14443244025809e1d1c10a8a03093612c451083fd004a188c4938efb096a2734044853f0d1a07ac79d8533177a15b229fc49b009e28841fe8a270a4b19647bd8a24896b0854501802520cd117e3468b851e7622b2044c2151406126c258804f0e8e15940128efb1442249c122835d06d627844db8a970c761f4479d879a809f0854501849b096228841fe8a27004a249c22f8343009e1954101818b0112244422a89f314522c1c736855d02721f4c131830f05c1117e22f83fd0406289a22fc2151406009477d83fd144e249c4888a29160e117a027c2151406126c51083fd144e0094311808913e6080c488804f145228445838e6d0aba116c12991790ad5013e10a8a0306a627341aa89b7240a01241a489e1011227cc1a183fd144e00944888a2919fe2f7c512877f0f122a24511804f05b1126e1fe8a27042a280c24d834306920d4c1aa89e1139a26dc41e8205119a210224dc3fd144e166c5148025042a280c4938b071df6117e2ae86c8878f419c4e640258a4a289c49a849b042a149441a8a270762001401286eb1446))))) (q (q (q (ReplayFast.packedGroup 6 0x80c19a901901760c5c14940c1902a03041f883ef07be004c3a387df0656389c55e8fe70386202c222847304363d0c6b48a0d1382275c50d86e103de38fc6314239824202fc19f421b888a1b2c88192be83872af436f820b04620cbc7ab81eb1e860a120d0c6770cea0d7c79090170b3901a60018069018319ac71340698006086c11b82390e8e0cac7138abd0182152c409883900d2151459180bf03864acc14985311d224052060c21b046e389c55e820b206e1d1c3ef88290f5a1b14368899f257e1a8c69c843f03d6012c01c80c11646068441c86450c8e1314155c533050b0d444e0421b8fbe0cac10d853f0fb5086e3ef833b06be0d0406b8fc3206e1d1c0a889d70aee17ac4148579203a11cc71380390db62af438182930e1222a20a8cf430655000e3ef86730f46000c11c83ef02a2382a001c747029e1e8c0018053096a0e6c03440538ce61e8c39f814f0fbe0cac2a780690fb611241428035043613ac0299142850b053c26d8eba80d320e414283371645000e3a386730f461cfc0a782810006418c2a584f5001601a491682ab1e910dde3ad8fe0838b1f740e284f485371f74318882481c7224444a82530eaa15dc56380e280071e8c3ee882b1e02000c27b40f38a3e1214469887d01e603a213cc74f0e9a06c4321820711e106fe3808b2f035615441f9832b1af21ff463084790ca2189439082cf1731033624280cd10e6234a0d2c7d10e5a0ddc2c7417d876e04cc1bf837d0806101414d8279061e06940be81bf0b21169632f879515b5029e0538be70a95168638786a888f716c4056c6670cca15b42b588cb0b1a02b413844379bda10da073c0e708f5167633585da8b331f8433b82370c0d13f63e484fd0f9915ee305857a849f0c1c12745258cda149202bc05900ad0b561ad82d48b0f402493243218fa20c822a9c5f70de9037e0d380de8a9f1f742fd454980e23aea030c0a300c106be33781ae80db01b494240158b0e00522a2c5870bc114fe2c3886289d7161c27540058b560012295c5a70009052e0a580048283050400245158b4200120a4c149000913a62ce800489bb137400244e78bb20012270c613000913663078004895b175c00244438baa001221ec5d3000910962738004883f136400243db89d20012117c4e1000902360468004810f1f44043405780ae08ba1c6c503095900860108896811f023c39541918cee06421c4c5871161037e30180de85cb0b943d442bd8fc20af2198c707119d0b761ab8b6085b71f7436b42d98e0e365215cc7d90aa50a2e33b85448047008c369427380421b3a138c0230be909b61ed8d2882871c340a142158cda10f20f3c35d04e100363eb800c83cb0d6c6fd41e386ba3f4a0e3c6711ff907163398f78833f19cc95e40fd86d603f20cac76f10a903c641580f0831b19c4145406b809201aa0bdc5a5000905a62d4800480d71c34035413b8b5a0012035c23105b209b40358caa82471bac35a40f39bd2163200cc7dd003102f651f89eb15b228e205cc7d3010f196c32e86ba8007000c3398169033e152c04382dd0ff24af4221852a809f2b342cc401381e60fa43ef80030026023c027834120ae0b6c11c838d0e6e059c00a404f8026000c1f480bd05be2fe4034401380060fa4009804f042a31443ef818d03ce1f6c13980f306be25dc034877f1c4e1fa4989404f8dfe417a009c1950fbe0fa41a080f300261f6c0f2905f047a19d436680b921de145a009c7df07d20d04001804f047a078c00984250719013e3ef83e9067a03cc00188c520be03040b38015009e01a40cb877f083e389c62e87e925c503ce1f487df02460d0407981e305b60e2482f40f38fbe0fa4091833d038e0ae43bd851501e604ec1898b6881e7000c1f487df071a10940098167002a0304091833d01e61f6c0e2835d02f507163ef81c700060fa4009838d02ce0054060833102460cf41a08fb3083e2c640e2873086631a4c3ed41c78246071c198813b8fbe0fa419e83410d8a08e409d433182460fa43ef81c70ea20e3419e834101e6000c2128013047a024c19841c787d21f7c091833d06ba071a299c0030fd6335440741c787d20e343ef8123067a0d040798003038a071c21283319fae107c0bd41c787d21f7c091833d0cd60c4c35141c587d21f7c00180910126004c11e87ad0cd64ab403441958fbe31f2091c3e9000602f43ef800307d2048c0ca82df096a0b6c64b80f3204e000c0bdc7eb038e05ec0e242938cde10fc3534195a0be0a4c036863e831b420c009412380061f7c2df40f387d21f7c09183410416290c079905b0472275c51f86f3150103ce3ef83e902460cf4079813b896a107c28b412381ae03cc5fb806881e7048c1f480f302760634793905e831b000c37f413b8efe0fa43ef83410416267c3d689a3147d03ce09183e90fbe000c00981e301e60d02009c013071903ce00183e9042a3144091835f01e5048e3ef80030122023c09181950b7e1ee2091c3e90fbe0d04091806917ca06645b941238fbe0fa41a0820b14861dfc0918331045223144eb8711147d048e3ef83e9067a0d0404880170cde013c44c873b0276063460686d10d8a312c29986a11efa0ae420f807310721444091864a8a671f7c3378eea8a4b005c892843f0d4e0814799831318a1018639f80610e79145e41189231051) (q (ReplayFast.packedGroup 6 0x2c14683e5196103b620c8abb01d91516336876b00da110c1558419845e3f92093c39b024e29145058a1913f6451440184190a8a1f2c7424545960e282c3808805126e37744f48d6b060e3c7426bcefb0ae639a43644419941624dc51b83ef88b62c1c29e87010aba1afc2b7808104d6094c12388ab038736bc5c28e8903631f4471483d8824f070c50e839b0a8a1c044ff8a0f127e3c4c35581270dd238640d8831b063a08a44ec82f71d5e151c833827f076a098c135889d040e35d424e86be863b19ac38581e2836327fc507893f05fa27b41a483070df2240c77d8d7f0d75049e3558701141e188c3bf8b490f0e06c418d831d014a08a44ec82f720ce0ec413f8263113a35d402089c30fc20d7c75d8315067a17743ba85571e42135c093436d8c0605e42bb41b193fe283c49f82fd07de27b407b8349060e1be477d8c8d120631a46bf814d03610b7e2de841883870e6c0e187010c21070e1cd85450f0618441f984711c320db484d866b0f0637944f7892119fe0ec42389037157a27240468da7002e08dc0c680a5072a0b7c0a98af503850db63c1880119fe062470c83b90dd214f41b6891d1bca09ac1038abd02a61afc0468af5089e3e02284c08d0fb502963f08017046e2db430c84730a1202942bc454587364aac3088cff180645322a1c0451d5d150625282628a7711442678e1a837f02340df4531876a39f2027c9e3145a2abc027436186c219a20d8c0e509e106060d885b716a1000600084330301127e24f849d1a1d13162628a048a3f281459e89e286cb19e426f873c80d70d94035451d8c020c8a27bca2b13ea278c6508a2e898b28cc1dc89f4896f2b1c079437586ea164206dc0db02b10db678983b91a19069e2018405034e0db2256c605143a120e23c85ff0ae90fbe1f78a0e88cb13ac3a24453945e2814516912b139d0c960dd8324810b1264042444593ea373c5ef443f966e36a440043f395f6041c8a243ef93da114c4e14383828e15da114ca0f06a62762090c22902410dfe11b812086db06b42da42338bda08ca1a8c42502f50cde5f08a30866b08bc3a1432f87b619e439e4317845e46ca0ccc211045e3e84002817b0332067a189c66b189d0b0e210846885574634403800b011a13840bd406d884a01b4403825c85471e4444542118ce61e94108429b8e7a08bc03942959bca327c135419f80163fd40cf42858c16253213cc7af25b109760b5808d0437109426c817a8423109439e42038aea15dc0de826301ca21bc468926111fd07be7b285f70e02154470e8b2f15e237942bb81790f320a8c1c541cd808a0b8447141c385860a5496086a681db110c07641bf829614aa0d5c7d7031e1c120c2cd410a7105ae21e84ad00e5049e2328518820717ac29540ed811a05ea059c74f0e9a0802034c4d51005012e2e3841880570d7c2b68577018a035c888833f023a09740ef4011800621ec3a3832b1492389c2118661074a001c2f680b300d20d7461c8c6115e203b43a4875f0eba00440258a3d137e061464d8481005503b66308c390bda292443d8809146e28d44dd80630e9e1d34241885c81671d1c71384230cc20d7c034ca4910f61f7c1958c3901ae2bc419f833d041600d41f4851b00d220247bb406998c230e42f687490ebe1d743e98a3d13f602cc24081391c2a250c1c1404b8e920db2008c749145e26fc72589d4800f217c50540038022000c02587df006a1eb478083f107de0f7c35587470656001c49b8a0b145e01a44058fe70bda275450c8353037d01a61f489fb0fbe00d43d68f01145e0f7c505893707621aac1958a370dee1d7c3ae85ed1c2a30e4630820701ae11cc427903116da27541a98e4b037e26fc00e835f0a3a080a003c04b00221f7c01a87ad1e020cac3a4800720620c7406b8c391455001e003804b00221f7c01a87ad1e020f7c19580691dea17b463085b10a86162423984c90a8101a61d88a0520ce273a003c003009600441ef87df006a1eb4780874707de0fc4355832b000e1fec58a83ad0b5e17ac29d8b6d00d219ac7f386a7009a15fc18983171d921624076871d0ad628144e78a130aea1264757401180960044060c82b05350046008804b000640dc35587df0206216c060832a820740dc355832b0a7e03061d280690b621982034c31b0ad615b4062895506be19842f680f90aee318462b8b511dea2b1c4d981ab01e5004681b804b0e8e1f7c1958abd0b3614fc034882d01823aec1af8d39228e0cf40e6901d1e4200444148fe708920a4c2b0804d0afe3a4453981268183012c3a380c106de0982060c04b0e8e01a4416859b157a0cac29f866b206e000c3ef80c10dc205ac108882920d217ac4bb820b067a0d0c5ee81031402284c81989b482072bc40e18a05139e040c4dc41c38b262cbc2ba82c1035611e413c416b8fbe1d1c55e866b065614fc06087af0f5a002c362833b068200e4189829281831a8421f80bf1e9a0cf2034c66b157a1f7c003882510461a8436291428097000c3a387df00d2030414d8825104640dc71387ad0aaa2af43358d392286012c10586c50da21a8c2c081eb0abe0aaa060d2d10e8e1f7c19583df006a0fc43d68b150a761ccc713880b0cd63f9c25b81c3009a15fc197833502d501a6001874700d20304713835f07e220541f787df06562af44058fe70a7e) (ReplayFast.packedGroup 6 0x1c05280a901d1029689c8a4910f624840528a090fa627bc35983cd061a0c3c1e58440815344e40548bdf13f502a652484970c461d24054400787360034064800715e2379429e855d04a603ec074c0e9146d03ee3a48247228a3bec8338ddd01f64022076c4550a2503261cd800d0c46032437b8a07186e45da064c0c9126e282c51b89fb228a20146f281390c1639b413580ed1bba40241a980fb80d62752076c8931df61b2402e845d1dfa158434840c9819203a68a68cfe8193125c05440ab88e22f7c03589b081531e0c40085850f8e148427c804511be4a841f988d5208502966d488028043237c26b400d801a032450e8701141e24fc0938623004229045c1888108fa061c73480a5015215bc35f84a1094602ac07d85470b6a03a44268887008606dc1a9840a81d3219412983bb01d102a605283b101922874093800d0042290444080d70cda1dac49f844f08a2246c350871504ca097c19c82fd13da00dc2a240a5819228743808127001a0084520847d1cd222045c181870cda1dac507893f0c46029422791190ade1afc25084a30e7a02ac07d85470efe16d453580630cc6101c170880c814b0324093800d004219b43b5891b154e1a82010ca1d0e02283c38c86230d5602a41d8827f073642d44ff82fd0e160ed411489d905ee03b42b7856b0d7e031420580a5095a094c1358721110e008463581b6814b16bc3b582110fc219b475d8abd0a1208bc05281ff05163e040cf9111228614340d540ed873602a4336876b089e03b448d82a9214903b650e827f0d561dac3808a0f0e32113c48d831303d608a44ec84ad05ee09440bb82cb093a1c843e640a9941e0e6c85a870b20ce2762006c0c9143a28ec15c839b01da03240938a0f05fa00fc51d8a1d0e3215bc062800d0152477409b40ed819228ec50e80ed0573078452042a9845e3aea125c3491919078632b86e708fa105a076c0c90736049c4ff803f14762874507893f0ade031407681e113da0034054c9ff0272230438086bf0ce624fc2fc85490a7e02a465487c91b5e0bd413940a98e8e1d7c12382b91f42083c05484c905c2138c70d41e186920c1c1a380250fa623fc271886a81db287451d8bf30b5e00fc2b780c50d7e19cc35589ff0e321dfc8ee815913da003407682bb1e5617e42a4853f05221fd439f400d8bf2023411b88590e2e00320acc349060e33744818720826f0b3c49f86bf04fe1c841298247189103b63d0872111fa3784301886d1e15032609380c914021c0407681e1026e0bf40ac88010bd627bc1e68e6d063642d41d88a0119d6110c12585b722e1092e33687e10a123aec1d688c5045e31b40b441598cda1dac3bf8dad0e7a0aa439f4137824e032450080ed0a8a33ac1b881e10f221bbc0ac40ed9242188c3f28a07026e03b44f783cd049639b422d87011bca15ac67583990d7e094c45985d1048e3a02125c3cd12421ffc15181c39c7615dc6df8139049503b65038137038603b418d83710f1e1e4413f8738838704dc0e180ed900217ac67586e701da28220e1c9dd07a224843ff8098826f116c38089210e32379457d8dbf0d7e200c40286ef1b5a1e4415185eb04a6228c0768247038627ba064c127026e03241df83c107720f0c38c86230fca16a485a89f105fa1b846f2824304c60204446889d11f216ac2d686ab0b6f00b412287148b5b1b8433f89f90e16271c1a982f717ea35d427e840b0ed2010448945ab8cda1dac3bf87890e7a1cfc4fc82a9a23239e43f086df12360aa422545a987820ee41e1854519d605662a2876b07621c643bf878f054634dc4528fe509de0d940548158826f032409389ab077e0f041dc83c3026e0e6c4fb891d0aa227c22c8c5b5048e1f222a8c45b1bca1afc129854f848e08fa0d8c4e1001504de4d5877f0f121e3c3ff82a304a62c1445285a9036204dc4fb891d0aa227c20d8c6550ce621a451a8a1708b62e1435f8246826f1c642a78137142a036e46081bd01b615da09bca8b0e7a132473c8591036204dc6df45a993ca277c48c855188b636fc35f8ded048e1542064c12701920786401876b0cda1dfc39f873d2232246c15485df03c220142f58afb0cda1dac197829b011a050429540c98192200a2d3c23f0b6a1d7c2c0c8ad0f9903b622180ed08331e9c3d2800b029210640b4453591821b2420285bd1ded135e12384a7808a16d43e740c9824e1e3c3c4877f135614d4064892f142a28d433987e115f6153c221855d13ee2cdc2f581b108e639e42bc817b2022035c91d84d6836328d438c8b451f7224c2064c1271356157429a87910f1e1e2438c86230fca0a8c13188b310a20e6c0d8835306aa010c2c0845b094e1eec2a684af170a36fc2b583d901922bec2e84581942e272c03cd0372062066c03c457f88b62fcc25386bf0a9a17420d8c8a304a62bc457d8efb048e15fc4f881390d92017422e827d0ade06c4345457f9166224c5f98b851b5e174432e8f3b0a9a158664181f28a6b1e3c38c86230ac2157429a892f13ee28544f28307166e0d2426b8f548a6b1e443c782a304c622742bf89f113be0c1c1a38349191a1f4c77d814d0a6915fe2bf834913b624641f7457f84a62bc42ab83ef13b515863bf8afb161203b22afc6bf0ba1155e5788efb1b7e091c012855187b22e1214dca690535153e07684e109b2))) (q (ReplayFast.packedGroup 6 0x169432f847d0a762e0c86e860303e902ae22a802305c204bc2de87550b1901d60a484e10a5500361a489ec800f003400380ab073602e403a81370cda1dac1a1809b053e3aec03785dd0ab6119c7c085191e66137c790833905ca228203ac0eb01360a7c0d78ebb0eea119c03a822915e244e407f8a0b13de28244e4865f1bc618843e986b30c160c3c24081f5024503fe1a9811481371c3c41e820502de339c57a809a817302ac003800d092e188c083893f141e0e6c4ff8191026e290437580b9159a03fc4ec817585ee017413781ab252205ce75784fd024e2e8c02283b5115d03fe33681e680bb1e3456686eb05ee09bc0d58253110e237c0b9805d094e102c15281b704b20a5c07f86b10af105ce100818b039e05ca05cc76b017104de0ba81368323041c1cd89ff141e24fc055831b001a125c3118a4503221fdc520865f0dd62a045688ad700c61ba4186830f02da0c0c17782f71e950646003800d01d71c243358569075a03aa0c5cefd115905b627e87cd024e011477d88df04fe0b2c12941078156001c0068107073605b428e81758cda1dac38487e104c237342338463214a4a64275416d800e041c3b5800d0173110c05c8eba826f110c3b580b90cda1c241308dcd25ee42940b685f9011a13a42378be2820f02ac003800d073605d46d48a0b13de37940838cff079e229409b8a090cbe1bac568806303070dcc5d6417587360fcc00380ab073600346f2855d0a7a09ac45188a5026e44e48e08bdf228a45c432f86eb15a2018c09186e9175a076413d41378fc219ac384850901b707fc25d81908157001c00680ab201603f452640b98ab6119c06d40ab800e0034055839b01720854384870f21e102e61cd82fd000e02ac238877f15f619b43b582a90e79000630086210aea37942ae88050a7a0002055c0ab141e36a41cd84708157001c006849707360bf4055893f148a27b44ff830715a21f4c6bf86f91df631a4646890301ca02a418182bf113602cc73e8afd044502ae23882fd22721e0c3c787910e1219ac49b89e913f615a464f830701d60a8c3e9815311461b24646837b00ba076c13e40a98f0e2d2447982630606234407284350af101f60c483c6800f001c00680a9141e28ec37b807d068608a41aa8349138627b42be806b00923aec52085dd0ab61dc432b818b089e146425f84df04bd01f61cd80a914761bdc5078007015604dc03e856505921d7c3ae80d701723bfc75789d92062290432b8ad6817327fc507893f05fa27b477d8307017104de00380a914760e6c05589ff0dee283c49f800d092e188c12082b902ea0edc77d818313b20b3c520865700c623241ae813703150b3e3f0806483071bdc65482f703050ae637b893f092e188c0ac86bf1df609bc22783b1076a0bdc13189d910a240dc0178a411bbe2c7c4e184730afa3aec0249172848327fc37b8a0f127e0bf44f68efb060e240c0acc5a70eba08fa055c9ff0dee283c49f8719001a125c3118b4902b20904520878d0156276417b826f0d2e0992137cef90815099612980fb00ba0082055c9ff0482290449f80ab076e3bec46486570dee0d740c58455026f11740c2820081570914311824114821e3437b8b490efe24fc38c84970e82098c1298851015600bc09b844f08ba00840a98ddf14d2270c2be8ebb009217742ad83650a3212fc12fc4db092909065a4877f0e321aac339879d13b20bdc29882e90e4105664ff8a0f127e0bf44f68efb060e05644818cdd119203ea0d5c27f06da10220cfc6730fc21c3411886068157224c77d82470d92017460940a98736001c00680a90156248450389ef0dee04e46758801100611c473686ef0bd60ec40cf8a090cae2c7c5e38440833f110c0d587a70f4a002c3f085f91a72023446280a1055205a2055c0ab229a200a055c0ab1492125c578862317be1574401853d1bca27e41df826b0102094c32b8893113e237c09187d3033e032402d85428157125c3118bdf0aba2004401891d0c120f0437b8253109a237c2a7805b008a3abc3e689c7005e10046ef80aa81530e6c003800d01523e6c51a8673146a1e443c789f7229a281c3bf84970c4615741298249110e234c12f8c5d0f7e1e744f28349060e1f4c21a85791df61ecc120840884bf020444f8a35140e24bc12f906713a21e744f283491df61b2212fca35140e073c77e87cf1906328c3ce89e5060e092c3e981db044502a63bf839b000e003424b80a913de36b43c4878f0f221bbc12488d30356180457d8cd7086a12143e9843306e906ae33983ad035503a613787d281530e6c003800d0152292457884970c46157419186010c12110c3c882a31126067c0a986bf1d7629a422780e883bb0a8c44986090f221ffc77d819e81531bdc2ae86ab000e1c64006849703ba180459b80dd0f1e02a20eec55d001a001c15188930f221e3c57886730efe125c311819f02a606aa0cfc25311be091c0cf41ab8a920a6a0cfc4a708ba3bf4348868b0cba02920c1c75f024f13f42c040fb84d6094c103824708ba3122074c55b01b708bc28c40c983b20882000c2490002060a054c2a3114a17f457d8601077e036a003c39b001a125c3118007127e283c5228a3b13fe1d2437b865917da342c18690d70ea6115429c889111be0294022878503b902963e78c8305ea07ca003c39b001a) (q (ReplayFast.packedGroup 6 0x2fcc0aa81230cae14e43e9830f06061d040c08590805715b42f68b5101f2068c01589b0824717b46308c391dea03e407940f1834600aa056c0a50022009400f8bf30dee001c195839b13ea04e4502856b08aa15b457888c10e320064516865715ae1f4c29c830f05c2236426985890b1e180c0ab802080330e6c00380ad0031029600f800700220cac2d886f7004a0e6c4fa8139125616e42de85af1e560b040568a2d0cae078456b87d3061e03041a183550962134444888df048e02943cd40c18cae1bdc0608c490d1e1d7c0c5827300ba3aba060c45500460afc17a82e9004102b6003839b0fea014a012c01f000e004438c832b073602b44978a07145627943c989f70b620d241838be10fa600942b58b0b02aa11fc0608db903b60d82056c39b003e001c008832b01e22fcc0568a0513ba27bc183856b17c21f4c32b8921028e10da056c0070656048c578856b0ada115405689db02720e7c6048ef11bda0c7a056c0070656048c38c87fd069205542b58af102521aac056847f032604be3428262825315ac22a856d17e611fc066cc4318c230e40c080e50199048e49589e313ea2abc1a483070ad61f4c22a86570cba04a2078c39b003e001c19582c10b6224ac4f189f5155e0d2418387d30cae197432d812881831f442188324815b15ac22a8af1015a03046308ef504661eec83d40c197e611fc3af85ed18c21bec09140ad949205543468b790fa23bbc0c0847f0e4208fa02dc6f70952159411f85b50f9e016c39081e104c9016e1a483bb19ba1f4422f4011803e001c078839b0656004402d892f140e28ac51b89f70b6215ac05787d3044e125c2f680ac815f16c423f830f034a0c3426584cf04e20b8438080c080b7004419587fd00b6282c51789fb0dee16c40aa813917c211fc09780c5015e07ac0998b7913aa1c841a98dba815f44447a7858680b70cac57880110cb21f4c5c280af140a0b044f7805b0f02069409c830f12a23182057c32b0cb21f4c5788011063602bc09c830f029216c40aa81a5099e1334181826b04ee1e1c3934149865604e40088659170a2bc44608585025e11543c28148815f27d437b8be9053a2f8406081d5015e0c42078c007065603c44978a07146e27941a486f907361e4c4fb8b0b060e2b446bf811681e3007c003832b15e203c41b8813909ee16c423f817d1416377481d81550a6905f637b85b10ad6115423f87491a160c1c18789dd05c20302078c0f1073627ea078c0070656007c37b8af117da1d242c2839b09ee276c14e868513de030609f815504c5007e003882b10ce007a02dc92104ea1f4c09c80590b7a2fa4187846d0ada07ac8f689b2803f001c21187470c460cac1cd8219003e03c43bf817d125e28dc060887b149228d413a87d30e4a1f1c60d805b0d7e0c3c18684cf093209c2060c0f101821eb401a417d8efe0cac09c88c115e21bdc3e3812f1416342c6018585127a0c3c22a84cd039904be37b87c906562bc44608afd05ea04bc4ea813303d609cc7a785bd153904ce37b8a751b5e21ec0a18a18825f2fb4685858503e60c3c22a862e803f001c1cd82190656007c4978a07146e27943c98349060e2b4437c8d7f0253092c08bc3070a623b341be813509e1007e003839b0432007c0948a0a803f001c195839b0432108c3a38623022e05f45f9856d003e04e42b588c10b1a1bdc22a8157026a04cc09782bf05ea3324010417d800e0cac1cd821908461d1c31185bd0b7205f46ee83490cb2246413a87851806161422a814882fb1bdc0be89e920763b3420184a90aca0bd425e417d95e204e432c8d0b02fa161413a830f08aa0c0c4794117800e0cac415839b0432108c3a386230bd6045c5f9818720160d244ef857d075612e20c3cbf30ada007c09c856b1182115437b8209029227a481d830718d2009477781870a25052637b81390cb22fb40c28891026f237c052c0450149045e003832b10560e6c10c84230b5e16f42dc8ebb00e2144425c864f034604dc6ee8a4d20162fb408b81eb17b104de09c8405081640ec17b82f504e62fb207fc7d30642245c37c83e281f71664046409987860f0407d4007813203fc00388370a0e04dc5028a091d32052209bc0ff000e20dc28381371e5616bc6d88190826f001c41b80ff029202642838d8b19d5026607f8007106e07e4003850703b2459c0ec80070a0e1e443c7877f01321f8418d813701fe19cc3558837028e15d423989310daa08c438b84971e5605242d786ef17c203e40de409983b227740ec80070a0e281c4908147193e02620ecc1d9026e03fc00388370a0e311c0a441d9826e03fc00388370a0e1e3c0c8cf2b029216bc5ed8aef0be22f842c683f71169058e1fd863282933cac2738eba826f03fc003883703f2001c2838a0501fe28ac09b8803098a200c1ce88010bd60f0c29e86f7125619cc67585511bca05640a9829b00e6139c20c4137800e281407f88370a0e04dc3c8878f0efe28ac37b892b0ce61aac2ae824904a6234c4728149048e1afc22d845514c612143ce8575139e0d4c0ee41498dee19cc0a48a130f3a273c0b18c8282932fcc2d78f2a826f001c2838a2b140a278c28f86f706920efc3c8878f12561bbc0ee829504a6155a091cef10402041e2e18e2281ff001c1cd80eb0a0e1114678915e81d7141c6d491668173) (ReplayFast.packedGroup 6 0x82217fcdd50a7a277216ec0a51d56049a087c82f05fe043c33e8e2480db10f4336876d045e01b415542d98ab21c4a0a3c3cd1ec1029672980a50fd605740af82dc814b379402082d9028e081c151826b10063e1405241478c16051a1e3c5a302750b663b0854d0fce13fc16c43af99ba3c0a194cef304d6396410340e7842e0acc3e9878b01ce0ca201bcac9006d042e122831b021606f4165c6eb0af61304016407f8f1220040c488bf07a60b2c84c807e80eb01d410d800a875b182c6c143ab8fbe2ccc0094101820206f21d4c9f7197e27d20abd0e31002423c0c491e102ae00b21d3c52f064a0a4c40043a5871a27d21cfc29304f50e767f98b8313e10e6e1798afa872f08cc57d407d940201f4505439187221a6a03ec6f10cbe475403e4291838a06f41488b3503e50e4637889ca871b154c0c3407d959e310403e8bba8713002c24682bc866f13546798252800f001c19b4383800e3e521bec007250d0dd600390ec86e7001c42340bd800e02f2009c00700250dbe003851686db001c27a4365800e1b0a1b0c00707110d16003877c84b7001c12d4339800e46da199c0070eed0cb600384b2864b001c3f74323800e1fca18fc0070d4907f600381fc862b001c1a24235800e08d2189c00706590bce00382f28623001c36042e7800e0b9a156c00705590c36003841c8603001c19942fb800e46e2177c00713450bae003930485d3001c58e42e5800e4c520b8c00702e10b8600390a8859f001c97142c7800e4b9a160c00722650ae60038eca8553001c7d742a5800e3d7a14ec00705f50a6e003888e852f001c1cb4293800e424a148c007217509ee003916284ef001c84e4275800e4242138c00722f5097e0038e2684b3001c855424b800e3252120c0071a5d08ce0039148844f001c8724223800e0ea2041c00701050866003841a842b001c49d41f9800e20d20f9c0071485077600389ea83b7001c50641d9800e20e20e6c007138107160038a3e8383001c51841bf800e291a0dec0071435069600383ae8347001c51c4191800e275a0c3c00713f906061f487df230e3cba0bec30f0dde1104124826b19ae2374175830282f7001c5188c431381019600387dd0e1a01941f681c482f3001c51c8a4321221ddc9508bef19fe0b1c29390430312212a0b9c7611f6105b6108871a82c313ec10391d5161a0e9c44d86631d5e08820abc2cb213101fe03f8f85024d053e6f2818b1ac604ea0a4cbd117762b3c1658440828f37dc402413d9206021a09dc6ef11ed04d6108832f091e2db404685f8826705ec1ed81be81d303a44f2412983820f7421441139bca041e0e183ce81ff037466d81bc81e71b8c18a40b993c627d4183892b017103c61c58b2e81d3429c61f40d99b0e095418383c907f903361ed813a817727dc5c289f0817328ac4f1805313e902d61ec868a815f0c044fa40ad860e04d406c80b4814b0b2c198406791661f441878f47060611542af856a80a73c745328d6b01d20a8a003c3a5000d00d62f980670c5900962d8847f0ad617b46308c57158e041c419401999ba1c82008c7df0c2a152c01a9026800f001c19580110b3600643ef80250ed619b40fc8b330a7e044c02980551e660e6c10a871506de1f7c599866d108a365c2248291017e1cfc40a8340813705cc11f4055907a081414980ba80a70e6c029404f8b7a0582012c007002200641cd831b0b360cac01285b10ada013c09489ee809f001c1958019063600942d8856d005705542f68c39030203e46f68876804b2bc4003801100320e6c012859b065628bc51689f5159a2b44187802b139e1bcc05c8a2d139e1bcc5028353145e114c3c082f715021d3c0b6402b8736001c2cd89f5065628bc5168ad1061a0c6c122809b0a060e3450993210f2e11f4301886121b9009600c831b000e00442cd832b0d56000c18e80250b62013c0a385770c5a05e4015404f82aa00ae2d8856b0ada17b46308c391dea03e4563849101e500965028a2f139e0d4c82e82f71906159409f81ab04de047c124808104a6239444f8887081634540224019800e0cac00880190ed6007c2cd839b15e200942d8856b089e21142648ba6804b28144f189f506920c1c027401f8cda1f743d1814f10161cfc09e87f91c3e39e200cc0190736007c1c88a0a803f0e6c02a8019000e0cac00f80110b3619fc2b58af1004a27a44ed839f13ce197c56880af1de22b1c0c280b2804b0554578802b004a27ec63082330495009657886eb0049015600c8007065600442cd892b145e278c51684a91522009200cc0070656007c008859b0cfe00641cd8055141627744f781470b2611ec52b4055800e00442cd8019003e0cac355856b02aa00ac1cf80551812164c31584b70aed00ae2b6856b0bda11fc62b8ac70199006600380110b3628144f18349145e24ac355832b073627d455792dd060e35fc00c401f8022001c2cd832b058216c44f18a2f125612a400f8a91145a009632f80fe803f001c2cd89e3069228bc49586ab073627d455792dd000e0cac1838d7f0692006637c81168023001c0088025003e00ac1958a2b0b62281c3ef8113003217b45a880f1108500ae0568007065602940088025003e15b41cd87df0636044c00c8a490056048c094c147070618b42c680f91661048e09c847f0ad611542b68af11182)))) (q (q (ReplayFast.packedGroup 6 0xa403c8af12362251c043c15d141d01c6592832b005626ac014803915e201c40438947147600fc4f68e531cae1d6c2d1868b060e04f2029c30700a5021e0158af113fe27c464089db13ee02ec4e38c9f1cae168c0f8808680e30cac1ff8029007202e401582110ce601c419587d7011a005c115848f0dbe1dfc65c8c5e817314bc0b8803d169a02e204dcc1f147500e61ad8039042203ca015c1510055013e3ee832b0e1219ac3d1819519ca387c36a844b09161224232402b8056013c1258af10fd6173c06f843f1bca0a12027c029013605042dd87e70e8e013a0a0c02901361c240ca802b01f60bf40b98af1213e2c94014809b0e1219ac13086a308ce118c0ff8073011a162c0a081530186037c06b8bce81bf037c4ff41738052026c592880a81f71c2433587e10bf2023411b81ff1c3e33b40c6409b82a200ac92890e701361fa206fc02b13de394c0c4409b80520144015875b06ee453451d405186ba067a015c051005200ac38483d701be0b6c2994051805200ac06f803306560a041d48af11ca605cc02887e7196e17044f18aab1372081c183809a80a301443ad883f1375037e19580031f3d03061ad80a781f62af2015cb250055013e2b5844f04c100ae01480df21ce030401480a70056013c2728260809f2bc48d8820d009d03366408f9e816314bc56e820d13e9013e49f89ff1476270c4f68c1f02e603841838bfb0af2170474a83271ca610b2015c02901be030457880a7092e00ac62e80cd0c4646c44a38a3b138627b43ad8f191ca615942b1818b060e081c1d780b08057030405383ff00560d9c0278071805201c4074c3a102d501c6339901500e20662027c08d03ee3d5a015c171009e00aa066c52f0fd232043ad80e8814f00a40608af10072037c053403986b61f8410886e303ca3f0c8a380a1046e002c0468039033a03320aac7e106fd0306014803306d21f8464780f30182439c06fd0c504c1030604980290fc2121c7f38af10422029e7cf8c810eb6083451d409b8bfe13cc54b405d93f62f144fb403d807a27b2027c04f146628ec4f6830d16c9013e8d1803d8aa6278a015c9c313722d344d74029807a0cac0158183038a1bac01481cd009e06f419c81e104ee09ec5d781a30bd60774007866d152a1f7c3ed853f00aa1c546bb825a809f060c01481cd007a0cac0e28187042a00ac3118497014e076c06f8347159a077402780c1034601740c88205107a1c3c14b80c517d61aa202ec6eb05ee017404d40bd890211040fa88bc814f07340e2803702aa077201bc1c504ae12ac12c4029830607143758187042a00f419580a7037a220406b8277017a003c336803706561f7c1af91250a7e015401440bd838a02f417487df06be2d0a053c183007a00ac0e28187014e076c37582150c460cac24b8acd0182068c07e8175032103065668657118204e43e9830f0182016435f85310155029e10a832b014e03e40de8037806e07720aac0e10872295a094c82f06b60f7c12b8b2305aa116480a861b025208140ef84671d5a024c17184950c6e209a07cc1c906d220bc1ef82d50c35029e019803b013901ee41780a721cd00ae01e832b0056060c10a81c1039a01ec0ed82350b620554025847f0c66047c41840078b6203e4003425984160c8c177407b83820cac14d807a806f0c1c01b41019646035c0808cb91455040661c832a805700f41958183038a07041b083810202076c0e0832b01fa09642d88007063600aa1c0c18306c200f4091c1a303b6071437581c1030e0cac2d880bd0636048a1b0c183038a1bac0e0818701ee00f419583ff0b62001c23f836103ba00cc18381bd006a0c5431983af02b60e2a1b0c1c105371ab4195418382a200f20bfc361037901ee62181dc807b008c01e81c5053606fa01ecf43004601ec520893f13fe283c29786230dd61fac3f48e530a621d8401e80630b9e0de443f8875030a179c3e8866306f60e0415f827f02fe37a416486ae80f7008c0c1893313f228248b88e53088e379409d807b1299060e0118af1079e27bc5898938829323dc1218fe9176d008e0a481bf00460f540e24023829206fc0c381c500460c94375880115c60f2c1498de50732018c452818307e607ca0c1c65f03062b420a4cf43029214bc01183ed092e3c4c1f9c11920290fb60a480230a5e290437585a3127e394c31190150232441c3fb87c707c715940c543e188ce2c941c64119887a01bc08c414982920f6e5788946823319b40be822f01223b048d940918122136408c816887b3470472985a31bca0e521e9caf107c10e3610285a081a339dc8478cd501a228ba0bec0710cda3b041178fa08213446408484688293052437785a31cae0ffc1c6891d13f22b8c72988f7040e375403f41498dd627e2011c0230346071432b81bf030e0854076c7d302721b9432b91d5061e1bbc7a384c1029203b40be43d193b6327c34e4077a11e01da011c023146a28ec4fb892f079f378c35e402387a2008c49989471481008e1e886570dca21a475181390fa61d942d1830f0402008c56b84d111aa06143d883cf12150d461d886e3100a17ac1a843d193f224744ff8ea31f7a0f1a1e7c5bb1e8204e4063846c8413168c0c4c53d0275057649f89ed098e27fa01ec03d0f7a0574103405f8312085402f8207085a23ec1358c1b0ed2) (q (ReplayFast.packedGroup 6 0x187207dc52f07fe03b615285f70aa60e0a03bc52f07fe00ec07680f1007a438c03b83c9073903c60e2824103f903b601d859f0a5e091418d839f02ae3d446c54029805217bc0728b4d007901360df8241009903960c8834d03b9037e0ee834f039903660bf81a28183041c40240b783220d5c0e640ad99c62752054c65701d9027e0ed834903b900360068a0e811f26ec1aa8a06810f126c5074073937a0d54504405983b60d4c0c840418aa62812019c9d106ae26ea018c4d9036100ae4ec8357138500a64e7834d13c5006e4f1834f137100664e783571371005e802808e8007005c0c38029005601cc019800303ba00640ed8219068e082c0e6801b1d9a064200dc7dd0e16202c1028279003600c200cc32b037a120c00181dd060e19fc10a86ab00321f4c72f84a9004a07cc33386650382021c41781cd06d2072406a8191008223cc13584f305da084c1684041860e0c0c0728577064e04b42f583b10532257c4134003837a1c0419582150d560c6c18e800300b206440ed82cf05ee359c6418b490a9a00d407b835f203e09bc0d5804103e6013e09f8253110e235a020c36d07621b2201ac1bd169206440ed82f70e02073412d8de100820cc40e88e51044900ce015832b002e01cc33f8187042a00a43558497009e07cc012803503ba0c1c25486f90fa635fc0548087039a00cc07e81db03220dd417b8eaf0e06369c77d8eff024d021e1838a9717f602b41e28848806b0cac33f86ab004a085418e800300b206440ed870305ee06ac641813f0aca09bc08f825311be129a00cc1dd06561ff43558719003e20843a381c1013e16c401a847f003101ce015832b002e061c10a80290d56068c03981dd060e021c3e981390cb602dc0ed821906ea045a05bc2c7065606f43e982eb07fe20840e08373062a310c2f68e1d0dda11e41d780f0810f005c0c38029005601cc0ee83070fa60bac0438191016e076c1ba9066816f07741958033104205ea043c7a30fa619543ee870d17260ad423983b10ef215d2039c07300b2076c04190670321020e3ee835d046240dc81883f101ae40742bc84730dbe24c405b82e103d60c6202cd00500b101ce0d18073037a1bf4001856506361ff435583b104fe40dc0c8805903b60b3c1da82f70bc61c84131849f227501ce001831b03461ff4355849702860644111805903b60b3c17b8c830806148c17b83b7076a020412482630e42227c47288510b0a35d427c801d1ae2011202cc32b1646023c029c0d706c900ae00b8187037e00ac1208afb03ba06fc6f28e6d075a33fc12a8d6b0486020444288ab00b100ae0398017037e00a418e81910056014c0ed823318b1014e3f080d3037d00ae00b807300520c740c881bf010601cc00b8053037a1c040df802906b6379401583b119fe07cc01c8c7b018100ae0c381bf075a0d6c18e81910fc208545768fc3228e08dc04685f903e60cb46788da71c322fbc0e0802b0bd6054c80a8c6d087a05a426e841f107501ce00b81bf030e39b403981dd04820c1c6c682551ad63c745838243010222144558afb00b30c1c1bd81d704fa01646534073802e06fc0c38053037a39b40398605028e09ac0d182150c02070a039c029002e014c0de8701037e068c0c3821502f21c6403481db04660fba034c35b00721d1c6d788111b7d014e00b81bf030e014c03480df073501a60438053802e00a402981bf030e01a40ee824101be076c3848e6d19fe2f7c58381f30efe06546728073193e2d340a98081113e09541a3814d01b1037e0ee803323460732034c02900a61c2400b81bf01f607cc67f80c10465014e00b81bf00a601a40298087802e021c0df40d38e3e2bea033c1a303e60bac199894119fd014e00b81a3037e061c10a806700a60772033c017037e05e40c3802900a20644033808383b608cc8334067834606fc0bc87e10ce639b416384970d560d6c6f283ad0272092413588d300ce035c19f8aed03ca08dc1d887a5084a20144a5825d0525019e10a80830af2019c21a87d2810f00a43f08afb1ea60e5c1d890ea80e307040d181bf042a0a4c0898b0280d3090457d404d85262012015c201072a01a200bc1511e861fa40148071009a1d1c40580170496442489a83b920ce045200bc029005601c43a3804d03f2034c00b808708e21d8c5788791078d005e3f085f9026a0234243828b002e3e04270818f0585034e03880290e8e00ac026866b0a0e037c09a877f22d101360a88b25009902ee477860c815f19ac2f4404d9e861fa405d804d220e44248968d21193e0f4a026c7610ec602ec01580710052202c02680af0c460ffc3f585af15e204f44a389d9143a27b42d18307120608ec44681b901a61ca44e140d386d207240699021023a023406b907f020615da069c0c501a615bc2278f811b2e05f4039413d95e202ec4ff89db1baa0f4205dc0291e8600e43f4910722121d2c3b18e6d126e0f1a057c151164a14bc0388029017602bc3f382710602363409e829c815f02ec2978071005204f40579109169a44b209ec52f0cd6037e3f58271060229941e483070efe385a05dc029016202ec3f440b195e202c205dc0392279023e417835b07be095c0478cde80e301c4873403f807e3462038cf4300e102e657084ae80e30cac03880b923fa1fa43ad914d1fc102e6195802b00e2) (ReplayFast.packedGroup 6 0x34c405b807b0006006c0158033001a02dc1958cbf003100ae00d800d0656000c01c80e516460274029401b801a0cac001801b00563d0c06f402b803600341958003068600ec0158205119a00fc01c818703ba06f41838043015e072441782050076071419c8c1b03e6003c353810f223204248c6854b0841010e10281c10b6215ac80a8db5089e1d1c3b68bcd18460c8a01fc2050dc2293c40e86a2805700ec00d800d065626ac01c81870346077415681bd060e00ac4ad81c51042097c175868a80730544006402b9186070200dc00d00060d0c591801b24320034802802b006f2c8c06b832b006e0d92015c00d00f6040200dc00d1646035c19580f91e860d92006c00300360034114805907b6003400d800313de0d4c4e3400d8036000c1a1800d2016021c0158205107a0c74113816f00e606947c782b10072011c2cf846904ce46841058bbb201100e6001801b001a402c0158343040a116404381e70cda18743e587228057000c00d800d20160d0c0148231206e40c40cd83f905ae00e4023826700563af40f582bd05c100e6001801b001a402c01490372062066c1fc82d70462023c1a1819f25fa46048044029810e0c441aa831e801b000c1a1800d01aa000c00d802924a2027a006c003003600a400682fd07660d245d589e68053006c001834300520354035903707622bc4015818703b6068c0de81bf10060cb41f7402b80060d0c06a801b00f2439a014c01b00ee081441e81af00470a5c614401b80060d0c00d8029007200ac2b3803f004634c405b8af1041a02342fc8cd5015900fe00189b106ae271a01cc01b000600e42f285ef07b6039201cc01b00060d0c80a806f0072061c0df803f0fc203cc647804303920134069805c80870d0c079851b0d5606fc07b83ff03820a4c0f780dd075a080a01fc039037e00a480a83a70706180408c803f052100e680a806f0036000c1a180390fc203cc6478043039201347a1805d887a136420f8168809b42fc63688528087000c1a1803901e6146c29783ff074a2bc435e40398052405400d80390086290449f89ff13b21bac1bc804d1e860462026c93f14821fdc5228e4900c6197c29c40438052405401c80811e8600fe2ad8119087a44e45798712807300a40d783ff0a5e0e8c80a8af100720e940688ec1041a0c5a01cc51b007100f6375902c807314bc57890e30fd609c41e6894c8053006c0018343005200e401580b71a6200cc01e87e118a60554046805d183e16bc01f86e303ca451c05080310a5500fe578851b0d7900e600d83ff000603dc01c85e50bde0394034834d1232251a01cc0030686006c021859d005231740798093009a06fc51d875b1f3e307c01880390b5e0b6401f404d8086000c1a180f30a3600a400d859d0d5603dc0268215030e068c0338e6d075a00e430080c1040500e601c842501160d1415c809104b901360218003068603cc28d8af1009a01c4066404d8052006c578804300060d0c079851b009a1c5c2cc808d0d7a01762fc805c809b024c0e4857d0ab20132045c7a5084a252a038c14712990136018864b0b5e0c143f387470071010e01486230036000c1be8c5d15e2010c0df8a4113b228ec2d181e10dba195c4a2875b049a2b5c0c587ce808701340d180a9038900a600d80030a5e00a405b8d31003200f405890e715fe00e2014c1710a5e006c1ff8003068603dc014831b00861aac079851b01160704149807101fd022e00183ff02e2006c0148343008603cc2ce80b121ce10943d28392808703b4297403d816e4a0c1ab81b48037000c074803d003602bc06f8cb9177d006e01e80e90036188c12283ff01ee00ec05789ab0116061c0df81dd0482068c0de88051bca18043058a651baa0a8c13188b310a2010c2bf408b800646c48fe806995e2394c7368e570b46087410388bb052a0d6201ec0e900360c7481b83b1013626ac01e81bf03460ab40de827515f601a201ec0e9063a03c400d809b0462011c8d489ab011640dc3f08003068604847a4803d007e109c2128856807b03c4001834301d21f8400d831d206e0f748258ead046208e457891b10116083401e90e6813740dc1d8831d0fc209b4045823100a21c342458559192e103c20886d904d21dfc86a81eb0c9e0b842d78803013503c6074808b0a360c7418d824507fe000c07b803b06b222dc45c80fb030e03c40df40fb95e246c40788a1d0b46115c4a740f19cda0eb412940e981f603a407881be81f7006c122800306860c6c03b820501d207140c381bf03fa0b2c08583b1037a11647d981e681d301dc80a801b07c202062778f4302322bc478983d91a1901de122837d149221a403b81c5037e02a40d140778b4601345208a3b0dba3c64751813904e501365248869128d00f6074821a8037006c057807707fe01342978171007a2bc41e48c3f160e0a1203bc01b0a5e000c1a1831d206e412c1d880d700ee20140aa8293214e2bec0468cff183e401c2d7835080ef006c297808b0a3640dc1d8831b048a0ffc00180f706b222ec4028ff31cda0eb4040401b8a5e000c03b80fb003617dc8ab40fb80ee14bc122800306860c6c07d859f02060e8c80a856702ae0c9489c80b102f9040e07d859f063614bc12283ff054a055c2a9832481f701dc2978003068603ec387820503c6405422c8d03230a))) (q (q (ReplayFast.packedGroup 6 0x27c0ed82150346006c0c882f700120b3c6418523006600e40e287dd005a0cac3fe877f07620eec1de88290e42098c2f58659049e1f4a01cc011002a005c00d81910012076c64182cf0a46068c0ee8215042e2b0c016895b163607b41de830b017900ce0ed82f308050026008801b0322005c00a81a303ba076c10a80030e8e097c01683b105e60eec1de8009038a195c10b859716361e2c240854112b50026004836c805b005c008906703b5006e00b8011002a068c0ee81db042a000c00d8033005a16540e281bf118212a42b280390e3201940de82ad11861afc02d4039834608540f982e104ea04fc0974033802e004400a80030e8e097c015802d038a19cc00487a306da0e1439f402d8036004400a81a303ba085432b81930fa60c2418584a908820c82015c011002e027c0ed81bf05e62e64401401b848a005c0088015013e068c0ee81db01ee000c19581bf05e614f40bc8ae310062c1c0e2877f0036157459f82630486225444e888d1df616cc0db8ee3118e102200dc6730e8e00e419780a300c234d404680cf0185005600880170006010c0298f8b035e00b4167802b002a0c9419687e103e6006c3b6803280571dfc0018f8b00220cac192832d005607cc384876d026900b60088053002e000c18e80fd038a06f4016801519f606fa016c0430022014c18e81c5002e076c07e81bd0f6e091418d832b037e15ec016405386be004400b800300a600440d180430636005c0ed80f7065606fc6f281790a7a1574131824310a22274475805d00b2064416782f719060aa477e8d75003a359c5f98dbf02be174202ec35f0006091400c805d0fc208c400d8c0107120aba02ec0430636004419281c51f6a2de40e8822080870d7c00880170006010c029c015037e18041c188050fc20492021c01100a606bc0018f8b06be005c0ed832b037e01740c8853d1bca157412488e500c61f84021406380220cac0df84ef002e076c001832507063abc14985f700da011424b827680bb1d1c02981af040a243a029c011002e076c10a800306e2068c0298015037e181429e85fd04a6091c2de8bf30001014e00881a3002e076c10a80f7065606fc029805903220bdc29e8de50aba098c1298851048e1afc22d8689003a05da029c011065606fc0d1831b002e076c10a82451bca157429e826304a6227412386bf055a1a0c03587d3064a07140648fb480233d0c008403b8c023cd2019c009090e1052008c7e9007600cc001832b0022441c023c06d1f15004600b80110ec62bc42d182ff027500ee3f4801715e20cac93f875b0ec60824503401180060044019835f03421f8400d803b157a3e2c04681ff204208dc7478111070e017201dc0030076004200ac35f00260fa43ef833d1a7219f4209836f1e42143c0b380148023008c00887e88047011c52440119e86005c0088af106561d8c0118a0f120e046c4f6402395e2005c1fa85a30c160bfc47b40119e86000c0088f8b00a61d1c0198017065601b421e81f9220e008c2be84670ab63e0428c8649011a137428a80cf0219014e008874700930dac10288cd18522f62008c7470006097c008804900a60d7c62883e90fbe0cf469c867d01463ccc33c8f2080a7004400b80f7149a02e43ad87631946281c4f28a3513a203d4603821701ce007412883091e5a213a024c053002e0cac93f8af12486168c2ae87630a7a23da008c0170022012419585bb0ae21d6c50389e5023628d2024c0110066188c00b80f7058249fc5789243077e0d2422388051cae327c4018ba3040208ec296888d056d0046019800304be1d1c024805307d21f7c0c080112052006c0054053a4fe18043ad8621146901261b5803300060124026c43d1f15012600c808d00ea04cc600850f051a14543ea8742808f167c07e803c80673d0c3f587e9006642bc00b832b0a0e1d8c5788dd5078d00fe3ad90a280673d0c01981a10fc20d7c001803f00872af404681ff046e07a41c2833a807f000c019803b8fc2006c3f480398e8e05b412f40339e8600e400b832b0a0e00cc02083bf21c500e67a880170006076401c850721c62bc42068a0480730fa43ef8197096a34e42aa4033802e277448c89e3060214dc729853d0b460ca2015c35f014d008e00b8af10c4603dc001831b1f1601b4015802310061a7c2d1835305e200e4377803280731e7c09d402395e20f0c019839106a6008a019ca3d1bca0b4a011c3c307822bc42d180228057000c1b8807d1411008e6f2814880370f9c69c401983ee1d6200bc38f0005003666a9008800700e400680170006076c1aa81cc801b000c00c8017001a006c19540198032005c0018343040a233401c809f004620f200cc017001a0cac001801900373d0c02c4019802e003419580030032027c62992488033003400c8039034606f40f080830389006600c800d0656004431180f7002e000c1a18497028601242be8a4901de00e410a818703b6068c0e28657118204e456b801b18922b0c095845501c6061409b401b8cae1f4c187832b1182097c3af82f909a2002c35f8559089e02ac25f847305990066006832b00323d0c06c4019802e003419581431e86048a00bc00d00060d0c00d802b1a62095c0198019105e005c09487151f1208f41718c0e8033000c00d802b0032003414d8d308067003400d80030056) (ReplayFast.packedGroup 6 0x2cc82f8145041e118421584a4802b0024003800f001a073400b8001000621e43ee832b0f46005429f83e907d607745d89070802b1e8c261836c801f0004195800900060dc40068215039a071400b81db06aa0b7c00781f300260c8c32f8a8103ba319c374821f0ca60b9439791e90165003e00681c50012073400b81db06aa00041958215000e000c0078de1159a00540ee80e10af20d8c2358481122e0c240dd83030e821ad200ac32b075614fc1d587df07d219b402a8f330682149405f400d82a200060038003001a06fc000801705e633fc0f983130736011a000c01b001200340e681bf042a001c18e8017032202dc0ed853d05ee00040f9832d19fe2fbc75786e909fa0054249400183b6002418e80b706361aac0018371003e000467584970069006e00681c5001207340df80070cfe000c1b8801703b62c4c192838303fa006c0f982fb05de197c3748529089a228c45282c51b3a1cbc02f843305be2eb200dc1bf00060a4c1ea8046801b006c0038f430012005c805829f107a000c0b28343040a3d5c7c5800d045e2ccc1a5800480373d0c0128475002e0094578801b0d2a00442ae8609003b0b4c4f4863d1baa0a9c14a401b802e0074012800703f2000c33580090fc22af404681ff046e0a0c0f4828908ee1c242c1801b02d600c4324864d0a0a072c0b4401b804a005c57880eb0b463d44517855d1bca1f0c00d401195e227745058de50b46327c19b8010804b3d0c003801d004a00244e18af10006005c00f8a0f0a0e27b44b18e5318ce188c2d18e5701c2080416480ba804b001c00b8f430047000c023802195e2010429e8938803f2af404682371c790076001801d003e008c8e0838f0041008e00f84748043335431e401f8006001c00e87e316663d0c046828f1f1619b43b68334803b2bc400f85a3003a3c4c883852f0fee125c3e385650c46394c0c5401d95e247046f28e57002e0a1c00e401f95e2000c1b88719003e290429785a31cae394c100887f11aa00842dd8f41159a10ba010c007008e000a00fc0170636007c50485a31bca395c2ae853d1ca625ea00fcaf1003e168c5898e571ca61e240b08ae2803f2bc400183711b5a200c5cb85a31cae394c103807e803b3354505401b84a600463ab87e8800f006c0048011039a000c0038355016e037c0ed8027006d001e00d832b0022068c00481cd11820854001837105be001c0f9801304be0b8413a8c031a1607740ea84550d0a0c2c3b982bf012a238c150884d005e1f243e787850f0e011413185b10351001e00f801b00061e8c339838f000e146c280928d06d9001e008801b0012073419581a31182007c001838f03b6007400386230e321aac16f87fd042a16d4010875f0f92016c39081dd05760fa41b6402183b608541008253034e0aec1d8836c803f004400d8009039a071400b81db0656068c16f8215000e188c00e8acd03c205643c68264803b0cac0048de10399001e0048011039a006c19580070381006e00881a300060dc40df801703b6006c0f987c305c20cb413a833325422fbc374801e8037004400481cd002e076c0df81a3042a14f40118623003617f430288c104a609ac00e849705be008200dc011001207340d1801703b60d5401280230c4606fc29e82150036064417b8de50aba094c4738eab048e320c77e85d117e6008200dc003037e006c00c8805011a00a62f5804d026500960ed81bf042a07141c183250cae24a465691d503fa015c04c81ad019615cc0824023802206fc00481cd002e076c29e8355034608540e0823517b63bcc1298023004a006c6b88190804b14f47798bdb04d6200c20482f50f82058a011c215064a364c0258590803f074c31a401d802200240e681a3042a0ab417386bf018e091c05a401b876240dc1794011a1ce3d0c3f480110ce6000c3a382110fd61d1c2d7803f055608bc7c540198ce607dc1158b008023054400840159d56081a008c009063e004443485a3002e0a7c00a80190c46006c4ec8a3b148249fc4a28f6307c6320a00dc009063e00442d188690036274c72980a5029d006e2d18b1300363a8c09d401b9bc627447cd82f70d320b7200cc01500120c7c152850703662f6c5db8b0f0a7a0222008c15121ce005c0048869063e00a43f585bb0b9a004416080e1059200543f48009063e49fc1df81a6802b0c44507401180060064046835d0b5e171409982a50bd601d42bb83e5045a32ca004c01100120b1c011870302620642004c011002e076c001801503ba00240168595037e006c0e2801d03e610ec00f401d802200540048017005a076c0ee801b038a00ac09882cf0322320c33f80250952027c17b80390a4603dc027401b802200b4015801503ba005c04f81db042a03dc3db801b03220b3c07a801c80370044015800906d6081407e801b17b206f475380c503e60bec042856e805b00240088017002a0cac01681bf05e606441b580d515c60712015c0090cfe004400a81dd002e027c0ed821501ee1d1c00d819105ee00b40158033038a007c25481cf004a07cc3a78039040e236a01cc5bd0ada056c205403380221d1c00d8191005a00540ee8017013e076c10a80f701ea0acc3c6801d8f16301c00e884d0952094a015c015005500b600b801103b60bdc00a809f065600ca00dc0490013004400a81dd002e)) (q (ReplayFast.packedGroup 3 0x232006c00700021c0c476400b800e31740004007800a000c0058007065600044d585bb060a0014001838f00c9001e0028003000e002e04b880a800f439c00089ab000a0144276801703f6001c7cf85bb0ad61a1c01d4007801200140288003003202340108029167a3b12002c001000a1bac0e240059e86001c000803d0b3e000c005804d00063e2c00180010dc2119c52781c7071a1f64337814b0a160012005c0011ea22a42003ca4900030024001800700020cac00787dd10f2003410a81cd002e076c1aa801503e6004c0ee853f1bc22fec07085eb0bfe15e495b847320e20b7c3bf87ad0dd208fc280800b0e9a) (ReplayFast.packedGroup 2 0x300021b840028007058e1c0c3358191012e3ac2003c00500021b84005866b00120cac00340098b76206a003c009000e005c14f800b15e200346f280230dde003c00e8010801f002c00b8007000a0034011800120721b843f08abd01b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438095 : (runProg 6 (evenMask 217) (s2438095,get4 s2438095 0) p2438095).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h42 h43 h56 h58 h59 h60 h61 h64 h89 h90 h94 h106 h107 h120 h122 h125 h188
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u30 := (R u94 Z1481 94)
  have u44 := (R u60 (R u43 (R u42 Z2226 42) 43) 60)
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
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2438095 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u90 Z882 90),Z4090,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1592,(R u43 Z2394 43)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3443,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1034,(R u43 Z1760 43),Z2542⟩,⟨⟨Z538,Z3825,Z538,Z538⟩,(R Z1212 u120 120),(R u6 Z1924 6),(R u60 (R u56 Z2664 56) 60)⟩,⟨⟨(R u7 Z700 7),Z3985,(R u7 Z700 7),(R u7 Z700 7)⟩,(R (R (R Z1453 u30 30) u61 61) u157 157),(R (R (R Z2272 u106 106) u107 107) u124 124),(R u56 Z2807 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z3258 u125 125),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z919,Z4133,Z919,Z919⟩,(R u94 Z1627 94),(R Z2434 u107 107)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3506,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u6 Z1069 6),(R (R Z1820 u44 44) u164 164),(R Z2588 u122 122)⟩,⟨⟨Z576,Z3913,Z576,Z576⟩,Z1336,(R u7 Z1967 7),Z2707⟩,⟨⟨Z735,Z4005,Z735,Z735⟩,(R u94 (R u90 Z1518 90) 94),Z2317,Z2832⟩⟩,⟨⟨⟨Z161,Z3320,Z161,Z161⟩,⟨Z949,Z4157,Z949,Z949⟩,(R u65 Z1676 65),Z2475⟩,⟨⟨(R u65 Z412 65),Z3610,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u7 Z1118 7),Z1848,Z2625⟩,⟨⟨Z613,Z3938,Z613,Z613⟩,(R Z1374 u89 89),Z2005,(R Z2750 u125 125)⟩,⟨⟨Z775,Z4030,Z775,Z775⟩,Z1543,Z2339,(R u56 Z2869 56)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3384,(R u70 Z271 70),(R u70 Z271 70)⟩,Z986,Z1720,(R u57 Z2502 57)⟩,⟨⟨(R u43 Z484 43),Z3690,(R u43 Z484 43),(R u43 Z484 43)⟩,(R u71 Z1153 71),Z1886,Z2647⟩,⟨⟨(R (R Z656 u30 30) u142 142),Z3963,(R (R Z656 u30 30) u142 142),(R (R Z656 u30 30) u142 142)⟩,Z1406,(R Z2062 u120 120),(R u56 Z2767 56)⟩,⟨⟨(R u65 Z824 65),Z4068,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1569,(R Z2376 u106 106),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z894,Z4096,Z894,Z894⟩,(R (R Z1612 u64 64) u160 160),(R u43 Z2399 43)⟩,⟨⟨(R u71 Z308 71),Z3470,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1041,Z1775,Z2560⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3896,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u57 Z1231 57),(R u70 Z1940 70),Z2676⟩,⟨⟨(R u7 Z706 7),Z3989,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u94 Z1462 94),(R (R (R Z2297 u41 41) u61 61) u173 173),(R u56 Z2811 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z3263 u125 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z926,Z4139,Z926,Z926⟩,Z1638,Z2450⟩,⟨⟨Z368,Z3522,Z368,Z368⟩,(R u70 Z1089 70),Z1826,(R Z2593 u122 122)⟩,⟨⟨Z580,Z3922,Z580,Z580⟩,(R (R Z1346 u59 59) u155 155),(R u7 Z1976 7),(R Z2723 u181 181)⟩,⟨⟨Z746,Z4013,Z746,Z746⟩,(R u94 Z1523 94),(R Z2326 u125 125),Z2846⟩⟩,⟨⟨⟨Z187,Z3327,Z187,Z187⟩,Z954,(R u65 Z1684 65),Z2482⟩,⟨⟨(R u42 Z428 42),Z3633,(R u42 Z428 42),(R u42 Z428 42)⟩,(R u7 Z1126 7),Z1852,Z2629⟩,⟨⟨Z622,Z3942,Z622,Z622⟩,(R u60 Z1382 60),(R u56 Z2019 56),(R u56 Z2754 56)⟩,⟨⟨Z784,Z4035,Z784,Z784⟩,Z1547,Z2343,(R (R (R u56 Z2881 56) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3390,(R u70 Z275 70),(R u70 Z275 70)⟩,Z999,(R Z1741 u106 106),Z2511⟩,⟨⟨Z495,Z3743,Z495,Z495⟩,Z1163,Z1895,Z2651⟩,⟨⟨(R u70 Z668 70),Z3967,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u90 Z1413 90),(R u42 Z2135 42),Z2778⟩,⟨⟨(R Z840 u89 89),Z4072,(R Z840 u89 89),(R Z840 u89 89)⟩,Z1573,(R Z2381 u106 106),(R (R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3244,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z902,Z4104,Z902,Z902⟩,(R u94 Z1616 94),Z2411⟩,⟨⟨(R u71 Z312 71),Z3488,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1051 u69 69),(R Z1796 u107 107),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z556,Z3901,Z556,Z556⟩,(R Z1237 u26 26),(R u70 Z1947 70),(R (R Z2694 u120 120) u124 124)⟩,⟨⟨(R u71 Z720 71),Z3997,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u94 Z1509 94),(R (R (R Z2302 u41 41) u61 61) u173 173),(R u56 Z2815 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3306,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z933,Z4145,Z933,Z933⟩,(R u1 Z1650 1),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨(R u1 Z379 1),Z3551,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u94 (R u70 Z1097 70) 94),Z1833,Z2613⟩,⟨⟨Z592,Z3926,Z592,Z592⟩,Z1354,(R u71 Z1993 71),Z2729⟩,⟨⟨Z755,Z4018,Z755,Z755⟩,Z1534,(R u42 Z2330 42),(R Z2853 u120 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3353,(R u6 Z255 6),(R u6 Z255 6)⟩,(R Z973 u148 148),(R u42 Z1695 42),Z2486⟩,⟨⟨(R u90 Z453 90),Z3645,(R u90 Z453 90),(R u90 Z453 90)⟩,(R Z1132 u151 151),(R Z1874 u5 5),Z2639⟩,⟨⟨(R Z631 u69 69),Z3950,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1392,(R u56 Z2028 56),Z2758⟩,⟨⟨(R u1 Z795 1),Z4041,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1553,Z2353,(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3417,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1003,(R Z1745 u106 106),(R u121 Z2523 121)⟩,⟨⟨Z512,Z3752,Z512,Z512⟩,Z1174,(R u6 Z1909 6),(R u60 Z2655 60)⟩,⟨⟨(R u70 Z677 70),Z3975,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1428,(R (R (R u42 (R Z2142 u41 41) 42) u58 58) u170 170),Z2787⟩,⟨⟨Z858,Z4078,Z858,Z858⟩,Z1579,Z2385,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3254,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z909,Z4108,Z909,Z909⟩,Z1621,Z2422⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3498,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1057,Z1800,Z2573⟩,⟨⟨Z569,Z3909,Z569,Z569⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),Z1952,Z2700⟩,⟨⟨(R u71 Z727 71),Z4001,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u94 (R u90 Z1513 90) 94),Z2307,Z2820⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z3316 u120 120) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z942,Z4151,Z942,Z942⟩,(R (R Z1661 u41 41) u161 161),Z2469⟩,⟨⟨(R u65 Z399 65),Z3582,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u94 (R u70 Z1103 70) 94),Z1841,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R Z602 u5 5),Z3930,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1369 u89 89),(R u71 Z2000 71),Z2738⟩,⟨⟨Z763,Z4024,Z763,Z763⟩,Z1538,(R u42 Z2334 42),(R Z2857 u120 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3376,(R u6 Z261 6),(R u6 Z261 6)⟩,(R Z977 u148 148),Z1705,(R u57 Z2493 57)⟩,⟨⟨Z477,Z3665,Z477,Z477⟩,(R u71 Z1146 71),Z1880,Z2643⟩,⟨⟨(R u6 Z642 6),Z3954,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1396 u26 26),Z2042,Z2762⟩,⟨⟨(R u1 Z806 1),Z4047,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1564,Z2363,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3425,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1022,(R u43 Z1751 43),(R u121 Z2531 121)⟩,⟨⟨Z528,Z3816,Z528,Z528⟩,Z1184,(R u6 Z1918 6),(R u56 Z2659 56)⟩,⟨⟨(R u7 Z691 7),Z3979,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1449 u30 30) u157 157),(R (R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59) u171 171),(R Z2802 u120 120)⟩,⟨⟨Z875,Z4084,Z875,Z875⟩,Z1584,(R u43 Z2389 43),(R u94 Z3204 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z884,Z4093,Z884,Z884⟩,(R (R (R Z1609 u30 30) u64 64) u160 160),(R u43 Z2395 43)⟩,⟨⟨(R u71 Z301 71),Z3445,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1035,(R u43 Z1763 43),Z2547⟩,⟨⟨Z539,Z3854,Z539,Z539⟩,(R Z1213 u120 120),(R u6 Z1925 6),(R u60 (R u56 Z2665 56) 60)⟩,⟨⟨(R u7 Z701 7),Z3986,(R u7 Z701 7),(R u7 Z701 7)⟩,(R (R Z1454 u61 61) u157 157),(R (R (R Z2273 u106 106) u107 107) u124 124),(R u56 Z2808 56)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z3259 u125 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z921,Z4134,Z921,Z921⟩,(R u94 Z1628 94),Z2435⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3517,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u6 Z1073 6),(R (R Z1823 u44 44) u164 164),(R Z2589 u122 122)⟩,⟨⟨Z577,Z3914,Z577,Z577⟩,Z1339,(R u7 Z1968 7),Z2712⟩,⟨⟨Z739,Z4006,Z739,Z739⟩,(R u94 (R u90 Z1519 90) 94),Z2320,Z2843⟩⟩,⟨⟨⟨Z162,Z3321,Z162,Z162⟩,⟨Z950,Z4160,Z950,Z950⟩,(R u65 Z1679 65),Z2477⟩,⟨⟨(R Z417 u89 89),Z3611,(R Z417 u89 89),(R Z417 u89 89)⟩,(R u7 Z1120 7),Z1849,Z2626⟩,⟨⟨Z616,Z3939,Z616,Z616⟩,Z1375,Z2011,(R Z2751 u125 125)⟩,⟨⟨Z777,Z4031,Z777,Z777⟩,Z1544,(R u42 Z2340 42),(R u56 Z2872 56)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3385,(R u70 Z272 70),(R u70 Z272 70)⟩,Z987,Z1722,(R u57 Z2503 57)⟩,⟨⟨(R u43 Z487 43),Z3691,(R u43 Z487 43),(R u43 Z487 43)⟩,(R u71 Z1155 71),Z1889,(R u56 Z2648 56)⟩,⟨⟨(R u70 Z661 70),Z3964,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1407,(R u121 Z2107 121),(R u56 Z2768 56)⟩,⟨⟨(R u65 Z830 65),Z4069,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1570,(R Z2377 u106 106),(R (R Z3050 u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z898,Z4097,Z898,Z898⟩,(R (R (R Z1613 u30 30) u64 64) u160 160),(R u43 Z2401 43)⟩,⟨⟨(R u71 Z309 71),Z3471,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1043,Z1778,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3897,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u57 Z1232 57),(R u70 Z1941 70),Z2677⟩,⟨⟨(R Z709 u143 143),Z3990,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1468,(R (R Z2298 u41 41) u173 173),(R u56 Z2812 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3293,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z928,Z4140,Z928,Z928⟩,Z1640,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨(R u1 Z370 1),Z3524,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u94 (R u70 Z1091 70) 94),Z1827,Z2594⟩,⟨⟨Z581,Z3923,Z581,Z581⟩,(R (R Z1347 u59 59) u155 155),(R u7 Z1977 7),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z749,Z4014,Z749,Z749⟩,(R u94 (R u90 Z1525 90) 94),(R Z2327 u125 125),Z2847⟩⟩,⟨⟨⟨Z188,Z3328,Z188,Z188⟩,Z957,(R u65 Z1685 65),Z2483⟩,⟨⟨(R u42 Z434 42),Z3641,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u7 Z1127 7),Z1860,Z2630⟩,⟨⟨Z625,Z3944,Z625,Z625⟩,Z1383,Z2022,(R u56 Z2755 56)⟩,⟨⟨Z786,Z4036,Z786,Z786⟩,Z1549,Z2345,(R (R (R u56 Z2883 56) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3412,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1000,Z1742,(R u121 Z2516 121)⟩,⟨⟨Z501,Z3746,Z501,Z501⟩,Z1168,(R Z1900 u69 69),(R u60 (R u56 Z2652 56) 60)⟩,⟨⟨(R u70 Z670 70),Z3968,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u90 Z1415 90),(R (R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58) u170 170),Z2784⟩,⟨⟨Z845,Z4075,Z845,Z845⟩,Z1575,Z2382,(R (R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3245,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z903,Z4105,Z903,Z903⟩,(R u94 Z1617 94),Z2412⟩,⟨⟨(R u71 Z313 71),Z3489,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1053 u69 69),(R Z1797 u107 107),Z2568⟩,⟨⟨Z557,Z3902,Z557,Z557⟩,(R u94 (R u90 Z1306 90) 94),(R u70 Z1949 70),(R (R Z2695 u120 120) u124 124)⟩,⟨⟨(R u71 Z721 71),Z3998,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u94 Z1510 94),Z2303,Z2817⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3311 u120 120) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z935,Z4146,Z935,Z935⟩,(R u1 Z1653 1),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨(R u1 Z382 1),Z3557,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u70 Z1099 70),Z1836,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z596,Z3927,Z596,Z596⟩,Z1355,(R u71 Z1994 71),Z2730⟩,⟨⟨Z758,Z4019,Z758,Z758⟩,Z1535,Z2331,(R Z2854 u120 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3372,(R u6 Z256 6),(R u6 Z256 6)⟩,(R Z974 u148 148),(R u42 Z1698 42),Z2487⟩,⟨⟨(R u90 Z459 90),Z3651,(R u90 Z459 90),(R u90 Z459 90)⟩,(R u71 Z1139 71),(R Z1875 u5 5),Z2640⟩,⟨⟨Z633,Z3951,Z633,Z633⟩,(R u60 Z1393 60),Z2033,Z2759⟩,⟨⟨(R u1 Z798 1),Z4042,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1555,Z2357,(R (R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3420,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,Z1004,Z1746,(R u121 Z2525 121)⟩,⟨⟨(R Z522 u107 107),Z3756,(R Z522 u107 107),(R Z522 u107 107)⟩,(R u56 Z1176 56),(R u6 Z1912 6),(R u60 Z2656 60)⟩,⟨⟨(R u94 (R u70 Z679 70) 94),Z3976,(R u94 (R u70 Z679 70) 94),(R u94 (R u70 Z679 70) 94)⟩,Z1439,(R u43 Z2188 43),Z2788⟩,⟨⟨(R Z866 u26 26),Z4081,(R Z866 u26 26),(R Z866 u26 26)⟩,Z1581,Z2386,Z3198⟩⟩⟩,⟨⟨⟨⟨Z35,Z3255,Z35,Z35⟩,⟨Z911,Z4111,Z911,Z911⟩,Z1622,Z2424⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3500,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u6 Z1060 6),Z1803,Z2579⟩,⟨⟨Z572,Z3910,Z572,Z572⟩,Z1322,Z1958,Z2701⟩,⟨⟨(R u71 Z729 71),Z4002,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u94 (R u90 Z1514 90) 94),Z2309,Z2821⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3317,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z945,Z4152,Z945,Z945⟩,(R u65 Z1670 65),Z2470⟩,⟨⟨(R u65 Z403 65),Z3586,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1110,Z1842,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z609,Z3935,Z609,Z609⟩,(R Z1370 u89 89),(R u71 Z2002 71),Z2742⟩,⟨⟨Z769,Z4025,Z769,Z769⟩,Z1539,(R u42 Z2335 42),(R u56 Z2862 56)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3378,(R u6 Z262 6),(R u6 Z262 6)⟩,Z978,(R u42 Z1707 42),(R u57 Z2496 57)⟩,⟨⟨(R u43 Z478 43),Z3668,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u71 Z1148 71),Z1881,Z2644⟩,⟨⟨(R u6 Z644 6),Z3956,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u90 Z1402 90),Z2048,(R u56 Z2764 56)⟩,⟨⟨(R u1 Z808 1),Z4063,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1565,Z2365,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3427,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1025 u5 5),Z1752,(R u121 Z2532 121)⟩,⟨⟨Z529,Z3817,Z529,Z529⟩,Z1190,(R u6 Z1920 6),(R u56 Z2660 56)⟩,⟨⟨(R u7 Z694 7),Z3980,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R (R Z1450 u30 30) u61 61) u157 157),(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),(R Z2803 u120 120)⟩,⟨⟨(R u90 Z876 90),Z4085,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1585,Z2390,(R (R Z3205 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u90 Z886 90),Z4094,(R u90 Z886 90),(R u90 Z886 90)⟩,(R (R (R Z1610 u30 30) u64 64) u160 160),Z2396⟩,⟨⟨(R u71 Z302 71),Z3446,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1037,Z1769,Z2551⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3866,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R Z1215 u120 120),(R u70 Z1935 70),(R u56 Z2666 56)⟩,⟨⟨(R u7 Z703 7),Z3987,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u94 Z1456 94),(R (R Z2274 u107 107) u124 124),(R u56 Z2809 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3260 u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z924,Z4135,Z924,Z924⟩,(R u94 Z1629 94),Z2437⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3519,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u6 Z1076 6),(R (R Z1824 u44 44) u164 164),(R Z2591 u122 122)⟩,⟨⟨Z578,Z3916,Z578,Z578⟩,(R (R Z1344 u59 59) u155 155),(R u7 Z1971 7),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z742,Z4011,Z742,Z742⟩,(R u94 (R u90 Z1520 90) 94),(R Z2323 u125 125),Z2844⟩⟩,⟨⟨⟨Z163,Z3323,Z163,Z163⟩,⟨Z951,Z4161,Z951,Z951⟩,(R u65 Z1681 65),Z2480⟩,⟨⟨Z421,Z3613,Z421,Z421⟩,(R u7 Z1122 7),Z1850,Z2627⟩,⟨⟨Z618,Z3940,Z618,Z618⟩,Z1380,Z2016,(R Z2752 u125 125)⟩,⟨⟨Z778,Z4033,Z778,Z778⟩,Z1545,(R u42 Z2341 42),(R u56 Z2875 56)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3386,(R u70 Z273 70),(R u70 Z273 70)⟩,Z992,Z1725,(R u57 Z2505 57)⟩,⟨⟨(R u43 Z490 43),Z3696,(R u43 Z490 43),(R u43 Z490 43)⟩,(R u71 Z1156 71),Z1890,(R u60 Z2649 60)⟩,⟨⟨(R u70 Z664 70),Z3965,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1409,(R u121 Z2109 121),Z2770⟩,⟨⟨(R u65 Z834 65),Z4070,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1571,(R Z2378 u106 106),Z3158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3242,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z899,Z4100,Z899,Z899⟩,(R u94 Z1614 94),Z2406⟩,⟨⟨(R u71 Z310 71),Z3472,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1045,Z1784,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z554,Z3898,Z554,Z554⟩,(R u57 Z1234 57),(R u70 Z1944 70),Z2683⟩,⟨⟨(R u71 Z714 71),Z3991,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1480 u89 89) u125 125),(R (R (R Z2299 u41 41) u61 61) u173 173),(R u56 Z2813 56)⟩⟩,⟨⟨⟨Z88,Z3294,Z88,Z88⟩,⟨Z929,Z4141,Z929,Z929⟩,(R u1 Z1644 1),(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨(R u1 Z373 1),Z3546,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1093 70),Z1828,Z2606⟩,⟨⟨Z586,Z3924,Z586,Z586⟩,(R (R Z1348 u59 59) u155 155),(R u7 Z1978 7),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z751,Z4015,Z751,Z751⟩,(R u94 (R u90 Z1526 90) 94),(R Z2328 u125 125),Z2849⟩⟩,⟨⟨⟨Z189,Z3351,Z189,Z189⟩,Z962,Z1687,Z2484⟩,⟨⟨(R Z442 u26 26),Z3642,(R Z442 u26 26),(R Z442 u26 26)⟩,(R u7 Z1129 7),Z1866,Z2633⟩,⟨⟨(R Z627 u69 69),Z3946,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u60 Z1384 60),(R u56 Z2023 56),(R u56 Z2756 56)⟩,⟨⟨Z789,Z4039,Z789,Z789⟩,Z1550,(R u42 Z2346 42),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3413,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1001,(R Z1743 u106 106),(R u121 Z2519 121)⟩,⟨⟨Z503,Z3749,Z503,Z503⟩,(R u56 Z1170 56),(R Z1901 u69 69),(R u56 Z2653 56)⟩,⟨⟨(R u94 (R u70 Z673 70) 94),Z3969,(R u94 (R u70 Z673 70) 94),(R u94 (R u70 Z673 70) 94)⟩,Z1418,(R (R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58) u170 170),Z2785⟩,⟨⟨Z849,Z4076,Z849,Z849⟩,Z1576,(R u43 Z2383 43),(R (R (R (R Z3182 u30 30) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3246,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z905,Z4106,Z905,Z905⟩,Z1619,Z2416⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3491,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1054 u69 69),(R Z1798 u107 107),Z2570⟩,⟨⟨Z563,Z3904,Z563,Z563⟩,(R u94 (R u90 Z1307 90) 94),(R u70 Z1950 70),(R (R Z2698 u120 120) u124 124)⟩,⟨⟨(R u71 Z723 71),Z3999,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u94 Z1511 94),Z2304,Z2818⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3312 u120 120) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z937,Z4147,Z937,Z937⟩,(R u1 Z1656 1),Z2462⟩,⟨⟨(R (R Z391 u41 41) u137 137),Z3560,(R (R Z391 u41 41) u137 137),(R (R Z391 u41 41) u137 137)⟩,(R u94 (R u70 Z1100 70) 94),Z1837,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z599,Z3928,Z599,Z599⟩,Z1365,(R u71 Z1997 71),Z2732⟩,⟨⟨Z760,Z4020,Z760,Z760⟩,Z1536,Z2332,(R Z2855 u120 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3373,(R u6 Z257 6),(R u6 Z257 6)⟩,(R Z975 u148 148),(R u42 Z1701 42),Z2488⟩,⟨⟨(R Z469 u106 106),Z3661,(R Z469 u106 106),(R Z469 u106 106)⟩,(R u71 Z1142 71),(R Z1876 u5 5),Z2641⟩,⟨⟨(R u6 Z635 6),Z3952,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u60 Z1394 60),Z2038,Z2760⟩,⟨⟨(R u1 Z800 1),Z4043,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1560,Z2358,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3422,(R u7 Z285 7),(R u7 Z285 7)⟩,Z1013,(R u43 Z1748 43),(R u121 Z2528 121)⟩,⟨⟨(R Z526 u107 107),Z3757,(R Z526 u107 107),(R Z526 u107 107)⟩,(R u56 Z1178 56),(R u6 Z1914 6),Z2657⟩,⟨⟨Z686,Z3977,Z686,Z686⟩,Z1440,(R (R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59) u171 171),Z2796⟩,⟨⟨(R Z870 u26 26),Z4082,(R Z870 u26 26),(R Z870 u26 26)⟩,Z1582,(R u43 Z2387 43),(R u94 Z3199 94)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3256,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z913,Z4112,Z913,Z913⟩,Z1623,(R Z2430 u107 107)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3501,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u6 Z1063 6),Z1812,Z2580⟩,⟨⟨Z574,Z3911,Z574,Z574⟩,Z1333,(R u7 Z1962 7),Z2703⟩,⟨⟨(R u71 Z730 71),Z4003,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u94 Z1516 94),Z2313,Z2823⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3318,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z947,Z4153,Z947,Z947⟩,(R u65 Z1673 65),Z2471⟩,⟨⟨(R u65 Z405 65),Z3606,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1113 7),Z1846,Z2623⟩,⟨⟨Z610,Z3936,Z610,Z610⟩,(R Z1371 u89 89),(R u71 Z2003 71),(R Z2747 u125 125)⟩,⟨⟨Z771,Z4026,Z771,Z771⟩,Z1540,(R u42 Z2336 42),(R u56 Z2863 56)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3380,(R u6 Z263 6),(R u6 Z263 6)⟩,Z980,(R u42 Z1710 42),(R u57 Z2497 57)⟩,⟨⟨Z480,Z3670,Z480,Z480⟩,(R u71 Z1150 71),Z1883,Z2645⟩,⟨⟨(R u6 Z648 6),Z3961,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u90 Z1403 90),(R Z2060 u120 120),(R u56 Z2765 56)⟩,⟨⟨(R u1 Z811 1),Z4064,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1566,Z2369,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3430,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1027 u5 5),(R u43 Z1754 43),Z2537⟩,⟨⟨Z530,Z3820,Z530,Z530⟩,Z1194,(R u6 Z1921 6),(R u60 Z2661 60)⟩,⟨⟨(R u7 Z695 7),Z3981,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R (R Z1451 u30 30) u61 61) u157 157),Z2267,(R Z2805 u120 120)⟩,⟨⟨Z878,Z4088,Z878,Z878⟩,Z1586,Z2392,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3235 u61 61) u64 64) u191 191),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z889 90),Z4095,(R u90 Z889 90),(R u90 Z889 90)⟩,(R (R (R Z1611 u30 30) u64 64) u160 160),Z2398⟩,⟨⟨(R u71 Z303 71),Z3469,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1039,Z1773,Z2553⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3868,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u57 Z1229 57),(R u70 Z1938 70),(R u60 Z2667 60)⟩,⟨⟨(R u7 Z704 7),Z3988,(R u7 Z704 7),(R u7 Z704 7)⟩,(R u94 Z1457 94),Z2276,(R u56 Z2810 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z3261 u125 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z925,Z4138,Z925,Z925⟩,Z1633,Z2444⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3521,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u70 Z1086 70),(R (R Z1825 u44 44) u164 164),(R Z2592 u122 122)⟩,⟨⟨Z579,Z3921,Z579,Z579⟩,(R (R Z1345 u59 59) u155 155),(R u7 Z1973 7),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z745,Z4012,Z745,Z745⟩,(R u94 Z1522 94),(R Z2325 u125 125),Z2845⟩⟩,⟨⟨⟨Z164,Z3325,Z164,Z164⟩,⟨Z952,Z4167,Z952,Z952⟩,(R u65 Z1682 65),Z2481⟩,⟨⟨(R u42 Z425 42),Z3632,(R u42 Z425 42),(R u42 Z425 42)⟩,(R u7 Z1124 7),Z1851,Z2628⟩,⟨⟨Z619,Z3941,Z619,Z619⟩,Z1381,(R u56 Z2017 56),Z2753⟩,⟨⟨Z781,Z4034,Z781,Z781⟩,Z1546,(R u42 Z2342 42),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3388,(R u70 Z274 70),(R u70 Z274 70)⟩,Z998,Z1731,(R u57 Z2506 57)⟩,⟨⟨(R u43 Z493 43),Z3742,(R u43 Z493 43),(R u43 Z493 43)⟩,Z1158,Z1892,Z2650⟩,⟨⟨(R u94 (R u70 Z667 70) 94),Z3966,(R u94 (R u70 Z667 70) 94),(R u94 (R u70 Z667 70) 94)⟩,(R u90 Z1412 90),(R (R Z2112 u106 106) u107 107),Z2771⟩,⟨⟨(R u65 Z837 65),Z4071,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1572,(R Z2380 u106 106),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3243,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z900,Z4101,Z900,Z900⟩,(R u94 Z1615 94),Z2410⟩,⟨⟨(R u71 Z311 71),Z3475,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1048,(R Z1794 u107 107),(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z555,Z3900,Z555,Z555⟩,(R u57 Z1235 57),(R u70 Z1946 70),Z2689⟩,⟨⟨(R u71 Z717 71),Z3992,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u94 (R u90 Z1508 90) 94),(R (R (R Z2301 u41 41) u61 61) u173 173),(R u56 Z2814 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3300,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z931,Z4142,Z931,Z931⟩,(R u1 Z1647 1),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u1 Z376 1),Z3550,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1095 70),Z1830,Z2610⟩,⟨⟨Z590,Z3925,Z590,Z590⟩,Z1353,(R u71 Z1988 71),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z752,Z4017,Z752,Z752⟩,(R u94 Z1531 94),Z2329,Z2850⟩⟩,⟨⟨⟨Z190,Z3352,Z190,Z190⟩,Z963,Z1693,Z2485⟩,⟨⟨(R u90 Z450 90),Z3644,(R u90 Z450 90),(R u90 Z450 90)⟩,(R u7 Z1130 7),Z1869,Z2638⟩,⟨⟨(R Z628 u69 69),Z3949,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u60 Z1385 60),(R u56 Z2025 56),(R u56 Z2757 56)⟩,⟨⟨Z792,Z4040,Z792,Z792⟩,Z1552,(R u42 Z2348 42),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3415,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1002,(R Z1744 u106 106),(R u121 Z2522 121)⟩,⟨⟨Z506,Z3750,Z506,Z506⟩,(R u56 Z1172 56),Z1905,(R u56 Z2654 56)⟩,⟨⟨(R u94 (R u70 Z676 70) 94),Z3970,(R u94 (R u70 Z676 70) 94),(R u94 (R u70 Z676 70) 94)⟩,(R Z1426 u124 124),(R (R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58) u170 170),Z2786⟩,⟨⟨Z852,Z4077,Z852,Z852⟩,Z1578,Z2384,(R (R (R (R Z3183 u30 30) u58 58) u61 61) u190 190)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3247,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z907,Z4107,Z907,Z907⟩,Z1620,Z2418⟩,⟨⟨Z315,Z3495,Z315,Z315⟩,(R Z1055 u69 69),Z1799,Z2571⟩,⟨⟨Z566,Z3906,Z566,Z566⟩,(R u94 (R u90 Z1312 90) 94),(R u70 Z1951 70),(R (R Z2699 u120 120) u124 124)⟩,⟨⟨(R u71 Z726 71),Z4000,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u94 (R u90 Z1512 90) 94),Z2306,Z2819⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z3315 u120 120) u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z939,Z4148,Z939,Z939⟩,(R u1 Z1659 1),Z2468⟩,⟨⟨(R u65 Z396 65),Z3581,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1102 70),Z1839,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R Z601 u5 5),Z3929,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1368,(R u71 Z1999 71),Z2736⟩,⟨⟨Z761,Z4023,Z761,Z761⟩,Z1537,Z2333,(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3375,(R u6 Z259 6),(R u6 Z259 6)⟩,(R Z976 u148 148),(R u42 Z1704 42),(R u57 Z2490 57)⟩,⟨⟨Z474,Z3663,Z474,Z474⟩,(R u71 Z1144 71),Z1879,Z2642⟩,⟨⟨(R u6 Z638 6),Z3953,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u60 Z1395 60),Z2039,Z2761⟩,⟨⟨(R u1 Z804 1),Z4046,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1561,Z2359,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3424,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1019,Z1749,(R u121 Z2529 121)⟩,⟨⟨Z527,Z3773,Z527,Z527⟩,(R u56 Z1181 56),(R u6 Z1915 6),(R u60 (R u56 Z2658 56) 60)⟩,⟨⟨(R u7 Z688 7),Z3978,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1445,(R (R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59) u171 171),Z2797⟩,⟨⟨(R u90 Z873 90),Z4083,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1583,(R u43 Z2388 43),(R u94 Z3200 94)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3257,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z916,Z4132,Z916,Z916⟩,(R u94 Z1626 94),(R Z2433 u107 107)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3505,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u6 Z1067 6),Z1818,Z2583⟩,⟨⟨Z575,Z3912,Z575,Z575⟩,Z1334,(R u7 Z1965 7),Z2704⟩,⟨⟨(R u71 Z732 71),Z4004,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u94 Z1517 94),Z2315,Z2824⟩⟩,⟨⟨⟨Z141,Z3319,Z141,Z141⟩,⟨Z948,Z4156,Z948,Z948⟩,(R u65 Z1675 65),Z2473⟩,⟨⟨(R u65 Z409 65),Z3608,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u7 Z1116 7),Z1847,Z2624⟩,⟨⟨Z612,Z3937,Z612,Z612⟩,(R Z1372 u89 89),(R u71 Z2004 71),(R Z2748 u125 125)⟩,⟨⟨Z772,Z4027,Z772,Z772⟩,Z1541,Z2337,(R u56 Z2866 56)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3382,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z981,Z1716,(R u57 Z2499 57)⟩,⟨⟨(R u43 Z481 43),Z3689,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u71 Z1152 71),Z1884,Z2646⟩,⟨⟨(R u6 Z651 6),Z3962,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u90 Z1404 90),(R Z2061 u120 120),(R u56 Z2766 56)⟩,⟨⟨(R u65 Z821 65),Z4065,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1567,Z2371,(R u121 Z3038 121)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3441,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1032,(R u43 Z1757 43),Z2541⟩,⟨⟨Z532,Z3823,Z532,Z532⟩,Z1200,(R u6 Z1923 6),(R u60 Z2662 60)⟩,⟨⟨(R u7 Z697 7),Z3982,(R u7 Z697 7),(R u7 Z697 7)⟩,(R (R (R Z1452 u30 30) u61 61) u157 157),(R (R (R Z2270 u106 106) u107 107) u124 124),Z2806⟩,⟨⟨(R u90 Z880 90),Z4089,(R u90 Z880 90),(R u90 Z880 90)⟩,Z1587,(R u43 Z2393 43),Z3231⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438095 ok2438095)
