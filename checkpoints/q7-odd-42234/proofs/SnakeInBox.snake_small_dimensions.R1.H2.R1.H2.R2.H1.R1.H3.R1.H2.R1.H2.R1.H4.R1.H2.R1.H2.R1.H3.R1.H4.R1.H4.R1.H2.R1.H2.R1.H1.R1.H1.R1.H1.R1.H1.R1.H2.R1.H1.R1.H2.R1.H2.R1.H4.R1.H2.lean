import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2471334 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 62129856716849) (lf 155653) (lf 155653)) (node (lf 2885984291) (lf 17046757502) (lf 2885984291) (lf 2885984291)) (lf 139100906021037) (lf 16711885015)) (node (node (lf 647199) (lf 69826371108926) (lf 647199) (lf 647199)) (node (lf 8560081976655523119240) (lf 126456320278586) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 14161584323) (lf 8523604059)) (node (node (lf 117110136348821) (lf 3178789) (lf 117110136348821) (lf 117110136348821)) (lf 11879702697) (lf 1486230763086635074) (lf 125909316706469)) (node (node (lf 120409073885339) (lf 3219847) (lf 120409073885339) (lf 120409073885339)) (lf 8120639541) (lf 1728595) (lf 130857723248810))) (node (node (node (lf 73733) (lf 141303419314353) (lf 73733) (lf 73733)) (node (lf 88253503491431971867082756) (lf 15302008932) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 8523341871) (lf 122610379350227)) (node (node (lf 401425) (lf 17249067257) (lf 401425) (lf 401425)) (node (lf 7315234859) (lf 131955757547606) (lf 7315234859) (lf 7315234859)) (lf 15369543875) (lf 140202699612375)) (node (node (lf 118208171548823) (lf 3178813) (lf 118208171548823) (lf 118208171548823)) (lf 3959840803) (lf 5436448837) (lf 60480052543558)) (node (node (lf 4093911069) (lf 12483338298) (lf 4093911069) (lf 4093911069)) (lf 16711622809) (lf 14430134467) (lf 16175177957))) (node (node (node (lf 1630343) (lf 2039929) (lf 1630343) (lf 1630343)) (node (lf 56628003266595) (lf 119856968712216) (lf 56628003266595) (lf 56628003266595)) (lf 12819308705) (lf 6241869909)) (node (node (lf 3025491222364862709779) (lf 3178761) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 8707709976289488486564) (lf 136354877866086) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14430036163) (lf 51683221176352)) (node (node (lf 252219172996677640) (lf 3227975) (lf 252219172996677640) (lf 252219172996677640)) (lf 252230719546621972) (lf 8707854109071898132676) (lf 132506789404901)) (node (node (lf 1302559) (lf 16912523388) (lf 1302559) (lf 1302559)) (lf 103916399648939) (lf 117112149942421) (lf 9298240007367613317292))) (node (node (node (lf 1417361) (lf 68726725247036) (lf 1417361) (lf 1417361)) (node (lf 97318121824421) (lf 138549740404776) (lf 97318121824421) (lf 97318121824421)) (lf 1153025970829459616) (lf 105181121517887267174711324)) (node (node (lf 46732801122323) (lf 3195157) (lf 46732801122323) (lf 46732801122323)) (lf 11745452199) (lf 15638143175) (lf 15504007363)) (node (node (lf 7969822190145161576596) (lf 3318163) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 846777897163456660) (lf 13893198023) (lf 16712081641)) (node (node (lf 12819095707) (lf 14228185172) (lf 12819095707) (lf 12819095707)) (lf 68723570860077) (lf 51682885648454) (lf 140203907735783)))) (node (node (node (node (lf 548871) (lf 508967238280806448) (lf 548871) (lf 548871)) (node (lf 6644129827) (lf 11275477032) (lf 6644129827) (lf 6644129827)) (lf 16980091061) (lf 14564368537)) (node (node (lf 1433745) (lf 141304358887615) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 139650460008506) (lf 1400875) (lf 1400875)) (lf 15235342531) (lf 6376054815)) (node (node (lf 1237015) (lf 3211559) (lf 1237015) (lf 1237015)) (lf 132503030833321) (lf 13893214411) (lf 130307497435301)) (node (node (lf 120409073868947) (lf 1106053) (lf 120409073868947) (lf 120409073868947)) (lf 31339638497305) (lf 5704933395) (lf 130857051963562))) (node (node (node (lf 1122437) (lf 8892402629997261095088) (lf 1122437) (lf 1122437)) (node (lf 125906229469349) (lf 16107315312) (lf 125906229469349) (lf 125906229469349)) (lf 12819325087) (lf 121510733439131)) (node (node (lf 1450129) (lf 17249050865) (lf 1450129) (lf 1450129)) (node (lf 4094009381) (lf 125358956118106) (lf 4094009381) (lf 4094009381)) (lf 14295867589) (lf 140202699579599)) (node (node (lf 963857191877664902) (lf 3211583) (lf 963857191877664902) (lf 963857191877664902)) (lf 12550824083) (lf 7315497029) (lf 131407277777123)) (node (node (lf 6241624093) (lf 14362386518) (lf 6241624093) (lf 6241624093)) (lf 34638710399019) (lf 8043744303020015894674) (lf 16980484325))) (node (node (node (lf 11342651529) (lf 140754200363224) (lf 11342651529) (lf 11342651529)) (node (lf 127005338443943) (lf 136349643374616) (lf 127005338443943) (lf 127005338443943)) (lf 17248542881) (lf 51133398294605)) (node (node (lf 14161191059) (lf 3195149) (lf 14161191059) (lf 14161191059)) (node (lf 7449485359) (lf 138554572243056) (lf 7449485359) (lf 7449485359)) (lf 15503909063) (lf 6174670880)) (node (node (lf 119307280507029) (lf 3244363) (lf 119307280507029) (lf 119307280507029)) (lf 101716973740181) (lf 6376005711) (lf 136905372803303)) (node (node (lf 6375612447) (lf 1187847) (lf 6375612447) (lf 6375612447)) (lf 105015911276699) (lf 121510330671253) (lf 62129856897071))) (node (node (node (lf 1679493) (lf 139104127525053) (lf 1679493) (lf 1679493)) (node (lf 101716705222823) (lf 117659824472116) (lf 101716705222823) (lf 101716705222823)) (lf 1597507) (lf 139103053766861)) (node (node (lf 46732801187861) (lf 3211543) (lf 46732801187861) (lf 46732801187861)) (lf 16040452263) (lf 15638143173) (lf 59930162520101)) (node (node (lf 1269787) (lf 3309923) (lf 1269787) (lf 1269787)) (lf 4228276263) (lf 16040714439) (lf 9150666052579048063144)) (node (node (lf 14966841503) (lf 14630838362) (lf 14966841503) (lf 14966841503)) (lf 11658617006051033448476) (lf 119311441748167) (lf 140203907735727)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507192107185) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528088969251) (lf 12483436602) (lf 55528088969251) (lf 55528088969251)) (lf 139100905971869) (lf 1794139)) (node (node (lf 1695879) (lf 140754603065534) (lf 1695879) (lf 1695879)) (node (lf 102816082665643) (lf 126458065109076) (lf 102816082665643) (lf 102816082665643)) (lf 46734412128323) (lf 69825364451415)) (node (node (lf 47830836387863) (lf 3195179) (lf 47830836387863) (lf 47830836387863)) (lf 1466419) (lf 120410416439491) (lf 1044961022799544484)) (node (node (lf 981886983818403986) (lf 1187973) (lf 981886983818403986) (lf 981886983818403986)) (lf 12416622761) (lf 6107586627) (lf 62129722662957))) (node (node (node (lf 1105927) (lf 811091) (lf 1105927) (lf 1105927)) (node (lf 1026919682362613892) (lf 16912621692) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 140200551866543) (lf 122610245001371)) (node (node (lf 1812111379) (lf 3187075) (lf 1812111379) (lf 1812111379)) (node (lf 11611234469) (lf 138553095848026) (lf 11611234469) (lf 11611234469)) (lf 8412670172895966150788) (lf 1144036915530088606)) (node (node (lf 13745439023113) (lf 3350935) (lf 13745439023113) (lf 13745439023113)) (lf 33538661834773) (lf 14832738507) (lf 127008828350631)) (node (node (lf 14832345243) (lf 15301910628) (lf 14832345243) (lf 14832345243)) (lf 34638576115739) (lf 46734814781461) (lf 16980484269))) (node (node (node (lf 630801) (lf 1153058409375531192) (lf 630801) (lf 630801)) (node (lf 1384489) (lf 102265856147496) (lf 1384489) (lf 1384489)) (lf 17248526513) (lf 68725718605853)) (node (node (lf 12013756563) (lf 3326221) (lf 12013756563) (lf 12013756563)) (node (lf 4228243495) (lf 139654889193596) (lf 4228243495) (lf 4228243495)) (lf 127008023109831) (lf 6778806307)) (node (node (lf 119309428007063) (lf 3211601) (lf 119309428007063) (lf 119309428007063)) (lf 103916265447573) (lf 7449731147) (lf 136904835915945)) (node (node (lf 4228112407) (lf 10201653272) (lf 4228112407) (lf 4228112407)) (lf 855787295844221082) (lf 972894631594852500) (lf 69826438291503))) (node (node (node (lf 918828892453732484) (lf 1153060608667254972) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289445) (lf 131953475846196) (lf 128104984289445) (lf 128104984289445)) (lf 6644342851) (lf 1135028616763703500)) (node (node (lf 99516071190675) (lf 3195163) (lf 99516071190675) (lf 99516071190675)) (lf 62125695688745) (lf 15638143113) (lf 59380406698020)) (node (node (lf 50031738707987) (lf 3162479) (lf 50031738707987) (lf 50031738707987)) (lf 34088618967078) (lf 5436465229) (lf 15906660555)) (node (node (lf 2214846489) (lf 15436144742) (lf 2214846489) (lf 2214846489)) (lf 11658900734476825231388) (lf 999917878962176198) (lf 17114718415)))) (node (node (node (node (lf 1597575) (lf 132507057856689) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 14362484822) (lf 29140078370853) (lf 29140078370853)) (lf 4228341791) (lf 423388948615282714)) (node (node (lf 927837191354318982) (lf 141304359002361) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102266259734699) (lf 139652204838996) (lf 102266259734699) (lf 102266259734699)) (lf 11953868503918561476612) (lf 69825364418639)) (node (node (lf 5838725143) (lf 3178801) (lf 5838725143) (lf 5838725143)) (lf 3557187603) (lf 981897982156300482) (lf 61029808365639)) (node (node (lf 1946378261) (lf 11275378728) (lf 1946378261) (lf 1946378261)) (lf 136901614280873) (lf 14698586323) (lf 68726792429613))) (node (node (node (lf 581639) (lf 1859795) (lf 581639) (lf 581639)) (node (lf 56627600613411) (lf 98966247473176) (lf 56627600613411) (lf 56627600613411)) (lf 12819341489) (lf 999920078253801626)) (node (node (lf 3422740499) (lf 3260675) (lf 3422740499) (lf 3422740499)) (node (lf 15906250925) (lf 136354743648356) (lf 15906250925) (lf 15906250925)) (lf 56630687948871) (lf 6376103969)) (node (node (lf 31338296188949) (lf 3293509) (lf 31338296188949) (lf 31338296188949)) (lf 33538661720085) (lf 15906513101) (lf 8781695141208057757862)) (node (node (lf 12684861589) (lf 16107217008) (lf 12684861589) (lf 12684861589)) (lf 270248416591036442) (lf 46734747664404) (lf 139104396091597))) (node (node (node (lf 630813) (lf 8389492828) (lf 630813) (lf 630813)) (node (lf 216195324652584968) (lf 125355600674856) (lf 216195324652584968) (lf 216195324652584968)) (lf 17248493729) (lf 8389369933)) (node (node (lf 29138736029715) (lf 3260687) (lf 29138736029715) (lf 29138736029715)) (lf 11879702699) (lf 15637995717) (lf 15504023779)) (node (node (lf 119307280490633) (lf 3342675) (lf 119307280490633) (lf 119307280490633)) (lf 846777897163571364) (lf 14027448523) (lf 132506789388457)) (node (node (lf 10805829783) (lf 12080701492) (lf 10805829783) (lf 10805829783)) (lf 1548349) (lf 52232641470535) (lf 16175194343))) (node (node (node (lf 253959) (lf 69826438225983) (lf 253959) (lf 253959)) (node (lf 128104984289417) (lf 116560715481146) (lf 128104984289417) (lf 128104984289417)) (lf 6644392003) (lf 1135028616360984732)) (node (node (lf 117110136283283) (lf 3211553) (lf 117110136283283) (lf 117110136283283)) (lf 11216124826914660876304) (lf 1044953874094915720) (lf 128108474425541)) (node (node (lf 102815008792731) (lf 3309935) (lf 102815008792731) (lf 102815008792731)) (lf 34088216215574) (lf 14027448525) (lf 16040878251)) (node (node (lf 10805829785) (lf 16644104312) (lf 10805829785) (lf 10805829785)) (lf 16980091067) (lf 999917328870719638) (lf 9372026984762097385646))))) (node (node (node (node (node (lf 286725) (lf 62129722499121) (lf 286725) (lf 286725)) (node (lf 3422855203) (lf 10200743953) (lf 3422855203) (lf 3422855203)) (lf 139100906021021) (lf 14564384921)) (node (node (lf 647215) (lf 69826371108926) (lf 647215) (lf 647215)) (node (lf 8560118005452542083208) (lf 131953878499386) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 15235326147) (lf 6376087583)) (node (node (lf 6641530511650192507012) (lf 3195173) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132503030849705) (lf 1486237360290627659) (lf 130307766132933)) (node (node (lf 102815008776339) (lf 57349) (lf 102815008776339) (lf 102815008776339)) (lf 3825541145) (lf 5839167571) (lf 1071986468854513834))) (node (node (node (lf 172037) (lf 132506789224625) (lf 172037) (lf 172037)) (node (lf 88255274378863047984037892) (lf 15435874321) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8523341855) (lf 122610379350219)) (node (node (lf 663569) (lf 17249067249) (lf 663569) (lf 663569)) (node (lf 3288703013) (lf 136353804124246) (lf 3288703013) (lf 3288703013)) (lf 117111747289283) (lf 122610245099679)) (node (node (lf 118208171532435) (lf 3195197) (lf 118208171532435) (lf 118208171532435)) (lf 3959840787) (lf 6241787981) (lf 60480052543526)) (node (node (lf 6241394717) (lf 14227767301) (lf 6241394717) (lf 6241394717)) (lf 136901614182553) (lf 14430134419) (lf 16980517101))) (node (node (node (lf 1122313) (lf 141303956185305) (lf 1122313) (lf 1122313)) (node (lf 6912532515) (lf 125354526933016) (lf 6912532515) (lf 6912532515)) (lf 17248542905) (lf 6241869901)) (node (node (lf 10134659219) (lf 3211529) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 138553901154406) (lf 1433647) (lf 1433647)) (lf 15503777987) (lf 6308986912)) (node (node (lf 88520954929301) (lf 3342663) (lf 88520954929301) (lf 88520954929301)) (lf 270245118056103956) (lf 1695823) (lf 136904835916005)) (node (node (lf 2214846491) (lf 17046683653) (lf 2214846491) (lf 2214846491)) (lf 103916399648923) (lf 121510599237829) (lf 1957999))) (node (node (node (lf 1679505) (lf 141304224653533) (lf 1679505) (lf 1679505)) (node (lf 101716168335525) (lf 139649252048936) (lf 101716168335525) (lf 101716168335525)) (lf 1153025970829394080) (lf 121510733455565)) (node (node (lf 29139004497941) (lf 3227925) (lf 29139004497941) (lf 29139004497941)) (lf 12819226795) (lf 14564253833) (lf 1859779)) (node (node (lf 7969822186296669536392) (lf 3342687) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3825623063) (lf 14966972619) (lf 136905372803241)) (node (node (lf 14966579355) (lf 14362001415) (lf 14966579355) (lf 14966579355)) (lf 68723570860061) (lf 51682885648406) (lf 132507192058063)))) (node (node (node (node (lf 286739) (lf 62129789599792) (lf 286739) (lf 286739)) (node (lf 3615787041520735256611) (lf 12080021521) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 16980091053) (lf 136903762026649)) (node (node (lf 1695889) (lf 141304358756543) (lf 1695889) (lf 1695889)) (node (lf 32438613270563) (lf 117661971955796) (lf 32438613270563) (lf 32438613270563)) (lf 15235375299) (lf 8523604047)) (node (node (lf 1677910035) (lf 3227943) (lf 1677910035) (lf 1677910035)) (lf 16174686381) (lf 120410282221763) (lf 1062977070778040516)) (node (node (lf 837756402579759250) (lf 139269) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524279119913) (lf 6107619411) (lf 1941613))) (node (node (node (lf 1220741) (lf 9445818464107209818288) (lf 1220741) (lf 1220741)) (node (lf 125906229502117) (lf 16643981329) (lf 125906229502117) (lf 125906229502117)) (lf 17114325179) (lf 121510733373595)) (node (node (lf 1712273) (lf 17249018097) (lf 1712273) (lf 1712273)) (node (lf 7315234853) (lf 126458467762266) (lf 7315234853) (lf 7315234853)) (lf 15369609413) (lf 140202699579551)) (node (node (lf 963857191810515078) (lf 3244351) (lf 963857191810515078) (lf 963857191810515078)) (lf 102266662445202) (lf 7315628109) (lf 128108608643271)) (node (node (lf 10805813403) (lf 14630469637) (lf 10805813403) (lf 10805813403)) (lf 34638710399003) (lf 1744981) (lf 15906676941))) (node (node (node (lf 6198790635083801870468) (lf 140754200363192) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 95668787273862) (lf 138548666662936) (lf 95668787273862) (lf 95668787273862)) (lf 12685090993) (lf 68725718605909)) (node (node (lf 10403111059) (lf 3244301) (lf 10403111059) (lf 10403111059)) (node (lf 3154468903) (lf 139654083887216) (lf 3154468903) (lf 3154468903)) (lf 118211393151171) (lf 1859683)) (node (node (lf 88520954929289) (lf 3260747) (lf 88520954929289) (lf 88520954929289)) (lf 103915996995749) (lf 7449747535) (lf 16175145191)) (node (node (lf 2080595991) (lf 1105937) (lf 2080595991) (lf 2080595991)) (lf 105015911211163) (lf 990910679573217476) (lf 69826572574799))) (node (node (node (lf 1417373) (lf 140754468831452) (lf 1417373) (lf 1417373)) (node (lf 128104984289447) (lf 119858847760436) (lf 128104984289447) (lf 128104984289447)) (lf 4765294659) (lf 139103053766813)) (node (node (lf 83417800140907063963435012) (lf 3227927) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16040583343) (lf 14564237449) (lf 55531981545509)) (node (node (lf 32437539397651) (lf 3178861) (lf 32437539397651) (lf 32437539397651)) (lf 4228276247) (lf 16040845519) (lf 16040960227)) (node (node (lf 8191210140627843104918) (lf 15301640199) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 11658900734477227950124) (lf 122610110881991) (lf 17114718439)))) (node (node (node (node (lf 1204357) (lf 141303419363561) (lf 1204357) (lf 1204357)) (node (lf 29140078338083) (lf 14227767313) (lf 29140078338083) (lf 29140078338083)) (lf 9298010295745849426076) (lf 51133398278171)) (node (node (lf 1433759) (lf 140754602934462) (lf 1433759) (lf 1433759)) (node (lf 11745468587) (lf 131955623329876) (lf 11745468587) (lf 11745468587)) (lf 55530505150531) (lf 52232909938719)) (node (node (lf 5838675991) (lf 3244331) (lf 5838675991) (lf 5838675991)) (lf 434227) (lf 13893198019) (lf 1062975421309026468)) (node (node (lf 981886983952621714) (lf 10200743941) (lf 981886983952621714) (lf 981886983952621714)) (lf 12416622745) (lf 6107586579) (lf 68727060930637))) (node (node (node (lf 73735) (lf 811059) (lf 73735) (lf 73735)) (node (lf 1026919682631049348) (lf 17046683665) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 140200551866527) (lf 120410684874907)) (node (node (lf 3422724115) (lf 3195139) (lf 3422724115) (lf 3422724115)) (node (lf 12684992683) (lf 139652607492186) (lf 12684992683) (lf 12684992683)) (lf 1630279) (lf 1144036915530023070)) (node (node (lf 18143619768329) (lf 3178821) (lf 18143619768329) (lf 18143619768329)) (lf 29140480991253) (lf 15906480331) (lf 131407143297191)) (node (node (lf 10805813397) (lf 15435874309) (lf 10805813397) (lf 10805813397)) (lf 279256166205636650) (lf 51132995510293) (lf 139104396091621))) (node (node (node (lf 237573) (lf 1153058409375531192) (lf 237573) (lf 237573)) (node (lf 26940786663461) (lf 116559507521576) (lf 26940786663461) (lf 26940786663461)) (lf 17248526497) (lf 6241820749)) (node (node (lf 14161240211) (lf 3162383) (lf 14161240211) (lf 14161240211)) (lf 7449468967) (lf 8486466157489704943750) (lf 6913024067)) (node (node (lf 88520954912905) (lf 3342673) (lf 88520954912905) (lf 88520954912905)) (lf 101716973625493) (lf 6375989319) (lf 15638257833)) (node (node (lf 6375596055) (lf 11274616839) (lf 6375596055) (lf 6375596055)) (lf 855787295844155546) (lf 990909030104334484) (lf 13503521126143398363182))) (node (node (node (lf 253969) (lf 139104060407996) (lf 253969) (lf 253969)) (node (lf 101716168319113) (lf 136351522422836) (lf 101716168319113) (lf 101716168319113)) (lf 5033746499) (lf 995415378645057692)) (node (node (lf 117108257235091) (lf 3244315) (lf 117108257235091) (lf 117108257235091)) (lf 62125695672361) (lf 1044953874766020804) (lf 55531914428452)) (node (node (lf 10404224882845128286226) (lf 3211631) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34088618967062) (lf 7583965263) (lf 15906660523)) (node (node (lf 2214830105) (lf 16107044871) (lf 2214830105) (lf 2214830105)) (lf 12685107381) (lf 999917878962176150) (lf 17114718383)))) (node (node (node (node (lf 1597587) (lf 141303419347153) (lf 1597587) (lf 1597587)) (node (lf 55528357437477) (lf 14630469649) (lf 55528357437477) (lf 55528357437477)) (lf 8523341883) (lf 423388948615217178)) (node (node (lf 1187857) (lf 141304359002353) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 119861129461846) (lf 1417261) (lf 1417261)) (lf 11953940561512599404548) (lf 69825364418591)) (node (node (lf 84023517438318590189256710) (lf 3211569) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 483379) (lf 1679437) (lf 61029808365607)) (node (node (lf 4093878299) (lf 12080021509) (lf 4093878299) (lf 4093878299)) (lf 136901614280857) (lf 14295916739) (lf 13429734148748914294828))) (node (node (node (lf 1122439) (lf 1859763) (lf 1122439) (lf 1122439)) (node (lf 3154452519) (lf 102264782405656) (lf 3154452519) (lf 3154452519)) (lf 12819341473) (lf 990912328639266970)) (node (node (lf 5570224147) (lf 3285391) (lf 5570224147) (lf 5570224147)) (node (lf 12684992677) (lf 138553766936676) (lf 12684992677) (lf 12684992677)) (lf 12027664488512300269574) (lf 6376005665)) (node (node (lf 252219172996694036) (lf 3342661) (lf 252219172996694036) (lf 252219172996694036)) (lf 2213861519564692815892) (lf 14832738501) (lf 1044962122311188646)) (node (node (lf 14832345237) (lf 16643981317) (lf 14832345237) (lf 14832345237)) (lf 279255615845777434) (lf 414377900465750036) (lf 139104396091565))) (node (node (node (lf 630829) (lf 8389492796) (lf 630829) (lf 630829)) (node (lf 252224121671548936) (lf 126455112319016) (lf 252224121671548936) (lf 252224121671548936)) (lf 17248428193) (lf 8389369885)) (node (node (lf 46730922074131) (lf 3293455) (lf 46730922074131) (lf 46730922074131)) (lf 11879702695) (lf 14564335815) (lf 1876195)) (node (node (lf 119309428007061) (lf 3178845) (lf 119309428007061) (lf 119309428007061)) (lf 846777897163571348) (lf 14027448519) (lf 16712016101)) (node (node (lf 12819112095) (lf 12482723847) (lf 12819112095) (lf 12819112095)) (lf 33539064504365) (lf 52232641470487) (lf 17114734831))) (node (node (node (lf 385031) (lf 8523726942) (lf 385031) (lf 385031)) (node (lf 128105521160329) (lf 117660227125306) (lf 128105521160329) (lf 128105521160329)) (lf 3615931174303144902723) (lf 1826911)) (node (node (lf 99516339658901) (lf 3244321) (lf 99516339658901) (lf 99516339658901)) (lf 97318524526761) (lf 1044953874766020744) (lf 128108474425509)) (node (node (lf 120407194837147) (lf 3342703) (lf 120407194837147) (lf 120407194837147)) (lf 1515577) (lf 16174948559) (lf 16040681643)) (node (node (lf 10805813401) (lf 16912449543) (lf 10805813401) (lf 10805813401)) (lf 103916399665325) (lf 14564384981) (lf 1974385))))) (node (node (node (node (node (lf 155655) (lf 62129789829200) (lf 155655) (lf 155655)) (node (lf 6644080675) (lf 10201735192) (lf 6644080675) (lf 6644080675)) (lf 12685058221) (lf 136903762043033)) (node (node (lf 9961593105864873607174) (lf 69826371108926) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8560118009301034123400) (lf 136351925076026) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13624729795) (lf 6376054863)) (node (node (lf 7822122132367603810436) (lf 3227941) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16174686383) (lf 113813212455107) (lf 130307766132901)) (node (node (lf 120407194820755) (lf 1105925) (lf 120407194820755) (lf 120407194820755)) (lf 8120639529) (lf 6107603027) (lf 130857723052202))) (node (node (node (lf 303109) (lf 9445818464107210014928) (lf 303109) (lf 303109)) (node (lf 99517413531813) (lf 15436226662) (lf 99517413531813) (lf 99517413531813)) (lf 11732696719070832476190) (lf 122610379350171)) (node (node (lf 1187977) (lf 141304224751857) (lf 1187977) (lf 1187977)) (node (lf 4094042157) (lf 138552827412566) (lf 4094042157) (lf 4094042157)) (lf 125907840311491) (lf 140202699612367)) (node (node (lf 711652314142883974) (lf 3277117) (lf 711652314142883974) (lf 711652314142883974)) (lf 12550840499) (lf 7315529805) (lf 56631426072614)) (node (node (lf 4093878293) (lf 14228168788) (lf 4093878293) (lf 4093878293)) (lf 1116994424494424216) (lf 14698569923) (lf 16175177933))) (node (node (node (lf 9739988966106397196292) (lf 141303956185273) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6912598055) (lf 126454038577176) (lf 6912598055) (lf 6912598055)) (lf 12819243169) (lf 8389369947)) (node (node (lf 10403094675) (lf 3227913) (lf 10403094675) (lf 10403094675)) (node (lf 3288719399) (lf 139653412798566) (lf 3288719399) (lf 3288719399)) (lf 14430101703) (lf 51683221176352)) (node (node (lf 84122774184073) (lf 3162443) (lf 84122774184073) (lf 84122774184073)) (lf 270246767524872212) (lf 5436465227) (lf 15638257893)) (node (node (lf 2214846487) (lf 17046741118) (lf 2214846487) (lf 2214846487)) (lf 103916399583387) (lf 121510599237781) (lf 69826572574823))) (node (node (node (lf 1286277) (lf 141304224653501) (lf 1286277) (lf 1286277)) (node (lf 92919941079177) (lf 102266661453876) (lf 92919941079177) (lf 92919941079177)) (lf 1153025970560958624) (lf 139103053766869)) (node (node (lf 46731190542357) (lf 3277077) (lf 46731190542357) (lf 46731190542357)) (lf 16040452267) (lf 14564335813) (lf 1876069)) (node (node (lf 7969822190145161576584) (lf 3195235) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 4228325415) (lf 16040714443) (lf 16175145129)) (node (node (lf 12819095703) (lf 14362402902) (lf 12819095703) (lf 12819095703)) (lf 68723570810925) (lf 47834259308566) (lf 132507192058031)))) (node (node (node (node (lf 548883) (lf 62129655382064) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 12080783412) (lf 1351717) (lf 1351717)) (lf 16980091037) (lf 16711884953)) (node (node (lf 1302663) (lf 140203773386943) (lf 1302663) (lf 1302663)) (node (lf 1342097980676988962) (lf 119860995244116) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 8338874188302428700867) (lf 8523603999)) (node (node (lf 47830433718291) (lf 3309863) (lf 47830433718291) (lf 47830433718291)) (lf 16174686377) (lf 13758980291) (lf 1062977070778040484)) (node (node (lf 981871590655615122) (lf 1187845) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279119897) (lf 5839151171) (lf 68727060930661))) (node (node (node (lf 1351813) (lf 9445818464106941382832) (lf 1351813) (lf 1351813)) (node (lf 810742502202318980) (lf 16644186232) (lf 810742502202318980) (lf 810742502202318980)) (lf 17114325167) (lf 122610245066955)) (node (node (lf 1204243) (lf 1157564759124410608) (lf 1204243) (lf 1204243)) (node (lf 7315365933) (lf 131956025983066) (lf 7315365933) (lf 7315365933)) (lf 15369674949) (lf 1144036915530088654)) (node (node (lf 1253401) (lf 3277119) (lf 1253401) (lf 1253401)) (lf 1482805) (lf 14027432139) (lf 131407277777095)) (node (node (lf 10537361557) (lf 14630821978) (lf 10537361557) (lf 10537361557)) (lf 33539064487963) (lf 51132995625029) (lf 15906676909))) (node (node (node (lf 237585) (lf 140754200232120) (lf 237585) (lf 237585)) (node (lf 126455112851590) (lf 139648178307096) (lf 126455112851590) (lf 126455112851590)) (lf 17248526521) (lf 51133398294557)) (node (node (lf 12013723795) (lf 3260685) (lf 12013723795) (lf 12013723795)) (node (lf 4228243499) (lf 138555109113976) (lf 4228243499) (lf 4228243499)) (lf 127007486173379) (lf 6913040483)) (node (node (lf 119307817394327) (lf 3342667) (lf 119307817394327) (lf 119307817394327)) (lf 103915996995733) (lf 5302214727) (lf 132506789404841)) (node (node (lf 4228112411) (lf 1187975) (lf 4228112411) (lf 4228112411)) (lf 102816351084699) (lf 8117540287063797563540) (lf 69826572574767))) (node (node (node (lf 1679517) (lf 140754468831420) (lf 1679517) (lf 1679517)) (node (lf 128105521160359) (lf 125356405981236) (lf 128105521160359) (lf 128105521160359)) (lf 5033730115) (lf 139103053717709)) (node (node (lf 83418980732527781374738436) (lf 3277079) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8781505959783715651750) (lf 15637979273) (lf 59930162274341)) (node (node (lf 50031738724379) (lf 3309933) (lf 50031738724379) (lf 50031738724379)) (lf 3422871575) (lf 8781650092566125297862) (lf 16040960203)) (node (node (lf 1318945) (lf 15301927012) (lf 1318945) (lf 1318945)) (lf 11658900734477227950108) (lf 122609976631495) (lf 16040911055)))) (node (node (node (node (lf 1597573) (lf 132507192074417) (lf 1597573) (lf 1597573)) (node (lf 55528357404707) (lf 14228267092) (lf 55528357404707) (lf 55528357404707)) (lf 1564735) (lf 423388948615282762)) (node (node (lf 1695903) (lf 1153061708313116862) (lf 1695903) (lf 1695903)) (node (lf 12550774955) (lf 136353669906516) (lf 12550774955) (lf 12550774955)) (lf 55531042021443) (lf 69825364451407)) (node (node (lf 47830836371475) (lf 3260715) (lf 47830836371475) (lf 47830836371475)) (lf 3959857203) (lf 14698537163) (lf 1062977070777794724)) (node (node (lf 1286173) (lf 10201636888) (lf 1286173) (lf 1286173)) (lf 16711622837) (lf 102157552558725185994768402) (lf 68727060930605))) (node (node (node (lf 188423) (lf 679987) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 17046839422) (lf 1368103) (lf 1368103)) (lf 1144019321196232862) (lf 999920078253867210)) (node (node (lf 5570207763) (lf 3219847) (lf 5570207763) (lf 5570207763)) (node (lf 15906218155) (lf 126459138850916) (lf 15906218155) (lf 15906218155)) (lf 47834057990211) (lf 1144036915261587614)) (node (node (lf 31338296188951) (lf 3195205) (lf 31338296188951) (lf 31338296188951)) (lf 33538930286629) (lf 14027432133) (lf 1071984270166999238)) (node (node (lf 12684894365) (lf 15436128358) (lf 12684894365) (lf 12684894365)) (lf 279256166205636634) (lf 50583239802948) (lf 132507057823949))) (node (node (node (lf 368645) (lf 2072701) (lf 368645) (lf 368645)) (node (lf 2066251531580122365960) (lf 117659019165736) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 12416589985) (lf 8389369941)) (node (node (lf 7748434236364146507923) (lf 3211535) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449600047) (lf 14027382981) (lf 6913024035)) (node (node (lf 101715631349909) (lf 3162451) (lf 101715631349909) (lf 101715631349909)) (lf 103915996881045) (lf 7449731143) (lf 136905372803301)) (node (node (lf 6375858207) (lf 11275395112) (lf 6375858207) (lf 6375858207)) (lf 846779546229620890) (lf 990910679573102740) (lf 13503584177088541343790))) (node (node (node (lf 385041) (lf 1153060608667254972) (lf 385041) (lf 385041)) (node (lf 128105521160357) (lf 138550545711156) (lf 128105521160357) (lf 128105521160357)) (lf 5570617411) (lf 1135028616763703452)) (node (node (lf 99516339626131) (lf 3277083) (lf 99516339626131) (lf 99516339626131)) (lf 11215841098488869093392) (lf 972891882010476680) (lf 59380406452260)) (node (node (lf 10404368998033204142098) (lf 3244399) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 30789681332246) (lf 7583965261) (lf 15906463915)) (node (node (lf 10625473221738958618640) (lf 16107233392) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 12685107373) (lf 972895731106496662) (lf 140203773452495)))) (node (node (node (node (lf 106662426886276) (lf 141303419347121) (lf 106662426886276) (lf 106662426886276)) (node (lf 55528894308389) (lf 14630920282) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705583) (lf 414381199000682522)) (node (node (lf 139273) (lf 17249067261) (lf 139273) (lf 139273)) (node (lf 3020251173) (lf 125358687682646) (lf 3020251173) (lf 3020251173)) (lf 13758931139) (lf 105785658223678075989245982)) (node (node (lf 87421443301523) (lf 3244337) (lf 87421443301523) (lf 87421443301523)) (lf 417827) (lf 5167996997) (lf 56631493189671)) (node (node (lf 6241361947) (lf 12080685108) (lf 6241361947) (lf 6241361947)) (lf 12416524441) (lf 14295916691) (lf 13429788193594314162220))) (node (node (node (lf 1237127) (lf 1728691) (lf 1237127) (lf 1237127)) (node (lf 56628003282983) (lf 116558433779736) (lf 56628003282983) (lf 56628003282983)) (lf 17248542909) (lf 999919527894007962)) (node (node (lf 3422773267) (lf 3326211) (lf 3422773267) (lf 3422773267)) (node (lf 15906218149) (lf 139653278580836) (lf 15906218149) (lf 15906218149)) (lf 12027736546106338197510) (lf 6241787937)) (node (node (lf 252215324504653832) (lf 3162439) (lf 252215324504653832) (lf 252215324504653832)) (lf 270246767524986916) (lf 15906480325) (lf 1071984270166769830)) (node (node (lf 14832607389) (lf 16644087928) (lf 14832607389) (lf 14832607389)) (lf 105016045559979) (lf 50583239688212) (lf 139104127590605))) (node (node (node (lf 9887797121271134814212) (lf 8389361724) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 252227970163589128) (lf 131952670539816) (lf 252227970163589128) (lf 252227970163589128)) (lf 855787295642878112) (lf 68725718556749)) (node (node (lf 29139004465171) (lf 3326223) (lf 29139004465171) (lf 29139004465171)) (lf 12819243183) (lf 15638077639) (lf 15369789635)) (node (node (lf 6789122479188201341064) (lf 3162463) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 828761849185206420) (lf 14966989007) (lf 136904835899561)) (node (node (lf 14966595743) (lf 12483354682) (lf 14966595743) (lf 14966595743)) (lf 33539064504349) (lf 47834326425623) (lf 16175194319))) (node (node (node (lf 647175) (lf 8523726910) (lf 647175) (lf 647175)) (node (lf 6789194545579406164104) (lf 119859250413626) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 13356277955) (lf 6376087639)) (node (node (lf 117108525703317) (lf 3277089) (lf 117108525703317) (lf 117108525703317)) (lf 11879702701) (lf 1044953874766004360) (lf 130307497681093)) (node (node (lf 102814874558611) (lf 3252619) (lf 102814874558611) (lf 102814874558611)) (lf 3825639465) (lf 16174948557) (lf 15235375275)) (node (node (lf 725166411895472272) (lf 16912539772) (lf 725166411895472272) (lf 725166411895472272)) (lf 103916399665309) (lf 136903762043093) (lf 62129856946257))))) (node (node (node (node (node (lf 286727) (lf 62129789829168) (lf 286727) (lf 286727)) (node (lf 2886000675) (lf 11274616849) (lf 2886000675) (lf 2886000675)) (lf 12685058205) (lf 16711885013)) (node (node (lf 1302673) (lf 141304358887647) (lf 1302673) (lf 1302673)) (node (lf 8560118009301034107016) (lf 138550948364346) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14161600707) (lf 8523604055)) (node (node (lf 7822230220957683957892) (lf 3309861) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11879686313) (lf 120410416455883) (lf 128108474179749)) (node (node (lf 120409073901723) (lf 1089543) (lf 120409073901723) (lf 120409073901723)) (lf 8120639513) (lf 5704933443) (lf 129757540335786))) (node (node (node (lf 565253) (lf 9445818464107210014896) (lf 565253) (lf 565253)) (node (lf 125905692598437) (lf 16107044881) (lf 125905692598437) (lf 125905692598437)) (lf 12819325103) (lf 121510733439179)) (node (node (lf 1319057) (lf 17249050873) (lf 1319057) (lf 1319057)) (node (lf 7315267629) (lf 139652339056726) (lf 7315267629) (lf 7315267629)) (lf 125908377182403) (lf 140202699612319)) (node (node (lf 963853893275631750) (lf 3309885) (lf 963853893275631750) (lf 963853893275631750)) (lf 12148170899) (lf 6241755205) (lf 60480052314150)) (node (node (lf 6241361941) (lf 14362001413) (lf 6241361941) (lf 6241361941)) (lf 1531963) (lf 14698569875) (lf 16175177901))) (node (node (node (lf 9740061023700435124228) (lf 136904835801273) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 88859811084653856798556166) (lf 131951596797976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 17248542897) (lf 6241869853)) (node (node (lf 12013707411) (lf 3178765) (lf 12013707411) (lf 12013707411)) (node (lf 4228259887) (lf 136355548954736) (lf 4228259887) (lf 4228259887)) (lf 15503843527) (lf 6308888608)) (node (node (lf 101715094462613) (lf 3195211) (lf 101715094462613) (lf 101715094462613)) (lf 101716973740197) (lf 5436465223) (lf 128108608659625)) (node (node (lf 4228128799) (lf 139271) (lf 4228128799) (lf 4228128799)) (lf 105015911276715) (lf 119311307415701) (lf 62129856897103))) (node (node (node (lf 1417349) (lf 141304224522429) (lf 1417349) (lf 1417349)) (node (lf 128104447402149) (lf 116560312827956) (lf 128104447402149) (lf 128104447402149)) (lf 1153024871049330848) (lf 121510733455517)) (node (node (lf 46732801155093) (lf 3162391) (lf 46732801155093) (lf 46732801155093)) (lf 12819226791) (lf 15638077637) (lf 59930162520133)) (node (node (lf 7969822190145161560200) (lf 3228003) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4228325399) (lf 14966972615) (lf 16712016041)) (node (node (lf 14966579351) (lf 14630469639) (lf 14966579351) (lf 14966579351)) (lf 68723570810909) (lf 51682885550102) (lf 140203907735759)))) (node (node (node (node (lf 548899) (lf 141303419363565) (lf 548899) (lf 548899)) (node (lf 29139809902627) (lf 12482723857) (lf 29139809902627) (lf 29139809902627)) (lf 139100905971885) (lf 1117012018962530456)) (node (node (lf 1433735) (lf 140754603065566) (lf 1433735) (lf 1433735)) (node (lf 1342104577880981547) (lf 125358553464916) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 1613893) (lf 52232909938767)) (node (node (lf 2080579607) (lf 3162411) (lf 2080579607) (lf 2080579607)) (lf 8855234388183685070992) (lf 14698520779) (lf 8707908163813707907236)) (node (node (lf 981886983952629915) (lf 1089553) (lf 981886983952629915) (lf 981886983952629915)) (lf 66524279021593) (lf 5839151123) (lf 62129722662989))) (node (node (node (lf 1613957) (lf 9445818463007429755056) (lf 1613957) (lf 1613957)) (node (lf 1026915284316102788) (lf 16912449553) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 17114325151) (lf 122610245066907)) (node (node (lf 1543675923) (lf 3162371) (lf 1543675923) (lf 1543675923)) (node (lf 11879686315) (lf 136354072559706) (lf 11879686315) (lf 11879686315)) (lf 125908377247941) (lf 1004422578034032798)) (node (node (lf 18143619768341) (lf 3309887) (lf 18143619768341) (lf 18143619768341)) (lf 33538661834789) (lf 13758980293) (lf 131407143526599)) (node (node (lf 12684861595) (lf 15301640197) (lf 12684861595) (lf 12684861595)) (lf 33539064422427) (lf 51132995624981) (lf 16980484301))) (node (node (node (lf 368657) (lf 136904768684216) (lf 368657) (lf 368657)) (node (lf 126455515504774) (lf 98967321215016) (lf 126455515504774) (lf 126455515504774)) (lf 12685025441) (lf 68725718605901)) (node (node (lf 14161207443) (lf 3293453) (lf 14161207443) (lf 14161207443)) (node (lf 7449468971) (lf 139654620758136) (lf 7449468971) (lf 7449468971)) (lf 127008023044291) (lf 6778806339)) (node (node (lf 101715094462601) (lf 3178833) (lf 101715094462601) (lf 101715094462601)) (lf 99517816152213) (lf 6375989323) (lf 16712016103)) (node (node (lf 6375596059) (lf 10200743943) (lf 6375596059) (lf 6375596059)) (lf 855787295844221098) (lf 990910679573217428) (lf 69826438291535))) (node (node (node (lf 1679533) (lf 140754468700348) (lf 1679533) (lf 1679533)) (node (lf 101716705222821) (lf 126455917625396) (lf 101716705222821) (lf 101716705222821)) (lf 5570601027) (lf 139103053717661)) (node (node (lf 86321931657363) (lf 3162395) (lf 86321931657363) (lf 86321931657363)) (lf 1450033) (lf 15638143185) (lf 59380406698052)) (node (node (lf 50031738740763) (lf 3342701) (lf 50031738740763) (lf 50031738740763)) (lf 4228177943) (lf 1712209) (lf 16040960171)) (node (node (lf 2214846493) (lf 15435874311) (lf 2214846493) (lf 2214846493)) (lf 11658900734477227884572) (lf 122609976533143) (lf 16040911023)))) (node (node (node (node (lf 1204359) (lf 141303419347177) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 14362001425) (lf 55528894275619) (lf 55528894275619)) (lf 4228341807) (lf 3468402267056396386330)) (node (node (lf 1695919) (lf 140203706269886) (lf 1695919) (lf 1695919)) (node (lf 12550791339) (lf 138552693194836) (lf 12550791339) (lf 12550791339)) (lf 55531042086981) (lf 69825364451359)) (node (node (lf 5838659603) (lf 3309867) (lf 5838659603) (lf 5838659603)) (lf 3557187619) (lf 14698504387) (lf 1892455)) (node (node (lf 2214830107) (lf 11274616837) (lf 2214830107) (lf 2214830107)) (lf 101716973658265) (lf 14430150867) (lf 68726792429645))) (node (node (node (lf 319495) (lf 6577340466) (lf 319495) (lf 319495)) (node (lf 2751782947) (lf 92369177608216) (lf 2751782947) (lf 2751782947)) (lf 12819341497) (lf 999920078253867162)) (node (node (lf 1812127763) (lf 3227907) (lf 1812127763) (lf 1812127763)) (node (lf 11879686309) (lf 131956697071716) (lf 11879686309) (lf 11879686309)) (lf 56630687883331) (lf 6376104017)) (node (node (lf 18143619751945) (lf 3227973) (lf 18143619751945) (lf 18143619751945)) (lf 33538930286613) (lf 14832771277) (lf 1071984270166999206)) (node (node (lf 14832378013) (lf 16107044869) (lf 14832378013) (lf 14832378013)) (lf 279256166205571098) (lf 50583239802900) (lf 132507057823917))) (node (node (node (lf 368669) (lf 68726792364093) (lf 368669) (lf 368669)) (node (lf 252227970163589156) (lf 119858042454056) (lf 252227970163589156) (lf 252227970163589156)) (lf 17248493745) (lf 6241820701)) (node (node (lf 1220629) (lf 3244303) (lf 1220629) (lf 1220629)) (lf 4058562945784431853606) (lf 14564253893) (lf 13060754226330580041762)) (node (node (lf 119307817394325) (lf 3277139) (lf 119307817394325) (lf 119307817394325)) (lf 6936804533563976614036) (lf 7449862223) (lf 16175145189)) (node (node (lf 10805829787) (lf 12080021511) (lf 10805829787) (lf 10805829787)) (lf 855786745484361882) (lf 1761367) (lf 13503584176538181550126))) (node (node (node (lf 647185) (lf 2089087) (lf 647185) (lf 647185)) (node (lf 128105521225897) (lf 139650057355316) (lf 128105521225897) (lf 128105521225897)) (lf 6644359235) (lf 1135028616763637916)) (node (node (lf 117108525670547) (lf 3178785) (lf 117108525670547) (lf 117108525670547)) (lf 11216124826914795126800) (lf 1044949476048404616) (lf 130307766132963)) (node (node (lf 10404369013426501156891) (lf 3285391) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 34088618868758) (lf 12396716465226540220432) (lf 16040878283)) (node (node (lf 10805829789) (lf 16643981319) (lf 10805829789) (lf 10805829789)) (lf 12685107357) (lf 999917878962077846) (lf 140203773452463)))) (node (node (node (node (lf 1089541) (lf 141303419314385) (lf 1089541) (lf 1089541)) (node (lf 55528894341157) (lf 15301640209) (lf 55528894341157) (lf 55528894341157)) (lf 69823216705567) (lf 423388398255423514)) (node (node (lf 270353) (lf 141304358969585) (lf 270353) (lf 270353)) (node (lf 4094009387) (lf 126458199326806) (lf 4094009387) (lf 4094009387)) (lf 14295802051) (lf 122610245099727)) (node (node (lf 118207768879251) (lf 3309873) (lf 118207768879251) (lf 118207768879251)) (lf 417811) (lf 7315497035) (lf 61029808136231)) (node (node (lf 2214830101) (lf 12482723845) (lf 2214830101) (lf 2214830101)) (lf 16711622825) (lf 14698602707) (lf 13429788191944442740780))) (node (node (node (lf 1368199) (lf 15168323762) (lf 1368199) (lf 1368199)) (node (lf 6912548903) (lf 117657945423896) (lf 6912548903) (lf 6912548903)) (lf 12819308721) (lf 1810525)) (node (node (lf 5570256915) (lf 3350935) (lf 5570256915) (lf 5570256915)) (node (lf 15906349229) (lf 131956831289446) (lf 15906349229) (lf 15906349229)) (lf 13893165251) (lf 6308986960)) (node (node (lf 252219172996694024) (lf 3211591) (lf 252219172996694024) (lf 252219172996694024)) (lf 270246767524986900) (lf 15906611405) (lf 1071983720075411622)) (node (node (lf 8117414157133615939732) (lf 16912449541) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105016045559963) (lf 121510599237843) (lf 139104127590573))) (node (node (node (lf 1286289) (lf 68726725247036) (lf 1286289) (lf 1286289)) (node (lf 252227970163572744) (lf 136350717116456) (lf 252227970163572744) (lf 252227970163572744)) (lf 1153025970829459632) (lf 68725718556701)) (node (node (lf 46731190509587) (lf 3178773) (lf 46731190509587) (lf 46731190509587)) (lf 16040468655) (lf 14027382921) (lf 1892579)) (node (node (lf 7969714099905612644488) (lf 3211615) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 846776247694688404) (lf 16040730831) (lf 15638241449)) (node (node (lf 10671579287) (lf 14227767303) (lf 10671579287) (lf 10671579287)) (lf 68723570860085) (lf 52232641372183) (lf 16175194287))) (node (node (node (lf 385055) (lf 8523595838) (lf 385055) (lf 385055)) (node (lf 8560118009301034123428) (lf 125356808634426) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 13624713411) (lf 6376087631)) (node (node (lf 117110136316053) (lf 3326241) (lf 117110136316053) (lf 117110136316053)) (lf 132503030849709) (lf 1663051) (lf 130307497681061)) (node (node (lf 120407060603027) (lf 3187075) (lf 120407060603027) (lf 120407060603027)) (lf 3825639449) (lf 1080978823360118928) (lf 130857723248842)) (node (node (lf 2617548835) (lf 17046683655) (lf 2617548835) (lf 2617548835)) (lf 139100906021045) (lf 119311441764505) (lf 62129856946225))))))
set_option maxRecDepth 524288 in
private def p2471334 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x22fc46e48bb822622ea61ec3df076930ee2c5867d0c3130e62de89a2986f20ec3c04c35831218f25fdc9b3131626ba45dc9a717f622ea619c37b10992fee300837b109e1d9c1c189969177269c30088ba97f320d42dc48bb97f6269c08488ba973b2e744d548bb909222ec5fc4bfb934e18044d38109004e008c45389bf17f622ac4db88a113862d4c2cb85f50cf6132461189b28e631cc441f4c318cf621fa617c67b0d8d30b61ff8872985706241eb4c298f6a01c2613c2e5079d3096204886e98471f1443d4c218f9e21ea000c1130001307e256870a983b1ee44174c1b8f722ffa60cc7c5182f1b343904c158d9a1c92609cbdd1345304636687c50e45303e343887e981b1fd44474c0b89921cd2360c6c10a8a1402604c2e70131301e3a48848980b12cc39040018002269a601c68b0d8e30062a5887a97f300940108767179d2d8e1ca884c917718045b14001917600045fc837b07060e1c4cb8ba713752ffe3dd807097fb0e7c42748bb8002009c0118bf907060dfc1c38997133626ec45389bf11762fee5e689a2917717f445d4bf9804600840a04bf78ec221225fac4a90b952d8e424823516c62fd2477c97f11dd2fd64d98767047e265a5f9c87f0aae21f25f8c3d910dd2fbe354809897db0c941e84beb810a05d446a88f1930223c2000c11300012fa63c68b5a97cf145c31d4be58bc2155443d4be384aa265a5f0c3ff07a12f7e1aa871297bb009c0118bd897b712bc0384bd98b0616e25ebc69f17ab145431e4bd3931a007c44e886f10da19b43378bd18f7e01c25e7c25b132d2f3632a85bc979722845e4c751178b0e7c4254ba78ece212a000cba70002269a5cdc67b10f504d63f08890800304d40008bab132e04241b5802500462f145cd4bc78cda21aa5e2c41502d22f144e1841b178d2f1620a81ed02d22f144d58b9707562f1e576899e978b26344c286a103d62f0e5848896972f0e440f68b9108c210245cb4bc18bfa21325b6c02700462db25dfc743109d2ef61ca884a9777165c2fa4bb98c0221225dbc02500462ed6189834097671d9c5b44bb188562bb245dc76711752e9e0008135174d2ebe340887e975b19ec2f94ba7974e265c5d5c0250042096a5d4c6a30bf12e9e1b8831110660c4c18d899b00a7267c1c883f300a626bc1148358974b0c342334001822600025d1c5170c792e861cf8b9f861a0a125cec6a111252e6e1a0899a9703102c0384001970204d40e5810906da0dbc0004b8f8ece2e3a5c9c8a710992e3e1cf8b698c02213a45dc399109d0ebe1c8822904fd0cee3e2887c8003269c4cb8235004a008c000899f06762da44d9898b135e0d044cd839107e622ea000c9a7132e08d4012802300020ebc5b489b307660d041ec899b0722262c45d89ae93171b3402948bb930a007c114835910760c9c38884a100390ebe4cb833b846a2e3a001c7650ebe26dc3c689ae8003269c02a898b0006260c16583af000222d2029c027004a1bca000c2cb00aa014c001800106762e4c45d4b998d4217e25c9c67f10fe270c5c8c89d172d0cee19d899b05960154029800300022e445c988bb917605d25c9cb93172f26fc5cac64510b92e4e012840910da1e2c3d48b5b135d2e4611a8b6913652e3e5b489b3004e00943af89af171b1b34379490b92fa242a5c0c11317012e2e44e886a97130c545c3c02500460d025c2c4c916d52e0e25684fc9703042411a823f13662da44d34b7f8f5221b25b4c027004a008c2648b6b134616e441886f316d12df6303884896f712e42f085570e412de61ca8b779156212a5bac4c90e752dce46b8b7192fa250245ac085116a23525b7c58b0d1e12e42f048b5916a24441464b6d8b0a16e25b5c5970bf617d25b4c9af0db21d1439d433b804a008c19d49158812119a45dc8f5117624541464b67913a2d96204886c96c713243a786010e7620e42fa4b61862a0f7c19e4b5f86260df41a04b5d8a7601c25adc6cd0de12d660de86770a6214fc3c34b578f261e5402e4b55895e171c1af8407080a01c25a0c53116812d4e2cb85fd0be52d460978372969f1c44386853d0f6e01c25a5c56916952d363ec878896970bac04c4b49913e223a5a3c48b00392d160c4801d0302061c285851100e20a4404c4b438a6618ea5a0c53310d52cfe41e83c30c6d2cf6219843101312cee2da84b3091e123259cc7e71136223a59bc119022e2b8a59ac8d301092cce06b85b6966308343894b2f88661aac44b4b2d81ae0d02595c3d103d218da594c1890c6d2c9e58c8896964b10a41e84b2382260dca590c23f06e12c7e08985e2963b14fc3bf4b1b8ede221c4364b198d4e1a9404c4b178dbe20fa58ac0e10b6d2bde008821f15ed2c4e2d385a500392c463348070961f100c5784b0d86520072585c7810f120afc299807096131fcc3f88098960f2354582c05d160722d44644b01915e004257fc6e30a2e1e1a57ec78915f71b8c00e4af980222bde02e88af12fe231a57ac8d312fe253a579c8bf12a52bc63d887af00e12bbe28a86a50c692bb619283f307a12bae20d887c95d313242f84ae7897e2b96288848c95c7090c1228ae180220214459898111a92b7e46a808495bb120c23f877e95b713ec27c85350afd2b662d085a300392b5e193834f003a129c2e84ad581fe1742569c02b018a06b40c5808700e1) (ReplayFast.packedGroup 6 0x1b7437f801d1a5b03e41af4d2b8916165c4e689910db620fc1938d2b003a12145b54d2b8b2e27344c8883b064e00742538713091a17ac56b4d2980be018c35086771a4f226c6714d23891e1742689c21d16b5122e031805f0916344c35086729a272cec33d806300be28d433986230c4a344c51487a3015602a46918d1d105534963bc83d69a4734843d1808900c2219c40987850efe20ec14c8cf907a134863d180ab015222a44174d1f815602a441688631051344e2458d13167534763e1887a9a2728d433d8d129a3702ac0528d0d09f534663c586ee9a2f12ec5b9cb7301093456586883e9a2702a40538089139a308c51284c910f621fc3e184150836284436f83f90e7e1cd422e826d0495344605580a509921d3c30084fa9a1f039c1a04d0d8eb61d9c5108a091a171b34684c23f0e45340e189883699e31b7c3bf4ced8152029c1bd89149677018c02f86788917022c04386b500c6017c33c808701161abc3118a15143233c4676867b0c7e27344c8848b1076340c3078d09064e2cec00e4d09825a20ec33d863f139a264459d8b0d1a112cee2c18b3b0bc1342633d863f0112018414c8d090f0e1ea451087890f861fac51286cd04861c8a684ca0d0b0627244c6809b0bc617842da8cd5015e046423580e9002222bc45888f703ea1b0a681ca150c7e341444c884b107618fc4e6899109c213a42468d030039341e03089910459341650a8c9719e9340e1938c971419122e676883f162e1b6c44e8cf10152029c6818d05145a211c2454d059a06227467880a9014e21043078ce30ed20e74245c46508ce223421588690915340e05580a519fe3406244848309ed33fe05580a501162734031899109a612c427b4cfd939a2644370801c99f705945024cf9882a21fa67bc3d910b933ce25984f499e333c450c867b0c7e33ca67ac395141933ce50a80a7014a33ac502815f01ae3352678ca150cf6042450c8cef8b06178a676c06300be18843394ceb8b062c7a674c08700be034c0c64ce786260cfa245c86b0112018414c808b00c61e143c0862309161462672c4371099338e05580a90fb633863d1882a99bf1f0c4144cdd8b0616d266dc7c30e4133662d3818a99af0f644394cd58b0616da669c1f10d8d334644d886c999f226c4354ccd8d0e21ea665c583199319542db4cc786360dca662c4150836118c661c3f9142133063e18722997f18fc2e94cbd8b1a2c0265dc48f0ba532e63c58872996f08fc3924cb58b0e162457c4cb3864e0072658c9c9131a026c06d80e515f132be1ec8358916726044594c2f8f8620046178896995b2c1c0424cab82261792654c11306e9329e1898372994b038c19f4bd981ce2f62651c9c9131a026c085810f15c5328614087c3193f08d43914c9d8ea61cd264dc8c700b932662158462992f18043068a19140a32562c18c92960322c45804c9381ce16da648c0e7067d2f5e2cf8bd6991f02143e988db12c225e24a2c97f1289323623f852f09612f1e2cc86368f7322a46468b810f722f1a646c86f10da19bc60d4c8b86820d0c1bd83d908cd32260668124970310345c04c878a7214d43854c8596821462641c88f112610bc5a54c5d89a23172640c4cf0e6a1cec3f2824a98ff14ec2584c7998ea1ef43df8c7898fb1b643884c7b98ea1eec3dc8c79962201c463bc40d10dd31d6435886d08162c42639c59f0c7a18d42fc80cb0cd6062a638c5f309b617e2637c1d903ca118a588c66b162131b63f3857b105931ae204835a98d3131c39a4c67907217425ddc5ff17752ffe0db853f17fd3196186845e98c712843884c6185d20a1262fc5810b7131763f1873498b71e2c3854c59846a1cfa62bc67d0d85315611a837098a7106c6074c518cf61b0a627c2bb00e131362598c4b846a1cf2621c39b109930e636f8734986718346194c0186f6212a5f1c60d109d2f4e1d0860d10992f3e3ed8b48975708a4141400182260002496c8d912ee24b25cec2290eb21c32491c98112452e5e2cc883e97231b6c41f48bb8cca21ca000c001117626ec1c68bb680a715246004001821222ec4dd899b172200045e789c300a626fc204886f0c7e2e5c013802317c630e25cbc409004e008c4c589af17a630e2029c02100460e1c4d3814103da2f344d18be31756014c4cb8415072211841ec8b9717392f8e4d38b8513652f3e4cd8b91179d2e961c88ba4979f008401188bb13760e1c4d38109028207b45e78c4310fd2f3e0128021082a0dbc20d899f07e6118c23082ef07222f8a4aec97f12b92e4645d89bb1336269c0848b91137e227445489c3136e0e1c4c280230042007c0a08c4310fe21ec20d87c5133e26cc19286df15b220fa5c8c8bb13760e1c4cd8109131a26140118021028207b45e789c3179a268c2cb85fb16d613142f984c911161a8435589b3135602645d58b91132e0f641c8830108b9014e2fd8052979b009c0118bcc80a70e1c4c2801f131626bc5d58997072208a40298c47133e0ed41ec8359107a0c9c2fa8c4989820072623c32507e60d62029c3871756265c18888330636014a5d5c23f17552f3e4cd88770042008c45d89bb070e05040f68855021200944568c4310fe10541b7841b133e0fcc5e78c4587220c3422e4c43804e008c33d86b90d0216f44d589a31883167c2fd85f2987f1b6439b48bf810a)) (q (ReplayFast.packedGroup 6 0x2a40538089010e26444e685f116a20dec1c38381140a2834204811f08ba10d41928ce296a3042456b859f19fa0dcc188833b16a133f60848ad70b3e02a40538415083628441fc845d1b62047c67e8d4d06e936c604389cd1b1704946448d1581960f4267ec991139a047c1ce8a09047e28942678cfd1a29355e2458ad70b3e17cc583c109160d35364c889cd0622338e41f848900392c1e44e889319da355a56bc05f00c619cc6c58a1d0156029c0528ad71432162c33e8d85140a17842f184b302122c1a56bc48b1b162b5c6bc8a2495af122c6c5863f143a2b5c5108db119c628a46a68a350b2e17c425986cd1b7f1c843e18dbd913a223a6ddcafb107d35363408d4d0e2e35e450c858b0d02272404d887b0f9a1f2c361887f038e021446b897d1282178430a8473097936e605580a5139a022c27d84fd093e134a671cce3115236c2671cdb1143a36e46718a349b731a04670887a9a632894424884d14421d9c50483951a6136de05580a90f4620ba670c0ab01523382662c0a9014e33126dac58b1b671b3441b4db180be018c33b4daf8c7e353a6d6c0ab01521e2c6d5c7d910512b5e02f806315ae19da6d4c3251721369e3ad8b829b4b22a45144b83815602945c14da38f8a365a6d0c325107d3676586829895af1b6c3d4805f00c62b5c5128d9d0ce5367e24785b49b3b1d1460f4ad780be018c33987171b1602ac052806113222734256870b0e2613d43af822d1b3a121c56b883e9b3b26444e6808b09a600742cb8d9b864e20fa6ccc757183d365e340887a9b2b165c2f84d938db208a43a38710922b02a40538395122936463a3870a9b1f0dcc59b83709b1b235c0424ced870233b45064d8b943a017c03186730c12361a670c7c319c136263d98cd09b0f28146c285fb1431355e20a842b1aad36162c5867d163d360e23985009b03021446c897711fa07d26bfcc89107d35f620d887e9af710541b946298c52224a6bcc59715d135de21586289ae335cc5864d6d8fb6225a6aec63f10b133a63928b370bc918a66b6848b112e35c41e783d10c5233a43bc883e8c5318a40c48d5d107d35c644e8d709aeb04241b94d73907a145c57f83cd0c7935c64e68991161a20f4245863f00c6017c51886770a2e18f41e68c8b15fd35b624589cd00c6017c4c888671ada20f458683c3174619da6b6c8670916018c02f86790cee16646b64d6f8f1a1bba6b6c897107e35740c48d6b8c7a359e3bd83d69abb27344c88afa9a73029c052839b0c1634e26a1c8590f1a288259ac58b163d1bfe2c0883e89172cd42458a2d1a8628c431f86ff085628446b2885d141a0f641ca8d688dff2cd42458a2d114202a4053846307b2350c518863f10b9122e37f8a191aba28a46a18a310916281459a867b0c7e02a40538b1f070e044c41a858b1a9e217442c8373143a28841ec878b082a188c6b34d698152029c22e888b08cd122e6b4848b014e029407f83930c12059a6b4cb350c7e350c5188a0d1aca284421586ff1aba28a405480a70116021c357862310b221746a7878b07b228846b3c4630db6221c3bf4b07960e057a6b2c3df10b9358e08485e29ac3166c41f4d5d966a228c6ae4d5f90760f426aec63f166a350c51880ab01521f6c645882a9ab71d844164d598eca28226abccc71421355611f83749aa71e2c3ed882a9a8f1d2c3ab8a250d9a28826a1c6ff0916022c04386650d5d2cd637f808b010e1ad237fcd430dfe2cd45188a350cf618fc6a34d29815602a46944d518d9a32da6a7c78d10b135366118a249a9720cc3914d49810e27340a380c30249351e05480a710fe105467b84629a8b1fe43bf4d438dfe022c04386b30c4a188c59a8a31146a19ec31f8d430886113443d887f10b21f0c20d878b14220f4441d877e9a871bfc59a8a31146a19ec31f80a9014e21fc42e8d41882a0f6422e4d3f814e02941bd8381070e283450285ff1a7303fc0b34d2b8152029c67c84649a5320bc645c78b10b12d4658b8a24966b122c04580870cca1aca37fc05f00c61a8433b848b0cf618fc05480a71a7228b437f8b35140a0e1c44e846708ca0f642048415141a0c4c3618b51067d2cd624585fb0156029c052816502ce17bc583c5c909e91bfe37f8d29145218fc245867b015602942fd84fd09f6123c25684b30992288451286cd0e421bbc458c7fd0d7d1bfe24585fb0c7e19ec6948a290916017c03186a10cee34e42cb8d3f140a1afc361889d0ae615d40f981f1116212cc2f784d90992174406b8b070ebe0e942048d2b06921bfa583ca251392263405480a7013628843b486cd07221c9450682450626322c042821f160d22c62cb89c9131a02ac052809b010e27345b584f51912123c256883f14421b2c37787910ffa2c5c02e8a25118e1c8c4588245166934fe694848b00be018c35086771a7202ac05289cd132234fc5b584f5023e127c00e4d3f86f602a405380a50bde13240af8a2501ae03fc5068313067e0f6469f875f141208fc44e8463082a0dc269fc39d0ed134e644c85fd109234e43b38a089a7322642fe88491a2234e43ad8a209a73289444c884d1a7234c650686cd06f6226411f83131a6134f6189833c9a7705a430c4d3991322d8a69bc78b10d934d620a88909a6712cc66d4d2381ae348a698c3710e461054697c7c311211bfe4e68991107e) (q (ReplayFast.packedGroup 6 0x26c4c685b5091e12546f78bcf96f633a259dcbcf1452325c5128de11a561cbc56b8b3b0cca28542c18d31146a1a1c3e285e10966346a698c8991a613786695872f192e175c05580a5139a022c6f04d2b8e5e2b5c59d8665142a18fc6958899122a283464a860d140936de3c886f09a57325c5128bcf145228d43e28ccd0e5d34a644c888e979f2cec45287611b6d2cee6f18a290e5e122c31f8b3b1a52211c4218bcf146a1a1c6954d29946222ac6944deb913e212259dcde314521cbc64b8b3b0bae37a63b08db89bc7325c512848b1bd61f146f48de29bd7325c5128a31167637ac6d38a210d9a1e346f88def1be7123c3774df1992e305c5124def815602946794ded8d9a35ba6f5c607167537a64508a349bcf04cc3644de38f861f144478a349bc31d6c27e84fb0942134a682c36f10f9325e56b8c97132227345894c9795ae37843328de30e9e1b7c245863f107e325c28b863d1b8e35cc43188491a0a212a64bca151322018c2588cb3141a02ac0528c9709f932ce4c889cd196537866f186df15ae1cbc245805f1322273403186790b3220fc6f38b0d142237846298a349bcf1b7c03080630a2e18f46e383cd1ae62d343e04de38e9e1b7c56b872f0c7e378c51886650f5228546cfc70b0b06367a6f2cccd1469378e02f806310aa369c33c4de18916373e3f58dda9b4f181c6d34d79879a20fa69cc40906bd1cbe50c872f145a18042458ad714321cbc5168d390b3e17cc3328a15010e27344538915109a28341d0839f140a322450480e7107e1b6c5108b5f843a2d7a69ccd390e5e28b450c805f00c617f433c4d39946218fc59d8d39141a35e46e78d651421377e45088929bbb22844264dcf95ae122c50c859f0be617c405480a713222734586848508fa18f42e883c30792352422e4d7995ae1cbc516848b1432167c2f98d39132227346bc811f1b75301e4558c069af32834189859f0be6042404389cd140a04941bf80cb1af228d46e783729af3167c2f980cb1bb934e656b8b3b0e5e28b42458a190b3e17cc04389cd1a72049464480cb1af228d46eec83f0c7a1ddc6edc8a1111d35e62cf85f3019635e46e7c4150836373c5084d798b3e17c46bc8dd391562d8a6e7c3d7107e1df431e4d7990fa28a42cf87c51bae28942678d7e95f720d42db472f94321cbc57d4c738bf635e257dcc73146a28c43148a290c7e2bec6bac0ab0152029c42c885d0f160f6441587c3160e21f257dca3115f618a4514863f10b21e2c56b859f011201844c889cd1b5a204c36f8d9c9a8f10546ba4afb98e628d45188ad70b3e122c4c889cd0c7e289457d84150836284442c885d0f160f646e78a211ba6351c3658d71107d374e0448061132227343e186db1b39373e15683d9083628442108423082a272404d898d0d9a1e5c6a387cf10f2021446a8981119201746d8c1a10d85351e05480a708ba1c8c390823f096628242fc839d1b612bee57d810915ae167c245805f00c617cc2fd867895f728946398a3514622b5c2cf808900c2017c4c889cd00c618fc33c8d3f10b2217443e837706e61e2c1ec87c3047e0c441898a09141a0e446ce835b01f22bea68fca351152331468f472f943218a45148c73146a2b5c2cf848b0e5e17c42fc8dcf1152347e51a8ce110f91cbe56b86291452167c3978d1f0f86351c6904dc38db61c2a6a3ca250966351c3904d1f944a12cc56b8d1f1b86218c3d98ce1182e28826e1ca25096602240308991139a36743658725047e35626cec83f0efe1e0428b8d9c8e5f2b5c2cf808900c226444e684cf0e5e20fc58687a30fb20a643c0472f8e561cbc68f4dbf821217e2639c62914521f6c245862914522d46451888e8c5318a42fd8b50960f105423146298c522b5c59d8dc31076167c2458089010e26444e68afb160e10d40c483f90c7a1df41ea4b078dbe28943658ad70b3e122c58385f9096636fa583c48b160d18a656b8b3b1b86374c365848b010e376c51a88970c521f0c36f8777144a30146394ddb9bae21f26ecc77d07ad375e3e28dd58dbe28926e9c83b15ae26444e684151ba628d420d8a1107f20f440c48afa9ba710542458dd1913a224a6e7c4150152029c20d8a1107f211740a88db09b872b5c2cf8dc3107e122c56b859f0bf2042459d8b510152029c04389cd062232240a88dcf064a28341c08373082a0fe422e4629891618a26e7c59f0bf203340438dcb0a2e31ca6e6c22904f9372e4c889cd0039372644e8a349b8713246e14dc7810e017c6e2c0d10315370e56b8b3b142a2d442cf848b0c7e130451284b30c0628146e288311926370a6e2c7210f861f146de8a349b83039c2de4d578fd6223a67ec7c30f012d465a88a3115ae122c31f8cfd1aae28942cf85f1099e1b7c6e083811b8735fc5064dc18dbe04244c889cd10ba0f646bf8a0d1aca0c4c5088373082a36c408f801c9aff26444e68cb3107d355e67e810916a228c456b859f091618fc2f88d57146a37046bf87c3112e223c20a8373063635dc5084dc180be018c69f86789aff12cc2cf8087139a1c8439386cb0d9a08d411f8a21141235fc05480a5073a1d7c1424d57896602a405387c510ba1c9c43e8aeb07b208fc20a8a11141236c46a6c39d08b933f656b859f091617ca5a8cad70b3e122c5a885f299c7105443e4b519aae28d42458ad70b3e) (ReplayFast.packedGroup 6 0xf3a716c6cd0e4a12cc27c848f0de52476301804902ca116c50989a3152638b454c87c50d9a0944731878f0f22304460c8235048a12cc13e820d0de6123c235849909ea24dc2b7897d1016247417a4e2d913a2a5c5e1c78d1ccd2b6e06283d08f072a2c12889e11426268c4ef8a15134a04243c186e50ebe39ac533831315b62a645b48a9517860e041b983750846108411a82431c5a28f473e8a971d0e0bbc745830d15253a2e3e2880710161e54029808511aa2604744c8c912062d5c11180e306813a1e22f827f1d0b0f6473fc20d067938b63af81210c06012408f82850602026400e84c51c592f0e3af8adb153239ac533831302122f0c51e837f06ea08d473a8e7f15260c34142845d008607b409f4e7f93c226943e28d8b1cfd2f0e7358a670ebe180c024884f152a0e041898375046a0a14141845b041a2cb40b34adb8ebe278450a8adb1122224c35586a9167a0c04174845f08ca0a141fb814b03f92b6e7358a6706261d7c08489e1134a22844518a9515260e041ba823515b6362c5e18e751cff345422e812505de077c40383d10f161b6c73ccb0d09421c2a73ac3d908a239ba5e1c9e1142a1f0c5978897024a322435480cb07ae0a5c04c4adb93c22854090860300922b6c5e14e6b8452311a56dc6a90bde2b6a3c1c9e1142a2a3c3668e55152a39ac54c87831cf228f41c38e7d152e39fc549830d1cea117c741c1d91d030fdc0fe4e7f8f8a39ea73ec3f908c234540ec81249cf71e34403885b05de0f6422f4e798f062a3c7358a991516269409080491ce62a5c6dd8e7795260c343b2845f050e0fcc1fa82329ce7012430189e1142a26941fc845f08c20c0418381fb013201c4262857909ea127463f853d10e136ee3c68e728f072a3c72a8a951cd62a64366810913c228544d28783147a0e1c6dd8a93061a1d9473a81ed03b2114c0fe813f191201ac0d9804306b608cc1434e758eca0c34717845d0f860f641f9872310fa299c11a83691cdf0cf4106827e9b1707642298d8a9b772a6436687fb0f8a304443e83691b7639bc54b4dbb87f2278450a89a51a2a04940ef81e703b220dc43d845d0b021a041838a8d162218da68ac3291a291e0e38b8a8b13c226943018049023e36ec549830d0eca0a1400e824f09820b8417484f909f63234241881b0f0539ce3e28e629cdf21544564dbb951e39ac54c8a8b0c0627844d28e6f1b7620f45868e71898217c26ddc9e1134a2b6408f8dba9cdf1f145cd4e6b9516278450a8e6b1cdb224444986ab161139ae3668a8b114622745498a970f1a1bc41068e690f86201c39182ef058a08d470e827e9cd3396c44b4e679cba398e36686f1100e1c8c1068e629ccb1a8444b4e6385de398611a827c9cb7227454b88a31cb62a4a72fc59f107d39763e188971cb71a845468e598c8a353a72bc38114cd39565d98a8a9ca7075c0d581fc9ca312ac0384e4f83da1b1a719ce330e41393637788051c97123c2b784f49c93201c10682ef04f9391e3ae884a9c8b0f6442d4e438f1a216a720c76710a138fe3b3884e9c7b144c2464e3b9122224c2b581e7013138e63af870a9c6f278450a8099178619ec35285e31c6b162c5464e3390621792718c56f09f538be50a89a508ca117445483d907ee0fd454b885b00e21e2c2be88289c5b128427c4e2b89561c2a714c37b0702299c713c3f308b930a60428d1f11811ede3db8c289c4b1e34402880716b615cc1518e2385ea021468f89189c3b227454b88a315261f0c50989df1c3a294c3a9875f15222a3c366878d0de21bbc3908805100e11ac2a382a305ea388625d89191c3f25fc49e4e1d847e386e3f58a909c331bc437a86cf093136ee4f089a51b75385e18d841b076938562cc866510de2f1c709c635057e06bc5a080709b63196c6d8885c9c23108c34d887e9c1f19bc336807084e709d413984fc9c1b1a143638e0b8a8e1782704c35d06b206e40824e07805e1c42702c585106d302601f8c089c071fa421888909c030c0c3f4882c9bff227c6fa4dfd807e0b9c1254dfb8fd237e621688909bef00ac01785d09beb18045fb4df18eaa1c526f1c763178937862cb85fd0b9d367629b886a967b026459e86ab112534c64fc80989a5707942fc4d1f92fe234a68dc607155d32ae015802f0ba5231e47d8a31144218fc4638a290f1a21645184c978856225a463ca25118e28d42458bcf8fc22d424e6c74b1b59231e47d8a3114421cbc04d898d0c7e1a1c42e88590d7e1b0c6668c0f03420ab43c6879700a60b5402e87d3118e25c64bf897091f728845e78b3b15ae1cbc3328a150b06175c05580a50c7e16d447d848f140a183c27a84b3195523ee512872f15ae199450a85830c7e16d424a85b711f61a1c4e68a3491f704b44e4809b0bc2178c35f86c30a8e07140cf84bd128225f447d81f4939b2b5c245808900c226444e686df0fd6223c431877f0c4e36725e7c72f15ae199450a85831442272404d898d0c7e1b3464b85b5092a2f3a64bc4b315ae199459d872f0bae18fc64b860f0e2e28542c180ab014e029468d8a350d0e16d42f1848f021213dc2db80d702ba0e7468f87689a3728b438b80ab0152029c052889d19d216dc69385b501ae123c27b8769073a119c232815d081210540848ca7141933b618a833c99d322746764c979442285436685831392)))) (q (q (ReplayFast.packedGroup 6 0x27843c18a9507020dd411a82851cea012422e81d902511e0e4f085d7109e18340938329019e2e4213cc78308a2278438785d71a2a04ac0ef812700920c345498a8f04f238bc73bca99167a2a4454c89e1134a33343e183d110762c3426187349c5f278468a812b03ce39dc70d88968f072a3c13c870f0bae1e0c73e8a9913c21c3c2eb82791d0638bc5494e8393c21c3c2eb8e9907f2117468a81d9025539f654789e11156229c5498a970f1a2f8c09481d9123939ee15883ce9c5f33343e18e2f03b2114c68a812a8f072a3c13c81090e1e175c4f088a11146227454a8a93152e1e343c18a911cf61bc4106827f050e08d40248a3d024e0e1c065837515da0c4c5334e7b9062178c33d8e258fd6225a3c1c70f0bae2a3c4518a93113a2a5c3c6827913c21c5c3668783009204a47478e8c84f31c3c2eb87530eca2a445498e2508a209e459e8a991cef278444e8d15152e04ac3c681e71cc638de3e188969c4b1d9c54a875315221b343b28a9302121c3c2eb83a704a2278450989df1c6e2a6444e8a970f1a1bc41068c4714ce0c4c1c0837506e608d4122827d009204a40e0892d1c4938de3b28a930ea62a443878b3d8f8a33323c1c6cd0de2083408485d713c2398c13e87c3112e079c0958e370652032c17083d68e1f278450a89a515161c3c54884c90ea62b643c186d91cd62da439d873514ce2a5411a82490f860c4c1c08c49167a2a64728c375021238b65cd85f89893278450a8375021217e473b8b9b15311e0e4d289e115161c3c54884c90ea62b6450a8783167a2a646248e930bf131265458783142a27843878a910ea62a3c26489a51c5a0c341808a93189239f454b8e8b1cf538b622f84651c5a3a0a3c1c9a513c22a2c3878a9109921d4c56c8a150f060c0472885f91cee2a64749cb9b1d171f0c61c4e77910e2fba728c78308a20c04545870f15221d4c26489e10212394454a8c49147a0e1c68a812503be0f4441d83110e76362e11a83749893278450a89a50c06012409084fb09f2026429a855d096216842f84783951e2a2c3878a910ea613244f08a15134a1e0c54c8e2d18922da46c58e99152639dc2298e8a9cef1d4c264845d1ce620ec41e873b18ba17e412481dd0131362e50a83f91ce620ec41e87350bf21f0c5cd4c49934a28544f08a8b0e1e2a4471687531cee31245498d8b1d171f647174e7787f2362c22e4e518ea62da2716c7530992180c024828509f6092456c85f50be204842ae80988f072a3c545870f15221d4c26489e1142a2694451889d15262a5c3c687831c5a39dc41d883d0e6a221c2fc4e2d91462a4c44e8c49952e1e344f08d8b123b391422e47838ea613243018049050a092456c8bef110e17c2387ca8b04a2278450989a313be28544d28783123a1b943af8e6b16d2299c54a831307021c3c59e8a991786117c23082ef061a0c1c54987c5100e202c3c5856f189228f469b886d152d34de1c087c518c20c4c43e842308423a2a630c2430daa1c8a624c75f0c0601240fd8e5109f92f0e50a89a507b20fe41fb83f5067a2a5c038820d0956216c3c58714967b22444498e2d0d52012459e830118c11c3e3af8b69142a269438782ef061a0c1c2288a9317862a643e288070f163a4c4564bc388b60c044f08a15134a2b645f78887161217e40f5818318911c3e3af8e6b14ce0c4c5b48a9507022f0c4f08a1313be28544d28e95153234dc5498e9707b20fdc22983f51cea0cf43db8e2f00e208d410687c309561c8c365870e9a6f2da44f08a15134a3a641fc8d369d331fec4564e95947a1d7c5b48a951cd6299c1c08313074e278450989df142a269443b88a3113a2a4c54b8d3707b20fdc1fa8e75067a01c411a820d09560dd41b8810f125a1c8c365885b0f161c3a496c7c70f92021449684249a6f39cc22e883b107a2c3472984a109820f4c385877509192f0e301804902c6059406b845b06820834143491d9516278450a89a5151e24745e18e2d153234dc549830d0eca117c740c3d907f20fdc1fa8a9700e215f442d878b105d34de3e28e7b152e0fe422f82ef1a6e201a72ace5307a138b644888930ad61aac59e830108be3a042324bc3923a1e0c5458e55178638b454c8e9515260c3454988a9152e278450989df142a269474b83d907ee114c1fa885d00e238bc31f86450f862a345cd859f0a1e18d274bce7308ba20f458681ed0982300c2fc867b10f621fc36386c30fa2108c2918af58aee2bd40424e95951e1b3450a89a50f8a304411a8e8d05de0c1c22888070f161e347498a969d1b2a3c50a89a504fe0834378878d152e0fe47464e5d852a0f4a716ca8f0d9a278450a88a3113a2a4c54b878d0de20834716827f046a39743914e8f8126093a716c2ef0602201c3e18bef965e2fbc44b4bc3951e28544d2876515262f0c54c87c51822306411a84b31c5a13c44568e6307f21e2c74783071d2721cc5888e919b2e2a32747c27d1d1b11747398e53064a0f4c733c2b1046538b64f089a515b217d25e1c76515262a3c4f089a5113a2a5c3c68bc31cee38b42788e669cef227454b8a151c8a39ce1e88e5308b92f0e13c8bc29c5b20f45868dbb898217d248eca8f0f062a2c4d28603009205940fc891d1ce62a5c73b8a8b1b762f0c54c491d8c0601240b2845b123a1d941428287046a08347164e87864a) (ReplayFast.packedGroup 6 0x39a43e1885b100e20141f383e50aea0174464898112360bd4387c2c7058a0dc213dc27906f60e7c1c88a6706260e7451e83a70ea61d9413d8a9115261b34387811306ea0dcc6b88a9918321f1443d85d9106d35c62eb86cd1426277c43b889d1ce62a5c3078e330f1a12cc726470f8eca2a4c3a98a9104f20e44533844d073a09444f08a1313be2694545870f1532304460c87c5048a12cc6cb8a8d0b3e2c9c3c58b9b0bf2345409281df1ae20f42593c6cd16b61bbc4038805043e11ac17a85731c411c3e545875315221b344f08a150e1e2fbc3e18723048a3872387ca8b0ea62a4436682c31cb6225c3e18e1d0e4509e65938e6b14ce38ec51e837f06261d7c13c870f1c8e2a547318c2f03da2f0c2304e639c7628f43878b2704f239ac533837f02260c4c3af837506e6398c1868a9305de3a2c72385d70c1e39f2731cb271cd6299c71d8a3d06fe1c3c3af827908be11941ec81ed1cc630bc7238a949c77269413c8049164e39ac53383130ebe1c3c4f08a151c8e2a541c08e6f061a0c041838a931c763a740fd81f900e20264255857909ee131c2b48a91112238ba74ec46115b63a6e1ec8e8581ae0cfa737c45f1d0a0a1a49ac9811269362e1fc886c964f2a3c13c870f164e28f40898d8b05de0c341808a931cde2a443a98e951d15362e3878b27147a044c13c845f08ca0f641f981ed14ce0c4c1bf8ba7152a0cf41ba8c2f041a3982593ca8f04f21c3c4d28d8b05de0c341808a931c7639bc5488753164e118456d83f307ee1b7c08383291d2f032441f4e958fd62242737c6cd1c5e278450989a313be285444888930f8619ec58c880b0e461c845468573096e162c59b85e29c7709e438789e1142a042471d8a99199a39bc3e2875315213a4e3b388518c1a21426c5c049151e09e438783a71426277c22f83d907e6299c1898be3152a0e0419e820d050e09f43a98765046a2a44549837518220dc43668119125a1c8a5f1c76717c52c4e3e1887916252d5e06281ad020d2c4e2f384b30e712b6e024815c8f070fe4456427984f21c3c3c1830d0602116c2288a9316262a3c3af86db1b162d5c54c8adb147a044c7374adb9cd6299c54a838115b52d5e38782790f062c4c547830108a21b6c6c58a950bae39ac533838106260c34549845b05de0e9c50989a313be21dc44e8a9715b628f4307811306ea0dcc1688e7d185e07cc0f88425125224bc4c089611192236c5ab8085100e152c4064e7d846a21dc36d875f074e284c4ef8e7d15223a3e3f587369cfb39cc4058e330ade12cc27d4e73925a1c7c0ea85e695b7299c189875f13c228544d2804902ba035c1a0820d0506093c56d801b0942130c08384f70e6a01b42af857e9b170c34549845b114239d454c8a3d1cfa1d7c59e8a910db21cdc3e18ccc96271e0c1868a9306020bbc3878e73162628f40898d8b1d172a64737cccd0f8a2a4436f8e8e96271c3c13c87831ce63a2c1868a9308a2116c183830105de278450a89a5009205746c58a99115a39bc11a8c1115221b7c56d84c30e6a1f0c3f68d9701322a345888b13030e2f9a56dcb0d15b60072747c687199a179c3e184b30e6939be6c58a990d0e39bc54886df1d1b347439b4e8b861a2a4c22d88a115322cf45488e75147a39f466687c31d071b7c39b4e7d822608d41308c4714ce0c4c73bc37f06e939d6024860d02c939ce3c1830d15260c04177870f0ea62a44737cd8b1c5d38a6608836f1105362e4f08a15113a2a5c3c688070f86225c58c8a8d15e7191442c47838e1e1e0c3af8e6b14ce0c4c71483d908a62bcc189875f109e183451e811306fe362c1898e6e9cc70c4c73f82869c531e0c7358a6706261d7c3878a13134628544d2845d03da38a454a8381185e0a1c142820d044e08d419e834106ea06940898117147a03b40fd88e300e225f428d88cb00ba0f9454b889d0f7a2a6443986871c8718fc3614e2986261d7c427860d147a044c1bf8375046a0a14021813e91bb1cf454847838e1e2a3c731878307b20fcc1fc845314ce2a5c18988dd15e72a54714833d1cea083411a828706ea012449ec1131479237654788ab1c862a4a3c1ca8f1cc61c3c50989df08ba07b47398a95185e0a1c142820d0f062a6449e8a9311522a5c66686871806384460782d50d8e1b0c042865911ba2bcc2bb493d846a07b41288a131346277c6088a9104922c9c51e8113070e04fc1ba8047106620d446086f30bc617944bf869908d624f425e4b2793c228540fc8099098e1b7c3f687348f07278450a88a3113a2a4c54b87830f1a2a4412488590c8a1fac5938a8c9ce711745478e630e1e278450a89a5114222ac5f18a991526394c59e8a911cee11747298e7307a620ec41e8b0d109e130c27587350ef6123273bc9a5050e0f4c57682950465398e3b28a931cc60f641fc8e43152d398e3878767152a1d945498753152211740f68c2f0f0638be59e8a988f0711740f6889d0f062a5a617c043009228f40898387027d1e0e3c68b5b041a1b3437789e11426268c50a827d1cc608d43e18c2f0e4a225c40684b70cf615d436184990cb6191449b8a8d12fa2c6446582e100ba0f3c10f832514cd09e613c875f0e1e175c4f089a50f060c342288a931a2a04ac0ef81e7003a1b742508e77112e0f4c3b7870a8f0709e47358a6706261d7c084870f0bae)) (q (ReplayFast.packedGroup 6 0x1b7c3f6877e84d309a42158a9913c228542138429013210544d2887d181e21fc3e18a8b0d022a3428a8bd70796062457e4e7d8a2a15b273cc59f0be139de1bf8b229ce7108443e4e6f8092059a736c76f0e1939a63ba863a9cc7089c3864e5b83561182589c235162539564bc87d29ca312842464e4d89561c52723c7ab0efe14bc3854e3b83620f42719c1e307a138c62c58a8a97ff21b45ff886e9c5b1e943d380709c432bc44364e1d852a0f3a6dfc1a710b9347e68f80849ae314243bf4d5f8ade1b1a69bc2ab067934be32d8d1587ce2172682c2d505a60dc2624c423187f1a3443f4c398dbe1cfa617c0e307ce0cfa613c1a7067d2fbe58f8bc3906a0dd2467c05d12c2233a58cc58b0bc12c3641886ee96071e2c3894ad98c8a2a3246ac8270a7220b2469c1dd08c922c618981131ced115e084837484f7196442c42798eba213a134c279073a28f41c88a67062609ec128837b08ae2a64134811306e60dd411a868710f622c454887530dbe2c4a134c25104f20dec1ce8a3d0722299c13d845715320c4c4f089a515162c0c4698a910ea62b641348a93061a132458688d484d309e41bd839114ce0c4c128839d147a09ec22b8a99163226944f08a8b11a62a443a984c915b22c0c46a82690dbe1cea46aca1511aa20ec39d82351ca123766df837491a72a2c581825104f20dec1ce839114ce09ec4698a93061a1d9446e4b4588ea1c8246ecb0d18c228f422b8a990626285446a883d11ba3122586ca15134a3a0246eca3d13c2284c4d189df142a269423188d503da2c342348d0511b92c9e3668a8e91a72a2c581825104f20dec1cf8a95073a0e44533827b06262c6451e845715322a2c18988d31b2e31242cf8a8c96330f641fc8a9710b61e34547875f1785234e1228a3d08ae2a646cb8a8d18c2278450989a313be28544d288d3151e31e454b8d3710fa0bbc1b7846311aa07b4586846911b9234e5458a131346277c3668c19164e234c5a28a9691a71e3442d86ef07ca11ac4694b0384a209e41bd839d147a0e44533827b08ae2a6418987c311622a4449cc4c90ea630e2458c7c31426268c3e28a93061a1d94413878b0f421e8c5478a970d9a309c41b4457862634bc22b811306ea22c41b948dd827e04ec02380d9118622ce459801091ab395423148d3900e201417a8521123e1264464c961127122c608989e11426268c4ef8a151122224c33d8b1f0bce16342c7858b151a2c643fb8a9118c212e40088ae3115e071c4bf813f1182011a22bc9e1142a39b4545427b84f20e445338313073a28f41bd827b151e1d7c22b811306ea0dcc4588a99199a08d43e188dc916309e41bd839f152a0e445338313073a28f422b811306e60dd42eb827b151e0e9c451889d15262a5c30788b10626044c1ba8235151e1d7c4648a910db23a3a464c31302260dcc1ba82d1151e1d7c1288a131346277c6308e33096612dc25c88c9163e163c57181c7185e38c436348c990ee284c4d18689084a2c0c494898117dd22c64518a9310ee08d43af8a1313be1f0c7398c3f1521115e13c839d147a0e445338457089a0dec13d8a8f0ebe2a2c458831304a2284c4d189df11aa2a444648a991b2e21ec43e8a8d0d1a1a2c210859f010a3124469836f12fe2304023813d01b22b8c369872108ea20da624c3750e4e04242598e2c961319ec2fc492b821212cc2fb48c99146227454988c9152d23563af89e1134a132436c8ad90e7608d41248c4891930c4c4f08a131346277c50a8c61119208d4122892b16061e5458481c117de260446a891b010a0bd42b9880a97df1e547444b039426268c581492b93c228545f788d7852e0bb2464cc6110ee0e9c4f089a313be26941ba872306e21c9c0e8810b0da612cc00888b715b225f4624892b05861092458c8b11532387454987c313c228544d286db0f421e0414a8829052e15f42bd8071013205e473c83d091631f0c451889d112e2a4c54b867b0d422a3432288b110b109ee13c837b0722299c189839d147a094413d88c902260dd41b982d111ae34546668a989a2b284c4d188a3113a2a4c54b878d1607201c402885b0aea0f9c1f2894185ea0174581891a91af08d408987c311ae2a6446ec8790bce12cc38f88dc91af284c4d188a3113a225c5498a970cf61e3458f8831184d232613d827906f60e44533844d08ae0c4c1ce89e11426277c54588c91526228c4548a99152e35c443e887b1b2e1084211867b0d162a34042859f11ae25f44a08e21152213242fc81091a2a0dd40928235030e357c39d4e218d9a1c8441b8475097535c63e18d710f86278450989a313be28544d286cd0f9e1f4441b8c270f161e5c3cc88290afa15ec61b8297052a026403881c1032a32b261bcc37079d309e42d88590dde0f9c1f2865908de2d1e02e8499119624de4be893691932a2c13d827906f60e7c1c88a67089a0c4c1ce825113c2284c4ef89a511922a6470e8e991b2e2a342cf8b45184e2e6c5938a91099231242fc82351a2a1cec0928b4703be18f2593cc11048a2c9a613ca8b1c3a094450989df05862c9c54884c904921cec39e883b184d2c9e5938c18968b365c546859f13c228544d2878b1c420a545cd8b110c6a2d1431b4e21879e2bfc5864e1d8f861f146b8ca91099230e2464c37b0722299c18982511426268c44e8a970f1a) (q (ReplayFast.packedGroup 6 0x185423880e10a3a17842a68f4d893624cc70f8b010daa12f279dc8eb1b19300618a8f3b0b0a3d34503899713a6190441b85b50d9a1bac52d8f390e9e30027a6cf1d1e8a3cf27a5cb41091a14f429d886a9e9307d47a3c8bd11f93d163208585062a20dc5b68cd50c2a1b3436786d101c23d0e7a085e0929707d4280894b11f93d0601c854d1e7f12f400889429e7b08742c289e3142e269c18a88371e721b341bd8a9f0e9e212a79dca5715360df42c1821d1436279c4d58f39862a20dc1a08ced0d9e1b4407480e107b62c0464d8f378ca63cd624b85b49e67140445b89488a8b224c2a24f3194d619f45344f2d951a19f454545459e5a3c747988a7913b6283c5328a7d14f619042c28d9719aa186430a85e310fe1afc07480e10a893cc67968f2f9e3a35f2796cf1d159e2af44e189ff1466298c5448aa715322acc53b821d0b1619041c583150b6a20dc24b84950b6e0cf430c86d1016206641ed8af89e5723dc0fa4f298b0a190435f86c300a6233447e81f5032e18622a2c1cb02e6151416a8f2791e22b7a792c9d3132e281c43f841f083a3c8e32088370b6e186430a86cf0da21afc058854515c13c863618c030ca632b278fc3850702293a78ecf1d0d021a1c54d4f1d954e19f45594f1b86360dc278cc2930f093c5e3228aae9e2b15742b384fa9e273bc424485f49e2326ec4fb8a2b158e292436186bf03e607c4787c5750ae632b2786c101080e0d6a785c1130bcd3c261c38385146d3c1e23f863a9e0b078c0c64f038c8a2aca780c08b010e1aca77fc1dd03f93bf65428d7d159d3bee716877e9df3025c2b18ef78f12278414c4ef58e961cd2779c5670ac61232778c041007a17d2777c1e702513bb62b384d29dd7078c0c54e07805a381a774cabd14c635445624ee78ad61fe4772c0930d691ac6016802b06b91ab635880950d593b8e048808d0d693b8640988170efd3b7e2cd86e3107d3b760f3812a9db71b8439a4ed9845e0d8276bc01306553b563228aa89da7044c5204ed19d9e19dc2e54ecf8ba206ec2e54c81864e167441f448b8916198c6404ecd861e0ae4765c2af0f013b2607f81609d8f19144ac4ec588fe128c7584a01864e2802761cd6510b21e345364ec18e6e138439f4ebf805600bc2e64ebd80da062a75dc02d00560d8275cc041007e1cfa75bc6cd047e3ad641b87251d6717741ba4eb18efe27843e04eaf8f0227743894e67843a2d82640c6230cce27840384a0181f227f61ae835b057608ba4fcc60713eb1d3c42749f18db6166425389ed8a2e12324f4c60713cb1d6c42749e18efe0ad43c449dd856208b24eccadd0db612bc28c877e93ab086c5ad49d18dc2320200ec9b90039272e4d489d0938326944e54985938226124c0c9bd130125fe4e2897e92fb26744be4977932a25da4b4c9b512d1259e4d8896692cb26644b24961934225824acc9ad12b102664c8809892af263c4ab403b805200ea018c987006124c600f8930931300b4733404b8052012a022c09d0089011e04e8046808b00cc02240478066011a04cc9890131006600c8098802f005c04c401d93ea00724e8c9e50039272e4f0801c930b27f400e498193f200724bfca01003925f64ec801c92ef274400e496993e200724b3c9ed003925964ea801c92c3277400e495993d200724abc9cb0039023e047801c811b023400e40418082007201fc03f003900ee01d801c806300c400e4931930a0072048c091003900f601e801c80bb24c402e40119262004247fc93111fd02164b08084919b25dc46648bd92ee22f245cc9771171252e4bb894a92ab25f44aa48b792fa22da482c97d120923ae4be88ea91c725f447148c592fa231236bc9810dad251e4c089469223260448849039302240a470c98111c123664bf88d8921f25fc48748e792fe239a36bc9650dad25564b386d691b725a436b459592ae165246cc9550b2923464ac8594810b236c04248cd91b2021202ec8d100b9232e465805c917b233402e4011917a004245cc8b9002122de45b801096ab00bc5aa492d8f8a24b2640c01919012cde01a8b3695c700dc5714bff814e2ffa641c041190531ee4548c7a915f00944574e478db6391a6f4c6071bd13a4e1d18e92978b1d745e24e75874639d25f0c32517c13ab61c08bb6823700d408d42f781420bda5a6c6df16990be605082f883eb027c0fa40ed804603b217ac0a105e908860128220844700941114247806e091a25dc039097512f601c84bc8937009c24d4499804e1262022c021008915de0518576808f008402340eb804603aa755c75b16d1362e4538d8a9d530e546234e6b872239aa48ac8a7122931fe0178c7e991300f464444d38082134a2bfc0ab0afd040e0158102820b00ac08241078056041a187c0a9061d012e01d804a83fb029c0fe4b4b80822d2a092c03d024904a601e8128824f00f4093424b807e092a095c03d0255093601f824c849f00fc12744b1805e12c2119c02d046508be016822e846300b4118422d805a08b2729c0a71ca52d5e0158b56991b00bc64648af8d9a1b4c36a8011044622bc4bf89009d4f19f42c58b1f0c1a28f2752c6db0f561c32745c8a91d153a8e02481649d43145431a4e9f8af213d274ec4d10e7d3a6611280709d1f1e8c4364e8b87f22ffc2334e898ad615744164e81904e157c4174afd8a2a) (ReplayFast.packedGroup 6 0x18ec0628eea9ee716643328f238c0e173a1d8c3d90bfa378442680d706f60cfa004cf73001229dc533899b13ae282c53a8a6b07623e2c53643b18c821614340861910fe05bc20e83b11e453e1e7dc8a6a9ec31b4c36a8ae09e4b192479a45458fb21cd2004c3151ee6151400489c313fe28cc5318ad115322acc2c286411e4a2b3c1c588370b6a1b2c7b08abd1f0e33b41ec8b7e9f0f123c1068f818f521c4a7b0c21d1e713c9654c86410b0a324c7ab8a4c80133dcc2a28f251f020024340868d0d162a344d589e714362ac47b08aa91f662b7c6c68d1f11ee3e1c7de8fc3192616d42db80e9160a14847cc4fc38cae194c5824fbd87163e2618a8f889f0f2a3450d89e713560e2c18a85870b1222dc107834119da03a407385af07b607d458286c90aea2ab43ab8f8280133c947de887b00123d845548f8715613d861c58841062a08747b08fc18682252e41885b10de5002643f841d083e3d3c2c286411f5e3ca430a85b50b6e1b0c004807d0a3a03a44a54fbd9e4a2a3454b887f10f63e1c7de8a8e9f7f190c5824fbd934a28541c5821d19da0f641d58f5110da18fc3c586191f7720c43784fb98d0235f27c0cd7d0d022a345578f811552180442487430eaa2aac7dbcaad1f6b1f145754fb3883a3e1c43e4fb1841e086465a4f818d020c547c0821d0712343a7d7c6410b0a324a7d6c75b17713eae2c3858916013e065208f578c0a3d5a792c31514c2294c52b868110f61f0c7928f8114b13c9634085851e493e762c988b69ee73dcc7ce4fa98de62b7c2948b049f4f0d0406b85cf1a4618fc41886189f4b1e7402e896e9ee735f43408f729f4717f44244fa1944627bc6564f9f843a348a7cecf5515a1348e3798d2306813e6e2c888369f3307d43644f97847a08e45704f958ade1afa7c9cd1f12653e460f684629f1f31cc5c28c0b0ad6079c3594f8d8e221c2c15e822c9f130f6c10c833c9eff387c49949558f522554707886a9e871d6c42449558f7e1b6c43682bb05661c4c3c08787094e159464245459e3a15144aa8f7f0dca3c747c489c313fe2a9c54c8ab31e8629da7c4cf1d1f113e2e5358f871b2d3e2643d8f878f863e027c2c64119263ca27c0c6db0f521dfc435886d16823e027c1c6db0f5221ac436870b0a763e060de86729efb19042db49558a8a3c744aa8f7d1eff35f45684f7d9e5e28d44e2875b0db61ea4386886b10da0aec7074f798eaa1c327b7c3a110a53dae20d8372935b1b643a1873492ab16ac2a286e51e3a26b45588a75159a2a945308ad10b160c544aa8836935b3dbc4d68f549ebf250c25e49ad9eea3dac78e8f790dca3ddc4d685ab12ab0e2c5c4887f083a107c43d88310bc2178c7a7803908ee1c642aa8f5f1b1a083c4aa4f639442386a2a2c6ad074e3d8c2a24f7593523dd27bccf7913593dee20f841d19593de618a8a1d8b1620da4d6c9ad143a386a7bbc9bd145a386a7b1cf1d1ec626a45528f759432386a7b9c9ad143a386c5584f7181da22e44724f6f941a267470d4f6d82e22be27b5c9991ed3282470d4f639ec63da443f8f549ed3303c5684f678c163d5a7b2c8e311953d7e0e88f4f0072107443d8555119a347c47288fd1eca1864361816d1ebd3d9618a86470c86326c1ed834319da02bc1c480ec9ec73d8c20d8ad09ec7106c7aa4f5f875607d41c48cec9eab271451a8e1a9ea71d3c4244f4f8146027c3634e1b9ea219bc3368c0195e22e0443645458a8a10546008e1b14f2267c4ed8a7f14ca29f453d86410b0a19f47aa4f3d8c323d4c30a4f338d9a1fac5404e1b9c363cb47a28f3d1e623ccc54d85831ec13cce2c2867d154629544d38a1713c63cca7a2ca9d0cfa2aa279ecf311e8a295479e8a9a9e8b0c542c1867d1ebe2ac2753ca1d0032005c4ac4e1b9d4e386c54789af13d629b454e8aa91e870c547a74e1b9e862a345458a670b160c5441b8e1b111d3d0e7a18aa314aa269c50b89e3153629a41c5821d0b0a3ce27a1c5831e8a29ac2f08f430bc53d162c18f451ec326ac4f38a1b14ae2abc799c21d07163ce2753cea7151e2aec5368a9d155234a432083150b0620dc30a8f330bc13d6624d801112753cce32085b50a3a16dc070847913d626bc2a68f590daa3cca7acc7eb15693d3623b85470b6e16d407085211e993a9e7ac8a8d1516162c58f8a3d07423a9c4264e1b8d9a386a7accf5914aa2a6c79e8a689eb3160c7ac8a6b15620c547afcd29106e1b343f58aaa9eb3160c7a28a751a523d647aec31b106d3d6636687eb14dd30066008f589e872db432085b70c2a16d405784730a3a00e47a14f5b862a20da7accf1d10fe2a22600cf1d180221fc54c4c019e3a300443f8aa69eaf0e844264c01980221fc5594c01980221fc55e4c019e8a21fc53b45458a8a224c78e8c0114f2267c4ed8a7f14ca29f453d86410b0a3d562da8cd50c32185424a80e901c23d4a793cf2702e53d4e2f085e31e82072c41b8173062e22dc4794197838a02dc0cb817298033c746008a6714da266c4eb8a6b14d219042c285b50c32185424b849502e217847a1c54d1e8220dc1908f329e831b343688f4098030c5478e8c01151e2a2c54b8a8d0b16268c4d28a15106e1b3436786d11ea218fc30c861502e23d0a7a8c86b10de10345784c01862a3c7460089af13d62a745548f4f8c82162c41b85b519aa))))) (q (q (q (ReplayFast.packedGroup 6 0xc2c18282990f021f645378f970e452f060048bc120ea41de7818d64a0eb2f04004907506fa41c256cc65515b141c65e0800920e241d68368a56a0e71b6460f50719782002420d906d20b326ac50d90589e573d3c6f886c31a3e067c795506f8b2e1742815ca1b135640aa836c6451ac940b654887c51525271e280894d00ba271c0084bc19782298c1be902ca0d3072c05b8174a05b40b45e09069001141ae25685d0a0d32a6453190638b32418a833c1d50d0a2b7a831cd650c7e0f7c54c8fc7157a0c548225061859a0a325e0d02d0012106c8308a5320c62f0443f506586fe28da5e0c37b0d0e295478f8bc114bd418e43f868b0d1a34bc4e98997140e3ffe1ef8d6510b6196418a8ced076621f41558ffea0c30df482f904710fe41766b2863f062a0f7c3438b8720ba285c7428de0a0bb34bc18a905d006a0dca823c6111aca18fc82390591d5a26ea82fc37d1a5e21fc4ef8a1313464176345868d1aca19647c48b0515be21f418a83df059e0eca7b2cf6501d9416e50989a30c222a541c59059862a0f7c6b28d2f076a21fc32c868d2069415e100829d05194156057858f0bc54146582905115bd414e06b85cea0a31a2c6f88053209f19647a486c6a09b23f40fa504b80460084000813ca09312b438a5047862a0f7c5098fc70b32287c822c33f2087035c820c4ad0ba540ae6b286591a5e107420f831507be33b47c49035041e233c81583b8a063107420f9030a07f12b42e5503d99da3e2481dc20f15f140e62c780b70bc540c67c48b0515be1a2c8185037894e172a81ac3151f120cfc45e80b111ea05d2819c00b001e1652818c8f915be014c0fa86c6a05f071c361502da0520022815c917051940a632a8d6497cb1a645f250158aaa1782802c699184137c63458df08763347c80a8ade801300241d89004a04f29c43e28a6ea04b21bc43687bf1621408e1698f1aa043347c56f8fc3201a16dc2da8497092a326c06f88b2a03f1d2c605501da01a16d2809cc0f14d221f43e1831b06e208fc11a901314dd331e30185f30212331a802d00514e9406e10d90179a3e2b7c7e19017203340342db501781ca036c80acc9b092222ca809c4c90e7d404636886cf11654016506899d18013f763438cee99c31d5c41343b180120ec46708a6115a23f748028a4aa01f3f0c649900d8b0e1624459500b8db61c32804cac906762b0a803cd1f15be363445b8c9b1f861242802c0e7071228bc4fd83150c220d0420d8ff49fbb29841be8fdc9ff71d6c4254fdd8c223f745304bad82122eb27eec9bf145e27ec0968fdd1fdf3e24662820f1fea3fbc20f841d10f23c82670c3b119c200227e8c0e901c2326c4658b01118a08e4022825a99c333847e84f438c1a3d0a7fcc583154d3f4651a89c5180133867e88ff919c20e2c7fd4ffd8c0613242fa4ffb945a26f46004ff98c223f447fe90051ff23fec7eec41b04a93c867ee81f51e41095618a834101ce03847c48cc5170e21f443f868d0d1640047f68d1f15be230447b8919193623c47e181f502ea1b241dd8575040e011417b8254a00b0c545c390031e7200cc01b825aa0070274050825e85170a2c1dc500185920b4c12b4fff859e32b27fec3150c22009410e820f043233147fc8ffb1fde3fd443c841f083a3c847ee81f501ce3fb40298c210d7e194c7d888cf11b720dc2dc847111b53fee4c389c918f227aa7fac87f0d161a3443e8cc5041e009418a8ff50432083c10e8025062a194c7e18fb1119e2b7c41b87d1059e236c23883b3067216e27fcc98f013631e450f4ff5962a3fd42c385b51fef11c441b4ff5917222dc47a8d8d02ea0b3c1dd4ff38b6e16f47d5849719353fc668f8adf19363f0c24b85bc9fdf331443d887d0d1a1a2c20e8fed9a3e363456f8c9b1f86124458a88b69e730c5410e8fc11e712c562c48b148923161c24885b49fd70c5419f80e113ee28ac79dc3731a0a3cec08d4fe3891e1c4a7eec8f711f2347c7e18df180a61afa670cfd106fa3f441d38aeb1be235f433d86871fba3f8c59d8ce1143228a42cf8dd70c6e371c41f4fe3862a3f8c7f4c9a91eae343c4ca4fdd862a3f727f3c3d919d93f963008f529be3083410e8fe510da21ac2058b3b162200bc4d887151be21d0c4dc87c513693f967ec8fe30f5228827f1cfdf15e13f8636d87129fbf19ac63b4fdd90da21ac1ec840b16760cfc58880e71fb726a47ab89949fb31ea44d84fd7900e20141788f0e9fa326645048c00998b0c541ee80e9067d0ec600483b1198a3f445684fd583ba118a7e9c019002e00fa7e8cd7d1f9f1a1c33d831515d621e45528a61159a0e2c54b8371047e31cc5614fcd826e09727b1c6d90f423d8a7e5c6db0f5a1c4a7e4c6d91ec71d043864cc59ec633127d4c78f0aea20127b4c21d0d9a344c3e88fa89ec73da47b1838b1eed3d8e7b4866510de0f644358fc70f5216643328cab1ec53f1e10e8cec9f8b1e2c7d9c48f0de93dce10e86f49ed319942cc8cab1ed10ec600483b1152e29845688d7d0cf61a1c5528b5302123dca7c5cac91f6a2b0a7b9c37d062a3daa1d8c3a7076228d470a8a9887630ec46624beb859e2faa709c86f10d6384c31b4cc5934a2854600cf510cd219ac60043b1862a0e9c332886f1c2a0ec450c8cc5181d3856332886f10d60afc2cc8cab1c2a3dcc0dc80711682) (ReplayFast.packedGroup 6 0x3c744f38a1b14ae29042cb85ff0716173c20d8aeb01ae3cec1b9837106823414005800d017608fc10e8adf0dae20da167c63f0d0e19ec18a83a70b322f1c31a81691e420e2c1678a03142e17fc2e585cf1c2e14bc06b8ad307b20d04439821d0f7e287a790c67b178e05a42cc8cab0d0e282452a8a370bfe173c70b80fd17d70f645788872859f0c541c58beb07163c447de867b0c7e2f1c0b4868b0d1a16ac18a841b10fa0eec1678adf11c22444146800b041e03b41a04f11862a3faa45ac6870d161a34340831500123fbc45a89e7211a295a45ac6870cf60c542cc88b514c2292c552838b0bfe41e245ac5991fde19ec3328bc70c6a05a465586870d161a3418a88b51412265c4e98f1f14aa28dc2ff85cf0b962bac6828e1701fa14bc46683d907ba0f6c03888fd10e61eec7c38a5c916b0c541c588b517d700d401b8374916b0e2c5c48fbd0d0e1a2c346867b062a106c43e83b507760f7416788cd11fa3e1c4548aa11e3631cc11f8abe851718fc46d42558e8a302a03ec315067e0ed41d980e1039e2faa03dc009051601ec43f841f083a01f450389d314ae294c2c28f8480fb21fc20e841f10f609541c4807d152e268c50989df152a2a344548fbd15261f2c6529081160a3c3c32186be80fb3ebc7888aaf0cae194c03e425590fe21ec12a8a971346284c4ef8a95151a0e2c4548a930f9642047de88b50c8e3efa45ac9df1426268c43f841d083e21ec3e588cd11fa0c547cc8f2b07ba0cfa12ac87f04aa190432b86531356279c50d8aaf071640c212ac87f083a107c12a8aaf13ee28ac79442559e9e3c8203dc6810d1a1a2c4d589e71436295c5588a8d155e01ec7de908704aa107484088cd1f8623f445481f5155a3c3c364428b80120a2c45a8d7c91b71ea4439407d81ce0e2443f841d083e0c547de8b8906823d3c10e820f2112233c03e8c211f62236a7f5c3dd184d3e660fa8f0f0d8d22d631f83150cf61a1c45a8a5314aa167c31b816913a6265c503868b0d1a106c43e8bc187760ed414f82cf1f862b7a45ac6b70d0e1a2c346867b0c7e0c5445a838917822a5c4d18a1313be2a545458fbd0b3e18dc0b48ca511522a4c7cc887d07760cec3e187cd05122a4456f86df12222c143c0828d0a4e1ea410782090de62a3a7ccc879210220142958b0497830e2435c80e7178202740a04bc187121a2c346861100f62b344dd89f7178221f44548ac70f9a2b7c7c48fc2916b1a1c345868d0cf618fc18a8f991426277c54a8a8b07163ef42cf863702d2106c5758f1b1a0a0eec11b88b49f331a1c30883151f3228ac5018a170716106c2cf83731e36042411f8ffd14453e66343868b0d1a3fd456689bb13ee106c1be8aeb1fd60f6c7e188a915be1f34563428b801235f418a868d0d161a1c1458a07132e274c52f8a531e3e106c5758b151e763c6c68280e719262b7c1a081ff20190a2e345868d0c220c547cc83890516284c4ef8a951f7a106c5758ca506e63c6c682810b046e2b7c478891102ea4212145c6111fde01ec566841b05162baa03dc68b0d1a422420e807a9f331a1c345868d062a3e6450989df152a42361c5841b15d63cec1b98f1b1a0a002c00680af017608fc56f8341106e087436b4f999fde1a1c345868d0c223fd456689bb13ee106c1be8aeb1fd60f741ed88a9158e1f3468f8f0f11ee3e627fac3150836095401a803706f109561c58b8904a93c461c4887f083a107c7fa8acd11523e240968f10a117083c1a04ff59fde37c48444ca5862a0f74652428b91522b1c3e6867b0c223fbc03d89bb137a28b44fb86871546167c346868b15be0a2c4fb838901ce3fbc56f89bb062a0d04107900e80f7039c1c4868b0d1a0c54844807b1fea0d02145c31505360f6c5888c930c6e40340b4828aa113039c1c483151f7a2e241a0820f202e00d4019813c9e4321fc20e841f07163ef48438b891e421b0c35f89fb03ea22a447c89f30aea2c127f7c0a3013e1b2212ac38b1fde0952843c38b19893e1e7878f98978321e45754009978229dc0048f86a10b0a341dd508387c2216c15083b2a103107c20e8ade9ed71e644ea449182120dec1dbc31b1ed500265e0800914ee124453383b71af941fe43f841d083e217442c86bf1be20f842928cac876f184450589d7133619ec346868b0d0e29a484086590cb6106c43e907f15be23c458283e110b60a841d983b7064605d2840c68714d21a2c346867b1416275c4cd885d10b20f841f1878b083621f43e1907f15be2c143cb879314da29c436d878113ba1d5c386507f8fa231cc537507d8c1240fa83cc41b06e604242f94491949e12441c1907d083628e483c8a72a0fb3c7c248507b941a005c00c897c8923124452750799eae303c53444918caa282c4eb899b10ba21646f883d907c20f8c2488c0f10fa21fc53487c30d1a41e483d8fcd0fa21f345378a710dbe1d046054fcd8caa2b7c68f8085202e2c1448c89790016003c3c985250a520bdc3e986c90b7a3e5c7e6507b8f86282c4eb899b14da3b0c3cb8a71160a2b7c3e88a6f0dbe407a83cc65510b237c442e83d907c20f8c248887f0d1a21f450589d71336408c83acdf11a3e414447b85251f3112463c586551416275c4cd83a7082a107c20e8adf160a12443cb87930a4a14a45368a710d7e1b242da86db10f207b4418858908c6)) (q (ReplayFast.packedGroup 6 0x2f042db501390ca29cc78f9012998f21fc607867b0d0229a4535859f198d404e4328a77001229d452788a914e235f457588790f8a29bc36f90129feb1b5411c87229fc71b7c3d487451f9f41e43c04fc78c6e3ec616785d29f331ea4633c74520e5219603d8a6310ca0df45318c671cce2af2633cc6720522a6279cc5850c29319e5318f39159e2d8410683df062a0cfc06b86070eb612b463387109e7335941c590291532418c781486580f6002456888a710c932ee46288ca90cb01ec5318a3313fe270c567838b19762a644328f391579257635f81c90d91219603d8ad1001222a403d8ad1197621945318acf1532421c7de831500123e6431f886314c62b2c1c586e514c628cc4e186db1f8e257441b85b508e2123c38989dd0f021f0c5748f71919624dc24d4ae98aea14a4402495d81ce293433d8a3313fe270c2c088310b0616142c38aa71ee225742ba8fd115d125765538a4d0cf61b240e481f511ee257434e85530aae1c84574cac50c062ba27b8c20f1f623eac2ba88f71ee13f1e1a085bd041a3f8a7cccad114c61ea41c58a35138a0c547cc4f718d9207240fa486580f60024454886491fb16142da486594c62b3c54c8f71210e3ef41c58a35138a0c541d38acb11fa18fc32088db156621942058b810db63efe2878fa78f0e1dfc172829891fb28cc4e18f470d861afc2ba88bd11fa07d40e383729f331b6c46d83d917020cf410684ab0e253dc6843838b146627fc4e1831501ce42ac1a083d91f9e22a45658ff50516324a65dc07b15a20024454807b15a2298c567838b062a32ec33d90a5217e01ec56780091ee2219c85d4f7180f6298c1c584ad214a0c542e980d7067e3cfe1ec88da997701ec5678a6307162b442d589ff13860c5479f8a4d1f7e2af410e8fc706820f7406b8f99156640f465d863f0c123e9c69181710d9e1b447b8503d8b5627fc4e185810b2e20dc55386cf0da241547b84fbf80f6298c1c58acb216e2acc81e89c5146a383c51989c3062a42e42c58f871f7e178a81ec07b14c642dc1c58fbd2079431625690c2a07b01ec5598a4d14c640f455385970bfe40fa81ecacb146627fc4e183150b163e1c41b85e30bc211dc7a3864311b60f6419f9055207942de1c58a35138a0c5485b86650b320f645c0833f095e430606b85d29e7f01ec5318acf07162b2c7de8ad113fe270c18a8ca521822af410e834101ae3e645598f3f154e165c65d863f0d861afc0f88137213a0bc412f4cbb87160c5410e834101ae32ea79fc0d9062a162c2f088370bc61b3c36886cd1e7d3e662cc8f98a18301ec5678a6307162b4418a8009095a43041ec886710ca0cf419f820d01ae1c4c41c85d2a18301ec5318acb159e0e2c7de8ad12182270c5198ca5146a271418a88db0c7e383c35f85730aea01744a690c521732a9c2cb90b8a18b162c2f088370c2a11dc28050c38b2e17ec2e550c195a242dc55950bba14a19ec03d8acf14c60e2c18a90bb217f2af410e834101ae3e6478e85fb18e6348c85ec6cd15893e663328cbb99763e6285dc07b159e4294531838b146a271418a90b71e3a236c70790b9895a17ec7e585d1165b083459650b78cca236a85ac5ff0b9d42ce163825ca16316648204fa7843a0d0406b90b1156618642c08fa6a163166433285cea15f17ec2e7420984120a32848c0d702c5417e30689e4a0bb1e4c402407ba122417403d902914a501ee82e909100f6002420d905f1156297282fd06d14ae166443f8c0f10fa19ec52a87c50bfa36545a98a5b099e1b7c41f80cd12c94176848905d083640a482f50ad8eb61c32855c389192142a650990a78caa3fba852c5970b323c72851c58d0bc1417603d90911afa106c1be905ca1430bcc3ca8806a13f41b4556509d81463c3a84dc8cf043a42664b6879aa12f20c4379509180f600244539090a12b0e844fa50938b061782848cd7d0d0e2a944558ac9083621f43e187c515861b7c3a78c0a93eb18344fa508fa01a20da846c477097942063008ae8a0b70e246528f891609411e2ad857e9fff181c81f4f2b9e5618d203dc07b1ffe297c1be9046a0b31e843855047a08e40a454a504794be411c8368aaea05722cc8404fff9e3e01ec81589d3132e281c20d887f17e61a346978ffea05701ec814902b083641b482d8a8ca05701ec6be8681208e40ac82c50478b56106c82350898ae61402842c71313ba1e1a83cc9dd0e1940c632b80e919a93fd67d885ad0aea1afa7f5c1c506e53f3e2de85b90ca63ec27c3c6471f0d3efe31f8e0f05363d1e36186bf038a07d42ba8f469e7f04bc7068f3e9f330e2c7e38f7307b232e27c3c16d0c313e16280861e80f701ec6be4f2b83c618ea794c6c70a461b0a790c5270d7d395630d84ff0efd0b3e0d680c5020501ee03d80090cf61a1c1678acd1546106c43e88a9158e1f146398ac08daf06b42e942cf80f616ac7e782cf0d0219ec03d8009083621f436b8f1d11522ab43e28c7315551b5e1c6867b062a0e9c33286d7178e05a41da83d910e619ec33285990c6a2f1c65586870bf6286428b8af102fe272a5f5c41b116b08fc78d46d78b32199465585cf178e035c0d680c503160cfc0438bea859f1a2c346807b062a002416789fb145e2984456838b0ff6106c5758d0506e2021411f8e54859f22d431f86870d161a343408315059e) (q (ReplayFast.packedGroup 6 0x2b7a838c0150026452470389c11fd22714017802b107a174c31f918710fe1b0c20a81ed08ca118418683f9001226827f4d1491dae3fa2703d1491c0e27148388ed71122224c3f487e71022234c04c4ed788563b5a838d071107600bc01687131362004c00a914912fa2d7c4c0838106220cf410e89990eca462a838ce07138a004c00a914912fa0f64436898507be25842158e031122224c23087e703ba0262703c01500262d7c4c0914912fa0e047038765002600548a4897d062220ec017802d12ca41c41ec833d043a26c43d08712a0e3004c00a914912fa381c4b2907108be10541888371047e1d2c4da5071862220ec4c3802f003e00b417788190e2626c410e834104be039c070894b106e404446180449c0f004c00a914912fa0c4441d8e071362462c4b2821d067a0d041ec80e7132a41c41778257046a00540098965107608fc87f89b4a0e30054009918b12ca21dc8a4897d062220ec22f8467082a07e48388961084e02641258371047e26d43f18736a31700a4016918aa31b0874378518983d2078c1e95187907a00bc01580150026174c332868112b145268a489c5230e00540098ebb07b20c944d08409231226128c5c30d050d462600a8013107a217470b863f02d232ac31b89a50c9625628c3c325134219ec6be516b8c7e32ac32a89a4a29345248c186a90d5645aa8a4d14923071f6c44751499352452475d802b0052004c76e9183230a26540ae843b11221fa43f38098a30b00540098b5f13020c44089838706e5460e33d89a9002a004c01580290d4e07744ac815d0b16456658f8976a2930c944d08415083627147f4c7db11212d7e5af899d002600547f48ebb081226141ec9159229245844d24fe996be0e544ce4b5f802a004c5af8985114e3fa28c0c6cf0da22c027f4d1591772004c00a91590c021d6c3b3884d1362259410e8fe8a2ff45344364fe986f645648a489a50bae0c447f4517d847e095a5afc01500262d7c3ad87670e9e1d844d8896512d200748bdc21d17d145ce44886ab0d5210b404c4b5f9076381c4d8915922922694300884f16be039c8b94b5f802a004c1cf8b5f12c945e61d0884ea2db1d3c4da515d912627128acc015002645644c2915d172645744d48013002a45644c2860722da26d48bbc74f22eb229c425516d934a20ec8ba89b10d9a45da8aec9a9002600548ac8985107a45b48ae515f805e00a4034904789f2411c27e515d934a457400a801322bd45de2c18311106d45d601686e51fb242b28b9c3a1132945c611f8964a2df1fc404c515d8cf61a1c4e28899112610ac76b914d22b945668ac883d00ca01a442a867922db181c6fb4ddb8f86376a6efc42b1bbd45ae6fd8098a2d31e3400e5167962a087c10b80e922cb125c8adc49515f1456641e8cab134a004c00a9159130a195441d802f005a456c455801d10b2458e3c5878d0e2626c28adc83d19562694009801522b2261432a8cf722b5458632a885ca2bf0e846758976a2b726a4015802900264574195915b138a10ac44988910cf63b742b58ceb132a0e840ae845f03f20b7c04c515d872a3aea8adc9a90d0e33ac5e9cbd3132945664539157a29a21ba8aac64122a707b436151518fda3bda8a7c5630c754536009914b88120fe41955149907a17f46fb51478fd626d28a2c7ad0f5601c28a1c23f0da60dd408b88b6a28303fc1ad513f890e156c269513d896e12e4570513b881e10440384b5d90da21ac207841116b9313e436886b0e1a06f46275139830218ea89bca99226b195466e51338caa16d2898c47d09a544be3428f0aa25b0f4415983d6a25708a438651298d9620e487d86eea24f1bc4892c8330679448e28e8498a24308a43d687ab06b20d740dc807095ef085c57b45458dbe151288fc3e50f32216a88ec6d1062e20da88bc6cd0f8a445c39051198072446288bc7c510f6154c01c887d222e0754366878d21c222fc4a186ef0aa611ac34384baa237246c17a5119960a443288bc2d11821445641b837306e21b4c085810f15c5444e1ef833ea2230e4c623510f83be0492886c5532217075456f510986e60b441ba510781b20c6419f4bdb8b9e17440de8bda9def20ec77b51058952430a881c0190079440634a8c20a1ff1f6439b50fd805600bc2ea50fb891e172a87cc5850c3143de0618102a1eb0c2c4155053843a414c1a050f3897a1792878c205044543be3c68804a1db14ac84cc8cf213143ae32786511ef543a62c18a52a1cf2b7c872d011106d438e019803713d6087412d50e18146028440550df883a43763e6887c97a31ef45e850dba006087450f50d9807200d42f250d79a3e43564608044a1a7097c12d82c505ed434602e89528c93187c30a817102da192457c50cf892e1e3c7b942558db20952866c2ef08b9421e0048cc71156421a865c721217320c42f05087998e219453b8a71210e19ec340868714d629a42cf90b8a19341e485f8c9b218f19643c98858a17f196c85dc3e310b942e630085f1099242de7da8a6ea10f21946be8a76a0f30f84809c79510b5331e809886514ee106c6be867b0d1a1a2c3438a6914e6282c4eb899b149e21f478f831b1e3634146639083047e08dc51c8a6f202e31cc533507387c2216a831c97b0fa540f6099825ca02721940048a75114e404a5e0c31b06e63cec2c480af016e) (ReplayFast.packedGroup 6 0x458c8a6831116be37441b98113132a46cc76b8c0f13893b5e8b1889d1dae224a8ddc4c91369467e26485f8a30f374443e51858a42148c66e517f8352069466a51578c0617ca6e8d157138a458c83884151ba1455e00a801322c620f4210841b08462584192897d22ae27046fb91870bf618244d48977230a2c7a8abc01500262d7c8b185b1003a20ec4c78987005e00b48cf87cb15be347c8ab89b11fb21c4a8abc0150026455c2d8801d0622263c4c3801f22fe40443c8878f106e326c80680e9042e0d028cfd19f0c7e00540098b5f0b620074188883b131e261c017801f005a46ec38989b11be23ea456f8d1f22fe1e448cc80e9193546ee00a801310f6467c8b1914d0b6200744c789870f16218c402854915be45fc5bf89b0a33f458c8a68015002616c400e883d131e261c6558873134a1e2c8cf917f15be46de3e591a38d1621ea8cfd1b722c545fe8ab8311130e007c8dd5071a2c620ec33d9071138a45fc8cf8863234634743bf519fa2c60054009914d0cf616c400e9071138a455c188883d131e261c00f8cab134a21cc46d878b1362467c210841b08462584192897d10f61f2c56f91bba02220dc37882172019467e33d907110fe27128bfc67b20e2271443f80150026458c2d8801d20e227148bf87a913621e2c8ab8311131e261c00f84210836108c4b0832512fa467c3e58adf1b1a404441b86f10dde11bc10b88b6a33f41c45cd89c4a2ff45fc8b15071a0e21e2c8cf51b987820a628d1c01500d2468a8dac15d1329468e2b186230a31467e8b1914d1d7722744364b5fa2c600540098b5f13020dec1c0899d229a3aea838d19f234622348b18ed7229a41c475d51a3a33e0054009867b22c616c400e88910f86201c177914d234621bc0f68e42a347458c8a68462a33f22748b1c0150026458c4c2518f84920c041765163a2c6468c42c515d87be216a8abc01500262d7c4c0915706f60e044ce8ebb07b245344c2916310b5455e41e80150026457408b810b139626548ab89c10bfe37da8aec01500260c4441e918f06e610548ab89c11bee17ec4d4858f0bc619ec343915ca2af0054009918f0b12455c2db919f236a45344c25157802a004c31f865522ae26128c7d1bd134a463c4e291bb002a004c32a91b8a3770054009918f237627128dec0150026463c4e2883d005e00ac2e9863f2377467c8dcc89d1309467e42c9163802a004c2d8801d107600bc0169162a31f21dc2d8801500262d7c4c088ad229a463c1bd83811d7626728c7cb5f10ee16c44568015002620f4017802b233e27046fb85d3230e19944ac85930bf6463c2f189a8a33f00540098b5f10ee16c4456914d0b1246d42dc85b70c82467c4ac51b791b626c28dac0e101b626744ca91b387263aea8cfc5b110ee2d7c456914d0c7e21cc2c4801500260c4441e85b3231e03041b98169082a106c31d896123231dd41e9518f805600a400a80130212045c08589cb132a180c0af845902c516c600a80130b62463c4548984a31f468c8cf89c50622263c4c3801f10ba21648c883d9055a26c43cb8df1231e1a348d989a107be42fc4ce8b051ef62b7c75d887d06f634128d9d19f138a468c42c885d055a46444d88797231e1a346f8801500262d7c4c08311131e261c00f832512fa0e0469791b1960a46be56f91a98842341443e518f9be221ec43f898f130e007c43c82d51b62463c36151a7852e1e028d1c83d22d5467e45185b0a30b20f4017802b002a004c2c5858312b22704703c6650ba516c670385b1138a1f6c838c0150026223c44881e9082a3b5c2168393013225dc3549185135116c6703837b0ff600540098311107a20ec4c78987005e007c0169071195626948cf898523521c4c4d885b113320e441ce897d12ee447c0738c2f0682469c10b865d1fe516c64d8837b062216c441b91ad235e468c42d51af8cbe197436886cf06f60c444c78987003e215c3cc86e90dce326c19e85b91602267406d8393132946b68cd88588b630c444c78987003e46bc42c885d0f321e5c8d686ed0b620d044ce832513420f8c20d8ff3046e3c6a8d6c831131e261c00f85bd0de606948d651af9062263c4c3801f0cba197c2d686ef0de61e648d6c211196946ae2d68836a3531fec8d487a1136146a600a8013130a0dec3c5885b10b206a432e8311234e468c4b251a786f6263c4c38015003e004c1c8839d12fa25dc88f80e719360d0410b8fab106e469637585b8a34706a432e8311131e007c8d1899d064a26841f08d7d08362bac58285571e3634144b9823f0fa5468e7b9821d234316cc1a0519fa0e245263d1886aa0e301940349071229219e28cec7d9203d466e41b86e70b6946661a091978dda16f28cac577232707cc3645191907600bc00a8013005a1c4c3c587b310b22612838c015002641c44c291498f4645fa838c63f107600bc016885910ba1e2c156871313621e5c8a4919120e221ea8c8c63f131e261c00f887905aa1b0c6f88db1231f071c656514990fe41c641e8df7002a004c3438fe98bf6272a703c01500262d7c4c0883d1076263c017802b003e00b48a4897d1c0e27042e9863f1fd22714838898510b221746b2878b055a0f641f389610e2626c43cb8381160a463c20a83c719fa21f28c7c63f131e261c00a801308be0bbc1868965043a37c462482570476)))) (q (q (ReplayFast.packedGroup 6 0xf424c8c02f0056005400985811956174433289590b163fa216bc3810626263c00f80e719220d04154899105ae195c32981ca85af31241548df105ae230449089a103e60fba4d0c04702810b5e4c78987003e3eac68f81ff040210843878d0505ad2646073898f003e324c2dc81a90a4e072e1f788bd1249026600a8013073a264400e8067138a00241fc8381062616c44c78065005600a400f802d039605740b181f913421114180845b07a202645bf818d0a8614544d88bc105061d4c4b486cd0f8a304439086090c0626944d48687096e2cdc6774bc185de00bc014826b049e1b7c3f6877f0f1620342b784c709ed268600483f90b6200a4016827d050e08d41b88415079e0b843a9824e932300241fc8029005a0c348c585a904fa1d34213824e8b5322a463241cb873a00241fc8381062616c4032802f0052004c016810906e60dd420a823507a20f3c13e81df05b204ac0c680990b3e1a7c28a86350c7e072c0f6814d0d9215bc26284f4839700ac014860302cd002603389a1039600242d48995138a00540098981130a458c4be83811322106c4c78987003e303c61f887d17e62f024c8c013002a458c4be8381138a106c18d802b0052270403d839d06e604240b185ff181e26a22d4c015002626144c885a9138126464e28013002a26144c0838722c625f420d831b005e00b4073837113222f4c4d887b31f921c544b4875922e1264600a8013130225f44e2841b005e00b400e833b1322421c4da89b10e8e31f25e9c341046a00a4016821d13320c343b282809323039c1c3841b0636263c4c3801f068235f443e8bf306e60dc40ff81d31a0a042c56f9011211d16a64e2802f005600540098d7d0d0242946b34009802600540e5898500ce27148b1897d001216a41bf8e0713963ebc4e085fd0b2e37da2d4c013002a072c4c288a717a500260098015039626148b1897d114e00241bf837d132a3a4c4cc4009802600540e58985114e019c4e2899112b238544d2916312fa268420d80090b52039c6078fda8013004c00a81cb130a458c4538067134221341cf80089c0f26846b5c41b06362c8a358c02b0052004c1d08f5702ce058c0fc812a8b5316a42dfc60d132916a64538013002a458c4be831b067e0f64437863f192600540098583088318044e543578cba21620e5c9a1002a004c0e58ed712f90b2e00a80130caa45ac2cc89c08397019c4e289a108360c6c2d8898f130e00ac00f802d06ba0d7c1bd83d910ba42fc84183b318922fcc1b8865919360b2c68f40678b62019c0158015002600b41ab81cb088226142d4842b085a10bc14c80990b7e26741ae843706bd16fe00980150d4a3b1c2b189a107be1e143c5885e8b53004c00a8441130a072c2d880650b5235ac4be903512c216fc7828ec719ee0f422dfc1cb0026005422089850b52228c00e8d6b12fa40d44b085bf0b0219ec2d8802b00521a8431789a91dba0f4458f8453089a46d22dfc5b122d62e446a789b08b530d5c448444186ae072c70389a900263b7444e867b002a1ac42c08891085a10bc04c86a50b5245640158029229a21bc2df81630882057a8a6c02b005210ec21b815c9c0f22748b946b183960d5c3584d679c0e2562358c013002a458c4be8313113a16c441f88910d9610b421780990d521a944d48a1d12b1072e1ab888f002600546b3897d1142260435881cb112d40be344902ea28f04642f15035802a004c76bd0291aca270431f8ec70b3232aa0e5c015002622744c28313131e00a400f802d082a10ac221844706e20dcc4d0823507be359485f827d076a19643228965039640d26b3c5b1005600b41ae835f1ad610dc44a4357a2de0d5c6b3899d085e3b5c4d49147112619ec2d8802b002a004c016835d072645628a3cd6b13393b5e4ce842f0d5635ac4494ebf917a24941f44d6b8b6200ac016835d089a0d7a6b3c015002645bc1ab842f005e00b41898d6713961aac449889d1146261400e8d6b1d8e20dc6a788590d963b5a6b5c5b1002a004c2cf8ebf1aca25840c38d6a9d7f167c00a80130c7e19544e085fb1d7d359e8b783570bae0c4c8a38d67229946ee3538892a29b16c441b86cb107d359e4d2842f0b62019400a8069002616a43538893113a261433c902912c2061c6b38638a28f0054009914d038200ac01491470b32256433e8b1f0bc6265408481f9236718240af51478f8637dc8a38c61236618244ca51b3802a004c4c083810626263c4c3801f02262c7c88483750bca1a1411f913d1a3e0364460804702794536217801500262284449867b0d56079c0ee89a922b200ac01483a102b90d5e3e1916f038245342c0842f012616c400a80131126228c00e87eb12d2093c1ab8b911361453600a80130d4e1aac8a64357906a20c44c38015003e004c44e88a1130a26043c68d0913320d5c4be83811a9e201432d911f100e1c3c84e43578b6200ac014802d07220d5c228827ca2df1fcc8b7518787f20f3a8b1c5b1005600b469c46b18b620dec1c086b1133945364ac858b135141c61f983ce9daf2c0c4d84dd185be0c3a61fc41f187d2d7e1c68c908b630c4400a801316be37441b9899122c641c4084883d1dae272c2fc914d0b6227128a6c89d190516c68388311002a004c5af8dd106e6042441e8ed7139617e42d8801d230e1f148dd4ed7a0e2) (ReplayFast.packedGroup 6 0x1b7c1ad89690ff206ec3e287851a1214c474c8964a3d30ac414c51d78012475a584c00923be22744bf91e512c210248e8803d00820d6441e8c531afa2c244e551e5a3a2477c44e897f23c200742048325188e0d6c0048325011a372c64288730376479420a8c0f10fa21fc4e587c50d0225a44ac86df1cbd4796004832517c20f3c0c682b1162147468ef889d12fe478400e84090726110c8e8896123ca479e6428872a3cb00241928be1011a372c8f281b1031a0f3c58882b106bd4746004803f008247428f2c009011a06ec082866512b206343408be11afa25828f1c1b308c5478645491df8812321443651dd836e07f28edc3811a7937361c88dcca217152488551d98dbe473e3f5873e990b002464287a91b962bc420887af0f621e8c020803b0122473c33781bb096215fc1ad835f045e09d427b51cf80121ea43d1801d1b962bc420887b10f16473a642c0091b962bc420887a3003a1ea43d8878b064a32148e7c86f113a473a8ebc7c30f8a3ae44b44c8580120c443d489671b962bc43d8808f0122218c3378b111382256464285851dee1f0c6cb883712fe1b343f58968a3ab0d6c1af8399045d473e8e7897ea3a70c9421a51cf801200fc02091cf12c2474657587c30f8a30e44b451cf88220c948e78391045e0d7c0dd81ad10de110c5f051cf80120c942088967007e00ec1ad8c47037606b4106822f10de2f845ad844712d21d4c14251cd8776081e1038246a3971a1c35f4af7892e125457b51c98cca16644398e9b0ba51ce636f87d90e71471e5bd84b70a0611ea8e1c6cd237a46d48e091c2a38b17942a985e2a36b2d6c4ea91b4a3873e5c56f8257054e2c128e0c23d20021c8a8dfc1110bc6072409d51bd843646d61088af8a363085c18b8340a317044c09d48538ec6214a8b9c6df0fde469a8b8c58b0cfa17826afcd5f09e945be34b887ea2db445c00e516b88c2117441088aca29b162c8a64bf197e20cfa8b1c415112d457e2b784f6a29b1a442f150fd906a324a847c69110fd41d62c5906f8cfa178a81dc8a1109540d62c185e4a02718d47f4c56b0efd3f6e3f886a5112d3e060e381c910fd32ae44b881311252c0e18c8836938b1b2c58149bd8db63e024d8c31f1353162441b49a58d9215242bb499587fe0d7a4c7c4950b691bde325885c8d63161432585b68b7f092439e45b18bfe41ba220cbf31e7501a62f784f480cf241411140658aa61c82017c90b048d00b614b843107ad00ae10c903a80531b3c45b401f8d9a25a200ac751109d004e2cf8958801300240098015005226141fc801f137a229c4378d8b005a3aa44be8067138a00bc01584410d6225dc03285d10b2e263c4d4406586fe0c4c2d88065002a01a400989a50ce6039c4dc89cb0b3e2134424883f073e1bdc4b282cb136111060098015088216fc4c7c687002a004c08989b9138232ac4ac858b0bc500a60098015003e26f401489c110aa181c032802f005601a42e890fd0b3219da014c013002a00b400f89bd132a25dc4c789b100ce271401780291372272c3ad86010e2a13f4424881b22bd26e63438cea932b263c4d8801f137a183400f89bd0742004c015802902c6059c0fc8eab0255263e00f89bd00ce27144c7899507420054009860d136a00748af911722d926d6455876110a5263e0098015005a002400f89bd1d5225f403389c5131e26d44dc898712c93f6607382ca93730054009839f0ea2462c00e899d8f1a266632a8858931f445c4dc898713320e7c3b1918a930f039c1bf8313059708741a0401f801216c4015802d003e26741f9835e8133092c39b401f8012019c4e28015002602644b282cb1362261c4c2802f005a007c4da874518f9007e1c08313131e00bc00a801f002600b411f837108421b6c389878b0f42216442d801d07ce0f943e2880510f61c9c2919118930f00540098965059626c47ec802f005a3f82165c3a7002a004c165898507f2261c490821d07020c4c1a0833d034a0fbc02d82a5055a097c8c68f730d9e24cc460804501ce12624c3c013002a261410e83810626263c4c3801f06820cf47828fdb231a20c436886cf160202c407080af138244246558d1f12b21a0443d85510c3d3f6e0d28013002a26144c7801f0f160ab41f78927119e1e3c4dc8e07915221b2165c21d07020c4c1d3898f003e447c1a0833d07ce3b7464d88cb11de24dc78282cb01ce03640b98e0710621bcc23784989e0b108c1b981d310fd3b763cb8f7305af149c42c42cb843a0b2c16b4ed7816205ca16bc381223e007c189833d07ce263c42c87971196238c1a0898705ae03b4057910920e90b5e4a5919a85970e0410e8313067a0f9c1a0911f131e261c00f8857231a3dcc36886cf0a4e2c04057910920a1026600a801301320b2c16b4e078626261c00f8837223a1b3c580810b01b203026fbc3e52025359e2118b13821e0dca165c2cb1d8d2646589837485af026403389c513220e04189898f130e007c42e88591a5e31246f883e50f160b5c4d88797236126460178015002600b400e8d4f136221643c58fe085af00bc01687590e290266128800900ce271400a8013130a02644bb8013002a26141fc83a70b6200bc01582d71382264465589590d022f0458f863f1396165c2e94cab805e00ac632c66517a716642e94bc18d0221fc30c841502d2)) (q (ReplayFast.packedGroup 6 0x28243438a21139202ac05380a501360224043898d0116044c502815f01ae046408b8ae1091e428c27a84b30bc2160c43d8a150f9a1f2c07f8adf20f646c44594ae181ae0224043808b15c216e450a80ff20f608749244ae19392026c4c688310b1a21ec37987cd0f96084457050cb9bde1a1c51085d70156029403184fb09fa12cc23e84b1219617842f38835021243ec7858a04a1f7029c0528089010e022c0af816501ae03fc83d8341043a0e7450450cb814e0294043837b070e2814730c16502ce030c0954def8902289405580a50e8a2e0c27d8a1509662b4e2c186870bc1120605580a50d0e12045698a150b06178425984fb0eae308c51444819442120431f88fb249e28c2569c7170bae36e43ab84ad145237bc3e290ca89031a1c51085d710ee022c04386b515a628142408e61014e02942c091d10bc637bc08485c12365398636690fb0de6493410687170bae02a4052821d141236e43b28a2918220e747304ad3944221dc2eb808701161ad4240925124a643ec09686cd1392026c0448087131a022c37786f30f160aac92b8ea715a628c466691171b621e5c80287d124b70174582895315be3e0492cc5770d8d2b4e030806310e62f1c56983ff059d495e36689c9013626342c5908f229a365c41b85e105aa044408682032279120604480870116018c50a85830bc237bc24784b1191a16d4240864124ab18d475352538b9e49462ce859b1b95493e34389c9013626346d88859199a401460787990f2e1f448178caca49b2834925c0ff0b9d492637988330681491e27d913109f949162478dee9c4f02a40538e26a4871eac252877f0ad21232920c26108b948fe1868826a47b1034578523b87fe3a1a759c8351d6548e600d8104a46b0d741ac81b9246948de192835907fb0fec1fe8070a46b0afc038523385aa1a1c7ee858303a217842aa8c8ea46322fc4bd522f8d0e21ec2f08555097948b632286810c35437616390dca457216442e879307c6326a914c3f7030206fa913c2ab0666017441b896f0dd21e6a912c04b09ed48862cb9220a447169c35181850c6d48862fe85caa43f14fc0de80709f3b16447ce41ab8356063290ec6811b2e16d424b90f910fe37c435f81cd05aa2bd290dc40110d93c9e30f8615039a0674793521990de21ac2018c1aa42f092439b52159156485423081f700e14856455830b08bd484e261873aa4231aac907c42f1125483644e920b8fee37e2904c8a9061a20ba903c3270dbe3ae41928ef70a6611fc24287350e7e092c6c9874d0f81481601380250de9480e4d8831d116d316620d8aeb06e21f0c62c520181f204040c6514f8b32453c5e351ff940a006400b8976a3fb0c4c6d951fb8aea194c8e5513f89fa44fc27c51f9a3ee0dc41b9823f022629128fbca9f116a29ea8f8c35d019238228f2c3d9082a02a405283f9086e28441898ced06e2083410e823504fa2822851c46b214547460448087011616042cc85e10cfa3a9a5aec78b0f0100260048b5ca277002489d51038012440a5e8c00917a1451600491449c4300247104e1b8012386a890c0092241313e0048c4e97b700245ed4e138012384a812c009204930060048c0098eb002463a4fd380123f4a7a8c0091ea125560048954811f00240474ee380123b8a77dc0091df5122e004848a811b0024046403d801200f2048c009012100fe004803e9de3002477840418012010275cc0091d713c4e0048f1297ff00245ff4e8b80123a2a707c0091c1d1ede00487b69c5b00247164e098012382260dc00918351ee600487b898f3002463c4b8180122e0263dc00918f52c460048b10969f00245a74071801201c2585c00916152bc60048af0961f00245875167837a06c41e95159a2ce33528a5c83710b234bc23786590caa2d1a00fc00923ee259c020915923f6452c3c5803b23ca007c27b853923f145668fd8607001247ec8e8914b107a372c8ac886f09d2174c0dc8af0a2b3002401e804122b200244c091f712ce452c40b801d23e2175c44e8ee2a3f700248a58dcb15e200248a5883d23a2172c29e91f7091e173c4b3878b008200ec08081b912fa21bc8fc84fb0dde3dcc36689650ea625a28fcc0092296024440d857ea3ef1ea48a551f1801200f441e80410bf2272c8e8914b0f16372c8f8858b12b218dc57881ad0ba6007c2e751f58d2221ea8f9c609020547c6004883d008247448a5878b107600fc642897d23e2172c24786ef1ee61b344b289690ea61cea8f8c0091b96452c5788195190a25f43d7803d107a01042fc89cb0ff647443c58311007602440188957126218244bb857f071a007c2e984f701ae06b48df91b1068218dc10e821f12b2259433e90750ea617840868969096e44f458087c923df3ea464d401f801220ec01f8041091e13a4377873b003d47960048dcb1c354746004914b1b96218c434866f1c41452e004803d0082452c8accb6b1395452e00491d122960244336857f0cca256431f803d008200ec2c5867d0d8607b48f691b322b1477e004883d23bd452e8a58872a3c314bc28c51b9856646e28efc5fd1de147460048dcb0f713a663e1873e961300248e891df113a4784204808f23ca25846428b0923d23a628f6c1bb0ce617242e284f49d3321cc4bf8e990f0247ae3e18aea9d3300244bf801d011e02446e586cb1076) (q (ReplayFast.packedGroup 6 0x20a2780c6fd14621b6c47d8a211986123c36586ef1bcb1e2c5c54d87a3ca2242661c0870112022c6618ea70dfa28c436d88fb1072174c2e586e31b9603cc6c34cc38dfa28c436d88fb1072174c3718dcb01e628143948a2d0116022404380f920f60e34062863b0ee24724439831519852b5e3328ad69b9b02ac05284ad09ed350e66e8a148dfb1bf46a187170db2231a6a1ca2523a21bf4397863f249e28d46a188589ab306241ea4d438f1a28a4650c8a319c91bf641c8ca11b9a28542e586fd0db62884241848f1a861b2c044808701161bcc377878d14521b7c6e580c301f217cc83d8db9043a35626e6c6db0caa350c06b85b71a861bf42d588390112021c04585851d4e18dc9308b569a87350c5028ca11072173c50a86551bca28642c18dcc9bcb1bf465088390be212242f98d43140a173c50a86550112021c0458dcb019618dc75385851b9b1b6c64992611419350e37e80a7194220e42e78a150caa02940af81091a86373450c85f10912372a6e6c5830bca491466e4d439942047c8658a18996f02a40528089049e0e141c08a091b9a2832650c6db0dfa022404380610116288436f86e3144a372c0568cb706f6379483d823319423c0450a92271a8628643018a0501ce1ac4753908b14220c548894d43a23e456c0738d42a44f19747e8c79710b1350e88f915b01d2160c4e4809b131a489c24a8af71a863f44504522781d21b2c04d898d0dde1bcc3c69226a2b7160c4e4809b131a46c466a85b90cbe19748ad4f01811602240438de520f601841198ca10dc6372c37e88390ba603145e38ea70bf62864365858b1a05328651086df144a1b2c05580a9014a123c37786f309d21e2c3c6821d1452282465088289bcb28843718dcb10721b2c05580a91e0249842e9848f0dde13a42fd878b0f1a286451488290f861f6c6f252618dc6372c5108f01196e1bf441d8839015602a4044808700c2022c50a8391045e0d7c1ec86f71d4e18d43b88777089a216c415878d1451422e41c8b289a871b2c05580a9014a2fa43788a290f16422a65bca210dbe28943718dcb10761b2c05580a9014a32dc6a18f0106ba08345f486f10de628a43c5848f21171d9427b8d3310513c0637e88390112021c04580d7018a03e431b8a150d623a9a6a1c6fd107620e40448087011628044fe8a1501ae0314358908a996f28843948a2d0dbe28943718dcb015a1b2c044808700c2022c83d82331a861e5c3cc8f0114120e2c733821d0de647046df925f08d632da92fc98d0136232c4e4925f047222da6dfc3e71b7e0d1292fc9c9013626344658c9b116e243c18b9255851e082a780c0a9014a02246a9c24f04f9350e36f8a250dc6372c05686fd10721b2c4e480a9014a026c0448087131a022c42c86f10dde344c10f8217091e149c504827d046a1c942358b011936197c3288a151d4e33fe2e980c50c6d1bf637e8a350cf620ec41c887f082a1b8c6e58f011afa354c50846fd99fe215436f8d430dfa1b8c6e58a210f1619ec36586ef10b2123c92f8a192146495237ec0ab014a1b743ab86fd09ee13f42f58eec9a87018403186db0f8133fe67f8d43145202ac05487db114620aa868c19f21a215da92fc089010e022c35086451d4d350e8e88d43143219ec365878d0dde1b8c8518dcb10b24956293883901360224043898d0116195432d8a150932174c07c893b20f6447c02e4d43a186285432a86db1a8533fe241848f10721b2c03186db1442497492a8a2919fe1d942748a090b9e1bcc10e8a0d01f2372a92ac48f0d9635ba67fc0ab015220a4443882e8e531ca48e84caf8cf619f492a48478c962162394c7290c0e1b7c4238a290dca1ca405580a500c649743008761195d211e93086df24be28c43c686e50e5202ac05280630c0e49744238caf99fe122427b48478e52181c50a8655144a211c3b38caf1411498e3bb8634a4bf497c48a8a0ca4c31804394525f8e521b7c30086e3144a1b943948b3b0c0e33fc3b388431412344c3c5878d10d628c287dc3d906891ca636f86db1442497c5148729144a228451a911721f5497e4558728995f20ec36586f11a2621841068caea4bb120c2584dd79bae21ea929c8390112021c045867b0d0e28642f885f30d021224926cea70c6e032c6e550fb914e28c26a9c1891bb218ea67ac1890c7532be6578a0c8e531b6c510808b0112021c424884d16761ca4518886b0f161b7c1ca907b144a1d9c92647298e5228d45fb8a291442445c6ea472990921ca43b08a2899cb02ac0548d528e531b6c4268cf514421ca487d8a31109a0dec672839f141133967338a11193302a40538c988e5343ec518884d10920224043808b19ca224439486db144a28843c6839520f60e7c926cd131411474636d8a20a1f72cec437884d10d61dac21b8890a1cb11942158412a197175c05380a50112021c04585830caa16dc06b815f021204ac2f19075019e032c33d908b8c6e3a9a5c1c745170540de18b908a9bdf10843e6888299f72b7c4e4898d022e0dac8724c5b8b3640da570c48f18b62162240c481144a272405580a5131a37bc510868721961d4c3a58a0914522b842f385e310f612cc418858f0b1a1f2c27a84bd091e24fc379821111652b862408a251bde432c3a98a09014e02940848ae106f60e3c67d4ae1821228943a58a290ea6) (ReplayFast.packedGroup 6 0x37a42e384090dca23ec43b820300be36e4612844306b63a5e74b81049cef08343784de988121b9447d88770152029c1c9845d082a36e41ac820d197202ac05286f516b6123c5128c0f1432180c26484f49b73022404391d28b8f102437288fb10ee171c2478de891930bd424c88c9123d171e37288fb10ee36e42048d5b0dde1bd441986cd041a28942e38de9840632046e580a9014e0224043859b1dbe174c1928349086a11722e3c4090406171c1b0835f06f60c946598a1108fa31626dcc84d145a1b9447d8203090228642cb85cb093e35fa6d6c6cd0ddd356e37288fb197135261898e769a1b006c081484d9ab6285459d86071b5a28946f48a29222e1f1451888a71a1a3e8c6f09221109a352426c8b6a9a1b28943038d0d1b7137a64558df51bd136b66ad8a150c0e02ac0528d1113f21d3c50c83a109f61a1c50284b31e15356e6ad8a2524ee28c46d68998961b2c342da52779ab628944538bc91412022c0448087122a41ec43b80a9014e49dc23383f9210e284293bc21d06f60e845028fd98626343a6adc089010e022c6ad8a31122a41ec93b837b073e0e847ec527790ee356c5188915114e02a4053846707f228444258767210d356e6ad8089010e022c88b8a29115649dc1bd8395073e0e8483d8fd9941228141898fd8a4ef02a40538ce308c9356e05580a90f861f1451488ab1ab549d60448087011619ec3408ea724e218da939c52b0a4a1b22938c51724c549be3668722a4db1664753526b8c821b0a6d6c78d14521d246d652698f22326a933c2031afd49961198286a4c702240308dcb03120a62930c0c7107d495e3c58b30a4a7035c19f80ff1419493e0c48bc6a49b19443278b049d8b129c76252458532489e3fc8780a3cf21fc0e885e2a3a30e0483d508b8cbe2172837c0a7014a017c80dc16702ca030c0834d639ac6059280ac61510b213fc6ebc78b0efd37563a1884a9b9346b424d4da58b4a20fa67dc7cd1ce50446088869b0bc5339e2ab90149653169c5944ccf840618dc41f83251b8d32462a4855710091ca628b86348dfb160c2f189c9013621ec43f87cd0f96074467d42039baa080c51a86db14421ca451686fd146223ec0448087011633a444e886b10de30943b58d8720f5080e36d82030dfa28c447d8dd7145222a48a44bf9871a32440738bf89987043c0f8813e92bf07c43614203a0361b6c5108cc3142a1b2c05480a523a208344af86ef092a333c10881ff04062824845827d06f60dd2667cccf0aae19ec67385d70db61bf451888fb10721b2c4e4809b0112021c4c6808b0dc6372c05688b3116e24fc25d872505a636343418dc91d4e1dc431a4ccf99ce175c36589c9131a1c843918553097607fc49f88b30dc602b46e5495fa3a2330c50a867b19ce20e436589c9013626343c582ab12be1c8439184b30aa607fc2f88603140a3724122901692bf1bf451886db11f61e2c8e882ab14421bb46618a15139202ac054809b131a1f0c2ab895f00b21e3c2958a290b6a20a466787650b1228d4504868d0fa208441d8495f8aae474436d8a210dda1e2c6618a150cf6339c2eb88390d96272404d906f0e4a12cc2f88da5127e257c6e484bb15be11d43e885b50c821a728e8c6db1442330c50a867b19ce175c41c86cb0de61bc424b849523a21c9439184b30aa612ec2f88da5127d474636d86cb14421bc43c58cc3142a1bcc24a849719ce175c4e4809b20de1c842a984bb16e237241228d8c9b931bf451886db11f621ac3468dc8a0df0b4c83791d10d1a28d28e8c6fd14621b6c8e3c8fb1bc941be2ab86fd14621b6c47d878b10d6272404d8adf1b4a494c6e44da58dfa28c436d88fb0f1621ac3018a051b4a330c50a86db1442026c4c687fd0f223f0c8c98b04a0371b6c5108cc3142a19ec67388390d9604240e985f30bf212cc27087210e4a180c2ab82d3140a406c37984951945406e11a8cc3142a1b6c51089c90152029404d898d041a07fc140901b1411339e045871721961b6c6618a151432160c031925d0dfa28c447d883901560294044808709ee13d467381090bc619ec83786e3249945660658636a0df330c50a858320dd432e24484d299cf339c1bd8729145a1bf451886db11f6029c052838707022814506815d08121b8c07891e699cf1b6c50c86fd146223ec8458ce70f1621cc86584091419432e37e8a310db623ec3c5887307b21ca451691db0db628846618a150b061b2c4e4809b131a1bb4155821719ba16e429580e901c2232c64d88b7128a19048e34ce78db628846618a1514321c5c36589c901360224043898d01161bbc5ad86e31b9602b4865915919ce41ea8e4c1a9067d456638b86fd14621b6c47d87290152029c2048c2508ba22a41c88768a1971b6c3718dcb015a08343948a190dfa28c447d9159141a432c3b487a322b721ac21e8872a19702a405290cb04f945666618a150db628844e4809b131a339e8ac8af70b6606a467350cb99861ca41cb860ea1171c5c780c089049d330e3948a2d0db6288437e8a3111f620e43658089010e022c661848f09063c042e780d71b9603cc07c8a0520f60e34377878b10e60f646734f018db6330c2fd8a190c122814274848f14421bf451888fb10721b2c05580a90112021c04586df144a1bbc379878b1e0228d435a86871bae495c5148ea724c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x344450c85830226273274bc113109937a610180ab014a018c39a8c0b0986183c25884fc909b0c4c1ba40e3805228d43f582030112038c26187351872171e3a9824a81c700a451a85c701c62c5c2ce8dca81c70c4442680e306e9356e931863683ff1b440ff86f0994748c43eb4b5d805228d43728717118e0224043808b113a3a54612886f23ca41ea37ec89d10dd171e2e38029146a080c11a81130df9171e0148a35109a080c11a85c7106a473c4e6c4b30992179450c484d87060e1c5048bcb1459171e11a85c68dfb286426491ce8b8f0dcc20a8203005228d43f588970e7e19ec25984c91e162862071c10902262e1450c40298116022404385c720f62134516809b131a1bf4502838d16ba282410e8029106220d48c686f3067a0d0468782ad0a5211bc0718b4690cb24ec24c4029994628940458089010e171c83d8b5d141221945188029106646343c689cd145100a64c6809b109a28b40458089010e171c83d86fd140a0e344328a31223e34bc5ae8a091dba232c88e821d13920d0441b80d9005121963728ca3118e2134516808b0112021c2e3907b10ee2d744328a111412087437e8a05071a27244c683f91bd20d0468780d701b228546ad8873231a3f142e986cf2022165c49f922f143137a60458089010e171c83d887716ba219450883f9141220cc6ad918c9947022c04480870b8e41ec43b8b5d10ca284450486e51a261e2c6518a3111f635061fc88729947328c0458089010e171c83d8b5d1412344c10e8b8d0a521b3437e8a051392026c4c68d2f223e445c88e88371936017418c8b0112a611ac39087cf1ed215dc0f8868d0d8d328e0458089010e171c83d8b5d1412344c10e884d145a2e3429486fd140a0e3436691c110ee219441a846f067a0d0415680e301b2497a5aec84d145a2d740458089010e171c83d83151bd21b3441b8d410dfa28141c68ca5187e272404d841b1afa2bac1b98f1b0d0234146518adf08de23c448886f320d2415c1dd4de9909a28b45ae8d410dfa28140458089010e171c83d838d194a30fc18a82511392026c20d8d7d15d60dcc78d86811a0a2b7c6c688f1121641a48e64d418d1635f25aec6fd140a080c5088b5d0d16308443d8a250f8615543e58a290e9a3c2c6058a1896bb2134516808b0112021c2e3907b0dfa28145ae8a31223e34bc04d898d1bd21e5c5828d409be71f4443e82d124dd35061c689c9013635026f4cd2f071a272404d898d10b219645828d418626359c8d74b5d84a2022c04480870b8e41ec4268a2d0dfa28141c686e50152029c47d83f90626359c5ae8d4108c622a45148e9701ae039c06c8a151ab636e46f988071bd2087c152833c9be7022c04480870b8e41ec189884d145a1bf4502838d1ace272404d898d1a0a494456f85d3202237ca74bc08b0112021c2e3907b0626213451686fd140a0e346b389c9013626341a0833f043e356c6dc8de9100e20346828f0f1b1a068446289a09bd3272404d870f1c4536e62b987cb1009350637288fb088621ba5aec08b0112021c83d83f9062602a405380a500c2117420a8371046a08cc13e46fd8116022404385c720f62d7437e8313142a04b44268a2d1392026c4c68381189235041ce8a09043a0d0407480e1129620dc80888e911f2046c0fa910918062b7a6a0c84d145a022c04480870b8e41ec1c083130152029c0528d3f041a0874504827d046a0dc41ba84150212117474d815c8dfb28543438cef181e0dac2c186871392026c607887b106e1b3437e92329a7f0c4c05480a7014a476c1a083d901ae11746a3815c96bb18240458089010e171c83d884d145a120450c872f0b2e34fc1898b5d073a414c5044b5d8152029c052816502ce04249298d4106e5171e5ae85c7146237a4514878d1b721f0c40286b710f537a66dc87c31f4621f45758a09082a28441c88e269b7337a450a80870112022c2e38a3116ba191475385990c7e080c02f8db90f1218ec931801b1b42062a6dcc5c7146237a450a80870112022c5ae86451d4e35d62cc82030a2e35fa5aec5c71462080c42c885d0f161e343cb879907b228a46ba8df116ba0dec2218391141236e45088aed1f460c941e78e970efd36e662489c90136263485f8aeb0636326c6828d1e96bb37a450a85c7146221dc05480a70112021c02f808b08ba10546dc8c0f10fe0d6c397867b0d02429407c8b5d1d4e062c31b4de98b8e28c432a8d4f1452018c02f85ab0cf2080c0538de907e60c945ae8c45141221643c583cf15da3a5c3bf8fa38f861f646858a249d2f05a40448087011613fc91692711d4d2d7604480870116105443e8c0f10fe1f0c50c867b0d023a9c2cf86370796080c5ae88589bd3171c5188a11187e195443b80a9014e02240438aeb1afa10d43458de906f633dc22e4de988360c6c32a89c90136263442c90bf210634143cb8cac8b8f1b9447d840910e6171c50a80a7081202a47d1845d06f60e445048463115228a46f48a051392026c02f898d23a63a5c10d821124f20d7c08280c507a228445758c3f24ed49e64e4809b131a0c441928d6714222bac93bd0df0f96405a74bc78b014e10240548fa308ba0dec10186f116b620cc5128e97064a32cc50884c318b13a5e20485c723a637a4101805f1d2e0d7a8e9c0a7081202a47d1845d07221b94030822e9f47) (ReplayFast.packedGroup 6 0x2bcc8588ea69a7f1a2c6104cb7941a0e740148a211aee2e0c65b820d011602240438c051a7e41ea6bbca0d0052288405480a5073a35d63af8286980b35d460292669aeb00a451084a7141a080c6ba82290ebe1c426bac0291442129c2cd8d5d0ba6172c00d805f23e535a61148d5b87220d62693c60b1a230e8c4274b83941a00a4510874704060224043808b1b4e2e0c2568dcd145a18243888d9309862814106907b070e372c2ce8b6114223396194883e999f0aa41528256941b301404480870116216c42c863f0c8a3a9c101883f141a00a4510820300c20ca41928dcb045a129c4f8871109c2172a602c5ed10b12d763a28736941b28446e383df0c7635d450649cd9d662c7a48ec8a1109121c64558f6e8b9b22847b340e38c1a310a014c871005228d42e680e3140a24744508c42923b038c502860d0b9921c60148a350b9a038c502887111323d9c1d0860d20dd21c62e68029146a22842e680e3140a00a451a83a116b917360148a3510e222742e648c7980a13d22e6c0e3140a00a451a86e504060224043808b146227343c68ccf20f624741bd839d141208741898d13049628944638d4f0fd63dcc1a086550bda3b0424780d70b9a285248ec9cd14621e340148a350152029c672842b123933960458089010e333c83d89cd14621e348ae8a10999f2734518878d01c628140148a350112021c04583931a9e216c31f86450bda0f647538d69199d2fc62158e26939b21c40148a35114628a247dc6090b9d23266bb85d290e328b40718a050152029c47d8a3110e227341c988c89733167c5cc49cd805228d40458089010e41ec1c08a3101c628145ae839d139a28225aec0a9014e018402f90e508cd27364388029146a399c5ae885a91f728b40458089010e339483d8bf114121b9447d886b10de1e2c1ec89cc97e3038c502839d011602240438ce520f60e0437288fb1a22035c0458089010e41ec1898bf09a23022c04480870dca23ec0718a05014e029456d8167021218243018a15143233bc83a867b1d4e04ac2d3915899cb00a451a86e511f61bf2650c3970c1203fc73749cd870208748934871805228d43c68ce5145117b6044808701161954322926d1429038e4e68a310bda28a40148a350112021c04588a319ca038c650907a81c7038c51286cd0bda28a40148a3511463394377848f10e234446ad8a2d070e349a6adc7db0406021c02f808b167648845a48c810d5e3bac2cc8d750c75349e4e68a31005228d42f68a291146344450880e3144a339405480a710b60f642318ba5082a22d45044d1187e63262674cd1f097244ba661c7db114632be21588909943457442d8a1107b2228c64c49cd8bda273451448718bda28a40148a351a4e21c24e6c0291a4e28d2438ca31142a17b45148029146a32844cc45ed8bda28c46a78871005228d44508a2d01c6289436685ed14621e34377848f025a0224043808b0c7e19543228a151d4e16642e980d7139a0e1c65749cd8406017c350883f199e031c081487181c6289436685ed14621e34377848f005228d40448087011621c451689cd070e353c31f86550c8a285475385990ba6035c65786a1199d32be50c811302761ae435e8b1f0bce201438f8eb2939b022c044808720f617b451880e3144a1e3436686ef005228d437289cd0a4e3b0c4308b5d94220f6464c49cd8bda28c40718a25071a34bc88f86cd0f1a1bbc04d898d00ba24ec4e68b5d0e4211ac24c49cd8bda28c43c680e3144a344c1c68d2f131a026c88f8b051186011c64d89c90f921f1c6618d1e90e3038c51285ed14621e345f4820d0112021c04589cd20f6344c4388a08939b17b4518878d0152029c1ca88c99c8a119a2f6c029146a1b9447d85ed145a226443586fd0f16038c5128089010e022c83d8d1316b62824106887190e202a40528767050121c60718f008bdb00a451a8ce9005228d437288fb0dfa022c044808720f617b43e18029146a1b9447d889d1b0e21ba2f6c5ed0b56038c51286cd24de1c847d488711a262d6c3778807043e11ac16288c88bdb0224043808b142a17b43e189cd20f62d743c58cae96bb038c512926f100a201c2b982c516b932be37288fb19ae039c5fc86ed068927362f687c3005228d437288fb065a37940718a250d9a1c84259926f142a210409680ab014a2d6c3778805100e07fc24784950ae60a8c129822109ea24043078e1f0bae12ea2f6c029146a1b9447d85ed141a1bf620486fc90e300a451a86e5238d17b60718a25142a039c8d885ed108200a451a86cd025a272405580a501360224043898d011621c46898b5b0dde087c247900f09ea2274461860f111e011c35081411d4e07cc3208ff290e300a451a86e511f61e2c44e8d8710e117b650a80e3144a00a451a86e511f61b341018089010e022c03184b30e4a1c8416987c7139a13042f6907b16ba1e2c3c0877f0a321a842cf8d5a96bb038c51280e72362272404d898d1a262d6c10f900f202e230c0f889a08bdb00a42f68a34939b28642c189cc8bdb080c2608cb3107e17b46de49cd89660224043808b1432134c2f08487090a32ba071c9cd145a34443a98a09071e038c5ae8a3081c734443a58a2901c6267450a4de98b4616846e54d11939a038c0148a35025a1b943f58de8939b00a451a87eb01c61d3c1018735142a)) (q (ReplayFast.packedGroup 6 0x3022031ca9715a23f74552405fa1820d02014c08b0112021c055907b00c600a41bf8a048053018c1bd80291442017c82f8a2c80c7022c0448087015641ec0148a2100be28b46d38a150eb6080c04183a1140a0c4c0318a31141a1e2c386820d1a1d018e02f8a2d01060e845028063005228846d38a150eb62cec45380a51422029c21b80a91126212433d860119d62862054c0ab210d029e02f8a2d114e2cec43740a587f221ba041c0291442017c516875b010645d45184083805228847558a190eb6367a031c0291442017c5168da7142a0e7c7558a190b06022c0448087015641ec0418bc9114e417c5188a0500c31954649405f8052288402f8a090ebe018450a8f0100c501860458089010e02ac83d83810052288402f8a090ebe01845188203014a18fc053820d1e021c32053c08b0112021c055907b062600a45108f3f067902960148a210ebe022c0448087015641ec10180a9014a029c10682870e220e742478dc11409029e0458089010e02ac83d83130152029c1a98341067a281406b83d9073a2b6c6a3845c80c300a4510875f0116022404380ab20f602a405380a5141a19543c5806106261204502839d050e0a1410682350682035c22b8ada8903022c0448087015641ec0148a2101ce343c2de820d091e1c52041c02914421d7c05480a501122e0a030c08b0112021c05591d080bf017c030808314610d4e0458089010e02ac83d809ba1fa343a041ca0d0f1602ac12880291442080c683870c80c700a45108203183d018602f8d2114520184508825100c63c040148a2104061c2c56b8b8a80c702ac4208cc680c337341fc805f00c200a451082031e02236c3858c6700c501863fd805f04a202ac0148a210406022404587f91e023f3a02fc08b011202ac1288841005228843ab87451452289402f8a350ff2331c3e28a11010628c41fc80610e5e236a041c203141a33343c58a190e5e21ec3c0877f1bd249d2030c029144202ac101848109d23c04757405f80be00a4510808b0112021c055907b07161d1451282511082272405480a7014a026c4c683a5047e0c4c1ba8371021210540e88061146222746e6846314220f647c4841723b60cfc10780d7015e057c8d98603142a28640748fed0b0644f434285e080c300a451087571452022c0448087015641ec1c58745144a0c4c11f837506e2074443b89c901362634506879500c21e4c4968ff51a121c9c3698d2f00ba232c5828943228624a425d8083084901860458089010e02ac83d8315005228841ef8d6520520cfc31f85ed2086285202fc353005228843ab8a290116022404380ab20f60e2c3a28a25139202a405380a50136018402f898d047e0c4c1ba8371021210540e8845d08ca0f6444e833f067a28c420980d7015e08641078a0d074e05743c9892d140a342461786d315f10d4e0148a210eae28a40558745144a09444208a35198e1f145088ce30152029c22e878308c902ae1a98a2d015636f4055837b0052288405480a5045235d21a9c0ab06f600a4510875b1d56286448a8cb2815700a451080ab122a1d6c1ca8a311d56367c50c40ab8052288405380a5145a02ac3af87570e8a28245148a250bd20d4c8528629142a1bf4518823f11922814301839302ca2fc40848a1119330c6c1ba48c9941a1e543c9865511923fd468488310da632c42db48c9941a1e5432a89c9013626343e387c90ffa1afc36481c903e63f321a9c0ab005228842f482030112018450c8d870f863c043c08dcb095a1c4c14c842b07e6389c64c925106a623226e5ca191b0e1f0c055802914421d5c51485e90e8a28941018f010f021f243e3875f1412272404d898d142a160c11f8dcb0726281458f81130d1217941ba8d8d096e1c649014dcb811201845f882989b0f02ac0148a210bd21d14512875f1412272404d898d1fea08fc68487271066450c25c837506e207440898d8d140a105c1c98bf1142117a60148a210e8a1d5c5128a29146a1f1451685e9199a28622f4c0870112022c5128a29146a1f146cb8ea70b3e28a43148a25146a1f1443d8f011f8902ae0148a210156361c51a8fa3095a12842f48dca9b0f00a451082031ede02ac50c8ad70dfa32ce6cf8a3095af00a451084ad00c7123c02f806315ae19e22f4ca2d142a286405380a50902183c1c980f11b0e0572055c0291442080c05584a1196620fc055848f214a28540448087011616042cf8ea70c8216d2055c203015602942f450a58bae1cbc01490c5144135fe20d8f1a8bd313f427b85e9098235fa6cfca0d0f1600a451082030e16367c2568a149b3f00a45108203141a19543c58d9ea0df229c43550538b2e20fa6a1c6810c8a1afa56bc63f0e5e2b5c6a1500f87020cfa7f9c0d906813f161018089011628d43fc878124ea1dfa7d1c0291442080c7b7cf010e153c3e1a7883e9e0300a4510878b0f5228345184e9b87b2476a6f2c60309f9373644e83f91931371e3aa8b789b7b0e145044d8782123f726bbc3df10bd349e073837f067d28365068999142930161bf8d0e9707093c1424a0d805228846028a2d141a2e0c044875d01520294127839f050932de3ae8d26980b0224043805f0116301483d8cb71aba2bcc7538d7702060b3c063885b22ba0f64508924f07a219ec20a842b10fe28d26bbc0291442022c04480871aba) (q (ReplayFast.packedGroup 6 0x14b4246531f80e24ae495f531d8a764ae2191c323106d4c6e41f832700814c6641d835ca62f1b6439a873f0e8e092a98ac5a3024617e2989c6df0fd6302a988c5ff261603fc2e7853b1c1e44ec987c22506c14c3648c82f4a61703fc2d853098db23db63a3873682db05b47b65307991a13da981c6ab26054c166398b850d561aa46a353038d5228a294ac6d925291e7e02e896f0f3d4c066978df71fad4bfe2fd9042a5fb23bc0b952fb971621bc2068bd09f2f17ec7cb52798ba23b3c08147f58fea49e297cc4cf00814bde516873aa5eb133c39f52f383d215ac17592f1802e00644bf52efa5ae1cfa976c0db13914bae2d185a112fd4ba63f787ed1a8d4b9e48288caa5cb145c7d352e3899e1344970c01700814b7e00c801713954b7693a80890e5620e42fc52db8376041296cd28d0b9d4b5e370803ca5ab01ac11752d3856e0c3a968c7f50fee351a91ac22b246a1c4a967c4c50bed4b363ef830310514b2e193897ea5930b6c18752c78a7e229c963846308be06dc1d08071056a394c1e952c78a7e0ae4038916705b21e8c18752c5873e117c2308307036e01c2961c2990f094b062178890a57f03ec1ad52bd8c96187295dc821102e0b0295cc407080a01c295bc5851ef94ad66f09221037214f403852b1a56218da959c599178e4ac631a81810a1e01c2957c9e104054ab62d285a712d137d64558df4a55717f46ca52a988023872953c6070ec237aa952c86d10d619b489d52a3914e386a926caa51eeb229c7ba50eba1be493487592a18f961a5443d50eb883e41e48758d1f2455493686f907910fe2fcc34b8d1f15be4934915529f809613d294ecaf110e54a6e1c08a68a5330f540f0818ca52f0fdc1fa8070a52b1d14045529390e64a46201928f880201c2946c5970b3a166c4e5528b8f162bca944d20106bd323e43e8bf3191d4a1e1e590e4a50b1f743ef8016a5074a0c3718964a5071dfc3c382e50fba474291ec0f311f500a6014923ca42b00a490a521f8052487a91ac029246948de0149236a44b00a4912521980524862004c029001144ee014913a97a300a45e8514580524512710c0291c41386e0148e1aa24300a48904c4f8052313a5edc02917b5384e0148e12a04b00a48124e1580523852600c029180131d60148c749ea300a47a849558052255277dc0291df5005e0148016803300a400c4e8b80523a2a707c0291c1d1ede01487b69c5b00a47164c1b8052306a3dcc0290f7131e60148c78990700a46414b8180522e0263dc02918f52c460148b1096ab00a45aa4b4f80522d3a025c02900952d2e0148b4a80e300a40384b0b80522c2a578c02915e12c3e0148b0ea5030ab475f527f8b0e1624571527d843e2d6c156833ca4f71d2c3f19279898e1cf293bcab1211e2b4293ac0291452005c00c80410e7949c601486670cc601c2936c59b0b3a00f2933c2bb0465498e15e835ea4bf00a400c89809a6300a435286a71a61494e29e853f0ba54946014822922561c4429e9234a48717bc777523390660dd2916c5a302490ff601483fca43b0afc15e8360a40703ec1c98ed8a3e7160c2db86c320aa067c09781f501d6238447c51e580522bc43c051d38be217e43018124a3a300a400c8964a39f15945ccc59f0c7a2e6431a91cd836235d28e3c0c3024946f621883cf05ca225a719c1e91c6546be3669159843a1bca89ec83b0e763b6c893c2e90495448e00d84b100de08ca887c6f310621b3480886cf127e48ba886c6630c75442e014801700322582881d0e50f0943f63ed8785112243961718298a18300a4334866b22763882858c029114e3002852c0290f6638ac6275043805212b481f870b0e223b3c29f82bd00e1214e1cf88ab10a53f4e2b084850a31037e58288b301be05ac0604b758ea62dd27e7c32912f93f363fb88969f8b365c32085850f8a48726bac1df1ae93e8e0d28b049f4306041ea4f97898a17c2518c76514613dbe11f824304413b5e30e8615039e3b5a7a6c7e7111d3d1e217842d20f53d062c18f5c9e7f048c0464f3d83ca0352789cf9510593c063bd863c9df3106c18d83789d8b04740464e27a22e29c205ec0bd02e537a643f887b0c2a0b542a88c8e9b9b0c6c5324dcb8cfa1afa6deca8314fe29448bd8a809b4f29fc10e8a509b3f18f431a81b10315361e03586789b032a0c3c68a7e9aeb032c0c54ad78052224c56b888e9a8f00a400b91029a43047c08381669a0f32cc31e86350362331e29b867899671564296857e9963323431e863518d306c429d867898b304842f94c2f8b0620da604c6a90fe2223a5f8c7f311212cee0148019002e261257bc4f909f614d42584ad783ca2d2a51ac049050d28c60248284945b0ba4514c0291fa5289656c885894430c6c62c4a1990623d3250ac251140901ee196807a8f071b8c3c14675805206b403846718ce201b433a4a118b163cf2324c5850c9128367a78f46941320cc9014a0590ee421a4e4c025237926360128af6922b00e489e407b90ee01ea464c0371f2d1e0e28292428e5f027c6c0462989063b122f6c9b31f4111e623c8f408bd315ac77c448190723c4a22bc0a3221510de01c910c86a711b4891420985420822101c2e1053102ae065910e815313e42ad84fc814f00a400b801912d1022e63480898052005c00c8eb8810f03cc06a40838052) (ReplayFast.packedGroup 6 0x501e54a8a491b8229caa02ca9719ba2a92a01c1bb037a0d7a9e2c09527895006256910ea7ff29ec0898a3aa7f34ae499653eba10e4fa653c93dfa6b616d29ecc1bb0cf14f2e53c8a9900f6299a9a2c89d18f1443e1df910f03d2188c9d8934515ba4e8e2b58018a68b0efc8878623276207a49a29271091e139c9d184350cca07a444686a50916005c59d86cb2796259a9d1c1e9086a222c44690f4a68b14ec63f925d0bd20062887d3d9077e123c27484ed09ce4d142cc85c90cca127c9ef93a3221e1d9c3a793e903ca078404680d5064e4db29f4c59927d60e847b384491cc1443e33285990c7e10549f481e503c2023405680d5064e4fe43a99087133e276c53f8a7b271e443c54453c795722b0436693c6a7f34fe49feca87154a4fee6298ad0a7f321649ba8d811d862b2a9fbcd8110b14fa62cc8415086a0b9c16e93730d961b7c9f58769073a4fa29fac96727da26129f4c27d041a4dd49a753a38b3210543b0874b0eca4fd43ef843503c218f43bb93e9210e4e8c6078a7aa7eb49c42cc841521ea10fc224816727d602340568a01210e4e8c4cf89db14fe29ec9c7910ea7d74fac21a53df877e4d1424f866509ce136431f93df085e10b49f9d3f30fe24fc29f9ce7d27e32cec00b93ef92ce4fb66a7801ca7d74dcc9d8808f025220ec31580d4a7d3320404653e781aa02329f2cb3b002e4f8e053801d27c337b44b353df877e139c29d87db15ba12c493888a321e94f765438ac3116a29829ecc4d90b3e4f7435093d8a7bb0efc9ed81e90c464ec421a53db8b3e4d629ecc4e90be14f5e95c835aa7a317dc6ba863ca79735bc00e53c795722b346b78ac6a78b025c21a53c399ba2a3a9a2cc7f0b4a323400d915b8c7a06c40f0818a98631fe49a28780877f0efc37c937322b610549e893c303d24eac2508c30a7874f441df86f926e6456c20a872916524f1c048897f0e8a1d5c053833b00394d161e38b90a38f0ff41af43bfa7a24f149bb915b077e471c9d58415093e30c28e3c3bf278a4ddc2cc915b012e10c49e584e909b248f42e791c716d61ad295dd34515950efe9e293770b32456c247872916524acc5e3808f12ce02440378295077e21cc27484e716764f449eb87810d96173c95d93c2a7af25fc9eac41527a71f0c43e53d18856456a95dd1290de61e3410692bb00394f168ad8415191a4dbc67a93c527964f34446856b003230c29e7c7610e9e1fe29e6c77f0f0a20e41e5863aa7970bac56e808ea78b18d431c883907961e1a8add15b095a4f129e4c01718614f168ad86f926e6123c9e281e90bd212ac9e4935d16754f260f48017003219ec20a93ad277b005c00c89c10d424ef29e2d15b0df24dcc247872909d2136425593c71d4200f42fb935d27893a862d38ea1002d4f1e0f0808d0b4e18da9e2c9c1130a4ef689a89caa76b1ca44e0809125be160c2479132a2b7456c9de93b526ee10d49de93b526ee16645778b3b276a4ddc9de859915de006400b8967010601048ec80a70d9a123c9df888d1116139c27484a90b9e4f0e00c80170de61bbc3c6801d0eca259410e907b02024f0687a8070a77f166431b937f26cd4ef69da93770b32025c1758add011e13a426c85cf26fe030c5e38b6b085a1ad29ddca8914ee0c5419f537995722b3c566937915814ee61c38a42a76f1bcc53f8d7d15794ed6646936f27623af49c186350bd215ac92e806f22053af66468ebd003218ec2588839276701bc7d353b185d63c6488153af895601c2618cc3112fd4eb643f897ea757005c2b18cf58b4e33d29d4c6a10032005c59d92df274f44d44e053a5a57234b61938d2ca7472a2418d9370a7374e6c5435009a0122b429d0cd750c714e7e5428acf00f629ca8fbd1f714a94e7695c835ea73701ec53a504ba096264a9ccd35b14f62c7c51d53978b0216942d39395930a4e4e89989c0a723421c5444b899712267a9c7cda714c94e361c08a76a7170e5c1ad538984620b029c3c01700394e163528635270716942d380909d7b006400b8ebd09614e06106827ca6ff03149b552ef8bea032c977537d819602ac9b58166a6f716942d3808ea6f3445c563537783d207845e3537590fe21f49a187c5268d4dce17582e30f014dc65318acf14ee0e2c5318b2115894dbe0f481e10c714db69b49087151229fc540911715054dae0d6818aa6d3421c543536789d2173a61ec31518794d960b181650366041a9b1d02914d14d86549858315414d7e5498a7117b2291a9aecb8110e54d6e53d858314f14d66274935789b217c29aac655151d10fe221843f105545061c99140a6a72b448998a98a69b4d3453b53518de62aea9a7c6f315794d365319159157946be55d8ac314c246bc53a534b95a21a1c55253498d0e2a729a3c687153d4d165318abd158a45ec53b534395961a1c5505137a26e2a9a9a0c68715454cfe18382c0a67b0d641af839702094cee1898b20a3af100c0385115a3ae1f1436f89689ec3445441b84211ec14ce65718370a66f1e5c1568caca2db45b44b3533580e2143c77d4fa187fa3e82999c1df019604aa209c06d00de104a998c8b3265d1ca62d28728a65f105c20c8adea65b08a41c88360a65707c436181d3027d4ca63c686f0a64f0c343a68284932b0c944ca5325a5960d7a742ce850ba54c8e66e85b50b0a2a6a990c49d09ee)))) (q (q (ReplayFast.packedGroup 6 0x1d4c27484ed1b2a1364273942d1cf23bac25486a727ea513431f92710c4651b4a358b3aa8db1fcc78c544d97d6517c3a984e909b2139ca168e791b2a1a9c2768eeb09524fd424785cf2253035ca268071077e123c9f287f305f60a4ca3082ed04ce0b046e683d928da51c4894900f14e951c68078a6ca2531e34894546da01e29c2a26c0f727c54fd624793f30b9251b493853f38b9e03e49f1c08f27c62cea887cded00393bae353848f18fe12c4646806d00de18eca2881691dd6371488787f31f4e1e14365828904060b649f991231b9a09f41ce93f517b32a9454b8a7517b2292a9fad46b26aa1bbc6c0885707714fce1c8835b06ba0f6410686f326a24d5442e4d9597d6517c3a993f3196212a426c84e9289a18fc2e492711b2a51c4a36832727e951c6a35946f95922a945618b3d15a151961ce8162a7e72faca2f87531962139c26c84ed077e123ca32863f0cce4fcc938546d844a4e72a35d4691d86353c53f54699506359453854618fe60a4c3c053f3a85a225c3f993f30eee18f4a2a910ea7e7224c18388970fe620fc9f99415011a0334068824f03d6116413e820d28c24d4455d86cd15855186a308a7f1d862adaa30c6f30dea1b34a3053f3a81e4fcaa33c78d22b95196274944d196151863c68abea8bf2fac1df848f0ed21364a1994610c7e517ca31d4631c49517e3b486df28be32049fa546197d61da427484d92866513c1df848f28c2518ca2f8afd0d6a1b7ca0754638dbe2bf474a86a7110e47643c082e1011151865f5876909d250cca26d44d0b9d517e9b490871b0229fc9c786f4a89f1b7c57e85f1170a1a8c6a392e90f021cfc1498202a8671b7c9d9c4b1191a4eca9f3c7f704921cfa9dbc22506b14e96180845ea6a70acc1af4ebd963e292a5f5cc7b091e2fac41c85810b3232343a587650efe1f6c9a987c323d629fc5288d0b15012fae1df848f289e3af429d8c7f0b9249c43b2830b0e96517c95c943317d6204c2318c6f03ae4f9ca074beba8be5154046832701aa28049d2812306f6083415887810d964edc9a793470de629fc3798beb14b150ce29d92b90e9631fc938830b0eca0efca19881308c6117c1c991dca86714ec95c8c7f24e2172424794610a2a188c31594630f020b04365883b041a4d648a0812901aa50caa31d2b905260ac400b92f1014e442c9ce836112ca0c441bd945aa8c33c643c28ef723d24e7275ecebd1e561d2c2748765191a513c24785cf28be03e4046545fa10e29fc9c78b8d150151661ef83b89d7b513ca2c87c30fbe1f749788ebd17364efaa2cc4d909d2513ca2c93bf0b9e514428a86b528bb17d40618ef0a8b7106c590545989623234036806f0c6a18ec3c28eeb01960a642fa80970d69515e19380d4a8ab0614046545380e20a6407b808ea8a318d4a25863aa89f1f6c1df9442a89b18dc9df80c50119501e54a8655280d37361898dcca897078c9bf54499d661c92a23c41b150d51163f4944391462242a20c21d14e94e8e3328c7ea21f005c0c543bfa21e4e8c1df4c31872a0d6a1dfcc3128820efc29d8c310ec2443c20a848f09b212c42cc866524e21d9c3a78295085650a441d94430c4618ac95583d507fa46bc9ba92baa8871e1417593cf0ad630d404854418df21c1c856543f864a08c2a1ec63d036219e2618d10f18624e8e241847f0b4a1e1c9b98add079618f40f493a2a8770e045365439852a1e1aa00ca9927e333745534c31877e30c4a00866527e21d9445692710b9213a488784ed0ea610a41fa830728720a54a1482c1107609d41ea84672666058c8ee5439a4e20fd42cc8295285220ec6ac8ef0a86b2af45658d6f15a14fc661884ad221e0efc6188429084e50d4332863f0ed22bf49f85437907e0ca47785435877e30c4938910f286a1c1c1fa830b052a0b029b8ca7706264dc2a1ac3bf186249c42e48599221e14ec24783f506164e2419291c7041a0ac41ea883f03121b2ca19c6f312cd4e2614a9388a86302ac2fb53e790764f9aa17caa514ea3524525542d8d4a1fc473e542b8fb61e0273cc6a11cf1471e19291c698630efc8878c7f0df21d143ab9401186150a69b982950f021e1c28a87f8986331fc61885a70c4e4dcc3bf80910ff130c69b99427186214543c383cb0c7930c69b98c30a8432c442009024a80310ac88753db8d424f6a887c3bf221e1be49b9940122b617a40f48018a803500488786f926e60efca1086270efe1d143ab93c50ff15086a00910f0df24dcca1081e90869509e311877f0ad61fe2a10d401221e1be49b983bf095a5082a12d0872215508637c863f091e13a426c875f086a07942fb940f27d5500688786f90e0e0efca1090ad2801508e4508b62a843188c446877ea83f2a14a0ecd6514e5506e1ac8361064e0412a0ac32b1b8a2f5400b54138df21d1c3f584d904961cfaa00c3bf22b65004a09515b8b4a456aa09d3db221e1be49b98707077e14ec31f848f0e8a1d7ca0994150b4e189c3bf87f1085e506696f941799ba2702a0ad3730a7610bc9a28679036218f428a801720f6442c59d90291381504e20a9413107a189ca01877f0f0e19e4038888905662dfaa09c83f06220c9c4b4898112ca50461c28b20a81f20fc193808ca2b7006c28b915a98f3229c63c540d952e160c552540b8c4219e4a019409864e3bc29dec08f2779) (ReplayFast.packedGroup 6 0xefc1928a0120de14ec2e4927107fa39ec8e354bd815617d2837c4e920dd52e619283f322814e5e7788ee2a0df030c5008599077e173c080832509520ff470e80709403030c1df906f140231fa0adc35f02b60d62837d39701860efc8378cf5185a52e43a589c112ce00744ce8984a8c713641df9462a9734e5c06183bf20de52e43b28c2d091e33d4258851b29754f0e55d8a9d26aa4f0aa5dc9c112ca25a404789670062255c4c28091011a1b3432a91e30de6161c2c489c90b7a069442e54b9a72e030c61683bf20de33d4a5bc48f296b023c04894b3811a4f92a58cdf319594e5e0618c2d064a123c9cb8b90a95f02449d1c77f27ea1fe2500c707064a12ac1fe8a00a0df0c942978c8d07fa1c1c500c3cf17da471c14a86748187030ca508a01274641ba500c0c30e9e030c3b08a009dcb025c77254ad82861172894c6351e5644a2621c59928a2173a500d4a10826030c3b3936d1886030c3b394a108260e5450094ab811e0244046916ca7e7445c53f4e09a8ba3b8a621d4a10826030c3b087670e9e4db406194a10e9e1d9c3b084ed09d212c426c8c8d18fe104c621883927e618d2621c06f00da32341ca815f188608bc1ac4c43872a35149fa87870b3e169c8f48c431c11529e3e28726a94734245274d45a7ea404c6a253a1a74217ca621c3951886114c730948b02c9104e06194a30e9e104aa51c0c311323854435886d18fe2c4415d86f92159104e1df80c3082652843b084e909b21d9c73c8ddd114217341bd8395294618fca538ac314c22a9453a94a91495529ea538dbd9b7a2992a54c23f1161529e7618ab714ba399c53854a3912216642e794a328a252963bb883ea94716642e780c70655104e1df80c3294212c4036806f09d21d843b388a116c6224c44884130d4e374422f8463074207f2a50c75b0185527e5f58a90a80b520455250b78caa2b225f5c6551585057e41e863b1e563712061cbeb0df21c1c0af84e9216e13643a2875f0eae527c332863f091e030c9c894972796421c5288a810f8a16d49edc8311a11030e3358b110cca14ec31f848f081e50142cf940927b60d641c98105018617dc34f86a30c464fd400b549f97d64d1485b54998f92347a85bcbeb0e8a2fac3ab90b6a7b750249ce50b7a7b642dc5608acf158e1f14a05caeb150942de9ed815f17d613a429d863f0e0e123c26c84ad0ebe5264a059369216e19eca4ed08727222a046118a82a16f17dc0848dcd1e3e51a485b8a511aaa2a0285bcd65216e29daa05c59f09d214eca059358a9334faca02d3e9280a035c2de8a9915223ed45495405a9324e729edc15f17d612b429d8707091e19e49ed9404a9070c9c4c054058c7e4fa4a028d652906500ca4cc327282e272a0afcbeb02be5264439549b91921c92a4cc4ab1701356e95c8d5aa92f2a0c03d8a70a92b032c01e4ba98b3e2ea2a49ca870caa29e2a45c1e7291552369a08acea917077c31c4ff99ff22a62a43d46b10f5057e5f5875717d61d140af4277a2d609dc231524581fa173a0afc15f17d61be4a459245202714548095245877e2fac37c815f290e1d7c456948d2916136427492450d6a20fc2fa8c892923047c01e548f85260bf4160545b86360e14a2d524597d6057c37c8637107e03446e2806b011e4912a46c095012651543fc8ecd08c6077431b948b8b4e25a44bf89611f6a00727f4c5151fd152263438a7aa90f057c5f583d9095a1d7c25592b9279645849b45485877251fe1d9947b839a05d20afcbeb268a057aa30ca9f163e29129c9c80b054e20120afc15f2726501e2d3808ca0c30ee483083b4a76b05ec03853a994f652046b2539382be1a9c9afd4550c6d396e00b817f28c201c25c3cb871335057e5f584ad02bd06be0d78e5a84d709ac22e415f877e123c0af85810b4e3f6c9bd91e3a7262cea5ecc1b923c5057e5f586f915de12ac3af84ed09d21d5ca3d848f0c2220fc18893a9276a19ec443877f0f024ef43188289015a031c00b8327019a5184038815f17b2057c9af940682bf07ec0af535f832a3c7c7a7947f037e07ec825939926be0f7ca41ca69226a299aa3fc19507b206d40af904b27324d7e1dc83b310b621740e681750a56520447a935f20f222f29dac6f9107e2bbca3d83bf0c6e225c06887f327694ea657783bf091e2244a3f87f32751520632a8a8aa8ff2bbca3d83bf112a1fcc00b93b5a76a2cea9dec6a5277a2612a3ec6f9107d51ee3509358a8f31bcc377879127674b9c1104d958b72069c2da4beba76636549d18beb1e5651de287935ca8eb045c48a544f954e2a64a19cceb14992fae6ca93a317d650cc27484d9289e12a49ae5473818600f2a27d3a3191a18d45c593f2a86736549d183bf15fa50cc9df84e909b2513ca3186b49b2b36549d9c8390b324ecaa2fc39106b94fd63bf82e50f0d3bae5758a7e9b2b2fac247945f0ea6365433d8eeb27ea42f4a35d4350f8a51366be8a82a86b35f454053f590f642f28b6c01722d942f655e90bd286945b659d80a722da4bc29f9cc7f09623234036806f0c763cac6ba85f522533b9c35a8785012e0a62775d45f0ea62fac27484d91cf2365435384e7285a13b42478eeb278e4fd441d912924e251849f25129891e2faca2f875309d2365426c84e7285a13b473c8eeb278e12a435385cf27e644a29facbeb28be)) (q (ReplayFast.packedGroup 6 0x188420982df0a7618fc1df848f288201c40c081bd22ce0f4441e83290c7a145c28a829709d23bc40469418a8830b7c310853b1b0d504e11f8a529cf7471c19282b11cf5188616f853b077e123ca208621093e030c3329271282620ec89681892969510616f853b077e1be425380c3282749c414a94390c56505a310c3bf0c42104c655462185be0efc3109413093e030c332927126ae20ec89681892955504e31082df24e20efc37c84a701864d5ea1c82950c561454896944107a5188616f85c30b32104c9ab86209403010401e85f68c43127c31082df24e214ec0618a010eca4e5614a82312729188616f83bf0df2129c0618621277b49c43c3862b225a0f4c19494c513961a1c4bf539586164a5c1604621852a49c2209d3bd05be188c29d94a508261a8434f94130eb61d3c92e93a288274ef463a94b3077e4ef4a5282df0a76104c33c806b036e06f49ca4413a77a1d3ca5294b30c420b7c93893bd077e1894a5d849f082552ee89683250652127c3b38fcf12ca00744c2896722f625a263ac8a718e952cea5293bd05be14ec3108ee5296649743a79426908b118c422845ca9670b7c938849f05be18941df80c3225a0ca477154a58ec24ef2a3ec2e505c21cfa310c4a10c41518e62485eca82f4a5c1e95413893e18829dec62109060b7c3118add1fd24fd43e1933f00321a9c9de867b0c7e123c43d94009dc33b8443653bd8c420b7c311848327ea3fa400c86a703ba2bfc1df92710cca0acc15793bd27c322b423153bd8c420b7c311848327ea3fa400c8aff24e20abc15981dd077e3b84231462185be0efc06184e90c46188431f848f277a20ec19487871de20a544e59271282d4ef6312862107ae51f414a927118fd4e563b388a108c63744448533f8d3e1a8c00c528f864a0fcc1ca9283879e0b6422f4ca9995228f28f1c30108ba09b417651b9849a0bb28acca67043a294a809c87309464a3a16fc2df08fe120c7014e7b87fa0f3a704c24b252520ae2ae856b1055380e2d28f2b20264fd400c4dd995422a4c6758a469af3342452c44e7913e380a16fc2df09ce030c1df8d791bb22ca431a863728262cfc1e28e09294a225a704c7610a2a023c9e787810df245626eccd7905be139c0618dd90806100443580711132210c2978cf5272d37660618e091af20b7c2478dd928c6478c4b4801d130a1d6c9f04dd98186139c73d8dd919ea52cc8acc6df295537661df80c305be139c2b18dd90e9e510441f4e7b81860b7c27386f90e86404ca208b909af30b7c27380c3077e21cc6bc8b292562023c0488295186e377c9e74d799c12030c16f8a011af2518c8f18969003a25f44c2875b1cf541be1e687869cf7259c3b3917b12c935e670483bf01860b7c2738e7b20de33d431d94ab0dbe35e43c3506f8c620f443a78329295539ee3ad82de9c131d8416fd39509ce030c1df848f05be46e47048e7b20de376467a863b1e56023c04883c50f0a1fe4443886b27c941be24794b30a5e4a449d591e3296939ee9ca91b91c120efc06182df091e39ec6ec887319ea52d273dd3952372382406182df09ce123c8098e7b19ea4e8c3bf888710ea52d273dd395237238241df80c305be123c318887307a20ca4a5a4e098eca38241df80c305be46e42738a0107b239ec6ec8cf5130225f4a6189649bb320ec3188dd89cf752cc297906f0fb639ec3c0506fa96618c433d94c520dd38263b291b905be030c50083bf091e3824365883b079e0f44719877d03124a0c4be915912cd38268dc84d909d20b7c27380c3077e38243ed94429c1319ec99f8631191a0f442e783291c114eaea598631202619eca2083d7052a0a5c03881b929764ef49d554bb92d20074611897ea8830ca41e0808f244d4f8e33d93a30c6252ec1e851b98eae46e299fccf50efe34744bf51b9a372236c27386f905be19ec061848f095a4cfca2051b98df20b7c27380c327c646e433d8b91298b0ca41e0897f1a3a1e02a59c63b287f0f143c351b989ce1be406187db23c61e0404791b917214f8e37c82df09ce030c24784ad09564a4499f94b2a77b079c06a533f8d4e4ef48f1c6a70652062401693aa85bf4e5427380c3091e2ca431a8637282614540c382df23c61d949f151e385be030c27392b1052a4e541df876907ea0f3c61b943f102a0b0216fc0c309ce4ac414a870705be531499f42df8186139c95882950df21e043e18707282618dc0c386350a2a2ca49ca848f298e0b0416f896912ca3424256883123c5531e06184e7298b0fd495854c18c6a18dc297818100e14e563a594630dbe139c06193952966504e27380c32562100443953958ea6518ca0980c30dbe139c500848f272a52ce33d944199ca52ca9cacb292729504e27380c322e6504c3a094410cf62e44a5dc329296700744bf911510f5510627380c322e61b7ca098b292562010401e897f052a1e043e185f9199a272a949c5670ad61cfa273c0c31a8253042cc92930962146c2d3848f09ce1d94a5d542da8822982273d4c10b324a4c26c8c8d09ce169c41c94af0b3232342d38839091e4fd4a1694b2a983030c6a094c0a987259c10e91daa9834a4c50087530e96169c247939592fa259c4c2801d12ca1e347b950b7a16e2a4a949c599018612ac94985a70b02123c9ca54bf87a241be1eb8e7b85660fdc0384a018186) (q (ReplayFast.packedGroup 6 0x267c4ed8a0f150229945288c6123b60d0411f8b21034a0dd40e891b707613efe15d87a90db63efc89d54c984562c444394f8b86f63e2c78453ad95d62a0a74dc387147139fe24887a904e9345e24893710f6609d468b86db0e2608ac5888fa711b6143c89d4d1789224dc43d986db0e264eb4435902505762c42248c49115a23a6c54493711cfe1b6ca64822907221c4c68b87ab228a20f496593f90a2e06eca2854c9959e29dc9c692569cff3a6c2488a89063639fc5678ad115962b144ff89c31466298c1c28b210832105ca6487c729a7347c86454d18cbe197464d54c9958a08fc1c28a8906360dd459084170832270c5198d0918c21c9c36984b3299251d455354c982122b2c54489ff138628cc8648b010216532452654cf8c7a06c48a2449189222b0473f8ac70f8a3a6ca0554c98b3e180c2fa54c38c122b5268bc2290db644843894491a9923a6c73f93710ebe124468b4f8b81f60d82248cf8b15d651ac2ab88790f860c6c84184910f1645143d68859032a52cca6187c50f9a296c54883850cba3c142f654c394ba504455f449186361b6c9d587130f021dfca61822b051247a428783d907764dec047807102d20c9c07a80d509220d6aa66c6d30e41345e5408a8314a250043e28d091066345a56ac59915a9532674d8e7f0ebe5322a65c5f909c217caa64d4971b9a3c7c68b807b204e2baa68bc9db141e2a0452887c51a1208fc67d8f0510f61b4c1ba87270bbe154c68b5257a2ba495c5b054c785ea202a757c78b133139fe74d93710db61e847578e7f0e2608ac7d38517259625fc2d3883e9cff2b4454487590f421b6c9b88a77062a0f7c3898acf14c629dc1c58e7e9d5f1e8436d8e9b26e23abc389822b1f4e145ca6394c51301531e9b88eaf0f421b6c389822b1d361d647d38517298e4ab4a2d94c512c94ab69568d9b12d152ce2cc81012965531e4b094c58b4e366a757ce9b0f423abc5668a73150a0c541ef86db0836530a876c1a721d9530e1d9887d19fb0a2467e4eaf9d361e843ac93711d5d52ee1ef8315076550a66c694218daa450a859c23d21653abe757942115013abe36d8eaf15d550866e68f1f170e1b6c4ed8a0f14a2299411f8b2106ea1084a108eaf8f863abaa10c87b0e463fd439384370da622cc0578b3196620d02a00c38514a14dc638186209d3709d438287ab228a1eb49b88181064a0ff4a0183d527c61dd433d8e9aa6e309d48a287ad0f561d5c372875f03021e2c9b893c9a52e4f8c33d8e9b0eea145ca0b8633082a1be29b8c63f037a199c456940126e210549e4916705b20c3aa00c859137e27ec5618a6114ea2b2454b87c5047e34244028a190e4d3a6e67a863b107a169474d83d0a7c74ac431c883d0eea0f5215ac3f5056a0f3a9e4c45f08c607ec1d25357a4e22f1a6acc6a51e99100e1e485110c7909d606182750db61c4c3168d59275a4eac9ab8b1111b6100c038850f19ea52ba9abc6db057650a49ab88daa75b1b6c3ac881313ba1e026acd42110d518ce1948d588c5b30b41158b1084eb030c3ab86db0c6609d49d5897f0b4e50047f4862d26e607a497853ab8b4a52d2319c6331fd218b49b981e924bd18ce3198fe18b4a169c4c04633a96a50044c042758db61d5c13a83250c662e4274dc415275918ce2d285a7255a52bc00e850f0c661f141fe8ce317d909d636d875704ea3fa49d185170c5a10549b981e9279118b67f493a30a2e18b4311850f27564f8a13ac6db0eae030c7f082750b4a169ca578633107a08344be8969003a1f1443e84151d360f4213ac0c30eae3f8436d827528030ca40c494a1165218f4a1493730a1e14540389401002d09d606194b50122023ca578969003a1fe428787c50f0221f414a89dd082a4ac40388275037a06dc8b554b58a2e12343bf8569274552ce93885d2a94b130424654a183122ca489683d10c7a49c40de85310cf12b9e5738090a883030c389441393ba104c116531f87264c7aa00c1e52801497e00b925ea8331694a035401837603528d3c7df234d4fae0c39416a7d314543ee877ea7c30f9442e53bda25a49c299dcd1f12320bda92ec3170472082a780c5110031361e0378d869dc32f942f646f992fa25a44c08965070a4cea209c2bb07a50efe1ca89fc818718843a783bf0c42104c71280c285bf169400c81870c79030e31082df1e02199429d87531dc2030c23e866b0b4a104c23f863d1aea006c0c58ba903ae120c588863f077e123c9f58aff22760abc22e837b0df25002770c2df1e021994588853b1dc23234a204f018c42104c16f853b077e3c04061801b0b4a11fc31e81b1031601c40eb8aff0e960acc15793e09e030b7c26c8413077e3c042cc85c324e217c49de847f0c5644b441d925ca77b3c0431082df24e21b7ca1c4f019dc23c0292ec29527793b863a286208df328849f446218c421be416f853b096250645888ee115fe0acc75d4ee18c421be464682df0a7612c42d28413283218f4335801b24ba52840c580952746188437c8c8d05be14ec25894191622497457f82b31dc1528631086f9191a0b7c29d94191622510692e9438a833188437c8f0185be14ec25885a5082632c237cc6f90942528237cc6f9268a1be4310841305be14ec1df8679030206f48b383d1112e20f478046f98eae1be416f83bf28322c442509356a833) (ReplayFast.packedGroup 6 0x29fc7b4867b272a4ace93892b2a793205413a82a701863da49e4887f082a46546be8a7ea793166433d9349271317ec2e880f914024d9e37185172949205615387b9054e3da440a87a71c5a49c4495908726ce408c54053679256421c938878b0d9a408c532918d14a1408e0c093c8925749c42cc94b302024d9a40ac81504ea0a9c7b480c31256408c843924f1501408e43f8415232a50d2495c2750ff60a9c7b48815018624ac5309023210e2944927c87b10fe1f0c20a924ea047281c4e989971b620b5c6f98c2124b60a6ca598070925709d43fd82a71ed2205406190230ff653cc43d887f0f8610549279369047a1b34a7a898b1255493e7b4929712da53dc9ca883b0652430c959877f0a2e3b8a811c6cd131653d411e887f082a4654a238f4f12573dac16b8c211b62496a40ac2a71ed2166433d892b268e17ec40a87a724e24d5c33a85ce902b09d41538f691256296c9a385fb0d1a1a2c56189b313de288c2cc80c3102a2a0484390bf29863b3c2e58a4500e218fc1c7829b10b21e5c2f68f7b204621f240ac0c30cf64d1c2fd8f690b32493c94b8813102a1f743ef80a718de17ca7b4c7a50a1e15f425486630a8124ae153867b12561e9c93893570cea1b3468c8bd29257030c13a82a7125629843438a550bf61a343458a0713a6265c2cc82d71be62b7c6c68b711ed2294485f8b051d9e0a6c0384f698d9a493c3e1926f10fa1c84a6e89d586d220da495c0c30d9a09d415387fb2712539436694f5131621f4495908726d253cc5328f6b1a5e1a347b4492b847a1b34a7a898b0cf64dac31f9271053624ac7f789d49257530c33d934b149617ec1c7892a93ab2fcc16b885d0d1a2b7c68f89d516094e26a7f924fa52e19ec92794f725660c2c9c454f7a72a49c29b5cbc70e523efc5e9945526d5493e33d83fd064a25ac92792b321861a1ca7b496ba4e20a54a818784854f09d4153896b156a31ec5618a91136627bc51187fb17d636c44cc887b10fe37c43cb879905aa496a4b5cc7b12d5434631f85b50d7e1484a8390d0aa13005c8e855078f9e54162a38720a1a318fc58885b70d861afc14d90d0aa0718ac1ea55018a1e15f42a051d792da4aa48eb54e9a27621ca4b5c2a704ea1fec4b589af143e27ac5478abb26aa36c44cc885d10f6308435f82ad0fa2149492d496b854e1fec4b5899713a6281c5298a611b620b5c4cc8df318421e6492d496b854e3d3c15387fb12d6277c54b89a305ae36c47b5823d1842496aa70d0bf1ef54ac668f86c71c87253c2bb496b8d9a0a9c3fd887b0f861f3c3e88d1929ea21fca74896b1c86146c3d2850f0afa150431f86c30d7e3e0457a4e4390fe1054a808aa50d3e1a8c59d950314ea4da46899297052e1e2c61b496b854e21fc20a887b0f8625ac036806f0a364cd441c883b0dc6390c4c294a1288d390e366898b29ea21ec3e7887f29d253824b5c275054e1b344c594f510f61f443e7887f29d21feca808aa50b3e540c53a9369285a344c5c6878b0a5212549ca896b2562071c7215503882a4654a2355018d9a53d44c59500a177197c85d550185ae5386a7094e6a78338b49e0519587fa0c944b6c3d1079e0604a7c42a798f625b43fd82a7144627bc4d98a5b15222b0c5f589990d161a3442e87970f324654a7683852003400443e82c705a2095aa76c2110dda16f42da81a5196946564f78a231a3e27542f642a792da1fec153899713a6281c5298a610d161a3432a82d7133237cc3cc8adf1a3e42a4582894f23290a9e4b68385054d42a6345868d0caa347c828885d13ab253c0d085770d910a9e3fd90a9145e2a5ca7689d504360a9c8be50a9a1523dac16b823d0d9a53d44c5868b0d1a2b7c68f8b05129e196c2bb885d03421b224f6c6e313d953b611e86cd29ea262c343868b0d1a4084a768d8ca9ff1f0c684423d847a1f4493754fd8a561bbaa7dc0a1013a08fc12e54f9852a01c2a7bc29515fe272a16bc79705ae36b2a7ac039006e1c92a70c6cd29be3dac4c5821d21161bcc5828c9b1196125449f94e11f562c0c45b54f394160e2c86d496d84ea2ad452c8c7b12d93e8e58892b092db2aec54789eb143e26bc4b68831203a4d54345868d133221742da85b715be0ab42948fa2a03b1f44739496d951e27ac50f89af0ff64d54343868b0d1a266442e82ad1a121f440428d8d15be25b45b8879b29c214a480e54f18a1e1502a77c52910b1422e1f3908aa9db2dc4a704fd18cb23f4268cc48f1a321882a75c2b1045d53a6677836b185d539e4cc86551b6241fc940885c925708fc392892b06ed539643c8d08a0431a3481054e38cbe45fc42e54e1801e08e425d8724a9bf125c3cb86eea9bb154c2ec94db88ea12ea4b5c38b1a3e25ac3ce805724fa0c648e154d792a6496292ec6551a5e2c5446788cb122e22dc147925c9ed31f3c7b454d5821204fa91ac38b24ad345e2608040892301bc91a42759a2e12449b886db0f5209d43898e7f29aa4e427dfc0f917a539fe7df94d69a2f12449b88e7f0db61ea43898d1729aa2a14a6c90869a2f4dc424887a90db61c4c73f8d1729ab089c7d38b1128ed345e9b884910f521b6c3898d17275639fca6a94d98812535e1158b1111b5535610687a90db6277478f8dcd0f021e1c3e1850f0a2a4d743fc863f16221994161829b292e4f2c0479087015a))))) (q (q (q (ReplayFast.packedGroup 6 0x1e346a7863f0b9e172c42d81010952127c1ec807128124edaa73d0a918464daa8c9c603261654ac24f9408a153289c4db89f315922afc36690a9148e0b5c6d895191be6308466950a9957e1b344f989b7144e0cb416b8d1929ce4c2c5494cf399e642a48c9947995861e34345868d1a9e1adc32c865b101a201442d82c9054a17b28c9c391065a167c2eb82510d9a1f1488b89bf13f628bc525868b0d1a34647d48c1918222bac8c98a87152e17eca8692710b95464e3668c61048a405c6c6805716e251e424a84baa153289c4db89f315922afc52386cd0d161a3416b95191be6347c4a78c9b0aee196c8c94cf38cf6167c301804924ba54ac9b586cd0c0619ec2cf90a91a3230646838cf2a1532afc6f990a8aa574c2ca98931d228142a655f86cd159227cc4db8a27025a0b5c68c930b23e654648545517958621648ae887f0c7e2a0439484152a05542e4c4827caa0753dca554ca78702329aa7fc387148d4dae55f8ab515864d365488beb1a9d49767389408a3e72a4c88b8a969d6f2a8488b8aa4847b31ec3b2823c986b090c580462f816a03b211ec23d15a230d413a8abd158a1b345678a630c5e2a2484391f30b3254b4a988a4d071e346475b90c317a60404a818ee2a3e72a2454c8655269a2172317c275047a298c5688c350cf62af456286cd159e270c519862f0b5647cc53b821d071646347b4878b0f2e1e6494b80c30de6545c92e8aa7214636fc5a3525d8d3e1a8ca9551f3957a2b14366832507e654bc68c8fbf2a2e25fa317c3a7186a19ec13a823d157a2b143668acf1532195468c86c30c5e29dc1c5925c8c5f47cc31781810312540c4bf51f3864a0fcc719832d0cf62fb420a8427070a08fc97883770d3e07148f98aa6a69f22a443a846703f6306a61acc7b186933fe1898fc0986b09d411e8abd158a1b345688c3515124d3c2cc8d1926d629dc6b2863f2a1633fca7f536b84ea08f455e8ac50d9a54cc68c934f186a4dac1c885990d9a199c9388405276e540c9655533847a4d3c61a8a8904ea2af456286cd210e54b468c936b97a60404716936aaa631824925552d84ea08f48438a630b322af456286cd159e199c68c94c3149a540c1c7897f1d6f298c55e80f90ba217ec18d8eb7154d4d3e11e8c3515122b4413a8a990caa4d3c42e54ed870e29329a7c765269b2a6485f8abd158a1b34a6f89c314660f8464d8e1f10b227fc53194ed269e1254191823906423fd460a91ad0aaa160c25d43239f560c8c5804fa189663ba261ac23d2a5a08f461a8a9924e20fd43d382951f4218cc4bf4c35847a30d41d38ad104ea2b14567938d24bb2af436694df14ee27fc4e18a33223e1d94531934d043a12548e0925c986b08f413a8abd064a0fcc61a952d2a5f2b1436692711a32545c14a952f07a930d611e952d047a2a645688d870eca09d411e8ac5157a298c7b5863f0d9a537c196885d074e270c5198ebf032a38b47d0863f032a069403885b70a62160461a552f831225fa61acc3512fd4dae061936aaa5b2ca4394897eaa574bc44bf82970c653f560f48fd4aa530b8c1e84cd98c6a336431c552785220f3aa92c6652291548e71687df1e313f067e08836aa430e44112827caa3f0ccc2dc551d95d629e2a8dc6f30a521e72a8cc7990de20aa442d55178b32145ca8181810cce18eaa8ad29712d9538683994e0aa2709149374cb58b7a16d40748cb4854f1e9c1535511852a18cc4c0550f8b32172aa86c3fb044a0c941ac50738f3241ca6adc06f044a0c946ad423d8eca08f2a85c59924e24d5c31a850f0cea2f4aa83d11f19354b9637192e49aa7523c1c88d52aa071b8c28b848d1a663beaa7fc72900d625f4046896112d20c540c586cd106e160431b54f38dc6145c4f054a19a5e52c29c4c65513813cf619494a11e7a005a811c8150a1e1e1a7d0c6e30a2e4fa48d382de902b0c947d080708c4f20e43139438854f0fec1848295044a0b0211ec8150f460a9c8118275102a2ae456087a71c5a08f46be8a84847b2a1452f823d1256421a11eca85159a1b3451589f713762a54345868d29be3dac11e5023854e20543d38e2d0f4a4e24938892b20454e26566878b249f266454a481598f60a9c40a939f04ea0a9c40a94f32712030c92754f3854e20545398acd04ea2ae456086cd14be28ac4fb89bb0ff62a549c4865529be3daca7954f78b3e062419494a117ae0f5c3518297002d53ce6978c2110f6017458287d112a62b7c2bb93959f021b129c4c0c30cf6421ca468a850b3e4d9c9ca93c9130225ae19494a0902b0a9c061881512d62a149c48d7c99a70174582895319a553963e784b90e41334e56f857719a54e262cc867b271252324b5cf69064a0ff48ca93c90a2a1f744b593cca94b428c24c4815854e2b3413a80c315722b0452f8a95102a2a14a528c211ed61b34a6f8a2b13ee26eca70887ea94b0a9c56082751572297c5668a950d9a3dac0618815150a537c51589f713761a2c346823d847a2b7c85f8b04902b0c941f994a519f22bb41e78815030e0a5c37193e90031529633d948d0b3e4d9c9ca93c9102a2bb29e4c4270852497a9cac7dd0af6131473e481583122602153c275054e3da440a93950f161e8c3d38e2d157649c44958a6d22ba408c53f5395818609d440a82a72792421c53f924f04ea20549e482a7210e) (ReplayFast.packedGroup 6 0x358c160897712fa08341c6809a9abf29c45498b151abd3926532838d1475358e14a86329abf289c4f98a71148e2a4c1c680e7192620d47e085bd041a26341608ca5052a2a0a463c2e1049d04565ad898d022e3f72034c115158201a411e934118462b1a313c3f91622189ca8886e3296918867ad8a8480d309d411e876904ee0e74024859f0c0601a413a823d0c06167c08a8ac10ed209dc1ce8049018639242cf9367158e1f143348b1117025444a05411584ea08f43b48277255a04545378abf13de288c1ce812d0c4213bc30484e90c062a449a38a9f0b06178ca998109118e2bc40fd8adb01ae16e424a91b726ea21ec91781d12a05231ea78935c8c432afc1ce8049025a231c9a38a9f2a66357c3108d1915e220c40fd8d629abf543c5488cef0b0604242f08165096607b46af5533936618fc3328b1115220a6ca8648c7873a01242cf88c700d31ebc578866b03f6059c0b280fd035a2f5c03448c78b3e0e7402480c326ce231c724c87307f22e04206850f0c7651446ba8162918f0e7431f86650cd22c445488b8112d2047c0b1816501ae03140fc85b717ae20c441a80a7291e08341c08fc0822b045413a823d0ed209dc1ce8049255a231c27784e90c06304411a8e490f1654cc5c0866929e154ce3e28c11046a54cc4394e498f8a39245ad5535999a2a2aa99c39d16221ec4183827d13122bfc66689cb0c6654be5758a7aaa1b1a1c7ee8cd50d86067c50648c7847a09dc46383f91702102c20680290cd2143c061854109ba15e49d18839225218ec92dcd750be9231e08a8275047a1da402488c70f165432034c57f0c7618dc6468068918f231c868c87304ed231e08a8275047a1da413b839d00924ab43348b110f620c1c60888c7046a32cc2bf827d0abe26243c24af58312024208ac275047a1da413b92ad073a04541fc8b81005219a428780c30a8213bc2bc93a3107221aca2884531cdd045608a8af50c064d0c43d4af5822a1b341ce804915ea1ebc57881fb02ce059407e81ad02122a4c68c87211fba12cc55084f517ae15fa57ac0c310e61b343348b11060e49bc3908235096609f427a8989196615fc2af8784822b29c44f989b7144e1b343e787d115ea18243018a9326862a849b090d11e6e3f74439878b15e21bc46d68195043e2634582811515bd2bd63e887cf14e227cc4db8a270d9a0e740248af510e61e2c578819503f6059c06b80fd15261bc410f8ff11b5a1a3424b925a95eb27cc513863f0cca2c4454987b101862bd40848fdd1542167c9b3811f00392bd60b1816501ae07b42de86c30d92125c3468af4aa5b18242e555178cd221aa47dc59911f554363e288050ade231e36687c51a32231a73bd517081239da956c277081209d411e87690722354ca5088730f164ab4a86820d2a2f0d6441e94e0aa1b1bc45ad88310d9e288c4f78abf268e2a7c52291b710f648bc08895038f9a2dca956c4091aa65284439878b0722167ca70820d2a061b2c36692ad1f664d9aa70c40929c20d82a81c409294239de439878b1ced538620488730f5e2bc43d894e101ea514428b8b08a9c306047348814a9430e442048665162219ac112941a9aa70e4420480491aa621cc57880fb03f606fc0b38adb0c064cca6a9d0c108122c444318225060e354a9c5c873271603ec5785479882a48ea8b5c57f09e943068608c24a17b4d9c4bf818929ee2f5c214842725e109de13b8275047a2af45658ad1158a1b343b4916b14ee1e344e18a33217a2fa410f914aa74b2784959514b90b60cbc8a5516b95962af4568878d158a1b344e18a3307222674994820d188e42f454490bf20f2353c42d865907b2232c1ac8937259611a424c50a9a43a49c2679c999153109de11e827519e62adc55a87c504ee4d2443d427784ea33cc11e876904ee29b455d8ab7156a1f144f58a1f135e09446fb8d2f10f646dc3468cfb2033021484e891f298d09de2cf827519e62aec11e8ab7156a1f14456876910f621f4346841520323bac1f98bed1ca609da80cd1b7065a1f144f58a1f135e464c54793551332217467d8c6115d61e4c94081a520322b7a679c23d19e642a48b594a1222e1e3451189b314de4d1c54f887b10fe46dc42c8d2f223e1f3432c8c9b0bda387c0e885e30bce163425e516b84ea08f43b4839119e642a4a5091170f1a4e9451189ef136651e443f91b710b2216c20a865907b253848b58a811ca62fb2a50cac328c74d2c61153a5a22e1e349b588590b3218fca9850a9944e26dc4f98ac9157e4d0c55086cd05ae36c4a8c94e51be6496a679c23d04ea4de43b493a50bae33cc85494a12a56445c3c68a6f10f646dc42c8d2f223e1f3432c9462a94351e436687c5222e292c53a868b0d1a0e349378c19145e27ec128887d05a20dbc6c688c516e2011c25d94dd027a11ac41b83330de54e9613a823d0ed222b467990a9294254ac1ce91170f1a29bca8b869f0d46216c43f80a707b210549d254a1a94227ec5178ac314ea1b343e2868b0d1a0c4c93782451b1a2dc460c94e7a9ba20daa50d11714de1a2c3468d4f0cb2196c88f8cfb0bd942a65388abf159242a455f86cd159227cc4db8a270b3e0b5c68c911f1a5e21fc6108f7b26ce1054a818a82a15327cc4db8a270d161a3416b911f294133ce2cf839119e642a4a73950d2a57308c561550d8bf6)) (q (ReplayFast.packedGroup 6 0x228c5d28ed89fe3361c4d486789fdb10ac44a862515d93dee44d90c09c4710cc6afc019002e27024d4c50f21f909de30784f484eb20ec11ec22f2805044644592870c79026e1ec83f9067e0c54544406980d209d455e8ac50d9a08f456589ff138628cc13b876904a2044453b809b0f162bc40ca866b13522a642cc88fb0de2087c65a8d192186174c1678bc7229e1ad40e0909d100a20343e38e2291f703f447d49a98d9a26a266bc049073a180c9b24cb58f9249bc1628806813709dc0618d5f00d2044453b823d04ea2af456782770ed22a6465a8a4d01ce0e3404d8d4119ad36e63c78db91935026e53b8a4d071a2a6407391b113fe270c519863f0cd22c4464985bd17020a6c04d8fab092e2a2473bcca5193532d6088827500d22b3c13b823d0ed2300465a839d0092030c9ae887300da53c422984ef2035335e66b93ba9b7346c41a08fab0dda16e265acacb158a19a45888b810536358c544863f271a32d24aec7c90ffa257456f4cb594ee2a6458a8abd13fe270c5198cc51e421e3c6dc82170dda32d26dcca77062a2a6455e86cd1f81358e14a8d6315fe25fa088c06904ea2af456286cd04ee08f43b4840907220444a508e769aa703844c64b9b8f1e32d24d4cf21063226a2313d45117a501a60348275047a1da413b8ab9156a2adc3e289eb143e26bc128862714862e6c536838d1aa63dec3c58af10f6200a44038db9032a3fb453f90df187e40641ed82a319d93fb60ca878b100e0e344f58a1f135e06049f1867b0626359c6f79019054a0a8c8ed4f7b84ea08f43b4827700d22adc55c8ab50f8a189c5cd8a6d1aa6290c1c689eb143e26bc12880c31a8229fc18a90df187e329443d91b720324d241ed90c316be2a3a6a9ca4314da0e344f58a1f135e18fc332866916222a3c5c0829b0f62039c04d85bd14fe2ba48db887d198a3dea5cdd4a110f610244398af10cf64d24394859f0c6e05fc584462780d209d411e8277156a2adc3e286270f6221ec33d93490b3e3e8c775462784ea08f413b8069156e2ad43e28627156a2adc3e2887b0cf64d242cf94770c69189e09689af0c7e19943348b11151e2e0414d87b10186543454e859f26ce259c6b18eea822309dc13a823d1aa61da2034c111158208f456387c500d229249568a7304ee189c57887b10cd600a47f68a9517364d0443d4b9b8b321f142fd85cf059e2e6c5e34fed832a1e2c3668a2b13ee3fb45428f5b0b123c863668f209fdb06049f1867b1fda33ac5514fed8b3e2f5c31d93c92321189e13b80c30c4e357e2cc866517a635049ae850f28a1189e0888ac10d9a4ab45398277152a189c6a08a851abe2dca790cb5b131a1bba6afc62704ee35046af806d26b9357e2cf80c304ee43445c0850f29e218ec26e84ef24b5189e08880c3158208f456387c504ee189ca054b73954604562c18f5a82234ab408a8a6f00d2291411e8abf04ee357c810878b1b723fb45488599022221ec33d93470c6e17ec7f8411184ee045411e8d5f04ea1da49568069204229bc5228abf0f1636e47f68a910b322bc40ca89ef14461f0c3e68f2110621b3c0888a9f0bf6173c16781b903662f1c8a7863b0cf61a8c3ba887f014e10548f14111a45e04445b94f2194de36e44d989ef0de23464377821f21862f4c9a382cf178e453c35a81c1213a3c842f64fed8f622bc41c68abf136627bc51180e723623fb45408b0f03024f8c33d83131bde359c5af8d0f0552405a7f8c2cf0b9d045613a823d0ed209dc9568d5f0f160944578819522523fc43e286cd13162d6c6d690e1100a2ba4a7a8c19043e15cc02e846b1276250c24c811509753fc611e82750ed2094413b92ad00d2357c3c58af1032a44a43669021144e26dc4f986f1042e34646d68ff10b322f4c86182cf03724d0c5508bc7229e18ec85194e50d6a1dd48c48a831eb64dd42c7902a9fe31e2c52386f1043e0e344f989b7144e2bc40ca885515263fc424b898d074e233c883892707dd44a63668a71204e282c4cd86f1100e3ea460882a303fe4eca810c7b11621357e0618069255a09dc13a823d0ed209446af8a6f204252f4894935ca97b09d411e876904a209dc0348d5f255a29bc522838d20422afc4d989ef1446030c8618a9101ce46c47f68d4115013fb61c68315187e437c65291b716be343c1548feca04329141c689b313de288c31f866516222a4414d80e7192646c42de900d1f56125c4618c9b008e07cc0a04d5f818609dc11e8d5f204252f4894c06f0a1e53c42bc93a31072350489454bd84ee357c9ae50219abe030c03482770b3e4d7428794f10c76137427794bc9fe3289c4db89f314e2291c5498a83071a039c18a88371f820cfc2c38589042e087c1ee88b7131a232c32985bc9abf1b3403492ad04ee09d411e87690c7e19943348b11053640844c594f517020c1c6af87c518324384a9a809b10f6154ca818687147e29ec34680e7071a437c6628ff081370a5457f809aaa2332cc2bf855f0efd408613b8b11053619a4332863f0d9a030c03492ad04ea08f43b485d70b3e4d9c5c083071abe1f1404d887b18221f148708c190d9a53d44c585532a06544410b951d048a4082a88cc190aa61f148708c110d9a53d44c58b5b0de61e3c23584bb127e250c49a8499162a22cc120887d03aa22faa81caeb14c9026e183829504d2) (q (ReplayFast.packedGroup 6 0xc6c0b483ba9313167c4c484c51a0e39f28fcc6db23f1396e72d808e931301a42cf89889b1f000c03493711b1e225a4f8c599203240fc5e384e113e140663339271228a3f2c15887809b1f496c3338d8e93e327c4a2a49899cca2624a654e798a2a27826c7d1452435208e175881f885e10f688580a700324b7c00b89c112ce0c6c06ec5831b65000e001827500d2207c56489bf13f628bc5618abb150e1b3406e8a9710461f0c7d4926f0e420c6c6308245087a2a942c184b9096e2cdc677868927ee2b7a21ec43d1125208e366882309e1037640f8a8704ea2b243b4825100d240643e1831b0b562b0c55d86cd145e27ec4df8d191f5249bc39084b31cf22a9425c84b7166e091406e84191b1e329c1c38a752986292a06ecabb145e27ec06e8d1f0f2224cc24c8dac9cf317ec73c50198006223c0344dc58a2a3ac240fc00304ea01a4449888f05d6207c3f8842f00324fa240fc06904ea000c449888f05d61fc421793c8887b0bac2cf881f29962d2c8e78d4682d7076c0f28164800705ac21e80691b8a1f0c3f9800315862aec59d86cd0e42346480c53f781be1e44378934d8546201a80cc4b30d9a13c42cf9367262a0232001c275087a05ac0348dc50fe61f0c3b4934d20321ca49f481c127ee502c00190b726aa41e4366898b0f1a53d442d8cb5100a06a484e400380062172a05c59f0c6e077ca6553f7a9264fda9f4c01722d24f0e9c48858a03318fc3e1885d27d24064001c3e307c22164001940b143e2adc9e18793119624dc24d847108d61c82a05c6cd0f1a4d428b4c01722d2259a9f4c7f30b3e532c9ac936727c73cfc6a34dc582d610f40348dc515862aec9e686cd1cca13c29eec39127ad371613a843d1b894d3655f934d15694e061c8835aa6a34d847ae501994fe2a0c4ce8a78963b143c58e4dc58ed201a49c088968eef10bc44b416b8b3216ac21e82750ed209440348dc50eee2b245618a87279a05ac5e386350a1e225c3e187f3167607040bd8071053603720b5cac31b8a2a1c56485ab04a249c414d93dd0f861fcc59d81c101bb2a9455d86cd0e4212dc25c8fa924de28bc4fd89bf063631841228b3715c6406468f858f02d6240449980c1093203741109350a7bb225c9e6c42d085e2cea3bbc06904ea1da421e859927021ddc55f8ab515021e346a7863f10b645745e3863507b229bc28783912a6222d47298f33860e11723bbc8970fe64f243bb872928aa2f1a3bbc8970fe64f2431f8c8b0c7e21741ec9271060e16640618f330a2e1dec3bb808d05823204106946917d23b0c53f4f3390ba0f643e1863d03ae061422e808d07221b8ca34848d1d8612cc53f8f330e414f2600c801712ce00746a7863f1c054e06216842f088e110c00c8017014e28a44b3803b003a1b349c093289b8b16642fd94cb26b24d9c4c48e650fe6351c0918a00931310b440f8d4689e32a1c54b8f41154910f604a827500d21fc428a843d1312336475887c1107213c266cc06d0a7e33624c4c275087a145403487f1012e1dfc3c28839053213c66c38aee887b145403487f1012e02543b4859915de18f433392711b8a4dfc1838897088610f4127835b13120af413e84f109da17424c4c59901861e142e8898909e209f29e0c7e9085a225213ac75704e94efe21993bd811a25ae2d3896aa7771b6c9f453a594b629bc91a8a80a6e729e4a098f1aa68347dc1c28a54a55b2a44a098ca8a50f41ec1ef910aa4b72f1c5e981e126fd486e36d937323f31e04894d1e90e25434658887bb243540ae28a93a484eb09d403488a321a240ac698944500d143f63f48890a1a309d4034842f085a497c4518d58a18338b49f4502b8fb6225275ac385047e0c6c75a50218716399a61ac58d0b1e30d280dc1191229405e00c89669fdb18949de436d8e4a0db441b481f8d420794a65427580d21f6c13a881f102e1e8c661806904ee1e2c44786a51bf23fb459d4465873a11927f6d10b22ba41ea701d3bf1957166431b937f0ba5207e3b2881e92571b8c28b8e02903f09d4034892b0fb6228c13b8cab25ca35644488415085a207a655c7db114609dc87a857b112210542168019103d24ae6618068903f005c37c427584ea207c71687a71255207e03482750fb6030c6558ff1114609dc80b92711fda207a80bc3911fe208942028ba506c203fc0fe4ff180d652ca655c0c304ea166403487db1ed2530c45a806b114609dc95c89a9061643d441181fd0af613bc23384630ba20dec20a842d01f24744885831b23f122d6495807084eb01a413a88171c5a1e9c3d2876513521f6c117840704ee22446ac8f8b082a10b400b91d1221622d405349a988564652411c6a1111d09d63b28274903f26a40384277885e1a9c44a427580d23dec06182752a024ae440f88230096330c03592e50fb608bc655878121ca09da655c8a310760d644488d59087e15bc655482380d60e4c07d81fb202d207e06182752a024ae40348cc311463dec3ed93c10ade208c2bd84dd103e32ac4f6c5a513d932ae45192c11122223c7848415085a19ec9ee801727121afa40fc39308ce117c0f681f9085a2cec00c801727121b2213bc069195622447328eed103e09da7f6c0c30fb601c428794f1279a207c448427580d23dec3ed8d8711463fb47f881bd036e2e9413a87810efe188c8728894a02f) (ReplayFast.packedGroup 6 0x45ae1ca839f26d9409681280dd26d5444e18a837f2225409606e916b204a502a8f9d4bd10f545ae0018b68a04b03749f98b77a43647423ded1f3151d037600188ab204a2ddc1cf83a115ae2ee49e580dd0caa1ef25bbc00316ed40960018b789fbf03140d681049c070edc5314b33862220d4599835a98eb14fc63a4d778006212a63ac537105d1ef69e5908726b629946498a3a81bb2a946e680dd15750d2681287bd2275000e1a490b100052b5e8438a80869b31d445383951fbe10246128b1101c60af490e8e0306b10d260018d7706920d349b8925b15ad0d36001834d15862a0492d876722d5496e6bb834900060efe30394228693000c1a68a81158a0d243ae83bf239b01ec53743bf86924dc46bb8ff1239a0efa1a4c34d158a2a04001834914de1d9c03d4349869235da8b5cab514de539452d4e03818e04126bbc0030eb60d348e6936a95af166436d883f0b322284449925b085a10bc3339414869b000c3ad8003288a0d345a992ab15ae45aa1a6c003069a47343b3936d287a47341a680030ece4db49fb91cd069a000c3b3944526da181ca78878d1b7a1b3400188a11126223c70187c30c7e35dca5154f195062a845388315114217346ee8893148e0dec20a8b229c074ddc7015445800645aca78859f288953c61a6916b239a000ca1e800327ee000c3b394f10f1a26745338d1314a553c63669351150545ae001876722d553961be8e66a92f525c56554cf85ce093aa5ecac90f8a2b42a59cab70f8a2af29d5c53f0f8145ae1a691cd26d90d36001875b06990efe9b8914523f10d361df80030c0e508c1a6515b808202448b5434d877e0d268e68349018612a424f87c1057e0af469694aa869347340018607298616642e880f90b9649c4a5586e31dbe456c28b93ab06920d3431e82b928c7394c22e43bf80061d6c1df51f98db61c4c9d5822b1f4e14548fc937b1b36023a8fcc7f923f1511630094cb0be22b5e4508ad6990751cc4fe43bf80061d9c641859f000618042f884c124ba532ca3983bea7e74fcc5444c8399064734001940b287b2284449888f0fe24f32a05cac928c62b42641c0030ece320a9fbc8a11126223c216842f0fe2405e00b9016a3a3502c55e4c83a7ee000c8e88abd11420e546418ddd1126223c274842d085e1fc44f6801712cd47468e693f700061b34a0588a11126223c216842f0f861fc400b8d0923a1502e565899d15314fde8e6921b27e74fcc541521ba436493e9a48d7ca43721dc88b93431af947363b08002a1d343a452a4fe198a629526e9cdd3210d396e20d8a789c2716643328e128f7b1ef4a8b4d0786fa29ca4c4c635239a18f245ac11307060dd2081c2270581000e45a8069268a000c7f08102829f1954a0f4103800601a4081872915de18dc0a787f324be06144c0414f80d2040c31a850f0c6e2bbc3948003116a1b6c72d914502f6502492f4103800622d49b880690206493c5428acd0fe21fcc92f842f14be053c31f86db2436503ca0f414fa4e23f2c10682bb056e08ac5398b6106f60e2422e81f91491040e45a86db26e2000c13a8069163a4064927898927ee502492f8ecd085e341c33c921b037a06dc0d884d308ba07ac081814f02a213d2a04c42d112d501ea0f8acca7ef1454a1e524f8ebe22d26a9c0e91aa522d6034929f1169396ea2a8e5b24bd22d60018ab904ea2b1c566878d116a166492753e9885a10bc92f48b580062ae413a8ac7159a1e343b4806927d218dc31a850f27ee29cc92792b90722380c45a842f03ae3cca9fbc003157209d45638acd0f1a457454253e980062ae413a8ac71b5e2b329f1cb1110c64f26115871297bf2f7c439418b812a006c288818b0c79000e001929f00d14f0e0918d46a53f227460051cf8a4e53f28beca6d0d9a29ba8a1c569239d39f626091d293e314c431b41038c1e4a7a001c9f10f86040c56180030ebe29847fa80690fe21fcc59d81c1150e28bc4df937122fa2a9418d8385047e2c841ba8727082e51d2081c10300061d7c4f880690fe61fc436d87c326e209d48be91431cfa1c4c8f48aff280e503c046822d030a4e966c38636a4371ca46c38d8ea287442c053801925be005c498938923a2255c018801d217e21648508ff50f260c6c1c28d092286232a8bec59f26ce4f8ca65410380061d7c4f880690fe61fc436d87c326e2040c8be8aa5137e27ec5178ac3150e2cec53081c1063608fc1c28d0906ea3c6c4188117082e419a8bec06900064dc44f8875f04ea1fc43f9921b03824f0c2cc86db0f8620fca0783111e3e39f45c38713085e0834116808d053606140668bc703d618fc0f6946910b21b24870857310064e948be92572456293c4eb8d1f048a095a8bed17d14a14f0e2cc8d8f0f5a3f2c91ac2b115fd486e36d8cab2216005c93891d11f9648d4115907a820716649b385fb2996414c2e88ecf2812351c09080cd020539f63c591450eda21640bd863f0c71363e28b8729299e4b924f8c00326e227c46c782751cfa29841c28ac3047e2a1c18d8a2f13f626fc54b898916422a9420c84170b060dd408b883720cf1b4c36a88b3122a419c2f049f18db640644f88caa9cfb1d7c00146fb90761bec1ac4d8f80d2000c6c78e7d26e2225c217842d2436006400b878b278539f636d85150f121dfc144878b22c6216431f94930c72)))) (q (q (ReplayFast.packedGroup 6 0x47cc1ca93a896ef04547f48ba72a2e2fc436686cb16ee29eca358a7e96ef2fc406e8ee721623b943658b7728d6501442c878b0f0247a4856546b81ba3b9c77283950eb651aca868ecd0bd2391c35a92b903d2077422e5517822a3fa45d386cd2a2e371c53f5517822a3fa45d38bf10d9a371c54e8c5315794ea63d093bb0eaa1c2c35a84ab03d24ae490a4bf18d9a20c4a1180dd0d4a1a9c1ca903b1142557c33d875b0c1a2c7c5214ba781ba29945348ba717e229dc8138ccc9fd3037433d8fe927ee4746a1a8ac49fd33fa49d494772a2e0d349d4947701ba19ecab293a901ba19ec8e88d7d154d47469d4947723a23d043ad9536a3a3314c8e854778ec22de29fdc9b514954ea606e86a50d4e22849d488a12aae3d04aaf4fe981ba19ec5328ba714e23fa46118a769fd303745f8c6a50d4e22847a38bf120f52e9eab086a50d4e555483d4b7387322e9a0a7c83719ee2cca08ac115150a2b0454a954916e61b2c3668ab9029e3b94aa587a918f63fa49d1942728ed053e55c832d268a053c5664e758fe6228c1828ce18f4233825b9c11516e539061cf8e4090e31ea455e4115aa920454858887115024fec56148718cf60cb4366955d216239d45448a7f10f61f14541875510e139d6aae9563065a421c73a867b205255968f98ad09ceb39d45455563865a55863b090871d1322ac1cf830d1d121ad40f488d2a75354048854115a7522a4454f811515014fde35286a72ac2029a9d4d5490cf64ea4aae93f7154e308c55053f7aaba4ea433d93f72ac655941d090b1150e417c9f9556599d628eaab1c11527ef557419693cb1ceb39d419693f6aabb1a9c352955d221655864509500aabb1a94353955d2aad557ea8092deaabb1a9c35290b1114240a459d93cd17e1555e4508d5f2a0310b45f853a98cf64ea453d8a7919d626d451d53a9a75226d61d0860d13694d963069364a75331ecaab93a92a01556e64a8a4ca75304549d48aa4aab32c7c5265501aa022a2aaabc67b0d4a1a9caaa92df23fe33ac6af5555885a227c87e4e758c1a01243b38f150d6a079c0ee8e749bd71d843068deaaaa72c5479055518a7215faaa7c58d106d553618382271469552606e8a95150a2b04001832d2a921b2c3668ab92a964d143d4900b210e1c2c255822716224d72aa5d0291599550658088f712665504290849aaa9303745b9ca9516e62a1260ec57d1839551e07486570b6d519679b93a1160a3f0c9f1c0e90b6d4e863c8821f16b5452e012914aa0cf20c4833522ba0f248aa9bac04927414ce643b937490d321a46c550a58eae4292901c40724053e0e1cb8f82a57b161495e52b5a43e4ad2975c3730232045c99c507f9e9e41fa6dcc7911b7101f62ab807c99a73d3c66940dfa01a037a8dad20523693f5e8708fd6a17b4bac85e53d180324f9279ec1891e794e863049464943300e450c4e19a40a38628adc03b22b54df62cf93a0a677028499d5283884e4a0a988c1df26f94b762cf93d0a2db00648b652c79a8e4b72434c869258d480e0359202942b0cb450a42418daa09028b4c01922d1406636d901886934f8c1a4528f884e4a3a573d38315cd3e2e7c58f1e9cf701bc73d4f838b2e4c426e5c6411b952e663508b9892ab25547c1525d907a497247dc66711f5548e0359522a327165c8c95521860e54829b3c5a526cd516618a9458a56b0afc95a523d8b3a48f2a87c5971f2d2d7636c8b5c810f1674043510d8b32443281bc38b206d4f0645193c0a5e71994a87488d911a4bca7e7c3251f9d06ae0eb81aaa3c311fc8f0521f857e487aaa2cb0519362b7c1208b00aa8704646774a35873a28d2aa0c58319261afc364868903e954fe574849aa0171ea480542418f92090439145038f8e2b7a23dc47b0bc21a14281553d90f61c6461753bb8f424eeaa9dcf3724fa3e9479055398162418206ed0b101b9457e259915eaa6726e451c5371a6c22a845239343163d24f649e8a8a81bb4dc42cf800301ba0e541cf953315ae54e442485f1115612cca4b9391210e1f14528823f0e4d54e63009370aa67000c4508bb8aa5f08a4a1ec28705060c0412740dd81ba3aac9b8c00326e20e5481d943d28de000c9b88395207650f4a998a9f15422a9c3e2952eaa6754cca1e946aaa6f0e5481d8a992a6b54d45454cbd8b1e32f2a9acc5314f154ce00180dd26e20e5481d943d158a2a247fc8a99159654cc82f8a4caa670c6c51989ff1386195441b8cd521921b4c36a951d81b62c02a86c22924a21c4425092caa87b000c5bc9370a7f7527c6b253f79532299c72d8d4914794dc69b88a87154a50f49fd5371a7ee4dc4a86951794f651ac544550daa1a50146b28a68aa1b4dc4629950ca8d71a1ca358cccaa1b2a648148a76aa03314c54c537180062284449888f109610b421783a10fe24dc29fbc0dd00064fdc438c6db0f421c2c4389445210e28ec53c94fda9264d6ca78cc9314c951164558853061a139441748718c1a21c2a0ac3a110954fde45588932782212c6ac842f07424dc600c8f4725be005c8ff9389192a2702955c0f106b5496e3d68d8ea4374fd45a4d1e90f0d208e1d1905e81bb0374a1e882316920dec1ca839f1b7a35dc32a8dbd204b3b0ca344d77951e299c7338a52969303744508d7690470374001889f1692224c6ac8deb0c02208a06ec0dd204a) (ReplayFast.packedGroup 6 0x50fc31c4b3f907e3e8c59f87b110e552765478a9d157a4d2484954778e7628b439a5475898612844f6546f8aca158439a544585b20f3a9d4d3a9149550ce36e809098570ca46155427a8662a9aa05c7a10db6469a9f5ca7f15022a245419117150d4ef636d8295228a1e1a5f8cbf1153d349e1898d26a7532914523911714854e9e90f83d4a6db1c4415e870aa2d74ef41a6c093012a51d206ec34d024a1a846ef80dc82bf10ac4494125869a049406e867b0b3e42c43008df5274e45ac5d9936d02be36944fe945d0966521c77453a79d560e541cf949ca72f2b2c3c68abc82bf20ec193815f2955389e5378a7714ea389c536415f8a2e509c8fc815f26cb01b403587c0a5770ba43c4528f935e27ac50f8caca35f010401e85f8824b0d346fa834d21624a3c9b292bb0d4618042cf9397024a4cfc6d286e30a2e4d9c82f93f5064a123c3de878b133246ba9b2c6010b3e17c42f984c50982167c500947329ee109c79e52bb8d461a7ca7b8427002d4ab65f48abca51f2e3c1a651bb94ea0c4c53a8c05149521a6453886901493ade2508f8c9b7754a41ea41259de204946dd4e2f86060a12711c2332879378e2c38f710b7931e649d849a97c713ec27c85350afd25fe27c848315ed1d563358b1117a2398a273d56128710d364208115069a139c450842b112646ec352955e89cf0d34420811509ce1d544bf8a691d522cf4a5a89cb29d608bc3d38afe92ff0d343aa8a9f09ce2a743668a8b06262cf452a821d06fa3f023aac34d09ce2a745538a9f21623ada273c7551b8e0d3442081150eaa2a9ca5784e723291d561a68c79280a210408a8be30eaa1b6c9dd954b0f4225fc8d3870d25be2774ab5842927d52f8e5538c79154a52bc5f186db0652272c645957497c75454273c41526710d362739477069918ce20a8c0e89cf0d3445587fb10820454319842b1c46224c33d8ceb136a139a319c633069a31ec5f18a9114de2ad4561949f0b0638ba5f1c34d108204545f1826914ce294c1be8313136a4ab25f1c34d0c662f8c3668583136a340ca998a7697c72af43438ceb136a290a59ec8ab1bc50d364208115167a3aa41f98395069a2284215903b251e117c13892d2869b2cf41ca8841022a0c941f9835b01ae18cc1a68be319971ef4a4f8cd497c718cc59e834d0f7a0e544208115064a0fcc1ad80d719962f8a913cabd296633325f1cb3d069a18cc3de83951082045419283f31d522b449a594bd23e62f8ca7583cf082a220a8f9cceb14953fee9628868967b18cc420811521622cf4450842b11264ea401691bb0cf600646af8d47002e33ac01d91ff07424d9259ec63321621ef4a378655167a29dc95d839f17c6556a59ec6550b062cf45378ab51c5f0c4c8d64b3d967a2adc8f98a708c6718cc6e38633072a38bc4508ffa9c5f18cc1ca8841022a0c941f9835b1d5208ac1f98325295e25b40388675082a10a421381bb12ee303c97849778a2a4e0c31d463392ee210408a875518f21b6caa587a1091e1c344bf89dd2ad6128494b8633274e26124bfc755288925de420811512fe2284215802d23763f6c4498d5f0032005c33d8ceb20be25da4bfc97f152238bc549497f92fe2b149a38ceb20be29124bfc841022a52bc94b86db281655dc4b68329244e25fc7579574aaef55dc20a922714ee298c189837d1641489e36d940b26721054abb8841022a52bc94b896d065226643c595752af2024404789dd244d55e636d90acaaef502c36d9576a95f1b6c3d5850f295e4e0c9d155778eba4162a05cc792815417e1d0905eaaeb145c6b98ee70efd55cea4192de9a97352c1b85571863e22daab7c0f1023a0352a5ad4eb045e0aec31947bd8f7a2a425a1c7c127562d0aa13c5a50a2e3514a5a93f5284e32c29dfc6a7277d55b62be882eaad71ed4715556980d608ac5a74cf599ea25faa57c6db0f56143c9fa93a31a8a509c3c1863d031252baab3c32507fa48dc1ad822b01f601c2428c75b10a120563d588148c5b1b6c3d4862d2ac71c4c061870caac318ac1e9555d805a3f6ca4180a6aaaf428c25e52319e9e1afc2a592310fa904463c493830221555625b94cc9ab3230464d80450432097a273ca4709ce227c6ac91bb23fd552e3aa8b76a3771a9c21988929c47139c44f8d591c4646ec6af55498cae54de0f986c2aa2f11ac379546ba906405c016d46b06520624016548381261a9ca3a93be9a2318343b38d10a8eb145c16f546b8fe60a5c04786e327ef145c3c453a98d4a3f6c28a87f127064e1431e8d8727560f2c3c24e238862388a90cd1c5097947e66c393aaa1a322948689218a3e7160c8fe4da58dc636927f4cd5306792fc675b8a9c974f0464a3a47bd8f7a2a6208ac115174e2fae5678a85291a35f25d3c11515462a145d3934515822fac5f88ac70d962b3454a8fe90cf643f600190598caa2b8489a4fe993ee28ac4dd86d50da6160c2f18f41822e2c048644e7584521d7c38892510942520a5f8c8a30fb64eec13b8e7524bd2fae54a8f4115092e9e94f8ab9152a2fac4518ba71ab234c49f490fc97d72b344ce8ac6974f228c4498d5927d12dde36d9058822b045406e8fe90d9620c441990b1174e2ddc5488a9f17d62b0c9fb91ad226a266455a848f0f161c2c3aa91f896ef04545d38fe921621b2c06e867b0d9a2fc45bb8ad11576)) (q (ReplayFast.packedGroup 6 0x2d2693886670db640648a28fcb0fe62d22776c2fb1dda0344ac986a505f6198c2bf862324e256c435386a123ba477c3f9829328da122c90f86df21964894777902b09e610b48f151df8d4e1a9459d910b20f645a48ae502b8fe6477a776c6630b3218242e880f32b561fcc81542fbab621a842cc958705f654c47f88fbf17a6514428b850f19663bb4038959b277f1a9c35280d1244a023c51493bf2a41569e6e68a7113ae28e45328a7514d2432459189cd883233a217dd5b12b261a9c35280d10b32172c30482fb1a622cec885907b23fe4a1c18a95a685f756c42cc8bd328a2145c17d86db107e031c04742fb8fe61a84ac395b10b322f4ca288eed1966143c28b80d70b96182406895930cf6489404780f7018e3bfc038883f05261b2c3b895b526a60bec6e6842d05da08d4131872507b2273474dc3811d3527367428a39139a29a2ac3c6df0fd6561cad895b2ab6b29cc5428acd22262922ad9c59917a62c5ca2880c70a2e023aad8d5930d4e1a94350867b01a200b46988af514522cec00b92df008200744ab893123b256c431f866724e2188c9de8d4f28d556c601680a70b3256c44b295312b5e0e1c8ff55b1805a029c1c095af8b32172c5e9860901ae47fc58f8f0b2316163c23a8eb3097207c457155ad864e0d6aa96c24f04fd3a8e1ce8ea295cf1664a968fc687f712b419292710cc608ac1fd95ad2a4e2b9c8e380190b8a456aa93c4312a4d50ce00c915a95cf12b4a198ae6ab5b10cc0c3912cab572bd48ad55a98db220faad3c38d1d0956960f8909c9ddb121477655a38a4e148435f5353a6a62b0aad0c4c3091948963b49224ab3f520c92f559da1a24aca9a9cabf14de2a04a338ab48317166404b8515031602443c28ef701f247a49a9535f8e524d7aacdc22b1f9556662178e6499d3044c1c3910919d1565e36d936c9f8f16647e3559590b22b0aa04c7f32811553e369954eab27227470d548585125212a3dd47b07710c261848225050d337e2b78cdeab2303fc1b0558f86120a1c15e8828872f0e5c928558d957629d48c68a60ab171fac71286df24e239e4ac58703885e0222131c30708ba098c16040c38e06030aac5c42d1f99384e44e8e12a417228c905552591365492a72cab9159a297c54294e514e556262998872ab0f1a94353808895cb1b845728018826b228c09a55858db2129c41f8329279d35360fc8d4cab0709249845581864a471c1fd82b107a944c68988be2a05716642e585d10cc6122c07986e322b52bd635286a7003125f62cc86a50fe21454815863d0dc62bd24b2c97d005a16644b2907b0dc61a943f8902aa77f005c00c803a92fb0254a414965805a4efc4be907b03122592abfc6db2085492e00d832b1dbd42a614982fb05d92b5607985d08737182c2cc924b01fe0e6c854860b07362b54061884e9aab0c6c0898d54a3bf1664312848b0b8a20ec37180d5011d2df63038e4081a32284abf80d124162df45eac01913eb005c51489f496fb1a9460640d1914203443528ddf00062df2068c0d12afe2284a8080168a231d6c5be40d181a255fc4508e1b0db61b8ca80898512ce02442888891085625843038ddd28460dec72095091cce3d1a288c6e301221dac020803b254e16643038be301861734ac040d18b3220fcabf88a10a220344a80801712cb1a945ea4511aafe16644b286a5012214446ef8d9e92cb166441f957f1142540400c80a723be25941cf86071bb9477e2e691ff0032477c4e58113062235561c18d54ab03508c93c557f91421a9c90752178fde485aabed46f090a51daa99c5a50a2e367aa13c7ef0f11506636f93ce9dc73c6c541418b8c7a18d40d8818a9d13100c06e8b43914210ac74a49f5808247622f5c39b13e9100e06e86df080617ac06e8b430e921a8c74480930fb202625a1c5eb283203743a784030bd61a8c06e8b4317220ca4a3a8ee29687100c2f586a303d2061c06e953303ce19eca13808d06520354a8a912d01ae143c5a18f2b0efe18fc3e1887b1532335455354278a2e100c2f580dd03d254cc7958d8727561dfc3e186a3012619ec261873b04964254134887b284d17ae20185eb0b4a169c2cf8ee28bd70374201874f2af651dc2f586b4aaf7159c2b587348bd717ac2679436aaf30b841728736aaef29b4abaca9d1a92290aab0caa714ee35245264ca999522a2aaadca992ab62a9a868c2950f4e1e02672c7331051100e06e86df21a255849c18ce5107e100c048556181ba1b7c86880dd08524bdcaafc74f01b9552e2d285a7279d4bdea3b808316961cda8ebcdbb1e7933962d38ce4a1a3475c868896b01ba1d2436f92f70fc61cd42668090a5ef434406e874925ed52d629b8828a79f00fc020873aa5ef25ac8b592f70fb238b40448eb903024dec5d151d781ba54cc4b591d7279e552caaf94b495cb1334572555f8fda26b42668eb8aa974f3c06e95332a9647e43a792f6aa9754cc3a192f70f564514a8a818122ce20f43ba863caa6721a4a1fc8a717914f3e8eb943f16520374394803f00823ae404793cf0e7554a645380a4a9ef00648d754b595fa139c8fc4f01812e02542d28f010c6952be1898a6ca87f2ca43948090a5ef25ac8b591730032010497b8eb8a3af1b7c06e513d898644f2273c66925222c443358af1052a139a59fcb3f107a475c3d7850f10e6) (q (ReplayFast.packedGroup 6 0x62c93a8ea10e5241ec4518895082a10ac37c910b247e0fee3c5915c85ff0344043818b0fb619ec35086a50d4e228c17f8d3115ea005c96f893112ae0fec33392711c5a122e185882687f7021c068818b05fe1f6c93a80a71ed216641fd907b2a6247fc1c38b1f1e1620d42c6858f09723acc5918ae3082a10648ca910a87f7021c068818b24ea029c45183fb091e12b480b86cd1b5a1bcc3c5821d247e54221fdc38124ea56bc05342ff810e228c7b487db0b320c1421682ff105a199c5ec8bd309ca173a17fce2d00e20bfc413415588c6055422f42fb809246ca15fc433112d062e3a58274830b021c3f488a31bf1048e50590db140d021e2cc82fb095a12a404383fb091613ac19380f92b2623ec00182bf0eee062c04a81850c6e55bc06a85c3024644c4776804a8317005c75087f1031649c23bbc3fb28110afe15f87c089d70bec24f808d05f60fec3bb84ad1c2625f4245848f27a10fee04382fb0952166435086a50d4e0fec19380f9002e1fcc275923d1dde0354318817f00e23c6415fc2bf057a34b2275d2710c462d2478c43fb8d4e1a9404382fb0952127c256848f07f613ac9f282fb0eef127c04744eb8cca3214a744087810e1ddc2cc84eb1f2e17ec2f981232812005a275c9cd01a20bec043848b091e12b4275877711f64f1c00184a90b3226243e187f1002e07040c289a90c6e0a6c31f85c3226225940248e49006e39da4b2c96526a526264e684eb05f612b4043877713122b546a48ea095ab034417d848f095a021c245877711f64f1c2cc81850c6e18fc62c498991f6166430480f3112e223c21784430892005c0b0851513112736043940891f700b456a448b8b32562c71286df0fd62bbc9bb848a89d7021c709448b81064bdc26c873e810f0bec24784ad0d4a1ddc3538017005a564c06886a1010e122c9e3935311f619ec7a787f31b9a10b44e68dad09d61e2c938862328d9273655b89af13d629b45218abb153a55d44e690c889d7123c25693530b3236b43668d1909d60e04538878d14e913ae24784ad1b5a1b3437982ab041a53d44c588fb1e9e0b0cad3821d1bda0c0427582351c923efc39187250a563c443c6855519a6291a275c4a9093e42a4176828128a613aa6f6ca610f1a297247dca83150e37b453f448b8d4a1a9c00b87f30b321b7c58b848b018e3a5c2e7408781a20bec25695930d4a1ddc35380170fe600b4254848f11f648f403886250c46122c149946d0d9620ec36f878b0572021c9e381091b9a10b4176823506ea1bbca1d4e9789ae13a439a497d8b3225f46cf44eb89d6173a4d4d3b526ad259674b86cd29461bcc10e938f285a3b0c52e47778eee0bec2568965093e52da3bbc7771c25259624f83fa8eef0bec24784ad093e0fecac98777011e477a3bbc6a70d4a00b4a3580a7221e2cea1fdc6df0fd63ae217dc0d10b320bec4d492710cc61994ac5877729860fec00d832701f217442fd89650006565c5a48eed1e7a1fc40c54f3d8afe134c9124eed81f232ae19393dc9693487c93149658b3200b44be8f3c87f70bec1fd85fb26ce28021fdc77729860bec4d4958b0cca49c431f80d10b320fec0018d9f2b2e259465581c11dda1f0c80c84b3169240ae55c8c17158140664f6808c96933f2c80c87270e4200dc42c88330d9a360455b89af143e2d2280ccab5157e1e34aca4fcb9576305c5614eeda4e253cc0464965812654cc04743fb8cca198c016897d29063bb41fd80a70032405c59d85c50d9a0074994820d238d1dde17d89a92812562c33292710b321ddc56a80032b2e25947cb85fb278617ca4b2d02b01a20bec4d4958b0b321ddc4b2866528122b54938829b0c7e1f0c3f88fcb002e00e40e09018a0570bec4d485990eee259433294091a9318fc6a44c59a2c631626a4cad501a2225c20a8c59158e29cc5428ab928ce2b3262ccdcd18b251a47618a6514f6352451d4c59954a292c53a838d16452b564be9483002d25963048ad48eef0bec4d4958b24e2166462c92790bf6259400195971352166417d8c5924f217ec4b28d9f01a2562ca04866524e20a6c31f8cab03821ddc3e18fcb00724066a038e77a6a6373473b946910ba3b0c870899f14ca29ec51d8a7f19d20f9c8f74e779b9a2b244df8a2f15762a1c5528a4b14ea33a47d4838d1ced3f2e9a987210d9a3a5e55b8a7f1d862aea3bbc9a90c7e199417d940912ca16646cf8777195539267df94691d86299453d8a3b1c923a5a7dfcaa5149629d41c68e9699572cec00c93ed202d259606882fb1352562ca0492710536199431f897d290647fc4b2925f1676029c00c92df071a0c4c4988031003a255c0898d2f16462134884902f047e325c674909d0f862464a634c5985f626a4a04958b0cca198c93880d10b3218242e88eed000655fc6cf857f1f7e31646554d9f812a14546cf4fbf8006035c2bf924709e6012425984d32196145c4f087c329ca37349a98721182e45f453f8abb07be51c2776c97d290650ca655c0030b3218242e884f309fa03cc0a295330be6134a4d4c2fb0b321ca431a850f1dda3efc4d4808d19553bb617d8ae69693290c54e8ce921910bee35286a72b620bec93886630c4615fc5a48eed29863f2c57a8a29002e01048ec93be9f97530c3118b4924e21a9435087f328da122c90f82bd0dbe1b8c8658d2d277d) (ReplayFast.packedGroup 6 0x2d746e2427584ee1b6c043929f02221be401684f100061c0c13a89a7142e278ca028aa514f64b7c54f842f063640a46b68a691542217442c90c90f161c2c895870d091e29549a0820d0b6a08fc1d4883104163eaa13ac08702224a7c13b8275005a1be436d84f10e061b6c27890fc8d4f41e4a68922a84eb00b437c86db09e2021c3818b3b279a35b40168003103e12e4543831b137e28bc36d86e5112e1f0caaa827528224bac53083810d4e29d441e912b24b6503a13acac92aaa12e454389fb137e28bc20b82750fd1207e36d905915851c0e4d18a1313be2a2c54b8a791abe2a440e0842f1ada2a4c86487030f8e5262381c31b18c2555465e89751602091420b811706f113c671287eb0e0510f64d18a1313be2a5c53c8d5f151e2a4c85f81c124de3ea483c878d17d207fc8ae8fd7276509de04381110df20d3440f808702224a7c1a6802d1ada4dac13b9405154a29ec58e8a9c84ef0d34043929f005a1be40888d6d26d609dc47d8bdd09721774278843d0caa44d442e90bf03823fbc42c83e10a522c1456f8b1d156e2574120831b265e0914aaa8f4106f12c763668d4f26a113c60438111253e13c206fc31b18c2037c3c8934d16b518c63e495128bbb2a1c53f899d150509de37c80871346284c4ef8a8b152e29e46af8a91151e0c6c0e086cd106e42fc58e87250e4617742ec87c306f209dc20b88a30c612c762c7858d048a090c5718cbd122a1a1489788f70e4207d42a586c692cb0c6c6d9434d8df200b471287eb0dbe1c0a15fcb4924be0d342198ba7057d044637c802d010e259408895730fe214549c193850c7a361c0c0818900e2272c3718b1c97a71fc464b4111885604424d4cb1d0cf104464b2802d12d645ac04386f9022255747ed88971abe2cec00c87c30fb624c4018801d2712337466a8ae92aaa318406b8bd30dca26a47e7907b07e60d6c1c991ff01b63d625e9c0871abe2cec4ce946a96931fc45a4888e974f2cfc046877918552cfe2738b3e969314549c18b4892cb00b44b24b49a70a3e8c43182950f09044671287eb0dbe10cc44780890a2a39e40884af5849e0eba56ac38114e127d64658c9b116e25d408b9108939b05d41dc49a9a0622c54aa08cdc92cb22740af44b9897225924c4c313185d25f6179880692eb347c580811723892596342909291f700e401a903513c520b600d8e7c8df300b4a0446a7870a0e041c38a6114ea0e5c52546a5863646b2278c5d726d62aec36684f08d431a248a3447b8d121b342c185df022e1c94571849508f509d634488bf15be24eca9f8cdd0d6e4e4c7e1418599664c1a016c0870d4a1a9c0168af51452005c020818523b203720c2c6a70d4a00b457a80170d424b7c043867b030a1be459d9389014e021c6af80170082255c49880310076122c00e82750b0616d42478f9509ed122e2c185b52146568c66a8cef21262c7c82a86c3023212e40cf872f091609047ac46f9805a1a943538185014e34c442a80870d4a1a9c6af86a125be2bd400b8957126200c42c1867b0df200747bd907b07020c4caa38cef022e4d14a9d90168df3021c35286a71abe1a8496f8af5002e255c49880310b0619ec6779093268a2c2480b907b2a8e122e08b84b9096e046457185830d9a3cdc24587c924dd0616016818489d728a48ec418595ea1a9c35289f4805b021c01680dd030a228474a41c38dbe1d4490b4185810e037436f86a70d4a1d3c97b402d805a1a840438185253e10b43f982c30cf61be453d9405154a070c2758aa083870c6c4f189a71a9e2a746d886db10b241e435f86c30f1642743c0841903860a241dd46f98df200b40c2929f0cf60b0c3f484e58caa160c6d88cd5212633bc86c86bf0d86151c27247e9945e2b0c4df8a8706361dde2c188370daa424c5d38cee8df300b43508087030a4a7c161867b1346284c4ef8a8b15222a5c53c86f90c6318c454946f9810e4a7c54b8185085a1fcc33d84eb91460c1413a8827105a1e2c2b784ea8c630c6c6d8907921921be425c8d1f023210642f18c3506f1061694f8631159a021c54a8655005a2a1418d86a1010e2a5455185830d4e1a948d6941f030a2ae2318d20b010e4a7c350802d0d4e1a943f4863114f62a84a028aa51a9e2a740c293628c631fa42c186df2416021c94f87f3005a0b0c33d8bdd212633bc86c84b323b24f9c9bd823505c21e043c4878b0a2e18c475c88fb133233bc08485831592298458f8119149625943bb8a7492cb160c86c95471f7a42747eb86c719ce1cba47dcbdd15062a1ca49940114a2216c35f811922fe333c84e47e9a416021c94f802d0cf62a4c54b8a791b6241e4043802d14f21a8454589df1426268c36f87f3058619ec18d86f9096647649f3937b046a0b8452987810f120e143c585170c6232a41ba915d1d720424533877781e2515a37cc5e71e160464506909d209d170e45b89748b7f1ea4a20900a89d7216c36383d91f2113960e2812f0e5d122e25b8119022e551448a8791042a1bc20c2c6d90e8a51dc9bd84c3263503463a985be810f021c3ed80d10316061433392711c5a228c24542ff8dbe022a0c2c18505fe0344043818b1ed21f6c2cc8aef0c6e4d7c93a925f014e1394a988e5311464ae45d288952a12105421594110636442a272c59915de03440c282ff010e1f6c9af95251676))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xe7402482ff0602098427742ff8ea60a1412482ff085e079c7124dc5955a41d455047f5955241d454e42ffa5a20bfa277c7f51a8e047404692d724250e5e30183971e8213bc215933317d913be1cb839d02921824301814d00923b2c7a08f7b113a3da41b0802d09de1174138888915b204543f488fb26464dac58e8027143e2aa454e8ab7111719f42454889952e2a94558856d8c8219f46e244ef805a3dec44e867106c208944458889085a10bc2238d4726663b0c0df84ef09c201c4284856c9ef7118421795ad02553da64518ba49e830e5c01686030c12042479ec3d9081235166a28aa520ea2ac26a2cad910b90e5e024839d02923b2c301860902123cf41cb836107b210246a24ecb8ebe54ba6a2c7bd22c2018a1cbc39d0212052430486031e7a3d0410682291a8a3c6495c8c6b064e04ac0f28d4d04e20e5c7654f4190764c64635820d04523c6279ec14d02920e74024830d0eca28d476192b9080e35142be8d01007a384c716928510513516114820d0c0618240a481091a8a00f47a0849d1e7a3c627a0cd45007a180c0a4839d00921024635883d025607946a68271072e4c8279ec0490eca15f41cb84f69a8b08a410686030c120524084839d00920c9c6358f190eca15f41cb8d449e3339943de85830bc6018c7ee9343255a2b126a2c22909ee123c646849d0a7a14ec01e8327019e31ac6a2830d10520a14174824e9a8b39943de8cdd1a8a3bb656c864115613b2e3019333044a08a43068149029a18241ce8049257201c47508ec3037e0c340c28ecb09ee12c400d812b012a07943fc8461115a2f8443192c29d97180c2bf8095195604aa761cb831d43025c0498301050a020c22e4e97873a012473784fb09f207ec29a8e7da5724c3c0384397872e39de08f84c100790e5e1ce8049072e0a14724c24f012e024c7244397896604241868301072e0c9c1928041090a12fc3fc8ef6872f0c341ce8c6b072e399481a87bd2282113c6504e6597e22a9a724c4d3003604aa70acad117d22b2a709c11d1bf307e456d4ded871a0c647f94dcf8db21d143854dc599ba45c435f848f22bd367e106921b0d961bca57cc0b3034a2be26bbc3951e19357e2c28ab29a931024453886c87470e8c00a4d31873e005406e4d2d8ece0e64a864d19906a0c7c18e85e50d422452654c8a71c2a45dc06e4c97931a16e2486c2471212243445980850b1a1a1425a85e098b3279c50d94d314f930d636d91450e2608ac7d3853100e130ae332868114f92f4e91a92e4974f05142fb4b999ff21a845534b49838e3faa57ac23516e92bbe36c874728ed2ba636d912a93531e9c7658826930308ac386481f80324e1a37cc17520c111963a3912a887b28ec6938a6486af089c5a742bf8f260d5a06fc583070249f48188f3709721a84656408783f21192016c087005a037c6e780dc84ef35dc53c40df8df200b406f8277057e4a7c40f925f087a2e6498a85171301207e2cf8087012a3f6c3f8851517ae2bbc6cf817f1b0e19e466c9102887b1be413b925f103e10f4259827701be56643e1902a903f09dc15f8a85010e2a5494f8acd0caa037c2cf86db09824c6ca0e443d84ee037c0168e2509a24fa215fc2770df200b415f8bd32b3d0afe13b86f9005a0afa13bc02d04ee037c21e9143253e167c043881f17ae2bbc36d8d9f02fe26a240fc02d01be09dc21e9143111e228c732929f0b3e021c28a8aef1b0e4eac88147e9952e2a4c6a78a8e887b4a7c13b809501be167c016843d085625ac8e9443d84ee00b42b48c9684ef00b406f86f90b3e044494f948304ee2bd21a6c48f0b7909de06f802d0df2167c088929f010e520c1a68277085e35b473287c30fd210f436d86e50966130498d8b49174e18fc40f8c2b0e421c9c41886d30daa00dc2da85b7004e2ba47ac80db162a28e2615cac31aca29ba5d3c4c1244601025a4d49314762a045328c9310621c8221ec6db0b3e00b404389a314262a5c53c8a91152628f41c390c918c210f457ad31517322ea428b803c887b277c4d184b309824c6c3908a670da60f7c8838b0084ef037c043859f253e00b465886f90222520c1a6842f1ada1fa49b38e650f864dac21e827709664c548d7481fa8d22b2213bd36b0e423f2c393827710621b3436986d5006e2adc4d78a1f26aa290c353951d0b6d1fa62cf847a89e3361c9d592e488f704848ab427794fe305c5404115950629fc54394931a9d044600b94f681bf021c08880df022a1fac36f82770a2a39e43c48203098e1cfa13bc111005a021c06f81150dbe1be427842759fd216d206fc275005a1be408887f11fb610544478087253e09dc00184471146037c5459405154a29ec54f8aa1063650448148d4f14aa29a457a8a9c81bf044413a87f11fb6145406f86db1cf20ea6872878881bf021c088929f04ea00b413b87f11fb6223c22184471146037c28a936b0752160c2ee865510b22c746b28dd714da1b2c0a743a9810e29e45478a9306361b346a788370c7e160457740df805a000c37c87f11fb6105428a8543010e184454b8ac3150e0c6ca088a6101be2aec36d8e790f1247a4101827e81bf160c5618ac90d422a1c18d89fb137e28bc79b86310fd222fc56f894d08f640d41bc84b70e3e037a13bc02d02224a7c13a85150fe2025436f8afd179e39e43c48cd90406) (ReplayFast.packedGroup 6 0xe7407d81fb15b5177e1ce80491d960124049811d0c06182430685798af213742bc82ef061a122401687bd1cca160c66585b9091e16dc27b90b70caa15bca5e880a89bb0e740248b828907047430186090c1a0e74024848301e2005c7658e7d060213742bcc4d30911137600b814d050a020c51682e109ba15f4414853d09ed1376244818512d633643c2448380920e7408e860d0906137401684d30902141c5148bab22d9141e01e8049073a05741808ea106aa28d226ec11d0c0618242444481873a0124184848100e1120e024839d023a180c30481571d9639f424184898912392479644838c060534304860d009200b4269848122da0614a55937b093a18d429b84f689030e74024830d0afa28c427b849d007d047601e839d0092058c3818ea301ae03fc07881ed023a1204283857909061abc26e802d024a134c2ef46af8906141c01e8ea303f201241ce816301fe1d4c5778f9100322bda26ec4dd0bbf491c27c8be30a6a0c240384483807a01241ce816301e2120475185070af204740f680ff01ae1c0c02084c3090e12142ef84dd007a3a8c024839d02c603c438180ff023a120428385790082130c24384850bbe07b406b9247287a54bc11280710afa120a2efc02d024a134c31a8cc7248d15e62fb84c11401141e240803d259e2f84240811d00920e7401e816301e203fc06b87030d5e00b409284d30bbe25fc18380710af2141c27e848f0a7612ac31a8c5f0f7925fe5f0803d00920e740b180ff005a049426980f10e060a1451a803f045208949c184bf12fe4c840384be18e0601243a984c709f615e403887f5844a0c1c51a46af823a00f475181ed00920e740b180f101fe035c26e85df2a5e120a2efc39d00920c342bd828509f612fc01f44dd8ebe1d94241c4dd091239245458a8d0bbe45c2240c11d007a3a8c0f68049073a058c07f80d70cf6120478a85670aba1d7c3b287530ece134c27a848f09061aa4244ce490d862b6454b44838f7a16e42c28ab315622aac55491171559120601e8ea303f201241ce816301e2053468b803d1d4607e40a68483023a01241ce803d02c603c407f89c1090200fc4c28b750caa12243af876527dd1226a978af6890705342d085f485ff130425f814d8d5e00b435a411d823a00f4024839d02c603c45848489090e3c3c024839d007a058c0788b091d4607e425f801906021224242827d05d20b843c4411d80920e7401e816301e203fc3818b090812047403882252a424cf441d8307146a1d4c127812b85d20b848f2411d893a13e427a87650af2554429b8872819721b429f8672807b0bfc0958121023e04740a6876709a6032c381818d00921fd45f08ca105ce5484038803d093a14342608483091932866a38435098a0fcc19283d5052a01c401e849d1d3d2f8608f8be08feb10b46a384c50fea2f862d0803c8feb1aa42f84703873a03ec2a0c1fb1cdd120e09585a10982048408e814d0ece134c0658049090620b427a855d1a8e10b435942ff8256047c065804905fe00f426085a109ea150429686e309191506065839d0a8239bc0fd8e7c8a830e7407d814302910bfe095811f073a0bfc0a181fb1cfa127401e42ff81960e7473780fb02921274a39412b81960bfc65080ff24da07e42e89531025614ec65542ff823a05343b384d30eca1d7c0658109073a012417f8e61025607b40a1832718d6137676187f51b8a13741cb8aa489bb40d483a84b315622b6489a8e4b0d91134e016806885ff05343b393330eca04740658109073a012404a809303ca07e40f38e6f01ae03ec77684d909ba134c24282ff0a821c0c16f8be10ce11c0e31f80031a8a16da2a0ca8b04d2000c74b42ff83ca05240f38093012a4ccc084948b0a822bc417f8aed1c921c0a776c1e50292035c0849473093a13d429b85390a5a522c776840910e53bb67248ec395163a5e83a8a8c9c93351477685b69a8b16142c18a9a872f2b646a742ff915a11841ec8d44829b032c1ce82ff03f239bc07d8121023a012404a924703be0794a39814d287a13e41a7822506aa432c24280710a720f4490d42ff823a032c084839d00920bfc7378e971d9607ec1cb8d47098a3c542b4855b025613f41938c6b287a093c1068225050a01c4186845b088a12a444a8f18872f032c74b811d073a012418082851cee392217fc11d01960e7402480f101f6050ca39814d09f21304095414da8e6127495c8071060e3b0a08ec0cb073a01243a98f91023a351c2638e9709f613e407f80f128e6157c250897f181604aa08ec753073a0124065811d03ca07e40468e6f098603ec27d84f90a6a052695c8f3300e1032e02486090c060e5c3a980cb012a3d041ec84091ef64ae2065c049073a0e5c3a98f9105fe05240a686030c1218346a384c701964ae47ca836104c21cec41d93dc9f2b4ae43a98f911a8e131c277812b00360c9c63584b108ce13dc2bd88ac81970e5c3a9804901963cf27c8c24906020a127bdc109023a023496b84c3264216946a24f4182920e5c3a9839d009205341b08ea11a8e04740f2808d25ae117426182610e753cf626380cf8af213da065c149072e13bc1ce86030c12127429d803d064e033c0658c6b06b632341ec81090c763512277c4ef27f10bfe3018609029204241ce802d05fe3cf41b044ef8956364a17fc3970ea6)) (q (ReplayFast.packedGroup 6 0x1b7c01e80c700920e747c880cf145207940fc815d01ae07840f4842f082a020c0ad803f0376130c76d818509ee1f0c31c848f1e3a220c54c8ff90b71056e08380c924c1033e1428283060e08ca063c6d9018e10bc97b40c7aa9a01241ce8f91018e49d4214815a818f55340248149018e0e747c8826309ee123c2558071007e0a1421c815b16fe10a41348b3b226a4b7a01fca29019e00fa131c39d00921ccc5a5828508520c1c0adc04902920e747c8843503f207940ae808d01de01c425591451b9d031e0418049073a3e4401e844708920a1451a8a2902d60794217860d0c12057445680c704661b6409580cf007e052626184a109ed04ae0388bd11c55031e0358227020e032489180c70e6213da041c049073a3e441869327146a28a40fc8083057a0ac415d826302d6151439984db2b1d021e78e887e8107012401e830d073a4c9c51a808303f201c411980cf007e130c25084f70256021c23381e503720572095c81b1b9d033e1ce80ef1c25020e036806f0afa08cc25587b719ca13da01ec39d009200f435780830ea63e440958071019e0c349938149145207e40ae80f10902130c01f41498afa3cf43f1853d1051033e08e86090d5e04ac038803d010601241ce87531f22033c19380f11c26005c2778adb098e3cf40c2853d02920a140ad83f304061e1402480830ea60e747c880cf01e2384c3f6801682b70e7406780f12b590526227835a819f0524357812b00e2020c1ce80490ea63e4408e860302b6364c79e80cf09860d520adc753095612740488354819f0524357812b00e2020c1ce80490ea63e4408e8603007a364c79e8355019e056c6fc4355811a272c1739275005a1f0c0c8cccd25e1056e08e81570d5e04ac038804901061d4c27b85390c12364c0c28149073a3e4430686e1019e1cec0ad835504c21174233842f1159056e095839d188e3e9a0a4c6af025601c4041839d00921d4c7c884890a0e03c458484c3093a13da095c0830ea61fd2041c6af023a180c304860d007a0e740248083087604ac27484e102b639f403881572a42533c0a4415b88120e740ad8c6b064e2c242ef85312b11056e204839d01e2055c584815b0602117417582e30dc647920adc0f11612055c2698409073a093c0ad85dd0d5a1414623835904fa064441d883d03d6111c7a545058bba02543fc806f04e211742148af10a1a4b0a0adc0f11612055c204839d003214142ef815b04e215e422e45df907620f4246457981ae10241ce8271069e119c44e843504d235149c5863f0b6d04ae04186af073a01240958307060201c428380f11612122424e8d0109ee121c2bc883e8bbb227421784608af30d3ca1e4507807a0e740248c6b15b60c9c0fc80cf161104ae04186af073a0124142850718d6137441d812a8a0f0e7402482850106102408e81571d42093a244c4090a6e14e4439448381e22c2221dc4090d5e0474304839d061a1d9463d8c1b269e482429b86728107047430686030d5e182401e839d0092120c01180d71d962b6c0f681f901060c9c2bc8489061a28c421d835a8913120c06b839d007a047430686090c061abc01180491d962b6c0f681f9010615e4244820d0a0e2b0c55d8a9711121b3401686f3269616cc361450780920e7424180d71d96047401e8adb03da18243018507005a1ef4732865510b24dac91386c30f1a4d0a283c049073a120c06b8ecb023a183401e86090c061abc0118adb03da07e40418579064e2b6428386c3031e19ec78e842b07e646f4449845b09b915e6193876509a6152456c85070d86063c33d8f1d08560fcc44b91bd0fe2005a041c03d073a120c06b8adb03da01247658023023a1824306860301061d9426981ab0a0e152654b8aa51562190462b450795b21b0c3648f1d0a923d142838a9b15562ab4344863117623162283c67d097f353c55042e7930a259c00e8ec71a9d020e01e839d0906035c56d81f90d5e39f40248ecb091208340418285061a0c04067898512d2259c048916916b5033e24e80cf0031020e01e839d0906035c56d81f90d5e39f4024803f093a0b9c04180cf897e033a173c03f023a183401e839d0906035c56d81f90912098421d82e70d5e39f402486090c06117c26e88ad05d23b94240857d1052121c242878b0a7e18d4512888885cf047430184dd012e0ba4173814d112d10ee24180d709120984106803d073a2b6c0fc86af1cfa0124765811d0c12180c1f9843b08a6137404b82e9029a235444a87bd1cca4dac2ee8c531c2a2af2244c03d073a2b6c1b0844f1469120e1ce80491d9600f4024839d090607b40ae80f1023a182430184890966141c2bc87bd1cca160c66585b7216e195435c8abb15a252f471480628af31abc3b284808a0f120c0f6811d0c0618240168579061a1d9428345798af2392454b457995b239245478a9104d22c7453c4489890604743048603091200b47248a8b22e22a32283c50709b912263018609073a15e411a8489061a28c2244c7bd1cca160c2db86b92125120e08e86030c120e7402484830966138426d8ecb09120c3451882350af2228c70084dc8af315e454f8c15153915e62bc8a8f182a2a422bcc5830b6e527460a949e8913122401687bd1cca160c2db90930caa4d2a241c6af0bbe120c04b811d0c061824306839d00923b2c2bc46af807a) (q (ReplayFast.packedGroup 6 0x134a2d4c15725e2005c00c91ff073a16a4273c15725e2312420a815725e20c4c273476382ae4bc400c8017007628a43e787cb014e4c9c40f44e786e20dcc00c801712ae00c443e8c0f10fe2fcc3e192df0cf63cec96380bb014e1c6c41b4441a3fe055c978907b0032005c02089570062351c220841510fa303c43f8bf30f864b7c33d868d0bee4b1c18983711e7617fc053871b13622702220c15725e241ec00c801712ae00c41898f0509ce2584943876315d6106c629833f01621102445c307056209f23b1c019002e25849438e1689cf006400b832b23fe0e7483d844512b2055c978819100760f3c4b682950a36143c27386db0dbe01a471144e78032005c5cb83131e0a34bc4ab8931006227049c4899910ba1e2c1f2877f20a21f0c739432b802e006483d844512b2055c978883b107a0c44500832b0ec606042738d2f115e3c14210888b02224b7c3438ccd09ca1f0c88a89c12b3a207a273c019002e2614273929c9403055c9788415115f20f400c8017181e21fc96f867b235d1d8e188883d002e006483d844512b2055c978803106561d8c59d8d2f1e0a222c088863725be18fc3438c0f1be21b0c210872e911747fc00c8017008200c46a3867b029a21ec43f8bbb05aa4e242e0476387a620f441d84e71cd221ca222c15725e2006400b80310c221a045d786b310f6105416a83131e0a35f44b0844523fe0e743b1898507f216a62d4911500391d8e34086451a5e17066f8872f0d85111600c80170082351c7d78d8513824b7c2fd85f682af28a400c80170082055c3b141ab8032005c189831b20f62ec44b04157945200b40c8925f0032005c020803b115e06ac2228ba1007a0e740fd888b20f6035c0ab810706260e041a0833f0b8208341ec8a0109f213d413e87652aa2116c43682e6974320f40168ea70032005c8ff81fd1b0a01b40d9928d27ba27047d7907a915f1c5c6a3802d1d4e006400b8041007622bc8ff8d8525be2dac4e08faf20f62c241c88b3b1d961bdc17383d91ed122be6a3802d1d4e006400b803b1d460e740ae86030c12035c96f89c10c823352222ca29005a3a9c128819124be006400b8957007624c401881ed17aa47fc01e839d20f60c4c1c0888b01ae055c1a0833f1de2083415492df029a09f48b8907516de111422d84b7022e2cdc44a88af1981222e00c8017007a41ec1898d470322497c4ab893100622e844b393751116335c4e0876525be037c318801c97ab00b47538019002e01046a38d8525be474c5b5867b24d627025d0cd47005a3a9c00c801700821d7c44591ff03fa361403692df27f241ec5b58faf1381222e38b8d47005a3a9c00c801712ae24c4018803d09ba4dd466b830d13824b7c00e86411115280600c801707b228049438985113a2f444364a01907a37e239cc74d0e71210e00c8017007628a4142828106f60e441ce820d20f63f648ff4763a3b2029a0c8c1910ec62f54053476394024b7c0c8802d1d4e19f43b18019002e010401d884317c6183430391ff19d62702421ca0125be06440168ea70b16053400c80170eb6259c3668ba11086057c7ae89609743006400b875b12ce1b345d081910ec635bc4c288991bb63d4470d8c7e9bb7010401d915b09ea1ebc6ce4d6f8032005c4b3801d008200ec8b488051c9635ba5d0c191140205346ed4191802e00643b1801d25e22e8405387c503212e863a79418832328040c892de9403180400c80171de2167c7538e0113822804320858111423d5c5b191ff192641ea500c019002e3bc42cf80411a8e1acc2fb47638ec637d496f47638ec600b47538019002e4a9c4da89c123fe19f467547638ec228a400c801700761d8c5008b7920f51d8e3b18ba09403381c70984031d4e006400b89c1136a1acc8ff8641192a4b7c3008a009c27181c2444e07865a5092700c5fd0b2e3bc26fcc42b07a137263a2873c8c2f1afc361923115be15d44788947032e140430b4d4580d60a548f24d3391523a3a68bcaed07e606340d5806d035a311428c91c729d61e843bf4d01802e00644ab8931006227049c4887f189210846d8899910ba37c499b4cf58ba214ec6f04ce5953219545684cd986362a1a665c5ef03ce51da663d57b28ee079c2fa4cab81ca16da4d6c6d9135a3286893873a98bf10243d98e0698b314ec1af94030b9219ca5fbc0d701fe16dc54c4be18b36129c2e9921f0e252eae4958cf486ab286c0168a328167161437b88590b6a0ab40d28529193622f402e88e5127625bc05980eb06620d5441b40b3801a02cc6e44b83801a02c495e90f90a9e14025bec06b0ced2d2e36f8da0963b36145214af795a21a045584aef9fa61dfa56cc6150c3241fc39849cb9e062b424bfcff9005a22264448d45151525ae78d93ff06ed25a67698a9a916333cc56848899a8a38d23fac74916f11cc642c885d0a3e066c94047038bfa2ff2357c8a716f9136e94884db07a115e65418a7f18322a0229cc63f2441141e9db80708a0b27b469994f289df1e3c93444e1846a213226dc329003d12264558bf68903191ca9b4447900a1c842b9843b88d612ea21ccb5b100e07fc1518253276510d656c8ab10c822a5a1aad1810f350a0e53d8a65116228ea131c2032575056e0f3814c818f55349d7403f80920e747c880c70c12180c01f40c789f605ac26192e0807f) (ReplayFast.packedGroup 6 0x111643e887f0f8619ec963868725bd0b9e00c801703560b9c575896085cf00ec05386df035621f443d84150cf62cfc173436d86820cf40d282ad03950cae00b80190076029c36f8eb88357006400b803b014e1b7c51480411d310466ad185b480770464978803b065621ea01dc019002e00ec4c281ab12c20fe408c92f112ae00c43e2881f115231ec3dc8b7f1d4e27047e28966865719ec08c92f10032005c6cb868706550b9e6cb8ea68357055c00b801900762614584907b023201ec978403b8356006400b803b1382064492f81572a120464978893100620b9c43f8385047e50441bb8069106628241b6846b22650b9e08c92f105ce21ec3e88019002e00ec4e0895712621114677836b0eed11160c8925f02324bc40ab950905ce308400c8017047e0e140d58b710076270422287250b52161c25d45a982ae542400c8017138208fc3928931006220dc504846b271216d2222c9c1126200c441888330daa1b4c1ba88b7015e4e242db42e78356006400b803b1382064492f81572a1204649788931006221e47fa8385047e01a468488330da60dd445b80af199106ae0d5811925e2055ca848019002e255c018823f0842108c1e28d8c835704649788019002e255c018887d10fe2fcc3e8868d1b1900ee0c8925f02ae542408c92f10032005c4ab893100620e1411f83c5007620cc189831b063e0c74684907b12c21f44a5c91ff035622dc6c68423021e0dda0d5c019002e00ec0ab9509047e20cc39280411a8e12dc222403b8322497c0ab950902324bc411f83c5070a00ec00c801712ae24c4018883728223c1436a86d3084206ac6c682e7116d0f1661087cf0aa61c9a173d2df02ae54240c8925f0032005c11f838506ea01046a3810b177647fa0d5cf05284240146c64069906a20c46848879282100ee41881572a1204649788019002e255c49881ab25be40142c7858d00761a6c2ec949a807704649788c490032005c38b8119032206ac96f858b12b201a492f92f11262255c0ab9509106240142c7858d10f61f442c080311b1a232445b803b0c1247fc1c794488077010401d84f92afe123c4b38211171906ae00c80170082351c5b541198032005c0168ea7023206ac2c289c12b260b9c66185a88357006400b819124be04644b386cd078a2cec41b887702ae5424498803103562e345f486cd070a08fc684831f063a470460a855508d6170c3ea41ab8032005c08c89670d9a00b475383c5167620dc0ab95091ed6255c4988031041a084430b89c10032005c18d8961062641ec188802d03560fcc94446178c961ac4a6f85b5092a1bb457c885e878b006400b811912ce064492f81572a120f1483d838b06260874689833d0f160f6475d43c58032005c58441198032005c1e289851612006400b8119138200b4753858502ae19042da848f078a26143d486db089e1c4c28c854f80de08b2227c7a90db642121e2c19124be055ca848019002e04644e0802d1d4e16144ab89310062192c35886f710b216d40d282ad0a522c141e28961070a08fc78d83ab265e4af42a78618878b006400b8119138200b475386f70d6206943258859055a24c44ab85850b6a14a464d88ef119624dc37283a71dae11b424d4119805a3a9c43b81572a12064492f8019002e255c49880312b262cec2d483a7078a228c00e8ec7089e45c483a858b16de110408c867d096e1f2430b45a98032005c4b0819124be00b475381572a1201044ab89310062351c22284e7870a08fc78d841708320c6c5b794291d690f160c8925f005a3a9c0ab95090032005c4ab893100620e1411f83c5003a113c2c584410f861f24448841528220ddc419831d063e406c1b6444f8032005c0208d47088b2dac96f4441847e0e14391883306ea0dc40e886d30e4e3fd40898117122a2c0486a90b2878b1b6c01681570032005c3d087db13b21e048688713045a10ac68b42818b161a447938d830bc1055e00c801702ae4bc4140867b0d0e1a04195d2df089e2562140c019002e0a041e289611cd6259c1968fcf07e60cac0c8815725e22c2459d839110fe340420a8f0d03fa118462288ac878b064492f815725e2005c00c828116122cec19591ff070e31241c88957007624c40188a2906362bac20d8d7d18a61f0c6828763175e19ec96f8d1f12b24b1c8648069173e207a195c03d0503064492f907b070241ec0ab92f10032005c2228959065611044b0828107ea0fe494b83d91676349c42d89c10f1649c42cc850f256618ec33d83c510f61f0c3c242818032005c83d844506562564140815725e221ec0ab92f10cf61a1c96f844f8b3e0442140c19102ae4bc41898d050032005c222844112c225646b3804112ae00ec49880311452113c20a84e7103e0c3439c8c7b014e01a459d87cf0502210c6978d1f041a270419e83e51936146c16b896d202e20ec3d08c1e89cf055c9788019002e4452227cb2325be167c43f867b022111061898d670032005c4ab803115d60edc20d8d7d194a314c78d87c31a0a2fcc33d92df15be4b1c4788911014e41a4121829f8776385c14f828c865741ec1898017003200ec6a38a2923fe0cac1ce83d9067a0cfc10680d704fa113c0ae432b8032005c2208985065647fc1ce907b088a25640c8815725e200ec51484e70b522bac4b083cf11162c4446d80cf0ea6)))) (q (q (ReplayFast.packedGroup 6 0x385641e8443072a11341d082cf07a10d4641c83fd06a2173c29d85d09c13182c8bc4e078c5253cc938922099530e845c946af8c822aca201c4030d5e2a62201c39f0b56381c2018ca89c0f16ac5d98e0114ee2acc32088a71d26556a700c767073245d221cd3a10f2210e26fcc7c523e92c6e58d918897931aac00948819d1219c4134839f07f2362c453853f258a10ac4408bc917663a4c54d8ceb148122067448671114e362c29f83f9258a10ac1cf888117932ecc78e4881910204b4744863f0ce2038c4538d8b0a7e0fe4962841508560e7c43f8a771766556a440ce890ce2229c5e48d8b0a7e0fe4962841508560e7c33981b708ce0c346fc8e01148e29343e28681110138067448671114e3a4a6fccaab175e2b126edd297114e3fea15ac3d1056a06c40384d9b81ee0232602c3131809360e34694d296531ca4594808c9adf55945614ba38b4a2e8a6b0c7d1083a21f26a3c6d31f3500ee217842d007516762ce859b011934ae2fa8ccb0be1345e704801299af1b643a28b3e97870af41174b3faaf651da59dc83d23e1189e36f87eb0c4e4762082c03d0ea22f0c08281c38dbe14cc7e98b3e820b00f466b86df003e070c29e8105107a0c9cad0808c820b1eac037806d0dbe475408280c91b35070e01e8cd7038606cc00f83911676345c1ac9121057a1f0268bc327011a041403587c10942364a5e1c751177a22840e186df0366007c201954b1b3620fc0468bc30a2e3cac29f92db1675335e0d9878b0ea22ef41f983d90722213c450860119ad340655e86811551335e42d93fc999348144d74cc18bbe0d62642c429079d313e3f68bd58fde004a2eec73504ce1cfa171d0e505c6141e2148012890721ec568427180da01ac20380fb265a1f020d9c03d0365098641d86e1090631aa0d9c409072206cc5ea801f04c206cc2048391189e0d841ad8325184a023429f94a11cfa06dc2338461060209c420a8bc30bba3c742834c4f8366007c96d8c2484c3313c3a981b30812007c1c88c250a7e4b6c1b0835b1cfa20ec97c81b70e7609842334c4f836610241c88bd5864e31ac1ac80f5057a01c429f8c2483671d4c0d941e183c221fa243c5a70b4a02320f0c41b273106ce0f088630dbe2bc424380f5036620fc2d08c8483672bc44318487036603d436f92171152227420483910f1620f41928c8525f22f0c39a87c3145211741778bd5100e4eb25eac807159528a60f48d2a890f1b7c90b8af108120e441b0835b064a0c9c64292f917861cec0fb826114510786431889d0812007c1c886df15e2485c243836106b60c941938c85178607dc0df81e102f6117478e82611d1a513a243c01f0dbe485c578889d10c60e440d680f50366121c41e8325069e321409394e10d5a3c74a278bc319f207aa5e1c6df002655f48a8448795e206cc07a86df003e2274204839106b220fcaa58c851e3a121c39d826108ba2eb620a850790fe513a047c8a71779007e00f80910a7a14fc04780f90b3a174a047c507011b02340474507803e1b846b0409187223c3495c8506803f1d4c00f408f8122023c0094ba18d2235f25cfc85924ee2a9200fc01f107a03e436f93cf093e130cad08b3f8eda1cd200fc6df0ea62cfc90b801f24a62cea59fc59d0b364f3a59dc391243a4fe49ee87c10fb2481a00fc391243a383c635883d064e007c584c49f0ba528a60df81e108b9280642c8ad093b3339442c48af8e9a1f6436f87350966222c11a8acf115e020c80f8a4d154e0e1c0898bc30bc927063ec86df0f4a20a4296877e930b05ec31d4967835236e24b0ca950c962aba4acc7e50fc6004a4abc4c927ce4c12498cd51149d248e5eb85150d3e167c31a81b10fda1b7c57e89e121822bc49d548c98dbe1f8c4518d571986158c94992af169922be2638ef491171b7c87f485f805a2a6a157c2af061d210e18d8a7a8bb735f42ed83b6903f2eb41db4763a4e254c239cc217001646c419e81a51ec91a66459900d08d616e2313c2030f110ea601683a90f021dfc872806f1fa50ea601687ab0f5a3f4c1d446178d561aa401d45d9a4e2189a2e1c035006e21322d4c87b05aa21fa291c75100f513ae1c9840908c111163ae903a86571d7c60f42e78db61ea4435870b0a76313a0d5c3951725055e29e85ca81c7229c07141118b96173c29e867481c70ffc4378031064a388403581bb23a9029e19283ff253248ea044c5fd09921d3c63980419e2a2f8a018c3ff16fd007644c83951a92102437e801d1132038a00ec01d08c2224c0db8efe803b10bc21691dd08ce0ae418740199142540460492110321005e207886c8027004c9788019002e010401d84eb014d004e0ab82e7167600ec0538019002e255c49880310dbe06ac43e887b0cf6075404484210fb200746fb832b25be0444009928d15be270484582bf16090cae0d58ccc82af00ec053844505ce2cec19587c310f619ec00b907b0032105421184210b520fcc7e783a70076029c0ab950912ae24c401887d915da0f3c00e82952142148c5c8801315be248c2e183e9160a1e4c42d45c38032005c0ca818d2566167c4e094e325bd004e00c80170d321a5400992de8a470b9c59d832b0f86055ca84803b014e006400b85a90fb2007485083a712ae24c44b391691a9e216c40281a90a463afa2d4c019002e258420d803b014e) (ReplayFast.packedGroup 6 0x6043d68dc4902b20543d487a10b4e45140c087ad15922b344ba8a971b8b1664938863b0a2e2d7e1948b9092eb27ec0168ad114ea26fc33d819512ea0e046f78b5f0c7e194c51789bf074e06546e282a90395371653a8381062646ec1a080d71f3d2d7e18986c30d7e2d242b9909d0552301439749758cf627ec0168ad1032a0c4c1c08b5f14960cfc6f780d71f3e18fc36186bf169215cc39745a7a28a06045d183290f5a1ea45948975011a487c0dd85a723ad20568a281810f5a20543ba8dc50c7a2e8c2d3808c9b8b45140c087ab07fa0c946dd8e3300264e0c5c848158db62054811497596524e0c28a863d0362062403887830119254e2c18be491ff0e4cab3408b80261fb404540a78376383c33280f90562029a47cc3f9014a1ce443647d18812309443681bb15e116b641888590b5a1bba39cc53f08c2117c0db82b900e1189e2eb867d0e724d0a2bbc6df13c2189a2a3c409036621b225ac6fd0a7e21b2015c5d70c124d84549812d0d4200ac0168aad0cfa19046e5917119aa1b0c8c285470aee067c0fa88ff12a500ae3048a931b8a045c2eb93610d4240bc084904f025a289c4f989b715964d0c6be909315061f4483d8a710626551c85086410ca62ab4015839d009242a48568e0d096a07b40fa815d11ee23e406b8975126a16e48d8849aa15b289c4f9872f256142a62108d05110500ae31f8a7115060fe42eb93611526289c4f989b714ba00ac06b8f9f253900ae1a085b9214600aa850d09319ba1b0c35f90a303ea151c47b8e1f097941ee1fc8393064a31ac06b80fb20f616da3e8c5d726862b2c6be8a830c122a4c08e8ac72126371408b93610d4240bc0968a2713e626dc25c84b715c64284538803d22222974106844104b61f4486b50a18bae4d0c5658a2713e626dc189954725d6108468f872f129e3ca492c50858d8641ee31f929c9b8b175c7ee8dc5005a2b2a827c6090bae04b4827802d1c91413e3048ac90bae2a4c565934309c90b7616e92d2a05f047456383850702297401e8a7089cb16a4272501781fe1bf41c992a5243a383a7cfc1fb24513d5e0d081a90d8536d6084884c9abf03f433385ce8e7300b4556411d823a2ab484a80dd074227a455b839b14e22afc2cc860d0e72214618986cd06fa3e7a39ccd1114b904761d09095157e0474189873910a23d5c55b8db515411ce680b88a7159204740969095157e0c4c51389f3136e1b346888a5d06fa087419e83e507ce20dc7e08edd0e72357a08ec3a10c1a37745658a71023a425455f89e517262b243408d7d27e60c941f992030c2240bca7592ab07e63a3c642818ca05f4444a26502b8022219280dd01b08022c3c707886aa03721bc3378e20a0330e844fc5017a0be2ada7fdc07f01021f4a7fcc42b08c139265498aad1592191451389f3136e02cc724411f823e4b5a7f9c40708b93fae0f492f69fd3181c4294fdb8c0e00527ecc9590e7900561cf80148747182c1d14f659eca302a7e9d4fd14753f3e41d832683b7119c22f81db23b93b6e2678eda9f872a645598faf14993e8e59e908685670c2c1598fd49f374ea45264f4d8d523d327cbca4b19262a5a75cc7f10fe6004a2d1c5a30b4220e44438eb88d5f1abc54c4f9594fa29e451d8faf14c90c9e19392f91941112e3b0844a9ef7295c2c28a529ef32a9c2c58ab29cb7396c54c4d5f9f3a232a06ac0d5011910f621e8a7888971e8c2254c7595120c5453b48a59abe2a62225c8a510d621b45c088a51096112c63a4f6985d20b6c4134f658c021d3c26490810ad634aa7a5c8a1195d0ffe19283ff132a0f5406281ad014d3d16449842f00253d063ab956a9e63317c9018c1a856b14fc90f82b480631ea436d89bd0b7e00c2650cca10e693cb6208806b0f52236c4de8eed28053c8636195a50d7d35260258be28197032c4374b73914e10247a88d491c421ec45b94ec794d23cc4343802d14ed3b0e7618ec697c701045f185f10bee02549164c59872a45da61ac327011900c662c8872801300c43d48c2516fe00240de8c3481eb03d40464f198f7e2602787cfdf06b53c0e2b5814c978b229c5e24ef19c523682776c325064e3e9c23f808c9da71b6c3d08f789d97118423382dd061d2dce0dd839516e63b62763c6db0f522dfc43581bd00e20aec8564ec38f5e21ac75dcb410a76113a74fcdbb06530ca40464e9d8d9a22bc5624e998c0e55fa74bc6db17223e3419484a701191f763ee87df00253a4eaad8a7697f338a4ad4496781ce0e343c88e930b722fe441a89669d27039c1c691b10dda37b41a281a922c93a363e395051009398636686d1048d204645984931609203e3d08e2d0f461e2c3e187df0fba1f6440788110eda1f6c00981db1cc23a3455d8ac31d2629d45618abb03b6119c6898a611d2e0e7c5664e97882a2aec5618a751a2629841ce8a4b194e50bc08589fb145e06546d68f21091e2a5c2cb85fb1d9d3a4e3668ba51a122982747c32507a93a363ed87d90f461db43ef87dd002639840ed8811101e1e2c20a93d5158a119c1bd8e8d15120c6c7478ba51642298a747ca8922ba29da746c7df0fba141a739c671037d39863e1878b243e4dbc7304e69886a2162730c3d910b62b446cb8ab09c971e042b287869c6b1fb474e4e2b8f021e2429985189c53168c2d0808c9c4717842f2867d1da5)) (q (ReplayFast.packedGroup 6 0xc6407083409dcb20c441a8fc09023404437886ef042e204275bc6e128e53a7e851849a98b7173c62d80f29d1b22644484e738b3a20fa71bd4f52a8901f6662807c8873016c21c4ddbaa7a424a6b9c02d2179358e41994209abf1b347464af980462be25d5c02d175533c60168d62990719544304b37986a320a2bbc7eb0aed04163fa8104905b16844164ae59c525172400c5991abd1d8e6ed95288b4b16643b1448b8b4a2b920c4cd73065103e63f58cf0811b03e4046417d82fa02320c1c183011903be077808c81e703cc04640f181e20232083c18901190336066808c8193032404640c5818a0232056c0ad0119006e00d8106831b006c0c641938036064a093c01b024d111e52b864b14a50bee26281b58c0617da021c043036a4514138c5970bf612b476741b58f421ea448e80430bae2b2456180f7156228bc4fd9145032a1eac3c586e5152e161421a85b51d2606d420a82710f921f1c71b867b0d86568c0e3892d15be0c6c49a8d47093509c62c285b5145e27ec4df86e5100a201c2b982c704e21b0c0e3872f213a0bec1798a6084e3201c16388050ae61a0c22b8d8d126a2dc4a9f86d3088d06d63d487a115922a5c07b84350ce22ac42c289fb137e45140ca87ab0f1609c40f681b503f61b0c5258f970cf61a0c17d8a7514c2122c40382f31fad09c63d480f71562161456685b701ae1e8456489fb137e45140ca87ab0f1609c464982fb14ea298495c81bf02d2200440382f305e23f5c3418f2090031eac95c87a901ee2ac4245867b21f1122e3e18acd1c6e223c2218b33282109c6525860304e229d46538313021250447518a6084e309c495c83931666504453042fb992616dc53a80d727f1010e3d480f71d322a940218a4b166a2ac2021c7a9154a1e84564891d159a2b0c07b8ab1228a3a640fd82fb154a2b0c51789bf22e22dbc83a84b702122cdc02142fb945e27ec4df8a97086a122a021ca2f13f626fc07e8609095a0bec8d981610baa2984021837b0c7e110412e88010d7d1a4e34995429adf211c54d491d8f161e843d480f701a624747398d6e9d332ac433e8aa49adf10d41cf844510b23c746b74e9395ee35ba739c0d3073e3aaa48ec91d01a5377e1cf8278923b1d742ce8e9887fb29ac03d8a7c85bb047452340d38f5203dc48e87a10f16034c8048c811bbe1e841fe891d01a64ce471482dc9bbf2acc4238a9881a7034c640891d07fa0b726bbc64b19290b763ad87a90f161b6c74f8b911d6e0ca2069cc81082a24741fe80f70f561ea43d086db1c52417c41e875b1f1a128404680d3086a3a4ca5f82dc93cb1d6c4f2884908b211347394c818eb6181c2568e9920be165c025913e923b32043ad891c9903320443b83fd01ee1eb43d587a90f421e2c36d875b0c0225fc4509501061e35dc75e8ddf07b23b942478f8c9dcb10d42da885b152d3af64509501111e224c3f8842f0321377ea808fd50bd2004a6bbc8a11bbe3d2c94b8fd51e053206450851087fb0ff4450875b177920566408edf01190ff636d8815064a1eac1fe87a901ee1eb48a287a10f1635dc1ca835b0cea0f4420a84351b4238a499c8a00902b20541ca89e89b1f183452648158f5203dc3d0878b086a216481745d99d7a2a9216ecf1d290d049623382dd08c103de3d6802d0b4e03dc40a8d8f0bb204926c7c0f70db65314a3a808c97d710542304815902a03dc36d94c5011a2f9e2509366902b205436d80f7298a169c01687ad0f42023428b8d8f1b4a3b9c7728ef68bb31b6c2ec8b559902023240ad04f005a03dc2d387ad102a2fac3c58be710b200b407b85a70f5a45143d4863f19ca16642ec8ff102024b2c3848b550b9d2f9e07b85a7228a1e2c5f3899921aa29e2859c03d14752f9e07b87a90f4245148598387070a2f9c86b80f69b1f16946c750d78836437c6be8bf321ae43946c18035006e3be2872ca0321b700f450350d7932600f44cb50b38f161ea43d0885901ee451418d841b1afa2bac1db8bf31a0a00d485990d5895a3fc2859d0b71332268c5098d82a09f00b407b87a90f42169c3d68ad1150e511c8118ac31afa4d2c40ac59f1029408e56894bd10f9205636d83fb0a2e363c267933f28fa509a1fdc6db186a397a07bc7ad0b4e0fec2ec92710b32451404680f720810fee3d485a7209e0fec40a8acd150a29cc54a90b3149120563c587a9005a169c40a8e9fa0464da240ac7a9005a3a7c00a85a70f1618049fe881515123394860cd6514ed205642c8655280a1a1c40a50b381ce444a1fdd04f1d3e169c1fd907ba12a00b49cf43fba09e1ea483d83fb1a222b32856d217011541ee6888a72a09f1ea43c5904f14ea2664533504f805a1ea474f85a707f64da45438ad1288e0e0443e8f1b0f8608d498443fb8b4e1e2c1fd899914f13a7e3d487a10b4e1e2c74f502393324f2a74fce9f204600b4817cad1288e4022811c02d20462a2454087c5100a21ec35b8858a04700b48ae8a7714de275c4cd8a0b1f3f308c34590df1b053a7e5648a8322ba29c26e2c1091d452f9e1c28a5d070e09c4523417f82fe02324bac0f506b517662cc8517094e176240aca990d6b396c43f45a78b4e25d474445a7902a169c8a2878b10b606041ec802d0f1637140f48d5d12ee1ad4009859f17ce3a7a6e2c3d90f160f4c1e88775107a357431d4975a28a) (q (ReplayFast.packedGroup 6 0xe2455e8ad11cce0a0c59b8d198b3a1b7c3a78ca1107e130c1944b379d12479a1b1cabd06c61d3c62c839516f22b444fc8acb13b31e344ec47c9a27a30d21b1c7c906c50e6e29b84f486c72af41b18601035637d45658395158a0e6c74e859f0d9a1c9493784b30f8617d47038b368f932b1411f8a628737479c5684363958a298c11f8abd158a1b346aa89b516e62b2c392926f0f921b3456889b515961e341cd8aa71466270c88983631a310e6e4cc883715320e6c7bc5113954e28cc4e18eb30d9a444c3508117122a0c7441b51138c62444a6aacabd14c62b143668a4d23c6181c5538e1303562b2c568878d23ce16646aa885b10b20a0c1ec863f1b420c946188b2b0dc603128f3ce591565478e1ca8a9912fe037435788371eba2ccc1f98282a3bf4a8c56850138b36173c2e580fd15e2404a8eecbab287249c25edc0ff17b5475e6b28282a3ab1eac8a292b923a703d46184e9d9d3a03721a8c32506a241ee046835e8acb1e043c385650a3117ae5778734802b183442080dd1d1217ac00a907a93d3417c2a74279873209e22a7c9e9072a0e7c025854e9d1b34a47f58e8ca393159c69451c7811a0d6a45ac8b5154d47161ca903aa37b48340e241db9c1e487c15c81daa377044c8a64ff3a97a2b0a2bccee915d615e274ec6df1cbe557c1934cb18fb21e02282c02d10823a7437288af158a2b442d5865510ba0f642438cb10722121c5f0806f00d6361c2828e7d018a18da5f0c487007a0c341c8884103164b948dd8be110521f0c3ee872128aa12cc31e84f30a1e183c0388f3f01ea03525f0c4870ade15f42bd86c900e2004c0f6817f1fe603d45f051bba59a15f44ba807096572cac6dd86370c76158c0094b2b830e2caa764c3931d912f6e5ef822b17b617441ad84a718692f7e1ae8bdf06c146ce402880d05460b244a051af81da002ca9c454f895a1d6c30384fd09f2156c2a751a18a0218528cac3292b512f860f280d497bf20ec5f08c348b932f7c207ce0f081e17225efc59d17be2f4408084110ba61c2425390fc97bf46848ca8b6317bd46862ce85d3232b12bca7445c98cde383c5e8822b0b920d7c41d8c3522f3129c38945c99c1e08ac3378bd10b922d8c38951778c8a4f822b8c67f0c8615c435f516d9ffa180c0908cd70be145a68438e8905051cae39584cf1b79458e36f9436a2bf06e41e94b3b8ca2232a281c7c90a05032641f89fd1676032496a92389d870024761515b86fa0e0c51c51579482039c54645398dde21642478538a2a3192c0594bc9898a13ea169c72505a61c8205cc67d0c8a217415680b8838b1aa45e440b98b16178c7ab86c31fde20dc30c81c50172326c1d692fc9a2b194468a514781224f649ee51438d461a7c0095133a10e0a0a08fce290bea17c4090811f167d25664ac8828a2631a6c8f34caf861601c23f0c8a30fc232ba7c2d49503be0632140c58b050240e40068f84a257326c277821f0de930863798837042e3e72032cc210f9e019269bc3e51a6e216a893c74709a5448e0748381062647242de50b3842e1bca7cac38106263c127b2c3130702309e1f38c2710b926a644589a90405301e366883717d20cbc42d46178076185c4494bbd85062a141c08387280242cc5324ad98dd64682141cad90e9e0a0c8918bbc85073d9453c8f951476301c53d8283192a2992891cf95180e4ffc53d8f6514f222847ee8a88980f3e546038ad917c718042648be3002a012a603cc071eca18049ad82830c1a28ec53c8ad90e922de4a7851218b3a410a7b2d2a315b23f6c7098ad922423e547b2804b0e86181c25684f909fa131c2a75121a242384c541512194fe2a1c3c6828310b144563a787369f2b425456c4f65872a27e456c42839eca29e456c8f9515061fd488a85fd050544567ca8a83180f301c56c428395b21d24305828311153ffe3058d0c9ea7181c7a94f959f2a2a1c7e9c8a70c7e3d427cacf951eca29e43228a7d0b3229443fd8f6514f218fc56c860713f23ffc2e5839514fe36042478f7314c93e567b28a791fb62b62141c23505053d962d586411fa6524a6ffc74f0b3e3d926decc35107d320659088331a112b6688a8c8101ba2b641ca8f9495b332046de8ad90eb6037453e8a8120763aac5448df914f536f654189b51bea320453c8a3b01ba29f46ff8ceb14f5153e25695510afe153c38a4c819b7a320456c5115a0be2b626dec39f13d22b625b1c6dd01192b666de8ad90c0e2d8cac98a869b7b2b647098dbca22734641ba4fd3a16229f26deca8127e62a1c9518ad981ba29f46de8a891fa629e451d86410d0216144cf8a0f13b6521c2258a871b62324c56c4fd39b7a444c5404dbd81ba29f453f9115150e2d8c3068601150e29e472c8a830ec22de47e94b6391422d8c72084891b79445600c8ebd14f619ec88a8a3b19531834654511599d629e2889c3a1136a18349f98b93150d43968728a868e3b20cc38e8374a21f085c772911c9cff39fc2df510b8cca4d7287fc5570592347a87ecc3506bd43964cf85850c8216dc42e81a50b6a21642948a0f055a326c4a288ef0c2a11b42c286190c2a2e0c0b980810a0137fe340867d151237fc53d50d7960a232c56f8a092211435632f8caaa17b1974a778cdca09f0b5ca58502f9cb22a0a804c68d1f021b0a4afc68d12bd02ce05986b09f2f) (ReplayFast.packedGroup 6 0x383c531839106c2040494e4139819e29dc2048acb0de208343778a33138627fc54c849502720a7415482a3042a086c4068a630ae60e44623835915120c444d89331076504e63778a99092a29dc378820d10aa28cc4e189ff1936232c4678b05124e0fc409c88370b123eac4e4820114c646cc1c88573188e2a2499783b28273270c4ff8a08821b083451989ff01ae0d841c8839314c64bb452640cf95962b4409c878d11622b4456581390f1a2bcc55985990b562b3c51989c313fe033c196839b154e1af441888330da21b343678d4f10b618fc32d86592a62293449186f51c32123c499893b0ba623bc8c0805d01ae04341f080c10bc6073c0bb492385524ecc64d89c91c3e043490c85e48d7b2a9c3c68af3156616642d58a33138627fc99486ef091e530c5268d4f10b618fc32d86590552174c64d88cb1246035c49b838f0422126465e90a3237e324435b8d1f05e220321cdc59915a21e342fd839b0dde123c6d785ca873717ec2cc86cd1a9e2b1431f8b852186173c24f9472819f04e45688acb0f1a29dc43085ab1466270c1cd821d14c6033c35e8aa690c30f9c32d88608d7b270c519878d0b560e6c10f825122ba2a245798ab313fe1af4377892310c20ce419a89a10a423ea4ad1880d0d1243fc164930c9343083412885ab1466270c4ff88cb2366231449b80470932428c33d86890d764acc84e8141060e32d45268eed1469248e32c88cb236624dc35b94a48d7b085c10f878d1466270c4ff883110661b3c6a7885b0cb20cd435089f487371bc437a885910b61b3c32d865907ca2d1a067cad115961e3453b915d15122bcc5598acf019e2934697839b0dea123c6b9439b84a22b4453b8a3313860e3488f878d1a9e216c32c8339119646cc46286bd1341033e5688acb0f1a29dc5798ab3159e01241ce938d0736042442682350dca033c56286df124631cc3a98cca819f1b9438b84d3019d0e6e3c68a7714662e145628be927421b348a58dac82732b2c55e91e302721b6c3c58c1f23be319c56284ad0e260cac1cd85970bf6430c767867700de071c116439b93962acc56889c3154e3c747bc8db10c321e543c980b90da61b5481c89c6838f16742fd930b21861744767804b011a01c4260839a82732af456891e315961e543c9878b1466270c4ff8a9919ca04e40e38be70e8a477c5628ab3114a261435886830b6a06944658b05126e140c8ff4be795321b6c3c5870b091e12842da913707f622920e3cad1157a1e2c672867b15321b6c3ca87931466270c53b8d011bc635948458a4d1936232c82688ef128a24dc36491ef0ffa477c0c491ff0e1616d489b85bd0942160406b81072922035209ccacb159e478c54c8ce515a21e543c9878b1466270c4ff86bf0d861ff40f681c714ee2f9c52695491e42232c49b91ff0b6a16f441a812f027244228ffcabd091e54fc6e7847108d61c845624be7a3c62b446728abd0db61e2c456803d07262f9c247870b0e26477c09283d913092f9e54c91370b6a16f430188a501ae05845f39490838f2a643618a331386378c8458a0d1e92071c6534de381ce16dc8458de2a3e3109c9fa850f2a2947be54c8ad115662294358867f1dae16d42368500a09b22f40e4904ca3cf38cc0f551e395a2478c5798ab2a3c72af407b91e323be370a8f1ca01095a33928efc74509a5475636d91d381ee558a8b4c6dd01e144f625e8f7f0931444e3688321106d43063af82e697372e6c5864eed8ea62b1270ac8bd119623d445b846d1dad072e10e838b039636dc15291811ab1271e35f8573138e18524c2c9cb10ba2b420dec487037a06e44c2851701a935de0d081a50281355607985d09a0343045444b73844e01c40bf935695ef1f7c3c08293266903261ca84d7002a03243a780dd16e61ef421a89e51d262bdc55b8aad157e1614366814e95ef353c6118ab493cb34044f2868115ee445c55540c989ae023c1ca8b69109e183406480dd1f36222478e8b1f1cc9032626b87c90dbe0e54427860d01912efe6fc8ac2966f3c7443d49e58d022ab24d6c2dd15262ab46bb8aa089af135c8b489e509af1b6c3ad84d701a61c34385822b0956128477692b923a601c226bc75b072a1f245df89ad0986135c8ea8dce93cb3f0c36d8b370eb6421c1418d55228a3e344d684a109ae2d7c0be8849177e38544f24fc38eb6034c6aac6db1aa9381e36d8e9c9aab1c3438589dd095612842b24b378eb62cda1b1c6db20161ea490d870b23c212ac250809723d2159200ac3630eb6005459bc8a705cd00561b1875b166e1b6c6aa870d041a1c2c25084ab13d2298c5688e0714ee277400a8a4d07122d841418e890ac900564f4875b0db61c2c25084ab002a1592703c3630db61d6c6aa870b094230d47038e9d890e20fa703c363166e27a454c86db0eb635543858ce5091e22942da4d5586c62cdc4f4878b0f5203dc5128ad0966f0d8c59b8dc714ed2cde2258489136a37d4303806180c229321b1cd5523be0d8c53b8d550c0e12245658b37158a298c8bd8abc9aab2af41b18a77166e037445291fd15893526194883e966f1d3c59b8fe50992180445590951a912cde3a78abd166e26d46548e0913b32b2c4ec8ad0966f0d8c53b8a4d166e112c709806195a22a644bf8060966f0d8c53b8a4d166e4a8c8588fc2966f2b2c531836314ee))))) (q (q (q (ReplayFast.packedGroup 6 0x4bc212932f0ae61b220e9c807101a34142b987d681372a6456786e5019e18fc329865701361024439878b02721b2c41886cd0d9e2b140d9929d14c6480c1c281d3021a16cc37a41d38d5e2a642dc848f03a6167c9b38dbc83a72934553944f0d72462a04dca990cae194c5678acb1466270c4ff8a7703a607c404d8833271a2b6204dcacf15962a6453b8a33138627fc09c809b12ce29320f8d12b0b7220c48598faa83a729dc54c86570ca62b2c51989c313fe039c07085b3149a44ac8c0809b8272033c42a8acf01362b2a0d1ca9902722b3c56580cf10aa068c53b938d062646640738a4d0137026c54c8a770f1e28cc4e189ff271a0c4c0e9860304a60db4376821d224607c4531425394ee28cc4e189ff210e33140f8c39d009242446dc41d394ee2a644c48aa68137068c09c8acf0212074c5658139019e3d540d18a770f1e1e443c58acf1466270c4ff938d062607c45599075154e4a342fd8d23041a1bb410e821714c6026c7078867060e0b0414a8a89106e30842c88913119605b4108c3dd20c1026e43992d901ae026a0f8c6650b3222ec88583d909523a120e9ca7715961e4451989c313fe2a640e986f3042e2e6c32b84ef1f5616e4199883683a72a643768a77271a33fa0d1c0cf159604e43c787910f162b3c204886d10e618fc0d18a9903a607c410888a50b6a094c599883684a728cc4e189ff0726110c52680ab15da039406d8a8922264592108c0d7081221cc31f8109153228cc4e189ff04a62a9c5cc8cdd19de40d4108848f096629344f68393186a31aa129c40910e619a4588866b01ae042412986f3041a523c4ca9325228635d45d1425381ae28cc4e189ff091e4d9c61a835b27ba0dec1c98a6319e202b45268a8901ca0c6c8b281f3846e0dd20f8cacb0f161024439863f02122a643c88a33138627fc2de85b715f6123c4bf8589114a4d9c3348c3528e60d6c9ee837b0726298c1ba8a4d046e04ec0f9916483a72a643c5840910e618fc3c78791159e270c4ff81d30d7e1b0c40187fd03e204b4aa483871e42094c531839129422ccc4529109025e16da129c23b04ba095c09b919683e32a6451989c3149a0e4c01e8b3314c60e146848b49158a3d240cf85b70b023ff44bf41d38f161024439863f0dca19ec0e98a4d072600f40f8897f1e3a2fdc1b0835b29d62bfc61a41f18c0617dc25984c91dd1074e33d878b081221cc31f878f0f222b3c096838703e22acc24394a114c6094c5cc81d303aa467c1bb823f1589094e33d8a990f1e1e4456786e51466270c4ff8211154e467c5628ee90c62154c45f89630d3908461c38cd519ba1a1408980e5092a435a0f8c67b153228cc4e186110b0a19fc3418f1d0b6a16dc24a80e501b638dc56281c99c52467a0d1c0cf159604e43c5840910e62b3c37288bb0cda2acc0d185fb232629340e4867b0d0631cc92e8ac50122298c1c781f11f4217da0f8ca3313fe04240f7cd09047e0dd41bb831b125907268c98a4d0f16102445d8ab3159621cc31f8791159e28cc4e189ff0d8612040f884ef1e4223bc0e48109070e442418f831b02e620d430c41c9970a18c456241a3956618fc5538f1d1ef241d4361810903da55643048ec882732b2c37280cf0de21bbc106848f027206540d1856f0ae607240f78a770812094c52681f30d8619ec151827d1e3a1994108427d8bf609f2151c0cf0812094c52681f30d8619ec0ca86e5153203942db858112fe0a8ca0d837b072204ec91282c98212467a151c4b30982132461a835907223ba213ed25d06b20e4402584f509fa13243b4425387260d841ac80ff17ee30d44bf9367114907be247820d159e28cc4e189ff043a085c53181ef0b5612548188d530b6e2c544598aa7114a230c0238253149a012414e425383e60a8a0f7ca63065a06542478a3313fe2a64129861103de165c2fd90c30ba2383c33680d7060e09f452690f703e612041c68b850d0605045628047196a30a213ec27d009212cc8f641ef8c22016451989ff154e3c748b890a30d8644f424c81ef196a3e4a129cab30cca4bcc57386090cf654dc52641c9832a016424789c313fe18fc35b86470cae2acc54c8c6525e60844861860914ee34345538217214602b481541a3832a015c56586ef091e1bc451989ff101a201416481c90c7e068c32386570d8e2acc54c867b25e6084453b8fc7043a17fc17a8aa712321a2487f421188124a720e4c805101a0b2402b86f1041a28cc4e189ff0d921afc0f981ef192229340428adf123e0bd48c6821114ee10241c9836101fe2fdc8068a9882732b2c56786f10dde28cc4e189ff0272016c29384930a423ea4ad186c9101a32440e482c90e5e3634042891f05ea08441c78253116e0c7c0bbc10b06e904e65678acb0dde1bc410680cf1466270c4ff8139043a085c10f8a632366326c46588c5008e05dc54c898d1f562c0a151c38d02810a7630184f509fa13242694177938628cc4658937091e16ac24c846b053a035c0bb8a4d04fa182418392f31c1e2acc2e59171251909f61ce8049146a09f43a98235182a2b120bbc38d02ed0a766328ab322e22a9c94685fb0ba105de4e189ff027a050408481f10d7642748518cb5154e2e1456241398de2083437780cf14ee102409c817708d20856046932482ef16ac51989c3168e1024106829b0436) (ReplayFast.packedGroup 6 0x22963ac923e8faf158c8f087128e03160482246898c263e7410094588acb0f7c5ca802d07be217416e8f17070200b469789ab10aa0f7c42e84350d123b542d5915d0a561e2c28e831516c20cfc15588cf1196326c48b88e311de46bc36d910724ae12bc25394850ac91a260168689114600b4344906d22ba1f6c3c58891082a52ec14487810dbe1f5c5558c0900751ba63c282891a6a0eca344c3df22ba1e3438042dd85ba1a248ae86e90c5a4a9c84f878d20da2aa2438c2ab25ce12f23ebc7d7111d0b7637482dd20ed1f5e448841503d252ec0a682890ac61e12374c2dd07be00b400a86e91a622a640168d271b1d1ba6016868905ba2af4374946715951ba67f480148d130b7437487d710e200b406e860b149a0f7c48e86db2ac6083434448718fae00b416e86e91aca00543ae88550db233943058a4d06fe2d8410680f70e191f5e6b2906d0dd2210442a8d1b08691d5674a8ebd0e9355ec7f54701972a2ab2374c3df062a0b746ef80151bba0dec19f80d7005a215442e863f086a16742e74523865a456c83242dd85ba18b47f4807a85bb14741ef915d10ba14ac2919467223e0b744db8b950cb6233c45e891711ea385c20d837f29762d8488390570d7b01fc0ba45238a4618b44f48877156a52cc1d38eea8a4718b419686bd0836148c03d8e090e0655da35ec3df22ba1e2c3a186d90e1a083467686bd06fe0b7235ec62d07be1b648ae878b0e861c341068ced062a0d0c011885d0cb614ac2d5851d1bee432445e890f11ca1a761bf91ae8d130dfc676462da052153406e83a722ba1e2c316946715261b7c3ec88ab0e9226a43c0462d87be217431f915d0f1634bc32c89a301ba147418a8a8f0e861b64386820d19da0d0c1bd8dd511562a4c6fb892b117a239405685c586fe03b22a6c855086a3592290c6df196114768148a130a3a28ac2a6852116c2083459e8a07043a3b4c50f454d944e40a4509851d14560f7c8ae878b0f1a287c36d85c516c20834ab1854c8b8b0df41bf8a07196e280a290c521146601ec429860b06fe280a290c5cd167a280c1c48a068a3b0f7c18a851d0a4116fe3c6880c8a430f7c290854d972a286a290d02914260f7c308859906aa217431f85cf1e9e17ec3438a168a3b035c80744bd8dd243c2240c46f1fed0e8e328885c81672a64568864b1466270c4ff80cf0ff602ca1c7c4710c2a424c28e84790a9a0d5e24d8f7f09790d2658a85b52a8e4592199c39f0c0e38fa15dc49f1a1a1742109cedf0119041608383d4818700b40618ac5042604145688665162219ac19982bb01ba08ac113883b0dba2b3c53b8a63062650449c88415020e44b2109c02d09a60e3c00a41058db6041406182130692037493880f7044e558a1a4c02d054721540674213805a215400a80ce820b00b40618ac5020a18fc4ff87fb05462b3c1098a772ad249c454c8c8b173a558c3858a63041a123c11f825722c216d46678831106a4704391872528220dd42aa81d126750a8e016801505460372109c32d005a084c54c82a309024e42109c02d062621540618ac50dca18fc4e189ff0c220d542d59029162a2a248458c8b28164eec00981c1085245ac33d862322861afc361944f0f0e2a9c89b9185025a0a2425c909321463d647a48ae31432084c10542a3a4e2199c1ab40c38db200b415180c3074634b400a40c381860d221d1c02d0db218fc56880cf0e8255a49388c8b0e16119424791370737132465042a3805a0e6c53b8c7b0e820e8c52686d90c7e0a8c54c80e70a41153e59e80148a432b4457085bc85470e6c3a086d924e2199c5a7822705450e6e01683a3073619942a780ce873700b453b86d90c7e1484588866b01862f4420590b126da449c1cd4521805a2b440678e8923ad124e8b98012874700b41d180150926033c9c88b110cd62f442058cf089270e8c151c02d18f62b4400a82a30db218fc9c884811b0e08b46458fc8890349c4333936d07ea2d3c25382b1020e0ca41ea43a38db200b43a384810cca49c433383a3044e2d3c0674481805a425454c87470db21d5456880cf0106317482c8aa6871f1d74269433381862f4438a410581ee00b40828a7704f218fc36d9563044e2c449388ad1071e0ccc567438f805a3a246804279802a298c1c58ace820b0dec016810504f208a400a8a63070a2b3a13cd31906c2487cab14105805a0e3c567801504f2171406e86d9020a11921c7c1bb005a2104240822b04522c440388a630a7e14ec067838f054629348b4870a89030dec24083591076474a240c841243e558c36c84d3263a1c521fdc38514c50cce016832d2719030e29d848f0c7e00b43328a99018620ec38083f114ee0ccc9f843f1a2760d7c06b85bc866700b43328a99091e18fc2de80c3005a199454c80d701ce0ccc52640c381860aee58887bf005a558c3aa8f1905760e6e67893908667121c41d86dd2922180c06a86250be50a8e3a084d284fb0cc457d42539b0e3c020f8c1871649074e3a684d2834715cc33f86be81cb033c54c86df01ca16dc2c08831114a068c6d08e7f1579039636f8717019e2a640728abd10e2373c24785b512fe22941fd85bf0c5a2f4a072ca9901b603945678387159628cc4e189ff034620c441986d1230240442da919b22ca2304484892912e6074c38782f31cc2011c1ba83712656)) (q (ReplayFast.packedGroup 6 0x43454c8487034e107406b80c50c6e19ec25e87df105215bc67286be897b2a648a18aa719ca335220ec263018624ac1048a89157a1b34531800714ee4c9410686f3063646ac25e41a78db62602086c59900de298c4958a89257230d48a08a4d063608fc45a808d215d030e1318209034e043433392710cc6030c10aca89002a22bc36f87d9210e1e0457b94f3257247a410a40c3821a49c414d866301862af400a81a70c7e098c1048a89158a134c20e8a63097b005456789c313fe28cc18d823f2822216442e926f182a105c20c879707c61554656441d86160b7495c8391044a523ca964323986a0242086c0c3157a005456781a70ff618fc1318209151221544e189ff14662a6442c885d1a021e5c3cc83d907c62c1464d893f12a2361c9728c3518fe0434373849503160c8c889897f0b060a8c0f68403158a08e45318be1188a223418692e5186a52d48a342399fea08e460a85550975100e36f919c85472694361410d8b6a16f42c3810d1295069e0618abd0c7e069a131c20915120b7410482a31c5a101c131878b19e5098e07b8abd0f4e38b43c588551fe2040424786ef1b5a1bd43658ac5041a1f641af9325240e145c23e82630e7d0a8e00a82a287bf082454482dd800e29da104c01510aa08243c582dd107a0ca428b88590c7e18ec0c08e2d019d0b7610482dd10721b8c3b88773020e4e9c31d42dd84121e2c16e8297084e39141e742dd8412215400a82dd2a2a1e9406742dd890e08243c5885508524bc428a82dd0f120ef41e58b2b0c7e280216ec209002a215440780ce84130b7454c8855002a033c67283df157a082441d83110312469c8d6914312fd082616e885519ca005454c80cf10ba0f6424381f10fba0d0c3bf87850d961b8c14b810725e218f41e88bd70aba10fc4bf814f04110d0e28a8343234e004a1efc0c32776502c4958bab25e20ca428784292a290ee61c88c4685bb0b74371810706862eac8869271252e33c21a1c6e3020e20ec3be850f252e0f5216ec2dd23e247742878515252e07c400942dd8652145c8ee42cd8db603dc8ef8c1e8413340c53b40618ece2ff200ac20900c22ff400a42098ece0052030c60700c108062cc87290c6a30d4287809080c3018455e854f002a100c4ec41a79a9e2b2a030c01508062b440308a770db634b203cc5170651018642a86070c021834030400785ba15940028acf000e0f7c18a8279067e069c5318fbd20420094104851d22ba43b442e4007859a09440d380250a3a0f7c18a8b9522ba2174155852b117a21c447a883700f2001c005820128f50b362b2800505ba2b3c1ef832d10ba4e34788407987be21740d394bb187a08043098006800b082400281a7004a14741ef915d10ba0aac295865b083652ec100909b22ba0f7c42e852b034e0aac012851d11960b744fb831510e21a240038836800b0f7c42e800507023c42002d15d07be217429581a70556009428e8315117a233c47a891700f609444388837000a0b34003800b04020ecc1dc841f02e9001e0d3915d05560f7c42e852b0a3a00944678917117a23d418a9061017e05d403f81cd124d00160028079000e2e5437c42cd834e457415583df10ba14ac012851d0d122cea150d4950bf1069e18a83df0686008c104851d22ba217429581a705421b9484c83df19da0e0416e83152106159420d8ace85430c541ef834310ba069c0118ced059a16bc05a85c507be21748ae852b0aca147418a88df11ca23bc45e911f0542420c55e83b9083e184c0ba42cd862a0f7c1a1885d034e4574295802319da0b7428e8837059a0e3406c89f715724604a8342cd862a0f7c1a18ced05ba0cb4166943b15710b361ef885d034e457429580230a3a0c5488f911d117a233c47a88e5122e46bc830864b0d79082616e851d07be0c548ae885d1bee14ac10485ab083a184432882cd19da0d0c01188bd119e239448b91af071a3c5a166c41d07be15946fb885d22ba14ac28e8651004a233c48b82cd0c26241c18a832d106e1a7425e441d8aca0cb420e869d84a2421a20ec69d083a45743c683df10ba37dc4b1469d874e0cb416e856522ba1e2c3c683df10ba08242d5852b1bee147418a89bb155e2ae49cf86db224e1c341068ced0686069c45e88cf11ca245c34e42098a3a0b744b089bb0aca2a54353890f11de422c567892307be21748ae8315142a24a41a185af01c21af441b820907692586491856522ba1e346fb83df10ba10744b08a99142a258e494819d28b20b341008067122524a6012915d0f1a0f7c42e852b1bee147418a88bd119e21c447a8907122e20dc11182cd017e24a24b0c41d004a45743c683df10ba14ac6fb851d062a422c35388cf11de243c48382cd0d7a0cfc1c58223001624a6100947e8d7b422c1ef885d22ba0c542d780e1106e05d40e686bc883b0f7c2b2885d22ba14ac6fb851d062a0cb46768343071a008c0d388bd119e23d44728917235e16bc07088370d7a4e34104c41d083e08244e646bda97630f435e820892470f7c16e856510ba45742958df70a3a0c5430886f70ca2258454c89a313be22f446788cb11ca245c50a868919da0d0c1c691ae8d130f7c42e865122ba14ac28e83150d12248a493d05729750b361ef8315076a51641669056924721c441b491d95261e3454749198d9a2a72458c6db2855) (q (ReplayFast.packedGroup 6 0x283c0618a2710161f0c3e28a3306aa10ac4488897113a19ec51786450d89030e118808f140e027404f80a30402280c0618a2f11521ee450981410d92039c31f8c251415030e0478a070402280c118809d013e53540478a070402280c04f80a30d8e1b24061867b0c8a195450b8a1b1882284a100c30d0979074e0478a07013e028c0e98a2f05ea289c3b283af000e228c5058a330d8e1a04364867b143618fc32a820114250ebe0478a07061a01dc03a807300a20134027800714160e441d7827f251e08345ad878b247e1f0c3ed8aeb14650bd60478a070142028c0038a0b101a1e2c3c68a1f0ebe2ba20e9c2f503a60f645c0840d0a090bd6454889d144e0bd45194505811e281c5a08505144e1d941868c1b2ad9141618d80a101462034870878b0f861f143748a3283a7023c50380a101461414519889d10da1e2c0e9889d0eca0c345ff8c6d0076118a282c41b0676289c3dc85051425153e3af822906b220ec29ecc631869141620d82f5144e0c6c1188aeb1e361c6c41b85851fde286c32a8c7b145d12f61ce8a3088b30ad4436444d87e64e0220ec17d00e1030e118809d013e030a12ccf4f0cfa1a1c1aa423184620e04505423184620e1c5014231a1b6023e0478a2b070a08c2047c259145e023c5198355013e028c20e87c31a5219ec2268a130c821b12226c259145e023cac98a32883b0964517844b21c2289a1efc9e909ad023e0398075009e01dc0268051011e17b412c8a2f0896289c17ac7c521c10966047825905ea285c513807300ea013c03b804d00a217b41ef8a1b06aa037488b89e9143d0f7e04f80a30c8a19f436242f584b2289c0398075009e01dc0268051011e17b405080a310161f1400c8a3284b30964505807300ea013c03b804d00a2023c2f689b51bea280c1be8a17022608fc4264259813e028c3b08df5238a285c51986870d8d08c60398075009e01dc0268051011e53ec2f64209893e172a047c209011e08c451586df0142027412c8737046a0e1412e42598142028c3e187d91016289a118c395238a213c5198f4f0d0e180450b40c3822604fa04cc3cf052e25b408381870916004c29e8afc811f023c51780a100ee01d40398051009a028c0278231144e02642df928e813302641188a270186082436f80a10146096438687c30f16202212cc0c304121b7c38680f703861e2204cc2090dbe0944abc80990186082436f8e6c846308c410486df04a2222cabc824a8463013c028807300ea01dc0268123251e282c1188235043a028404e82588463082444540c384a2030c11841238f421482061ca0b04a2277406182090dbe3e32061c20d0e12023c51782f514561b7c12883df005a030c57f81230b32135a091cd4902450f7e36f87810f0e1fb48f0412380f6283a047c2090dbe023c50f900b0f520b9c106870b091e229c515812314160bd61c5900282471024a6c88db143618fc20788fd1425023e1048123145645d495190b1011e0e845098a1b14163ebc5014123870a0bd451386e504a20284051880d02461e2c20488730c7e3fba17ac20911520b7636f87d90f461dfc412852d05272e04699420984120e143a78a2a8413013c028807300ea01dc0268745251e0944050809d024609748018235041a08243a58a2705ba0a4c1af42dd8dbe0c9461a8a0f098647645108a328527028405184090b7e28ba131c49f0ba10826801874504a2048c027805100e601d403b804d251e098c61a80d7013a027c0a08a0301fe284c104878b0dda16f42dc863f0b0a24ac50d426381ae400c04e874504a2048c027805100e601d403b804d251e1b7c04f8141140603fc50982090dda1bfc2dc42098142028c3a581d3901a289a0bdd0dd05e9030e1048263018605ec0e9883910761b6c55e829312562a240038a7701220234287945f0ba6123c6cf42939466270c1048a8902f609440e986db157a1b7c5628a99000e1b2ca6f82dd14ee0e4442a829319ca25fc0a742dd90b62d6c2d683e307c2444c9d9429384122a2400a8acf03a61b6c55e8a99000e29dc36f84d3107605ec13188550f1a2b2c67285050cf6450c35f856f2599074e1ef817b04c6030c495820910aa121c0e982252436143c95c832300e203d40bf8637037e19ec0f68ce50d85074e42a8015019e098c0bd8391002a074c18688af04fe0a4c202948f049d0a4e131817b0722030c49582091f4e143c95c8323083a0d8210ac015019d05ee42a8015019e04361048a8905ba043436f82630fb21dfc287878115fa030c4958209186a05ec0358293090e004ca2a935f0cf6079c8a180d5042a03c4a27417b821a1b7c13187d90f02030c4958209040605ec20e87d90dbe4cd43bf850f257224ac61a848702fe0d6c31b80d50726490c39f417b986a2e5a086c0c304c60824544801509a6001c53b810d02f6166422c850f28a2113222cc92b00e24ae47f88101264a12b4117417b821a098c061892b002a0824544800714ee30d4269841d090e1134287851500e24ae40bd92f10fba0c140bf835b104e11640df444d925630d479587dd1f4e1e1436d829905b253ac4fe8827089a4c920bdc071257205ec0fb81be883b2a6413180c30412215406b841d0b0233942db441d9256514428780f500e1043600a820915122b140038a7709a6098c061892b10aa0a6c037830b2572) (ReplayFast.packedGroup 6 0x113494689e3007227bc36c874525fd00ce22889f7006600d41c289d2806b11444fb8035139e16fc226803913de102400f85471f0652e445d89ff13c6276c5d089e6806b11441c389f6806700cc2e189d6806700cc01a8535139e16bc06b813c8b5f00dc01a837506ee0c4418d841518d634e44ed9187072253aa29ac409089a00dc01a914106220dd2226c45113ee18844e785af13a614d44ff8037006600d41c38ef90b860dd409e89db13ae0c4406b844c8c43277c01c89ef0b5e274c08f88fa8b7f0e044eb45af88a227dc1c28033006e096c29a89ff006a3be4426837513ae0c4410689db07e600cc01a835f222216fa29ac53513c600e44f784c90c4216bc4f586d90e8a32822d7c9df08a227dc31089d3070a19444eb85af005a279c2c28037006600d412d820d0b6a16dc1ba86ed01ae0c6c4ed899510b227ea328c62113a611444fb838b0b85151e44e8546823f1d4c2648603023d188629a89e3007227bc2f3c753262516be016864113cd14d629a89de8abf0e1c1c08385139e275c01e89d28a6b175c47d445188a20d544f14451807227bc7f285350ff600e44f783af8e9e42545f1403986aa278c01c845129ea1b347d689ea807327dc1d789ff08a200dc01a80390e4a1c9c41987c3112210541bc451d87e60c940af928303890ebe1d7851d13e50ebe01b80390abe0e041c289d713a6184c1d7455f8b5e157c4e945af807200dc60a89eb006a213430989d68abf114401b80330072097428e8c150e4e0bbc4f989eb0f863382228c04d08a216bc01b8035130600e428e94f50e4e27fc365883110661f0c016889d13ce27ec3228af310ba1e2c3c9877f09fe18740cd928107560de2228c03700720ebc4f985af13ae00dc019861313a618842af820d045611445bb84a1095630d4038897506f6096a228c5af13ae00e495c84510f6a15f47a088290d96336a2afc5af13ae179c2af46218eae27ca2afc5af13ae18842508c3506b20dec2af46218e221c5441d86dd0f6e03d41af46138722153c3ac82290bcf4ae43da8e4c8abf00dc01a855e8b8b17ec83545bf81ae04f44e745af8b5e27dc1c085c28b5f16bc01b80391156529c4f945af914227fa2afd23329e914d645589f28a3f41241138e0e8a0b01343228af310ba185430c82ad0a3e066c84c42dd85ba410a1aac50506a9147601b8039294d141601689ff0d0e00d401c85e6875f30544f5435593ce162c86c434390720b7636e8d5484b31d1436c84c9181613cc2af8e291a5508c618e957082830134677811712a621fc2d4836b21cd04d63208a8a818729e454386f714f9027e14a818302f21434038409d8f46112c4548b6514e621b4454844b013e027455c409f8db6429204ec09f089622a470d8a950ff631ec04e858507f21882050c765247d027e454844b0d9a2b043a582dc813b2ab42258aae813307e47628ea2811f1144933828680ef2ea435180ab17463cfa03ac73523923a32039c65d1e69014602680211976011a027c04d004200cc656404d8a0a023c503804d171e28aa026c099144e08c4027805100e601d403b804d013a4a3c0618235013e17b493787c30142283c6bf8f1b14661054a2140a18186027ca678099144e028c0508a2e81470fe469940a1809e0144039807500ee013404e928f0462030c11a809f0bda49bc3e1824f0126025c4638099144e02841ec929707ee0fcc585885d0f4a282c41c863f0f0a0d0c18991e114363a1437b8a128143013c028807300ea01dc026809d251e030c11a809f0bda49bc3e186cd118e026451383d3079e30dc41d883d06220ca43c587a51c5a1e9c3c4883708fe19d48b385ad0ba6284a04fc099144e030c11a8231013e283c6bf8f1b1466105409a409f811e281c3a6830d138215143ec86df01860924868929700e2096450b8edb25c60ca40be842903ee3cfc8f34099809e0144039807500ee013404e928f0142028c870880d0f861e2c3c68a2f013e288c0a08231018608d45198d7f141e1f0c36f87810efe0d5404c88791e9d026611880c3046a28cc6bf8a0f07f21b7c1b88311062621fc1e88a0b013236847148f1c86ab0a5436f80c3011e281c11a8231082a0b8c1e383710a2651bc284831304da01c450580f518d50506061808f140e092411a82310282105478d842b141d050606188972606141204fc04f00a201cc03a8077009a027494790e10f86030c11a8717182228cca67889d112102760618355144e0ebc04e86db21c21f0c4638780813b023c50386d9075e11945058231013a027c6338a130a3a280c07381408a3b12f4282c259142d12f671484c922d90ebe3c58355144e0284051880c86ab0d5445188a9146628bc8538a1304b24a3406182350462027c0518f4f0cf61a0450d86c90c7e35fc5078bc7075e061c31a87b706850d563d08354875f06045e34355811e281c1868355145e0ebc12c8a170eb2030c740923f1ed220bc51685051c5212f2282d1431faa286c1ec8b94897b31c463792b9252e282c28e8a0e875f096450b808f140e1d64061823504621ed446a8f69105e14d438a82291e9e38a41278a0b0cf61ccc18988dc86ab023c50387590f6648246ce8b8110d9074e20785d3095e129c89d90fc8187030c51381d30f8643820e9c08f140e074c51187531d050bd62ce903e83a7028404f80a303a6)))) (q (q (ReplayFast.packedGroup 6 0x14c40ac81af274607ce07886dd045d06be301803d0726098412c94eb0f0d056630184c509e613d40a282fb045e1bec7148ef301e10436301883b107a0c9461a925d098217d409085e90d65005e2048ecb04c6005a082c4090726111a01ac03d072604140168035021a1024223410d806e041401a802d007a0e4c096832d086a056408681f3035e1054216842f00260b6453e8a7b0cfa0d7216cc033009a150c3fd888906363c6c1b9823524f647dc350811705b2347c4a782ff089b01641dac1a105450bfe02680331a3e237c39780eb0d8616dc1da42d98476091452d41af825a00b40f983d9114610d4230845f03da07e418280130fce314444a410d914600b41c983f3064a2ec4215810d035e07e40c6828981e20d6a0acc02d086a39240ac828906ba0fcc192842b079e0abc8a9845c855f0b641574289809a00b421a8889065a3a6414489a715162a6c2db86f7144a069415f9280851300b421a832d076a217442c82bf08a10566026843511120e9c18d81f302b23a6442c907907c61e4c14483b517ba0bfa1dac67d15190a2602683b482b301341d381f3063610d4444815910b241e41f1879305120ed64d38a8b05ff017449d84ea8513178c6098a0c83e710d4061885d1d3205660268033086a22245588a61154a26fc2738a96821b0fcc7fc410582b2041430485a5080a1132082c159006e00f41c9812d021a041417f83d925720fcc28783b50512217466c81f2876b18fca49831b083635f41da867b02d218e217fc5d508e22a2c144868718a621fca498415064a07c44b683d11652041c17f849d13d911c62ea84710b4e035c1ad8361064a30d45e980f71785169e420940512a638445ee85830b72123c29386210636524c33a865123be169c6e146758b5219ec5944651809a00cc18f831d1b1a2b7c1188699092a5272310c04d0066254c7088bdd0b0646a461784811a3e22fc56f89331286126c80886cd022e43ca2eac63f08e20a222a4c19f214111c659981f3809a00cc8d48f051be2347c6c68adf126623ac23889a714aa2a944cc84eb0b12403408d81f289d716d48d684810a52126a238c04d006646a47828df11a3e24cc61791cb0b062f7466e868708e246140a0849a85132a2c54b8e110d0e16fa082c03702b2043401e840918020a0431f886316220414a9a804d006631ec204861107262ccc78291a909d6106c57583b726722fcc3e18261119a1e0447a8289076513ae026803326b629ec5f285b50d0e22fc85185e11bb63d7a082c325052a2bfc082428188124a7446d9202821b210401e897f021a31ec204839301362fdc6358361064a30d4a6c8bc317a5026e31f809b11b62af2086c841019e04345684159825a2104140803502b213ac55980b3007a1702275cf1d025a152445484ea8b8322a462f9203019513ae1c98d7d10fe105447c84eb14fa455453c45498066222478e843510fe16a421185bf15622a9454b90f917ca4adc2a481990e5d16fe01985a91b6217021aeca7d21ca29e20acc3d907e6102421a885d130a2a94a239276806b0e4c30480ff2972056401a4281807a0d7420282810b5f18242264281872604b414085af056e311a1aec03d025a0d7414085af07e60c94187842728890d7630480ff02b20d7498f84a90ba2175441c853f0a624fd22d7cf1d072604b444485af08120a04192911118d6035c07d85bf0c4218fc2e1462190e62f4443f94eb28f1170e2db8bc1151916fe3578bf68503013401988891e3a0a044e18a6315661abc54c8aa71512139e7c386a109ce4282140c033009a35f443f887b0b522a0c53e8a7b14f2108c3e588bf23f6253414045af908222b40678d7d10fe105422f83d907e6030a1aec3930c1203fca5c8159089a0d74635931f23d212a42e885d510722d62228c04d17ba11422afc28d07670ecc1dd819b20d1119e2138e8705b21172228d17f250111360ac9140888f2274065886d03f63cc41314037870a00da092cbd1299103463258d4e807330d441e860901a100de01e8037064a294401c86090c06294c52a90e9088e29840928c5314c5111e61a8469064a2944188899706ab013432a85b5235a42fc42c885d0a520ab47b840398066013401e8037186a11a41928a51132e04b40ac8a5306aa298c0168a571ef619040928a610b6a00e48a890bf20f20afc7b84125805a0e4c204889d019621b47c581fb1e6204921aac03d064a29446298d7d14aa19ec92e426388ce0ae47654159986a20f4068c0ff04c500e6026803314a6265c52b84471a9e454201bc03907260d6c07880d7007a034401c803707260d64a758bc315fe294c52b8f7b1ef9034601e8039006e294c1c9884106b20d6c11580d701f603c498f80d1280205641aa84d30e0a295c7bd86b10b6e298431f8c2c86ab128436e91450e15056625086dd0e8a130c64384f302b213da068c3a70dba1eac286921a807300dc01e840914c20f648b08a52806f0e4c30480ff297200d68a0835d257212a42e885d5107214fc298921a806711444fb855f06aa00dc01a89eb13c600cc4fd803913de1e3420189f2806f0134226803913de0d544f18c730cf600d4264803313f600dc4c18af313ce00b48a189ff10b2216c43d887f1b6219643e180d113a6438c667841b1d7d14d69e080128067113401c89ef0066319c3d48032806b) (ReplayFast.packedGroup 6 0x503c24e850d0bbd00de01a88410f8602ac5768041006d026e1c8854e806f033c04d80368083365c5758a7c806f03945264035806a180c8c98037007a0414092804107b24ae41f98407080a146c06186e509560964019843510ba2ac44df8a97150e2b0c95b85850636351c41b85b5028a1b540578f5881870f642eb812d0296030c18d810d09920c6c1ec843510ba2ac454b8abb0b0a20dc889919b0d96093450091d90fd6080c585414b880610d442e80c315622a5c5618abb063603ea0a2c85d06ea298411f8ac2821b10d49b5885d15622a5c55d80fb8b0a36ca020c0350726043402084c102b101061c9810d06c203ec02080350c0617d40a2814b02b330d41ac414b893a13d42968cc0821b03ec020806f006a00f41c9822f0956043426086dd0a1a1232086cc35051103ee71480348167228c7a68534808300d47148125006a180c059804101f6052c08681f90d660bb478a410d81f600d430185f5029603ec01a81250166010408291930ce2180c01e839302421acc78a855d028a13cc1b0810d00e208bc0df84a1292904361c98361024a00d403582b705623e1422e810d07aa4f120a5c0fb035e00d207dc035024a02cc02081050c06210426084c502a60e4c35985ef03f207a40b0846108ba03ec65788ac80830e4c0ac81c50d5610b40c981fb00e20bf422f88a3008213042f78c352a4e063c0788c3501a9010630185f5029601020c9c1c5085a1aa4301803d0726118422e88a305fa15fc03880fb02c20d842f784f3045e12840f941598c06050e23d882d02a502ce01a8603007a0e4c42080b303f607e40388159028617c40f884c50a69050e0fd8071007a0e4c42086a9038a0bf4216845f1146221c2bf81430992130426c8769186a064a0a1c3930c06050c2fa82bd0296524456e84f482b307e40928105006a180c01e83931082056406788ad03e219ec359887f098a10540a182b708bd07c6301925d04c6132426c876903271bec248415983f2049401a85d7006e00f41c9812d0e961d5c185815908be064c359801304c6109c259829c8327180c262826302860af44154159861600dc01a812503f2180c01e8393025a205c224881302b2098c359856302860ac43c2414382860d820c5cf850be9056640987570e96175c25984c5053a004c14891b8816700d4301839304c2049408280352326180c01e85f10ce20e4c09688410cf602cc0e286ab085a118422e818b110e0bf4964807101f606fc977876911fe064c0f940b3908205640c5841510fe02cc559418b88c2208422e41599082033c4568beb10fd049601a8603020a05640c592b903e20a7c2cf8037072607cc129801305b20c4492e85f5024a04241828d7b08b90b661c9815903164ae401a8603020a07c414f81f304a6004c233919305b20494182845d05d653cc95f807085b30a7c95c859f07260d6c98f937f2749094e30191930d3e4974129931e853f048435185f683e300d4301839304c1062e0ac8105108200b401a8603007a0e4c037818b115a049476583f303e2098626081f381e252440b041f180da167c2fb92dd1aea27c20c5c06f006a167c30183931082062c2be81f307e60c940f8846704c2450c279853b298107ce01e80350b3e21040c581f30c0613244e894910be907ce2be8841031600d43018037007a0e4c0f98161053e39dc279429f80da35d401a859f0a5e14ec31d41f38afa21040c5859f005a180c2eb812d03e60a7425984f30a5e14eca2841f380de01b43db8f41095607cc38a429d809a00cc774829d06362bac6be841b049a3c142ab800b1e750a765408a7f1aa22942126c04d00660c6c5758d7d08360edc8d48f050aae3cec04280b7122e0a7a0acc105108200d40ac82d9098203c401a84c1186a0e4c9eb81f9006a13140098305098230d4420818b049a07ec2cf8603072615f417d867b0be6052c14e852f0a764df217dc35b005a0f64229882f11aa1e2c3e1887b10b62b4216cc18b049a167c30182d90afa13ec176c14b0be90b660fd859f0c06464c33c85f5029635d4a488f0709f1050e0a185f484c7180c92e85f702860d6a126c1f904c2098c8a1824c84c70fcc21382971d0d098619283f30982131400981071b75056601a812502b209362cf81af8c0617c20acc035024a180c2cf84c102a752442f94125806a450c33d802d020a21044569193072604940a983f3064a4a0a0a9c841005a033c2cf948722da35f408a4125820a210445680cf006a0e4c26484c1186a521c1f99282820b00d4301803d072621042048105005a167c63d815903f607e4130815302863ff4269826324ba0bec2fb8359002612cc3e88125049a112422d94eb1d0e06ba131c60304c60102130c40906c231ac0928c3529d62f0c57f4159806a180c01e839304c231ac92e81590cd60a02130c035007a03ec0ac86030b3e39c4078415988120e4c8a1828115e2119c588862305fa4ec422e4105881200d48c9803d0b8200f401a9193020a04340ac8409006a180c01e8393108231ac1ac815302860b6404b84c505f6092c78a855d0ad613d4383876904c21cfa16cc159072631ac0a181f9007a00d48c981050c061acc2fb8263898203c20d7c2ed0f8615e20acc159072600f400b88630501056601e803523260414204839310e60434635835901f619cc03785370a76)) (q (ReplayFast.packedGroup 6 0x541738aa90a9a2ac488b8aab0732038c68c8a8c930700541738aa90a9a2ac488b8aab01c62a341ca89f890831f2c14e454d81c64a8c54640e38a9a16ac1cc80e30896229c1ca8409002e30940db80ca81c700542a6839907fa210445380e28a9b0b9c55485ab156210d44c1854d15363c7467589b51481153600a8ab105ce2aa46fa8aad222e0ebc55543998a9a3f4c1cc454d8a9a10d41cc475d882a3a521ccc399151a15361cf88411a3638fa1ccc3991a2229021ccc54d14d60e647008ab08733153453583990ece40ec2a68a6b05ce2aa43ae8aab0fea260e6a78aac8ebb00541738aa9222e2cf4556454d992a2e3c54d42e785ce229c3ae8a8d086a15344c1839f1cd629ac82f8bb31482325454d4985835e33ec144498385ce1d7445084d68ec712143b1454d8a9a0b9c3ae88a1115603243ad809b04523a9495c454d85060b9c453875d15621534535475d85ce22ac4f447499aae1d2474a42e78eba14447a18fad0eb6290454d91c514d60b9c546843519291d8e26593a28ebb14447a18fad151a290454d8f1d19d5038e55795291b1614fc3b184270852004c3c580e314d61d749518aa91102295c689824b15561b7c3f691148bbf177c1944981864a41c24bac09701260532437c89d10de21b470d8b7f1c422ae44ba89810856459c3b7889093032b04366802d155e2a542c288cc92eb22744b6cd571d2a10ac9f485630ace15da4b3cd5712c74b0468b4411837610441ad496187062c824aed01f18e62e143a587e3199511161cf844492ab2dc4148455b80ba24ea27cc4ad09f213f42ad90cb227e410a48cc9190a0125468c486b28a3f1d7c862827117a2147a354c6a92a1d252e2cb90b4928f01bc5be4941811a173a496c59d17b524ae3f687889253218c9228af08c4f189c5504927963a2aa2491c6e12b4124664a3829c84e712b429f853704e641223d3cd050f4d24560808b63279201c2487c2290ebe4122486c6db24361c4a47fcb8b10da19b45c048fb895a1b6c195844e91f3079c64448eb8b3a410210cc21907ca476a46fc83b09863bd20a8c151028e17420dec429037a061c2cc85171e5644349388295282d237655e926f158906f60c381bd06524d5c214912c837b0ca42cc81e903ce3fb4795818707a244b428781bd00e123561c0833c919f121c083863a919b043441b48cb9546523433e802d155d22fe30f861b0af2191c0f948bd9e3e341c52f48bb8b322caa45cc313063629d45d88a8689d720cc1c2844109d6341414848b7962a4014189954f143a2f3436a82b11c2216a414848b585da23d23aec9550eba3b0a459cb2715211efe3368e0f17021efc436489592322a7a068c0d115691cc630c86151afa1cc2446c29f035d21c614481ae86ef296c88b8a588463044c1c18376806700cc118414180660502026c04d10e1221e0269098869300cc026834883df00cc02681ee905f01347a4482d8066013470a41cb809a00cc0e5482b806601348a84503806601342814821806601347cf4811809a00cc4084817809a00cc8274439809a10e2407c033009a259a277c04d09dd2026019804d2aa51f460198f208f6b00cc0268d82888300cc02684408f6700cc0268af88f4f01340198ca28f3f00cc02691648eef00cc026890c8ee301340198c968e630134398436d809a0db2399c04d006633a2397c04d0eed1c96019804d13e91c6e019804d200d09d6026803304e9037e019804d01bd1a9e02686a68e0f01349754705806632f237fc04d28c91bee02689408df301347d246e9809a1e7a373c04d1ab11af602680331aa51abe019804d12b91a760268ebe8d3301348a54689809a00cc833467580664cea338c03319a519460268033191d19260268033265d05b6019804d02d918e601991808c4700cc02693008c4300cc0268f608bef013401990ea8bab013494045c7809a49fa2e0c033009a37a22d3c04d00663f122d2c033009a3c9a2bcc0331f3914d6019804d131914b602680332385115e019845689e7013401991b489d700cc6b14437809a10da273c04d2191134e019804d0c91127602689148923013488c447180664032233c0331f551146026905a888f00cc808407d809a00cc03e440780663f5a202c033009a41421d8c0330e5d0d76019804d07610bfe019909c85fb00cc83f42fb8066013479d401180660042176c03311710b6601988b2856300cc45b429f80662c0214ec033009a2b7a148c033009a3632144c04d0066347a131c033009a22fa130c033009a2332042c033009a021212cc04d1179094e02688ce80bb013402e41f3809a232a0f8c04d160906be0268c9a832700cc508418f806601344964159809a2b8a0a5c38314b6296488b8a5c828b0e54843413987e63212092c1e31e05043618d8a84820b2b1455e86cd0271030e061947d0495030e3c485630d66024c1254037806e19ec264802d038a1aac90687f719ae482c36f947d018610d4a13878109fe1e2c42c87e91e722ac2061c0370dbe1aac01a8b851912414a01bc037099238948ec93130ea637f201bc037018603963a986df2159030e06181c8819f38d45ea40c38dbe00dc264882d186a4ba439f824b012e51f472f8e2a80ef1b8479f4037880600dc26480930dbe302c2e3873e806f00d42648077099238a451485f90dbe31cc01b92b9107e) (q (ReplayFast.packedGroup 6 0x6404740c9811e00b4173800307fe04743818e59135e032208ec30b023a37ac04743ffa0be0c2a064c5850caa422c2da8df7057e032430a430b80060c2c1ff8ceb14d10ffe185808f005a3ebc173430b81c6000c047802d05ce16ac52284450616290c3b38e591bb2227c186839f18da0ffc01d88d302990c2e18584459472038c522808f005a0b9c2c2844488ab00b41738585148a28e4222d1fd0312290a071c74f01c6023a185c445011d03468498bdd1432372a064c46d00ba31e2058c0b1033205ca047c5ab09c6037406886ad011e03243b0801505ce1a0432a8b79115626d4843828310f621fc3e184151e260c2c18288590dee1e2c1ec88250b4215f42bd8455242a004a2d0c8590f1620942be857b00e2004c0bc81eb07a2049c06640d1811e138c6fa80c9802a16ac06e82e70d02215426b80c91c4e168408e8c2301a1168642a85850caa324c7cd44e389c613c66fa83ae89c71d3c04780150b56000c27180c90dbe223474484f1098e130c43d87c30e6e38ac14b824a89e31b7c68e873489c71d3c04780150b561fd484382831d12151425984e30f1645cc125888a89c72b4c6b7408f8e5200542d5862d1d120b9c34085a1065a13c43b3839f0dbe0394425884f085221ec3e187350986138c1948183011e0f42394cb8f002a16ac3168e8905ce1a042c285a109e2215432a872917e20c4c45b91ad15691ca600a85ab0c5a3a2417386810ece195418688ab1a3a3c4a316c5a10b5618b414145a18b5600542d080dd1d121b7c1418dff0bb3000c6be45a19a2213c43b380150b560b9c3408b3d073e2da443f84150bb216846ec87039cb229b22ecc0150d0235f414145a195da0fcc1928fdf186113c659e88230ece00541ef839f0c02000c2ec84f10db61684735948689e316ac06e8015135a1b6c27845d98b561b642a78dd909e216822a7c54f1b2612ac95c45a1a0b229a2278c4f101ce416451f44f18caa13c466a8a3e89e3195467589a710ba36c41f285a90fa106260168fc281c72f2c1d04061831213c403080e3152e26d44558a4b1fca2a949a58cea81c713c43b080e316f229d2071c06101ba062421a8a9701c616142788c9327f513c6030818909e20ebc06e8e9289e3018427880dd031250349a590950bb113c62788a4b154a062456891bb01c513c60c48ac915a2038c5529095177d122e0c183d08913415431c42df8b520a72030ce1300c1022602982891c85018603082df01121d44381408985be0184278804b01110b7e16f833314c1120e629828285bf06249a58aa500c213c45258ad109061f0c36f82df0b320e0c08983b7150e06f46a485170c521e2414b848a85bf2a940c480e309e20b7a241c18909050186303806114c206242448abb15861b347f98d0889e334445308489157606245689019158608fc7b388ab18222b22244c189091218041ef42dd8b2e12b416e4489a0be2a940c48a4b02260f7c303806287bf12246ef83de874300b436f87eb0e6e1cd426384c31c560b86170824a831300b417380191d322a940c48ddd07420b7e6c28a4a8313181c30691f3152d03de45c8836800b1b742d08da0800719ec75e8f1d002a00142cc800301ee475436d818917a6486c41f82830a1e30d45b99086800b19ec75e8f1d01ba3a2414180050fea3e8a002c67b1d7a3c747448283002a0b7c0028ec685bf19ec75e8f1d10aa0b7c61a8e0710010b7e06e86df1d1213c45d1872901ee1d0c634870a80074d2416f828310ee3c7442a867b0b32000c36f883f1c2622ec61a85170e52198c20d93d31d6122ee9a482df00063f6c446ca050505000e14188771e3a19ec9a38003222e4d0c5bc8fa285bf21dc78e867b1d124acc2cc829505be4d1c88b8e1326850b7e36f8d490a2e24aca1382de9003215433d80dd0fea3a2436f84f1186a3a72278c4f10e5116c607080e91119132e343867d002a00b417341899d1216640c48b9087ff224c44787e70075029e1c9959080f3102470d832500f2132c6a08e0f052a4aa41ff8443014e31aa265c3251c361ea457887af1e1a04040488443132a53ac91d40798b32199494e8181227201e445d444983e21aba0b0ce1b0b2e17fc4949593100235041fc8e0f0cda199414a84cb065203cca4883cf0892110c0b044cb8bfe165c24f84c10dc6132c2d8951112a22e9c27a48018bfe265c541924b2b262a242ff880114fa1a04a488b8518462a02265c4cb1c79265e1d38801132e0e7402480fd15e226944d086e301e652440b149a5a53a44145c049a18cda54444d085b102c6127ca4849a181e613048f64997ab26421a07ec0fd0a392006332880118864a742878b80931b31cc26486a3167d260e20481b310e5217e81391f48acb12b41a18d9885970e2c16545419072173a28ec39d0a81093e12788c70fbe1e021dfcaa5153a2a847328e5910bd0e66263857b09f5075e0eb81df02c90e2678a815b029a07740b242e781c60b9c558959300323af45468a9b0cf633ac6548a4085cf159455682e7155221543c68e6901c622842b28aad0732295c1738aa91ece29041df8a6b0712399c1418f4b0fd645ec5554125872a22845d8815f0a3a04947a54565930629ac2258ab101c6330c2b282829307038c2a6c76123890df610e831306fa0cf2071c54d155a038c7098a8c8a9b00541cc898307fa) (ReplayFast.packedGroup 6 0x482c45188c925823a9a133c6df0e2e0024558832d15661ed453e832504ce3c7440a884e84cf00dc2018aac806f1c5c0048ab1065a26ac1338a8d086a00dc55989990f6a0afc6a7885d14fa2aa42ea8325172206942c085b6806f0b9c557876d006e0b8c11a88b71c4a19ec01a88b885c70b9c5578267006e222454d91d9096600d4711403785ce00dc557426785ce2abc19380370b3a2c5c1928c3506221fac36f876d05c615dc8ec87350a1a08d495c88b706ea38944b48975014e099c12542e38fd61b7c24284cd0f12278477b82e312ea3f32193c59d0dbe1c5c0048ab115661ed4020cda114f900260048ab300821c5c19389830c7e11dc54d8c5314fa01e421b4477801201041938ab30dbe208c2648a211c522d2c53e432780821b7c0048ab30a8e0a041938a8d09e62a6c4b48fdc864f10242a3929d00da21cc004804108ee1b7c559810100f22f0c53e939d18a60c9c54d454785ce2abc0208a57070a1b7c0048ab30c7e151c70d866d00f2218c53e8d7f125608d4577873e8a8f002402086df0e2e2acc21b84f3864e38a441f432785ce2abc52b8385064d11de1738aaf14ae0e1436f87171566236c31f840f086e2fe4193ce29064a0c9c3958a2114f910de5468ab31536222478e8cd51c222c7c2a486c2808300245598997155a10241738aaf13562aac3e2804114ae0e1411f926f1552320446d8d0918c21c9c210863f081e20c423b871d151a308c2db8437015e0b62020c997155a00245598aab0f8a13cc5548e6b008113ce27980d70722265c556800915662aac3e2840905ce2abc4d586cd008201e41928c47151a083460886f10f1630b401a863f1482170c4af80650b8d13ce1c88997155a00245598aab0f8a10241ad83250081002620495930dfa227454680cb0c7e00245b2819503762aa43c58b0d092e12542a38aab16b61b3410689b106c213cc1c88a568a8f227436f87eb241a151c4b349a18d42216442d865b05521c92059c8a3016637ec0e240b39146483c059489f913e2aa24cbc4091a6526563c68dad072e216a4a0d073102d24ae8f58ab28f6b0c6c20d876d135635f4346868b23521ed4328481d83a2075467742098b3a082440e49298eae12b45bb48018b3a0824400492784c6418a476c2eb03d2237e2b5801291a70edc6b3810b02b1142618991a8883b001c53e409f852e0a5404f80130a12144c20e48bb85ce3e545574507884e141a45cca9b148225a45f748b7882a10ac78d8a7c8a9f0e442a7489f8c26295a427c855135610d417e484ba1be0a24353476d85ce2abc3b6838514ad20961068fb30ba51db63b6882385ce2abc01e838714811dc63668065102d1db61738aaf070229aa017c02f05211a660ff831d06e10e5e88b8ab30d9a0b9c55783d913561a645359329041a32d46af8397148228941c381ef14fa139c18d828908322c4a0f7ca4105ce2abc1c3832507722ec41af8a57240234240e087c303de2cbc4b446eb834a1a721cbc20d07b20e5c0538a8c8d331b3437886cd07ca1a622eec75f0db644822d6c6cb0d9a2aa43af912086bb1b54158420595560c4c69b82e7155e2acc18991a91f2a422c2d589ab0b5a090c2ee829d040a2c541ae45dd9a7e2aca2d6c9ab05ce2abc559831323523e54845884d078a16ac144829d04c206bc10288ed217a216458a85291b82046a1cbc5ab072d019e3c685ad1356177453583e70672087418985b70ee2019c4d845dd85520b9c557878d0b5a26ac19680351482435403981af0d3a0c6c41b86eb0c72036c2dc43a999ce32447058804859b2aa40168abc81d716e46ca80ea82bb0e74077815c84df1d1436c87eb01ca1cd421983a882931d1436c8c1f095a1e2c63e859d25fe208c3d491450292366c475826f082a212c3f5919507521772137c1490e8a1b6460f8823228a20943d087a9095a1674821860718fa0b34456826e82931d1436c8c1f0f42167425695a10eda0522137cd9b11d606dc13742cd8e8a1b6460f87a10b3a410c30382cd10462c5c3f581c32b0605245af8ef68293208c3a284ad18fa130c0a482650e7909be230826f08c5212e31f8667173d20960dc921f11d5208e3a288250f92208a0a4c59d095a1d1436c8c1f029256842ac9550904b1d1436c84ad1f19208e36c8e728a7b0e4429e481d8b3a172c2e784a91b3601c2400c59d12811fd614b80128fcf40242df4751861a1f644e0809111be0c8a3a4c6df0e911d0e17f86c88e530abc1e9471f85c21e0217ecdb10d7e216442e82fd0a4a175232fc8310d9640522b2c6090ac919765c0840b0052142488143bd886610c400987e70f462ce42b18785077a21b212fc529110d0816102864f0c96268c0f8420593562a3432e81f080cf197c32e85b906820cfc56c820507ca019c0f940218042009412f453d845214f49284703894230d2316c7f30389183618991088b77021448f45a1862612022a6caf31585148e22e881d08c1138e2c78158888b1c7c78543ff8dc203c44fe401b80365242185d15b0a46293a176ca3f130e295208ec2ed11c9023e08e808e81c7009c01185ba8193140476b408f811e0324a11860d0192023c8e2802d05ce038c1ff830b09c61d6c222899d124d138e141802d05ce161455f8f5d238a1b343ad8ab6888b396454e43ff81921534047430b811e0494064c0c9023b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9ae267873f1db609b4135435f819e013455585d70d5a22743ae804d1556033c2eb86ad113a3a540268aab0bae1ab41738aaf001229ac1c0831306e208d4217814d0ace4762067c35f001229ac1738aaf07020c4c0268aab05c6077c55990a9019e2a6c7088d7d14fa0fe442a89ab155a10742d584371552111431f8873253a1e2c0ca844905fe1b1c40287cb053a0ec4408858f163d112602d821f0cc20d04378848912b511161c08313215238448e586c30aea15cc14e8289126a111417f84ef043e3862222cf57033e0cfa21bc04d02922aaa20ec2e3001229ac0268aab03be2acc0678a9b1c2235f453e83f913562a344448ceb2062050455488db0c7e42821cbc2ff105e1b1a1afc04d1556077c55982e31afa028c53e40cf809a2aac0ef8ab305c635f40678a7c864f118422e88a9055d0b8e3b6800914d60134555867b03be2acc345868d06260b8c53e807b083635fc1db91a904a20a7414888f11216081e10383b285c70134555867b03be033c78e41df913a48346068f44819f0fe40268aab05ce2abc0048a6b06260e0404380cf09a2133c0c740cf9c520e0436f85f90212213411a873f0e76033c0ef83d107a61dec9ac85de831f0ca41e883cf03060a5c75340878dbe10542838c551c6901361cb818f155a01345588087064e0fe40048a6b07d22acc7148c2315662a341738aaf155a1c5c4d5867b0d1a1a2c1af8aa911b62d7c36d87a90c7e11a43b18b150bf204241c082e286bf19ec3e28a8d05ce2abc60c84b30be217e430181091482455c1c6813b0d721aec57d91991009063e0268ab101460c9a043c04d15620c9c0518aad064e0134558818f02be021c559415f87f22274215815f11222c6c781418f872e2a3454d84b911120134558832707f20e9c0048a6b135620740c7835f156622745bf8aa924de1bfc168829c86bf21dc1af4397809a2ac43dc8aad2b262acc3e2800914d60d7c2eb85fb067621ec0ea868b062610841488b71068e08fc52b85ad29ce1c821a3c7230e4e1b4c25d40df8c62037a193c00914d629f418a834715521b341cb8327111220da193c397151a0d1c55486cd14fa0134558800914d6175c1f48ab3210e3d6c6b08c3f1a7e0c9c2c38263155a250c45487a30976336c05043e9913a3024a808616864f308c6b08c3f1a7e0c9c60c439794fa013455895930f723edc559435f95663c746114347809a2ac41a5834686ab14ec486434b913a1ea45bf8b81168212ac4864347809a2ac40048a7d210e1d7c1b1432792aa5372178c89d0f7e081644e92fa809b0024535841d001229ac4d58205156634bc69f804d1552447c624881683df0ec4364404d83de2a34026892915590b8e0ac884c854718241044205809a330c55641ef85c60024535865503de16ac0268aad135621741f282a3040a2222171c655009a2ab442c852926460816059876d0e2e00241028a6a858b0f943ca8c82809b0024535804d151a215421a81ef211626ac51282bf1bee07c40d782670546318423342a3906e16dc36a86d30b61099e3e386ae83df09f442e404d801229ac189800914d61db41338251054634bc4d581ef10ba216c19e863f0cb21e340268aa90e0220da0f7c00914d637dc69787c7135607bc3c98857089107be0048a6b0eda21640f7863f15521b6c3af84ad11d62cb438842a384ce09440048a6b05460b1c6fb8d2f05890b1e2ba905c858b1db44d586fb058a0b1c6a542a3900e1e2c3c68aa90db60caa133c3a714ae0b9c557800914d61db44d58313047e45ec10c837106ea2aa40e886db031e318468486d31eca188c3c5879303e60ac405680af094e2cc2033c8330e3a01060858620806f0ab4490894f089a0fa2004c0371556002455889ab00822ab40338a7d0636099c2c0859d106e2a34369835484cf26ac0048ab10eda0104556806714fa41e485f80371556265455482670f2607c4461878b0db63ed4559883f186a0a8c21a82e309421c4a171ca7d06362ab4555820d0452295c11f825704b60dd44018de700890a8e61a86db006e2aac3b684a72b36243438985130a1a08341a3834f069608a401d80710ba6295c0db823f219a095a133c6db10b2289431f859d102a30d425385d3069e04048a2871283df0e5c6d64067806e2aac0048ab107e6099c6d48aa90d9a445c5f480671566083454680a703dd019e3b6878d17d2019c64142678b02167413386a11c522a6a133c58107e60c9401b8aab00122ac43b689ab151a10d42db80d706be0d6c10683930722290452b90d5047e095c12d82f105e604dc3a14041806e2aac1338ab3189234fc171832714fa0c941f980410fba32143bc8ef08083099c1718e2904ce2acc0048ab1189200dc5558d3f064e29f421b83f305c61fec02086db0dc60a84222829508ee023454684350546217223bc3f3064a0d7c1ad8391045d1116747878502fa38b2150c6e30efa158c2b082a11d1d10de283898115da0a5c04f8ea7030605e43718efa864f00dc555800915620b9c55789ab217e516c4a0889e854726641568325135636845c886cb1552537c6f98817051206844a782a285c72acc01b8aab00122ac43b6832d15363c746668c53109e29f4a5c8a41088a22e2133c03715561db44d58cc30fb6228c0598a7d11222a6c18d84150076553c2a18706806f00dc55687d904ce) (ReplayFast.packedGroup 6 0x17f42cb847d0be218944a341478bfa165c2e58de108fa0b3c2fa81472959044603591670221055e29f8156841310cc10483c1065220ec1e48449052a167430392a30972128c3148add083a01c445585cf036e212440c88448973172c768853f0a621dfa20ed2a3094618a456e807111562f6440c8848841310cc14a841d0c0e082220ec3c908660a547078061083a0f4431f8cf6883b10cc2ce8edf052a05f40628071083a14ec244c6070ba110767398edf018a1072224c297052a06f495992710026158c8a788cf079a3692219c3c908660f5c41d93f706510f5e76f810707ad10ce1e484330892113676f80c507ad112622484330792167441d832506521e2423f85cb0c163434167915e88930f248b3844d08922bc433b4449a52e30da219c4490866113629f85310f0910ce1e4844922ce10ca224c59d1e4510ce2ce8071086635248f290d10c5219dc2e94433879201c441d92a90cee10763038540879310741e48e730dbe3b7c08380090b3a2e440be80c5082a4a8c21584331c2600548478e648867378421b867688631a445344191886610c40c844459132406a20ec44525460184283841d00123b7c3718513078e4a2c3c344458856005420e92a30b3a10545af8d490dbe384c4f2887e886f17f467a441d8b32141c4bb85150cc649c431e9297052a23b41ea883b1cf101d636f87eb00e9032e71d80ca87fb35c403843bd8dc61dcc0be83d486bf172c7ff85d285f70a0c54242f7802a2b3a173ce0f04110b7e10689bc84f708748c682cb067a069427741d38ba6074c257870929d109b66d88f29035d0936939827a80172fcc18d824d00160bea135c8312349004600888d083bb568c24c418f8dba45e2067d01b10c6033a093c873019f30dc14a8e0e81871f6c44d83bd1121013618c82b08013002453580c315620b9c0268aab019e001c53e89ab0dbe07a45598d2f03ba2ab43ec826d07fa216c1ec83e504a607c44bc841d1c5a10d416f8b4d052e0d7c14e84050ca2150c601812d082a063c00981ed02f207ac291812704d60e9216fc04d01862ac455580cf001229ac0038a7d03d22acc0ee826d135634bc1fe885b07ca094c4bc8435155a0bdc16f44358d1a3fec43d42df883a1dd40268aab019e002453580c31562001c53e81e903ba2ab43d289ab04da34bc55983fd10b60f940f882df086a167431f829d080a19442a1812d082a47847d89416883b26ac13680c315621db40268aab019e0024535800714fa07a46978ab307fa216c1f281f107b2077455687d90dbe45cc3bf8781013e22ec18991a9053a19442a18c03082a3a9c0c781ed03d6121408484e10e7d0ff606182df086a00245358ab1009a2aac1fe911f02922aa21fec00914d6030c558876d009a2aac067800714fa07a455986df03ba2ab43ec878b0efe0b7c3c088bb013e45cc42b826d1a5e26ac0f981f1110e242c1af829d0ca2150c60184151d4e07b469e81eb043a085c084824710990d7e0048a6b01862ac40268aab019e001c53e81e903ba2ab455982f78b52100c78e42df84da013455580cf001229ac0618ab10eda001c53e81e91a5e2acc4d5900910b221746f882ad03e2142414e426d809a2aac067800914d6030c558800714fa07a40ee8aad0fb21b7c28d86591fa22164554878b0e8217aa0eec0c31562431c0ee8ab30d1a030c558800914d637dc8db8d2f135626120eecab31892030c5588ab30b5200245358df71a5e26ac0ee82ff03e2196435f41e9885638920eecab3236e0b7a067c04d155609b404980cf05ee2acc0ee87eb04962d720eec04d1556033c3a382f7001229ac0618ab10eda09b455986ab000e29f454d81dd03d2024c33d87eb262e4c2425982352126178445c8a8d0b020e74ac28e4718fa4a5c92042f790ee1ab4067867b009a2aac43d82e38f860952067c26d03d2025433d82e701862ac43b6804d155600245358aaf13562aa40038a7d05c6087436f80cf15661ab47e89001223e34bc43d835f04a61f0c3e5891f05ee095c8ed823507b24bd40c740cf9552030c558800914d60b8c10e8251000e29f413680930cf6013455586ab0fc22a6c55680cf265212cc85c42e3801229ac0618ab1000e29f4554826d0eda013455589ab14ae0b8c55986ab0fc22a6c556911f0f1a21843c683131a9e216c32a865907b207cc0d78e33126e0ca42348e19042e1c144d042e3801229ac0618ab1000e29f4554826d03d2025433d804d155621dc356887b06be1f0c3e58aad061a1d344e08edb252e063a136c67b04da2acc359854305c62aa41afc0c31562002453589ab10fe21ec16a911f1fa234bc0f8832798920a72171c26d0d6615ac0268aab012e4a52136c04d155609b40e287f704aa030c558800914d6001c0268aab04da07143fb842d018629f43f088910b461b7c14b91731a92509c9b2818d0a66505a136c04d15561ab44ba814d0ace0394067c04d1556092c8ec40c3809a2aac067835f153646f413686df05c61acc268856b01864a4a171c04d1556002413682e7019e0d7c54d91bd15660ff41fc842903ba079c7199189107a0c9c7fe83a484db013455580cf06be2a6c8de8ab305c60b9c557800914d609b43e186df06260e046be8a7d07f2021c20e809503ba09ac0c7441d809a0394555426d86be2a6c0268aab019e46f455982e310f5)) (q (ReplayFast.packedGroup 6 0x1fa07bc147016603740168009029603dc33e831b112a20da0a5cac312ca2aea07bc1470fb6037401680090c8a00b4004861902d2052c5618abb0d9a03da0a5c6190cbe2e541d68836828f02cc45187db179e2324960814c828b0b4c3ea407f835e07c44738971053e090c6308c150aaa1f54324807f1a0a0de41c3811a826b1b3c3688724824b000c46640dd824a03743ed87a10db61dfc04f802d0856228c4528bb11ada104c3eb4125824a1f6c5a8412581661b6c3ed87a10efe0374016856312ea47848944111800600b40048aa30b16232c5668f170c2903763d088b0811f0ca4245408b8f02027c3bf40758faa098c4bd4061954a4d2c2f0401d8c1213e200cc3831ad500568de81de8007049400a811100061d9c3a78761003201d400e8061011e037203ac111002a21dc00c897f024a000c3a787671142022c141814b028a32a403a917d1eb901d643b897f00ea03740168009026a051c51f413599d604d4649414b98660c2a00cc01900290516045814500c1000e45094151772000a0a2c08f04ed000e00180758cf63af2001c87712fe4714001806122ea0e7c0a288a100ea3d4406e863f028e324c51f414799d611520a2c87712fe4714450808b05063d74365875522f9049600a88a1005a21dc088905f1f5a25fc00181c300c1000e047800315162c7c51e40158222005409284d701160a0c1cf8bc51d5617640304125822204940a2814700c204440478a8b002a022c241414781160a0ca1f8c59210d037606e888901160a0c4598f5c828b049406e801501163cbc141412581160a0c300812510a6374a092c4f10c02022c1418145024a06ac843414580c2023c3de4111822205140a581471c260ebc30381ab13d2464c03081bd04262afc55a878d0a7239643658e5f0011084e00a808b0506106c19d801501160a0c20d831b1c260ebc0a38607035627a48c98f9b0666258452e41478666051a0a5c145002a022c0a589f9073e0e54446414b828a181c7098f7507be39920a2c60701160a0c45094231bba3904288837b003229a452a8a9d1cce4932088c4cb01160a0c08885cd1afa0052088c3332546181c709804b01160a0c2eb8061028a04440a5802d0012508c3229024829701840458283002a3e6c089814b076d051604582831ea627e44508144841300b400441c381161d6c1b141bd986a497426088f916d506b61a78212832322fc321861a831317c447c85f4830720ec1ff4147811644ca092c39f17250446303875b09f1034e6f88926819728dc6c28a54814b29a46c28a38811704447448009014a018404789a304d2294c04580d3151e032c533915906260df41f383e51a8e2e347e8805d10c9034e0458717014a0184047811104d21b6c0698125002a051c3e187c50f022a4c14a8dc7045a3b4a092c08b0e2e0294030808f022209a40928188828f0294030808f02223a24748408b814a0184047811104d22a445a184d702220294030808f15222d0c08880a500c2023c5488a8f04d2022c049824b028e2a2c74486df001200543a787370f8647d20a3c6df02220294030808f1d1200247148d4925ea1f6409ccaf30f1a2a4a045c6df02223a243a7808b0dbe0a5c8b981c3284d032e0528061011e04441348e89064a0fcc7548c3129d63a3c09c8fdf035a063407840a59b16044445380a5161e2bc40a881b11d12051c065883f1c520f543b78f4b1d12005478e8cf8828f2bc445380a503622c3c225883d037a1dbc1e982eb032208240c180950ad615a40a341838ede044474487f912a2060a104c111037a2bc445380a503622c3c3b783d3032210547448f1d002a1f0c44241918fe206420decaf1114e02940888881161e05441948869078e141c289878883170b846fe83d2830720f4840415190760ef20a3c5f10bf2181464441118b3a044410487c3028e054408381831d722cdc00a4151828e0f2476f86e3079a05443c3847f0316459c36b418b828e3b7c1e686e302a21e1c23f850d09fe0f04192816906be0024088863f0cee111478e861a82a30f240a38edf079a05448b38af10f16357403041519dbe0c940a381510ba6172c0d68ffe82a31e2c25184a702a22bc40888209031606f47818b2883170184579800882a308240a3806b02f21f7495187c0828f08241e482b91dbe0c940a3876f07a6487c0a884a3282d05462e985cb03723ffa0a3c3c904120ae476f814703160544244415782ae406a0a8c4a302a201c20c5c3c904120ae41e081471dbe0c94686860b03160f0c14a82970ef601c425185df0b9a15a47048f6710261cb43fc43c38dc60f4c3c38b5908fe172a1e0c44915fd062e80d901302af219c72e8e0e828f181c1e48209028e0ae2088c2090792165c088815702fa0ae20abc5970bfa051e24f8ece822304442cb82090792051c038843702ae062c15cc3291a4a35220c5c14700e23b7c251850d0982177a0abc0c51dbe1b8c286906e828f04442cb85fd07920a540a385cb1bc211340a8c83b065211fca1c41478792165c2fe8111028e100414a806f02a244b41948aff0ced05461e485970bfa04440a38401052a01bc1e183d70ced051e14a83cf07a620ec194943915fe12140c541118b2e17f410483c90ed6055c3b792b51b4235241e9811100e22bc415c81470782174416789470c4a2d4c0a894ac8783) (q (ReplayFast.packedGroup 6 0x18246e244dd8c0614e40b38b570012323465984f4898b14543bf42e984021d9418682e909ba1f8c04144b58eca0c3404b857b12b21372075ce9b025a2b5421b85830f8a339c3e686a101d5102e0c0800881d7424c677858305220e0408b88e316e2555c075415d809212840ae80c68717162c8fa85a9226248bc6738954860317ec861930b099231cc02584f50a6e15742bf4273865a0e2c20542719d36084c1bf81ce803b1d7c0a48049003900ee1c0859d0bf611543af84b50dba51cc2f98ae5098a147c25683432186035c1388209007607142d18eff060214fc139871508ba083487d46298a0e0f42312c1070b31188e37084cf1c52123230cc67b0b31185e250812b02bb07ec0ae4611878221fa181c7470db21f9412483030e7a20a426a870a8c1f1b74253870a8c171b643a38e6283a703fc0e945fd8ad217f2207c5970bf612b48618ecf081e071c03785a2828738a40a146078a7256a2302c68105f9180633d919e8bfb158403845f997e60a722f5c5490a8e004a2ecc86d10d615845c045cf8cae32aa2e6c3ff289600222e2c60917e911ee06d84cc88f32a948498a9683c719ec0f142f18f161c7a172c11f009215b45344241897608ee49f894305b2090413141e38c96161480a41718e161c4c3af89dc82df00b4538817114ea08245798793028a217415682e50bae266c0d1816f0d06078c51c82f103e208ec417893f053a000c36487fd023e29bc122834685e3078c51c816f0cf605c453a82e5217e299421588971c5209be23d8eb883c705bc33d8a7102e229d41098209028a2174579878b03c629b436d82e5070e08ec0d281a10d6204ec53381091c52532c60f423b841205bc3418a7102e205140d18a7515e61e4c42e82ad03c629b436d899b0baa07c4324829d1e3608d4122823b14de293c3f58f6c82df08245388171028a084c0d18a7515e61e4c42e82ad0f16078c53686db05ca266c6d886c30baa07c40d7864902de0a2441782c3070e071478d8245047629bc527826f1c4905be10481c102de3ae472a42e5933608245348ec71b0a41d40168a7102e229d40a28af31b6221741568a0c83c708240b88e5914e905c61788479113a0c440b88dcd230e0fe41e8889111260b940f188de88f305c444e82091c363a54533917d1c090bc644e8209040a0bc431f8a670b0a16d42478b7f0f521b6c4de8b8107f22d0490d4459862237341fc845882e310ac7a38a651b9a05c4215842f113a2dfc75c865c82e3082444e899b10ee29b47a88e1b181218fc534897f1d8e186430a8b19106e05c423c41838db2060a17cc2491fb104d6418813481a319f4068417b82f60be202ac05700a902f641a80bc8a47133c29144e58d0e13921a8c6e306a100e62fd803884e71d7c13941d38b3a074a2e1c6db1e59132e41d84ca8b63227447f44a3913a128a2d6c06b2779168e30886768b3f1844359459b8c2219ca0c6c611031914663088518801318ec00445998c6e0022083c107001105fe0bf80088ae7198c004456b8cce00222b4c66b0011159e3158008830306040044187830e00222b2c6650011142e28580088ac319a400445498d46002228ac5150011151e34f80088a2f145c004450f8a1e0022243c487001114e62cf8008887316640044135906604d2068c64101a108e6011882c80ab015421c402180421b9a007c00f047109d613a833e8a130e0428445238dc61d8a289d205102114463258b82807f1d4c01f41bd8c4e376201cc03903790bd63b2875084e709cc17a44f9931a3e3a0edc86303b513ce1d394868577166c15d44f19f7e0aca270d3410505074e20781d289af008c2d844d1829213e2235c46b2279031e3af80c681071d4c04144cd804e1e7a265c6d913f912e6037958081fb182407e43998e960e6225bc6e125e912d62cb92fe8947102425a448ba43e1ce2244c89d202d121636f8e3489071d7caa6447f872239f223ec6df242d119636f942688ab165c2e2444d8cda44120d3c7ad034d0e7e016839e88971b642324449a5360a0a222d43b035510de72b82768867500417d441da71a0bda209cead0665102e78f834e87ff18d400443df8c7a00221ebc565095a18242ce8ecf0f6d0f36a958ac887930c1441443c7820242ba1e1c3871489000e00188bc8783000c46543bd800621ba1d7c00312d90436001810c874b000c77e4105800604121cfc003115d0e560018e7486fb000c9bc43798006507a1b1c003273d0d7e0018f76869f000c52f4333800626ea185c0030c1d0bae00183a485a7000c56342b9800622b2159c00315990a0e0018aa284ef000c54a4213800629ca0e7c0031491070e0018ac08357000c55c414d80061da205ec6150c3a073c05e41458c8a29d2088c4b7028a555207bc24318c230542aa87d4818705cc30d402d8006030c016807f159a03dc3c580031e2e216207bc0c300fe02cc3ed88a3198603dc87a811109fe15eca9191830f0a0acc009414789fe185207bc0c300fe02cc3ed88a3022213fc8c189752585030e3ed80c311361e8c8a48cd108162e044488531220503760ac8c1480ff330c0a380b301ba00b4004807f133e2a1c53d8a8114fe162c33e86cd106e2bcc6d88313172a1e5c2ea407f828e02cc06e802d001221dc3fd80f7106a162c2c98591134e2a9454f8a9d15e642fc5ca8797055a) (ReplayFast.packedGroup 6 0x1d4c08f8f911e7a0a0c0098cd503f2035c56d81e502b611840ef83f9083a129662982fa86973d4433684370ac2161403680570426070c25284c5069647f422244c580ae0bec7dc841c894b0fe471044498a1e3e9a218c2952872141c2b3941687db145428343eb8cae194c1f7825912490fa636c8d90875f0a5c3f98780870333ec43d845710f90d9605b861c82070c1c1fa829502050b068b986df0efe145428b850f0a0e004c94b808e850b0ca4a5f41b98f9a21020a9ccfb1892210443d40f399f6312443d87cb076103ae36f87ed09890256142877e80af000c138802902a6020c1c0811f0ea6012404a8a6502de29dc7638057086e03f4304852f10f5015e1c082710006054c08f8ec702de29dc02b8a751336195417e409581d6000c0a9802904e2020e0418095096903ae1c081b904e1015e079838102de29dc13882c115aa03ac02b8c5302c2112202bca7710aa015c4928cfb189246dc13040eb8582000c1c0816f14ee09c40a98437023e03ac534405787d6015c1f642c180060e04014837b075d054e1c0816f14ee29bc0a98ad5204e0b0422283e918210b061c0816f14ee054c81380f307b209c41bd82c106ca01c40fd843110fa105415c846088630b041b28071070205bc53b8153204e03cc1ec88db1b2e15a21b2c6db070205bc53b8153204e29bc4cd8c61203a21ec43e836508461c8c39383c505221b4c25982b1015a1294286848d1c5210c424342c180060e040b78a7702a6409c07983d900520c1c11382c1052a540a0a9c38114de000c1c0816f14ee03cc1bd82710ff600a40968153088a0ebc53a8d3f189240742f183d7086d178e131896f051219544cc82ad006e1e6c85f845b876249ca0a9c003070205bc53b80f306f61fec4cd802902a610dc1d78a7505ae19544cc8df31a7e31243cc8289035e0dfe1f1803682a70e040b78a7701e609c44cd8029025a1ee453a857f05ae37cc69f8c4905120dfc0a987c324de0fa61b2887c86ff21645ad865b055210120a9c439133604b442b87990b7e06bc33d8ec7032a0f8c2ff8a6505ca1b8c0a942e58efe4344142c50f00e103ce1c0899b02de29dc14282e501e611141bf8a6f08b6409a1bfc3e905ca0a140018381005209c40b78a77009203f4304811f14d2314c532837f0a5f1f0c36f87810efe0a5465980710a5e13f21f4c0f3088a0b9414283811336000c0b78a7707d21d34537845b8f9e1ee453a885b10ba31243cc865b102d0fa61728381000605bc53b8753204d03ce1728003070205bc53b80f30eb21d1c81340f3850a0b941c0816f14ee03cc0a4902681e709c414280290c1e000c079859d05ca1f0c1c0816f14ee0dec1868827105222a42b78a7510ba18fc2e9894b095e29a47638e4f0c690dfe1cc808285cb0a141c0816f14ee00a45758a6505ca29d41fc887306cf365c2b242e58702000c0b78a7715d62994142899b005209c4096825110aa216c42e887d199a21ec624852b0c7e051432d8421251a19ec35b84050b0e1e642cc8a71088a061c3ee86db01150a161c083e9000605bc53b8271050a409c08f85e2850b0a141c0837f14ea05bc53b8aeb14ca0fe401482711b2e116c17280710702000c0b78a7715d629941fc837b19c63cca142c38102de29dc6cb827100520e041bf8a7502de29dc5758a6503f60d9c2f1828500e2116e2b08d40850b09c4001848306f6000c138802907020fe4436845b0092047c1428a6f22fa327a1b3c3e90bc6175c56a838102de29dc67d91b718920a445b8836714de409c43e8365068d0d9e3a9800281d73b1c7ee80eb06ce220a2f1c3e9070229a40b78a771d8e03ac43d44dd92a6384414e43e9886e000c1c0802906f60ebc8b08a74875f0c340b78a7711523a2c2ec8fb914c90dfe8b08436857b21ec66f86be850f1084211840480530dec001827106fe00a4186816780921d9493282bd050d005600a83e9038500a60b3837f005208241098313088a1374ac9889d086e0ebc2c28db3038513760b3837f005208240dfc2d3088a3964159402980060dfc2228167083a06fc109837b15e200a407e84370bc615a426e45e386260ccc3c585850d0219046d981c3023e0a0c58a8b0d071e20da26ec0fd03f6012407785e30c0614e431e84dd262217bc2cc45e385f6169e6298282866b07ec172c56901dd06fe159821306661e2c88f885b13323f44697805d066a24ec70c4167825a0dfc222878b00060e0456a816f14ee266c0b38a751c4e047c5348ec71a9e21fc32d865906ce108421183970bc6216c1548fba82cf000c1c0837f088a2bc401481fb01fa10dc0b381b90ad203bc53241b9800605bc53b8aeb18a6409c08f844882cf05bc53b85a714de1d4c17240ef830206fc24380ef0a2e002200dc603009218f432e81670026006c0dc8ea08cbb048431ec6031d4518ee024875f1bc918de5798208881b2f4420683bc86ff000c31b821306fe073c024875f05ba10dc3d4878b13320aca31bd14507023a6c3c5800301fa10dc3d4899914e918d66078c53082a299494b845c8c57236c1ff850f170116ee0c085988b0f1a34345887910164e4c86e85bb02f515fe34086450fcd134628783fe83d71034095416b824207e40b581d70a9207aa16ec60905ba13422bdc7c50e4220dc61185870b0616242a9868d0481157623385b889eb)))) (q (q (ReplayFast.packedGroup 6 0x113401c8090824f027c383809f024e05463a986df09f1049e3409486813f01e41fc809f0aca10e41eb85bb2539027e014841307f20b9c6cb8baf0f860b5420a8879019e049c2ce929d0f1606540a8809f080220fc0be83110f8a52cc3668dad00ca49f452395a30ce105f654f858b28c1027e1fc8127019e4a740a8859d0e22461c1e8809f07fe05f2388c32909863272173ce1b07f217ec17388630d02158a384c41b07351c1e6cb8baf10f235f427b47018c4e5132373ca45148647f451c40178726005a355c4091ad11a4e537917d204e1c8c19d8c2303aa19da347ca7123fa2afa2d9c85501c23e5c19f82a907dd04d6349864d0c4a0c4c41b910f0d9e04d410f8791067a0d047cb86f507b616cc15886ab11e6252434780c88dc3161471846dd822e45322a0ceb70a811b5e36a86c785b2183235cc31301a230ba359c68316921b0a306c8e9053a046c30646af846a36d21aec24324a90d5e6a3835d106d046632081a30b6a19f48b890a302320d5a26bc4d704d60d0233fc8b3106d10de33f84368d5b1b6c3f5844b0f020b845ae46ab962a16142da8495223a22d405846a38c82155e34085852012170408c85b50c2a16a4880846d12310c0e091830323d101d62ab80748d431b3469f910f106e11c414e4033906a263c01941198ca60462058c5850b6e02c487c469f88e220da33bc5c713a919ce16483b686d33044366887d06d215ea0a0cfaf01e703cc36140258b0638440a04023804e008c01292491335104e209899a8cd72f744d34669984a15a42b0913b1c41199e66e863f1fce21d2326c5850c9a4f8a332cf0523521942331d1a9124d19868e68a808cbf132461c465d950626dc771831b1e0a171c41b463d853a0a240f884ef092e36b231ac583028118962c28f24812b2bc404a460f888e20da2f8c4870c4916c636d8d450b3a383c1a2c6db0f5221cc1ec9291095e174c06b8344809b0c5c0264211862a15e40b68913042207ca2d2ceb90be21304047459f8626351c41b859301bb090406e45678a2e0ffa2b1c87f10f610543e18126801b003423985a4812f025c2cf452f8a1e002402bc057030e1f72200ca7710be29a2173c52f08020b9a297d29d00d60b9a286ce4b0a3113de51d8d8514f513d628c878889b719f43408aa689a3165c85744b59dbe41ea053c0290812029c439444587d2182c2578e0f26b90d16389820d068910de341829c883b17ec2ee41d380de01b494e8af10dbe0fe4224403f83a61ee4336806d06be4a74ac9845307f20bdc1b182fb007e13d41db41d38cda01bc0e98409072603fc4c18ed887372ebc21c856507362e0443f867b09a10e6e1cd887e87ff127c49143d78aca21cc21c929d0f5e060420585630a2e141c26d439b975e19ec2b284390b320ffc94e851702fd0d2e28a83fe860f1b643a2839a84ff073c7d7821284e3331c2f842338eca09fa0dfc83b0dc6471a053c01f069e0e0c0e78bc3014d02a60458aec81430fcc07591730a0e004c0c38bec80af056c083402980ae02841e0800301520c34014827106f6020c3b282e9040228d441494cf0ade093c36d823324ce393c799415b8a2e1b8c3bf40a1800602a41868057042600a4138837b01061d9417482010142031c51a8829118e533c45484b50afa0acc00d9267186e050e00382fa80371d9424183d700e207ec00d40c783f21972054c03f00ae02a417b80c704120acc21b864b0426050c35840c784e2000c30485dd00ae02a417b8209007e06fa054c057007e0acc00180290152031c3af86db183e195421b40c782b6015c01f887704e2031c00140a982b6015c01f887704e2000c05480c7818e0df2054c15b007e015c0148271000602a4063c11f078102a636d875f183e120c15982d310ee0124109837b03861f146b282fb10fa105415c83c10d02180c18381fb018e01c405483378a1e4e8a183c46107ee13da0adc05705a609c4001815b023e075e61181c282b7015c01f82b305a621dc1388003009200a41bd815b0c120074222837d0f1a1d4c7c8838910b218fc322843901d616640eb801282b7015c141803f0566084c21b85830caa16dc0a1c33710b900fe014815b170221cc02b8271005200fc2d8841d0aca1a0431f81610506162c8478d7d082a0bec69d8156807f056c02b8143007e10720a1cb81077900fe21b852f088a056c02b800304e2084c189837b069600fc30183070cf6050a183c00302b615a4038837b04e20124183852f007e047c286860302d600a443b8b8100ae0e942b383d51c96004a01fc00302b615a4038830710ee14bc5c082710052012402b837b078200fc1d2850d0bdf0f54725843087ab20ec371810707a9159e2b48071012e109c218883b255100fe02487531f221b7c0759511002600fc6a6434b8b0a166c6d981fb0376070c56d811f069514be0ad8b8100ae000c138837b090601c40fd88db0ad206ec7378adb0c060d2e08490750505056e1a5815b113a107402b852f0cf61a041e085378a721342297c0570696056c014889d1a820e92286c8c72a1513de30180491a4218f21a5c15b113a107402b80030052084c189866d0ac214dc29d84370b0a0d2c0e18db3035613163af8dc28697015c340843704e2000c0248753023e13dc14184b32125056e02b800304e201241bd8f510c7e19b429d84370696) (ReplayFast.packedGroup 6 0x396a010c02900b600cc09691b705ce421c528802114c90b9e1cd841b02c20e6c17385652912521c0e98b8101fa4a72173c029004637343408153083629ec2c586dd0c1d00ae0158aa080b700cc01a805b156e00cc2f7807d80fa0584067c6a3152501f65388aa11b2e162c3478e1117ca1c5c284892680b700cc03e82e7019e01f452c8385135e0e9c019812d295e29b402d80cb05460a945478ab507861f146408c61047e20c436984410842108c1e295470d8e0a2449085b280b70e9c02d80a5151d016e6cb87c300b5033e019807d019e0b9c01440cf80fa00cc06782e787f2480c8888af129d6260420a8507175e06ce1ea8e4a819f00cc03e83a7025a06cc06582a3054a033a0c5c18b149d033e01191b719f631240678289053a1a4c490827a854b2bc436f8d4101d61584218807085470fe419a427b8626443c2389547106e16cc22341b3874e04b49508d97014a1f0c02d80cf94a60084533405b975e105434083f90ac6033c3d882a2804333ec42a83131f2a0874165828923b6069449083ef054a016c010407d8bde0e9c01980a500fa09a20bac5390bd60d2a052c681036501f61fc80cb0d02158c07e8af080ab14e43394033806601f402a8a5d15060c6c20d90871afa1c04a08868103122afa02ac03300fa05d402a8a7f08360cec55a8d7d175e06249a4405580fa3c240198175014a412c02a852315d635fc1db831b0836314c61f800b037224f40858a55088e08dc34f40559e12412c2eb827b0d021a34345853903121cac02a90df1f6a35fc1db831b08362bac005829d14b608dc08584710c1d09ee35a8d7d0366521c0c4c5390dbe20fc61a8fcf0a2e133c31184e9031106ce3208c490365029603e8f09006605d467d839b236e312420d829d133e294451d827b291229ec7858b1f1d6616342c780a484f710242cb827b18560f1c94e427b8b2e521c0c3c6df007220fa0bacf091b9a421c53f899f14ca294451d8da71ace37b48db8cfb051205d414e40ab8b0a19045e040a5846e0b62043c597162d00ce052827b00661a0416d403380fa09ec1eb80a500fa09ec34380331d8e4d241768a8a8067029403e868105d63c2482583a710aa0b9c01994af148629b452c80872156343c55a82a900d2061a019c2e7014a01f434082eb1e1200cc51c8a37062608740438ee50dcd00ce17380a500fa1a0429c868b0d1a0bac784904b0cf633ec14883eb130e1a4c043919f006602ac31f859887d7029403e868d0d020bac784904b149e0c4c350808714b50b9e052807d04f61a041758a6714a60c4c043902d152222cc684427b814a1a0406540a580fa029417382db04f60f5e55b8a5d152629c44c38a4685b70fe41928669080215a42b08071052a4aa474784431e1d09ee052807d1e12412c13d82db07ae28fc0128a4287af33ac52a8a69130e2a7216dc07d014a3c241fc82db04f50f0e55a87c51af1062e8138d0914dd061e1f58c92810f14e41fc8f090dbe021c1eb818b1d821fbc62785eb030e1cb404742db85d63c24825887b10fe308c8db87c3082a062c32f869314b62ad410e8c051489062e12582db28c6062a13dcdef20962a3c5338a53147a45641898ded1e0a46dc13d815285cf01f405283a710fe10541b4870905ce2a4a1b4c32515da4aa47ef847685cf3c2495085a910fe412c3848a8f14ce294c51e915902a6108c1898ded04f70a240bac44704f5029606580a5148e36141738aa08197159420040a580f201f42d583f90ac61e2c1738153019624d40528095013f290c6c28a9c812b08747b995a31c3101f6388807d013e05d404a8ab71526291c3138a8308360e1c340868b03c22afc366865c812b05d4388807d013e1a041b4852315d63ed43e18095268d0da63888175013e1a0403e825103c21a3434583690c7a01547da83c28c7b29e47da8a9086d31a2c34685390e56015486f829104c2242c47a82079f6a35fc1db831b0836081a02acbfb14fe28ec54087c50c6249bc02a85c70b9e18f20bac09f0e2205d20f0c09503921fbc2f541758e2a078203ec09f00520944388807d26e2148c86f8aeb187e46dc3e282911216078476393490d0e21e4545896b221e091a03ec09f0052104c3888dcd0e0e14e438f867b0d1a1a2c39581c906d21cdc86f869300fa0984662816911ea16640ba863f16291cde0148413156e29c455f85090d4101f601484131b9a0da4345868d21be1a4c042891715d621e43e2807d07762ad41ed910f05190da653f8a8315021f141b441c98a72072407280ab1e7e1cb628b83de8e572a4c53c8fb50ce62a4238fc7110e291c1e34087070e2b521c43d87c312711c4604f83a704d21c242f7434b869616640c380128e13190434090090aae06ce058887b11e206e204ac39108121b7c0d9898302b615a461a93b70129148ea44939889e72bac27988792671123629c85170a461232339cd7d0cf619ca2f7c5ef0803121c20045ef87f215a42b08af100e20a542f7440187f221cc94e840b0a2e14543ba83290a0e461a1ebc539024f1b7c8b1883f099e062204fc1270aca027c1eb84010e221c24a4447118aca0f5c01484011b9a521c43d887f0ea61b7c2dd46199dde03522ddcd7d27fe264453d45678872159a200c4390bae17ec0a892d9290e0b3c30c43d788120e440df859d253a04045848b5482fb)) (q (ReplayFast.packedGroup 6 0x2a2406d8d8522260b64553919b0c92041457a8f1a80fb0084019807d149a36140be8aa680fb00cc20485ae806700cc01087a90db602949c881eb1a8218fc03e8a990b0a16d424789bd089e27742988e4b0b36141c8b3407d804200a453b80a514c600cc9c8807d138605842d88aa70f8605242208ac4814b01f401986db0f52008453b8313005203c454c80a5090609ec0a040a58b0a19042da848f1c7101f601986db0f5200a40108a77149a0b9c54c80cd01e236149c882eb251a0fe41a28e0f0cda0a542d68e4b0a0e14640ab818f1ca60adc22e403380422b2c55e8a77062600a44e1885500fa04b40198a99014a298c843821d0596433c19e80cf9f2e03a40e540a580422af403e8033153202940968acb14ee0c4c01489c3073a17bc5448cc50092033c553897f1732037c79b8ac50ea63e4408e81350f161e4427780eb105e03f40098e0d01ae07e41448adb0212442209ac3a90f4e201a08ec25105de1c3c932829b0df5033e0248a89198a0e741898acb157a270c29c8603023e2b14082927d0c621e3c27781f101fa035c7378163019e07b4084863f194e1b0c22b86c881fb2ed48d886ed0ab9033e024839d025a058c28e81091aea329c2cc84190cf60e5a019c0a50042032c21c8565272203f42e28032814b04b40108acb14ee0c4c01489c310aa02945319087043a0b2c19e81a5019e2a643128f970395033e0108a770626029453182cb0052087419e81a5025a270c2d58161154e136c2c59055106e447407686cf023902960108acb14ee0c4c01489c3014a2a642c292b70c82038435981a3019e04d455340cf825a270c2eb811f0c1a1bfc56240a5873a00847aa8161154e136c83a810901fa1824024816503da114c842407d80422af453b8a4d00fa02945319391130e032c54c40a580fa00845268acb157a29dc1898029138617bc5448ca5014a2a6469380e71a1e0f6c8d8826b019e041437780c1092a125c553897f17321c92067c0e7101e4662060c6df03921d4c2648549167d02960108a7715962af40148a4d00fa17bc5448ca504a20c4c4e18565014a2a9cab081130832105c1ba80c1019e2b14082873309dd033e38b81d30eee2e0465c81fe8183163c06c910707560302052c151089a04145c08cb880fb00845268abd14ee00a46c28faf154e2a642cb807d14c64e442fd812710a22b1203ec021154e0c4c5658abd138605442268ac5020a2e04366878b10e618fc35981a30b3d008603e80350052029403e812d004207ac0678a830e02106c2eb8d7d0d1a002c9d640cf804202940f58dcd0f5200a4067807d02e2421c9e58a5114ca267c13d88db0c7e2c5414c86610f8a08fc2208d0916421c9c3698423236e090214ccdcf091e12f49ef427b87b22e0419e84ab05bd07ae3d484010bfa15841e141718db6120c3af827a828317f446d40cf814a01f401084390aca41f2066c56501e2236c5c084af0a1e113a052c0a50282033a052c141019a421c010812b0d02308c0528a9082571b6c3d487451fc6373c80587ed095612844ee85190f0d033601086db0f5201f41ce814109061d7c024870b03d604ac30b84a111b607ec7629491019a18fc75086e10026392c5e08298805717fc0154141828200843d486db1b2e1f0c3c089dd095a26f20a0c0f1004101f60b8807d148e4dc4549802105ce29c4204814111b6297431f855705b60c1c541945b157d0b9e0738d27180a0f6419a42e38f86365a03ec07d0812008446d82e3006317f4acd822b0e0600c2171c02100fa1b6c3d481710d022ebc43d84150f8602a4173407d82e201f484380210f520b8c1cd85fd0ac20f0c291807d02e2421c01087a905c63c241cd85fd0ac20f0c5288a3b14ca18fc1a693cb0cc21f1411f87231062324a1e1c6db086214542d6439b91b610041ec843c869b421c303831105da10f49e58a6514760f6468780e7066b236c106863f069a26f2176c4010ad20a92171c02102e201f4843868110f61f0c7f180a5205905c601085c900421ea436d82ed05c612b40b887810f863b9c6cb84390aca18aa176c0210db61ea486284ad08aa113447d85650cde05c4686850c85c73e64010407d804201f4145c409013505063558c3508124cb411480f10b8648e203ec07d004203c40a0828b0bde13cc291428b8d021b846119460828303c436d87a90e8e182c0a0827b8bfa07ac46d41418db61ea43408d970dc21f0c3bf8e4709fe2e04145861481e31b6c3d4832a80fb008403e851f01e209ec1068227028103c6533902715d603c20a0c0290626008419e834107b2069446d863f0bfa365c3408141205909ee010875f201501f63d4874707d2182c222900b041a2fe4714831100fa00a4533867301e302942f78a6480fb23541ec88db0a7601c42b482e31b2d016ea7580f1045e1b8c03787870b36145a02ac4090202159494e403397024a72010c033006a016c0108ab700521c04541831b006601f40b08539152635f434686730e6d008601980350042016c53f841b006600a419d8ab5249e05841738054804300cc01a8020840f002c5754021804200cc096805b0052008c42a8207210e4e3c9e58a5114ca476c7728f971e6e551c0e5420780b600a46e6802105ce094401191b719f63c14144829d05222484478890b040e299413d8a7885cf1a045d78d7d014a) (q (ReplayFast.packedGroup 6 0x5ac627405b8066005419280a50cd2100416d88630ad20e4c888805b18d502960198325007e10241de82f7014702ac13b403f8066265c00b4033807e028c019889d06bd00ce051803f002a0bdc01987a9019a1a040538362806700fc17b80a3042600540d5809d05a600cc1b182830196162c68183c105060ccc05240a787f2158a052c1530dba111a051c03f0146029c051803f002a0bdc04e8118814700fc13b8213002a06ac05182090b0a04148fe81c2814700fc0d58277002a0d3c17b809d00660b4c14183c106c626e40e780a305460a9406f40a38b06190458c8147025500fe05280e1014a1ee4052811d014a00b405986e1014a22a401484db007e2af455389c314ee2a6418986410f46337413a8cd50162428c8bf9055074e064a01fc0b3014a028c01f40b38166100c05240b38052029405980150ff621545fd80e5157a29dc5318a99158a0c4c32686251a2649f437c40e5802a00a45fd80a501661fec42a86810d46421c5338a8f1166456437886f30626568c1b640e1915200545bf91491d762e02058c6e1002a00fc55e8aa7138629dc13c8a9914c62a2463a867d043a19043338cd501d203847e0919b10120e3a01fc015210e29ec01f8a78802b049c00a403f8d22190480485a9016223c426e4015802e00fc00a82f7014f081420683bd17020fe42988354802b00fc00a801707821b6c3d480a704ee0a0c7ee8ceb0212073c3af815d0e15029e078803e80fb005c20483bc807f005c0d5803f03861b3400a828300fa0bdc104815f0b16049204ccd7d05f501f643b8017007e070c00a828305a60f046fc85ef074900fe3a9801700fa0bdc09880a7009200fc3049047093e026407240a7802a0a0c0e78113026a159406580a7076e0bea09ac015229a0a0a098c07d002e0bdc3a9801507820a0c13b858319d617840e784b30092061409585ef094904ae25980170c8216d46be848f05f6177c1fc8bc0802b0054093c30d0eca22a460e829280a3039c64986530cae16e4602821f0a6a0144085813c823b22a42ec87bb183617f463b4015802e005420483bd05ee0b4c08e81c31b4617bc17b82fb02433ed40e1411d802e005420483bd05ee00f40f082e31271005600b8015006503ee0c09416806703ec00b803305ee0466169836303d61a0409581d681f7005c019834f03560bdc16980df002e0bdc019836301f609dc17686810b0a190413f86030992046462781211c5217d208cc6df0cbe0b840a3878881f7005c0d5834f05a6165c0b085fb024e037e0e187c51a1500ce00b803304ee0bdc10982d301be070c3e280fb1b2e07ac07e40fb802e0b4c17b81c3062606ac07d85ef01fb3ed417d40df8066005c109811f002e036613b81cf1f5e0302019c01705ee0b4c078815103861f141b3844d1702005c0d590c310e6123c3c58dac8043111c0f880d9043e0d0200bc0a501fa008444e86fd09460824019859b036e005c06f887712fe012c0358b670c7e1ea4082814d02320c4411e4119861619fc2da848f208d03f601080a509461bf4104839101fa166c01080a50dfa22745b38391091610b421780130856104441d85e91d72223a07ecb670dfa12240ed40a5804202941028119004205bc07e8273014a227413d8b7e81fb008407e80a4823322746e6842b08b103f644e90c081bf008444e80de814b0294010889d2b26037c0af80fd1b9a046455b40a580420294082c1df241a22743f586df12c50296010816f020a2adc18980a502332afc3668021113a21dcac980df12fe20da082c033014a03f60108bfb005205bc44e820910ee037c4bf815f1b9a19fc07e8a9d01a220da07ec6410c4a09d432081a3162a3ebcaa386b301fa315c54f86ff0c1903f61d8882f0c620f6c54040df981254040e28f44814b008403ec89d0ea61d22019d593004301f40198409004200c446d40218042037c5318385014a2b2c54c807d0066161432092b70b6a123c07e8ac5047e26f4106825b04ae00d41798a4d0b9e04c406d813706ea3264364831d0aea08e207eca990b0a1b9438b8119060e2a9a06fc07d051600ca052c07d0b9200ca03ec02115962af4019840900fa298c1c280a51532037c07e8ac5020a1b3411f878b1a1221cc3e187ff0c7e15840ad8257186a083437683f081fb00840198035149a1c5c06f80a515322af403e8a63070a2b2c4e182ed03122a24553897f17320c6c675811316463cdc2e78685206a4424148849116e2086c8468db681bf00840528a99157a01f45318385159600cc4e185850c824adc31285b5034600d424a8a4d0b9e036c06f8ac5020a18c429687910d061f4206fca4d1b0a2a9c54c85850b9e19040d18a63157a1c5c06f8a890636466c88986b308f61e9c4be40df86d2141c213824b090902960108abd006610240528565087221cc3c5810500aa159c4129324814b008455e807d14c60e145658033138602945628ee90d9a08fc68487c700f200d45448a4d06363ad478d8c991a8e12ec20c810b047502960108033081202942d78a4c814b00840198d85154e4a340c3407d804200cc204807d01be02941c884090bfa15a42b0822508fe0d6461a80352471037e2048565014b260c439878b020901f6019839100422b2c55e8409138601f454c85850c824adc2da80d7092a31ac01a8b33034620ec1928a4d29da) (ReplayFast.packedGroup 6 0x2adc3a68abd15760c3404c4031808a00c41cf8aca806300c4019911f1a2a011406489b70c8a1a047e885a903e2032e7ca8df105390326186874d0133365c5d7887915e619143c582bc81132a842c5869123ea2f9489885a9124d00c600a8045006614247ca80990e2e1a046be80c900622a92028c08f002500c600a868115921d34010805109f20224365803081932ebc340858b22e22f94052c00d07150266022801515921e2c340830d0e9a365c3e188290ade014600a802100f2292c6c286bf154a18fc4ae8b850bf61502022c033008a2af40288083802a2bcc55d4051802a2aec36f878b156e1f643bf84ff1a2a26bc38b86450d02365c8bb8baf0c3616a444381cd0ae2249a022c015006601445688af3002a2b445318acb1dba447c4e18d1503e2230c129891f035e08748698045080637b45538639017101460288af3002a01440198a61285a563437a88311066123c16580d70e2e00842ce86811f2a32fc2e040518066008c02887990f2e345428481f11f2a0a743228df080a300540118717285a0c4c7ca908706da1a04294852b212e1702019c0150e2e00842d58a75133629b453b805104a2020c6a7878d10b606a467d86591892029401982a9126a3862041c05114ee020c538874d04a20c3404c40a78aaa249a04cc015004210e45388a6d133629d438b809910b2216c31f81a90cb23124052829b055241cc3788a6510661f644e091a9058201c432881810816105404ec775282d020e538809d002a020c53a40a583e21a74484831b083635fc8d48699048d027600a8051061a1d3453b8a6d133629d43c587971b5615bc0a2868110ba35f436281a10ba9014653680210b56014400a8a751a9e1e3442d81a9133629dc67d8659236e312484382910d3a24dc1548e1880a300540108051087229c45278a77133629d438b809910b2216c31f83d90352421c532865918921a7415490010ca21f6420a82c11c5a06048c8840a813329c438b878b0fb20b045328dcd08361992028c01514ea0144041c14510b1014600a8a6d14ee266c53a879700a2217484385d500a71a046d84051802a0512012c29702e9008600a802104ee06ac1598025133a0b4a019c29d0372014c8774021802a00940108033152e1ef410486450fd100ce00a8025004200cc4d78abb26aa29b455b8ab5058a422c58a885d057e09f40f9807304120142039c58506ad014600a8ab7157621644d781f104ce24fc55e922720120cec8db928f05a20d1a019c02500a200a40194051804a020c0108029002a2b244df8051041201ca010c01500422a5c5478a67004a2a4c4d18d4f0cb2191432d82091532447c8db81f10a120c9a010c025004229b400a8abb26aa2adc8148115211637dc15f86df01322af416681e90fd6078a04cd1b7201233ec94740218052008401280338066020a010c029002a009456489bf01060144104802080a3443c2c28641256e193431281a3162a16d41a486bd092a36dc89282b107b623cc4a480c8804300540128083221e2b244df8215236e00fc1898c4919f60a742388f372a8e20dc01080508107005453a899d14e101ce00a8bfb1fe62b44561926f10fa3f2c43d86cd03aa154c33b4051802a26fc5648ad114960c4c08f883714c250b403d9125219e033c16540258052009413b801500e6070c1598655042606ac041834f0eca0c3402881cf05d202740248201073a28d44149265299e499c2b78f3303da1b22028c1ab01ce014400a82b30caa21741f2908b035646c404c40838d9a19547b5821d1f8220d418b8319211613342da407380e6084a03fc3c119d60a0a03cc09d010501ce0d58403002a0c4c15986550506160c8d6403f802a2b4462489bf269618d455240258052009454787fb002a2a5c5338d2f1fa2268c88f81f1123607cc46281af000e29e41348a5322b2434c0228ded0c721bcc2d08078804b00543fd80a5004a26bc55d93552116217442c83e500fe221c55e90bd0a5249cc8048df1153a16f420180e7156a40741d84025814a009401680a70067447c0198b8700e600fa019c833106a00ca053c015137e2b4456186cd221e37cc18986a1106e49f43468f812012119c7948657035d009601680a5014e0094003911f00e6100c065407390621b4403940cb802a30bc41b940514f6161442c80b38f1602c63ec82c0804b029c5c38403002a2b449a58025154901ce367807309ad029e18980a5802a29d44cc801514ea19540168a771be2217453687992012266c3fd84e514d2100c5378df3102e0a241bf409d861a0e740b340998b1213342de4033a21e20dc88f908b006501f62c6858f00f301740d7893b053e016e24c90b280af0604716805680ab1b340328f95102d00fe887911f2116537c0d78467106e00ce18c84cd2a3e1bca00bc413105500560198015007e1ee400b82f700b60f0434080550aca134202dc033002a00fc3dc801705ee01e404c403f8f7201f2018d5a30ddd00560198409002a236c0188033002a016c01f82f70d02029404c405b8812362403e4015807e09dc0198409035602741de82f700b6043417d8fb9014e36cc0e18015078202c200ac539002902c6019803f08120ef402d83a4814f102404e83bd05ee0b4c2c085830506048400ac669002a1b7c0c48281072620fc4318c351f9e12340ad84e909da))))) (q (q (q (ReplayFast.packedGroup 6 0xc4c41b86cb0c72015c21a80cd0d1614242f640cd90f61f0c05685170f120f7c14b85ea81631a0432284350b8102764d99347153e36c47e8911f0b5200cc6d8911f1fa20186418807c806744c47704011802a1fec01180210b5629d45618ad10d9a01946f980610bae165c04e883501620e9c0198f0504c2015c0088dad08de165405a80bb067e329c1ec841507a602b414b8517019717ac1ef4011802a1b340328df3106a3c14131896f04c240cc49288e524fa26fc3ce8059239e14941f7833f016a18bc008847524e61afc60b80c9825e21e465340339be61b340328c49006502c600a8ac3013a20d493e8df30d9a01945438c3f04c2021447a8917288e35fc1db8baf014b090c2af40338b2200ca04ec01523fa2b0a030c01515a237cc3668065137e2a94030858d0b1e38440ac80979d663052030c6cd106e447418c801515a226fc55280612262127204ac68f0f1a301a03dc697084621fa02fc05f07c60e8a02fd0730d9a019440b8045883645ba019c0150d9a26fc131829112de013441b927d0af2085ca8d8b5a805f0c4c5da81a50679008e00a8023005e1fac36f8209157619140b78859000e1e2c6eb8a7f03d245cc27f867b038a18542c58a9c804700bc10480331cb200bc01080230dbe255c00a87eb0dbe0824552917109663272011c0150066008c017816f041200842d58a610fd60114ac68f731062017c5c286af0cbd017e00a8717154a19f48b883a92b4611aa022c01502de1fac36f942d04121e2c07c878109fe0114170865e808b0054552858b0cfa45c488e86150c3e191c81c84ef0c72545c14f4033806600bc0b78209000e447c68a802d00462a0c3228af30f161e5c8b980f9035e07a427f88ef0cf6071430d80bd15421acc81c817280670054017802d159100be0178033002a1fec10a4033805e00cc010809700be01ec0038df7008901ee019802f00be01ec128878d1a9e196432d8cc91bee094c0f8891f02f6203435b815280f7017c04b802f0066008403d8df7012a011653f8d2f236e159c194809d0b5221fc20a810707a20f6442e885b0cb21e2c94781c10089027633d8c7326910256019802f00be37dc03d80970f1a3f44902885b07ce07cc49b8fd1004210e42d585671c32033404e8da680bf008404b8095002a1d4c0a88567154a4d2c607887b082a1f0c02f944705821824024839d06520ad41c485f0812b00549cd8097004210e42b38095154a02762fd9162812b005404b8abb210e00cc3438094812f00bc01980971a2a37dc72c8077135e07c432286811b2e2bcc0dc87fd2729025e01780211b2e4a843e187cd012e005438b8939154a314c04e40978dbe421c00a8717013a2a946398b8503ce025c68b409d975e1a042c580a522e101e61c0880a80ef1e4c32788588063106c40f887e805f00bc565839f002a00bc4e18abd15962b440188033004216ac5319391043a447c6978edd03e624dc0598e18808b03ac249402f806200cc0108045005e2adc03b8015156e2aec4d78717153a4d249278ccd00f2216c7088db107ca21646078509124e19641438555225d00be0228031006600bc04e80b101921c5c0038859150618fc62485090ca210540ba87ef052e463a064c9b70f161e643cb8313184e001c0d78a831892142416082890f86468a058c9b70c4e2a846668db1223e3f4443f85a9035e384414382890aaa3c2a04ec02100ee008421c8413000e447c03c885910b618fc1f38fd1035e3124284840505121a2c5f9887b082a15548978a7b01621e94716840b0302027203cc74d01661b7c53d94891b9a333460780790b7500be00a80330062011412880211592032406580150a12312438b802f150e02c4067856b1c5900be20d8d7f17e61a6401740778e9a257463984c9170a01dc17c85ea819700c4019801518921e2c5648717019602c454340cb8a12106c32840c9802a1d34010934b1afa2a1c43d87c300be02c43d28e2d252e15ac0fd80ee80bf00545528a4b09e231347854045804200c4019804514b2421c53f801515762adc05985ab10b218fc32c865b10b60f9406789af04b22394129891f035e2a749a485a900be1c142c7820f206e03b48698137180619c202fd13117ca4a3a022c015006200cc38b80210b56011456489b7292e297410e911f1fa234bc80081af03e625c449b843505121a2c43d87c305821e2c70c4045a10e00c401980450192008406588590c7e10e406b86f50de2123c419805e81af369c067c0b102ea1e947168427052e03ea065c02108721e2c3cc87970dbe02c49c7899f107e0c446df833d0a1207c442b80ca819300548438021006210e40198a61150e0324ac68f731066123c16580b101ae38b42b585d2819300540598a86808b421c0188033004216ac02280c9019b216c42c81a9223e008c0668a55043a3b742ad8e18819b216c42c81a9223e033437a86ef042e0cbc41886cf1fa244c439240cd8352149c0f98687126e428c0ee40c9a23e1c5c3c587970fb20b0453d938f291229445c48db1199a16a4129891f12f2434c21a87d3080a300c09b8bb4808b005484380310e2e2a949a5887b0b520114ac6883122622f944934045802a1f0c0224095802a21ec3e18a610e2e00842d580c92b1a025441886cf1266387c91740c9802a0116543878b058100c600a80450062) (ReplayFast.packedGroup 6 0x1a8c69f8c3f1ac2098447a80ed076e2bac67e83b2803700cc3d086db0eb21fec53c80ef16ee1c34351848f044e16f47d380e70a2a143c51d839d0035059e4948032814b29bc06f8a651b9a106c6bf83b7210602920b1c2430519058686883fc806700440d5802100660b4c070804d9cb20822019c02d004300440268213035600841e082f701c20b4c88f83331fa234bc0f8815280430044026828307820bdc0d580e1004200cc0b082fb00aa03843c580b30dbe1f64322858b028f051c3bf416182c2084a019c21301c2070c019816300ab2164579863f00a9058e07087970f320ccc69781af203a34fc7088288809b00440d5804d01e2084c01080e105a61e340b182fb0b2e1b7c5798165052e119428b8d4882cb2164579863f02e9058e070946705a5058600380e0809b004401081ab009a100c0e14015802a168a0afc01508f1057600a83cc82af00549f5414b802a052a0a6c0150a99051600a9364828700541df4141802a085209ec0151fe504de00a8f9a826b00548114131802a2802095c01519c9049e00a8e64824b00543f44121802a13c208ac0150229047600a91f8823700549d54119802a1ef2088c01526d5041600a8d8681f700549a540f9802a42da078c01506f903be00a949281db0054a2340eb802a4da2031c01500c503a600a89be81cb005415c40e1802a0aca06fc01514e9033600a8a4a8193005454b40c3802a2b2205ec015158502d600a8ad08163005455240ad802a19e204ec0151575020e00a8a6080fb0054543404d802a084c15985ab00660134579801505661e5c3cc8645074e0ccc697885d04b223d40f989370d9a01f46a38837093242cc2bc407d817a0cc41978353249101362cb804d00ae141c2a380c28067005410981430565004600a8011157600cc55b802300fa082403b89af14da37dc68a825911ea001c53f8021010619143c5885d08560f6404083bf012b41d462b8197187502062ce85fb0d52020431685a481032cbc3fa8c3680fb00445368023156a00cc55b8abd2966005419d8abb10f607546fb89af1a7e333469782c7251e01860f982d100b72dc41a34033805a00ca02cc4eb106d015621c8057009a013e1f68008806700540088abb157a1fec53689af004200cc9a48a9d000e29fc43f84150b3a01342c58504809b035c02b9297282e0f4414a832900e2145c2b58008806700540088abb157a1fec53689af1a5e00cc5799177110e14946a14033802a004455e8abb00462ad469f8a6d000e29fc01085970bae26bc02b94af0066407478286cb0da61b5414e82d9015a03840664033802a004455d8023156a29b401085ab295e00cc1f2885b0556476a019c015157620dc69f901d1e0a0984819829d12062384697928f0cb22164292803304462ed405a80ed0b2a11d435f927301921c82019c0690d7d004600a8023002208240198ac30c8a353c0168abe806700cc0268023002205bc010801515922fec02782090c8e01649d086cd062618c401788371a8e085c2c9857905b2252421b8055067e066c0d086c1032101563238059033e066436290890321013e00a8ac927422fec36682090b56013c18a88370b26016c2ba878f196a015202dc3151a8e1b3441b93a103e6084449b805a809f4e843668209062618c441b8593009e15d43c78055a31a144c88d880c809f0c4c36681f304a615e448b821706b90136011803317f600440b782091a2a1b34a8c80071fa207cc1298917012a20d42bc8217048631841b8820b05aa0a3a019c02d0023005401180210b56004410a8e2717f601345618abf1fa2001c88f8d2f1a9e39648db93eb0c7e013c0ba9347077e16a40308032809f0b0c7ca85ec809b00540088215004637cc36680651c4e0134a5e887b1f961a3413189430626539a026c015042a2fec88f8d2f00a9004601180210022013c3668bfb2a3202740588d2f1fa20204553825312f207cc36687fb0b5601f441b8b7b02220132040cbfb0626020405dcd05048a2372040c6cd2a3234bc7e8825312f224bc0f980070d9a20dc2cb85d715121fec04084150a0e0dc46538543048602ec3ea8b4505610206040842506e2329c12180bb0af20ac402b80d708d20a12040cb710d9a1fec04087d529b61c82058c02317f602c206bc5730f4a14ba058c6cd2a320c4c6138054813b004402786cd2a32008c5fd87fb004216ac53b80651be602742c0883501ae175c05890bf0cb6299402980571e0a0a7413080df120640cc12882210de611bc2ca80ad05fa038628b867b07bd037e41a8a4f126208fc1ba84750176165206bc6cd00ca0b5ca8c8ec71b621dc402e8f8129ad027653b804f00462fec3668011004220dc188809d0b2e02c485f865b14ca21741ec8bc1019f015c1e88dbb0a0e17ac061c51507bd02c653b86cd2a3231243b8409d8d9a54647638a691b6244c43b8404f8022008c56280210b56008c537809d0162175c3fd8509223e26cc7e88d2f03e225cc21a911f13663f446978259000e07c44b981af11de030c81989091236013c12388e9106a20c42f683750176046c2ca84811be2300c377812f10ae0cfa061c6811b2e164c32285a90fa615447fd80c2809f20c410e90d3231a476c8008435009e215c6f840b1804216ac0118a6f013a165c4d987fb000e3f44697911f150207c40d789730162)) (q (ReplayFast.packedGroup 6 0x50440be85d70412074406f831300221b9400d80c301d204b403e8f8900b6191c01783dd0346083c19f80af0d8d016e20b80e905fe016c321857103dd016e20b80e90dd207c41cb8c910c91012606f82730106006c05e8313047e0dd40848141027a21ec393867b01f612cc0da4003825a005c024816f0412000c008864500b605cc4d98a5b0626001c613885900ee0864540878b02fa2a7c359882f18ad05f636d83af085638a40e2826f112d05ce00b812d009205bc02d82090c8a216442e80770f2a0f9c0be841300ba07c44a1826702e6068c52a823f068d05f600b8003025a01240b782090c8a016c42e83e710b21e5403b85d70826068c02e81f303e22534133831318c2351c35985790d8e0186280829d0c3a02dc884405b825a0124104864500060044372801b157e26dc52e8313043208fca088859184e0dd408481d100b6189c35f8525110d016e4db82090c8a04b42eb882b15264a342ff8bbb0be612cc33d81c50e4e1b0c35f82c30a960ec2024c01b0282006c024902714de29c45278ccd10f60cec11f868d0d16108402d82908093000c02481470f8a3334030414794b60c4c67d8c27043231248db80c7a18e17b2030c7c5067621ec346868b1a5e37dc163841300c21012024c00300362afc4db8a5d062608fca088219184e108c21083c507620a7412681f0804b001c541401d803603e431387e6802f04b400d802900221b94024820902de005c07480bd01860c4c6a38025003a09a42c28641162a20dc0d186b30d721b5a012c01b018602f410483131a8e03a409680250bae031c06485850c822c5441b81a30d661b5a063c1470021005e06383a7009205bc10480290022191400b84131a2a2bcc8bb885d03461e4c02e8259129a23d40b38269003b051c00e41738cfa283483a41678b0a4adc13e85b51dae120428041478bfe1772099c34706261acc1228288802f012410480c700520044096801b002e09a401585dc818f01240b78209025a00942eb8dcd02de0824014801b0c8a104c57980071a2a45dca348a810d66068c3c98d4700ba07c44a6829d0c1a1404884859306c900ee55f803b15250126014801104a204b400d81410266031c074813d01be02f4061833b0626108c210887b0ebe012434582dd053a161c63082690d6e2c542bd86d305b1031e0968133074e006c0a0802900220944063899b204e29bc5388ccd10f60cec53482c70b0e15bc35b863b10b2217430185dd091e17540d285bd14cd01e60f886fb00f1031e0968133003605042098d2f018e09a44cc8655028e1e4c8048df719f61012063c01b028204b409980c70052007400840c7805234bc2098011025a1d7c02486030bba031c134865510ba40241f28147057e101441782c30d92004c2b78bc8828f00a432a885d07ca37c480489991a5e104c00886e500362afc80e845b110d04ce00d8141028e04cc07680bd0676030a0a3c01b14de29c47da8a648267373400d81410052001c2098a8115061f1419d8c27058e37dc1434025804a02f403e80b1062a162c41b86cd013a034400e80c8804b006c099875f0092007401280070ada29ea099c007026340bc53f401b8052006a075c66b02f5039e85f8c3f0ee1032e3ab85fb08aa12b486281bb09fa15f400a401b805a006a04cc4c11ca100960128a6680c70924717405181da21f200dc7fb013202d400d80510d46032200dc0330036018c06540d38c8a1a0443d85a92012034a04cc03300360264065c12313ba3d8a04cc01b073e00cc18687410132018e3ec87a105820c0c7b140518066052400dc03302ce006c843805105ee09dc17d87a10db6038432a80cb00c605f2065c5850d0221ec3e1814680c714e402b806307ee4a5c172850f0fbe032a031c53902e605c418285ea80a3006c0b380330dca014454c80b5138604ac53b8131272101460b3801b026600cc03180eb01be02f40418d3f01d21fec36d87a10d460c4c11f94111f2a46a420a826300a2250c3e18441068d018e0b3801b026600cc37287fb0caa26645e684e510ba0f64073806305fa29a433d86810a7205c2031c65510ba0f641568bcd0dca34bc03140e78caa21744cc82ad1be240245e6908714a22b5c5328d2f110e14a493985b50b7a20c4073833923820ec2099c7fb14ce03244d18a9114a634bc69f9413203a3e5410c884d051206bc33a88f70cb2097442c9273026607d20bec3c10c2221ec20a87c300a105ee7d7882a82e714e40b885470bd6093c28387df11ad006e0b380330dca006c54c80b5138604ac53b9029151204c6845813110ba0ab41ec80638ff6221c29285290d7e16d433d85810b0a05c2012c0c9000e29e200dc167004a006c134830d00661d6433587fb0f421a8c0b980bd016203ec0318c0f0b520dac39741738caa217415e83d90cf6121c0b840258036059c012826880a31e043bf82e502b60a5c28a83f700a1009618680330eb21fec36d87a10d4614e402b80250cf605c42cc83df0a624a5a012c87b057a1f0c31f80250f0105c602b816b87be145c28a83290c51006e0b3801b014a05ac53380df09ca29a20b5c315000e02f405880fb1bb60322052ca7900fa139453d401b861a00cc3ac81670036299c06f8a6f14ca195404c90091a7e35840428261122e23d4052401b80661e8436d87fb00360c5400380bd0192) (q (ReplayFast.packedGroup 6 0x82400180e1251605f2010c0330006005c104801d00420a0c011802f9b0a073a011c003002e082436d80230b3a182436d84ad20fa3b3c00a914500de08b4389402384120384945832a8043005c2cb8b5f094e008422a85fb218606ec15d40218b2e2d7c25385ff1d9e45140be401d802e082400180e10c8a0de200bc01b00060bdc1698213066603840118277003a0f0400b8152803b00bc00e8307004100be00180e1004609dc32a801b05ee0b4c109802f078201fc84580f2805f00740018023023e03641094023803a0524010401d8006006c17b82d303861f14015801b000600741b182f705a6070c3e280e501c2008c01782770caa0bac42e887d07b21054230845f1ca61ca2017c0230036000c00e836305ee0b4c0e187c501ca0084175887d082a000c070801b08aa12b416790c30c7e21741ec83d3055e117a011c01b000600741b182d303860bdc3e2802101ca084c19980e119f621f420a8423004617fc2cb80030426006c169833301c21154256907d068618fc42e83d907ce0f940aa82ff055e20141e9878b01161c4c15b8dd0803b000c17b801b05a6070c3e2801d00573334141401d80060384199821300360b4c17b81c3003a008e13b8017189233ec69f829c803b10740104007954246ec52340038006001c06f802900460c4c372801d041200ac058858b106e0344017402b803a082400180290046001c06f802b019a3ebc017c149019100ae0018029097a008a00ec0030052008c003801b0186037c0a0801d016203ec70891b719f60a445b880b10e2e0524064815f211a262200ec0070006006c0a0802900461b6406f83130e8a132401d8ca0800f000c00e816f005600a40118209003605240038051005e06f2028c7450db2095426487f70e76071411a8e2905922132015c01d02de082400d80030052008c0a484bd000e00ac017cd150c8a45dc579885d03461e4c0178bcd134500be02e81af129a23bc0b38095151500ae0758a92803b00a4017801b0282000c011801d14d213940a48a66803b00bc001801d0036412c0a0871700a2006c523862715420c4c8d48f951e16029c43d401d803605045db8051005e006c0a0812d0afe000c011801d0c4e2a84708802b087216fc31f8c5a805f00a40178003060e008a017c0290006006c0a08023005e29c408f91b719f6006c6248a3914e2266c0a4803b14ce20d418e831f1332173c3ca871a805f006c0a08bb7005e014667d8f951bee34bc024d1b7053a431c0f8403b8db22dd412a82350f8638a41ba887b02121802017c00300462edc00387470dca006c38b8a831a5e034c1898539009211f40b2802f110d009609e80510169005e6fb82bf211607c2008c69b083e21fa001c01b0006005c07480df017a0334061838d00221b94189803b010608fca548121109a0424087810b0086016405a82091f5e0324946805b00fa3e24012405b8db60ebc74b81c52995009618980e9071a08fc426810f0216016405a82091a8e50446528417004a0bfc2b886430c921b2416c812f206d01666118d3f00d2188201dc01701be000c066838d0022094401d82091f5e032436d8043065500ee00d80bd0186037c1c68141027a04d46118423084234fc2c3868705221aec4628b71008e01641a34025871a329407484510a061ba42034017802e000c74d801b004a266c0b78a6f147229c453b8a4f1846062c11f868d0d1620c441981770c41009600b8003007608243228025148a0534003878b10ba2a041ec842b1f5e36145488081153d009600180170076082432280251d3601dc42c885d0f2a0f9c20981a300ba07cc0f8894d04ce0c4c6308d470d6615e403082b08077009474d801b0282051c3e28c230676104c189868d0d161084613829d1bee0b1c0f840259d36006c55f89b714ba009452383132822086420a94a9154200ec0a082090c8a05ec579885d15261e2c1ec8080807708fc1ba810b021e50441e284210c420a2433a8069207a09b200bc01702de082412880031d36004437286450076016c20980071a5e37dc57981a30f26094c02e825903e607c4483894d11ea025454f8267062631846a385790446140476b834080b7005c104816f00063a6c008805b148a05343c58faf0db60cac548405b8826175c01d8017041219140b780031d3601dc42c885d0f2a0f9c0d181f1035e24fc13381328077005c104816f00063a6c008801b136e291c0bd8d8500762a8200bc25100063a6c00d8141002e409c5378a3914e2333443d833b084610843458289052223045b88587008e0d1c35d805986de04fa00bc01b0282094400180171d36104c69780591bee46dc02d8a45268e33ec62487d10cb217b202cc01b08262afc5238627154234fc189811318922c7caa784e306e9005e00d814104a2005c2098d2f00b237dc8db805b19f63124063405b8f8a0cec163842100f1016600d80031d3634bc2098011157e407469f831318920a7402481f10cb221642928d430a7200ba024c3e510b60aac46a402f8a36196494b88590f16149408186bf00e219ec0c0816a802f006c0a082510826001c5408a830f8a40746978df7058e01e2001c017000603a406f80bd010609cc189823f28220dd40e88049041200bc058858b16de0162017c00301be0c4c00b8273017a01241048d470022020c021823f06ea) (ReplayFast.packedGroup 6 0x17ec02e85cb0c7e068c35980dc80bb000c25492b900b90106030807900760004104807315e6412c00186e5041219145ca83d9055a026c02090bf00ea139c0d187931c3e25140f881f3126e025413380852aaa162c33e91a0812b2a4418d85850b6a120424d40858346099c1a394130b0a16d421d94cd093501d65498585012901ce030800300020824322807900762bcc5ca878b055a243c20784f7209642fc0358793034607c4039858b0cfa45c461d80b90c2a518423986d502d901ce32484e080d7189c5508b35148d018601d8001041201840988bfb02222bcc32290bf172a049415685850d6216d429481af03e62514288807306421ecc1d6846d25790186000803b00f208240988bfb0c8a42fc5798b9507b20ab402e81430b1641d433e8c3b016e518435f83ad0a4a0d5c0f9405d800608242cb85fb007212d441f81bf100206b41c885d1045e12a4035801480b7000c07f86090b3a41aa020c99f150629e415f8050807b00f4001403b805a0002019c31b1e360dcc0878158804b006c53f95190d39007600187a10db6056c61a8487107d002e06486a3016900060008025000201f40058003017a184c041945b016900060008141000600045448ac500161b943fd861314c600ec00180010016184c531801d15122b1418d8033154e162c4e18441106e1c648b840338006184c019804b0195007600e800102810076001800115122b1400586e50ff6184c531801d00772a6418d89c30256504442e8859082e10641f183e1110e149429486bf0b6a01d49ed401d8006184c5628a63047e0c6c4e19411082e106464c801d154e045c3448eb48003010400084f30075010601d8fb90081011633589a28003175c01d805d00b6011404294870d2a0c6c57591a9076e018481682890522000408585850d4e0d5c49340858006016c02e803b00161b943fd8613010a42ec32586f7108e16141f080e3012b097c2da40859522396c9b9405b8a7201740058041290e19ec395807900b626643c580030db601ac29c8fa70a2e36f202dc05b0103000c29c8071015a069cacd859909b213a4a184079806a000a02dc06f0db64514224404180761fec02d8003001600ec3098d61217e0102030c41b040d016e8e88c3f00b5010661f8d3f053a23c4488945b00810176030805c80cb103c0014061801600cc02fd04b0043006c010405d803a002a02dc68b0636198c575405380060e441148bdf0202451448740419c0641a418d841b1afe0eec84181628077002c01d80a5150252246118929150500ee01d801b14f2267c54080ef1332217480482ad00822a0c15f869d034a16dc57d88310af5010600d8a811a7e1fec01bc037203a0a2201dc00b0036267c010801c8067000c1c985ff1259007600184ad218a115402c89150c7e322a005c00b003a02f403e80b5013a02c4366831b0bb620da00ec00b003a2af49278a7e803b006c005801d158a270c5538a890d9a0c6c6178eb5153220dc53195190b02163c2c5858d012e090c38282b11202244c7b78b5b17d21e2c3cb8acb006606bc1ec885d033a418200ec01d001600ec54f84e5152100ee029801d803a006c6cb8baf10f250d44c5864505f9007621c800b003a00ec020934723a10106839898b01cd002e02085d70015014600d86f70dd61ac2020c01b00a2016c55a8abd14fe26bc54793551ac231244108d3f063635fc1db885d0bc6171c020405b80a2016c5628a990282270c54486cd0ff642fc7e8831b2a3201740d780bb106e25ec07b846680b7014402f8a81152241cc32a90bf18923f446f8831b00b5017e02880538d9a262ca8c80e70036055c5408a7901de29fc3fd8df3133234fc42e803720120a22028c5d7001601445fd801d00be2a045448a5114fe44047b58c4900a6205a00ecbfb00c2007456282cd14c63ba4366831b1fa242fc7b58d09164207c42aa8648803b2fec00e8ab528b6296200ed073003a47447e890bf187e0c6c8d4868b10e101865fd815715022a245288a7f0ff640747b58fd1189234fc40b82890cb6253c1da885c801703a405e807d016a027407686cd063640745d7887d17e630fc6bf83b7010a098400588d3122e23d424083b320ae1bca028c5970076014402fc05f1f722af202fcbfb172a0f841f1805f158a0504366831b0ff63f4405d883703e6094c2bc897901ed017e02f868123a101662b9910480a3165c2eb800300362fec1c882510b5601445628141059a1b3418d8fd1217e546441b825903e6094c0d79033120a245c1108b5b0de61e2c240803311b20f6405f906080a32fec0288ab51ac234fc61f831b1afe0edc20d829d0486420c47889110abd0146001907300a20f641f181bf107e0c4402c91d11fa230fc345805ba35217b202cd0731e0a1dc2028d07310ba216c295878d217e039c12991d112f21a2c18d91a90fa62baa01dc1571502267c5448a7f0d9a54640328c49102e065432d885d07b238b4029803380060e440df830d107e30d41278517243608ca014c5730bd614da011c01b157a00863228604803b41cc073401b865a000e0148002802f0fd470e400380661b9400180170412006c1698213004200741e0828304ee16140708333226a551c57987930f2a017449d8e9e803b005c00e82090006008413b858501c2191401982130046324c0e74023802e)))) (q (q (ReplayFast.packedGroup 6 0x14ec087403b820600ec0008079017202dc05680ff1fbe02ea01dc001020600ec1348027026200d2013c64b004e2162098c00100f202dc243805702e202fc33d8bac8077000408182690076211c044c001008e35740ba4047884e0a5c088403b8002040c134803b004f16143258001074e21742da82ad004e14a4028403b8002040c134825100f20e9c0129397026e02245fd803b0262257c8db885d0f2633ec14880d5118a011c6bb41318076257c01b885c8207040c00041238172414c05b80ad024d040e081812301eb03d408b412f8002038e07181030246045a06bc439000202e406b8090825b02e436f8e72807700ec9aa40a1817210e441f40038142000a095c915000504a625a8002815302a40014127837e000a092c1830005048e0d6800282430a84001411f9002000a08bc4770005006e00d82fc822b2d2c001411380361cc2002c005000504464c08002821f071c0014109aace000a081c3b9000504061a8800281ff2ec4001408d811a000a07ccc350005007e00f800281ef112c00140918122000a07acd5b000503ce265800281df368400140ed872a000a075d5310005039e8c9800281c70a9c00140df9cf6000a06ed4b90005036e95c800281b3450400140d580361752069d237000503464fe8002819f39ac00140cb97da000a063c1010005030607f8002817f2bb400140bb86b6000a05cc325000502de1f98002815f08ac00140ad8722000a052c3930005026e00183250db6205204bc003090e36a203ec00301fe10e430495310ba215ac2b9849f00e2041c25c4037803619546f88001074e00dc55f405d8002009401f405380422a62012c0030a720fcc19280ce8003000402e8003004a0824000837b00a600f404f80970b0a192c03e82290b6a123c0a789c510b1014e029807d800201f401e94ff2772000404f804d004901f601680248023004442540618fda14544f040358282049c08c868709ca0572012c07d0006026c2a7800300c200940a08001006a027c9dc80a5012e195427284be814b000c0008035013e026c0128141014a01ce001801f0ace01cc19140a5870e15fa030c003013600940008035013e0544030804081370094000803d06f6027c044800304521d7c04d853d257220e498c84ab098a1e2c299853f15e61732044c387026d018e340802102b900960128001086602941fd83851fc100960018025014a00041bd8035014e0c2c3ec874d00c6022426185448113000c186874d13824ae436f8ef51116137c132882906c203d4716406380060c343a689c125721b7c044932700c60c241cc8203002601c40fb8ba5015a130c3c084b1103613f2056c4fb10361482053c2f50005029620180258002009403c809f870e033204bc387147901f6000805d80f23c22012c003004a000401a8f08804b000c01280010c2600d4a768387187e42fc5228993148634fc4a040398072000a012cbbd000300040128075012d0096012809700ba02c40018209006a3614066405d813e000404b85e7000608240128001006a033403e858501920174180407d899201f418d809d041203a441b91130d961b3c3f5865f0aee08d417084ff19323c6c3c081090216105c0a2853316d6111c03880c9086e0a6c269409f805a025e01280b500fa00045758d7f0f8608d432f8c53016102562a7800280cb1ab4001406180c22db40324007800e2b2a049c01b10ba1bac2de408980061d0436c853c80c3268c030408580061f6436f8b55096e3b6c28b874d05c22d3203ac00304121d1436c87eb034e391c5ae87350406131c26184f480d7000c3a286071f9e010608f80c080771e3407c403381122b2a012c0030066000401287450a9e0e82019c003000200cc0128035041200ec26485e704121b7c3f591d905e22bca01dc06b00632bcc3c6809e804b000c01280750f1600cc01a803110b2412c32580608063000c01a8031004b000c01280750f1600cc00080410e8a153c3d687ab0f924c7c42c8607028203bca408d6b007500960018075006600040a4801f006a062401240619532018453c407580f200cc03a904b00c900c601980010292050401281310bf6165c01840758006000436f8079006601043a2854f1b9e1c340d387c90956128403892b9090e2fe40bf80f501aa04a40f281d901264b4c0728462808301e400080410dbe00040198141022a00942648a208083000c00086df0872159c6de402582821c04825807510b2216c0d480411476522453d8a7f1fa22c7c41880248083412c01d8d6b008101d66c0878d249d01ce36f806f08910196010814080c317dc5494033805a000c000874b00c200d48258065006600ec039854f0e961f640918f630f422ddc17091e91b9213541e44073808235ac55e8a99025625fc352406588060002030c00300021d2c0a480350806412c019803b0082044c6b58abd217e326411a87d9073e1cf47018fd1096608dc2f28705106254640d74041954e2a744219073187e3f4485f841b235207c42fc403b949a314c51f4033951228eca448a7b10f62c7c78587c30966312c75940018076000403c804100fa033405e80c301d2082403080c90b0a190495b81a301b60c6c6a383570d6600cc20b829080c301841048d85016210740324061817a08240a58d85063616042c985910162027406180e90412) (q (ReplayFast.packedGroup 6 0xbdc052803d024a005c1e0801a802f180c29c84c904e100560168001002e073c00f82831b0a001400a800f0166015200fc01f002b000400a834f05f60bdc00b81cf07063ee40128d6b05050096042800e803f003c2cb8114802f00b4000801501ba0bec17b841b0c22030400780a501e6257200ac0a7001f00b40078017002a000400282770c961d5c5bb848f11f9007694b80cb03023f7c06f8070802f005c04b800e802f000417d82f715d6003c3e1801c802b24a4007c001001e0bdc00a80b9016e028c000868101ba073c43d87c3002e36141414017803e17ec00b401fa516001200bc59701c602dc02380350dc6049c080808f29d6004c0908784802b000400782f70d020e92007c00105ee003c0008057004a02fc3198282801f00040e182f705f6003c13b8005000206ac36694df203a30fc69f82890002001400381ab217641cc0d7400f8002043417d82f70386003c1a78015039e039c2d3401588362582007c00105f60bdc2d3803900b20242006c43901b203ac2b980da800f0004199400581c2000600280150192001c00680010172003cad4820901fe05a47148641187602c2007c005017a03a40008007001a03fc06780830db6010c045800b0f861104058400b9c5203ba002c00d002a007c00382090016005c03b800d0db600042158079074e2bcc322904b0f161e5442e80d5015201440d081a51d7228f409d808f000a24f2005c02d000f01e400380cd016a002c00680272376003c05840278002001c03c80cd002a0324006800b0172181c05880fb19d5002e03c8007019a02d4074800d000202f404f800b027a057409a8423019e020c11f80691a120f14033872680171fec0038015001a00040058096800f001c006801f800201e40678f08802f007c5494007801a001c0138017001e2a9c03c8d851499005e00b8006804f001c01b80178002003424380030f161eac8a288590046060431f804e801f000405c8bf8800f005c0a08001001a02e40148b91090e005c03c800700ee0e9c067800f004e011437b8847055a0142013ca931522268c81692a1067633ec2118027052100a6014803780f2017a018c6db0a1e1eac19b83df0f06041a014c017005216ac29c800d0db6000403c83a7008e05d42f5863f020a412c42c885d0f160ab401882bf01aa024c0ca848f091a01c4083850f07bd00c68048036805300040068079019e011c0ba863f209600a4549902d19f646dc80482911522009e5298079147a504c6848c610e4e1b4c158810b0e39008e94b80b901960f3c0c094f8804301bc05780d2802f005c00087fb001a025c00fc079209600041d3864b0b0a1bdc415885911fa435429480d4802f01e4006904b002a2a640008021012d0056006800f81360002006c00d002e005400680c9001e0004023801f016e02d404e80b90156000c08e8175007d007e0078015013a02f436680b5001a032407480c302ba04f409a872103aa154c33b8c10801f1fec00a80b5001a032404e86a300b9003603c8015019a000405c800f001a021c00f400d800200342158111002a003c05b80b9004653ac0944023800201e40668123003f3614058400d802a003c00680b5027a365a007c015001a003c10480b50872000405b80b901ca007c0018087009602c431982b4801f02f41048001016e01e40728135082a044405f8e5308c6118405682ae801b01e400a80cd000202e401680b50046003404391bb0161003600a812f010602f4000823f00f2008c01680b5013a033407483a7203a30541e2807b23760a445b88681175e003c25d85790019008e00080d70111005601380150046082401d8636802b00040968014804f00b4011c023006201240138139151d0126031800100a600540188023016e000c3c588590c7e121c0248a9901ca012a031c015000214e408a4053802a00c40008269004e01260008eaf000500ce21c80b9012203d4046850b07fd00c60248001017200540438023002a1c5c03c80310065012e36f800100f202e402380030696051433d8e331e063bfc43f8ecd160d012600a80490001007e00f800280931b7c050402380a601e4031804b002a012400080230616015c05f83990a0d014e02480530001018e024800104d2009c01281308093000400a86df0fb200d43c58054806b43440548507022e031c0b04015802a00d400b403b804e247200bc00100f202e407f842b1fbe005c08b40358076000400a80b9016e10ac00b822f0251005600a8bfb006a018c0a04035802a0344024803481a300ec0008089817202dc050812929d60f52024c015007600a408c8bfb0002011c0ba863f10ba01e442c9397055a04dc4af801b006e353c67d837700922ad403490d48053000405c80b7008e022401481750f1615ac0388017052a06cc2834015802a03440818079004e28f454c91bb1515040e000848700ae01e4068803b016e05c405f867b082a21fc5318ac5149a2a9c11f823081a3000400a8053804a008e01389a300a5005601d8001008e02dc05c80151dbe023c3ee8013004621643c5808d0252034408b94eb002e1e142ac843e80471914011408f816e10a40474023800202e476f80b700f210e402b8171011a186200ac03b00022fec1d380250206216442e80230f2e03540ca85fb002a047a081c0010c8a009200ac01500de) (ReplayFast.packedGroup 4 0x266413b40118002002c02082fb00e62bac00a8001050609dc3e58015000a001c0084017802a001400580010f161e3407b81aa8017000400b81c3003600740058001041200a4141802f001e0824052802b017202dc07f842b008e042401080bb018a0c3c036845d03f20632015c001000a0bec0868af30002001c00a80052a9e09dc32587950f26381436a816d187500a600082830b16016c1e08b1f039d002e000801d0386005c014802b0db6002a015c0050002082413b82fb021a2bcc00a8007000a082436d87950f26381436a86d302da38a45c880f9013213fc95e4029803a1b6c013c03920a5009602681aa8037007436d801a803b00040d5801d002d007e00a8e5900090076002804d0029006e00080ad01d9005e00a800103860bdc3e28d97000200540e182f70f8a00ac00a8001001e03c429c801703860bdc3e2801b003e011c2f58175006202040d8801d07da0f7a00fc00115d60bea00dc001001e14e407882f70386029400d8047021217ac018401b800203f400a4017802a00040e182f70f8a00ac0078001087203c425680590bf611540958ecf22890056007800105a5003e0008005000e00b417b801504ee003c32585850d02044a007c001002a09dc00b81cf00fe100c00740178002001c002800f0e96005413b86550412))) (q (ReplayFast.packedGroup 3 0x8a007c00b001a02e45fc8008801b002c004807500020bdc17d8fb900020bdc17d800b0002002403585a6801300540008005004a005c00c800b001a159c03e800b001e10e400680110dbe02dc0238003011e03940a28c4f002607f476680610a2a118c08d878907960022006c00d00330054002800104ee26740d5400d8002003417d82f70836006484782828033002c36f8026801b002c00082fb05ee159c07c8019001a073a00cc00b0002159c07c80870506004400c834e8023002c04a800103560054002804d0016025400840178002005a008c0010022005e00f81aa8023000417b800b0002001400b80110066) (q (ReplayFast.packedGroup 1 0x7a40bc8d168003000417b8007000a0004007828300061a442c5801304ee192c0894013801a026c004400380160004007800d0012000c3d583c119f2) (ReplayFast.packedGroup 0 0xb001200040068065228a004436f804701fe))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471334 : (runProg 6 (evenMask 217) (s2471334,get4 s2471334 0) p2471334).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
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
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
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
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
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
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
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
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h44 h48 h52 h53 h58 h59 h61 h64 h81 h91 h96 h100 h112 h117 h122 h123 h125 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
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
  have u36 := (R u100 Z1799 100)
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
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471334 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2869,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z798 1),Z3978,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1516,(R u100 Z2257 100)⟩,⟨⟨(R u7 Z296 7),(R (R (R Z3235 u61 61) u64 64) u191 191),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1000,Z4084,Z1000,Z1000⟩,(R u65 Z1675 65),(R u48 Z2385 48)⟩,⟨⟨Z466,Z3488,Z466,Z466⟩,(R u96 Z1194 96),(R (R Z1875 u5 5) u53 53),Z2577⟩,⟨⟨Z616,Z3868,Z616,Z616⟩,(R u27 Z1379 27),Z2064,(R (R u117 Z2748 117) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2903,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z866,Z4002,Z866,Z866⟩,(R u27 Z1552 27),Z2303⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u96 Z3297 96),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1067 6),Z4128,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1722 100),Z2420⟩,⟨⟨Z507,Z3598,Z507,Z507⟩,(R u57 Z1234 57),(R u6 Z1918 6),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u6 Z647 6),Z3912,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u96 Z1420 96),(R u121 Z2104 121),(R u117 Z2780 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3052,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z911,Z4023,Z911,Z911⟩,(R u96 Z1619 96),(R u48 Z2330 48)⟩,⟨⟨(R Z391 u137 137),Z3351,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨Z1105,Z4155,Z1105,Z1105⟩,(R u100 Z1774 100),(R (R u48 (R Z2457 u44 44) 48) u176 176)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3645,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R Z1293 u58 58) u154 154),Z1952,Z2674⟩,⟨⟨Z686,Z3936,Z686,Z686⟩,Z1459,Z2152,Z2805⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z978,Z4046,Z978,Z978⟩,(R u96 Z1636 96),Z2354⟩,⟨⟨Z431,Z3413,Z431,Z431⟩,(R u71 Z1148 71),(R u100 Z1833 100),(R u121 Z2528 121)⟩,⟨⟨Z576,Z3756,Z576,Z576⟩,(R Z1321 u122 122),(R u71 Z1997 71),(R u100 Z2690 100)⟩,⟨⟨(R u71 Z726 71),Z3958,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1490,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2837⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z2883 u64 64) u184 184),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z811 1),Z3982,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u96 Z1520 96),(R u100 Z2264 100)⟩,⟨⟨(R u71 Z302 71),Z3246,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1004,Z4089,Z1004,Z1004⟩,(R u65 Z1682 65),(R u48 Z2389 48)⟩,⟨⟨Z474,Z3500,Z474,Z474⟩,Z1202,(R u117 Z1881 117),Z2586⟩,⟨⟨Z625,Z3898,Z625,Z625⟩,Z1389,(R u57 Z2074 57),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2908,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z886,Z4008,Z886,Z886⟩,(R u96 Z1563 96),Z2309⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u96 Z3305 96),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1074 6),Z4133,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1730 100),Z2425⟩,⟨⟨(R Z525 u91 91),Z3608,(R Z525 u91 91),(R Z525 u91 91)⟩,(R u121 Z1261 121),(R u6 Z1924 6),Z2621⟩,⟨⟨(R u6 Z653 6),Z3920,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1430,Z2112,(R u117 Z2784 117)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R (R Z3099 u122 122) u123 123),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z931,Z4029,Z931,Z931⟩,(R u96 Z1623 96),Z2334⟩,⟨⟨(R u65 Z403 65),Z3373,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u7 Z1120 7),Z4163,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1780 100),(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z557,Z3665,Z557,Z557⟩,Z1298,(R u7 Z1967 7),Z2678⟩,⟨⟨(R u7 Z695 7),Z3940,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1466,Z2161,Z2813⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3204,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z982,Z4053,Z982,Z982⟩,Z1640,Z2363⟩,⟨⟨Z440,Z3424,Z440,Z440⟩,(R u71 Z1155 71),(R u100 Z1839 100),Z2548⟩,⟨⟨Z580,Z3773,Z580,Z580⟩,(R u27 Z1333 27),(R u71 Z2003 71),Z2695⟩,⟨⟨(R u71 Z732 71),Z3962,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1502 u32 32),Z2198,Z2841⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2889,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z849,Z3988,Z849,Z849⟩,Z1526,Z2276⟩,⟨⟨(R u71 Z310 71),(R (R Z3259 u123 123) u125 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1032,Z4117,Z1032,Z1032⟩,Z1698,Z2394⟩,⟨⟨Z481,Z3519,Z481,Z481⟩,Z1216,Z1889,(R Z2591 u122 122)⟩,⟨⟨(R Z631 u69 69),Z3902,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u96 Z1412 96),(R u57 Z2081 57),Z2766⟩⟩,⟨⟨⟨Z88,(R u57 Z2926 57),Z88,Z88⟩,⟨(R Z895 u81 81),Z4012,(R Z895 u81 81),(R Z895 u81 81)⟩,Z1575,Z2317⟩,⟨⟨(R u1 Z373 1),Z3318,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1089 70),Z4138,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1744,(R Z2431 u112 112)⟩,⟨⟨Z529,Z3613,Z529,Z529⟩,Z1275,(R u70 Z1940 70),Z2636⟩,⟨⟨(R u70 Z668 70),Z3926,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1440,Z2126,(R u117 Z2788 117)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R Z3103 u123 123),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z951,Z4034,Z951,Z951⟩,(R u96 Z1628 96),Z2339⟩,⟨⟨(R u65 Z411 65),Z3380,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1127 7),Z4167,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1789,(R u57 Z2497 57)⟩,⟨⟨Z563,Z3690,Z563,Z563⟩,Z1307,(R u7 Z1974 7),Z2682⟩,⟨⟨(R u7 Z703 7),Z3944,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1477 u125 125),(R Z2167 u122 122),Z2824⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3208 u125 125),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z990,Z4059,Z990,Z990⟩,(R u1 Z1650 1),(R Z2376 u112 112)⟩,⟨⟨Z450,Z3443,Z450,Z450⟩,Z1170,(R u100 Z1845 100),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨Z599,Z3818,Z599,Z599⟩,(R (R (R u27 Z1344 27) u59 59) u155 155),(R u48 Z2013 48),(R u117 Z2732 117)⟩,⟨⟨(R u48 Z746 48),Z3968,(R u48 Z746 48),(R u48 Z746 48)⟩,(R Z1507 u32 32),(R Z2217 u123 123),(R u117 Z2846 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2898,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z856,Z3996,Z856,Z856⟩,(R u27 Z1546 27),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3291,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R (R Z1051 u69 69) u81 81),Z4122,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,(R Z1715 u36 36),Z2399⟩,⟨⟨(R u27 Z493 27),Z3545,(R u27 Z493 27),(R u27 Z493 27)⟩,(R u57 Z1226 57),(R Z1900 u69 69),Z2606⟩,⟨⟨(R u6 Z638 6),Z3906,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1416,(R u121 Z2096 121),Z2771⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u121 Z2942 121),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z902,Z4016,Z902,Z902⟩,(R u96 Z1615 96),(R Z2326 u125 125)⟩,⟨⟨(R u1 Z382 1),Z3323,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1099 70),Z4150,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1763,(R u48 Z2439 48)⟩,⟨⟨Z539,Z3639,Z539,Z539⟩,Z1286,(R u70 Z1947 70),Z2643⟩,⟨⟨(R u70 Z676 70),Z3932,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1453 u61 61) u157 157),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2793⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R (R Z974 u52 52) u148 148),Z4041,(R (R Z974 u52 52) u148 148),(R (R Z974 u52 52) u148 148)⟩,(R u96 Z1632 96),(R u48 Z2343 48)⟩,⟨⟨Z424,Z3386,Z424,Z424⟩,(R u71 Z1139 71),(R u100 Z1828 100),(R u121 Z2516 121)⟩,⟨⟨Z568,Z3706,Z568,Z568⟩,(R Z1317 u122 122),(R u71 Z1988 71),Z2686⟩,⟨⟨(R u71 Z717 71),Z3948,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1481,Z2181,(R u117 Z2833 117)⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3231,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z996,Z4079,Z996,Z996⟩,(R u1 Z1659 1),(R Z2381 u112 112)⟩,⟨⟨Z457,Z3470,Z457,Z457⟩,(R Z1189 u32 32),(R u100 Z1849 100),Z2570⟩,⟨⟨Z609,Z3824,Z609,Z609⟩,(R (R (R u27 Z1348 27) u59 59) u155 155),(R u100 Z2038 100),(R u117 Z2739 117)⟩,⟨⟨(R u96 Z771 96),Z3974,(R u96 Z771 96),(R u96 Z771 96)⟩,(R u96 Z1511 96),(R Z2222 u123 123),Z2857⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2875,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z800 1),Z3979,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1517,(R u100 Z2258 100)⟩,⟨⟨(R u7 Z297 7),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1001,Z4086,Z1001,Z1001⟩,(R u65 Z1676 65),(R u48 Z2386 48)⟩,⟨⟨Z468,Z3489,Z468,Z468⟩,Z1196,(R (R Z1876 u5 5) u53 53),Z2579⟩,⟨⟨Z618,Z3895,Z618,Z618⟩,(R u27 Z1383 27),(R u57 Z2067 57),(R u117 Z2749 117)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2904,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z868,Z4003,Z868,Z868⟩,(R u27 Z1553 27),Z2304⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u96 Z3299 96),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1069 6),Z4129,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1724,Z2421⟩,⟨⟨Z513,Z3599,Z513,Z513⟩,(R u57 Z1235 57),(R u6 Z1920 6),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u6 Z648 6),Z3917,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1421,(R u121 Z2106 121),(R u117 Z2781 117)⟩⟩,⟨⟨⟨Z141,Z3095,Z141,Z141⟩,⟨(R u27 Z913 27),Z4025,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u96 Z1620 96),(R u48 Z2331 48)⟩,⟨⟨(R u65 Z396 65),Z3352,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1110,Z4156,Z1110,Z1110⟩,(R u100 Z1775 100),(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z554,Z3651,Z554,Z554⟩,(R (R Z1294 u58 58) u154 154),Z1958,Z2675⟩,⟨⟨(R u7 Z688 7),Z3937,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1460,Z2154,Z2806⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3198,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z979,Z4047,Z979,Z979⟩,(R u96 Z1637 96),Z2360⟩,⟨⟨Z433,Z3415,Z433,Z433⟩,(R u71 Z1150 71),(R u100 Z1834 100),(R u121 (R u117 Z2531 117) 121)⟩,⟨⟨Z577,Z3757,Z577,Z577⟩,(R u27 Z1325 27),(R u71 Z1999 71),Z2691⟩,⟨⟨(R u71 Z727 71),Z3959,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1491,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2838⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z814 u145 145),Z3983,(R Z814 u145 145),(R Z814 u145 145)⟩,(R u96 Z1522 96),Z2265⟩,⟨⟨(R u71 Z303 71),Z3247,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1009,Z4113,Z1009,Z1009⟩,(R u65 Z1685 65),(R u48 Z2390 48)⟩,⟨⟨(R u27 Z477 27),Z3501,(R u27 Z477 27),(R u27 Z477 27)⟩,(R u96 Z1204 96),Z1883,(R Z2588 u122 122)⟩,⟨⟨(R Z627 u69 69),Z3899,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1390,(R u57 Z2076 57),Z2753⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2909,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z889,Z4009,Z889,Z889⟩,(R u96 Z1564 96),Z2311⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R u96 Z3308 96),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1076 6),Z4134,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1731 100),Z2427⟩,⟨⟨(R Z526 u91 91),Z3609,(R Z526 u91 91),(R Z526 u91 91)⟩,(R (R Z1263 u81 81) u91 91),(R u6 Z1925 6),Z2623⟩,⟨⟨(R u70 Z661 70),Z3921,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1431,Z2117,(R u117 Z2785 117)⟩⟩,⟨⟨⟨Z188,(R (R Z3100 u122 122) u123 123),Z188,Z188⟩,⟨(R (R Z945 u81 81) u91 91),Z4030,(R (R Z945 u81 81) u91 91),(R (R Z945 u81 81) u91 91)⟩,(R u96 Z1624 96),Z2335⟩,⟨⟨(R u65 Z405 65),Z3375,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1122 7),Z4164,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1783,Z2488⟩,⟨⟨Z558,Z3666,Z558,Z558⟩,Z1300,(R u7 Z1968 7),(R u100 Z2679 100)⟩,⟨⟨(R u7 Z697 7),Z3941,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1468,(R Z2164 u122 122),Z2814⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3205 u122 122) u125 125),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z984,Z4054,Z984,Z984⟩,(R u1 Z1644 1),Z2365⟩,⟨⟨Z442,Z3425,Z442,Z442⟩,(R u71 Z1156 71),(R u100 Z1840 100),Z2551⟩,⟨⟨Z586,Z3810,Z586,Z586⟩,(R u27 Z1334 27),(R u71 Z2004 71),(R u117 Z2727 117)⟩,⟨⟨Z735,Z3965,Z735,Z735⟩,(R Z1503 u32 32),Z2201,(R u117 Z2843 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2890,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z850,Z3993,Z850,Z850⟩,Z1532,Z2283⟩,⟨⟨(R u71 Z311 71),(R (R Z3260 u123 123) u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u117 Z1034 117),Z4119,(R u117 Z1034 117),(R u117 Z1034 117)⟩,Z1699,Z2395⟩,⟨⟨(R u27 Z484 27),Z3521,(R u27 Z484 27),(R u27 Z484 27)⟩,(R u57 (R u27 Z1220 27) 57),(R u117 Z1890 117),(R Z2592 u122 122)⟩,⟨⟨(R Z632 u69 69),Z3903,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u96 Z1413 96),(R u57 Z2083 57),Z2767⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z2927 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z896 u81 81),Z4013,(R Z896 u81 81),(R Z896 u81 81)⟩,Z1576,Z2320⟩,⟨⟨(R u1 Z376 1),Z3319,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u70 Z1091 70),Z4139,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1746,(R Z2432 u112 112)⟩,⟨⟨Z532,Z3632,Z532,Z532⟩,Z1277,(R u70 Z1941 70),Z2639⟩,⟨⟨(R u70 Z670 70),Z3927,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1450 u61 61) u157 157),Z2135,Z2790⟩⟩,⟨⟨⟨(R u6 Z258 6),(R Z3104 u122 122),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z952,Z4037,Z952,Z952⟩,(R u96 Z1629 96),(R u48 Z2340 48)⟩,⟨⟨(R u65 Z412 65),Z3382,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u7 Z1129 7),Z1798,(R u57 Z2502 57)⟩,⟨⟨Z564,Z3696,Z564,Z564⟩,Z1309,(R u7 Z1976 7),(R u100 Z2683 100)⟩,⟨⟨(R u7 Z704 7),Z3945,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1478 u125 125),(R Z2168 u122 122),(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3209 u122 122) u125 125),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z991,Z4060,Z991,Z991⟩,(R u1 Z1653 1),(R Z2377 u112 112)⟩,⟨⟨Z451,Z3445,Z451,Z451⟩,Z1176,(R u100 Z1846 100),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z601 u5 5),Z3820,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R (R u27 Z1345 27) u59 59) u155 155),(R u48 Z2019 48),(R u117 Z2733 117)⟩,⟨⟨(R u48 Z752 48),Z3971,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u96 Z1508 96),(R Z2219 u123 123),(R u117 Z2847 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2899,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z858,Z3997,Z858,Z858⟩,(R u27 Z1547 27),(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z315,Z3292,Z315,Z315⟩,⟨Z1057,Z4123,Z1057,Z1057⟩,(R Z1716 u36 36),Z2401⟩,⟨⟨Z496,Z3546,Z496,Z496⟩,(R u57 (R u27 Z1229 27) 57),Z1905,Z2607⟩,⟨⟨(R u6 Z641 6),Z3907,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1417,(R u121 Z2098 121),(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u121 Z2943 121),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z903 27),Z4018,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u96 Z1616 96),(R Z2327 u125 125)⟩,⟨⟨(R u1 Z383 1),Z3324,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1100 70),Z4151,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1768 u36 36),(R u48 Z2444 48)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3641,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R Z1290 u154 154),(R u70 Z1949 70),(R Z2644 u123 123)⟩,⟨⟨(R u70 Z677 70),Z3933,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1454 u61 61) u157 157),(R (R Z2142 u58 58) u170 170),Z2794⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R (R Z975 u52 52) u148 148),Z4042,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R u96 Z1633 96),(R u48 Z2345 48)⟩,⟨⟨Z425,Z3388,Z425,Z425⟩,(R u71 Z1142 71),(R u100 Z1830 100),(R u121 (R u117 Z2519 117) 121)⟩,⟨⟨Z569,Z3742,Z569,Z569⟩,(R Z1318 u122 122),(R u71 Z1991 71),(R u100 Z2687 100)⟩,⟨⟨(R u71 Z720 71),Z3951,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1486,Z2183,(R u117 Z2834 117)⟩⟩,⟨⟨⟨(R u7 Z293 7),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z997,Z4080,Z997,Z997⟩,(R Z1661 u161 161),Z2382⟩,⟨⟨Z459,Z3471,Z459,Z459⟩,Z1190,(R u100 Z1850 100),Z2571⟩,⟨⟨Z610,Z3825,Z610,Z610⟩,Z1375,(R u100 Z2043 100),(R u117 Z2742 117)⟩,⟨⟨(R u96 Z777 96),Z3975,(R u96 Z777 96),(R u96 Z777 96)⟩,Z1512,(R u100 Z2251 100),Z2859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z802 1),Z3980,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u96 Z1518 96),Z2259⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1002,Z4087,Z1002,Z1002⟩,(R u65 Z1679 65),(R u48 Z2387 48)⟩,⟨⟨Z469,Z3491,Z469,Z469⟩,(R u96 Z1198 96),Z1879,Z2580⟩,⟨⟨Z619,Z3896,Z619,Z619⟩,(R u27 Z1384 27),(R u57 Z2070 57),(R (R u117 Z2750 117) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2906,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z882,Z4004,Z882,Z882⟩,(R Z1558 u32 32),Z2306⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3301,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1071 6),Z4130,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1725,Z2422⟩,⟨⟨(R Z521 u91 91),Z3602,(R Z521 u91 91),(R Z521 u91 91)⟩,(R u121 Z1249 121),(R u6 Z1921 6),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u6 Z650 6),Z3918,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1425 u91 91),(R u121 Z2107 121),(R u117 Z2782 117)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3096,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u27 Z916 27),Z4026,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u96 Z1621 96),(R u48 Z2332 48)⟩,⟨⟨(R u65 Z399 65),Z3353,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u7 Z1116 7),Z4157,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1777 100),(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z555,Z3661,Z555,Z555⟩,(R (R Z1295 u58 58) u154 154),(R u7 Z1962 7),(R u100 Z2676 100)⟩,⟨⟨(R u7 Z691 7),Z3938,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1462,Z2156,Z2811⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3199,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z980,Z4049,Z980,Z980⟩,(R u96 Z1638 96),Z2361⟩,⟨⟨Z434,Z3417,Z434,Z434⟩,(R u71 Z1152 71),(R u100 Z1836 100),Z2541⟩,⟨⟨Z578,Z3767,Z578,Z578⟩,(R u27 Z1327 27),(R u71 Z2000 71),(R u100 Z2692 100)⟩,⟨⟨(R u71 Z729 71),Z3960,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1499,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z845,Z3984,Z845,Z845⟩,(R u96 Z1523 96),(R u100 Z2269 100)⟩,⟨⟨(R u71 Z308 71),Z3257,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z4114,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1687,(R u48 Z2392 48)⟩,⟨⟨Z478,Z3505,Z478,Z478⟩,(R u96 Z1207 96),(R u117 Z1884 117),(R Z2589 u122 122)⟩,⟨⟨(R Z628 u69 69),Z3900,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1391,(R u57 Z2078 57),Z2764⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2910,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z892 u81 81),Z4010,(R Z892 u81 81),(R Z892 u81 81)⟩,(R u96 Z1569 96),Z2313⟩,⟨⟨Z368,(R Z3311 u112 112),Z368,Z368⟩,⟨(R u6 Z1077 6),Z4136,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1733 100),(R Z2429 u112 112)⟩,⟨⟨Z527,Z3610,Z527,Z527⟩,Z1269,(R u70 Z1935 70),Z2626⟩,⟨⟨(R u70 Z664 70),Z3922,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1434,Z2122,(R u117 Z2786 117)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R Z3101 u122 122) u123 123),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R (R Z948 u81 81) u91 91),Z4031,(R (R Z948 u81 81) u91 91),(R (R Z948 u81 81) u91 91)⟩,(R u96 Z1626 96),Z2336⟩,⟨⟨(R u65 Z408 65),Z3376,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1124 7),Z4165,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1784,(R u57 Z2490 57)⟩,⟨⟨Z560,Z3670,Z560,Z560⟩,Z1301,(R u7 Z1971 7),Z2680⟩,⟨⟨(R u7 Z700 7),Z3942,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1471,Z2165,Z2815⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3206 u122 122) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z986,Z4056,Z986,Z986⟩,(R u1 Z1647 1),Z2372⟩,⟨⟨Z443,Z3427,Z443,Z443⟩,Z1158,(R u100 Z1841 100),Z2560⟩,⟨⟨Z590,Z3816,Z590,Z590⟩,(R u27 Z1336 27),Z2005,(R u117 Z2729 117)⟩,⟨⟨Z739,Z3966,Z739,Z739⟩,(R Z1504 u32 32),Z2207,(R u117 Z2844 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2892,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z852,Z3994,Z852,Z852⟩,Z1534,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u71 Z312 71),(R Z3261 u125 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u117 Z1039 117),Z4120,(R u117 Z1039 117),(R u117 Z1039 117)⟩,Z1701,Z2396⟩,⟨⟨Z487,Z3522,Z487,Z487⟩,(R u57 Z1223 57),(R u117 Z1892 117),(R Z2593 u122 122)⟩,⟨⟨Z633,Z3904,Z633,Z633⟩,(R u96 Z1414 96),Z2086,Z2768⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z2928 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z898,Z4014,Z898,Z898⟩,(R Z1586 u91 91),(R Z2323 u125 125)⟩,⟨⟨(R u1 Z377 1),Z3320,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1093 70),Z4147,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1757,(R Z2433 u112 112)⟩,⟨⟨Z533,Z3633,Z533,Z533⟩,Z1280,(R u70 Z1944 70),(R Z2641 u123 123)⟩,⟨⟨(R u70 Z673 70),Z3928,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1451 u61 61) u157 157),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2791⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3158,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z972 u148 148),Z4038,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u96 Z1630 96),(R u48 Z2341 48)⟩,⟨⟨Z417,Z3384,Z417,Z417⟩,(R u7 Z1130 7),(R u100 Z1826 100),(R u57 Z2503 57)⟩,⟨⟨Z565,Z3697,Z565,Z565⟩,Z1312,(R u7 Z1977 7),Z2684⟩,⟨⟨(R u7 Z706 7),Z3946,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1479 u125 125),(R Z2169 u122 122),(R Z2830 u53 53)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3210 u122 122),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z992,Z4061,Z992,Z992⟩,(R u1 Z1655 1),(R Z2378 u112 112)⟩,⟨⟨Z453,Z3446,Z453,Z453⟩,(R Z1184 u32 32),(R u100 Z1847 100),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R Z602 u5 5),Z3821,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R (R u27 Z1346 27) u59 59) u155 155),(R u48 Z2025 48),(R u117 Z2736 117)⟩,⟨⟨(R Z760 u32 32),Z3972,(R Z760 u32 32),(R Z760 u32 32)⟩,(R u96 Z1509 96),(R Z2220 u123 123),Z2849⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z2900,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z860,Z3998,Z860,Z860⟩,Z1549,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u96 Z3294 96),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u6 Z1063 6),Z4125,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1720 100),Z2408⟩,⟨⟨Z501,Z3547,Z501,Z501⟩,(R u57 (R u27 Z1231 27) 57),(R u6 Z1912 6),Z2610⟩,⟨⟨(R u6 Z642 6),Z3908,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u96 Z1418 96),(R u121 Z2100 121),(R Z2777 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u121 Z2944 121),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z905,Z4021,Z905,Z905⟩,(R u96 Z1617 96),(R Z2328 u125 125)⟩,⟨⟨(R u1 Z385 1),Z3327,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1102 70),Z4152,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1769 u36 36),(R u48 Z2450 48)⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3642,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R (R Z1291 u58 58) u154 154),(R u70 Z1950 70),(R Z2645 u123 123)⟩,⟨⟨(R u70 Z679 70),Z3934,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1456,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2796⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R (R Z976 u52 52) u148 148),Z4044,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R u96 Z1634 96),Z2346⟩,⟨⟨Z427,Z3390,Z427,Z427⟩,(R u71 Z1144 71),(R u100 Z1831 100),(R u121 Z2522 121)⟩,⟨⟨Z574,Z3750,Z574,Z574⟩,(R Z1319 u122 122),(R u71 Z1993 71),Z2688⟩,⟨⟨(R u71 Z721 71),Z3952,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1487,Z2185,(R u117 Z2835 117)⟩⟩,⟨⟨⟨(R u7 Z294 7),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z998,Z4081,Z998,Z998⟩,(R u65 Z1670 65),(R u48 Z2383 48)⟩,⟨⟨Z460,Z3472,Z460,Z460⟩,(R u96 Z1191 96),(R u100 Z1851 100),Z2573⟩,⟨⟨Z612,Z3854,Z612,Z612⟩,(R u27 Z1377 27),(R u100 Z2049 100),(R u117 Z2745 117)⟩,⟨⟨(R Z787 u112 112),Z3976,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1513,Z2252,Z2862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u1 Z804 1),Z3981,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u96 Z1519 96),(R u100 Z2263 100)⟩,⟨⟨(R u71 Z301 71),Z3245,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1003,Z4088,Z1003,Z1003⟩,(R u65 Z1681 65),(R u48 Z2388 48)⟩,⟨⟨Z472,Z3495,Z472,Z472⟩,(R u96 Z1200 96),Z1880,Z2583⟩,⟨⟨Z622,Z3897,Z622,Z622⟩,(R u27 Z1385 27),(R u57 Z2072 57),(R (R u117 Z2751 117) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2907,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z884,Z4007,Z884,Z884⟩,(R u96 Z1562 96),Z2307⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u96 Z3303 96),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1073 6),Z4131,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1727,Z2424⟩,⟨⟨(R Z524 u91 91),Z3603,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u121 Z1252 121),(R u6 Z1923 6),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u6 Z651 6),Z3919,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1428,(R u121 Z2109 121),(R u117 Z2783 117)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3098,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z921,Z4028,Z921,Z921⟩,(R u96 Z1622 96),(R u48 Z2333 48)⟩,⟨⟨(R u65 Z402 65),Z3372,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u7 Z1118 7),Z4162,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1778 100),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176)⟩,⟨⟨Z556,Z3663,Z556,Z556⟩,Z1297,(R u7 Z1965 7),Z2677⟩,⟨⟨(R u7 Z694 7),Z3939,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1465,Z2158,Z2812⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3200,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z981,Z4052,Z981,Z981⟩,(R u96 Z1639 96),Z2362⟩,⟨⟨Z437,Z3422,Z437,Z437⟩,(R u71 Z1153 71),(R u100 Z1837 100),Z2547⟩,⟨⟨Z579,Z3769,Z579,Z579⟩,(R u27 Z1328 27),(R u71 Z2002 71),(R u100 Z2693 100)⟩,⟨⟨(R u71 Z730 71),Z3961,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1500,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2887,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z847,Z3987,Z847,Z847⟩,Z1525,(R Z2272 u112 112)⟩,⟨⟨(R u71 Z309 71),(R (R Z3258 u123 123) u125 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z4116,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1693,Z2393⟩,⟨⟨(R u27 Z480 27),Z3517,(R u27 Z480 27),(R u27 Z480 27)⟩,Z1212,(R u117 Z1886 117),Z2590⟩,⟨⟨(R Z630 u69 69),Z3901,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1395,(R u57 Z2080 57),Z2765⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2911,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z894 u81 81),Z4011,(R Z894 u81 81),(R Z894 u81 81)⟩,(R u96 Z1570 96),Z2315⟩,⟨⟨(R u1 Z370 1),Z3317,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1086 70),Z4137,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1736,(R Z2430 u112 112)⟩,⟨⟨Z528,Z3611,Z528,Z528⟩,Z1274,(R u70 Z1938 70),Z2632⟩,⟨⟨(R u70 Z667 70),Z3925,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1436,Z2124,(R u117 Z2787 117)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z3102 u122 122) u123 123),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R (R Z950 u81 81) u91 91),Z4032,(R (R Z950 u81 81) u91 91),(R (R Z950 u81 81) u91 91)⟩,(R u96 Z1627 96),Z2337⟩,⟨⟨(R u65 Z409 65),Z3378,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1126 7),Z4166,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1786,(R u57 Z2496 57)⟩,⟨⟨Z561,Z3689,Z561,Z561⟩,Z1303,(R u7 Z1973 7),(R u100 Z2681 100)⟩,⟨⟨(R u7 Z701 7),Z3943,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1476 u125 125),(R Z2166 u122 122),Z2823⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3207 u122 122) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z988,Z4057,Z988,Z988⟩,(R u1 Z1649 1),Z2374⟩,⟨⟨Z448,Z3441,Z448,Z448⟩,Z1163,(R u100 Z1842 100),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨Z596,Z3817,Z596,Z596⟩,(R u27 Z1339 27),Z2011,(R u117 Z2730 117)⟩,⟨⟨(R u48 Z743 48),Z3967,(R u48 Z743 48),(R u48 Z743 48)⟩,(R Z1505 u32 32),Z2214,(R u117 Z2845 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2896,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z854,Z3995,Z854,Z854⟩,(R u27 Z1545 27),(R Z2298 u173 173)⟩,⟨⟨(R u71 Z313 71),(R (R Z3263 u123 123) u125 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u117 Z1045 117),Z4121,(R u117 Z1045 117),(R u117 Z1045 117)⟩,Z1710,Z2398⟩,⟨⟨(R u27 Z490 27),Z3524,(R u27 Z490 27),(R u27 Z490 27)⟩,(R u57 Z1225 57),(R u117 Z1895 117),Z2594⟩,⟨⟨(R u6 Z635 6),Z3905,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1415,(R u121 Z2093 121),Z2770⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u27 Z900 27),Z4015,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u96 Z1614 96),(R Z2325 u125 125)⟩,⟨⟨(R u1 Z379 1),Z3321,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1095 70),Z4149,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1760,(R u48 Z2437 48)⟩,⟨⟨Z538,Z3635,Z538,Z538⟩,Z1281,(R u70 Z1946 70),(R Z2642 u123 123)⟩,⟨⟨(R u70 Z674 70),Z3931,(R u70 Z674 70),(R u70 Z674 70)⟩,(R (R Z1452 u61 61) u157 157),(R (R (R Z2140 u44 44) u58 58) u170 170),Z2792⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3178,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R (R Z973 u52 52) u148 148),Z4039,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R u96 Z1631 96),(R u48 Z2342 48)⟩,⟨⟨Z421,Z3385,Z421,Z421⟩,(R Z1132 u151 151),(R u100 Z1827 100),(R Z2511 u53 53)⟩,⟨⟨Z566,Z3703,Z566,Z566⟩,Z1316,(R u7 Z1978 7),(R u100 Z2685 100)⟩,⟨⟨(R u71 Z714 71),Z3947,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1480 u125 125),Z2170,(R Z2832 u53 53)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3211,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z995,Z4062,Z995,Z995⟩,(R u1 Z1656 1),(R Z2379 u112 112)⟩,⟨⟨Z454,Z3469,Z454,Z454⟩,(R Z1187 u32 32),(R u100 Z1848 100),Z2568⟩,⟨⟨(R Z604 u5 5),Z3823,(R Z604 u5 5),(R Z604 u5 5)⟩,(R (R (R u27 Z1347 27) u59 59) u155 155),(R Z2034 u36 36),(R u117 Z2738 117)⟩,⟨⟨(R u96 Z768 96),Z3973,(R u96 Z768 96),(R u96 Z768 96)⟩,(R u96 Z1510 96),(R Z2221 u123 123),Z2850⟩⟩⟩,⟨⟨⟨⟨Z35,Z2902,Z35,Z35⟩,⟨Z863,Z4001,Z863,Z863⟩,Z1550,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3295,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u6 Z1065 6),Z4126,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1721 100),Z2419⟩,⟨⟨Z504,Z3550,Z504,Z504⟩,(R u57 (R u27 Z1232 27) 57),(R u6 Z1915 6),Z2613⟩,⟨⟨(R u6 Z644 6),Z3911,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u96 Z1419 96),(R u121 Z2102 121),(R Z2778 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z907 27),Z4022,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u96 Z1618 96),Z2329⟩,⟨⟨(R u1 Z386 1),Z3328,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1103 70),Z4154,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1773 100),(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3644,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R (R Z1292 u58 58) u154 154),(R u70 Z1951 70),(R Z2646 u123 123)⟩,⟨⟨Z682,Z3935,Z682,Z682⟩,Z1457,Z2144,Z2797⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R (R Z977 u52 52) u148 148),Z4045,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R u96 Z1635 96),Z2348⟩,⟨⟨Z428,Z3412,Z428,Z428⟩,(R u71 Z1146 71),(R u100 Z1832 100),(R u121 (R u117 Z2525 117) 121)⟩,⟨⟨Z575,Z3752,Z575,Z575⟩,(R Z1320 u122 122),(R u71 Z1994 71),(R u100 Z2689 100)⟩,⟨⟨(R u71 Z723 71),Z3957,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1488,Z2188,(R u117 Z2836 117)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z999,Z4083,Z999,Z999⟩,(R u65 Z1673 65),(R u48 Z2384 48)⟩,⟨⟨Z463,Z3475,Z463,Z463⟩,Z1193,Z1852,Z2574⟩,⟨⟨Z613,Z3866,Z613,Z613⟩,(R u27 Z1378 27),(R Z2061 u112 112),(R (R u117 Z2747 117) u125 125)⟩,⟨⟨(R u1 Z795 1),Z3977,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1514,Z2253,Z2863⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471334 ok2471334)
