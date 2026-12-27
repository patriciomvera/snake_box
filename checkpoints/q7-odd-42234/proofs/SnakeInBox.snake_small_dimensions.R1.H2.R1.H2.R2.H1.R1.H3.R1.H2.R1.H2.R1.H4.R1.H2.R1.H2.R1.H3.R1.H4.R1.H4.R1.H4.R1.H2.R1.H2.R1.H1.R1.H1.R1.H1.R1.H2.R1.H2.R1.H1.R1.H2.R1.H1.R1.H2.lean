import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2311898 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244315) (lf 155653) (lf 155653)) (lf 30239724199971) (lf 55531042021443) (lf 123710025195679)) (node (node (lf 9961593105864873607174) (lf 12483338298) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3288703013) (lf 12175256455500821782594) (lf 62129454227529)) (node (node (lf 711652314142883974) (lf 14630920282) (lf 711652314142883974) (lf 711652314142883974)) (lf 837769598262853778) (lf 132506252353743) (lf 132507057873101)) (node (node (lf 4228112411) (lf 125357748158536) (lf 4228112411) (lf 4228112411)) (lf 8389107741) (lf 119311307448473) (lf 141304224653501))) (node (node (node (lf 73733) (lf 3309867) (lf 73733) (lf 73733)) (lf 1384489) (lf 8412670170696942895236) (lf 15101321425)) (node (node (lf 1187977) (lf 16107217008) (lf 1187977) (lf 1187977)) (lf 1433647) (lf 5436448843) (lf 132506789388457)) (node (node (lf 7969822190145161576596) (lf 100065759117336) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101717107957927) (lf 14698586323) (lf 9298240007367613317292)) (node (node (lf 8191210140627843104918) (lf 15436824666) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 8523341879) (lf 14698569883) (lf 140754602934462))) (node (node (node (lf 1122313) (lf 3195211) (lf 1122313) (lf 1122313)) (lf 128104447402121) (lf 48933166964805) (lf 7181459491)) (node (node (lf 10403111059) (lf 13422878792) (lf 10403111059) (lf 10403111059)) (lf 12819226795) (lf 1695823) (lf 495455339820105770)) (node (node (lf 102815008776339) (lf 119858042454056) (lf 102815008776339) (lf 102815008776339)) (lf 12416516248) (lf 14564368533) (lf 508967238281003056)) (node (node (lf 2886000675) (lf 15705358442) (lf 2886000675) (lf 2886000675)) (lf 140200551833759) (lf 16980386005) (lf 3260675))) (node (node (node (lf 1286289) (lf 3219847) (lf 1286289) (lf 1286289)) (lf 102816082665643) (lf 114912455598217) (lf 129757943210180)) (node (node (lf 117108525703317) (lf 16912539772) (lf 117108525703317) (lf 117108525703317)) (lf 1080961229026328720) (lf 14966972619) (lf 59930565189709)) (node (node (lf 10805813403) (lf 131953610063926) (lf 10805813403) (lf 10805813403)) (lf 855787295844155546) (lf 6510288969) (lf 811059)) (node (lf 3020234789) (lf 6644342851) (lf 53332690034719) (lf 3211535)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244321) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 100616656707747) (lf 55531042086981) (lf 140202699612319)) (node (node (lf 1302663) (lf 14228168788) (lf 1302663) (lf 1302663)) (lf 7315365933) (lf 129206509478091) (lf 57731139051561)) (node (node (lf 1253401) (lf 15302008932) (lf 1253401) (lf 1253401)) (lf 4026941476) (lf 8855446076609906966672) (lf 130307900350637)) (node (node (lf 6375858207) (lf 138551887888456) (lf 6375858207) (lf 6375858207)) (lf 139100906021021) (lf 123159866572952) (lf 69826438225983))) (node (node (node (lf 1122437) (lf 3309873) (lf 1122437) (lf 1122437)) (lf 468400752277372964) (lf 4899528771) (lf 123710025179297)) (node (node (lf 1204243) (lf 17046741118) (lf 1204243) (lf 1204243)) (lf 7449485359) (lf 7315529805) (lf 1080992019110461608)) (node (node (lf 1269787) (lf 119856968712216) (lf 1269787) (lf 1269787)) (lf 105015642841255) (lf 14698569875) (lf 69826572574799)) (node (node (lf 2214830105) (lf 139652607492186) (lf 2214830105) (lf 2214830105)) (lf 34638576148511) (lf 120410684874907) (lf 141304358904033))) (node (node (node (lf 79791760605864921497911300) (lf 3342673) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8560118009301034123428) (lf 3837319128084159971396) (lf 59930162520101)) (node (node (lf 14161240211) (lf 14630838362) (lf 14161240211) (lf 14161240211)) (lf 3288719401) (lf 7449747535) (lf 130307900137643)) (node (node (lf 837756402579759250) (lf 128654135607336) (lf 837756402579759250) (lf 837756402579759250)) (lf 2287666513556575436826) (lf 6376022039) (lf 508966138500743216)) (node (node (lf 11208532131) (lf 131957099724906) (lf 11208532131) (lf 11208532131)) (lf 4228358193) (lf 16980287693) (lf 3350935))) (node (node (node (lf 1417349) (lf 1106053) (lf 1417349) (lf 1417349)) (lf 129205167038635) (lf 119311039013001) (lf 129757741613220)) (node (node (lf 1677910035) (lf 10201735192) (lf 1677910035) (lf 1677910035)) (lf 483379) (lf 53331750412365) (lf 68727060930661)) (node (node (lf 10805813397) (lf 116560715481146) (lf 10805813397) (lf 10805813397)) (lf 499771) (lf 729113) (lf 2023603)) (node (lf 88255274378863047984037892) (lf 13356277955) (lf 69825498701903) (lf 3326223)))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 125907571876035) (lf 1144037465621381278)) (node (node (lf 1695903) (lf 15033475168) (lf 1695903) (lf 1695903)) (lf 15906218155) (lf 120410416439491) (lf 7047028777)) (node (node (lf 18143619751945) (lf 15704662122) (lf 18143619751945) (lf 18143619751945)) (lf 1499191) (lf 6107603027) (lf 132507057823949)) (node (node (lf 12819112095) (lf 125358553464916) (lf 12819112095) (lf 12819112095)) (lf 138551150084252) (lf 423388398255423514) (lf 69826371108926))) (node (node (node (lf 73735) (lf 3195205) (lf 73735) (lf 73735)) (lf 97318121824421) (lf 113812943986883) (lf 17248821457)) (node (node (lf 5570207763) (lf 10201653272) (lf 5570207763) (lf 5570207763)) (lf 4228243495) (lf 13758980293) (lf 1925227)) (node (node (lf 50031738707987) (lf 128653061865496) (lf 50031738707987) (lf 50031738707987)) (lf 9076653869361651925158) (lf 48384216547396) (lf 13503521126143666798638)) (node (node (lf 123705863954585) (lf 131956428636256) (lf 123705863954585) (lf 123705863954585)) (lf 69823216672799) (lf 16980386011) (lf 141304291786976))) (node (node (node (lf 7379454313395251101828) (lf 3309933) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 8560118009301034107016) (lf 119310502125765) (lf 486445941139456068)) (node (node (lf 1946329107) (lf 15301927012) (lf 1946329107) (lf 1946329107)) (lf 7583703085) (lf 6375989319) (lf 129758144315562)) (node (node (lf 1286173) (lf 102266795671606) (lf 1286173) (lf 1286173)) (lf 105016045559987) (lf 48384015122454) (lf 141303419314353)) (node (node (lf 12013854883) (lf 139654083887216) (lf 12013854883) (lf 12013854883)) (lf 4161241136) (lf 1135030266031145116) (lf 3260681))) (node (node (node (lf 1679533) (lf 1187973) (lf 1679533) (lf 1679533)) (lf 129205167022243) (lf 8560226109437932765320) (lf 135255501365446)) (node (node (lf 2080563219) (lf 12215001142) (lf 2080563219) (lf 2080563219)) (lf 3691405347) (lf 62128917192783) (lf 68727060930605)) (node (node (lf 1286293) (lf 15436562490) (lf 1286293) (lf 1286293)) (lf 4094124077) (lf 5973385289) (lf 17114783927)) (node (lf 125905692598437) (lf 14161600707) (lf 6376087583) (lf 3277077)))) (node (node (node (node (lf 1597587) (lf 3309863) (lf 1597587) (lf 1597587)) (lf 127005875364007) (lf 125908377215173) (lf 53332622901280)) (node (node (lf 139273) (lf 1884293) (lf 139273) (lf 139273)) (lf 12684992677) (lf 981897982156300482) (lf 132506789404873)) (node (node (lf 396334361072533512) (lf 16912621692) (lf 396334361072533512) (lf 396334361072533512)) (lf 34088551858198) (lf 680003) (lf 139104127590605)) (node (node (lf 14966579355) (lf 138552693194836) (lf 14966579355) (lf 14966579355)) (lf 4228341791) (lf 14967070931) (lf 140204310257855))) (node (node (node (lf 1122439) (lf 3211591) (lf 1122439) (lf 1122439)) (lf 101716705222823) (lf 927851487757353094) (lf 7181475939)) (node (node (lf 10134659219) (lf 12214919222) (lf 10134659219) (lf 10134659219)) (lf 11879702699) (lf 15906513101) (lf 59930565173291)) (node (node (lf 102815008792731) (lf 100066832859176) (lf 102815008792731) (lf 102815008792731)) (lf 9076653868811560468630) (lf 14564368595) (lf 62129856946257)) (node (node (lf 2617548835) (lf 128658162139236) (lf 2617548835) (lf 2617548835)) (lf 140200551866551) (lf 14698586269) (lf 3195139))) (node (node (node (lf 368669) (lf 3309935) (lf 368669) (lf 368669)) (lf 58827831861283) (lf 114912455614601) (lf 486445941139210276)) (node (node (lf 5704491029) (lf 15704580202) (lf 5704491029) (lf 5704491029)) (lf 132503030849709) (lf 14027448523) (lf 68727060930667)) (node (node (lf 2214830101) (lf 123157516910646) (lf 2214830101) (lf 2214830101)) (lf 105015911276699) (lf 6510288981) (lf 1085497268139327664)) (node (lf 2751766563) (lf 1597507) (lf 1826911) (lf 3260685))) (node (node (node (lf 647185) (lf 11275378728) (lf 647185) (lf 647185)) (lf 1053944579064422562) (lf 1663051) (lf 1108013067185733798)) (node (node (lf 87421443301523) (lf 13422960712) (lf 87421443301523) (lf 87421443301523)) (lf 12282388643) (lf 62128917192777) (lf 110016824881924623630434348)) (node (node (lf 2214846487) (lf 139650460008506) (lf 2214846487) (lf 2214846487)) (lf 499757) (lf 6510288921) (lf 8389492796)) (node (lf 1026915284316102788) (lf 46734143692867) (lf 8523603999) (lf 3277079))))) (node (node (node (node (node (lf 286725) (lf 3277083) (lf 286725) (lf 286725)) (lf 10846892702916925472774) (lf 46734412161093) (lf 140202833862863)) (node (node (lf 1302673) (lf 13422362629) (lf 1302673) (lf 1302673)) (lf 7315267629) (lf 12175328513094859710530) (lf 62129454227497)) (node (node (lf 819738705199775878) (lf 15033171985) (lf 819738705199775878) (lf 819738705199775878)) (lf 4094058533) (lf 132506252353741) (lf 132507057873069)) (node (node (lf 6375596059) (lf 15436677192) (lf 6375596059) (lf 6375596059)) (lf 8389107757) (lf 123709622395033) (lf 17249050813))) (node (node (node (lf 172037) (lf 3178801) (lf 172037) (lf 172037)) (lf 26940786663461) (lf 8412670172895966150788) (lf 17248821471)) (node (node (lf 1319057) (lf 16912449541) (lf 1319057) (lf 1319057)) (lf 3288719403) (lf 5167996997) (lf 128108474212521)) (node (node (lf 7969822186296669536392) (lf 102264782405656) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015777091751) (lf 14295916739) (lf 69826572574827)) (node (node (lf 1318945) (lf 128657491050586) (lf 1318945) (lf 1318945)) (lf 8523341871) (lf 14698504347) (lf 140204243140798))) (node (node (node (lf 40134926082057) (lf 3244363) (lf 40134926082057) (lf 40134926082057)) (lf 128105521160357) (lf 40136939708425) (lf 13060772240729089523746)) (node (node (lf 12013723795) (lf 14227767303) (lf 12013723795) (lf 12013723795)) (lf 12819226791) (lf 5436465227) (lf 495455339819909162)) (node (node (lf 120407194820755) (lf 123156577386536) (lf 120407194820755) (lf 120407194820755)) (lf 1531963) (lf 14295802005) (lf 4169459615997977296944)) (node (node (lf 3422871587) (lf 16108011632) (lf 3422871587) (lf 3422871587)) (lf 860289795624386718) (lf 15101239453) (lf 3293443))) (node (node (node (lf 1417361) (lf 57349) (lf 1417361) (lf 1417361)) (lf 129204361732267) (lf 128107668906181) (lf 129757943210148)) (node (node (lf 702645114753925252) (lf 17046683655) (lf 702645114753925252) (lf 702645114753925252)) (lf 1080961229026295952) (lf 14966972615) (lf 59930565189677)) (node (node (lf 10537361557) (lf 138550679928886) (lf 10537361557) (lf 10537361557)) (lf 846779546229620890) (lf 794713) (lf 679987)) (node (lf 55528357437477) (lf 5033746499) (lf 6510338127) (lf 3244303)))) (node (node (node (node (lf 1204357) (lf 3277089) (lf 1204357) (lf 1204357)) (lf 127004935774371) (lf 97926090784102505085681668) (lf 1144037465621479630)) (node (node (lf 1433735) (lf 14630469637) (lf 1433735) (lf 1433735)) (lf 11879686315) (lf 120410282221763) (lf 7584161865)) (node (node (lf 18143619768341) (lf 1884177) (lf 18143619768341) (lf 18143619768341)) (lf 4026941460) (lf 8855446076609772716176) (lf 139104127639757)) (node (node (lf 3468267126628559306774) (lf 139651399532616) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 103916332482716) (lf 1794139) (lf 8523726942))) (node (node (node (lf 1220741) (lf 3309887) (lf 1220741) (lf 1220741)) (lf 468396903785332744) (lf 5302198343) (lf 141302345490593)) (node (node (lf 1543675923) (lf 1187847) (lf 1543675923) (lf 1543675923)) (lf 3154468903) (lf 7315497029) (lf 1049465172316979368)) (node (node (lf 17044376608787) (lf 123155503644696) (lf 17044376608787) (lf 17044376608787)) (lf 105015642841239) (lf 981901281160872082) (lf 69826572574767)) (node (node (lf 6509830173) (lf 125359358771296) (lf 6509830173) (lf 6509830173)) (lf 69823216705591) (lf 999919527894007962) (lf 141304224686305))) (node (node (node (lf 110512261243017) (lf 3318163) (lf 110512261243017) (lf 110512261243017)) (lf 8560081976655523119240) (lf 3837319128084159971336) (lf 55531981545509)) (node (node (lf 7748434236364146507923) (lf 15033171975) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62125695688745) (lf 5302214727) (lf 15839617226)) (node (node (lf 981871590655615122) (lf 131952670539816) (lf 981871590655615122) (lf 981871590655615122)) (lf 279256166205636650) (lf 6375923735) (lf 141303419347177)) (node (node (lf 11476967587) (lf 138554169589866) (lf 11476967587) (lf 11476967587)) (lf 4228358177) (lf 16980287645) (lf 3178761))) (node (node (node (lf 1679493) (lf 139269) (lf 1679493) (lf 1679493)) (lf 102816082649251) (lf 128107132035209) (lf 135805324288199)) (node (node (lf 30238650343447) (lf 11274616849) (lf 30238650343447) (lf 30238650343447)) (lf 417827) (lf 62127843434573) (lf 62129722662989)) (node (node (lf 12684894365) (lf 119859250413626) (lf 12684894365) (lf 12684894365)) (lf 4094124077) (lf 53332287332425) (lf 1728691)) (node (lf 95119098552483) (lf 13624713411) (lf 69825498701855) (lf 3178773)))) (node (node (node (node (lf 1335431) (lf 3162407) (lf 1335431) (lf 1335431)) (lf 100617059360931) (lf 125908377182403) (lf 1843297)) (node (node (lf 1695919) (lf 15301640197) (lf 1695919) (lf 1695919)) (lf 11879686309) (lf 129206509461699) (lf 132506789404901)) (node (node (lf 396334361072549908) (lf 16107044881) (lf 396334361072549908) (lf 396334361072549908)) (lf 34638307680279) (lf 5704933443) (lf 132507057823917)) (node (node (lf 14966595743) (lf 15436775508) (lf 14966595743) (lf 14966595743)) (lf 1564735) (lf 51683154083866) (lf 141304358953183))) (node (node (node (lf 188423) (lf 3227973) (lf 188423) (lf 188423)) (lf 101716168335525) (lf 127007083520195) (lf 17248821409)) (node (node (lf 1812127763) (lf 11274616839) (lf 1812127763) (lf 1812127763)) (lf 7449468967) (lf 1679563) (lf 61030211084387)) (node (node (lf 10404224882845128286226) (lf 131951596797976) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 9076653869361651925142) (lf 48384216547348) (lf 13503584176538449985582)) (node (node (lf 123705863938201) (lf 138553498501216) (lf 123705863938201) (lf 123705863938201)) (lf 96114251522628260181950494) (lf 15101288605) (lf 141304157569248))) (node (node (node (lf 237585) (lf 3342701) (lf 237585) (lf 237585)) (lf 1400875) (lf 128106595147973) (lf 486445941139456036)) (node (node (lf 5704425491) (lf 1884167) (lf 5704425491) (lf 5704425491)) (lf 7583703081) (lf 7449731143) (lf 15772237994)) (node (node (lf 2214830107) (lf 109963377180726) (lf 2214830107) (lf 2214830107)) (lf 105016045559963) (lf 51682952658966) (lf 132506789224625)) (node (node (lf 12013887651) (lf 139654889193596) (lf 12013887651) (lf 12013887651)) (lf 4161241120) (lf 1135030266031079580) (lf 3178765))) (node (node (node (lf 918828892453732484) (lf 10200743941) (lf 918828892453732484) (lf 918828892453732484)) (lf 837765199746654370) (lf 8560262138234951729288) (lf 135255501365414)) (node (node (lf 3691175955) (lf 12482723857) (lf 3691175955) (lf 3691175955)) (lf 3959840803) (lf 53331750395977) (lf 68726792429645)) (node (node (lf 1548445) (lf 128655343566906) (lf 1548445) (lf 1548445)) (lf 4094124061) (lf 5973385241) (lf 16577781943)) (node (lf 774711505958748292) (lf 14161633475) (lf 69825364451407) (lf 3162391)))) (node (node (node (node (lf 1597603) (lf 3162411) (lf 1597603) (lf 1597603)) (lf 6715398561535624495238) (lf 125908377247941) (lf 436900846807679008)) (node (node (lf 270353) (lf 15704342533) (lf 270353) (lf 270353)) (lf 15906218149) (lf 1053955576194228418) (lf 132506789404841)) (node (node (lf 119307817394327) (lf 17046683665) (lf 119307817394327) (lf 119307817394327)) (lf 30239925518358) (lf 679955) (lf 139104127590573)) (node (node (lf 12819095703) (lf 139652204838996) (lf 12819095703) (lf 12819095703)) (lf 8523341883) (lf 14967070923) (lf 140754603131102))) (node (node (node (lf 1237127) (lf 3227975) (lf 1237127) (lf 1237127)) (lf 97318121824393) (lf 1035941177349128326) (lf 6778806339)) (node (node (lf 10403094675) (lf 12482723847) (lf 10403094675) (lf 10403094675)) (lf 11879702695) (lf 1679557) (lf 61030076801099)) (node (node (lf 120407194837147) (lf 102265856147496) (lf 120407194837147) (lf 120407194837147)) (lf 101717107875993) (lf 14295916741) (lf 62129856716849)) (node (node (lf 2885984291) (lf 131956697071716) (lf 2885984291) (lf 2885984291)) (lf 140200551866543) (lf 16980336845) (lf 3219847))) (node (node (node (lf 630813) (lf 3342703) (lf 630813) (lf 630813)) (lf 10994520702001000833058) (lf 128107668906183) (lf 130307766132933)) (node (node (lf 83418980732527781374738436) (lf 16107044871) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 132503030849705) (lf 14027448519) (lf 62129722712141)) (node (node (lf 4093911069) (lf 125356540198966) (lf 4093911069) (lf 4093911069)) (lf 105015911211163) (lf 5973385289) (lf 1153054011597390000)) (node (lf 3020202019) (lf 4765294659) (lf 6510338139) (lf 3293453))) (node (node (node (lf 385055) (lf 12214255621) (lf 385055) (lf 385055)) (lf 1417261) (lf 58829979623499) (lf 135255433986214)) (node (node (lf 100615582834835) (lf 14227767313) (lf 100615582834835) (lf 100615582834835)) (lf 12282388627) (lf 101553310987325458780586000) (lf 110016824868412175078228012)) (node (node (lf 4228128799) (lf 116561655005256) (lf 4228128799) (lf 4228128799)) (lf 499741) (lf 5973286937) (lf 1024060)) (node (lf 1368103) (lf 55530236715075) (lf 105785658228184424664121374) (lf 3326231))))) (node (node (node (node (node (lf 286739) (lf 3178785) (lf 286739) (lf 286739)) (lf 10846928735012479320070) (lf 55530505183301) (lf 140202833862815)) (node (node (lf 1433745) (lf 13422862408) (lf 1433745) (lf 1433745)) (lf 4094009381) (lf 113813212455107) (lf 7047258185)) (node (node (lf 819742003801809030) (lf 15033573472) (lf 819742003801809030) (lf 819742003801809030)) (lf 4094058517) (lf 132506252353737) (lf 139104127639781)) (node (node (lf 4228112407) (lf 128656283091016) (lf 4228112407) (lf 4228112407)) (lf 8389107741) (lf 123159866671304) (lf 140754468831420))) (node (node (node (lf 303109) (lf 3211569) (lf 303109) (lf 303109)) (lf 57727649128487) (lf 8412670172896167501956) (lf 123710025179345)) (node (node (lf 1450129) (lf 16912523388) (lf 1450129) (lf 1450129)) (lf 3288719399) (lf 7315497035) (lf 132506789159081)) (node (node (lf 7969822190145161576584) (lf 109961363914776) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015777091735) (lf 14295916691) (lf 62129856929871)) (node (node (lf 53328528793625) (lf 131956025983066) (lf 53328528793625) (lf 53328528793625)) (lf 8523341855) (lf 122610245066907) (lf 141304359002353))) (node (node (node (lf 79790579942186610048679940) (lf 3178833) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128105521160329) (lf 48933703852103) (lf 1876069)) (node (node (lf 14161207443) (lf 14228185172) (lf 14161207443) (lf 14161207443)) (lf 855780697969082534) (lf 5436465223) (lf 486447590205374506)) (node (node (lf 120409073901723) (lf 125355600674856) (lf 120409073901723) (lf 120409073901723)) (lf 33539064487963) (lf 972894631594852500) (lf 508967238280806448)) (node (node (lf 6644097059) (lf 16913318012) (lf 6644097059) (lf 6644097059)) (lf 1144019321196232862) (lf 16980385997) (lf 3318163))) (node (node (node (lf 1679505) (lf 1105925) (lf 1679505) (lf 1679505)) (lf 102815948431523) (lf 128106595131529) (lf 1062977070777794724)) (node (node (lf 954848892909928580) (lf 17046757502) (lf 954848892909928580) (lf 954848892909928580)) (lf 1466419) (lf 999913480378728646) (lf 68726792478797)) (node (node (lf 12684861595) (lf 139650191573046) (lf 12684861595) (lf 12684861595)) (lf 855786745484361882) (lf 6510288921) (lf 6577340466)) (node (lf 6778331173) (lf 6644359235) (lf 8523620447) (lf 3260687)))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 1335429) (lf 1335429)) (lf 100617059377319) (lf 97926681079912863791333380) (lf 1008928926708908190)) (node (node (lf 1695879) (lf 14630821978) (lf 1695879) (lf 1695879)) (lf 11611234469) (lf 129206375243971) (lf 7584161833)) (node (node (lf 18143619768329) (lf 1884305) (lf 18143619768329) (lf 18143619768329)) (lf 3355738132) (lf 1728595) (lf 139104127639725)) (node (node (lf 10805829787) (lf 119860995244116) (lf 10805829787) (lf 10805829787)) (lf 138551150198956) (lf 52232909905947) (lf 8523726910))) (node (node (node (lf 1351813) (lf 3350935) (lf 1351813) (lf 1351813)) (lf 468400752277372936) (lf 5302181955) (lf 17248821465)) (node (node (lf 1812111379) (lf 1187975) (lf 1812111379) (lf 1812111379)) (lf 4228243499) (lf 486432745389113412) (lf 1080992019110232232)) (node (node (lf 50031738724379) (lf 125354526933016) (lf 50031738724379) (lf 50031738724379)) (lf 105015642742935) (lf 1744981) (lf 69826438324303)) (node (node (lf 6509830169) (lf 15436873824) (lf 6509830169) (lf 6509830169)) (lf 69823216705583) (lf 15101288661) (lf 141304291885296))) (node (node (node (lf 6198790635083801870468) (lf 3342687) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8560118005452542083208) (lf 3837319128084159954952) (lf 57731139018789)) (node (node (lf 1220629) (lf 15033491552) (lf 1220629) (lf 1220629)) (lf 7583703087) (lf 6375989323) (lf 15839617194)) (node (node (lf 981886983952629915) (lf 138549740404776) (lf 981886983952629915) (lf 981886983952629915)) (lf 279256166205636634) (lf 51682952757318) (lf 141303419347121)) (node (node (lf 12013838499) (lf 139653681234026) (lf 12013838499) (lf 12013838499)) (lf 4228259873) (lf 1135030266031145164) (lf 3211529))) (node (node (node (lf 1417373) (lf 1187845) (lf 1417373) (lf 1417373)) (lf 129204361715875) (lf 8560262142083443769540) (lf 135805324288167)) (node (node (lf 2080579607) (lf 11275477032) (lf 2080579607) (lf 2080579607)) (lf 417811) (lf 53331750412361) (lf 62129722662957)) (node (node (lf 1319069) (lf 123157785346106) (lf 1319069) (lf 1319069)) (lf 4094124061) (lf 6510288981) (lf 16510501042)) (node (lf 125905424130211) (lf 14161584323) (lf 6376087631) (lf 3195157)))) (node (node (node (node (lf 1597575) (lf 3211559) (lf 1597575) (lf 1597575)) (lf 127005338427555) (lf 117111747322053) (lf 53332689952801)) (node (node (lf 927837191354318982) (lf 15301910628) (lf 927837191354318982) (lf 927837191354318982)) (lf 12685025453) (lf 129207314800843) (lf 128108608659657)) (node (node (lf 396330512580509704) (lf 16107315312) (lf 396330512580509704) (lf 396330512580509704)) (lf 34638307581975) (lf 5704933395) (lf 139104396091597)) (node (node (lf 10671579287) (lf 128657088397396) (lf 10671579287) (lf 10671579287)) (lf 4228341815) (lf 50033282596890) (lf 141304358953151))) (node (node (node (lf 319495) (lf 3342661) (lf 319495) (lf 319495)) (lf 92919941079177) (lf 127007486189767) (lf 141302345375905)) (node (node (lf 3422740499) (lf 11275395112) (lf 3422740499) (lf 3422740499)) (lf 7449600047) (lf 15906480331) (lf 61030211084363)) (node (node (lf 10404368998033204142098) (lf 138548666662936) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9076626847213796245654) (lf 396363501956268052) (lf 1974385)) (node (node (lf 1008894837821505680) (lf 139653010145376) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 105015911309487) (lf 14698586317) (lf 3162371))) (node (node (node (lf 368657) (lf 3162479) (lf 368657) (lf 368657)) (lf 58827831877675) (lf 110514274869385) (lf 468429893160960036)) (node (node (lf 1946361877) (lf 1884295) (lf 1946361877) (lf 1946361877)) (lf 91882494582086001678942224) (lf 7449862223) (lf 1941613)) (node (node (lf 1946378261) (lf 116560447045686) (lf 1946378261) (lf 1946378261)) (lf 103916399648939) (lf 51682550005782) (lf 1153054011597586640)) (node (lf 801734203301724323) (lf 4161142816) (lf 1135026967093543068) (lf 3195149))) (node (node (node (lf 253969) (lf 10201636888) (lf 253969) (lf 253969)) (lf 1053937981860438178) (lf 8560262142083443769480) (lf 127558852591782)) (node (node (lf 3691241495) (lf 12483436602) (lf 3691241495) (lf 3691241495)) (lf 3959840787) (lf 62127843418185) (lf 68726792429613)) (node (node (lf 1302559) (lf 131953878499386) (lf 1302559) (lf 1302559)) (lf 8389107771) (lf 6510288969) (lf 2072701)) (node (lf 1026913085091496068) (lf 945866985711370435) (lf 69825364451359) (lf 3211543)))) (node (node (node (node (lf 873787397950718084) (lf 3195179) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486285992611741450374) (lf 7822338331541218279556) (lf 53332220182560)) (node (node (lf 401425) (lf 15704563818) (lf 401425) (lf 401425)) (lf 15906349229) (lf 1053962173398221003) (lf 128108608430249)) (node (node (lf 6789122479188201341064) (lf 17046839422) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 34088551759894) (lf 6107586627) (lf 9298240007368015970476)) (node (node (lf 14966579351) (lf 123159932829786) (lf 14966579351) (lf 14966579351)) (lf 4228309039) (lf 14967070875) (lf 140754603131070))) (node (node (node (lf 1368199) (lf 3342663) (lf 1368199) (lf 1368199)) (lf 101716168335497) (lf 1646665) (lf 6778806307)) (node (node (lf 12013707411) (lf 12483354682) (lf 12013707411) (lf 12013707411)) (lf 12819243183) (lf 15906480325) (lf 61030076801067)) (node (node (lf 102814874558611) (lf 109962437656616) (lf 102814874558611) (lf 102814874558611)) (lf 12416630952) (lf 14295916693) (lf 62129722499121)) (node (node (lf 3422855203) (lf 138553766936676) (lf 3422855203) (lf 3422855203)) (lf 140200551866527) (lf 16980336797) (lf 3227907))) (node (node (node (lf 630829) (lf 3252619) (lf 630829) (lf 630829)) (lf 10994736874783114616866) (lf 128106595147913) (lf 130307766132901)) (node (node (lf 86321931657363) (lf 16107233392) (lf 86321931657363) (lf 86321931657363)) (lf 132503030833321) (lf 14966989007) (lf 62129722712109)) (node (node (lf 4093878293) (lf 15436529718) (lf 4093878293) (lf 4093878293)) (lf 855787295844221098) (lf 729173) (lf 1153054011328954544)) (node (lf 55528357404707) (lf 5033730115) (lf 53332690034767) (lf 3326221))) (node (node (node (lf 647199) (lf 12214902838) (lf 647199) (lf 647199)) (lf 3288703019) (lf 58829979639883) (lf 1908841)) (node (node (lf 100615985504407) (lf 14228267092) (lf 100615985504407) (lf 100615985504407)) (lf 12550824099) (lf 101553901283135817486237712) (lf 132507057873125)) (node (node (lf 6375612447) (lf 119860189937736) (lf 6375612447) (lf 6375612447)) (lf 1024061) (lf 123709622493385) (lf 8389492796)) (node (lf 30239321546787) (lf 46734412128323) (lf 123710025195727) (lf 3162395))))) (node (node (node (node (node (lf 548883) (lf 3211553) (lf 548883) (lf 548883)) (lf 96218610196643) (lf 55531042054213) (lf 140202699612367)) (node (node (lf 1695889) (lf 14227767301) (lf 1695889) (lf 1695889)) (lf 7315234853) (lf 120410416455883) (lf 7047258153)) (node (node (lf 819742003734659206) (lf 15301640209) (lf 819742003734659206) (lf 819742003734659206)) (lf 3422855189) (lf 8265082710607389065360) (lf 130307900350669)) (node (node (lf 6375596055) (lf 131954818023496) (lf 6375596055) (lf 6375596055)) (lf 139100906021037) (lf 123159866671256) (lf 2089087))) (node (node (node (lf 565253) (lf 3244337) (lf 565253) (lf 565253)) (lf 216195324652584968) (lf 1630279) (lf 141302345490649)) (node (node (lf 1712273) (lf 17046683653) (lf 1712273) (lf 1712273)) (lf 4228259887) (lf 5436448837) (lf 1080992019110461640)) (node (node (lf 7969822190145161560200) (lf 116558433779736) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101717107859607) (lf 14698569923) (lf 62129856929839)) (node (node (lf 6509830175) (lf 138553095848026) (lf 6509830175) (lf 6509830175)) (lf 34638576148527) (lf 122610245001371) (lf 141304359002337))) (node (node (node (lf 79791760533807327459983364) (lf 3211601) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 6789194545579406164104) (lf 44535120437257) (lf 59930162520133)) (node (node (lf 12013756563) (lf 14630469639) (lf 12013756563) (lf 12013756563)) (lf 1450033) (lf 6376005711) (lf 495454789460115498)) (node (node (lf 120409073868947) (lf 15436415016) (lf 120409073868947) (lf 120409073868947)) (lf 34638576115739) (lf 6376071191) (lf 508967238012370992)) (node (node (lf 3615787041520735256611) (lf 17047535742) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 1144019320927797406) (lf 16980385949) (lf 3326211))) (node (node (node (lf 1286277) (lf 1089543) (lf 1286277) (lf 1286277)) (lf 129204227498147) (lf 128107668971721) (lf 127558718357668)) (node (node (lf 1237015) (lf 10200743953) (lf 1237015) (lf 1237015)) (lf 450611) (lf 1712209) (lf 68726792478765)) (node (node (lf 1286299) (lf 109963645616186) (lf 1286299) (lf 1286299)) (lf 1548349) (lf 729161) (lf 2023635)) (node (lf 6778363941) (lf 6644392003) (lf 6510338079) (lf 3293455)))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 1597573) (lf 1597573)) (lf 127005338443943) (lf 117111478853827) (lf 1144037465621479582)) (node (node (lf 1433759) (lf 15033171973) (lf 1433759) (lf 1433759)) (lf 12684992683) (lf 129207314784459) (lf 62129453998121)) (node (node (lf 48930482233367) (lf 15704342545) (lf 48930482233367) (lf 48930482233367)) (lf 4026826772) (lf 696403) (lf 139104396091621)) (node (node (lf 10805829783) (lf 123159530176596) (lf 10805829783) (lf 10805829783)) (lf 138551150198940) (lf 51683154083914) (lf 8523595838))) (node (node (node (lf 1613957) (lf 3178821) (lf 1613957) (lf 1613957)) (lf 468400752277356552) (lf 12027628456416746422278) (lf 15101272225)) (node (node (lf 3422724115) (lf 10200743943) (lf 3422724115) (lf 3422724115)) (lf 7449468971) (lf 14027432139) (lf 1080992018976014504)) (node (node (lf 50031738740763) (lf 15436283928) (lf 50031738740763) (lf 50031738740763)) (lf 7010591510958326464662) (lf 46734814781461) (lf 69826438324271)) (node (node (lf 87046200935750735069642768) (lf 128657893703776) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 69823216672815) (lf 15101288653) (lf 141304291885280))) (node (node (node (lf 7379382255801213173892) (lf 3309923) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 8560118009301034123400) (lf 114912455614661) (lf 59930162274341)) (node (node (lf 1677893651) (lf 15301640199) (lf 1677893651) (lf 1677893651)) (lf 3288703017) (lf 7449731147) (lf 129758144315562)) (node (node (lf 981886983818403986) (lf 139649252048936) (lf 981886983818403986) (lf 981886983818403986)) (lf 270248416591036442) (lf 51682952757270) (lf 141303419314385)) (node (node (lf 11476983971) (lf 138554572243056) (lf 11476983971) (lf 11476983971)) (lf 4094042145) (lf 1008926177527169180) (lf 3227913))) (node (node (node (lf 1679517) (lf 1089553) (lf 1679517) (lf 1679517)) (lf 129205167055019) (lf 7969930299079227113608) (lf 128108608413863)) (node (node (lf 3691192343) (lf 12214255633) (lf 3691192343) (lf 3691192343)) (lf 3959873587) (lf 62127843434569) (lf 68727060930637)) (node (node (lf 12684861589) (lf 125356808634426) (lf 12684861589) (lf 12684861589)) (lf 8389107771) (lf 53332287332377) (lf 17114783975)) (node (lf 125905692565667) (lf 13624729795) (lf 8523604059) (lf 3227925)))) (node (node (node (node (lf 1335443) (lf 3227943) (lf 1335443) (lf 1335443)) (lf 127005875298467) (lf 125907840344261) (lf 53332622901328)) (node (node (lf 1187857) (lf 1884165) (lf 1187857) (lf 1187857)) (lf 15906250925) (lf 129207314768067) (lf 128108608659625)) (node (node (lf 396334361072549896) (lf 16912449553) (lf 396334361072549896) (lf 396334361072549896)) (lf 34088551858214) (lf 745555) (lf 139104396091565)) (node (node (lf 12819095707) (lf 131955623329876) (lf 12819095707) (lf 12819095707)) (lf 4228341807) (lf 423388398255423514) (lf 141304358756543))) (node (node (node (lf 581639) (lf 3162439) (lf 581639) (lf 581639)) (lf 128104447402149) (lf 127007486173379) (lf 9445746397715736690848)) (node (node (lf 5570224147) (lf 12214255623) (lf 5570224147) (lf 5570224147)) (lf 4058562945784431853606) (lf 14027432133) (lf 59930565173323)) (node (node (lf 87421711769747) (lf 139648178307096) (lf 87421711769747) (lf 87421711769747)) (lf 9076653869361651826838) (lf 48384216432660) (lf 62129856946281)) (node (node (lf 1335331) (lf 15436906596) (lf 1335331) (lf 1335331)) (lf 105015911309471) (lf 16980336853) (lf 3187075))) (node (node (node (lf 630801) (lf 3285391) (lf 630801) (lf 630801)) (lf 58827831894059) (lf 119311039013063) (lf 486444291670442020)) (node (node (lf 5704458261) (lf 15704342535) (lf 5704458261) (lf 5704458261)) (lf 97318524526761) (lf 4058707078566841499718) (lf 62129722712165)) (node (node (lf 4093878299) (lf 119858981978166) (lf 4093878299) (lf 4093878299)) (lf 105015911276715) (lf 1777753) (lf 1153054011597586608)) (node (lf 1351717) (lf 4026925088) (lf 1135030265628426396) (lf 3244301))) (node (node (node (lf 385041) (lf 11274616837) (lf 385041) (lf 385041)) (lf 1053944578930204834) (lf 8560262142083443753096) (lf 1108013067185733798)) (node (node (lf 84022336846697872777953286) (lf 13422362641) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12550856883) (lf 62128917192781) (lf 110016382146554406048989228)) (node (node (lf 2214846491) (lf 138550948364346) (lf 2214846491) (lf 2214846491)) (lf 68723570860077) (lf 53332287234073) (lf 1024108)) (node (lf 1026915284114751620) (lf 1613893) (lf 8523604047) (lf 3227927)))) (node (node (node (node (lf 1089541) (lf 3260715) (lf 1089541) (lf 1089541)) (lf 8486322024707362447494) (lf 8412634141899923931268) (lf 15101321433)) (node (node (lf 663569) (lf 16107044869) (lf 663569) (lf 663569)) (lf 8707709976289488486564) (lf 1679437) (lf 132506789388489)) (node (node (lf 7969714099905612644488) (lf 92369177608216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015777091763) (lf 6107586579) (lf 9298226494919463764140)) (node (node (lf 14966841503) (lf 125358956118106) (lf 14966841503) (lf 14966841503)) (lf 4228309023) (lf 14698569931) (lf 1153061708849987774))) (node (node (node (lf 1630343) (lf 3162443) (lf 1630343) (lf 1630343)) (lf 128105521160359) (lf 44535120453701) (lf 7181459523)) (node (node (lf 14161191059) (lf 13422362631) (lf 14161191059) (lf 14161191059)) (lf 11745452199) (lf 1941709) (lf 495455339820105802)) (node (node (lf 120409073885339) (lf 116559507521576) (lf 120409073885339) (lf 120409073885339)) (lf 12416630936) (lf 14564368581) (lf 508967238281003088)) (node (node (lf 6644080675) (lf 139653278580836) (lf 6644080675) (lf 6644080675)) (lf 140200551833775) (lf 15101239501) (lf 3252619))) (node (node (node (lf 9887797121271134814212) (lf 3187075) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 96218878664867) (lf 128107132035269) (lf 128108474179749)) (node (node (lf 117108257235091) (lf 16912449543) (lf 117108257235091) (lf 117108257235091)) (lf 797232803100295312) (lf 13893198023) (lf 68726792478821)) (node (node (lf 270233571774644244) (lf 128655075131446) (lf 270233571774644244) (lf 270233571774644244)) (lf 855787295844221082) (lf 5973385241) (lf 811091)) (node (lf 6778298403) (lf 5570601027) (lf 69825498701915) (lf 3162383))) (node (node (node (lf 647215) (lf 12482723845) (lf 647215) (lf 647215)) (lf 3020251173) (lf 58829979607107) (lf 7584161893)) (node (node (lf 100615985488019) (lf 14630469649) (lf 100615985488019) (lf 100615985488019)) (lf 12550824083) (lf 132505178595529) (lf 139104396091627)) (node (node (lf 2080595991) (lf 123158724870216) (lf 2080595991) (lf 2080595991)) (lf 8389107757) (lf 123709622493337) (lf 17249050861)) (node (lf 30239724216359) (lf 55530505150531) (lf 140202833862875) (lf 3195163))))))
set_option maxRecDepth 524288 in
private def p2311898 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfec27c87490e7e0a0415487250406204c40a88170f6e1eec3df87d30f721f8c02f8009010206ac079812b0bce0e7c0c5473b8c9e155c3268adf01de23a407980f5120a22ac436809705ce0c5c1c981df03ce0e841ce891d0ede2b8c57683cd0e761cfc27c84f111f202042c087e111fa1eec2008a128e771cec54487a295db1d043a483d70e4a129c575c1ab140f281c0404ae387260f2c3d185d90c3127de21385508f8b155c326864f121a088431c8ae30d3a23e4554840507f623f42bf88e901de2b7c07788ab10da025c0dc87c50aa210fc22187490e7e045408b828105520564101805f13ee204a3e2c8ab10da1d8c28d831900120ac43e182030f8a2062571c3f703ae155c05380a50142092c0fd8ae295d3075c48683f70aae029c05280a10d36092c0fd821111e22ba44828ae395c6101c47c858308e223a4213850f01de1542574c64515ce2a5c48e4ae7814e02940328063159e1c7c3ac4ae5850a0a041eb4ae391fa15fc4748ae181de2b7e173831a95bb0b9c18c4adb81aa0c2a56cc1ad0c352b5e1b483d295ab0ba41b4830895a717943c54ad1814e02943ae4acf814e02943d2875c959b1b5c5544acb8d3a19c2564c7d300bd2b1e1748ac58a1e1d92561c0a7014a2ac43ac4aa98d0a2aa2560c6d50eb12afe1c9835c94031edc5004abd8dbe1dda55dc50f1573035c2994ab78cfe245255ac6d50eed2ace1be877a95631a4c4864aaf81ae0c2a555c6d90eed2aa6203865090b3020439887e71096216212ac25504b2164c2c7812d026211fc23d89fa907f217c41f438f87d612c4211438d871e01b41c64a998f0a172c38a4a598422093a52ac2150ce5294625d841c949b12ec2114a0f941e293449e86831301293634786811289283e4dd89870d12252a32bc5bd141d18d62c1863685af18d443b82d7004e00940118a99113e0c3c186836706fa1d8445187850daa1c3c32b48838d3219ca31aca5910f621ac439833b0c69218e2ec8a948a8f296443d42d794b221ec16b886310ee2aac33e8691112e220c2a38865886a19c2431c2d714b221ec31ac0e7004a008c18682e5066a084444b454781ce0094011830d14a2293216bc2d714b221ec4358873004a008c010833b10ee2a6444f830d061e1d8c1be88a30f561e9444788a70bca29a43c5854d030a0e8c1e484d310c50b5e435887301ce21b4432801f0aae15742b18567110e223c441854700962aa4092812302d206c431a80df112e1a7423b847507d2105421a801d00e6025410582d7049d151e2b388830aba221c2a3801f10ee295433e86870d1a225c449889f0832199c33087130ce607240f94a5581ce00940118021061a294411582e505ce21fc0fd887b06720e4c1dc8a54955b1b543304aab81ce00940118021061a08ac17282e703f60cd443d4aa990d621cc0128023067628fc43d4aa7884e19ea552c395154707ec18b4aa1875629a254fc55d14c12a7614c807295370e843c64a99804a00843468a92952f179454a4a4d85ca21fc5268332952b0e843c74a9385a608ba32bc657112521ae077886b10f61dcc44b4a9194a221fa547c5ef14ef0e6c3c7486390c6089a435c56914ee229c0128023004204640d6888f061a0c3c52882e50ec20d9c1be887f11461e9c4354a778ad20094011802114c20464443830d061e0b941e5878f0bde222c290876c8fd3131c53b47c981021f243f44a8d89f2186a435c86d004e009400f886b0f0a059c36a84bf00e6195c38d88929517145c2ed85929513176430d4a87828e0d92542c71100e52a0e37e8758950317a43c84a7f8cd21b543bc4a758832198238ac71514e929f6108867294f70bdc1dc835e94f30b0c04a4a7789921e2a53ac71700e529ce17783168ffb217c3fe4a718bb21e3a537c78f09aa1e32536c081026a1f84535c8610ffd29a62f2878e94cf1534269878a94cb1ca43c54a638bde1e3a530c0270046297a435c86d003e21aa52fc50f0a6929761b7877a94b71c6c0394a43804e008c5214a59804a008c51f4a578bbe1e3a52ac78f114d294e24b85aa94a30ba4519c02500460c32435c3630f0a171c25f8a3290c721ac0018863010208143f18a4f90ba205a526c86d10ca0edc1da80949497106423b4a498e0a1e12523c4270a9929160128021045d20ee42e883a9487144429a481f9006215c40f4a4185d20dd41844a3f85ce0c3251ec4070ca928ee37786f100bd12f63338663097a1c4c0394a398cce198c25e841c946f09c43694a358c721b5c3604a33852201ca518c26b06c928be1308360945b14c421383f707e928ae3d2879a94531b5c3284a27861228960eb8668944705cc1af4a218802194250fc0ef0631287625f86ca94370d7c50cc7690f39285e069830a942b1dbc3b64a138f720022508c0d30a6527e600481e713f1283e2dd8072941b0e244f94a0b85fa0bfc00e4a098d9a1b4c14e84b500e5281e3f08a0580be1eec3ea4a038f6e034c500c7b5001127fe24b86d093fb03644fdc00913f3017c3da89f790be1f4a4fac67f0ca527ce386870b00e527c63b489dc93df1ba44f6c37d0ef127ae203897e886310c44f4c49107e9279e00480810f7221843f049e58fc202024f1c0cd01952786177876493bf0fac36549dd842219da4edc5630ace25fa4ecc9b70cfe270a4ebc563135527562ae8563131d) (ReplayFast.packedGroup 6 0x23e429980cd0f72179448e812b08de047c2138b648f7323e448688ab014e028404b886d0a9a153c30b8619084e02ac262815908e210bc34e883911da21843ea87b900be00240f0837905d60c22095c1570f7e02140318871115a1dbc5bb891502561e6c3bf86cb0b3e1f825bac08101ee1f9442b87f896df0ba41844b6581ce15425a6c3b906712cee1738a1e95070b4c3a44a2d814e02945414a0b85a60f523f0c76d0d961b3424b81d31415175600c80c115d90d1e203844882af1efc05380a300c201944808157068e173c2ea863716ca1e0c3bf8b6e868f055c48080a7014602841a385c1120a1f8448a85170bb6158c59c8b4d11f223a42a6854f084e039c59d47ff83ca0c323f0c3470b8224143df890d16ee24744808a2d121222ac04b85170bb6158c5ba869b11da1e2c2c785930c321e3c2a784cf016605fc0a982b501021f8443087ff03ca2b540994b778f4a2d525bacb2d068d2dce180876c868f1efc05381570146018403285d30c6e240448c8a2d121227bc48a87a9123a1ddc3bd86d506ce0d1a5b8c20b0ce528b651689e096cf1dcc3384b478cfa1a2c52588f8945b28b448a8ab1165928b65a3877f0f06240451688f916ce2dbe48e83478bde145c1a34b6782ae24043df80a701460284030806516ca24142e7841908de2d662138b2b8a2e176c2b1854c945b055c48087bf16ce1cd45a3877f0f06240448e8b59120a170447e85110bde0d1e51685930f1e0b940948393068e2caa5acc6130f612d1e0ab89010f7e029c051806100ca18dc48285cf168e24545b78a4b16b223e2525c0a70142292a5a3c0a7014a2d1a5b7c90d0d2a23e405380a30c6e24145accb59123a177c59c4b59814e028c31b89050142145c2ed856316b223e420c8a4708dd2db627c84489417282c1394b6b8ae214c25b4c447045d2d9e05180a716ca24142ed8b5896cb1e9c31b4b638bb62ce25b0c5df0f152d7e1fb853096bb0e6c3c64b57802e006c2954b4b83ae2b52095c9110dae04ac59ec6390ca528ee34b86608fc71f8c04041579202055c2f78b571239055e5a589010a2e18b42ab88ab012e21b45ab891d0b1e164c3c5878f0a9a153c15a84d3030a0f8c05980810fc221843ff87d510822d7447e85c112322cf43bb877b122a055c51d4b5d95c614c40aa84a30266120c1a386bb0ec92d6e349866096af2d2c31687bf16ad2d3e3208764969724043df806100ca24142e785d3169e160447c85db169624745accb39122a1e945abc90d16ab1dbc3cd4b4b82122d2c2ab85170bb629a40c2878b056a22ac04b858f0b26153426580b301021f9442b87f9152a03da5a9c70f15d12d4605380a50cfa1d725a7c8e9120a155c5a6c5db163d2d2e2ef85571693145c2a74b478e1e1d6a5a2c3ab0f1d2d0e28b85db0a9d2d0627c861c967f00640a38aec96772cec08f47bf93c21efc04380830b6e17043064b3d814e02943bb86d50eb52cee2a1846e967313e42ba8616966f0b9c1844b3587261e72599c3cb0c312cc62bc8b1e965f079432a4b2d814e02943ae877f0eb12cae1af88f4964f035c1864b1983ca0c22582c573157128b62c787650f1611e435d86cb12211efe04380830f7e2c6430849e1956624623dfc7bf0ede24323dfc083010e2c64306859b0b1623f44828b05164e2cac2ac85d9115a21c43df88f105f6278400e47bf85ca15642ec88ad10e2278450587be93c3143c516854c8f7f0c4428785d9010a018c47a82730f7e2784369891093c319044f04b2b963223f41728083010e18342c589050bb206dc17e82f911ea1efe47885590a1e22ac436854f0a9a14c457180ab01ea0f6c06c80090f7a1efc400813511e20e54594c36906992c9e582876c964b0b9c3b24b1991fa028c050861f16321574591cae31643033408f80d711d12c7e0d68618963b07941874b1b85a608b258cc0e711fa2c2628785d916112c5e2ae8b158a1e153a589cabb11f92c162cc806500c2173c30f88fd0bb22c14588cb0f11d12b3631c8acc961f157c55d4b0d81060184585c0c902952c1647e850f01460284582811f01ce2c262ae854e960f039c2a74b0580c221c405f80e4960703bc2a74b0185a61d0257fc4070a612bf6287853095f71c8c3c54af98c721b5c3294af78d0a28f20d2c1a50c352bd61778ac495e7085c33d4af1842e19da577c5110a652bb624d85aa95d31e943c24ae791fa2b8e2878532951313e439f4a1389f21d22095c12b03ca23b240bc4050ca11f4e28c8a008f8b03bc3c047b78dbe1de23dac5130a2a27ea3c0c39506311c7e31c86e107f71024328412b921a075c48880a501420214031812b07f6092c0fd820b042209d4488864507f6110c48a8ae7123a23c405380a5010a020c0328063078e0e8418b82e505de23d43ac875d0e3e1e041ae44438c721b5c33f865087f718e433e869b0ca21b5c48a412b921a075c4888557115621b405280a1012e2ba448a812b11e21dcc108824b048e1a7419d88f911d210141fd81df03ce1f1440b805f0fa61edc3da80090a36033c2a884430229205e0d480d502251f16455886d012e039c07480090f6a1edc3e9805f035203541bd830b07a60b941c983388f77002440a873b90c21ee20c5c1ad07ad04ae3e289050c9a193c486822103ae22ac43680a50142025c39d81fb0372092c34e88f9080a)) (q (ReplayFast.packedGroup 6 0x30dc2f285ef133930de4da85db135130d613186ce98670e541b783d0986309c45d04c2f89ee13c45034c2d90961edc42f4c2b8332052a614c9bf0d0e253a613c2150cf530961388bdf0d99308e5ef86ca9843024c2708c1f8da622d41394c1d8d3219c260dc06b00ce174a60aca771829306660c89cd0dbe26fa60cc9cd180e26fa60bc7d50dbe194260aca9512a1304e42f884b180f18e43284b7b980e272436f89ba8c1f00b45bd460b8c1e02443054c11811a02243084c0f8e961b2a606c5230ed9302e0ce810680a302840284c078db21ba44dc4bbd801600341804bbb9192256a5cdc92901de255a58cc5630ad224aa472c1710a8923163df85b5118923861ba877891bb0a2c36648d98ac621c246ac6730cf6116c35748d1807e00f433d48cd8d9622d439048b1839622c2464c1e5148123162cd85b9116a01ca460c2e9163122e61ca83d0916b1b2c14886d291630a340f9401d91420072456c8891171229643e88b4911b22944584871912222b2430c8a910c1217e44e885e90bb221442e485790ea215a427c899109d212e44a884a908321e4420482d910220b240ec88d10390cde3b98336812b21c404a481b90e2206a01cc029007122f60168bbc90d30ae45dd405180520142026c0290099013e014804e808f0264023404581320112024c0990091011e0188046808b00c402240498062012204ac8690129005600a80948027004c04a40118022025200ec8dd003922e6462801c916b22e400e48b191c20072456c8cd00392186472801c90bf236400e485d9182007242bc8b10039213e46a801c9097234400e4841916a0072416c8bd00392076464801c903722b400e408b81160072044c089003900fe01f801c807b00f400e403980720072046c08d003900ee01d801c80bf20b402f4009905a00223fdc82d0ff5020642580808f87212c3e147d990ae1f623e3c8570f8d1f0642b87c08fa3215c3e847bd90ba1ef2408c85d10211fde42e87f68fdf21743f747cf90ba1f3a409c8611081203e430881c8fe7218440747ed90c21fb23f3c85f10351f9642f88128fbb217c3f94643909e190a040c7e701011f663f2808080bf1f7402f47d78fae017a3e3c7d900bd00263e380088f871f0c00447c18f8200223dec7bd00112e2601f8b88818f031c5cd45d58a52175259fc529167d0cde17c8336980b1dcc6024b958ee62e525a8c7a516a10b5604e82d4835f026c0d740db8046036a0f4c02503d103de01980f6840700d41014205806a0812217c037085d1036013840c8817009c20544fb813e13ea023c021008d0116010804489fb027c27e4049804201225dec28d17792eee0528c06945b1a4c5164a51805e2942526c02f149910ee01f843a887300fc21c4421805e1082028c03900a1142e053850a8a0f029c2834509814e1422071c02b01c5039601580e485bf029416f42e3814a0b8a026c0390099013e01c804e820300ec080410580760412081c03b0205087e01e821e843700f410d41078076041a20ec02f08390b8605282e083f300b40fc41b5814606d210ec03d0439108e0178422883f00bc20f4425805e10920fbc02d03ed07d601681f483e700b40f949f780562eea335c4b10cd50e3e017838e8cf315a4077831d063207ec3b189f70cf130262b48b02980f0a2c1704c0585ee2e52601c1ad07a530060b985d717ff01c41c84bfd8e461e325fdc4950da12fe6551867297ef12543654bf5872629a25f9ca69131d2fc624a84e497df10443334bed8bca2bea5f5c04b024d2fa6213867697cf17bc3c54be58ede1e725f1c7070d9612c43304be183320d7a5efc7010e0601ca5eec26906b91ee63dc808097b70a4413a4bd9850e0c221c2c3850ef52f5e15a82b3062d2f561d885eb0f1d2f4e06a838506151f6e02f884b0fb52f462f78bcf8a2e15325e6c75f0ca12f2e36a866897931b643bc4bc783f6039c18d473b8e760022419c85d10652f1615382a5062d2f0e137835c906321844184bc18dae26525dfc4270ce92ef60e581f6977702ec0b180e4977307440e7835c976f09d41ae4bb5884e19c25d9c54f176317643d14baf857e0d925d6c27106b92eae1fb865497531ba43bc4ba78a2e26325d2c7010d952e8e20b866097430d941ae816514112e7e36a8748973b1b543664a858e262a125cdc0c90ed92e6604087b9104520de42f8836972f194c32c863b08152e56108833097271a0c5804337842e0ce2197c3370ed20cba53ec77314f92e463bd815b0c312e3e1d88b8d8bf21e3a578c77315e12e2e4a189b1136a25b4169839b07a12c2e17b876d06ba0d8c1db8b0a971310e426d8758970f172c2e48072970b17142e380729707178c30d8b81898a15325bfc55915f92df61b78972947328e45bdc02f0ccd2de61778b65872a0c5a53cc03d14f12cb61dd879c941700ac017854493c315ac2888afe90ab0f043cf47e185d20b9c4a847df8032006c5b947d58c7227023dcc85f0fbd19ae1f5849a8b0f1ecc3cd412b82562782237c85f10a904ae484812b0cfa19fc596891482571efc0ab85b1120a24342db88fd0a1e275405380a10a6204ac1fb840711d2161c47c846f08ee109c335869d0d3214cc2a8854d11da245408585e5123a1e8c1c98a0a825724340ab85b711fa143c2d889d5120a029c05180a10a620fdc20484070802) (ReplayFast.packedGroup 6 0x35b66b68a769ae3100c2984d6d9ada0ba446d889f12260e6c1b4837115aa0c2c1a6834b14de1e340ec8183015a055415780810fb2279439d88211006097464c81349adf159c05b4d6d873634d26b5c369155d35a606b85349acf1bbc3bb4d6597223254564437786ee358e37887789ac310646494d5f835a0f52697c7050d2a34bc3664d5d87d612c420f4d598bca2ce26a7c69514e92e2e52e8b8a988713c427b81a7072e281a5c5cc63129e246c47188a7136a353c4cd8b8b188626fa5c5cc6313a626d46a78b8b1ab22b526adc50f133535664cd81d70e1e333e2b6850f199d355e45886cc9aab13dc255873e9aa718fc3b24d518c7e1ef26a7cc6313a6353c2db8c369a9f318c4da894f13a614b447188a7166216dc4d4836905d2158c28b876515aa0c2c691854d03b233d41f28c649a9b10a46a04d4b835618625c5c7b11715352628b85929a8f347c0d74d458a1e291a6a1c521186d350628c854c9a7f027c6174d3d824604940b481b49a77143c2a64d3987ca10ba69bc77f0d9534d61b48c8089b7136c2844d338dfa19823f7c7ef01b5318e5c58c630eea1eba698c66911621b42697c8b10cc534b627b86169a5714a417d876c9a271a4c387866298c7344c6318a77186e16dc4d94d2989ea1b6c39f4d2785f21db2692c2530695348e09685929a4307ec5534d158e5a345268fc7d91015347610c867a9a37039c08a4d1996ce26da68bc1630176038a62ec0370062317445f4d1583ca1a1c6384d1398c629dc61b898f1206232c2c58cc107361e34537836914db0ba4185834d0696034c0c18a6c9a23100c2174d0f93ca203c12e4adb8e0a19a21b9c2e906e62b6a686c09f01361872165c72b0595342e276842b08950eae17783aa9a1312a45034d07895e141a682c36f1805340e201844c9a031ed42984cff82fe02cc09a4cfd8312178c4f24cfb94d604d267cc013108133de05680da98bf317c06d40b78aa6153405b80f699eb02ac28d854e99e713b430d40218046008443581148ccb10643324cf196de0dc40ec89fa99df146c059854e99db05ec30c4ceb8ffa2b225c5ca5d1715299e2fb8a66999b17a46664cd18f0a1c6c32b4c8989a6153261dc63d0c761cea5c5cc3b191226cc5c585b7131d2e2e4a189b507360da446089ab0a5a240c46583430f1a1e3c4ea8cd10e1e2e2a668c4d506d233440be83d299d326c439189ae99cf2ae4672c5130a2a1cea1fec7b90fc61ef41fe8ac8995b073c1394c89995a30ec6318c89129d338e1b48c0299c30e544b24c899236238c45382e90b1615b4660837106d22b5418581d901a633846448cc5026a0d32644c56d05d2246c47188a706d20c2c06b80d315aa07641b88cc1072a0e5c1cc8cd30bc6143c2a7854d01ee10b46444ce19002200c3de83fd0f8d337e2f28b1499bb101c29a4cdb813202741174cd9880e1a24298875f1479335e15482b30451334e2b68cd299a3162c6684cd58f722b24204853699a71ee43f18ac907fa28443de4c438ada0ba40f28687194e310a668ccc105d21e141b3834d069629b4508c51514210ff628983fd0a61333e29883f70cd133363f48616960f2c1c08e4ccb880e196240fc135103e0972664c9bb0e4626e2663c2670d9933161b48cc3834e0f4a660c2e906e632d606c830a995b30ec65a8cad13a532fe00a801100791b1e36084a50d8d32b6656894c992319cc33386610392324265ec6fd196d32ee38486689973010c2264cb78d26198a656c91711be0e6c3c6878f09aa17ac6564cb598c632ce2db899a99631bac27b873e98e318e43978c70995b0ba41cd8369195932be0f2865894db0abc5364cad86160d341e88c0307a602b40a982c901b61fbc3f14cab93e61e12654c29903e50dc61748370994f0c34652c75f0a5e1952651c5130a2a28022bbc4f90aee185a55cc56f1571328637c805f10a5327e391873e993b242c4698a0699371a444c04441888210fc30b4c998c7e14743b24c9786d20c2a64ac4f30c2d324e333866119230a6c0f94c8f8e1e1d521b8c371191b07841844c8b845e08b40dc8204906f20dc417418b85a6062a635cc6b170d31e64e484f9130931ae38d878518b30a3c3664c3b98d631e43228c3713aa30ec4da8c591335095612a834a99131f043fc4c878436006c0e48a38990b32144c7855b12fd32162ac856112f5320e2768a0699030b4c1e843ab87560c6263fc7eb01b531e66358c3718f229dc4e94c79986e30ec4da894f15aa075c63c86630cce1b54387841913a2262c63ec68d18f70b4c5094c79938e1a4c34a89d11672262a63bc52308260fd263ac6dd140931ce26d850698d730dc6358a77137d0b2e165874698e3194c4f286e1140931be28b876498d731ac6318c6d9872253a635cc39128531a64d78c678c721d92632c0db0f821fc2631c39b14d1318609889fa98bf1fbc3eb4c5d89f2112a62dc09f0136186a480c901002a0044009881c98b30ba428787650a9a315430b4c57881a002441a4c5587ca1314298843f094e3122629c2e90ec931463de8800989f05e4059815302653136200842e989718f46224c49881a20bc623c837085d311601b84cb085e002441e4c4385d21d941868b6f0c7618f406c80d306e228045648c41881214c261fc96d0bb625aa61ec98f0bb6263261dcc3714ed30e61b488c0986f))) (q (q (ReplayFast.packedGroup 6 0x13dc69f8ac901ea371a6efc2cd17ae1d02584c00b001e00345844a658bee2992089c0ef0225285e007800d0016377c45282f71102285c52e888c942f003c006800b142e224430f801d1bbe229417b888105ca1dac1b48db1061621d406988ad141616042db888516c6207250bc00f0016003450b88571bbe229406782f711020b9464b4e05801e0034005876b005e00ac2ab85731c09285e007800d0016377c45282f711020b943b5802f00560da470a8545142d3856006800b001e377c45282f711020da4172857f142f285c4444ddf81e6377c4488dfd111215746ef88911bfa28444444e138ed21e7c2ec854e9bfb003c006800b0b822c26584888c9bbf1da41728e071bfa0c641c9851b0a9e17642f28dde8c1f003c006800b0c3e007433e867f0c1d37f670a88890a2a381c2a782e5063237f470988a89c2f0e4c5d84e15801e0034005876b141618b44488b09111a16dc40e851f0bb6155c2a74b0996121dda709c3930ed22ec26fec2e5074237560798318983703cc58b4b09801e0034005861f003a00bc0168dd48c3f0b9460d88a91c2621f41d08319161237f4079861e9bfb306c4548e1310fa0e84172831703f61da40fe887911321a6c3394b099bfa2254584888905ca144c31d87648c3f306c454861f001600340078ab3111a384c43e83a10f562244172886f10ce007c39d8bd50f1a29bc5eb89e49c272c24444861f001600340078ab3111a1eac4488e07183622a417b88811c230da46f54e0f83ce0de41844b0998362c22706c3af1c172f5c3c64e07801e0034005876b005e00ac2ab856d1c0b15144564def84de1b3260dc61f0016003400787a5173b2acc446461f9bfa22543b48def11521e743cd819f05ca003c006806b0016187c2ff86031c09187e6f788a900160034007861f111a37f43b4879d0f36067c60d8607012a2cb4160888106de1de45ce8c2c8c3f187c3b48def11521e7418f887d07260b9418b81fb0f361764007800d0016381c46c8e090a9a109c33d884e9c13003c006800b0a2e143c40e85b71159381e6fe88950ed237bc454879d0f36067c172800f001a01ac0058ded0bfe381604a881d09320b0428b86d318ce22726f7c00f001a002c017802d1bde187c7028e070c3e003c006800b1bf60cf2703c2e505ee220458383691872222443c8aaf067621d2702c61f001e00340058e050ed219cc427410f8346039c01580290aae043c08f88749c0b0b940fd832110fa0e8418b4e038c8e1dda6f7cdef1129380632585348c8f1d9432385309bff18e45624dfd805e003c006800b005a37be33486d50e1e37963bb888c8c1f183c44a46298a2e163a30fc00f001a002c31488ad0c3e2c264548b07801e00340058b07105a0bdc43e8ab3111a379454a4b07801e0034005836907361dec3c78de51119187e3b48a19161237bc015876b0016003c0068629115a282c2ab876900ce00a43cd85d90c3e181c4488193103a145c5988b0710e937ee34d884e9bf31de44464df78b0a048a314c00f001a002c314836706fa22343c286ff0e1e227444a86391beb0b945624df38d0e07943294df1833e06641b04def812a2cb41df8bbc9bdb180c5154de98c0a0252584c3bd07822ef2314c00d0016003c1728629155e215a314cde911522c243b482e500ce00ac0148629023a039c58b85d90f3e0e4c195831910f918a63b481a307a60e4c3cf862903252c260058769005600a40938123031e039c083832b16121e7a6f4c00f001a002c1728aaf10ea37a445282f7110215746f5c39b05ca21bc433801f06160c24660834b069a1e343c78a6f07a2034c0dd8281055e060c1fe4de985ca00ac01483a106320f4c6f3c0e7034604726f2c00f001a002c2db85c1103a177c4484de38c7618f45004de185a608a245cc2d31171377e3cf88a889b7049c091818f036911ce23984db08ed3776194867a9bb728440f381df1bb303646ebc40913f710044fd4dd58daa1ba46e9c6691129064e0c981b49ba306d408e4b3d83ce2cf26e7c7090e0e01ca54ec7850cc605cc54e4d698bb215322afc50f0abe35a26e6c16706c5372e1af828f06c93726169868d0e8d371e18c8db5073e1ee26e2c6531b871d841844dc187720d726dfc9050026004443849f983be27e26dec3830dea1de26ddc63d1b730bac3b24db7806e2814268818913c936d618c82b1063536ce28c84290aa136c606782ed061536be02584729b5b004c00a803a9b57106c5ad4da9813e026422688f69b4f17cc3c54da583ca1a1c59e4cb98a22164a2bdc57b1971368e2e085ad134d36861a581bb04fe09726cfc27f03d1367633f89449b37035c0894d99837e07a26cbc63f0e75365652e83ac9b27157469d4d91826204b406d4d8f859a0f426c6c50f127d362e22983e9083d1efe3df89e49b130fbc26f84389a1f079457c43ad85d235b44a688eb1166252c1cd83690f1e0eb43c68a6f0e46252468789450e0a349669286cc9a1f0da41748ad506960d340ef81e70306343a6a2cd45127d361e42284fa9b0b00c401a88cf03ca08aa6c1c09f013a1d1a1d6c3ad1b031cac3c64a5b8e32296a6bfccdb03ca241a6bec403089135ee382802d005e19a23dfcc3b0ec918de3df86369af3170444446378146029c31b4d77806e00cc2a84a0394062b226bac4090dd632ba6b9c1c90ce5) (ReplayFast.packedGroup 6 0xe4c1ca83a1105a22a41af814b0bfe1e8a6e8cd791739367e01580290016048c093818f020d366e6d9873a9ac70e8450f45658aca2c3c44445658aca22445e9c00f001a002c2e08b9c8acb002c006800f17a622345988565115a34262db85db10392f4e43e81ad05ce0df45e9830918062b941ce839f035a15e44378867003e2cc43be861d098e3422687c37d155d33ce2f18cf28acb21f407785651a0306b46cd4ced86f236da662c7231469310e10d867a98271b7c6094c2f8e5a1ee21d8c02f005a19f4333418787620c640c3878e979702b40994bbd8706358a5d4c69d109d0eb61d688a896131a5c333448187ba1202583c375175120c613780948e7b002c006800f04aa1e7230fc7670f35183e2f38cec86e703d42a7411580920452195c6831a1d09563b7884e821f183c007800d0016187c00e802f005a0954448832b106221e408788950cce19a435186d515122212087c00f001a002c12a8891021e229417b888115aa0da4195860f0c3e00743b58867003e079c58382cd0e7a1cfc27c885d16120f4c1cc8e151a7e22b41b98a0b0b0221d2584c86f10ce007c0d581a7185d1cf6006800b001e043c45282551122381c17b888115aa079c58381df0656187c00e860f196221bc433801f0c9e1cf470e861d111206ac6804b07801a002c007810f114a0bdc440836906560954448860f0c3e00744378867003e0f5c3a383d10356310a418c32b001e0034005810f114a0bdc440860f0c3e0074017802d05a630e43a08bcb11290cae12a88911c0e003c006800b021e229417b8881065622a45838e1111110cae007800d001609544488e07021e229417b888115aa0da4584861f003a1da4433802f003e00b45de887506561e8c3ce85d90efe352c30b86190cd220c40d38895113a079c3938d3e8657002c007800d021e229418f832a977b300c70b8b30942f0e64662464b81ce2c5a195c2550016003c006810f114a019c015802907820cac6e842559bfa22242ae800b001e003408788a51ba637f44448b090b6220742888531177a0b943b28d9f07c2002c007800d114a0bdc4408b09142e0b94437886700d2019c00f836915aa0e2c0df864b0e7622543fa8a4901ee22740c2818704a9374e6fe888905ee220458487a71c2222a26cfcdfd1112002c007800d161216c440e8511021e229429882f711020b943b283e1142e187c00e8867003e0da456a8deb037e192c4548a011c2620341c98d351b3e0d2a5decdfd11122c2470280d7001e003400585b115de2072540c729150107762ae8ae2821f0b945de83191c4222446fe888903ba387c1bd83d3021e38a21fdc3d502b60f420eec2e5001e0034005861f003a183c7048e2d03ba2ef418c8e21112203d46fe8889062e07ec4378867005200b46e9873f0e9238c416382d313ca21e412583fb112a1a5c42743fb9ba6285c3078867003e30ec1fd4dd3801e0034005861f003a00bc01686d50dd6374a70fc2e5001e0034005861f003a183c7048e2d03ba2ef418c8e21112203d470f831116121da44378867003e2b243dc8e310e7e1b5471988a90f4e1e7c3c28351060138ce0ee88911c622ef43c64e319612003c006800b0c3e00743b48729115238be3d3879a9c5b0b345eb87469c13003c006800b1c4222446fe88891c3e0b945de83170632183c30f801d10de219c017801f005a38241668ddf0402388c1ea83d10daa12a4442810f02b619a4564889519462bfa704c2e5177a0c64710889101ea37f44448e1f161221bc433801f0aba38247148e2b15921ee42638b809c57129c57e4e299c4e0f4c0ac8ae29c4f05745714e219c3e0b94007800d00162ef418c83170c3e0074433801f1c4213e442e8e231c4e03d469f4e27977a38960d5837b07a5388e0fd8069005200b415081ff05c221e444c869d0495388670e88891c0e387c1728bbd062e285c4378867003e187430b817d035638845e283cf061206e42f183fc9c43003c006800b0c1e187c00e82e510de219c017801f005a1d1c3a48bd709aa1b544f28669140a1bac44a4e1f977a003c006800b0c3e0074168837907a138767038b09001e003400585b7103a386e2ed86169c3303642994e15801e0034005861f003a0b944378867003e0b441e48cb5185d2ef61d088a903ba1da450cc3930f45218e39485e90f1507760ee886311510776007800d0016187c00e802f005a077436a8669112a1b5c42f8831801e01ac36584e10b3612620eec00f001a002c307861f003a0b944378867003e07741c983191062377c3a0874907aa0f44264817902b60de43dc8d3f100a03bc0d74831801e003400582e50c3e00741688bc5033e17641888bbd07760254301889111b2186430b81ab1c29077650c85d916121e9c4488e071a960b94007800d0016187c00e860f1612377c3d388911c0e019c0c985d9142e21bc433801f1c320b44509874909e20de41e883d7072a07741cf81ad103a27943f1830b061229ac3f680db03b604cc28887bd0b220f7429841dd801e002c006885d00ba17641888b09142e0b944378867005600a400f8609020e3824581854f0a9a21d407a811f13ca1f8c2c08831111214c41ed83090f7a07742064e1985ca003c006800b0c3e00743078b091bbe1e9c4488e070bb2185c70ac00f001a002c30f801d05ca21bc433801f09e2)) (q (ReplayFast.packedGroup 6 0x22b4214839300d2019c6058dfd07221e0c3cf876714150c560ed889110fa158c112842910d20b9c4378867003e143c65a8b8306362c542a887f119fa1fb40698afd062a100c67683089707076c4488563044a10a42b28875005600a4073811f1732068c30c442990fa076c2b2887505ce019c01580290632039c214811e90d321f42b2887505ce00ac014839d178a36d41ea80e71c09089643e81db1122159443a82e7044a22244348221067a2e0c646839d03fe0c5a646c87d05ce076c448856317d232d4317886f10ce007c4f28cd3140a07f471583171732185a5c1c50f0ac600ac01485e31706379c58b4be986f23232434c1db044a1614444887d1122003c006800b0ac60b9c43c8869073a2f1418b83d103f6388c1be8899111a2fa42ec8b7690d321e443e82e703b62244007800d0016158c1128889196a161431787d1105a043c0348029005a33cc18c831701e607ec6858db303720c2444c836706fa1a74446824b17d217645bb886905c20eec1ae4be98d3a1dbc2878be90a9936ce287856310de219c00f8cd30bc615343ddc42d0f76080a685c3790612342614083d099e7076c11285851122003c006800b0ac622242878b990a9a109c4278891005e00a434e8ba988e2139c30b4b998726176444c8b418ede1e8a3f8c87d03b622442b1850f0c5e21bc4338b150aa2178c3f1883b15fa0f6c21747ed8ac62b8a112c87d03b622442b1862f0aca21d4173886f10ce16044428225073a1fc43f680050a3603cc18d854f0bc6374c3f147ed8ac621bc43387ed19fa279427686168fdb14b443788670fda2ea46798b9916812ea60d583cb01b60c2a5a0c7ed0a5a21bc007800d003e002c02c80db06160df41bc888d140a16dc279881d0bb6186a02cc05906f60f5c5a082d48fe321f4112839d03b622442b1862f0aca21d44378867005600a4110833d0fe233f44f2842b19e6379c2a947f184420cf4005800f001a1f444168225072614b40ed88910ac6159443a810f00d2019c01580290fda2ea407387f1023a06d40c6835f1a962ece6848390975308941c9887d03b622442b182e710ce007c18d8db303fa226439d876f0a362eca3f8c87d03b6002c007800d0fa220b42b2887505ce043c033802b0052039c079811d01b606d40c6830b06ce0d7a112c87d03b622442b2887505ce019c01580290632039c712822504420cf408e8429834606d40c8818d1bd5089643e82e703b622442b1831901e60c5c296862f10de219c007800d003e002c112837d06f222342db881d0a2e176c64a854d140a1f5c215842913ca08043de422590fa0b9c0ed88910ac60c6407983170c5e15944378867061608941e847d190fa076c448856510ea0b9c4378867001e0034005839506d22ea44568e070aae160444283d30356069c5b7830b14e60c641e880ab044608961128bc501b61fac3f887b90fa201146854ba99752381e034806706860e2c1b4887d072a159443a802b0052381a5d4c87d06d22dbc1ca8a7303f6076c2968029001e0034005802d0b0a0f44163822310f22ea41254deb90fa043c007800d00160f4c56b83671bd538262ef8a949b370b9c3c04d1f84de0d92681c81103d12f4e0e28dd28a5709bc1dd836484ab0df41e841db97a6222443e86130aca21d417382550b06221468188a91a3e32d431781db073a2f141ea81af100e20243e7852a8c5f0b9c1cf80f50631076e5e988890aba159443a82550b06340c4548d1f110a143c4378867005600a40ed87cd13ca10ac2a68551098e039c225804504420cf4317811c83b721f41738bd3111215742b2887504aa160c68188a91a3e32d4442850f10de219c00f852b0f961f3c3dc842b0a9a154426380f30892100c1fc87d70e760de40ed8308996b0dec65a452b8aba21bc00f852b06f2382268fc885001e19f4345889911421dbc33884390c061ea43cd452b8aba0c2c18480d310de219c00f8d1f0e7607640ed80450a55347e1fc8afc862b219c00f83150372366a112c2c703f600a4016867d044a092c43c4d038aca21d412a8583110a2f4c444855d0a1e21f430982e710de219c1d083191c5203d46cf8d0307a60f440d78bc51a3d340e43e850f0aba367c1d08e2905ce0c6407a886f10ce007c1bc8d0313ca3826502840315f9367e2fb842b0a99340e43e873d87420b9c705452b940a38ac681425597a6003c006800b10fa159443a82e7005600a412a87670a56367c45483a10e79367e2ff8a191b3d381e1e98dfd1c0b068c08f4d9f90fa159443a82e7005600a4007800d00161cf618c80e7023e068c1e9837d0b62223212ac56510ea367c19e822117a622242ae850f10fa159443a82e710de219c01580290016095439e811f01ce041c6fe8db50636153c2a8817506ce134418487e30372374e52782028e7b21f4007800d0016068c56b873d10592b5e1ca8ad68e7b068c43e8dd306ce0f4c1c983a111521e9c39e4dd38aca21d40d8810f00ce002c7038e05021e019c00583c70582374c1b14e07821e003c006800b142a213a702c35f1ba716c40a5425590fa159443a806900ce00ac014800f001a002c446839106fa37f408f81a307a60e8445482551ba537f643e82e7021e003c006800b01ce041c0ca831903360e546f5c35f1059374e2b2887510fa043c033800f001a002c0d181b107a6) (q (ReplayFast.packedGroup 6 0x7e005800f001a00bc44a81db005200ac43a833b1082079456a882d00d2019c00f86d517ee37bc04a81db005621d4007800b001a00a401788950676210441888a903ca2b5441680fd028a06840d181b11122179430c401f805e225434381e510de219c007800d003e002c4f686530cb222343b0863d0c7616dc5f48309061a22241bd84091405019e005800f001a00bc44a81db005200ac43a833b108207943438ad5105a22643b9810f00ce01ac325835f0296024407e8499110a0ce243ec6cb0daa1bfc6f2464b8016003c006881d106222a41b385ef005e2254007800d0016076c014802b10ea0cec42081e506121d846f986d50ec6207436584790b1d01a6005800f001a00bc44a81db005200ac43a833b1082079456a882d021e019c035806918560d7c1b383090ec237cc36a86cb09c21262034c5d9001e003400581db005200ac43a802f112a0cec42081e50d0e2b5441688990ee6043c034806710fa0d9c1c8830f061216dc3b088891be6195432580d914160ce40fd8aa290fb076c3b9810f06be21f43b648858d9607ec36a822913da0b4c44686ff114120c6005800f001a00bc44a81db005200ac43a833b1082079456a882d11321dcc087806900ce0ee444288a117ca1e8c3d2888d07220df46e08a7b1856066458481db077220c2442c00b001e0034017889503b600a40158875067621040f2868715aa20b41dc88990ee6043c169822903f619ec19c87a3084e039c2ec855282031e943ce402b8016003c006802b115a0424442888d03b622643b9810f191a040467683390726300c66c4ced8212226401481db04220d02080c00b001e003401588ad02122214446810119b317044484c8d8016003c006802b115a043c0ed88990ee60424442888d0b6e2074014836706d220b41a08211191a0ce4434835e991b076c1c983b914c622a252fc5ef15f5221644c802913da00bc44a81db0dd222841a088798d3629f2015c0d7005e22545d98109005200ac11083408d131a2443c4115805e2254437801f061a0c3c3b1837b0a6a1024442402b81ae00bc44a802b061a32d40ef8a5f0812101c20081148057035c017889510de007c3b185350812101c200802b0f962b2402481a9023104564378867003e2b245028a010f9a03a408a4bb386f2079c1874b8382120d02551c2cf03c608a2505c02f112a21bc00f84ab110b10040158ac89103145c5c1487983ca1ffc3b08a3c8057219c00f82ed05d62802014c02915462212014ca0b176600a43388898805300ac444850f1766076c08784270aa22264073843506662e64014402d89ce11c2014c88106d2282c0178895005200b41c988c110f2094416383d09733076c1db83b501292a8e505800f001a002c015888903b600a40168aa317312ece006800b001e076c3b9884e973321e41268211109d2e0e2f7854e96131de436f889c9417003c006800b0056222450588a1161237ec43c4b09801e00340058aa310ba1a644274aa3805e22540f28cd89417003c006800b0cfa00bc44a802b11121cd450588410d520794169822903f62a8a505c735001e0034005884f03b6043c0348029005a282a3f8c2cd1a7d1ede0738393066500ae007800b001a00ac5ce432d874a281a015c5c1001e002c006802b10ae2244559888d0b6e20742ed8b30831f0df4601411b8f4a1e7a080c0e7001a002c007810f00d2019c080819b032a2d0c40e85b7111a0e441af8a5d110100ae0178895001a002c00781db021e00ac01488990ee6063c2bf88910236047407380fd168620742db888d06fa1edc42f832d066208643f88094865b00bc44a81db0052003c006800b005a0e4c19683d1058e091c4208c39105a29a41dc88a88237076c0878067023606d40c88332831f0034005800f0a5a019c0158029024e048c0c78dd1036920c62b288309547076c3b9810f066a19ec073842714ff143c2a84a0b84222e5421482468fe312543bc87d18daa1b2a2b2c6070f4505f60bd817d0f1d10a615e82e087630ee43d143ad85860872017c3ad07261fc444c802d005e199c007800d00161a4c00e8565190221021d6c00f001a002c5058899005a00bc333869514fe1f4444086690daa2214007800d00161a4c00e81db0ee6159442083b10eea0eb43d1842918f6224253fc1db0ee6003c049821915451f463e8802f005a2264333869503b61dcc0878069001e00341b28a7f04ea024c15f8aa3887219ea53fc00f001a002c6bd8a0b911a1fc4017802d14fd1f463f8802f005a226433486d50cce1a4c0ed8773001e0034005856510820ec4087876d10fa1e8c45487d10daa003c006800b003a22743918b008fe32264016802f0cce1a54442800f001a002c34986690aca21041d887f110be35ec1be888c90fb019c00585a5185521a60ca81008fe30034005800f0daa0074034806b0d621c740ed800f001a002c169836914261d0441688910e4622a41dc87ed8f4e2f923e8cd7b1bf11596007800d0016159442742a585620a920e1c1c303720c22152c2a507a11596017802d161110a63018de8844b0b9c55141db83b621f411288a9152e224218ac2d309f21d1a112c00b001e00343e8882d03b622442b28875021e01a4033802b0052158c112842907260c5445687ed023e068c0da818d0c322ecc1af47ed844a002c007800d062a) (ReplayFast.packedGroup 6 0x374c48c8b110f22155c2c188f90a1e0e146b88b110f22155c2878327123a374c48c8a670146042430988ab012e21b4705837f0f8e28143dc880b1bfa06bc3c682a907a90dfe1bf87790dea1b9c378890912222454516890c9c172c440518dd312320424309809710da201456481af06fe1de414183d68f230c9c3c840a3864e24741d28e0b0f1d018605180a100c2049c09280b901c9382e19385f912392e16455809710da292e1668b848c6f084433d43279622157431b890d149623c428780a3014214cc066811f024e039c19385511c0f109c0354a4b8a1e028c050808501060c440528a4b0a66033408f80e7020e154400b842700d608fc10d463796221f4431b87a9122a374c48c86270b0623e4203890914ba23d4486876f0f460e4c1dc88f11c0e23b416982549c0f1a5c568c2250ce51f462ae8afc8c6f374c48c850f0c6e24545558911121a374c48c80850106021c3b7879b0bb217fc480858f0eee11e43e84637962218dc2c188f90aae2b444868693121238162038afc9c07380c206484d839e0d922fdc7c9109a17ea644c4d5191137f6455809707460e944f24dfb8d1e2a4e0218a929bf3131c26a873e9bd71cac4f249dd8d2e277259acb3507a137a616983d69bcf19ec338823f0d5d376e00c80e295371c8c54d4dd38b62055a6e7c68d16012fe62f28904978f0a0c1e84b47867208fc1994acf828e0d8a55bc6df0ca51ad62c786b50f151e46165891c8c9b211c27e40c5818a030c3b640a58622292c19e82cb123a02941be89190c9a24143d386368c9b0b2c48e831114961934052837d12320dec1bc862f05ce04ac56789150ede1e4436a8663046619ca3c8c8ab10da377c69f874907922fe2052c2e7014a028c0508b370616075c066824b178e047a326c2e70596247405180a10f22039c08f80cd0c9a23f455b891915830df41854ab7959e2adc48a8b47121119362ae8ac1061a0fdc32681d70cce2422525c0a30142020c6f247918596247405380a10f22245433f868b121223e4525847511fa109c589c55d14fd1e4605380a5159e1d6455a891885972434165855d0ace23f447c879102552b9e05280a104220cec12747918d2a292a165c7910596039c05080a3019a047c4748b23121a04ac34989151b9e23e46e98b128f232c8c486812b0d2624546e788f91ba62b9a1d7c3af0e561e42591c12b1bb624646e788f9059622ac05380a5012e21b43bb877b0daa0a24591878f0f16061415a8759122a1ca46e986ef13ca23f47138a0496470b2c0738157014602842f289050b5a2c8c47e4ddb810a020c0438ddb0e0a1c3c488891515f617bc2f289010b6224126edc2cb01ce19841fb8ac111fa2c862db81569583028c050850f164214d2165cac111fa0b2c6ed4de5824e049405c81069bb7143c0428083010e220466f8901120a04ac2d8853112322ab61fb8aad0eed2b061658dcf11f2029c05281570b6e374c48c891515821dda165cdcf11f224340958693122a0b2c6e988fc859724340958693122a1a5c476867d1b9e23e44558097010a020c43680870a1e153c44085510052337c2fc8901120a16c42988919080610fc3bd87770512389c50282cb13c9374e0ab85ad1ab224126e8c7730ed9373e095890d014e028434a8a4b08ee23f41fb8afc9b6719543b0830c9b5b0fbc3654d818e0e1b2a615c697185535ee36b86be875b0cd41d683329af309c43684d698f92216a6a0c5e50f161534269842e99fb0bf417f88a499e70a9c6c04ced8ed20d7c1b28173051e01ca673c4bf02e601ca66cc2f30ec933462e388910e2a32fe1c3878499571a6c652c20f0ce5205e379881689db325430b861909da056c5034c8d91e2004c0088015114931ae3c68a6f02fa0aa44f24c3192ee2d944b14c2b8d361c82612c027004a1962611c05f10a61bda608c6491b852f7e2ac8d4a974323a400980150022215a5ccc2e7062d2e1e27b802e96a3118c5284ab796a22ada5c2c2d1140d2c261ed8d40953b143c6b44a99921a1dbc338400b801636b252dc00b14b52a160058dce941b002c6554a0b80162a72504c00b19a1280e0058cbe93f3002c63549f380163092468c00b1861022e005808a918b002c60848a98016308a450c00b1189022600580888077002c01d408d8016023201ec00b007900fe005803e913b002c468489980162e1a44ac00b150922460058b849113002c5d0488580162f7a43ec00b15311c5600587148caf002c32b44bd801612f2039c00b00e521d60058a0890df002c4f9486780162832418c50f1649046606b81ad003e046467387cd0091192e0b9816706c113466ed8ae28647160408f406980161da403441db8962126208ac28d04e5043e2b68532812b1dcc33d406b8ede19ea034c8d1109d019e2fc83a50f2100be2f286168057102420089f880531544268854e803f077c175830c801f0ba4633400d81ae1a22005c01f0aba002c007800d115a007c5ce800f001a002c2e088d8803f00bc44a81db001e00340058029005621d419d884103ca1a1c41888a9003e227431c8df30dbe1b8c4468067115a35e42db8891103a30dc5b085170d6a163a033c02f112a195408a8ca501b2282c3b2401f8016003c006802f112a076c014802b10ea0cec42081e515aa20b444c8773003e0c8c5cc867b0ce610d426f887d0d5d))))) (q (q (q (ReplayFast.packedGroup 6 0x2532030c06119cd33b60308cec99a30184668400b80c2002a52dc06114b52a160308a84941b01845064a0b80c2282a504c061141127e603089f893e701844f948d180c22342454c0611151004e030801280230184008401580c2005244cc06111312256030889491230184448488980c22222442c061110921f6030887c8e2b018438a465780c2195a25ec06109790136030804c809f0184027407380c201ca43ac06110e921be030886e90cf01844334dc18d3236ae21a86749b03269c53189d29af701840518011002a004c01f86749aeb1dbc4418671086a0292157c2cd055e1d1267cc0610b7216d40394ab78c722ada38ec06111321c72679c3a113a132b63b38c16993f018443786cc993b018400a8cf899231dcc3394c6382ce24325f0c19f17c131563b486708b7f01842df85c300e5312e0308013002200544164c45858209ca60bc0610832198433388e5097e0a6c0394bf989be0fbc24c4bcb8036124c13a4bbb80c2123c2d98072921b06544864b8783ae0a7a5c2c6930ce50d1e2b88685068d2db634a867294e30e4c538480d84d21b323f2c7e510192cf616883d08efb0e043be4b2389ea10142244b2195921ee41738dde830716542c7818317952c36129829e95d70b643ad4ae78336032a571c4d91a0d2b0e07c808895770a2c16f4ab1843219ca54cc29906b92a263c7878b0b1e0ad4267885894f312cc24d4a2d8ab2386a501c96f03ca24ea4fecbbb127124760cd83c2923316ac0b38148922b01b42eb491192ea1ba44b7490d818205222b5c681080e15ac5b6490980c2004400545138a26077c4fe4905871e16ac0b384bb0bad05be0b7839092030efc3ce48fd80c2004c00a80111119028e03080a291f31d7c62a48f58d62305a2e8c6e3167917362e6806f0ba123b63408a888057009401548e98f0e318a242c4851b0122ae44b8c9c90db18e46bd48698e2236aa432c6831ae9206e2b58c948de30f8c62243e787ce312a32ec2f71b81158615f8cac822b072c08a43f380c2004c0088015109d0b2e43280a68257030443440a780c2004400a8013113902960308a788147004c50140a1808e08ba031c99919be274a030c06311f204ac48480a700c1025e0f98668810f0bdc042c7710ed901860518905010a23f403083f716fd018604288fd0256242433086d500c102165598b21123101960fd8a7280c7018c05083f280c70194590806281070bf43b64063814624142ba8915123227b437886ef0146018c48e890509f22fe4041406580c6247421e80a30b0a0b2a031c0970ac2244448680a5087a0214031808700ca277c36586cd083a1264290865d1429158648a8aab0ac224620bfc1a715d5025e052812b1212196c04b817f025624240528413087a021c21c8a9882ff028c482857502562424052865b087a05fc4864097812e247232ec1d310360bfc13940978146241436a80a1012e245448884f90d16327a2b0cb2111fa143c05283f716d5033e067830c898733cc51643f382562b0c48440a5814624140958909014a19844868561087a05fc03180650256242433080a1012e2c8438e417f814602840318065012e1c7447e85850a1e2c8c48e876f0ce2109c2a685d90efe1e6a052c12b1212243434b8693122a029432e817f1aae24421f0c3f3093105fe0518905087a018c04381f30036072421c8bed1c2d029633e890d0256242434b88ed0d26245433486d5014631ec48240978256242436a8705012d028609589090daa1c3c04bc9ed1231020e051890510c622ac04b886d1722186c3c58a0502fa37aa030c087010a020c05189050ada2844296812b121227b448c80630a1e2aec5bf8ae311d20fdc06c80a5122a2ac448e80a10ece1dac1f088f500c21c144888ae71c76199c0f68dd304ea240458685db168632e42c7836506c6185c0bf847b09860e4c1b38b8507a12b9e095890901462414476868d05a6284c47c890d0d2a3242478c1c90ccd018609589090146241433080610cfa23b41698a1311e223e2558c3f70a5a04ac48480a3120a22ac031886d005e2e1c2f284f915f62c24488840d0e0a20bc3348061140206dc0f940a193da246405189050ada029448a8ae301b22dfc2878a1107c223d4050812b1212028c482808511da1a341698a1311f224343b78a150d2a19cc17b8e3491e304ac4848661014f1a5448640a5814624145bf83f7025624243878ab10cc1028605189050ada2aec05088e880c304ac48480a30cc219a435182430b0a0182050c0a3120a2dfc1fb852d0256242405380a11c76199c0f6890d142a2b9c17f88f1103602942c2843308e138ee09589090d2e24321f0c2e906d21d941f082e907ee04ac48488ab012e21b418481d70cce243434b869511da23e42018cf0822706b40894e39887219c271bc3a1173138d60e8821a9c67158c5a14e31808e08b2716c20906610a9e1e983d7054e0b525e6cbcd0a61388e3b18532825719140954e218bb21e6a6b4c3ef08712c4631e8b108e6735a43994e1f835a187270ec6d70e7d385e035891c95f319fc57c48838ede220a5fcc0a317f138562f58e13874a1e3a708c2110d5d382e055830a99bf156466f4dfd8dda2b226e9c5290a4e206a588c1b90ca528b639587468f231b54512415784e21b32051c0a311fa16b40ab437f8f1e0c9e0c2854e8147) (ReplayFast.packedGroup 6 0x4a79bced31e6d3ce62d683930d321a945c58f1b9e36271a776c19b032e022417d80ca88c7031c75d8f31081e150c2318eec9e6f2fc466388fd00223cbe42589ef00393bb62db85ad1d7e33e42db85ad0a421ecc7764f059e0a3c964bb89b319c624d2782cf0512da063c4914f0586ea3c12776ccc70f361da43658ed30b460f0c48e80cb0111118e0638ebb08be119423184bb1b16277c21185ad0a8616dc5f8869907263bb476983c3123a064476b4f0394ba25ba776c3c1077e23f452e8c4a9d7712ec792842496e73b6c3bb8e90818f19f41fb8393018e2dcc2db8ebb16e6031c2db85ad07260fdc33e8f2f1e6e3bb47818ef69e6f2dcc79780c70cfa16dc2d686a5156d3cbe25d8b731e4b14846ae8f2f083d2ade5c5897312de25dc5018ab6818f2dcc2db85ad07ee19f4063819f0f32181c77f80a5096e3ccc3038797033e3c9479ac8fd18270054009801118253c9615e8f249e6719ec75040c796e61484063887180320fac79640c796e6148468285b70a7e150c2dc85ad0976107c23280c710e13c9e17c82fb01193c8e2b189b290e321c41e14f058ef626cc60189349dcb341433580111e593416048819716f719ac2d5487187260f043b881b50eda0c9417c82fb10ae20b44468d0510e1031e5b9845f0b6e16e429083f70126023c15e866b0b56052406387950eb62dea5b9c38f149a00642938f231dca16ac5b9819f1ccb0f140cf85b11e092dce293801b00321e643038e6516e53b965268ee71dca0e3c1c983f70cfa3c9c75d8f309d9717641c98eca9e632934293838f1e5f0064796cf230b553cae3e889989e533b6c3bb4f2780323c8c293867d0b56067c3cb87990c0e029400a867b057a3a84792c75b14533b6c3bb8a289e47059c0cb81489e4335743654f1f807e00f403583f29e2b0e3c3654f11909e1dcc0534e8197922e2c4b9897712ea1c8c78a4bc992f22f244e9487390e63c443c78e809adb35b44bb4f1d8ace15744bd4f1b94d225b278cc4b107d6107278bc97713a635b66b6894c9e2b1e344bc8bc9939a2f244e84f118ef21e3c78848739396274c57d89ce804300844394f1392e61b644ba4f11939a1b644e84c099d7a30244914b2985d22ca2192c11f064a049a787cb8b12f13c361748d6a9e17024c1e14eb98bb23ae2784c3b90bb20e4c75cc3f71d713c1e33583eb01193c1604986109e071a745c54f0192c62cec49a4eff88a63bf61f484389df71b7c6d24ef987ee2dee77b8e9116f6238277bc97312de110c4ba44b788be12dc2834ef5871a0a7a779c1f5053d3aa63c78ea89de300344984ea9937e273431c8ea89827217c609884a82c7149c294808c817702ec0b14eef8a4e14a40454a29937a272c51489ce9ddb3a7c60c4eeb930a15c44ca4ee992ee30e44a64ee788be12dc2124ee588a60fa42104ee18cbe3b82771c78f13a53b462ec8ed09db72dec76d89bc9dc30bf41618edf84d6075276ec3bb077a004a76dc9cb0dae273a76cc9bf139a110c4e84ed7823e397276ac969155e248a769c2c10d993b463c789c69d9f0f041df80129d9b2e2c4b8416382c60522765c67d1d713b2649d8caf12dd07463b7867b03a21db210fc76d03aa1dc410f4ec79cba3b16091812502d2039272ec9ad1cba25c2761c50f13253b0628789969d7f1dc42c34ebd8a1e25a275dc5d91d731e3c60c4eb79d42195447a81e512913ad636f8df29d673abc14f4eb19566271260ccc1913a53abe0eb8ead9d4219544db4eab8caa26f2597cea1128e2cbc4db4ea9929e2cbc4df4ea793a617944d94ea58bca26b2751c9d10bca26c2750c7d5136d3a7e53489ac9d3b27244a58da513753a6e2b189b49d273a4c4d84e998bca26aa74bc6390ca93a564c889950886265a749c9ab088626ba748c9cf1396110c4de4e8f871201ca746c4b708393a2e52e882c9d1322b45578ba09d0f01cc24788a89d0b066c0ca83649d070654060810687531a7c53a43a7874e0ea44f24e8186ea25e2430c01310c1144e203871f147a284429b85130a6139fe3ad875505720a2c35082de8c6b141431a4e7d8afa39ca73dc6710cf61a5c10d41ed83da28e273cc82b0765318634b8672825b04b46304e778586086a07dc0fb068139d617d82f900d139ce34a8c169ce313e46e44e6f83320bdc1b28be1051e09d2736c9430d1a26c2735c14507e539a63fe81329ccf06b41be89ef054d39961df83c10029038e2a288e501c50cbe106832e9cc71a7421989f09cc31a746d54e5f8c0638ba72ecce3125d396e19d8051023d396615e875a90c3004400a8860859f0a14167822e9caf1d743aa829705bd395640887d69ca7125c365436d86da34fa728c3d909050b86127824d05260b826fbc67304320b2a3f2c0511bed0aae16d875884ff06e4155827f0fc930be3978c2e9afb38ac6be433584221dcc19a4e4f8ac617943bd8b3314d139363a8874b053d1f9610187e503d12f761c38bdc9c970efc3d14e4983da199a6afc2d31abd369e3948da697930dbc5e4426d84da004a723c69d087139161cd8a569c8719ec3398695087139061cd834a9c7f1a541654e3d8a7619a271dc389070e01ca71ac47b140d385e1c3889899a31eac6684d0989c619ea42cc78d14de21625e3c289178d0a161428d089bd7052c0398197070e09941ae4dd386b63112673c9bd0d0e)) (q (ReplayFast.packedGroup 6 0x149c1c985d7027e16ac2ec86ad1dfd063e171865f018e039429389df17420fa41f584bb031e16cc0398f130a4e16ac1ad8353053e1d4c5e4418f85c61a4c25d80c701ca0fac1f4852713be2e84209818f0726175c09f8ed10b55063e29383bb031e005426e85010b56059c2eb42e381ca277c1fb82e3170e16dc5b94b8785c60fdc3a7c7d11d291ab61dd860700290b8e07283eb018e1ab467c8e590d5a33e4072840f1cca1aac16e83f7018e0fac1f485ad0b6e149c5d0874f0cfa0b8c78485ab1d5a0d6c1a98b869ccb1ab42db83f7018e03941f583e90b5a33e42938ba10e9e3934171c7af05c60f1a726c2f71ba11d3e293867d0776063c00a87530e9e13745aa85ab1d420d6c1a9829f03ae2acc75546ad81ca0fac06386ad0cae393472cc2690da1393635680c70cae12ec21286a50d323b9c07283e907d6149c1fb8ba1070e063c33e8e4d078e0edc00a83930cfa13942ec8ea89c9b0b0415e8eb28d5b12ec2128699018e03941f583e91dce149c1fb867d0d5a24142d585b3028a0d6c1a9807313fe3abc5e44d058fa2266a5e4ce4d1cb2139400a46ad818e03941f583e91dce063c1fb89df1d95063e1dd83bd002a181c27240e5818e12ec1c98bc90b5a16dc67c80e5031e2fec3568697101a3a7c5144bfb8d421a9420f4a29939a274455589d288c73cbc47e418f831e03945e48cf90b5a148406384bb08c61ab44068a29078e2e860cf8d049453024c0478ee10c222cfc04546ad818e2f2467c85b7031e0fdc4068b7288c7148417b846308321db43b986ac88c70bdc6e886a8831f2f240c786930b5a03941c98ef485c7024c25b8e58831f12ec20f86991792049e2db8eb081cb2f242db80e5024e1a5c7584127818e0ee42318bc9077a039420c80510b5a16e40da8543067a049c2db80c707720e4c5598f0081cb2f242d680c70b720ef40da83bb19f216dc2a1852108c612ec1c983f70cfa362c20f846508be03945148bfb0d3a090c171812717e22e846df818f11f92fee35481f505fa28525f8c60717e128a633e86990d4a27145fd82690d9e12541f940e58cfa3994072869d101a0b8e7508a2881cb0eec35482e301ca2852732c67d0d321a944e2880d17f73adc4db4bc987ee2934528869516f71f444c94b5186b616aa2cfcab311f90f164af86d912c10d4632b838714110c7e3e888ac81cb0d5c1a8829e818f039476980c7003619ac610819f0029031e072859f018e16b41e240c7863e031c1fb8a510d461a7c439c7d11791118e29f8b50878b0c7c07280c70726118c2a185b719f20f1443986971e36297479e43c59da63bb41e24873971625b4534897888c70fdc52886a31e850c7e0728ebb01ca031c1fb866b063e16b42d88a510d2a118a18fc0e50cd6031c76988730a4210642dc85430a7e16dc67c831f16f609161c983c3123a3c140c8811f048a04825bdc0e51da60e4c0288f05067a2474091431f9da60e4c1e08771036a2fec3b68f2705f60c7c6258dbf0072049c1b48c03174119ae293866a90e7031c52886a30d3e21ca2cfc59f0d9521ce1c983f713aa2bf44b4893f1a6a265a335c019092e3cb22bbc577124d039643980c701ca104c208866b033e0fdc7328b7a9e2717f431186211cb2005277fc78f131626d459c89d09d0316cc0394873818e039420983e90cd6067c1fb85ff0f32181c052867b13aa215e57e899281cb215c07285b7018e16b433585d907263a0476686a110e53a0642b80e50b6e031c2d683930d263a0242bc0e50b6e14fc2a185b9018e10642d6866b033e1e643038eff014a12dc33d879710ae3d2a763ca5d1e261dda42bc19f0bb21a8472c805103260f0c00980111b7e0c94598885681cb19ac06383f714a22d4423286950d461a7c0728ec70b623d0a763c5d9072621ca744c50f133103960cf859907260fdc2ff87970f32181c3b682e51e6216f4504819306ce039417d80c3017a0cf408e8e5c81cb0e4c0728e89020e0cf47634e89877e3b3c1928e889e6317fc4ea8f3114ba26645bf89b2979325a46ca899a96f73d3c52e8b7a90e32f246ca8f4e8cd719ac29388709e9f25a44b3855b1e612dee4cc89890ab62bf2335c0c70cd62dec7a785ad07263d4477a4e818d2e3a027a8c6970b6e16b41c98e809e9f2dec33580c70b5a1a843498ecc9e9b16dc7a5c9c51386297455589729e9303bc4914f478b6e16b4772c76f0b0d2dee063866b0a423b9432f8b7a9e8b1dec4e24b7b99f216dc2908d0516f60f0a772c3bf0ee23b92335c0c7072629445a884650d2a1a8c34f866b1dae16c477a4f4393aa2e2c798c9691d7a14c277ace9f138d3b5e4e28a5d12e12dee16082bd1de919ae1fb8f310b6216f44ea8f430cd63b5c68283c30176024c5bd466b93aa0fdc3358ed78a1a14c44c9466b9a0a0e4c0da83c3012619ac2d5890d1dad3d0e2d889d50b7a0fdc1e083bf0ee206d4772852901ca0e4c192850d0a62265c4c7893f1abe249a798c3f708c727143bd8f310aba118a7a0c99712663b045824f3b8ad215744934f39911a3cde00e8aab10bd3b967728f270ed93cc657e846386ea25a2063c0c708c63aee2cd86ca88c7031c25d8d8b1d76117c79885210a8616dc67c840f08c63ce479b85ad0b6e3cec79fc9771e7b26cc4b18aa113a53cee3bb8a5d12213cde79b8eed998e3bb25fdc26717f6) (q (ReplayFast.packedGroup 6 0x167425d80c70b3112de27685b10cae0c7c30386090f4a12dc57580148b330fdc33e8599165e10922ccc5d90d263e0c6e582f71efd13b60fa8ebb07ee13b42cc89d51e563dec5558ef88b3312ec0fa84ed063e27541fb8599084a1a6442b459987ee10443498efe89db07d475d83f709da1d3c1fb85ff03ea13b418f8ebb0bb210442cc8f690d2e21c22ccc4ed1d760c7c2ff85d914523da2276c4bb0b6601cc18f85fd05b2188c310875a83eb3aec18f83f7082616dc5b98ebb0b6e07d418f84130b5a33e41f4801b003216641fb867d09da181c3a984b705b21d6c3c988c50ed934160c789b3166224d2462c3011a3a3b5a276c4131a0907d62db831f08263aec1fb8b73018e167467c8dcb05ee16dc18f84130b5a150c2dc853f081e3aec00c83f70cfa302c0fa875305b209840c982c506c207ec1b384ed0d363d12276c0511ec2047c7b641f5863e031c2ce8cf91b960bdc25d8ced0b5a16dc20784131d760fa400d85d907ee19f475c81f5011e13b434d88c489db13b460c48c598861aaa0fac5ad0b6e33e430881f5052a1ebc7ba41f58b6e031c2ce8cf90b720c7c20784131d7612ec1b0828b1eee3dd434d81f4863f16742cc84bb018e0fdc0058ced1d76231432b85b70eda3e3417f831e918b12ec2ce8ced0b322314211841d0eda1a5417f8f6e918b12ec2ce8ced0b3233e42d68f8d1b960bfc42f888d155600741fb867d1f1623127c6c2fd04ca0d92462c08b0ea623127c5c76d0d263dba2fec5fd0c0200527c4cc07195e2522778c98512923bc44ca4b2f8d322cba17acac914020bd45624f87872a25ba7c2c7731a392ade34d8ab69f073bd44e34f8183ca24fa7bfcf57138d27f63b789fc9edb3d8c7b642bb85760a7a514c5271c9a28a42ec8f7d8f1e3dc457d8cf29ef71f444cb4f79952a256a0fac01b03ea01cc14f8261002a17f43d74f778bb20fdc33e85fd18323ae4276c9db09d93dd626e875a9ee70b6c10682c49ee32a544af4bad85fa2eb21aac3550d993cd617e8f349edf0bf442748f591a626b41d287b91156208c0d582a689db27147b78ea11b5226dc3c586510caa23d415a86f5004a235c4c284ed135d3dbe3bc89b70dbe27027b6c95b15c224b27b5c3a112bd3da642089c69ecf05141b24f218d323c827b2c2ff0ed9234617e88d09ec73a5c60386df1ea93d864dc894912be079459b4f5f84ca07527aec76905fa22727adc2e71eb325841958938965f1a945974f579e7a1e3a7aac1e512993d4e195885e9b4b26f44a68da5139535466a887e299e733cc4b04f519e6227127a7ce9f1e7b0e844ae4f3584e20d92798c9c31556270276fcedf00253cbe2b389829e5b2584793cd3512713c6e4db8c39128d29461ca895c8c1f0fdc7a1400b8016183c2db8a510d2a0fdc2db8b7a8c1f183c0058ed70d261a5452885ad0d2e2e2c787896712da35644ba460f818e3b5c005869514a2183c34985ad1d8e1dbc4e789b313122ec459c460f8ede22843d144ed8c1e13b278ac7d112d13b363508ecc968b2d144e34f1381ca39943c64f098ee639d43b64f058736259a77fc9db10ad3be657e89949deb39943c74eed91c225c26cacd9512e93b9e060803a85f70bec07d4ce199c225e2770cad313593b46171878c9d972fdc1364ec987363ade2f2896c968b399474f424793a62d144b1404f809e0cfc1234de99bd2251a12ec34f069a0ab412e4eb398b6240a757ca5d12d13ab61ca89609b170e544aa4d5d8e823026169894496fb029c613889c80172df400544219812254205cc0b90075002e210800a97e320b40394a4d836a0c8a416c2630d99002e4168a4d17e2002c5fdc9b7138a25c458389c297e31a747904a4d905a002c06383f70d5e1aa42298a4d17e22d02526c67d14992fc65fb860900d61dbc36682bf014d293678b8b8b12223b224fec20f0cf52106072878a905b3be4005cb7d00150e2e1c5841f851e327a171c3a112a1002e171800b0a423c52136c26d0d99002e00584bb0842107c5fd86991d9904ee09d8143108201ca07dc339066203ec01d445f90c229dc625400b85c612ec6c5841f08be2fc40638d5d149a33e46638bfb001627144fe86090b3630d441649fd85c612ec6c5841f08be2fc40638d5d149a33e46638bfb0a861e8c3d08769181e1b342d18263105a02244fe80ca905b004464e8c4b1192212a005c771105a1e8c304859b186a002a4fec0e70fc225c43c089fc9083331c044482d85f20bec4468841109623244164d5d8d322f946ae8c0e9d5726bc5c38a689d53086419c400b8022002c05183389a0b0fdc33e8d050d3626dc4e288f5138115262a487649d2b0e6c4b74e65873625c2682c67d156d2f261cd8976970f0e6c4b942e385c62df62db8a4c8ea7181c3048f348a1700440a444218b5a2932171c2e306a7063c4e242e38d32107c2da8420831f3c0c3bd8abd16f903964e187231381031e06384bb01ca149c1f583e913be2e84171865f0822063c32b85b1070e2824732801506a6142c3d886ad09c90d4e07280c705c6063c32b83870b62104c1c983f70d262ba474f8d04831f039417184130822197c063852713be2e841f584bb07ee063c3a98b87179216cc039852706a60f1c732c2c1057a0a7a1a9c39306a616ac2ec878f1a092f262938e4d1d612e1e29386ad0b560d6450a8eb08ea7) (ReplayFast.packedGroup 6 0x1ed2438c179035d0436438810d136d1afe2de886e8d4f051c046410d821a39040728ee10cfa043443886a7087a390475089c301ca162c30989c10dae110c39f878b094e131c27d86bf108a20fc2404f2987422b72768c36912e9399e5ae8ed09c83399c2de8f29193e25c4129836905d23902794c657101b1c344064f21916a33e278dce990f153c4e2b189ac9dff0c1c32a4ef984e20752733c10d10e2270c4db89ef138938b64918a5d1269341e3ad8d070d9d043608689c69b7f075c59b4dbd959228143dc8847034e3be26b7c2fd06c53596160835e994f09841ae4c358a1e2552567c0151b7d0d1e4428c348223329c3b2410d8cfa21c408686a5068e044475086570b6216dc13d89b7190a242c46988971306270428989928ea701bc74341118ea60d1c0888ef48ea71d4c1a348f586d20f4243ac2e912d920961478874868f21c41a38817938a1f7677f89b689930be4716446f84a60d3a1a3c871136e27141a3846f159e043435282210e6a1e2c3c782b513b63acc44b89ad1e7a36f464a8b911aca0c441be83a5140a1f7447a882509a6399c6b743478b5a0d1a237c10d0d4a260a1a3c6b1159e21c408686a50e6a19f44858897130626dc4c989c50ae236f41c2878b0f1e0ad440b8ac908de1cc426984c9068d205e40b875f1ae13c1e18385348f6b14dc29880d90f692b3e43889b7138a2b3c77fcabd13813bb6046849a9d773bb44e24acf938a2b3c4b882e91cca0dd274fc49711692b9e52e8966959f2b3c74f8ea48baf0bfc2eb8ae700213ad624b8bf71bde13b274fc80d0da12bae17f85d6865b0e8c19641a580be281442489e509fa0692086c10d0b6e2b3c575810d0b5a2e2c4b88e8f901a33e2626c09b013a0f52086caeb10e21aac08689b71d1e16ec2d8878f07262e2c4b88c4d05ee3cf2747c993112e234c485843d0e6a2714747849f0b5e26b42b68b910eee1e2c3c78ccd1d3d3a3e74789c49d3f1bd415a8eb49d1f29dc4b8878f07263cf417b884f1cd70d9c3bd4c9d80223272626c84f17ba3a3a5bdc84509f927fe75988fb0ada240a427c35f06ba04fc766410d821a1d4e2d88ea482231bfc32b8269070e27fc439884f05fa2fdc3a98e6b06c5043675d88710d56251c4e28ea50c2610f433e8dbd13260e1444b88d3121617dc2fc855d0a1e2dec5028e9f100e20e416483a307aa1e340d782b3045a04440868535189a2c4a5bdc99308122dea77cc4fd0c393b3613480729d7721c44db4eb989561dda75ac05f140a21244f284fd02fa186a196c38506593a7e2fc855d13ca2814713877a9d032d744b74c71899a1202575c9c110e22bac750867d128e26dc6f986e30b6e264c4a389b703ca3c6c4b8889711a6242c740872d1d3e1e3c1d28c7101b20dec1874e9f8e5a225c469890b0f123a7c638855d1c513a7e2f585b113593a063c58cd11d492bae4e2887115d6270260cc83508152bae75089471d6a26da438c9c7024e2bac60c87050cd2075c4388d2595aa25c268ecb5d12d1306660c88711e2533f64b08c81127121c657588710b7a296a60ccaeb0b621c3c4388ecc9787059c2d5479191c21e44520437586ea238436a8d2495d72bac76b4b7385d20d2a512ca2506191b263648362965f1de44e24aeb90e22b3e36a8a98956f03943c64a998eee2712517c9ed13a528a61dd83bd07e52456303879a920b0e1c32b48c5876e0ed400948719d62002c334887103e2195a438ceb1001619a443888c50cd207cc14c8a090b621ec2438c9c700163ac43348871118b07bc32b487385fe2b3a438c00b1d6219a466886a103e60a644588f4f05ee0d741c98e9e8baf051c6e5835f0b5633e436881730966175a218c4310119031e45880c703e5215e17b8cfc8ea73b4c5e146d18b5e3a02336ca9903e5197e1c1877a8c1f372c67c4491892200522fec071122907d614c8390818f0a641b0400b818e049c0fa8b41001513b62938015028a16aa005c127001616dc25d85fd084a1a742d884ed0c1d17f600585b70b62049c27683f70d2e3d0a276c00b0b6e195c09384bb07ee13b41c784251cb217f2276c00b0cae0e1c2d881270d261ec4504435583fa334a005c12709da0d5400589df09760fdc33e865f0b5a2adc5b9465f87ee10942fec6990e9d0d560fa80c70bfa148467c83550bfa13b467c83f70cbe39645b9465f8bfa148409384ed0b5a0fdc33e8f210d363064726865f1ec62acc4e5465f9d323de22fec4ed0976049c0fa83f7071e109421186990a4e241479585b300e6396479444ed83ea031c276852119f2104c00585fd06ab168c25b826906a917f627681270826002c2908cf90d26197c0fa85ab1cb2051c7ae876d0cda3d7c79c44ed824e1a4c34b869503ea12ec1fb8f19083a149c2d5816710e601cc72c8f2b09da2aac4c389970ae217f2310c39b19c117f64cb8ec10a6115de4c784f912f5049e09383f716f513b63e88994896f16ac7c68dcb05fe3c1a1aaccf90da2168c6e5835506c10c7e4c7857712f50aee52e896c83eb07d425b8ebb07ee1d3c276865703ea0c7c1f480c707ee197c2fe86070c1200545bd876f17ca19ec3c182bf057517f618f84ed0b6207d425b8ebb07d2006c2ec84bb018e0fdc2fe8f430d2e3e0a2fec6570b3a17646768dcb0b320bdc73d8f688b330e1c51744b7896e13b432b81f51d76)))) (q (q (ReplayFast.packedGroup 6 0x29b20d2cc5b034935062b18d4089a3009c2684d7d8f0e3df22ebc1470bad31ae04e8c6a972f30945cb455b8ab635f20a7cdeb029d3b7e3458a129cdf023c7374a1b8c0e286a2fec7a50bf910c60b184309cb70bf476f4b239cb60482340c681164535d634c8d74868f01b41a346ad833e1ab238ec4bf0e3918861a1862098e3128c63849dd8ee627725e5c09317951206251848083b70fac0ed4061853a01827cbcd5508190a06140828715ca18543a44cc38732330a7cac0d903b93e4e04d809d07ad1326382866285c31dc42648209077e0b827c8c5e71f1f069c30c4f8b9d421d92016c42700593e0e36b88ec9eff0a543ab47d38b761c3c505451b8a361f4a7bdc4bb0cc13dde29787a28f8b0bbc3e24f6f853201ca7b4ce4b12691c8625f87209ecb101c4c545138022144a78ac9bb1e1726e45f689aa9dc3137c631cc630b553b0e06c8ee09a031c6c0f7866893f72b1c49f45d592da25a4680892285eb0e545948970824f17542d882f5024e195c38d8f6885eb27ec17a850d12e23a846294c519d4225c47618c528d9325bc57c897485eb27ec2ea810d0b6e0bd43bf86c88a5f024478542f58baa16dc09d89fb021a0bd4122874f0fc225c41b48ea10616314c297899285eb17542de85bb0b6e04ec4fd810d1e2a142c7b789d50e9e16dc4b885bb0b7a142c0ba86570b163d941b387830f42065c2d5849b07b20e4c1e987e114663a84185815905ea314c1a5834d0a5e02c412c81351186314217acea105e93dbe3b88f6d87821e8a78ac5d50cae16dc09d89fb021a024478a83c30f421e0c4ea874f1ecb3d94013896f117625d4479896912e6134457c4f158baa25c408687711e2a195a4fdc5d5027627ec3548705024e3da63348cbb83ae34924fdc5d513f6049c65d865693f717542d889fa99d733ac67f481f87a20f4c1518177103d3d967b28b0c957325644aa8ab9124127ee2ea89fb12e23d9432b85bd0e1a20945864f6594a225c278ac79b0f461e0c1c98b0c93f704342ea85b70ee21e6c3d189d50726195c3bf878304f62c344fd42f388020bca586c2e915aa0da447a81d706960b1c58649fb92de21fc45d88f312da25a478a8ebd188228446dd8e2513f53c861668cd28bab17544e24791939237244a445d58f223c82060c0c11d76175265dc1f119753d8e2dc8cf9150a32ec14686cc9ebf125445a48cd892a23327aecc5312ed3d167a181251bca0efc4844f438322066c0924a1d891e2872790c9c50276270c4db8b0712e12bd64bb899915ea258a725cb0f133109163b88e4a827704ec08682451e423ac2795c3bd01122bae2948aea9e431e941a84ecb8e2633e2122c13b0d3e043479086070bfe3b2c38787a5048a2ba2790c13b0d3e0434765870f0b621e9457485fd048b195c2dd829504893b2e4e2813b0f23049c3c889709d7712cc2d54e8f8dfa341a745cad506e2285c66081d919a5341e7698bc38d9a04543344a1b892a2f0c50d4b9d892a3c82576c6ff1da528ae37f8e8a943722145fb42f5932a25cc57a895e85e70bcc17a484b8aba266238bc3b90ee21e72289c013002a212a09dc10d0276144c355c6570e2e0e1c574460f8b3a183a1d8c37d1ec10a7e3b883b0822726ac4ad8113125904ee28985b10a2604ec14f86a50b6e3a844b882e90d55240661c89488d572b1430fc991187224fa2feca2b0ee2187a14fc10d053e144c35589010c0e195c38b85fc9203043414f85130b6e04ec364cea10f361dc43f08ac51325187e048809307861e82285c50b002a2bb2289c51313890a7e086829f0bb204ec3d287a91d42144c4e589b30ac625dc4de891711be228c33e82e915aa17443b281df0a32146c6a587bd1d761b843eb451382761f7214fc10d0f4a1d2c3a887a902763a841c6867d031e228c46f8917137a25dc4d989cb06d230e456a82e90ba225340eb86a515ce15d4289899919f20a7c129834b07260e543d1877112c504ee09d87030da2043409d874b1202221409f86ff1a0e187c30486071802166c50d8a3707761ab45ce461f8c3e1e6c2d5876918021b22683c13b0b72221248ac3bb11a2022a480c13b0dfe223636a8eba8ea71dc4480413b8ea604ec2db8ed68eb7004400a888c8ea73a3c09dc10d1d1604ea2fec6570b760b74122c5070eb504ee0868f43122a17f4352813b048a181c3048ecb1ca6223400882db0eb6341c28382630ea5091635285850f361e843b88ed31e5605c4122413b821a3d0c48a85ff0b5e187c3cd87a10ed21dc436586cd1da6125c09d891d1776331c44680cb019a27140ee8eae9e87245408687a51dad3ad652e8950922b043448a8e8b9d16195a48ac10d122a3ad43d086070c1237bc2cf4eb587760ef45fb859e922b245446886cd04de3ad43038609002a2e760088b9c9d6b234475a87a3173a1d9c5754915877a1e543cb8ecb1d6a2e742948f648bfb17f432b8ed70bfa195c2fe810d0da230047a18f45122a28a43ce4f458ea604347a18073027e3d743d18f45077a3b2a7aec59b181d3d1608687a3145212540b185aa9e871da45fb86cb145212cc42745fd821a17f4745c06d193e0a3c57445fd821a1aac74585fc9e7300444464e8b8f52141446e875a911b3a2c4464f2b8bfa3a1a573cae71311374e3cb8dd30b5504ee09d835b0785043608689c69dc3034c0154e418dd6) (ReplayFast.packedGroup 6 0xb74128829b0eb12b9e4de8df3129909e62d68278853b0294035427984f20a743b7852115ce2d043cd866b1886286c21c806b0ce20294161869b0e960f043668cf904ce086a621c76f1fb12b9e45082788d5b1ab424b843900d6029415f8be50e961b32356c6d3181e0b045f24279853a1dbc29086ad04f21db43b787a30cb619cc1948ae696031a2c4c04ae78ede1e8c7bb8fea8cb71dbc32d4751939e19fc4de465b8122408213cc6ad04f21a4c7a344f3939e2c044a6438d8f8a258a005c65b001509e6356829d0ede148457385b70f461a6c3cd87510e9616e467c85b504f613cc621850b078640b400b838d04f1310e3b78091032e0f042b785ab00360fbc62144f38ede1e6c3d487a307260914279818f139626f44bb89630c720bbc641c54906312b9e7a386ada0821ab43498e388d5b16dc2ff876f0c0e182480d85d9053a33e413d84f320521ab2279c9db05422b9c0c78eb31146237c4d986190c2e3e440d584f3190541160c78ee99dd226f281fc76f194938e63b786070c12406c81f84131c714076756901ca0872de44ac50418bb217fc2db829d1d8f3b1c4e789b316722622819cb2912ed0a763b7829d0a5619bc5ce8b41077a029a337c76f0c0e182405345078ef6258c4de8f55166d0a76283876f0cde0a743d183bd202e0a7c34d8521014e40cc26f867b03a2086a819c76f0cde1e8c29085ab06b30d6450a49e993d20052337c29d0a0e1a4c3b785210c0e182480d8cf90b6e166c337860f0d5b0044616460f8776183c045466f8d5a40a45f2826105b21d2c162800b0cde0fd2283c76f0a0e16dc2d685869fb316dc2c3406985fa01a2283c5ff0ede1824303901b0bb2141c8148011159e217459c801c8a0f17fc1dd8be50b6e1eca14ec76f0a0e405c14f90330f460ef46bd90151af6148467c808305390ec655e83b0853b02340a385ab09b2137c33a821b05ba1d6414e8fd8a02b1dbc80a50338b5a40ca81bc6611f961c72819c5b71dca141e3b786070c1217fc81b90331af61e5c2834ac1958226f2809c6850d0e24f2283ccf90b6a167413082d90a0e404c1b0503f8ede3f2c3338e3903e640a481ec20f18c130b647e837d185940de2db9036a07726bc4c28c7d129140e64c08b39135540de3b786070c1217fc3d9903298c710cc236490d98c6126c2b7806f121938e63038e38a06b083c33a460f85fe183a819cb2d1af540863d181970ade40842d54f2b8a42006417f81471e5604142a0c5410195409e8138de49d530efc75450318a4216dc071860f15d53bce1df8be484f309e4779502da05a2462817c943167224f2816c4911fde3bb2815c2f70c1d40a63038609002900e600880150071409e0b681b4981b004400a801c8a37077c28d43018032006c1808c0ca04b037c2a25023a0123f742d5502187de19c280fc527092e246280ec97514e6258280dc01b002610e46134f6785fa3b747b35019811610cc338501787762d0280ac4370ce1404e0308758a023029433a500f811e022417f8fb0884b12ec212500d8742258a805cc350a9940262718670a00f3f844ca50059d8215327d8cfb106c9400e4cd89d1139a26fc566898aa0030afc3394fff92b62cec4964ffd92ca2cec49b4fe39fc6265a7fdc1e512793fe613487030d993fde4c387231309332666489be967f051c59f4ff5885a28025ffc06f17fd3fce5cc89589fe3125451b4fef89be2bca7f6c2fd0b76195c71d8ebb84ca0d8a59fcebb167d19de29385290ced3fae05286728baf35942eb4fe98e4621b233bc03d007e19da7f0c9af13923f844dc49e9886e27a27f3c97f130e2fb44c24fe585ce256a7f1c723132933a667489b49ecf19cc10a81cf1ece35ea476c95912a623b44ad4fe18ad626127efc991137e3a6469d4fdd89be19c262acefd18a93f6e26f846c9fb30a444394f37802a004c0088f369faf10c4208808c950f0bfc5434fd584a60b12778cef113713f4e3b48fd184de222216fc2df05160a541ae4905852224141b14fcf9f96198425a80729f9b05f41e94fcb8cce0a6c33044ed89da05145758f35011113b6047809109d93f2644d88d7121e281a7e3c893119e241c503420d85b608341274d659aca0d8a7e2c5bd0e293f0e4cc8935137a253400689889f83256c49682e71a1d3efe55989629f7b0e8418c4a79935626c44bf8acd135d0c564b38315127515be53c85aa823315bc08c4f599eb2257a7ddc95b12be1b5c4b04fb9964e24827dbc5bd0cae296c7dac1f10cc5241614e83908d7f1afc4824fa38a5615947d183f2969b028c00a8909191a215c5a64fb386f234fa6e9c6d302c6374a7d8cdcb04e93ebe169894e9f5b0e7416683d49f5713e452587469f531f2c564804703c208ba7d3c0f315bd3e961668740920b24143c24915877a3e8a295c91505fe051c2954fa3828a3cd404786091e5613b624b84ec922b09bc48a84970da53e863c7839311a13e7e24b827101112ab65568b7e865f0cec1974aed95da04027cecaaf126d3e6e38284c9022a1b32456c011002a22b242ec011002a004c42e48ad802622b2632cb370616077c6324f998dfa3b4a7bec36905d22abc61c891e897312e42844e6f89aa131c3a24deb87322ca2268c55d09a129360258a4c829f005c0a74c5b833e39ba579c77315e52c866128b2080b306ac02c4a6d89aa)) (q (ReplayFast.packedGroup 6 0x241443941498fba3c0201fc27901c60d4c67c8fcb007e052401c80bb0ee21e8c0a4803f0b6e2a1a0fac2111b5502ee2db825e807f33e413c80e306a63f2c13c85810b6a16e40a4803f0072038c1a985b70a4202ec3b881f51eda142a0fac4ff042611da05dc2790b6a16e40a4803f0072038c1a985b70a4202ec048865b208a07d42db81490072148421d83ef0b5604a40c7902c817709e42c080e30a42142c05d846d123105260a480e304f20d4c7658a74829309e4071835300720a7c10f81490b6a00fc2db838d052d087e07185b704f2148410f83b0852f0cfc67c8353018213fc28382dd0eb21b5414d824903f60a5a283c04d08e210d4234c50706fa2712229c2750cb90a5e4f68296829300e413c80e306a614842c085b507620e340a443b1967e051c05d85aa829300e4071827906a600fc14f85b90b6e05221c6c145077a33b43d141498b0206d406084ff08ee012c0a4833d019a041c090414991420ec47aa8a3f12c5030600a8c2c817713fc7ed403f8b6e00e413c85210126023c2dc8cf9007e09140a48019018215bc05d82f904be118c76b42f9836a16045144149807e16e4047803904f2038c1a9852112323f3c13c80e306a6023c01c8521007e24642dc8149078a09142db904503ea097e716818f071907d62c08dae807f038c67c82d90b7200e413c83530b6e148480b83bb053e1e8c3b48fcb03de0d9c03081f50eb200fc19f903108d20944283403f8b0215140668452807309e401c86070c12004401f80170032183c20c85d90b6e34142dc819301c616dc01c80170c0e182400880190c1e33e416c803f0a8614fc13c84190bb20d4c29088d905f2030c3b687930eba139c789825e91b3411416c820f08ca19d414d844f0eb1119610784618096092a1a9c69902750be620a807305b210641918121149a119422a8461067a3e143ac8ea10daa414a01fc52104f200e401f846d1632038c34f86070c1200442ec85b70b7233e444a82d90eb2139c12fcab320b5084e0259044807f181c30480390022005c00c860f0bb216dc13c852108da341201cc6090c0e16dc13c803907ee106401f88fd182619f4103cd7b07e500fe13c8039081e106407185b7011616e467c859d0a860b6412f821305f2064c01f833f208a07ae16c86a5040e07ac12442f987763e32109c3bf04260b12082c771077e084c17c8338807f160460581210646012c19e40398c12181c2ec80e30b6e09e40829029159e23f4009885f11b200fc01c8abd0a261a7c5d4410581c609e4082869f1f9633e2082c52104f2038c2cd85b7122a04141a94a87831e0e4c7924a29949a0cf4090491599f2166c2ce85b704f214841dd82611db60d841fa8367122a1dec4de49159382271436f8b2e91433f9456045099afe23aa229cb2f08a63f94185445393821b7c4e2410587ea220c10a808a81c716b413c81050832038c2db88a11886114c5fd852b0a111aa6343894a88a7038c5ce80e304f2041435485b7122a114c621841917f51aa613c8105083216dc2298c4301c6411c5fd445381c6041413c8419081e114c2db904917f5114e30486070ede2df4337889d08a641921c6c38d12ed15063b88d2a8a132e7448a801088db160481241059142310c67c8105024e3f2c4508105188616dc5fd4297926a2b844b1410581c6228462181050b6e2e74826426d8122125448c410581c6310c2db85b519f209e42908093011e14ac28481271d7e3d8c514826d0032161c3b488b5020a10ec2d1854108d909b60718093011e14ac514812704f2407c045826d08760a6c14b86a9040e0cfc1244a29824e09e429085810a8a11b406f901f0875228645080e2944b1a8c72440e38b5a038a231c6951f950f1626f83ef0add038e0718a871e9909960cb87a283df0eec65340e381c616dc75f827908c6106429081ef0a8a033479b8f4b0daa0f141738a2483df038c2318c7704f210642db8cf9043e07bc7a585870daa1da453a86690d4622c414c8a2906b9087e13c8581002e3caa0f7c09304f2106429084311f9607bc13282fd0d46087a7a5c4630eee3cde8258c7784f2106434a903688c7118c543c0e31885118e2db904081c733e42db846301c609e420c8fcb0d2a3d2a071c5b719f209e423184190c12181c290902b1e6e0eec1308a8701c6166c67c827908320eec76d8fcb08b631da815d06b077240aa835c5b708c61824303906b1e6f3cdc47e506b84f214842c0859b0c120eec76d8c1718ee1a8c22e833d204d419e34a866716da0724833506983ae0c32833c69516da38fc1078c929db7167467c8f8d0c1d1206265848088c716dc303860904f2118c76d801088c716dc304860720ce40a40098462a0cf16dc76d8278a0cb1dbc52a4edb9db641046d290638ede417a6d2c7771b49146e31c851b18a541862538616a0bf1a74652505d939618e44de505b8c2e26ca1fac43307e9416650a8ea0a0af256c7c38ffe8d531aa40268470a0ab1a74124505393da2b9a828c2dd0eb1413e7fc8cf8a09b24541f9504b8b6e2712646c98313862ce44d64b4d969a1dc464646cf8d9e0a2c3ac50498c12181c823c52b07e521ce0a38b3f0b5613643ac828b052a21ca13cc5b704f1410676d8a9884f309e4758502d92c625dc1ca9032a0431dc43d14fd983de198a616c01318593d1e0d38a4a9c73) (q (ReplayFast.packedGroup 6 0x309c0358f8513fa3bbc0fd82bf0d9a1c143b682e50497092c5b2895b187224e2125c93b14063782060c039132e00e4061876f049614ac4b4898f13aa18243038149084e03041df82771fd5092e33e868d194a24fa0a4c06b1f0a07ec12540c18072030c2958969131e230c443876f13aa176406090010ce61b3410c86d50e0a255409189908183176401c89d50aa6039c061898f0ede14ac3038277043202540a481610d3a0cbc0604277807225a446188870ede181c2ec89551b1629cc0fd806b0292264409186d51ca607de21c869d02c105263828b6d1ca610e2091c54d0a321d7c2a986510292418441a8b390815030e09180c303ee3b5a091c0390246030c09d81f70f4a264c287821392e20ba43e98f8a83ef048c109803903ee030c4c9813b135a2ab44e2421383ee030c40b41f78776084a061c03913aa048c2ec876f01861a4c52a86710ce6109c0fd821903ee4064234846d1a76092e4aa8d8b173107de303812301861a4c3b786711dfa29546558c9281871dbc09186090072030c1a98a552032006423481f7049608641df82fa849705843b787e1049609dc52e89bd1aea040213bcdff1201092e3f0816112e637fc4b741f78ede295416d820f071a07dc232824b20aa0cfc22c83bf1ee609dc3ac41f7917a07dc162829b0f2e1d5a236c9d51d7a1532234c0390776051c17f810118023592061c0390ede048c304860720363bbc23480c302c211b41df81010a1e063c240d05d1eb911b601c816102d61f8419e846d1de237fc6b5892c88db014401c85850c12409a0b5c97312de05a64b38a030c722bda0b0c61f12d1030e3b783bb0202393422a833d01863bc47e18fc10dbe3692061c0510b0a37940da816102d205ac3f280c306bd11a634d903e88ab26544c88abd1331110669f8a82887713e42158a131e8e186a191c96718fa24ea17ad04312d9064e3b789ab12da18e43b282e505de3aa44ac40c38186302a0a4c2ef072a03cc18b8b110011048e09189c30292048c01c89930a1e26b42ec89d514c234ec6bb8f951382176458b858b0a1e25c41b48cc305d2314c786830b07ca1904069873b0f7a1fd440080f719fe0bd20a4c123138200e44ea81230b1617640c98323084226b455585d9162e00e44ff83bb029210f44e283510f2610ec27886168877039c69d850f1aee0a84041843b085e0f64584808b0a6a051c17f89e2887720f47c887c8884300e44c94347858e3f52191c9d513b2097c62842f998a625c212fc2a1138608564e089ff132626dc078caf903be1b5c612871f0ba2110c1a1850f1aee34ec58b8ec31f2a00ac56480f10fce20fc66a825b0e4a097a091c2f90ede064c01c89d50c121764191869516da07ec10c820f042a19c43f0833d1dde406421390670eda402c22a8451017a030c18b8123072a1082191c3231d8227244dd8325801e25d2191c5d913aa27fc191834705420c9444d88d7137225cc56a850f1f2a34ec1b482e903be079c6208ac9140a285c18589e501a63fd2192c2a1064a0ec444988cf12de25145ef8a1706e23a2c69f84158e4a37221d8c63915f20cac4fd8a0285f3064c17c83bb02921dbc30386951ece406417f8a14871b1a7481a4347852e0c96287869d041e2efc2a643238ede26544c8832b20be24fa18fc02b15f10be60c9876f07761e743d980390e9e0fdc17c814914290be60a482ff05fa022c21983f50cf6169c24582bf1c760d8214bc9af13560cac4a141938bb2064c646421f9672260a0c9c21f0072176414b8ec70c0e1dbc304901b1dde195c2de81930eda0be481f8c5519250be601c876f0c0e182480d8eef0eda0b9438d85850bb2002c34b866900a2075c14c88b1052628243cb82c504320cf46f28f41063e10847dc83951a6a40ba14bc2790cfa40fc507427993aa1d3c01f89ff0c2e31e413c832320720be431c82968647261c220900485f31b5c81c4297852e0ae64c38aa913750a5e81c8c5d09a2194a13cc577132d09de148827684bf1b0c2408c06843f0eec10f876f04263d4210fc3bb0f3a1ecc109c6570b3a16620a4c76b0b4a28c477740e3959a3fec57c40c1924e15dc56c403f94f2263a01cc5ad19f2038c01c85b9110a331c74f80c1029209e41a985b70426087c0448ed70ede2d0433881910782247444186cd04360454145875908b2094419f80df007d087e01c827901c60d4c06082130b6e33e42dc8885043e331c3ad421f89fe12543674213a09e038a060c0e3007216d42dc80c0840f023c049876f1fd62d020a4c03901c6052467c859b068d052613c80e30c12181c1a98206822f1d3415c86cc818322145f840bb822e239a01fc04b064500e60608279007e10642db8039029202ec3b88a870f45052601f853f0b7203042a18279081e106401c85b70a4205243d18ba1036a087c1098324843f1484297890d05f1052601f853f0b7203042a18279081e106401c80e306a616dc2908771208a012c0a4809109fe0be47708474829314842b7890d05f2063419140c184f200fc20a841901c616dc01c8353053e16e467c8543071a087c17c80c107260eec0a4827903d71dbc16540c1853e0cfc13c8415071a33e4207841901c60d4c2db852115d612dc3d185a30ede07ac06084ff09ca115471c846883d70cfc04581eb08d1087e14f80e30b6e1484741810705fe) (ReplayFast.packedGroup 6 0xe40608b7701c61344050853f07260ef42a489d5007e360c62e801d0a2626e444989810982143c712818f08d9007601c80c116ee0b0c4ea80a10a7e0e4c1de8549007e3174071801d01520c7c3a7401d877a03045bb80a1003a07541218a151fda058a121c76b05fa109404641d58b420d62071c1d50a7e0ef41c980c116ee00e4050854909220b0c01c80a101822ddc29f8393077a15242de81b50b0a275401f8c5d0486014419e8de51de2038c7ff4243877a35ec80a803907262ddc3b7824316e2058c04685ab078a02a433a874f03f60c7c5cc895a84870ef46bd90150ede051c5b8808c83ab03045bb86af0072161429f83bd07261dbc0508549092209e43b585270a52041c44e820b0cf6109c7f6813f13ee0d6c0da81d503ae090c090900715f23ffa248c9c912c226ec22cc639106109e601c80a101822ddc29f8393077a19f42a489d506b216ac7f686570b7612443a7827b09363bb40138459098202a413c8c5d063e241c4dc89811c52179c3938403140d0c7e203898511ee38a418f4425807210944f44549910e23ec461898f115a26544cb8955132225ec26086d70886389476f84050c5e292a29fc76f01821e8a285c5070d5226ea283c68d1b39134e16189bb0d0a261a268cfbb11d912de62e861d1f5a3e5469f4459931e27ac4d5401d959e0054009885d0a26217c7c1801c86e7221c47d899912d226544aa836f05de0e143bc86e50dce0d346758318859f25b41ca8958858719fc58042079652048e4b38acd12dd028609180a11d61064e25e81f100e5063e2f38372824700e4050808f012603043b78b411dca405c1df82c30246390c0b08b410586023c049820711061ab20b0c18f20ba2bd2050c0c1014205840c942778a1e35dc530890b138226dc22c80f082c304ec0b04193814209dc167819313850b3e382882d0cad064e05082cf032626b406089c112e2234c48588970a1e0a8420a824512b910561ca82ef16ca0c643b280f301ea18fc320873b102a279410184f10829122e469890b112e0ba41b48a1718a62b54185863f0c82075c069873b0cc6279436a84f10e4a1cfa13bc0a11386162c150803913aa028416781930182091413b435394c20d4c4f2427794c2097e3f0850f121626b44b8895d072a2d943178cc11baa0cbc13b854c832703040c9825e88db34a47d5446997d234fc6e4419386a20eec3d187690f06064a12fc2cf0a56143c050803913aa0a842c589d914c235dc22c825e88cb29842878d7708b3242c4e089b70e3e27044d689b70bce178c2e88f95140d0b3e050842082c31e940b082bd1f8a1d5a0f7cd370f41064e0f7865682c31e943d040a180721dbc0608b410586023c80b812301422ddc4ea8161059e064a1c6c50f07190b3e2f185e701261dbc1618e430a1e0efc1c982a10b160b3c054832f12c2254445b887b11de256c4f2838d98820d4e71482fa865f178c2f3850f14c235dc7148c4d0fb227943dc8803026a0a041778a7304fa0cbc564427d86d60f4413e8348865f01741fe81b915a90bee6268a4b140a0dac1e8428192ea25bc33f8c411876281414086ed0ca50b3e049876f0586390c28783bf07260a84047808b0cf63fac0db901b084e19f421e9063162600cc16b82cf12a223bc4ad8cfd13ca3104713836b14090b3e019850f01e603bc7148c4d010227943f188190f9e011c17d8a7304060b3c1fe42fb989a25bc49d8c41059e2812091c019024619ea0c9c0a1018200e44ea850f16820b0c3b78a470cf50586050850f01822d041df82c105860e4c3b7879b16ee405c01c89d5012625644b689b105de0c6407380f500d6109c2a681610032390c0c989af0efe1b320b0c0c1202e2d04161806b1206232c160876f0542023c04987871fd619f40918e430872064c83189af12861b3416986d51cde1ccc3a041238a4e0fbc48c40a181822d041df82c105860e4c5bb90170ede00e44ea82a10126221c47d88c3131e25a44cb895505de028400c80a91c86264409185e70bc6279418c8c3b0a91048e46188870cfe0584703812282c31b5436b86cd1329028601c8b41077e255480b896905de2ddc4cb88c311f60b0416183930ede0a8404780930cf63fac213867d143e0c6407a81610a1a1dac2938eef0a9a075421c85e303ae10f483187e3127e1f3c16980a082c32d04161876f0cf6405c0478093007224641f7843920c62db40b040c18182181c30483f3018219ba162c2e91bfd05263b780a6818700cc5ba40c1818614ac0608ed7018628ac0a480390182275417d82c50bb234ec1df803913fe26b458b80e7006e0c4415089c306d20ba47868a17061624bc67a832f16ea251c27884d31b910bee06180c10a5625c2162ca9d138600e42ec80c30a5627fc4b889ad0bb2352c58b8a61054225741ca82ef14e603cc07a8277806e0da46858d3503861eec66941498072264c060c03913aa03040618277084e176469d814884ef1dbc30486070ce2307435641498ede2bb42958607007226644b4836f0ef21b5436681491ca60afc44184388183030c01c89d50a56176406087b317ca0b0c769806b0daa109c69d899911c225a2060c0c1018600e44ea852b0bb209dc4ba9005084e01ac7c281fb203909de3b7803913aa176413b867d0d1a19c46528d4484ef00e44ea80c30ede14ac2ec8d3b084e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d1c1ea8835040218543da8b091f2d0966287895d1c32360c530850f031e0e744f2816b0db631d20b5cd8314c21d0439f8e2b149503c606080a10072275400e807b08420bcc4d6814909822984393890b12ba0b9c3178f9502d609644a380f1042a260a078cf950c5e298476f80f114962b7440d854b0ab509665f48440842b1a8c7db40f1887a03c476f416b8d662b12078c2d1079a12da03dc03913aa1cd400e89d9132600e4179858b135a01ec07889b70dae1d041668465042903c615a827680f726dc626825900f6179c078414987e6048e0a283bd0f4616ec676401d81822ddc01c89d5003a048c0a48997136225d44e48ec1113e236c489831106d20ba47ca8cc3158a2abc31c863f0c820c2c4dd827901a6252c39d8cf10fea20e407b8afd005234442a8414982d6048c00e80c116ee00e44ea8149132a226c46b890f135e25cc56a850f1f2a285c13c89491a6a0dc40ec839719a634fc644879084f31dbc0fe4149807205ac091801d01821dbc0508f6d13aa1dbc0a484c10f4638fc1c981fd063e0bcc13c8c4d06aa0b4c69a8c8107aa0fec530896d06f2069c19183150db61c9c50343559276250c6c6887706a50c7e4b48d35127d07f61088c6082d700e4091801d01821dbc05081fd1eda05aa179c037006629fa125c0f7005107f601c801d01822ddc3b784c10f460e4c0fe824b063d0a167148a61189a18e457c84430e3e2b1414282f28497275462684c104960d5444d88d713722b5471481df05d2285c6858f2111e90d56260850f14c235dc1a9cc4d05d20da450b8b2911ea314c18580ad059a18fc32089e68497092c4d7431f910e230c4c7899513222be41748e2506d2338c28d8b2906161fac67b41fd93aa31344b48ebd12da21fc45d897312de3bdc3648c411c5209645668401050a017c2f3883d085e34ea0b5c16b1159048e00e80c116ee00e44ea858b0246265c46d889f12ea2724756896105de2b1431f8641063238a407987bd100233fc59441d58f7228040798028824700743f081fd02460d4c18f81d51e4d0c7e09181fd063e0d4e060835883fb00743f080a1003a03043b78f77189625444b680391d7a0d4c4ea812306b20c5c714817511e622ec43f81d51a1624ec0ff81fd06aa322466943598ede28621aac175117621fc7ca81d508d224ea1a9c03912aa00744b482ef1b16048c18fc645062e0b161b48ad504ff34d413f834a824700740608b770072048c4cb89751392258416289ba824700740608b7702450b1628782c385de319a12ccaf9050a19fc36b8c250e3e31342878e2904b228143938c8913c9096636b8e1d0fe21d02125c96d058a26aa121c973072a257a103c03700662c4a0d1cf8712b505ae00880150026312c289850f001e217a091c03903461dbc05080c10b161e8c1c983c302ea048c0b5833d0a0e1f8412581fb0ce619ec46a845d1e86415c7be83b112e505ae3b7869d0cb62dc433b412393aa068c161803f0246088469a816a82473174626812312e63f844dc89850a1e23d42158c41059a0d4a091c7e1196a31346858c5d1466048c10388f506d22b54166834b061634fc12c80d319a604d439288011c3a340a0d1c7e11466230c4c78969132a362c4aa89910f8a389418c8af906d2146c0798c7f06150076060829f01822ddc3b780a1007214fc1c983bd003a029c71f84c103aa0cf412181a312c22cec499424380a216146f285bd0369068e13c858513aa0cf41218c4d0346226c46b89af12be252481d8e290c5e2e645e381ff06a909e6345868d1279068e626805104f201ec39382cd0e821d1c1ea83fb0db61b740d18de500422814403831f09f206b4492431f961e06ba13ccc4d00a209e462e831f05a6357c64083d507f60de40d181a71bca27940108925140a1b6c63e431f989a24e449e88771c5218bc17389e51a16281420187d084f3223c465895912863fcc287862f05ce2b740fe89e50eca03cc6cb4243910e23ec461898f132a25542bb897b127e372471282e70c5e31f43938be90db6281a0eac6971f6d007601c80a101822ddc29f8393077a00740ea843d13aa090c13c891311b6227c4d889c912c226ec4a58425098238a4343871f0ba22e640ff8dbc84f314fc1de801d04860d641c98279119e256c4d58893128a3f947128be91b922e6431783c484f30d640608b770a7e0ef400e82431eb200e4050839303aa143c19e850713aa2a7c14b8279031e35dc18f8f9505ce3d844a48791062e0de41e2c1ff1a7d0d660608b770a7e0ef400e8243007202841c981d513aa0d6476083c4884b0ef476e8c0c878b26ec4e48e9d1eb6191a1acc0c116ee14fc1de801d0486141c01c89d501420e4c0ea8509052e0d6428988cf12b626e444989451fca1304714862f0e4e2fa41aa831686b3141c19e83bd072609e4260831f1ec2257c4a48e290c5e0de4173886517ae3f2218fc76f0f361b5c22183f706b20c7c16543598c7214a417f81470f0616ac1b1847904a61b1218fc4350ede00e4083843105fa19ec0e781d106b20c7c27243598b52121c71d8362863f139c233846b15063b1449c8b3b123d09e61de8edd002200547a98c9c84871dbc050869d059507564568995132e25544c88af91f022e640fd8e60803b00e429f83bd072603045bb80a10a9200744dd898701c7101c3a7401d8586) (ReplayFast.packedGroup 6 0x1e9c01c82130bfe2d0433583930c260bcc12089510fc20dd2120c0390016184c03d87a70f52084c2ff8b41072619ac17987e1062a002c2ff8b410cd60e4c3b786130a1e15741208317143e03d40fd83751aee31340358e4312221df43398427087219f42a6869d1bf209cc49d431580723aba179c76f12c6212c4cc891711be25dc28782ef0f8a30c43c08e2903f603d40358673084e10e42a6869d129a09cc64484c71b91084e00585ff0a56084c82642c59042096a142c1f109790a063b883b90f3d09f66fc8b810e7d09de2ae899280f72acc03d42418aa2348418e407b80f609b44e2800b0bfe2d5203dc00b0f4e271403d800b0f4e1ea400585ff00722664425824112ee1dbc4e789cb11be1e8c1c981fd0ea20a144de41fd8ede002c2ff87a3072625dc0fe8d35129909062878977139e258c12082ef072a19141628c3080f701ec00585ff053d09ce16981ff1a8e0f5203dc00b0f4e1dbc2ff87a30726258c568800b0f4e1dbc2ff87a3007226644b1884b072619f4714850f1396237c451891705ce2e643178d0b0eca01ec0fd81c50c7e2db403f867b1312109c2ad426d8b62002a12fcc6712dd09064bb82ef00f508fe3b8860910a9050e0538bf7097e2332091c7130eb10306338820b0d5d02863498670803b256416783188017048c00e80a10182002c0a181ef0f361ecc76b84950da63d7c60785610ce507be24a87671ebe1b4c136801704e5050e06080a1003a050c3b8800b02461e8c3358ecf07823ce20a1c00b02463b5c0058123003a0284060876f16821e6c1c9866b0f66050c33981fb03dd07de177837483df1f8461883171d69050e34c869b0e9610e4366806b01f3073c10d400b803a002c0608123092a07bc29787711a6e1e6a005c00b0182028418a80a78ee22d041e080a68017048c00e80a1018203e40fb800b024e3e6c4ae803913aa048c00e8a2b040e0e4c4b88a7301420f0c0ba89c314c2162c0a1820104bd002e091801d014208fc3828f9b00162f0a11fc01d0ede07dc28780c101f2028409183c3032224743358393145600e44ea827712b225844a8895b188208fc33884271a76178c477887b116e05d47148a4b11e908fe01c89d503ee00740608a2b024603e41c980a1078619ac48e819104ee25844ad895112b2143c0ba827d0142048c1e1839300d608fc00e812312a228ac796423f832200e434e823f048216147a28ab884fb143c43d88b7084e10e469d85510d3a178c49c838d1abe1fd407b80ab0a6509de3b78ad10ede28ac2c5867d04ee09f41778b65063207ec079867b084e10e469d869d065e2f140ff8bd707aa252c30a874684fb05d42c5827d044b0894035427d8a1e25bc62089750cfa31341798e2914c2109c21c8d3b0aa215ac34e85e301de03cc49d8a4b065e0a040ff87cd1c6109de4b682f50f8a07ec495867b0872116c22e811f019a07720fbc0c1003a03e405081230cd600e44c981f70e0a341c0058f9a83ef1dbc01c895512d20bbc5b281fb0cf607dc33940f9803a0304091803913aa02842c58b410f4607bc09387670ed2125c1f9817501f206dc4c98f9b040e050e530890b12e2257452889b71c52143c620814308022bf20a1c2ef063203cc3e0807f100604d413e40f993aa02240a189930a1e077406680cb01ce03e43f085d51572294418c425986221dc41dc856509da2d32091c01d01820964091876704ee12545a886d28247048c00e80c104ee12542c38a3702c6286a13bc259024602841de859e84b3007412c876904ee2fdc0308a1d109d09de09180c1003a13b4050821307e5096609180c1003a02841098fa28247007409187690d7e195c3ca8bdc8247030400e80a10f36048c10983f3092a195c3bf8e5884271dbc5a083bd0f36029c24a8ff11ebe374a0eac279128501fe3eb8ac90f7a07540798db480f741743b2401d803a01ec03f8ed680f72acc109801d00fe01ec3b880a101823afc12c87a307260f0447e8277170a085c0b19023025240ca13bc97720ba2b1a12cc9770a1e1a4c82e8c528427007403f803902c33abc4cc407f84b201ee00e8eb100fe00e400e80c10b161dbc03d813b0f460e4c1b9821302c21a4c55682ba842725dc4b182ef02c22a945c2413b9566273a03dc03913aa007403d813b0ede03043d1839304262e140fd8b991f7d084e3b780c10f460ef4559850f137a14c42038d75131104ee3b780c10f460e4c01c895502761dbc1128b84827700e422a407f803a01fc39a8f5080ff1cd403dc01d0f6603045aa401d80f6007401c8993138601fc28787a50276084a03dc01d04ee01ec06081270e6a02844d68971062a0c7c345868d13b2260c4a3803913261cd4786892f0676012c2a082e11fad0c7e26080391326143c4b88127063d0c8e1ed8534863f2704469889705d20d4c7c5839709150c563b88f6d07e509de03d825981820a7a10ac28d04e901ee03d801d042a030409384210a1e270c3d28212842b007403d807f8d56270a03dc01d1382007401c89d500f6264c4d68a61040e143c485897112ba1054528807f06a503c616886dd0e8101ee00e807b01e21a2c3468983042a251a0a4c3cf0c3903c600e80c10072275403d8421135a0bcc32280a1029213040788259098225747148d8314c2143c0c782e7173211b40b58d0b0db62814525805f13ca)) (q (ReplayFast.packedGroup 6 0x261c4c28f0517f90db61cb839906d60db20e0c1c10f0916860cf81ee8b3f1c144ef8ada8b3b002c3d385ce8b3725541d08a62889f113c74645998c061662153c4b309760a9a2ccc6050021161e271819d002115965d9830d003e0c3c176837b1bad1176048845c8a931cec1ff8a04896b1b3436984b5093114fe3cd879d165a067c008452b8a9a15442ed8b9a8a4f0ed468f451985a61a0c11443c786c60d740cb83c6895f0ef41dd801088e3149c529443984e235ba1e7c5250a46019417fc41914490b6e008821b1a110aae34a867084ab0904035408b8116267a11dc4b517f219c211bc671046e19ea046c5290a4e0192045c67f1349022628b82c280cb0224046808b002100f63bb8d80805b146403288790d361d543ab82c7005a274c29f852b0d3601943ab82dd00e600b44e982db058e1d5436584d9002204e401e8a230d961b343b482ff1f3e0f3a01ec39304a900b634d80650eae0b743aa803d10f21b2c2578ae3005a01ca032c03d0d36159437f86cb00ca19cc3388fdd07de0aac2c380710a9208ec23884388b0f1a6c2b286ff0d9601943398671055607ec43c896500e620345bc8978855701bc2de8bf880cb159437f86cb007a26d443c869b00ca262c571875905560b1c16e858700de166c0b38ced078e02442cc8657137e076c699459b92f20b8c47a45998cae172c4d489e11335161e2b286ff0d3600f4365806515c61d6416e8577896601ca032c03d10f225942b286ff0d9a1a6c0168577126e012c23882dd101a0a344bc82e300ca1182238ce9b0dfe1b2c0398e87096212bc4d48c3708e2145c52345778dfe1b2c2598073101a1f144bc402d92ca01b4016893701de226432b899b186e2c5a2b7c2e31ff900b6036804b136a226432b899b135230dc0164565807a1eba2a4c7010eb214ae25786ca8a2718c43ac403d8a5618c429587ab007a1a6c3ac86d5145d00f63d5874d05ba00f4039844189661b2a01ec2dd10f225944e9869b00de00f42a481390d9611040fd85130ce22e641c98cec8883144c2204549858e21e429fc53f12c900f6163887912ca274c29f82db00222fdc43c83c700de1a6c46883cf0d962fe42498441007a04f4676452b8a560b7444885419566274a29fcc3312f114ae34d87570a331b5437f8a2e8a272eec5fc44ed886a3072273c9910cfe265a22ac58300961152272c69f182d13460ef8005003e0c240ae8c5e86471cec672832283eb0efc1e081f5002112fe35b858e896f002c25b86cd0d9631140388bf8896f002c383870917f231143694491806600d456f88b689171e2c15a878e890f158c30c44758022180c3cd426d84da11b62e38a5a88d71c1433084698976282a233c3c1002111962e38a0c88bf14bc3ce445d81260f1a22dc9810dae2612216cbc113210fce372877685e7418429842a78e0a34c20d4ca5b0e361c141c48bb681470bcc1364011802210b443040158a2e17bc2c7854d07c6120a008c0110b3d004e0d482a68023004c008801501463c4445240a381462b3c00a801300220e8453185b11039028e2f28787002a004c00889090146117c54a878f10ae22941c983390ee60fca22ac5050d4a11d2220c69b0ce910b60098011002a3c7a212c6950ce90fe628c8d5284b330c44bb82ef12c50916288877b0eee14c4144815d09562b2402f883510a60fe42128305048a09643b24425800e02bc70143f98a2214c41fc82458a6212ac5088245140110862f285db12ca002c4ab441584ae0d2a1e7c67117f21b2a1e2cdc112110f0e4b189d31d4e2a521d8c50f131d0e366ad837780160d52171cce10c420b8a1bac99f134e1b7c4d143739312101c4de43718742255a1aac50f174d0d4e3108a7282df372c0b7835e865f38ec034835e863f3ca44ac431d85fa3aea18ac6eb1bf90bce386889080d30bfc034426d8f0a0e1c44842599bc618fc37b42459b760bac5a786f684831584369423f8f9220f42878b150a9a2dd4003842e842710cc208847083fb01cc52d8ba283df18340058610838312fc2e7410d80160432067c2ed019d05ee34a8660805b15745bf8b2b0c2e0fdc01641438a2226a2093c203102a206439d80810a32178c216854c81671da431b40a78c722c9203dc17b02f20c6201cc99b1eca26fa005c07b001617fc01c80b30126029c0f7879a816701ec01c80b3001617fc5aa8143024e270c0e086d083ef223476941c18e0623743ab40b380f600e41368143001617fc5aa858b01661d4c11f83f2828709b4109403980f6002c3d487a70072029c0a18975139e0704470414380f600e40a189ed03831b545fb414380161e9c3d48093014e02442ff81ef0aca0f0c4e280a70126002c2ff81fd0285029e24a800b0bfe28dc0b186d10b563a7c353403980161ea42ff81c1014e270c00585ff00f607043d381f70482096400585ff048a029c309803913260fcc28782e902ea242c44b836f0eca23841bb8d67070a1ba450287d7100e20446928d0f037e07a40d782211bd1096600585ff0f4e029c4e2424192e2029e5a083bf014d07de00585ff0a5609620e0c00b0f5201ec0fb89c300161e9c109858b01671ac44e2895d01660bbc4b840b392e20dbc1ca837716ca1e041c2834b069a0704059881e83ef01ec00587a90f4e084c2ff8b41072609044ba89cf03ee2582120c07b0016) (ReplayFast.packedGroup 6 0x246c45388e30f0a070436a871b02ce0604172830903ae271c33386970d2a187a0c0c6b106be35941b1839304ea094c1e883d3036e0b3416881a70c12105202cc9d10c721b5c33f891b114e238c22189f5030218e41a1891b114e238c3b280590a3e145465989a880b3110c31c867f0eca0f7c36b89f503be079c6f987c3001220844148835058a21b41bd8cb50356102c1eb8575059a0162162cd55094621ca0c0c1df03ce18e436b834305ca0b9c1768307060606044368d5507fe128c39387c3058a1b120c0c6390dae0d0c0d583d307ae057c1c982cd025206041b283b304a620ac20a86c1099e0202436c6390fb61f5c41087bd07ba21b4439c6c50e4e096a430c7c70fae200c3de83dd0305217e06f8544822b045404981da90bb172c44c838704d22c2a0cbc197002d0ed61ae83b7076a0042076c0ed01d2279a42bc093011e07bc80b4855884e2f42427c9a50e46268a416ca6313a1209634e8a5882df345c0b7446d88da1e1240ec69d14f91c668008abb0eb114a60348a1489d3104c334433f8af2176c5a1810b090d03562ee84e90c2d013e1b483430fc228cc56a830b0922013c490895912c203542bc8c03142e06b41cb8ae51a7e1872027cad503ae0d0c3f0836906160cfc1ca8d9b15ae2de447a810b03f60b1c2948249009e1a7472e409780e21c6404b481b939e33144e5481781921db23f8cc870ce51f9649480d713191f761d28fcc868b176c3bd82890ac6145c2a7815b090e34343b2859302f202d456483451cd11f4e3d48701965a1c023e6c69b042219d23ddc7731bb91ed61db85248f33200c0c1479785e22d3a1bfc5f906fd1c262cc87a08a6f14dc0ca80168a6f3b9c0ca801882ff185c30c84a902fd011620386850ae21d7c32a8aa903ca079c0ef8ca30f962b242548537089a035c022468f85ce31ba2fac5f51c2519e60ee853114223762302c7e118cd15565ac867088c31a3c54141f3839207ca12fc0e70aa904460ef81111b75078e0f185990f4e1c220f1c7a70e12023c04989730c0a097c4ba87a703c624ec3cb896f0dae18e43da8393077e1e6405282bd12a227d40eb89710d3a19e423089228f2f24ec3d387970f6b2f944b847978f3240f44b841e3811e024c4b9860504be10f43d3861303c625c43b786951fd62f920f1c97505a61a344b9887f11e625bc77b86d70c7227d45c981e30e4a2a0c4b884a709f62f94423839307f6281212fc00b12d6145c3d385d50a0a1f8412f869f191d18162e0896912ce002c4b585170f4e25cc43f88f3117625c43b7879712a2117c3f087b512ea04045bb8605014a319c5c2896e8f6b159c28b8527106218bc64c8cb50c8201fc1bc82d116691e5e779859916a91b963b886e48f27171c448882508c909f6644827c8f2308443b9814b0671135626a82a90f711e060f888908efb1a1460345d58ee217523adc7410e8a1a2c27d47539d721f423a7c6ed06f2079c6e189f48e9b0e945c6470d8e560e8c3c6470996aa25c2380c5990f3517ae2f5817d0c311bde34b8a7c848b091457746e785da034c18641118ebe1d8c08846e58f4e0ebe1d787530b321e7a36fc8190405152661d86530ca2077c2a444158d861b1439387251aa10e9e17787bd0e761f8c1d38414888b10fc22285308d9f085c09e876c8d9326cc27c89ce8d5b330453640fb9cea03ea1a9c31106a509960cc82648d5719fc70e46a985ce3752293c5710a4d07b600d81ec8d4f15d454645258282403a0a5ce631ce904f6291814a80cb04f40324137826e01920a0c14100c9037606e806481bf037c0324147828e019205ec0bd00c903260648064817f02fc032414b8a4a0192054c0a900c9006600c814a802f005c0a54107802e041a2ebc9cf129a2a4c4c445299266247c69a89228a4f14446b8448586d22dca23ac5f108e303d458b4431934e176c4d943c180d21db2081d00d13a503160628102875f1d4c1e0847482e3329416540cb801605c438286fd075e032c3848707156a3c5c6158a7d1e7d081e10388c2875f1c14065888c82e31c2436841639b262662065c7090da22ad438286fd08e22a1438489cf1366032c67c89988197237c00589d3114617640a8856d02c6032c4b183af05ce186430b807b1f65032e09f816306ce10e42ec80ca82c7176409f84850a52258c065c2f70a4e058c0b88b170fa22ce407383f71312032c2184529922e237c00589d3114605442944527827e0bdc293801102e62f82294c3a105ce2cdc1d78b9915020f4c68581b9034e334a242cf3504e2067c36984e1118a029472d8dbf12c511c6542813f08e205cc21c4471950a04fc23880690e121c14242806500c205c429485d6890b058c24a85ab02ce051c039848500c919de287855d14cd19be2c08cac8cd71044631410f8ec6043a32bc6130bb6195c7514255916a09520adc15b090d196e44c870d198d195e00589a48c8f172c5064637833e3faa310c1ab0c35108621089588c3f26d44a78c7b131518461b18d6504e9183e44c871b197d18364d589af0dae26c2304c47d1c69181e5f28b55033e07bc22f8c2109c62bca301c6ff0d9917fe28b89568bcf145c4d4400d92722554490800d12a517566f681010ea6119a2e7c39b12d516d606580648b531e740cf879a81ff0ba44bc403b81fe00ea0a1c1431335169e0738b428b4b))) (q (q (ReplayFast.packedGroup 6 0x14c040431380a61f1a170c0530fb5017e029805e857b014c3eb422d80a62812113c0531591081e8098c9b128905c636984e1096904e66c98968806f1a740b84035907a10ba019cbed132d00c624888d3040e00cc09e8217045a238c01a8031006e159c2b488bf115e220c46d813911661a3458d41398d3a012c19d82e0806f00cc2868d76806704e4457822d11c6089c00588c70a2e234c3b98207006600dc2bf85510ace22fc73982bd1166084419d869d03ea052c1984139845a238c00588c70a2e04e2116c22d044f232c2b18226845b08b410380330b5a2204463422d845a22cc4698773040e155c2b388bf057a1a54739841916da23c409e42bd919e1a1c6c2422d845a22fc10380370ace2f4411388c70b5a232a116c81d11a5089e01980370aa62d0c2f284ad11c5083e2098e7483e319940f88898827315a46bb409f8d321d7415e8be4813b014c58b80f30cee1e3c24583130f7d026e1388269028204e424680728133023c04883b5078d01e6369823b0d9901de33383e9147101d62ec835880af1dbc3e9405380a6089c475890b041e1134481809b045a246c48b876f0b3238ba02ac3931731014e28488f70ace027404c807900ee01d402b8053013e01543378fc70d0a242c553844a8cdf027411388eb18c2242a31bc7a708d205ea284c22711d6242c34e809d0ce5026e04d88ef0742313204ec09d189902ee0328072813b01e403b807500ae014c02a809d12361dbc455409d81360e84477409b813a01e403b807500ae026c02980550a123e4c1ea8369072623cc17b863701761dcc45540bb844e23ac04c809b06620ce419d80ba8c6f089c475807900ee01d402b805300aa0844455412b866204ac19c45098aba23ec284822d0b82245a284c903089b158c68640bb81ce02ea113c07500ee015403c805300ae089c45544258bbe210214dc3e90a5108b61be8f92844f015402b807500ee01e40298509044e23dc348822d03ae336a113c22d03ae027404c829b044e07ec212429b845a075c14d86c112250a6e2138695045a0a6c3b3876f123611346c988fb0cde39f458c8eb2889b17bc2f288ff12061414368829302450a6e11681d7013a026431b8226845b015403c805700ee014c03a829b1f9208b448b8efb089a241a31bc1fb1709113602a807900ae01dc029807505363f241168917089a244c65b86d5045a27b448b444d813a027c34686c4845b015403c805700ee014c03a829b1f92027404c809f0d0619f43cc89131afe1a5447b822d03f618dc2258da9084e0fdc33486d50e861c8c226867a8c6f1a0c33e8d7f0d2a18da341c68312261e6602a807900ae01dc02980751a2614262848fc68d071a343418d7e8d8b1b643a44683813a027c34686c103ae2e7c331444d8ede246a14dc6c51226015402b807500ee01e4029829b0d063f1a14dc6c512260a6c226809d013e198c36a868d0e911b1614d8509197a241a284c2210c8a1a1c284429b844222c436281f905361b32362c22111621b1448987138dfa1b32362c1d70d831a3466d46838d0619146bf46bf851e2242226c44d0cfa35fa31bc56711ed113633e86930d2a23dc2b38913013a026404f8cdb089a075c1fb8b9f0cd1043652e89788197032c0868a748c3f1c4c2df44cf804a1f1c3eb84cf10061ef43b2851d02690ebe3b883ae8c1309e44d044cf850e395426745e7a01218da267c6491b3112b600588c6888315b433c412b867604aa142ccf90b720a121ffcdef0021043e182810e87bf13c42ee8616821b1a54086405980b215021d9c1fb16d90d4e8308b0906a310bc41b840a856f17847c741fd8c7a33620c0c4f102871c94355405980b225e43d889b51e1e03fc0a1899b15aa075c0c089f9137e07f42db89b506d20c2c74d8c37135210f44538517165633d43b2825787ce163a0fec98b0f6226d402c8f0f01fe050c4cd89d10b6e30dc59c4181939a01644da87b11e1e03fc0a1899b12f227440c089bf0c721d942db85e68303273448d88a711c616dc4d489c70d2e199c33183f708321b5452d898b02a21a2c27c8edf0e7e0b341688725142e18242568a4a828725e41b489d1155e24dc56a830b01a6050c4df89c712f20da418580d303ae285c296869708d6198c4e686d504920604320838d18a5060645388e303fa0602124c2cd054a0e5c3938257056d07f639d8ce51aa50606110891b11c620544f2820309e21c941a9874512ca0b1c19d82110491050e4bc8cc115aa15b44e8891b114e238c33f874f03be00ac7208bcc80b31ec402c89cd0d7e07040a1899b136a15b40c089d10a660d4406981fc86a3070406c899a83fb1afc0e08143137e19fc4cd89b50ada14c44d483431236229c4718c410a661d3c08888608383385c323418180b227343d887051492110471d4059936a1ec41a189d11236229c4718059137e0d4430789a91336050c2b68a110a6603642988181060a0de464c87650c8221843e084a30f310606307899b136a15b41a881430a620fdc29980d9142226a448d88a711c6070433e868b138e262c333846302f607f40eb86d500c2059c18482e503010706307899b136a15b41a881430a620fdc29980d9142226a41a1891b114e238c0e08e3b00c2127c1d988610c8236e21d9c2d10dba284c4e3817b13150b161728a2683830d4430789a9136a) (ReplayFast.packedGroup 6 0x1b1430d480f8daa1c143bb896280f301e4074c5810afa24844ac8421166101e607482210c8a1abc4ae800b0ede235407c80788a5727bc4b1429d8ede232a074c00b12ae155c2ff829d087a16042be892112b210845a1852b01d2203c3d281c118722542407c95910f6258c3bb858f0de60f9c1a2429d801608844ab829d124215fc4ac8b2b12ba109c03580f90c061b3455a8962853b155c08485890f520a742ec8b5512b90a763d4800b0bfe25742a6876f17ca015c5aa8427033e117c14e47ef81f21b323f4c6930bcd10367ba85fc800f2ddc5f287cd09c60efa000c007000210323dbc7770ef60e1414484ab10d901ee1cf807b07a51c6638c87128f0306bc1eb448785ce0c2c6858add18060af405587ee87e7176c243438389ee387a0d2c77915a60e141c1872f0e5a1c8c1f981a48e2b1e0426445d388f6163a25dc72d138105be0b785450976174c0b38a228e233f746b441b18f6e2202092c1b101fa049237dc5ef14ce168c2c98a6b0265120e2418182881b1bec20646e983561f6a2acc5591a7623e451646df815a055409946a59c12254a32bc873026505060a0835e8813102457e45a38bea122c256453d8a7a06ba2a1c7e9089a2dea29ec3311015139627d805f109103e615f80f889b70ee44684473803610dc3b78e7a8873023c1de8fb087d70fac330440b8e223dea16ec4f508c10a5e40784ac84a3195c4d8424f82ca14da0cbc0d301b2133a0c6c6830dbd03862ab89db13aa2c642b1818d1356106412780e11175065629e88ba81c3038452d8d4f135906362b18195136206344f78f22831b065c2b1818d03ca0c24128836912d909462b1818d0c8a27540ca89b104420a5c0dac80d1131065e2b181951362063411089d503ca39b444789db087a15743b087630ca6195437486eb1e4609442db83dd133a065c61b858e832f27542b18195136206341108645052e079473687610ca61ba479188750b6e0b9c4ac877110b906562ae89db087a158c447818d032a0f642ab89d5032e0ea44d58523081e151406681b484a31d8417582ed0caa002460c41b583ca1a1c3ff876105d60bb46f986550a1212ac417840a832f065c4ea419593aa06540cbc197156a3c8a0cbc5cb0e2906560c68563163227544ed8557032a0b943b08875075226ac34381e5049e172c0a7813d1756217a0a7c5c9113216dc71d814f063906560c6856313b627540ca89af032e3c8c77d83a91355065e2db899d0a2e0ea463389aa832b158c4ea8195113216dc4ce880d0d9a25b41478a8f15d226d20cac18d0ac627544ed85571e46065409e819709ca26aa0cbc1e506fa0c220cac3a91356079418488c906ce25b421c8bad1af2059c2d18196831b158c4a1856313aa2c640c6833b12b2234c12785b7133a145c4ed81f113560b9c3b2806d0c7226bc437880d0d9a25b4167828f161906362ab89db13aa2c640ca804b0ac6136c066854311a611cc09281b50322063416e8251051a0a641b08875192e25b216ec07105b911ce58c89db0096155c4ea819509b6150c4698071019a158c46b825105bb11cc34e89ac84a31a9416e825091af158c4ea81d7051a0a645598f230b6e14dc18682e506c621d2469c9d51132093e5598f22832b03840b68bea831b06340ca8124849b0934149824e813f1a6404f8e56919f3f4c38448cd8e5212b2336c8b10cd9232e5aa85e717c9231e049808f03dd23160d88ac3023d230e6b98662917f31cc72b48519076124241ac20b18c1175e2eb89348df7017c41a42e185c2214437d46a391321e0c7bf41f18d46172c52d81f0917b104c034431f92562564077831e9177151444c8d01027922de40984ac916b1dcc09e82170ce522ce3b38b710279048e0368123052612f2233c42701410efe1df8466915f2cac4d948ad889a361a04bc697012d22964a78e451275199634f8664914304f4726489d834e1f6a446c6f701c915a62b4892e847b040c77141218242047c11e833c910b154c24848738cde200a267c509044d02762268226806300c404e40538062014c267486d80a6308a220c03100a61102430c03100a62182022c03100a60112076c03100a603b20bfc03100a605fa33cc053006219e21d3c03100a60e9a20ac053006210522a4c0530062152226ac05300621352122c03100a60912191c03106450db6018836c862b014c18a44d180a613422b2c05300621592399c05300621cca11fc03100a608fa42cc03100a6375a093c03100a6049a28dc0310a3501fe018805300fd0bee01882fa8bf700c402985fa84e7014c01882728877014c018843a82d700c40b540c380a6030a41bc03118c920ae0188c569053014c65047e380a63ea23edc03100a6292a3ecc05300623b0a08cc0310231069601881a4865b00c4029832c8faf014c0188858825b00c4029812c8f9300c46f147c78062014c61747c380a600c459047c18062014c54447bf806231aa015c03100a600aa3dec0530062371a3dcc0531b6d1e660188ce48e8700c4651473b806230ea356c05300621ab2368c03100a6334a1fec03100a60ff2362c0311a7d1b0602980311a291a0e01887c2801300c4004466f80621f022d6c0310e75154e01887bc8a1300c450044ad8062014c4f244918062014c3f1444d80a600c43dc444b8062014c3e443318062014c3ec40818062)) (q (ReplayFast.packedGroup 6 0x1d9c0bb85d912821a341698a7715f625ac4d1888911a2028c09e86270c5626346c98b17084e039c33d81fb01f22c6c11483330082075c1a081e5023e267c2cf80be8467176453b896b1c9a08ca11ac9a502ee17644458a7715f61e3c532896b13460dc417b88d113421dcc3b6813d131a1d4c5de832c84672a544ab422385de0dbc5bc8c33069607ec1a341cd85ee0ed40d0c24f06c905de2ec839302ee06841dd81a4839306bc1e941bb94ee25aa0dcc26d034b014c4b540bb9d9a1b3204dc26f04d2026c0088489179602ea0d0c59914e226a20bbc78f1351050e1cf84ac826f2d044448be504de04d62cc87b2824f2c441788316823b25043f2833b180a2682029c34314ba269c09a85cf072a26a44ab86e5023a0d0c09a83970732014c093814280a704741a181350b9e26a41ca8957026e1dc41c98bb100a504de34681371281050e1e682d10285014e029899d026a0e544ab83430b9e26a41cb839905d20da4185811d11160f5c0ac860912822fa436280e10c2d014e4ce8135072e0e64174836906162b5408e888b133e23040ef81e7028605641e686c50e920c5437586490fce1d9436b825d0162014a0a1c99d111603846a58848826b0da41e982e90616056408e8d3507a2342c56a888b06962ca40dd8177015a0a8c40f81351002200c4088313066207a42758142823b26941a1811c83372b144c6416d8e8e1d0414384a9045904de39a86090115049e2ec896b06d2267461b8cc30bc604744d2812707260e548108956824f0ba41b4830b15aa389468583d119c60b3409380ad1651049e1988803089a1fac174888b01b604d436881bb069104764b58a5d134e04742ec812712d60ba41b4830b1352173c2fc83d107a62ca40ac87bf015a33ea093cb77134104764b58a5d134e0ba41b4830b15aa222c0938a77133a26a43d58793023a268c4ab83f916f2366c56b87c5037203cc0ac88710cde202a093c96b024e29744d38a77023a26a2093c61306d2255c1ca82ef111603846618ad506162de41e88cf50372088c090c2a5024d04763d2811d17ca268208ec11b077e13741c987a50baa2674070896b11160ba41b48e2515aa342c1e882c7081a1d7436a870f0dfe19f44cf89a30a36301c830822682371dc408d85fd077d03d607a83190197062458b40bd85fa3be203ccab31331013e34a876f007a3184338903d1c7e082c219819b032202f405f804f009601e205ec76f18c21a54338903d1c7e066c0c8803d009e012c3b7843304161a543b680bd00f30474090823308a2199a027c3bd0ede19c421385e7001601e45bb8e2f01960da402740cb987e04e2027c7e1009e3b5203cc3bd07263c043f0837d14ba3b5201ec69514ea106436a8667079e072417f80790e0a2a1409b80cb072600f43b78529096e08da065c13702da1a5453a8079150a1c1c38283cf0daa032c0d041378d2a29d403c86fd026d06860b3803d05c633b41e040cb8d2a29d403c86fd079e032c0e482ff0ede08ec81e81370782307a0b6c1c9079e1dcc0a5876c80f3106434a846314ea01e438e413783921a5420c8667086612e411a8674818b07341fa40798d2a0f3c60b85810aae39f453a86d5087a1c3c44a806100f21da43b78773018a04dc61b816706be06943bb8246826f1a5414281c8818b1a5453a870f00f21dbc44a86d5072600f203cc69514ea072444a83cf182e106438782ff0b0239f423186670eda32ac05082e5029638fc2198457018a04dc0348cf902da075c5c281fb04621d740d083930f5e0c5c03c41a18342182c03c831b1e92290412c41cd9fba12720e4c695079e305c2c085571cfa10643338a750daa10f4295870f112a1bf42ff81cb03920734441880f00c23732407cb8b1e1e3adc0d245ff8d2a358225cc3cf1cfa106434a8a7504260fd426c84b88a571a5420c84630cce29d40f98c931162006c38e8695019619d421a84b4879f106423186950cce1d9c1e781f316d906964bc897712e6248c4b6887f034900f62dc803c81d3037c462407981d201e225fc0811cf10d4e0c08353088510862c7847b097d01e6005807912be155c21085ff0a56203c3b2895d00ae1f82407c00b0bfe1ea431c895b12ba1a4c3b78671084e38842a6452b80f2257c4b0852b101d217664487270959203e55589628a571704210c07912be108400585ff12b225744a9852b12b618e455e876512c6203c59c8960901f1e943f0857d9c2e21f2295c76f0016255c59584270a5602844b0452b9672254a25fc777097e0d1203cc079127214ac2bf858112b215564a9800b12ae2cac4ae84270ede19c434d8b6312c114ae4ae852b12b201e449c800b12ae1dbc2be869d0aa915f62c4852b80f215f449c895d0ede14ac3138b41101e1a5c33888b316e21c443b684b706ae1b4a407c52b0f4e258c03c893910ba25844ad8b07101e2542295c07912720a7434b852a90bb1a6c3d4829c901f015c4f789608a57256c3b7880f00ae1c044b087a70a55203e4a8876f001629744b187a71c5e0c045f28599058205c23f7c8bd058901e6110807912b61fbc37e86cd01f225743b78b848fdf01e44ad880f00f2256c42e87ef0afe24844ae895312c20884005876f0d961b346fd80f903ae19ec334841b17f11fbe4ac82210016255c595895d084e1dbc3f7867a90bb203c6a7895c9093) (q (ReplayFast.packedGroup 6 0x1b2c5718e7e800326840008787008230dc06283a10746267470a8053162e19dc24881dd0fee034c06b80f680a70004029896b018a0dc44c680971c99052627e8616818b01044ce8a69000102c63af8e00812f05c409e408b8af206b46af818b06da1872000c9a900822674445805312d62acc4d389a1034a255c17380010c8a066c4d2808b012e263405880c50ec902c6029896b0c7202c2062c041133a014c4b581a512ae0b9c0cd89a5111619140458097131a1dbc0db81c31346191404589a50ebe19441fb8041133a37cc4a0850d11160b9c04b898d00a625ac3b680690b9203144be85751dbe13e420281490302187403d86e8818b1a7406241c380a606d44b541b78dae02c60da89a2812f32d43a780b10222025c3a1831483370a140cd8639134502c665a867f0e9e044404b875f0a2a2164328409782221102000c9a913421dbc55989a700a6267c17f89a50162025c0db899f0e3622644cf8a5b02a21c144d18041133a014c4b582ff134a06944ab82e70ede26341118b3700f6075c0e1800105a2342c5f48edf0726250442b897d03521a5c5f7806883870b9c18580d3008226742b689a500ba13dc30b85d9038628645cc41c3808226742b6888b03860a942f183fc844701044ce898d0ada267c0d289570ede0de400084f7029218744be83cb07662e62000c98d034a255c020899d1116089c15e832110220f6400083130a1100062b6800501a61b9c28a853503d231f40004097816226844cf89a91566269c1118097093e08d41bc832c846b06944ab82e7166e075c331832d0d2e2fa44a0409780822674029896b05fe26940d28097053638ec3c282350b3a00f409e897d142a05243f742358c96059c1dd8363063201a2111c9a900a62acc4d389a1133e02c417f89a50ede06de11a822316ad02c64d0899f1352014c4b58ab3134e0bfc4d281a512ae0b9c3b7888b0daa02c404b89a30dba1b6c19681b7046a14340b88765131a18fc65a84ce865b0104029896b034a025c4d1829b0642215c18cc76f063239ea190c1a512ae0b9c020805312d6222c294850d027a03843cb898d07f218bc65a807e86331dbc23983f107d2004450a82c5077a0d9c6f887a286270d543cb429b834a010442b876f1cf609d4038806d070e0a343c286690b3a14ec14d40978ede1b2c6f786cd04e239ec26f8bf903b6025c5f140b18daa014c4b5899f05fe26943b781a50162268c3658def0d9a09c405483ef1cf50bfe3b78b770fd20962058c99f0daa02c40d2895705ce01044ce805312d61d943598313131a0bfc294817101510c4e2b68a1085ff01044ce803d082625f43308e710d2e2502058c1a512ae0b9c029896b0a1a02c428a8529131a41a4274410187721dc4080419b83360bc63d2857c858f1b341348898850b1bfc5748e3b071212cc454426785da154a125c3370a4905262ba84f902923b7a11ac08312d505c611a89a713da05c44d18235134e1d9c36a83750db226944d08693118508d63b58053029e25aa111c041133a00f44be8c7d106a25020a7c5cb029d05c60b889a0802f059400b41718036088c3b7823516822f940b881cf04ce01ac3398d090496390c3658c0f0efe1c8211ac393046a092c51b86cb12d61b5432d88e1134d092e2598bf8846b088c0d2822512ad088e020899d13522fd44d4822312ae23444b5804115422672111c22300360cdc07380411e1214346a1854e8447010407041bb833210e20d2c1bb044601043b788c7034a08d4029896b05ee0ce42c3867a846b08d419082111282085c0fd81a50082267411188c700a625ac336824b131a09644d2868d05a608a40f2899f0352333a12cc7a517c9092e09e8a14846b0694111876f0bb2014c4b582f70666039c58b86cf131906961dc81a484470a7c0d2420b8ae206e665a80d91c450616203804516d5010655989a7030a267c2e28040830b082c111855d0a1e222c3a7811d9b7619e2020c22300a625ac55989a71c76010423687a713522ff44d187050b8e02ea05fc80d1121010605f82230e6a04743d68393008208d2065c1850195047610580bf072614b43d389a906e2173c17b811d0b8e22443bf86330c5a1f440ee8dcb07ee03343f28537164605ec4d0411d817e1e9c4d483a507460e8410582230aba143c445899f023a1d3c375824f045a1fd42568b0f1422092a08ec0bf0f4e26a42e783a507460dc410582230726157428787351116267c045874f04fa04742568e27079208b47158748817f2acc4d381b9017e2242127c53101b2193c2b2411d841614b46e281e5023a07720dccab3134e082c1c9850f0082224412781b90f0a11944cf879f0522268c3b4877106ba1812127c39304461cd44d483710b9e0bdc1ae8bdd08da094c4d1884f146a267a123c7a9075d08de77f8534846b2d044d0423385a632bc0f28b6908c1042e56e82e707a60c2c03d810b015606bc2a488068447269455989a719a2069205fc387034902e605c80bf0759082e4c685c103772acc4d341779566368a05fc0df0681010655989a7017e26a402085d919a206ea08fc3950445010602089a9017f05dc4d0862317c901064d08235134e26940bb85d904661d9c3b58041023e02fc4c6411f8ece04f4291820b0ce619ec6848e46817f364c58b842701ce19c433d8b4703f638dc4ab40418ed6) (ReplayFast.packedGroup 6 0x209fc13f000105160a28000847316dc000421d8b760002109c601000108362d98000841316c400041f78b5e00020fac495000107ae24b800083b7123c000408d811a00020e7c5210001031e3b080c68047008c43041cb948a1f8a001c00309a1044e4eb811282db1bf438c4025804a05b20e1cc250a91009e01385648377275c7ef41b78ee61b3a0c9c6a10325069628885d28127024c23941978046065a0d0c3db06a1067e348857a81db21ac076419d804e21620c8c0271055013e0a7804e82df1d9c33941658d2a19aa0abc7731561053e34e81f482971a54109414185fa053a016c00b005904961f4844e820b012c2c181250422012c082409b80961a7404d410582961a7419a809b041a0f1206ec5ab000102ee3d282810235026e108814b104a09342148b9480833854245844c801702ec06e809b0082002c0828000823f33bc2c94105935a225c4e289b701c2145c2ed87770ef61bd43798381044e0d142c98cef0f9102ee05d86cb020a11e406e809b0016000408f84310c51041605d81051bde055c365876f01ba002c2768699183a07ac21984af17f22ffc0a0411f817604140ab832d1bde1b2c3b781150d363624035821b1cd629ea08ac7110ce1041605d86cb0d9a1dbc06e8041001604142b0807117f219c434d8ab31dd1041605d86cb1106362403540bb8136002c3818105022a1dbc05d874b047609043394105820a045636a89ed01ba2712082c00b0ede026c42b81050ce2109c36a80dd00021ddc45741058ede1a6c3a587170f3614fc3ce819f09c228dc16d40dd8dfe2ba41428173071502ee3b786068137091c3d480bb01360c4c5f287a90e1227144ae811f12e102ee3d487928137026c02b8a990016000404d80570a2e3fe42578041136e091c4ae89c5112e1b5437a86f302ae1b2c2498489015201cc0a8822705ce1f243b2409b801600043d482470a5e01b428b897112ba0bbc02089b7138a225c1b7809b0b3200440ba819101761de41c286f50de61d94063c63b0c7a01fa05dc5690c6a3cba04dc7a9048e14bc0fb806d80162d540cf8599014a0b0403586d307de12d2020c0410f521bf43658713001639fc28081db00da3e6400883bd1d1d01b602087a90dfa1c4c73f85010d96002c28183e1093211e43d087090bb2189413181c30f0e0e34005858f0001010603682850e2609bc37e815701c21b2c23c800b00021cd402083bd0022124c26c8e7f0f2a0f04286813d0b1e10c461e8a430489010603687130dfa055c365809b008234cc33486a1018d010603680410e261bf40ab86cb0136002c4ef81db096201a405d84e10f4603745a087670b6a039c070800b00022d242ed89ac808301b414280e10dfa1b2c23c8645001600043c386b10e6a01041c6858f004210c461e87b70a61010608287690ece1bf4036828500160ea402085890f2a05ba082c6fd00da055c7fc8105075204f42c481c307810416036828500161732036c6fd0d961c4c005806d0d3e198c08a8d3280db1bf43658ae308f21c4c73f87a500da002c314800080db002c00084310bb60aea00bc3b905ee1dc40058017011e068419c8105057e0d741b2881702ca006200bc00b002e039c000829f0bb216640ce401787720bdc3b8800b0672005c1048fb104ca205c0d28018802f1dc417b876d0ee20bdc1dc8339001601b410e81cf002e09941b2406d85ee0ee400583371f620324036827506ba05940db406d87720cdc17b800b00da06de0dd801882cf0ee417b877103420ce411c8bb90cba29ec15f8bdb0396059c10e8a150cd20fb4064416783420bdc1dc8771067208e45dc865d057e09d4038806d036e059c1088f30836f0bdc1dc8771067206dc5a38192837706ec14f42399cd6059a0e6c1990f4506de3b8821d01421a4c14f84e318b635ea0d0c3b905ee002c0db81a106b906de0db83b905ee1dc400581cd053e08e43e988c684731c5c14f86230f6508661f68668839b3ec413a806d0a6d06de1dc82f70016073413581b6839b3a1400b41b7836e166414f41b7853e039c2ec800b000206760708b4882cf0ee417b8771001600040ce829f02ce005c13581cf0b320ce44d98f230b4d059e1dc82f70ee2059c19c81b7175e3ec20dbc2f707721dc40b38339036e08644e241b78ee20bdc1dc81670e2e0a7c0ce80110b32138c26e81b706ba059409a80a1112a08e20dbc29f0b32067400884dd0ee20bdc1dc81670e2e002c13a8bdb00da08e400c80c91429059e1dc82f7001606dc1dc82f70016024c0e68261068e18440b38536868f002c1dc8093039a09840b98390802f0d7400b8364833b0d1c0ce829e868f0ee417b877106720a7c62d8199109905060348140865b1b3404d86ca84730ccc19c821d168e08e43ac87b2826b1e7409a87a286432f9409a8b408633112c42d43138f52233c3e9429b88b6261a14bc00b0001096e0d5889c842b0fec1ea8a6f0bea14f20e5c1cb042908d614b825a84470b9c41b41d98a2e029a0e1c6cb13be12344728072836f3ec429b81a580da0594229419b83b216b20c5c9ad19be264a0c0c47f08f6133a0b8c02503ce077c0f288a502e221e41718a5712f200b44b283691652273450b813119320e9c06a812c82e3271c7328a56818b1c9c7d2409783ca37cc3ff830902ba0c52029c22d0c99010637e86cd0752))))) (q (q (q (ReplayFast.packedGroup 6 0x87c4e140839c9a17040298857022605c44ed82250a8e1dbc14b8517165638cc1588dbb084e0d1450a83c1010601ac17283d90436383c3b2855501e60e7406385ad01aa12b21a2c1ab07e508963b782971656109c035808303f6086c5cc855482e3276c14b89ab12fe145c5a48bcf1a9a36ec213842b135a05c4726895882e3223c07985ad02860892089c053052e176c2e089ad00a617643b78a1900a617042ec829f0ede17647f981fb16820f040358437095d014e0298113137e03fc4bc85c115aa01644da8e9b02e208e218fc58d1651044e2e08053022610f411c8a6317ce0ecc3c482719656145c18f834483d707ac1b04053822610f42e08053039e04f46a183c500b226d41c3827113990f1602985c11a86044c21e81cf0a1a0384533848b06fe2f440c0c491063e20ec21740538b8206044df80590e6a26d408980e10472014c72689c680a7176c5958517114e10f44b282e71c1e0fcc70d81ab098a014c250858e870f2cac28b89bf0c7236ec3b282ed114e0db6378858e8383070444c87830b2609a40948362830308e42e08113087a03845318be706da06020a9cdbb02a6163a1b6c2b50f12145c5e882b114ce124441d8d41063f0f8c2c7418197ce1e241e38e4d1359044e2e08113039e276c1b6831f01fe25e44df818100b10c7e0e789db027a0f1418f427184e2180a1b6c113065f050409e431f982a177c4478875135625b41d98369069a23d41e981310b1a1efc39d8c5282a711fc2d641138b82276c14881130472054c07f8979137e06064da836902e22dba0a9c2910472044c2e089db15222f9c53182e31e0a3a5415a8789076632540a9817106120c340ae8899199a17ac13d809c82a70b941748dd112e1044e14888991ff2226413d82390b82276c08988a7139a26fc4da86390bb6145c63782eb05da2a2c2c7861902a60602089c23911320e1c13d85c117ce298c3c48393065e044c084831f05ee0d7c0948d48863f276c5318be70f120ad47b8831f078e0db42a3872d0bd6325430c84ad02b208b2089c9db14c60e4c5f38789056a0d0c2c485450a2e322415883f70b2612b40948a6b06be1b7c17b8112865f08e42e089db14c60e4c5f38789056a226413d85c90b960334197810906da39344d68983112e12ec64a81a70c310db64ed8a6317ce1e241b68b33078f2a544ac432f9a2e376c197431f8d4a25fa089c9db0042298c5f38789056a044c18f8f7117661a94396817f0ef90db67b8878f0f16122c396830b0ec60b9c17683a50186153a148c5c100b21ec414882391132172c1ba841f0c8d0a462e087b100b20db40e08239113201841b88a6305220bdc55f409b8676026a1e2cbd10bde109c5798ef4877717bc77a41d9937e27340ec8964846b08d451a43b5852e176c4ba8b3912cd0b0e4d5896d12b20b0c4d743b3936a0e6c4b643ad93a20e6c4ba439f9b4e262c21585ed179d02264dd8975139202244b043919d5a25d2045c9c3135a25c44a3808b125d09161b0869d1fba09121c5cef51d92298a1c4c7630b290e064b68ce916b90dd62f78a6314ee2e1c52f897486e317bc6be43278bbe3d5a08ac1150d950c6e31c8c5312f10b7639289c70d561cfc6e489bf0daa28ec4a742a193a2262c2b3868b138e27341a1851705420ac416e872508fa17b421584ef09ad0ac60c4832685430e4c4e689d105420314166839d05621b544b286f705ee39344a7822903ae38f410c824701923ec216ec5170ace229c24884ad089a12fc52782e70f2e32642d680f30636153c2a8820317d20b741bd80d106150b7615d82dd0f71050e1ce814286df3894243436d9c2e1e121b2c2970a2214c2095c12b06bd0d8620783f4827f04fc1ae89f300010d760f586ca86ab1cac46641db83b61b2a1a8c6cb1ff2076e0ed807281bf037c2da43498cee2e3c25641ed83da02321a3c6ef045907d60fa86ca868b145c2b18be709160dfc6a08c8910a107c60f8803d138a00f44e089c30db22a6219bc7731e12349c65484e885bf39341238208824b1a4c3b9887901420b7c0928758851718c43ab423183ee0834039415f82e61a4c65b840b1edd024e14582d9078d01c63d3846d11220a64038815f0ede19a4049841c83e70fdc5ad40b99cea02e20e6c1230eb208c40f9409387da1f7a00cc60f0ede0a5c2e581410f0604f4294809309d212bc4588361039a006219ac785043a38ea11ac2ad04690cb6209866086271a5c7da42c1893e0b0436342fd839e393216dc60f0f621a4c45a8e4c8583094c71d835c857f12a401742bb8dba1b6c113419994ce010200fc0d7196a2c9c00f82270c9e1d0c29a41478332051a0d3c1ab034e0272142c42d132d0a063b78ca50641057e34a863680db1dbc3d38e5f00da2f920adcb2b0a2e056c3108a831b920c546448c4682b72cac5a184f109ee10bc41c85ad045a02ac67781ab02b6057a13ac0f904361b34369801b0e1613840a6411f898a145c217883d0ff6047c07b425b89f215d4353825b0c42069c2268315142509be3b28517052d096e27c861b192a096a135c0f30b59099628b842084c7085c64842618e8212a43a340c78ebe031a126c5db0ab1000e175800282db1a4c0b640078f4a001a00cc58b0031091e2c58b56848b162c24e414d8b1612620a3c58b029900060a38000848316e4000423b8b7a) (ReplayFast.packedGroup 6 0x2401a870500de002c00c897505d20da418481d715b613a420d80b3052e1b2c366814d04a613841ac834a807700d400c85c110ea25b41b48309135a00240eb8adb08361c1427485c100de002c4d88297003221d432286cb013205347848fef027900d603785c1017626b404285c100de006405d89ad052e002401a877101661e945a9870f023622642e586a305320a5427481471eea07bc350803b0a7214ec0ca403b9cea349c05c803b0b6902ce0598986806b01bc2e0801901c22a4405d89ad052e002429687e1006a2d4c1b389830bb60d144ae8c9512e2294424340bb803201bc2e0852d01aa02ec09e80e101821f840908140817702ec06a8009003201bc2e0815b142a0b9407081211e12104c162836901b6259a0adc0bb02b6035201ac89f12ea27244c3839112c20da42ba803506de0c7c64a415b801201bc50a82e50032170429681410dee3c2419b841316a63b44162414181c22a4414b8171072225844ba89c90a2e00d2090ca91052e14b406d8967130a254c28b83950069036e5b1829681ab002403785c1017603544d887a510d21a4c50540d5803217044b688750012191456a81d7013213a4334853b1e1102ee004871b113102664b68369059e09fc17a4019836a0264004806f05e200640f8803d087a0d0c14b89c3128e0b4c34685630bb62d0c1a283f31516185c5988c4f09ee1ff40e540198032260c037801901320bc4059c2970bb62ce44e1401980de0064004409980de170400489ad003302641978018815728ec6ab40199c9a14a42098a3b003102663bf860e80df02640378239138e17041c5409980120a4438783a904720a4403785c10012026438782c701c2176c4e389c1130638545f3872d192a0d1424588ab04f62262054c2eb04cd026603785c11359020e68582d480df1704004803d05221c3c4348d1303ae01bc11c8ad50d2625e44b685df182a1dcc648867118e60732037c0090d261c3c1968d1310d200f42e082db1c7601a444c814106260a4c146866d01322e2422e901080a704bc6f5401b872e363a004c01b136e006c2e0800900a60a5c296806f0d62002c44b89ad01060ba41b4801d1c1e0c2c31e89c31e2602aa041c009003625c2037cea112e20076174826e803717040048053052e006c358801d112626ac4b782e906d2038428b85db0eca2b5418581bf165633d41f286830c850076029801b0b82002400e82970a2e01bc35882970a5a038454880830e9e02a4174836903fa1d9418580ab816602ac71940b38c761f2434187eb1042036c12e40a9852e0304595813d084e285403580b303f6280c28c893a8107002c14b897518722cac4a58427042201aa037c00b052e223c43a896d13620da446089431b761d941088a7d1c1e18ec035869d12fe109c0708d890d021b4c096846e803b014c14b851700360024029876f06021f842e08297003a01bc070800b052e02a405d406f8ede0c040058297027a2cac2138255010601ac5658c2701f209d464f8b4100de14bc0a640a9824202a406a4121942a0a5c0e981d1193e1b4c03784df029903563b2863b1b76383c2a386b1052e14b43e486830fd6208406a836904ba0c2c06dc12d0706364206ac7650c76151c6dd866f1006002c14b8951076a2cac1a2862f087a0f9c0998594817703842a3825112ea25845a48369198623040fe8b7901e6048200ec54712da2564637801d05ea36ec1b488c10c7603cc152818c806b0da403d836f0f2e326406a830b15ba02ac1d3401b8012170402982970a5a056c05d803500363c24286821b01830a5c5958427018102ee0708a91135625bc4dc85db068a145c1748ad506d2314c1fc830b037e33d428487eb163e036a01ac13d02b6014c01a87a501762f941df84e30f76285201ac15b0b8203840048053052e145c10d82971656109c2ed8517034614b459c803506a625cc1748c390eca252482c869d13e1086e43a8c68834725d400789c882b7014c2e0800901c22a4414b852d0fc205c40ad89ab12de068c4dd89b912b60da45a185171a6a2e64124879707f20706079818c82e31dbc3d28be516ee117c2d0415b81c22a4428b87650586319c31d85db168625cc4af8b0301e6348c1b4822280130cbc0044113936e25741738c671381030610b806a810b0a5c2ed821e81070304035403586a62612004c035136e014c01a85c101c2225c041811300120a5c71985170a9a02140ad82f70381056e14b8517087a056c3b2895d01e6095a0adc29705ca0702042c053052e145c750876505ca0b9c042895c806b086c2e080e100a60a5c28b81130a9a109c04180091c6610f41a1876f006a0b5c0ad89b9068a393428b895b1fca18bc079879719321bc42a98597100204ca0adce4d0e9e0a5c1a285171b7619fc719876f05ae10f40b8876518ce18ec82c895f02b601a4317807f1292127c122421b8b82014c089821b010500d642b803484370bc414b80e10a2e15344e182f11376109c42b821b006b1dbc01a82968437272431c876502e30b9450a4009935a038414b85170a9a109c21e82f10ede215c004803582e239340358acb04e900264d58dbb0a9a26c433f888f135e3a4c3068c67161209f41768009006905c650a8b4100d20d8424984ae8107170402982f1022605c40418981167226ea041c5c100a60bc408981710106)) (q (ReplayFast.packedGroup 6 0x4863768261024103160f28dbb040a146205cc4ab15f9020605c80c5002a10f4394872b0102143c10485ef1b2617d40c04081801226444c982090bde145c6dd85f5152a02044aa8819040a207408ec93f1f021462062c0670012265c76080b90aba32243a686b1041202141d1882c813f1f64185406780ce00543098009013e27344df838d0635027e04f84e713b204a40628012813f047404f899512e62e1c1b4878f0bde1ab45ae409f829e10f404f414f93923b04192409f8dae027a094c67f023b3324740409f8e461e2c221873f098e129c27d88451fd20dd441f8c70803f1bac3768573003e1d8c58240998a163a7404f8099137225247c4874f1be6079443284010ec218f40cb830c81331c8c3a082d11812044404c4067802a184c004804900ce27344e886d7137d019e0048613002a0124142843d018a04742ae89b919921b7436d80670cee1c347e384ad089a389c65a80d90fe6211418782eb09f637240f4411d953e143c2ae86d70dda1bac12786770e1a1d347e440c5953e143c2ae89c9137601de371811c80930d0c21e8049138e270c03b89b680930d0c02488a7139a266c4e889bf071a18e42ae867f1db227d413e81e703be031463384010aba0bb4054819d0922032c7144049802610f403b89b9132233242ae867700ce01bc5fe870d09220e4c3e780490a163572024c43d0442026c49687910092035c68d40778cfe04a404f855d0a1e1d0439f8067059a38ac03b41478cfe2be463381bd0131027e04f899482533f8c055c67f0e9e1d341aa81dd01b2034c0e14013913e27244cb89bb1d3a18e41108831158a2584176809b1266157c06b8401004e2ecc05483030056209c009407784fa22b201cc7651e0e28f200ac039002a01dc4e38009071a266c4c58b6b0e0a0fdc04ec0ab15b501961778bd701ea1cca01cc015001200e44cd898b0ae20e3429840318a1e00c200ac077002a03341cd8009017e0b8c38286cb0d9a25c478c8d890ee619ec56d828d0ac10056066809d00ee0e841cd83a5001202e478e83930e521e241aa8a6b1026051c0a7801512de259c75e8afe802b0e4c358820900ca2604204801480cb144417b88d10a4e019436584791b12165c08d86df19b90196358886f10ce0d7c09480651ca2165a0a7cf1d12b6254c61a8afe828f25a44aa89930ee60bdc1048bd11102109c0738de7066505060b587db0dda04862728746823726dc68c8e11012904562fc847081f321bc0ed40d584220252066ca630411027603b809d12ea0eb45378b5d0f1e1ac42fc8085055223d205ccbe70411027605f8076810b0c6439840778c2600240428077139a26144e489731dd626545c3878d0e1a29bc04e80b9111a25241698c8107aa0fec1b5817d1f920cc42018e2b1016067c0d740b994de1c34345878f1136257c1d582ef030e12b4714854b0ab60bea04ece05137101de04e898b010a02e4066800913361a2c2b88979071a271c06a80f11a5203e41888077129e0b4c6e484ef1a6a032c1cb8491149e322c223853080ef277434b8b4b00ed03e64bc88a705c62594177879701ea38a41fc807e81ab00241c6899b0d1615c44bc861319121c9c06a83110dee253c1698d3501960cc4248880b149e322c021820b06d21e02071c5f102f22c5a06ac979114e0b8c2b7896502120bbc3cb8e2916f203d46cd83f904e6070204ec0850172033404e868b0b49027600480850172033439185a51a3a1c8c5fe8d29073621fc04e40bb81760d22066c0091d820eb44e8878f0bf217dc3c68ab70e5e12b405d86f71b2902ee4ba889f12c20bbc7de879707f209aa05cc085001202e480185a50e462ff474a8acd1a3902e60048987132e038c4dd409f885a264431c89f503ce077c04c408b930e265c2b889c9137618e40454085813e184c0048f1d010a229c4e6838d133627444e3898b04161a2c05d80b90542149c0608965019a17c458b8d9302f2109c1ea89dd1f5d03363ed83d507a20de41168807160a06ba060c2e708ea1e5c64c8d0b00fd02e678e89cd13a2262c34580b90177262c21584ef08920fdc16e40b99e3a262c4e389d113360e344e688a70c2602ec05c896481771a2c10582e701ea1e5c1fc80bb1a5203c403f40bb8e4e21742fd8c1b0b590216004809f04123c740428a4306e202ec1cf851117ce17bc5318a5f06fe3fdc44682b51a9a082c2938949092202a45f48fc881770dc44c3882d0e9a149c33b8be70bde0e8c44685a31a9a12444a580a917d202ea04eca6515f62ff40c48723013902e672682df0119027e1a180092006027c05c40bb996a08b2045c08b0eca0a6c57b830719b9027e04f87610c7228cc4c289950416061205cc4d32006224c4dc8981137626446648d290e9a19dc04ec70d041603c404e409f81160a6c07182848117134c32981e703be022c04c89851552265204ccafb17fa1c8c6fc81890469022e15c8996810b265452f899680df26e44df89bb1536256a01dc25902e2053c1df84ff013d00d63b7870080332d2c68940098012006401a8419007a00ec65d8ada807700242e0806f003200d401d81f1007a1064548897105d20da418580cd11761604045403b96a61c3c44c82990cc900d6037803b0132021400480350e0a01bc059c6cd0d961dbc08a8d890d2e01ac45880f909d239d40db40998076) (q (ReplayFast.packedGroup 6 0x844114894a809319f453e850a807f1dcc4cb856d1376227c6208d3b1912352c21380950ce207ec108894b0d5e10f4551822d107210bc69c8a20806733cc3c74027802600543d88059004e2924235869711d225b41538e3a804f005402c89b10012263c00989ab004e1e341d9878d07260e844ac82f717ba0e9433f888f01c22f9c70286770282054407c4027802a26c400480590e561ca44d5898f111e03841d8874d089620f42988407080210bc0948d3a802700fc00a805900261ec40248425004e00ca024c015002626b201fc009002a016400989c313b2039401f8bed138100fe5ae89af13560ec430680f1028d004e00a8013006701641c08eab17da094453b8974803f19fc3a7870d1c2a218c08884ad0da21e6470c4013803e004c288801500b203841a18a110a66298c06c83a50df5004e00a87b10026009e19a823b14b5004e00f801500b2002411d821d00e609ec78a80e100b2004c30680b916fe00bc54f8f950bca101c2008179044e311c6c940218bca1b8c0cc8226802701640708013068602641108027087a012404d8021023224cc5f68930804f134c6128026802701641a180e10a8e01bc28780270092004c6208f950e9e19fc5f6827d12be2e3c3e140278a1e038401f84d31fce022c6208f950ad6179421d401f802a016400489950066263a00cc2e906d2368456a4015802a006437f80c10d99006601389c7004e005400f8cd1003225e200fc027003e271a01bc2ed033a08da00fc027137e00dc00a8879129e007c61c8978804f0054013820901c633441dd40278012009c104899301fe10f42ae85111d421d9452182eb05da17bc1b68bd08243174411341158a22386207fcea11e3a17d44c989c114c60e8c2f7878b112e2b143968789130612446a680a8819b05a44b94027802a00dc1048cd10e6a033407f8a63004e3a5207fc7730422298c1c98b871d2a18e42f78b17158a039c1728338819b00245478968804f0e8c1d28511004e15742f78a67010a1e2a013c639019a1a1c0f28df30dc61b8408886550802065c01340cd8c72144443b8ac50bde0bb433b81530b4503063d586bf08c900de00a87ab006e1bfc0608a4918b22242060c0c1138e030479e80cc8183005401b86b10e6a030417180f5005a26fc636897881eb399c53787e10e9a02141548e0d07a20da44a840c19ff2224201bc037138e00dc00a8cd105c600244c9878f0182399a01bc015006e038e38787ab0d2611a45ad40c192e20eec033c3690d5900de004803700cb266c4df896508b2273201bc01f182a17bc104401f99a2005601b801f002a019403389c701c60822033c065138e01940338009133600dc00a89cd12f227444538311087a03fc56283f906d21904557830b1f3a006c069809b0a1216b44a787cb102a1a3416980471915019e0048065006e007c00a80670182271a033c209138e1a5472682470ee6055c33882cb08661ed2032c037003e0054032806704120eec071c7050d2a1dcc0bd841708221b2c05fcfdd0299019e05f806580ca00dc00f80150aba08242f78bd11082109c34a8b6680cb00244ca899714be082201bc0370182271c1048015087a002403280bb00cd030600f8705002a1a5426487151aad02ee28885ef1b2619dc3a6870d0301019e679882c80cb166c1044037802a10f4309800900ca0b8c01b88a7139a266c4e8838d12ca25e42ae82ef0eca0fe43cb8e291b362de43e280f501e601f42a985ad0a12202440a82bb02b6373c10140379cce00241718067006e2724760896112ea0bbc70680ba80cf26545fe899680cb0024032899b0aba25941c689d1139a229c1a18015087a082423a879705ce20c465a8c9900fa0204014c06708fa17b4014859701e6195a033c39d00ce050a040c2e7196a1e5c23a855d15ba030468580f30db611ec0d28e2b0d8617b41fe82a30e8901f63938c8910ba019e24885ad107603cc69c855080cb0dc410440379fc61c8c394872b12be3dac41882e7022a12445278cb5167638dc139814e803f038c0408009137e274433f899b0aba0e34033801500ca00dc03e827d0dda1bac09081791b92253c00f89c682f313142638d92803f2744453809b003e24da090c9790aba229c17189651c520bbc0638ac4806f019c04089bf01c601944bc800913a2266c2ae88a7002a10f43098179030a05d41cc8e290242253c4e38773006d048633f8b9305a604820c2c67f0aba229c21e8613198205020bcc9790cfe157445382e312ca38a417780f502830504375816a80cb00244cd855d071a1ac400a8c8900ca25e40bc89c682fb03fc5624179903a31b2032c97900ca2592071c081001226fc4e8838d00ce0054071817d12ca271c00489d10cfe266c2ae88a7002a10f430982090ee605e42048185028213042f6827d0052364c36a80e7098a37bc6e48011129e0edc3c8418582ea032c01b8fae82fb002400a8067010227444df80e3071a0d0c00489d10cfe266c2ae88a7002a10f4309820908ea10240bc81410bda09f40148d93062a03cc26587fd026616420bcc0091f2a266a071c99b0aba0e34644817912ca271c33f86b1041220744a782d301961ccc0f28cd68197032c07183d482f31ac410484750e660e741598b9882b70b347d683fb10e1053e0e28202825317dc395844d0f12157471483150155) (ReplayFast.packedGroup 6 0xc2c4af80d90e9e042a020c005006a1f843c38009071a0024002806d006500d63d3803480672654633899080430adc29885330bb62cac7198a2d067e2c24222811e803f2d64035401585de006c45c834d02620632009ca110041001600a800913aa005400f8013000a1bfc00480591336144429883f7008200cc3304041933626d4288853103ba034c15b88a7137e1f6456a80410043144429884011b7621cc0104059800a002400a8013003e01642ef878b09161ac439a85f500cf3334042406594ce021202cc98f0bea17bc3c5848b0d621cd404d40338d3e1a84019401f8026001400f8059002a019c4bc8065138d019e0098005003e016400a800900ce0e6c04c897080cf29a4033409980b21bfc032835d1cea37440468eb70272109c57940678132007c00a8013000a01644b6878f00ce2d7204cc01500122fca032c8791715016637f813f043a0bdc71d836304d208ec039401f80b2271c0028013002a00b400f8f0e80b3004c00286b10e6a007c17180f4803f001400986ff04760d42002c0150012275402c8013000a1c3c004801f1336144429883f716b6271a00fc01f00b2004c002870f002a002403285110a6207cc1c54065931e39144b4401f803e01944e3406f8a22163c010847f01522002032c0590012007c037899a803f0d0c02c8065013202ac00f89c080431444010401f8bbe1e2c245872d0bea12b40ee8a6b003d02ae04c80151359026602c806f00cb0054004898f1326016403282f70026001438780090d262d6c52b839302ae0492032c0150012275402c800900ca266c03789c680cb016400a800900ca01bc19389ac80df144400980ab000901964c78e0912a9016600a800913aa005402c89cd1d56019402c8013000a02644e0406580b200544e689af1ed629a202cc06f00ca01640028015016a2d12037c06f000a004c04c89c700ca004c002806f0132225c00a89ad062218fc320876100b23a9458b8bdf0cee1d3424580ed0da2030c1bc8e0a80df016400980050e1e02dc03789c6816f019402c8005002a3d3c05ac0130ebe02ae3878b5f16b50196055805900ca271c0098005013205f2055c065062201640028015001202ac54f8ea5135a122c3c58e1503161cb45628d93016a030c25682eb01ae0c8a055c013002a00243b98d1303ae02640558a7708ce04e2055cad51d6d02663498e4d04c60232032c05900ca271c00980050e1e01be5ad83f70fa1019600a8f4f00b2004c002870f1a262d6c0eb83f700ca38542f28a950f16122c3968cdf0abe1b9c0614065802a20c44ac405980b2002400289930012266c00a898f0026344c34981d715aa25a4726850d011a2bc42f28a4680b300244cd8015131e2a5c4aa40418bb626d2013c0270ba218e408887430eca0bb40ce8535060e3a5a002c005138e00144e68013002a00240208879129e30a44cd89b50ada26fc31c838d0eca06e46dd82ed0ba207940ce8e96808300240028064804314cc00fc6df1971001600289b7002a007c002800900261cd475089931eae26b401089c0807f38543b28543016a186c0d680c280430c443c5872d112e3854245856d1a96062c287802080632f540184005802a007c01f804100b226e47bc801300121e3c3c5848b1c2a0e4c3968a7712de0bdc2b68d4b0622224c03781bb19be042421380c30f9a0014373894503c21b4202cc01f007e010402c801f00261cd404c878b0916385404dc677010902662b680130c721e3c3c5848b1c2a0e4c39683310ff202646fa806e813318e418881090117337c56280b501ed01be3b98cdf1a76039c21383330f9a0d0202cc0130e6a00247b8856d1a962a7c31c878b09162a5470a872d186a337c010c765188202d401080c3155206b42a1861a808300fc00f8009132a002400a80e113222a544aa80130e6a29dc3c5848b0e9a29a44b4872d0f8e0cc41c988450ff2010417b87730d0a1a1c0a4893f093e084471d812a80831cb44aa88870ba2185c59880b7084e1f3449f8f810d823a5c02d843f034100fe00f878b002a007c1e389ab135e18e4396872f002a002407083b10ee60c4400a8009131e004c3b282e50e9a1e3c58a8d3b0726039c05a84270666030c3e68b82804f1c7c090401f8bca00544d780150bf217dc00489ab0c72263c447801f158a1e341d18491015210043e8401f802a17e400480e10c72263c3e38789100a2b140ee8e2901ae0c140e44013802600543d8801f0e0a29240b986cd0d960a3c2bb401f8012005402c8027135a225c4c9856d007e007c4db403f9386009e00980150f620024013846b0d2a1a5c019c7050d9a1b2c4588f1915b5009e00a805900de009c01f80331e360054020805880df009c01f80330026005402c800900de010474c81bb14ee109c4b7811b101a10f405d823b01f1010654f804080df00cc00a8059004e00fc0378a9712b501be54f801500b21cac39480270ada01bc37686eb0e72069c30e406f802a02ac02c40418ada007a01fc027002a0164569800909ce26440198027002a01643958729110e03842f28a9712aa35644bd881d127e3e043a7803f0dd61ce40d3861a807f2a0c27b8b97008220ba019c01500660164128878a8067009c00489970ada227c00986b1002a01643ba82511d8200cc024803f057e34ec6a5842710520254143828303f6)))) (q (q (ReplayFast.packedGroup 6 0x26f44518ce7129a3d543b286e70f921cec3e58047045607fc1a44035800a26f445186b10e6a21e4673894d1eaa00d44c48689147a332c06c8c1101720a2441440358ee600d442a8c1c806b1dcc34c8c1d0ce610cc10b8e75011a3742019c55d1566001401089cb20ba3a2400289bd006600d41b989890d0a00e201ac0051062258c19d8104806700144de88a3129a01dc6f9402b98ce25ca014c0050901008e0028963126a03bc0818adc80432acc00cc0051ed1004e002800f956626f2006c5e90e5a1e2a004c5e5176a364a003c1cf03d50016006800913aa0014372800d00122754007800700820032003c007000a1e9c236800900c201c2007c00d0012275400380050f4e09b2006c005001e0a5c0098511001a0c44010400d800a003c003829700261914006802912b9003e00689ad000a1b9400689ad0026001414b8511000e1e9c236836704da1f845578765022a0c2418581bf03ae034c00c800f16be2b6a007c0050a8e001c3d3846d06ce0a5c13687e103c6090c0074019800e00143d3846d06ce09b43f08309037e151c14b800d0d62078c4ae8395001d004e006800913250036003800505fe00640028311052e004c2888021003200ac0068023135d00ae00380090e0a00ac37b86cb1a5e3c62011c005000e00340098019136200dc14b86b1006a008c0194037852e032c16981d4806b14440bc85ed191211f426b8dc9084e27744a140338a221d9432083f914860454019805d0db611ec7158a1107fa0abc20a40338fb600cc37380d303ae14d418583f706f219a4333822d0daa19f442e816a806716b4284884710ba0aec3ad4023800a001c14b800905ca21d450a83b910ae091c0d48fb10dee032433682188033001414b80131486045428880070c8a00640ee82b701a614c41fb802b006625844af83df004632643b286410b5a142425682bb059a1c9c76f874509ee0642011c005052e0f7c288853103ba034c15b8a43022a1e1c17287610fc20ba4175810f00de00d4166872707ae0f4430a83930e8a0b0436e8022806b1b4425f8b3c80671914014402b800e1c1404e402985ce144412687648033001414b800d0026290c08a8511000e1dbc32287870eea25644d882e7003226bc38286cb0c5e007c013867d17c60fac05f402784fa026c0b5401f81720b841bc8bd88033001414b801308ea00344d88005052e004c00ac5110f2e0b9c64c87651486045400a868b00fa02041ca8028802b0b9c64c8a43022a14445088509002a0aec13e40158aa6142424882bb1bbd004e0028009132e00344c780070ede0a5c3c3838d0bb6036c2a6897b084e0aaa006c007000a1e9c236800d0e1e057a006c0050fda0e4c3d3800704da11b41b386e5052e01b40f187e10c261e1c004807114b605441c6800d0eca290c5578309061606fc069800f869a04bc1a583d307a206bc15188050fce142464c8018801b221c4aa8997132a32643cb8014800f00cc00489d5000e26dc0078033000e003400282970026001414b851100161f5408082f88027045428889d9003e077415b8a110a6200ac56a80270026383c01a40138a2214c42008409022a290c05480131002210c2ee8482804f04545218026803f144401b89b0801f00244c98007801a0c440198005052e00241bb800f000e00844d54007801e0024002800d00660a5c00f87a50016001c38b803b1486045410380cd004e240200fc37700920a5c00f80378e9e00d608a807b1b7600dc3b2401f86220a5c01089b0801f0024002800d06ee00cc4c88009000a007c4cb87a500161c5c4ca800f12d1007e4c78297003e07ec108811c801b00cc00280090eea00344ea800b052e151c01a89b71326144404c40358016151c14b8787006a14444c789551322139c4cb80590356389403a861880b3147428f85110ec61d7c35883df00b213dc65886170bc2026a02cc059044e08b402f85090f7a050c429800303be03ac04f8126806b0a5c044803481470f7c29885db16562d8c58482f31891027e35886d50df21b341ef8253089a08040e3409b97ae1cca04ccdbb00f61d94173895912c21d3c22040898112026c03dc7610812383c6dd863b032e02c418640358a8e25544c882e70eca0a5c4c7800b132e0b9c70785db0c5e0d1469680c6801b00140048787006a0034019800913a900360198005052e1e1c004838d00f600340b8809f011100360048005052e00cc3c3838d00f61dbc04c8761013e09645bb8393095e0ef42f384ed1a121a6c2c281fb1cee0cf402881071a7a3ffc18b800c813f1d842a38115013618e463484091392257c0c7874f018d026e12689aa813300240028787071a0a5c044c76505ce00844ac407b932a2554053899080b3079c1bc8b368067001437280328083002413b40338066001414b87870012010400580590fc2225c1c689c30eca26dc31e863b12ba25c41b48395002b00545bc40598f4e028a020c033000a1e1c0048035871a044a019c041000a00d43f0855d001200140368787071a00ca020c005052e0104288806d006a078c3f087ed0a5e0e4c3b787a700b22ddc2d485d9014a1d945238f3280b30a5c28887e106d2016444989b912b626ec04086a900f620c435d86bd0c821acc20a405986d20a5c3f080591f760d9404f8b3680b30da428887e10c26022433f8c670a8e) (ReplayFast.packedGroup 6 0x3f3a01ac123046100ce00980090e6a2acc0208003008a00e41b48a7716ba1d3417488f507a60b2426a87bf0fae2014019803507f22dbc6d8819a8067184c0848177035e32d40174013821a003a004c0091566004a004c735001200ec01885df006600bc2b681dd0bd603640698cb91c8a33340998a6b0b4500ee018800100de00f4434800900761a4c02f8e09006e1dcc37b8157117e028202fc0090e6a00ce07085eb00661dda004c03100de017c004800080bf01840378ab3039e2e2c0018e4d00bd01860188071000201bc004c693156600bc02480090ee60182038c00100de21a4120819280df271c4d68e4f005101b65598028800b0014140406b800a22ba00bc005002d019e002816680cb001409a4063800a0c82030c0050479017e00283c280bb0014081405b800a3a2202cc00509e5015e0028d6c80ab0014425404b800a392a024c0051d4d01160028bc880830014451403f800a272a01dc0050f5d00de0028962806b001449a402f800a2662015c005139d004e00289b2801f00144e9400d800a2622003c0051299000e002897680032acc00289c50026001c4f780070e6a0004007800d00060074015802d800a262421382971b12145c2b386d3179e154412985d901ce2d041c9848512ee0a7c2578357146e0d6c7808437027a037a015c0050ede1a7440e828112c60e4c5684003800a0a5c82e8002803b001403589fd03f60844190805512c5003600287350ede25347aa832b139600fc28c81fb00d619cc3578433086a01a42578136800f2acc0028001139e002c82e8005139e002c14b8003803a25dc00b868f12c50006002800d0002274c4f789be800300340078003005a00ac01a802f1356000456987370eed00064d58a5d177a0e144b788630002260427c84c3000e27b201ac9ef1e15001e36a86ef0069000600380691d321e3c7d08393000239ac1af40359f8e05d4020402f801a27bc016c005001a00ac4d9802f005a35644c4402d800a26cc0168a68805f0014006802b13661cd401a89890d9215d40174035800a003400189bd006a003c00387351ada3d544a6802b136617945348fa1047a0e4c3b980fb03f6146201ac005137a1cd44e58e9110363fa457d8bfd055a13346388189116d00ae007817700070034001803513de26ac2ef8b39005500d60028003001a1cd44de875113662d846d3872b000a26cc2ef88a3006a096c4c44035800a26cc21e802b8bbe09c2001c003001a27bc006802b0006359c5de83851302145c2f78567091600da001c0050056262400180050a2e17bc2b38a630a9a040c21380d4800700140158989137a003439a84d31b4e184c007852d129a3d542eb810905a61d3c38685f50466146410a84910dd60e845278003040900ae006802b13de0df4449800d0bde0e145de877914ca0d1c2d1402b80560014531802d903a040a015cab3000a00342838da7087a228c4de894d1eaa1c3416985f5092208bc22684ad0f9e293c02380cf0e76025c3b182e70189003600285410056003401a89bb00763a640164035800a00d409d404183ea0ffa01acab3001a001443c80350e9a258c08186390e7a1f5a01cc00512ee2f24174836916ba29dc47a87dd055213544118082806b001443c8038801b004c5598005005600ec4d98e1501c23a9c3c5848b001a2b9c3af863900c90036002802b00762e2c4bb80e11d4e122c3c589b31c2a228c01a8067091600340bf403f800a3ba2010c6cd0d3214140108759022e2aea01dc177001d00e64b1810305ce320c54a403786fe299c7e3402d90f23de2015c02b006e2744016887903b100de559802b000a273c00285170bde298c1c98bc902061dcc17b82110f9a0ce4213825e8067145c2f786b50f8100ae009802b006300142a0402b806227b40028031001e14b44518ce7129a3d5457386590ebe1d8431c87ff1b8a05740198e0f057a20cc0158b968067128c0194031956600144518ce7129a3d547748343006e00c401ac005178e00d4081403780b612ac25286551b661d7c31e863b0306165440080ad0aa500d60028773129a339c36a827b0dc62f1c55181f913960e4c0fd80bd012a36b407d4031800a17d4451803106f6304458e83090caa02bc0aa81590ec60bac1c483d30b260f741d185f3110900c600285f5114620a40188226806717bc2c740318f8e2f9a015c5670a2e298c5f3837f1b3e0ad404240218a0a1a643aa400f801e26440108997000a27bc4cc400f800a003c559800500421d444e7874f000a0444451884b1d1219e2010c00500f200140078021005632145598005114626241b98685037204440228cdd188200e43b0863b1c1e065a015c00500f20014007802113aa0014015829700161444559905d0eca0b9c018801712c500ae5598005004210f4451802b087a1cd43b0876305ce310400289b313a63a9c031848b0cee00fa018c00505d22acc4bb402b800a26cc4e98ea71d12018c0b1848b1b761d94018867706fe0f94076823e80432acc0028021138900a600289c480430014010805702c2008402b800b052e144401480571e060a5c28887a900ae002c1d787e114ba00aa010c021000a01e2010c55d15660014744802106e61f42010c0050066274c01a89630042042421e86990b06141401b804b08aa11dc219838f174a108a01bc00505ce)) (q (ReplayFast.packedGroup 5 0x10c009822d017213d454140138e9a0de40f083d71b86022c0d740119566002c004802b0e1a1d3453284910f9e012c023400b80122acc0158041000201b401e800d0d16004401b82e70c5e159c00c800f052e145c637801d007e0fe43cb801306f20dec03f86db1a5213d413e8ddf10ba2a0c2488a4f0015004e559800100da00f4004802b001a1a2c0088019001e0a5c28b8037003a00fc3cb82e707f231bc2b3862f00822cdc185802104fa377c22684ad092220142d68a4f01e603446d8800b1c66004a010c5170db60a1c35b807f02aa165200ecab3000201b401e80090056003434580110032003c14b85170ace00dc31782e70d6202cc01686d5003a09f404d8058803300dc3c383a1152a298c0bb804880230024559802b000201b401e800d0d1601042b38019001e0a5c008851700060da4174801b15aa014c63781bf004200fc1fc802304fa12b42d68131069e1af413c8058804706fc36d82870d7204b41a7402195660004004806d007a0064007802d1f0a02540318329036d0066004802b00da006417e8a6314be0e4c01f88d11141006603680090dee015a00bc3b9002e00247e8806480270b4c3c04011802e021c26d813c80170b9c1fc86410b5a080c7d34009801601b400487a900021a4c14e400b80120a5c000800b0ede02842138ab300d5002e004800b00021cd401482970c8a006400980670a8e00444d6401981c226bc44d85db0a2e1ddc5c8865f0b1e1294436401394ba2a444b689730023176c1324009806200240088ab300ba298a004c02300da004400982f700123cec43c834100621dcc0d88a628013004c0368773004600040088009003200c40008f1d08ce2f4200cc69314fa1dcc282858302da059400c80fd076e092a009c01300222acc0104023800201b4004803300720cf4011803d00a200d2011cab3004500d601a88690d2615fc6f281b3112a12f403982930516048a01cc00100da21a400485c3032500ce000806d0d2629f43498032806b15fc01e869300a2187c2df832d1fb203a2019c773116a349c3b6820f192500860228a6280331dcc6fb4011800201b43498009006600d40088213028a006401d80dd02ee00e200cc145042602440008505007a07dc106823100321dec44a8367063a023406e805f009a00840a5849a80bf1a4c828403b8d261d9c04681cf14aa00ea01ac69302ee00440478213028a00d401d80dd0073083401c403b83da00ea01ac1450d2614142c18165041a01a444a82311b960edc02f875880231a4c01a8011041a08c444a82d90a261d5a01ac6930a0200d202fc295012500ee3b3808d02de085c3f840399e32) (q (ReplayFast.packedGroup 3 0x2acc004802b00061a34003800b005e00040098037002220c2001cab3001600bc004802b000600dc17388310c5e32d400a8a650742358c54b8e3704e6004200acab3001600bc0048003006e0b9c65a862f00aa016c0158041000219140078297002a007c01340118c5e29943868e3717a61242001cab3001600bc004805500b600ac000864500da1dcc008800f052e04540518013000e0b4c065801900060bdc00b401986d20ba400d8ad507ae2abc0d78805100e1134644802480271bdc036401186222acc005802f001201540158041000201b43a68a650e1a124419884ad0fee293c40586f7000e0b4c64580110416) (ReplayFast.packedGroup 0 0x1b40048001156600ac001867d0d1a1a2c003800d0016003c02780048017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2311898 : (runProg 6 (evenMask 217) (s2311898,get4 s2311898 0) p2311898).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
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
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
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
  intro h26 h32 h43 h51 h58 h59 h60 h61 h64 h90 h96 h107 h110 h113 h119 h122 h125 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u28 := (R u60 (R u32 (R u26 Z1388 26) 32) 60)
  have u46 := (R u110 Z2329 110)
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2311898 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3445,(R u1 Z5 1),(R u1 Z5 1)⟩,Z909,Z1701,Z2412⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3912,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u6 Z1069 6),(R Z1874 u5 5),Z2659⟩,⟨⟨(R Z522 u107 107),Z3998,(R Z522 u107 107),(R Z522 u107 107)⟩,(R Z1263 u90 90),Z2045,Z2782⟩,⟨⟨(R u7 Z700 7),Z4106,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1497 32),Z2264,Z3199⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3524,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z951,Z1743,(R u110 Z2463 110)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3932,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1110,(R u6 Z1909 6),Z2686⟩,⟨⟨Z576,Z4017,Z576,Z576⟩,Z1350,(R u121 Z2096 121),Z2805⟩,⟨⟨Z735,(R Z4134 u51 51),Z735,Z735⟩,(R u32 Z1541 32),(R u110 Z2309 110),(R (R Z3261 u119 119) u125 125)⟩⟩,⟨⟨⟨Z141,Z3663,Z141,Z141⟩,Z987,Z1801,(R u57 Z2506 57)⟩,⟨⟨(R u65 Z405 65),Z3956,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1150 71),Z1958,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z618,Z4039,Z618,Z618⟩,(R (R (R Z1427 u90 90) u96 96) u124 124),(R u110 Z2156 110),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u1 Z804 1),(R Z4153 u51 51),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1579,(R u110 Z2367 110),Z3323⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3868,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1032,Z1838,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z460,Z3976,Z460,Z460⟩,(R Z1213 u96 96),(R u71 Z1999 71),Z2759⟩,⟨⟨(R u70 Z661 70),Z4073,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1478 u125 125),(R u43 Z2228 43),(R u57 Z2927 57)⟩,⟨(R u26 Z856 26),(R u1 Z1650 1),Z2386,Z3384⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3471,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z926,Z1710,Z2424⟩,⟨⟨(R u71 Z308 71),Z3918,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u6 Z1077 6),Z1881,Z2663⟩,⟨⟨Z527,Z4002,Z527,Z527⟩,(R (R (R (R u26 Z1291 26) u28 28) u58 58) u154 154),Z2061,Z2786⟩,⟨⟨(R u7 Z706 7),Z4111,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1517,(R (R Z2274 u107 107) u124 124),Z3231⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3550,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R (R Z973 u28 28) u148 148),(R u43 Z1748 43),Z2468⟩,⟨⟨Z368,Z3938,Z368,Z368⟩,(R u7 Z1120 7),(R u6 Z1921 6),(R Z2695 u124 124)⟩,⟨⟨Z580,Z4023,Z580,Z580⟩,Z1359,(R u121 Z2109 121),Z2814⟩,⟨⟨(R u32 Z751 32),Z4139,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1546,Z2320,Z3298⟩⟩,⟨⟨⟨Z164,Z3696,Z164,Z164⟩,Z999,(R Z1820 u164 164),Z2548⟩,⟨⟨(R u65 Z412 65),Z3962,(R u65 Z412 65),(R u65 Z412 65)⟩,(R u32 Z1168 32),(R u7 Z1968 7),Z2736⟩,⟨⟨(R Z627 u69 69),Z4043,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1449 u157 157),(R u43 Z2183 43),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u65 Z821 65),Z4158,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1589 32),(R u110 Z2372 110),Z3328⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3898,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1039,Z1843,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u43 Z478 43),Z3980,(R u43 Z478 43),(R u43 Z478 43)⟩,(R u57 (R u26 Z1223 26) 57),Z2013,Z2764⟩,⟨⟨(R u70 Z670 70),Z4079,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 (R u26 Z1482 26) 32),(R u60 (R u43 Z2233 43) 60),(R u121 Z2938 121)⟩,⟨Z868,(R u65 Z1670 65),Z2390,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,(R u65 Z25 65),(R u65 Z25 65)⟩,Z933,Z1722,(R Z2433 u107 107)⟩,⟨⟨(R u71 Z312 71),Z3924,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1093 70),Z1889,(R u60 Z2667 60)⟩,⟨⟨Z538,Z4006,Z538,Z538⟩,Z1322,(R u57 Z2070 57),Z2791⟩,⟨⟨(R u71 Z720 71),Z4116,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1533 u90 90) u96 96),(R (R Z2298 u46 46) u173 173),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3633,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z978,Z1773,(R u110 Z2475 110)⟩,⟨⟨(R u1 Z377 1),Z3944,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1127 7),(R u70 Z1938 70),Z2700⟩,⟨⟨Z599,Z4027,Z599,Z599⟩,Z1370,(R (R (R Z2138 u46 46) u58 58) u170 170),(R Z2829 u51 51)⟩,⟨⟨Z772,Z4143,Z772,Z772⟩,Z1553,(R u110 Z2358 110),(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨⟨Z190,Z3816,Z190,Z190⟩,Z1003,Z1827,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u26 Z427 26),Z3966,(R u26 Z427 26),(R u26 Z427 26)⟩,(R u32 Z1178 32),(R u7 Z1976 7),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z633,Z4063,Z633,Z633⟩,Z1455,(R (R (R u43 Z2194 43) u59 59) u171 171),Z2903⟩,⟨⟨(R u65 Z832 65),Z4164,(R u65 Z832 65),(R u65 Z832 65)⟩,(R (R (R u32 (R Z1609 u28 28) 32) u64 64) u160 160),(R u110 Z2378 110),Z3355⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3902,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1048,Z1848,(R (R Z2641 u113 113) u119 119)⟩,⟨⟨(R u43 Z487 43),Z3986,(R u43 Z487 43),(R u43 Z487 43)⟩,(R u57 Z1231 57),Z2019,Z2768⟩,⟨⟨(R u110 (R u70 Z677 70) 110),(R Z4084 u51 51),(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,(R u26 Z1486 26),(R u60 Z2237 60),(R u121 Z3038 121)⟩,⟨Z884,(R u65 Z1681 65),(R u43 Z2395 43),Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3505,(R u65 Z32 65),(R u65 Z32 65)⟩,Z942,Z1733,(R (R (R Z2458 u46 46) u64 64) u176 176)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z3928 u51 51),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u70 Z1100 70),(R Z1900 u69 69),Z2679⟩,⟨⟨(R (R Z553 u28 28) u140 140),Z4012,(R (R Z553 u28 28) u140 140),(R (R Z553 u28 28) u140 140)⟩,(R (R (R Z1345 u28 28) u59 59) u155 155),(R u57 (R u43 Z2078 43) 57),Z2796⟩,⟨⟨(R u71 Z727 71),Z4121,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1537 32),(R u110 Z2303 110),Z3256⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3644,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z982,(R Z1794 u107 107),(R u57 Z2493 57)⟩,⟨⟨(R u65 Z396 65),Z3950,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1139 71),(R u70 Z1947 70),Z2707⟩,⟨⟨Z609,Z4033,Z609,Z609⟩,Z1374,(R u110 Z2144 110),Z2862⟩,⟨⟨(R u1 Z795 1),Z4148,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1573,(R u110 Z2362 110),Z3319⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3824,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1022,Z1832,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u26 Z440 26),Z3970,(R u26 Z440 26),(R u26 Z440 26)⟩,Z1193,(R u71 Z1988 71),Z2755⟩,⟨⟨(R u6 Z644 6),Z4069,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1466,(R u43 Z2224 43),(R Z2908 u119 119)⟩,⟨(R u26 Z847 26),Z1640,Z2382,Z3376⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3906,(R u7 Z287 7),(R u7 Z287 7)⟩,(R Z1056 u69 69),Z1852,(R Z2645 u119 119)⟩,⟨⟨Z501,Z3992,Z501,Z501⟩,(R u121 Z1257 121),Z2028,Z2777⟩,⟨⟨(R u7 Z691 7),Z4089,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 (R u26 Z1492 26) 32),(R u60 Z2242 60),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨(R Z897 u90 90),Z1695,(R u43 Z2401 43),Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3446,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z921 u51 51),Z1704,Z2416⟩,⟨⟨(R u71 Z301 71),Z3915,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u6 Z1073 6),(R Z1875 u5 5),Z2660⟩,⟨⟨(R Z524 u107 107),Z3999,(R Z524 u107 107),(R Z524 u107 107)⟩,(R u26 Z1274 26),Z2051,Z2783⟩,⟨⟨(R u7 Z701 7),(R Z4107 u51 51),(R u7 Z701 7),(R u7 Z701 7)⟩,(R u26 Z1499 26),Z2267,(R u110 Z3200 110)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3545,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z952,Z1744,(R u110 Z2464 110)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3935,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1113 7),(R u6 Z1912 6),Z2689⟩,⟨⟨Z577,Z4018,Z577,Z577⟩,Z1353,(R u121 Z2098 121),Z2808⟩,⟨⟨Z739,Z4135,Z739,Z739⟩,(R u32 Z1543 32),(R u110 Z2311 110),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨⟨Z161,Z3665,Z161,Z161⟩,Z992,Z1803,(R Z2511 u51 51)⟩,⟨⟨(R u65 Z408 65),Z3957,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u71 Z1153 71),(R u7 Z1962 7),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z619,Z4040,Z619,Z619⟩,Z1428,(R u110 Z2161 110),(R Z2882 u184 184)⟩,⟨⟨(R u1 Z806 1),(R Z4154 u51 51),(R u1 Z806 1),(R u1 Z806 1)⟩,(R Z1581 u96 96),(R u110 Z2368 110),Z3325⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3895,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1034,Z1839,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R Z468 u90 90),Z3977,(R Z468 u90 90),(R Z468 u90 90)⟩,(R Z1214 u96 96),(R u71 Z2002 71),Z2760⟩,⟨⟨(R u70 Z664 70),Z4075,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1479 u125 125),(R u60 (R u43 Z2229 43) 60),(R u57 Z2928 57)⟩,⟨Z858,(R u1 Z1653 1),(R u43 Z2387 43),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3472,(R u65 Z21 65),(R u65 Z21 65)⟩,Z928,Z1715,(R Z2429 u107 107)⟩,⟨⟨(R u71 Z309 71),Z3921,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u70 Z1086 70),Z1883,(R u60 Z2664 60)⟩,⟨⟨Z528,(R Z4003 u51 51),Z528,Z528⟩,(R (R (R (R u26 Z1292 26) u28 28) u58 58) u154 154),Z2063,Z2787⟩,⟨⟨(R Z709 u143 143),Z4112,(R Z709 u143 143),(R Z709 u143 143)⟩,(R (R Z1528 u90 90) u96 96),Z2276,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3611,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R (R Z975 u28 28) u148 148),(R u43 Z1751 43),Z2471⟩,⟨⟨(R u1 Z370 1),Z3940,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1122 7),(R u6 Z1924 6),(R Z2697 u124 124)⟩,⟨⟨Z581,Z4024,Z581,Z581⟩,Z1360,(R Z2112 u107 107),Z2815⟩,⟨⟨(R u32 Z755 32),Z4140,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1547,(R Z2328 u125 125),Z3304⟩⟩,⟨⟨⟨Z187,Z3756,Z187,Z187⟩,Z1000,(R Z1824 u164 164),Z2551⟩,⟨⟨Z417,Z3963,Z417,Z417⟩,Z1170,(R u7 Z1971 7),(R (R (R Z2747 u113 113) u119 119) u125 125)⟩,⟨⟨(R Z628 u69 69),Z4044,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1450 u61 61) u157 157),(R u43 Z2188 43),Z2896⟩,⟨⟨(R u65 Z824 65),Z4160,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1590 32),(R u110 Z2374 110),Z3351⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3899,(R u70 Z276 70),(R u70 Z276 70)⟩,Z1041,Z1844,Z2628⟩,⟨⟨Z480,Z3981,Z480,Z480⟩,(R u57 (R u26 Z1225 26) 57),Z2014,Z2765⟩,⟨⟨(R u70 Z673 70),Z4081,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1483 32),Z2234,(R u121 Z2944 121)⟩,⟨Z872,(R u65 Z1673 65),Z2392,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3498,(R u65 Z26 65),(R u65 Z26 65)⟩,Z935,Z1727,Z2435⟩,⟨⟨(R u71 Z313 71),Z3925,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1095 70),Z1890,Z2674⟩,⟨⟨(R (R Z550 u28 28) u140 140),Z4007,(R (R Z550 u28 28) u140 140),(R (R Z550 u28 28) u140 140)⟩,Z1334,(R u57 Z2072 57),Z2792⟩,⟨⟨(R u71 Z721 71),(R Z4117 u51 51),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1534,(R (R (R Z2299 u46 46) u61 61) u173 173),Z3243⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3635,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z979,Z1775,(R u110 Z2477 110)⟩,⟨⟨(R u1 Z379 1),Z3945,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1129 7),(R u110 (R u70 Z1940 70) 110),Z2701⟩,⟨⟨(R Z601 u5 5),Z4028,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1371,(R (R (R Z2140 u46 46) u58 58) u170 170),(R Z2832 u51 51)⟩,⟨⟨Z778,Z4145,Z778,Z778⟩,Z1560,(R u110 Z2359 110),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3817,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1004,Z1828,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u26 Z431 26),(R Z3967 u51 51),(R u26 Z431 26),(R u26 Z431 26)⟩,(R u32 Z1181 32),(R u7 Z1977 7),(R (R (R Z2752 u113 113) u119 119) u125 125)⟩,⟨⟨(R u6 Z635 6),Z4065,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1457,(R (R (R u43 Z2195 43) u59 59) u171 171),Z2904⟩,⟨⟨(R u65 Z835 65),Z4167,(R u65 Z835 65),(R u65 Z835 65)⟩,(R (R (R u32 (R Z1610 u28 28) 32) u64 64) u160 160),(R u110 Z2379 110),Z3372⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3903,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1051 u69 69),Z1849,(R (R Z2642 u113 113) u119 119)⟩,⟨⟨(R u43 Z490 43),Z3987,(R u43 Z490 43),(R u43 Z490 43)⟩,(R u57 Z1234 57),Z2022,Z2770⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z4085,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,(R u26 Z1487 26),(R u60 Z2239 60),(R u121 Z3040 121)⟩,⟨(R Z892 u90 90),(R u65 Z1684 65),Z2396,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3517,(R u65 Z33 65),(R u65 Z33 65)⟩,Z945,Z1736,(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3929,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u70 Z1102 70),(R Z1901 u69 69),Z2680⟩,⟨⟨Z560,Z4013,Z560,Z560⟩,(R (R (R Z1346 u28 28) u59 59) u155 155),(R u57 (R u43 Z2080 43) 57),Z2797⟩,⟨⟨(R u71 Z729 71),Z4122,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u32 Z1538 32),(R u110 Z2304 110),(R (R Z3258 u119 119) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3645,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z983,(R Z1798 u107 107),(R u57 Z2496 57)⟩,⟨⟨(R u65 Z399 65),Z3951,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1142 71),(R u110 (R u70 Z1949 70) 110),Z2712⟩,⟨⟨Z610,Z4034,Z610,Z610⟩,Z1409,(R u110 Z2148 110),Z2869⟩,⟨⟨(R u1 Z798 1),Z4149,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1575,(R u110 Z2363 110),Z3320⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3825,(R u6 Z262 6),(R u6 Z262 6)⟩,(R Z1025 u5 5),Z1833,Z2579⟩,⟨⟨Z443,Z3971,Z443,Z443⟩,Z1196,(R u71 Z1991 71),Z2756⟩,⟨⟨(R u6 Z647 6),Z4070,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1468,(R u43 Z2225 43),(R Z2909 u119 119)⟩,⟨(R u26 Z850 26),(R u1 Z1644 1),(R u43 Z2383 43),Z3378⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3909,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1057,Z1860,(R (R Z2646 u113 113) u119 119)⟩,⟨⟨Z503,Z3993,Z503,Z503⟩,(R u121 Z1258 121),Z2033,Z2778⟩,⟨⟨(R u7 Z694 7),Z4102,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 (R u26 Z1493 26) 32),(R u60 Z2243 60),(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190)⟩,⟨Z898,Z1696,Z2406,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3469,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z924 u51 51),Z1705,Z2418⟩,⟨⟨(R u71 Z302 71),Z3916,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u6 Z1074 6),Z1879,(R u60 Z2661 60)⟩,⟨⟨(R Z525 u107 107),Z4000,(R Z525 u107 107),(R Z525 u107 107)⟩,(R u26 Z1275 26),Z2054,Z2784⟩,⟨⟨(R u7 Z703 7),Z4108,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u26 Z1500 26),(R (R Z2270 u107 107) u124 124),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3546,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z958,Z1745,Z2466⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3936,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1116 7),(R u6 Z1915 6),Z2692⟩,⟨⟨Z578,Z4020,Z578,Z578⟩,Z1354,(R u121 Z2100 121),Z2809⟩,⟨⟨Z746,Z4136,Z746,Z746⟩,(R u32 Z1544 32),Z2315,Z3292⟩⟩,⟨⟨⟨Z162,Z3689,Z162,Z162⟩,Z997,Z1804,Z2541⟩,⟨⟨(R u65 Z409 65),Z3958,(R u65 Z409 65),(R u65 Z409 65)⟩,(R Z1158 u119 119),(R u7 Z1965 7),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z622,Z4041,Z622,Z622⟩,Z1434,(R Z2167 u122 122),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R u1 Z808 1),(R Z4156 u51 51),(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1584 u96 96),(R u110 Z2369 110),Z3326⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3896,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1035,Z1841,(R Z2590 u113 113)⟩,⟨⟨(R Z472 u90 90),Z3978,(R Z472 u90 90),(R Z472 u90 90)⟩,Z1216,(R Z2005 u119 119),Z2761⟩,⟨⟨(R u70 Z667 70),Z4076,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1480 u125 125),(R u43 Z2230 43),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R u26 Z860 26),(R u1 Z1656 1),(R u43 Z2388 43),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,(R u65 Z22 65),(R u65 Z22 65)⟩,Z929,Z1716,(R Z2430 u107 107)⟩,⟨⟨(R u71 Z310 71),Z3922,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u70 Z1089 70),Z1884,(R u60 Z2665 60)⟩,⟨⟨Z532,(R Z4004 u51 51),Z532,Z532⟩,(R (R (R (R u26 Z1293 26) u28 28) u58 58) u154 154),Z2064,Z2788⟩,⟨⟨(R u71 Z714 71),Z4114,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1529 u90 90) u96 96),Z2289,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3613,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R (R Z976 u28 28) u148 148),(R u43 Z1757 43),(R u110 Z2473 110)⟩,⟨⟨(R u1 Z373 1),Z3942,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1124 7),(R (R Z1926 u46 46) u166 166),(R Z2698 u124 124)⟩,⟨⟨Z590,Z4025,Z590,Z590⟩,Z1365,Z2117,Z2820⟩,⟨⟨(R u32 Z758 32),(R Z4141 u51 51),(R u32 Z758 32),(R u32 Z758 32)⟩,Z1549,(R u110 Z2356 110),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨⟨Z188,Z3757,Z188,Z188⟩,Z1001,(R Z1825 u164 164),Z2557⟩,⟨⟨Z421,Z3964,Z421,Z421⟩,(R u32 Z1172 32),(R u7 Z1973 7),(R (R (R Z2748 u113 113) u119 119) u125 125)⟩,⟨⟨(R Z630 u69 69),Z4046,(R Z630 u69 69),(R Z630 u69 69)⟩,(R (R Z1451 u61 61) u157 157),(R (R (R u43 Z2191 43) u59 59) u171 171),Z2900⟩,⟨⟨(R u65 Z826 65),Z4161,(R u65 Z826 65),(R u65 Z826 65)⟩,(R u32 Z1595 32),(R u110 Z2376 110),Z3352⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3900,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1043,Z1846,Z2629⟩,⟨⟨(R u43 Z481 43),Z3982,(R u43 Z481 43),(R u43 Z481 43)⟩,(R u57 (R u26 Z1226 26) 57),Z2016,Z2766⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z4082,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,(R u32 Z1484 32),(R u60 Z2235 60),(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u125 125)⟩,⟨Z875,(R u65 Z1675 65),(R u43 Z2393 43),Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3500,(R u65 Z27 65),(R u65 Z27 65)⟩,Z937,Z1730,Z2444⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3926,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u70 Z1097 70),Z1892,Z2676⟩,⟨⟨(R (R Z551 u28 28) u140 140),Z4008,(R (R Z551 u28 28) u140 140),(R (R Z551 u28 28) u140 140)⟩,Z1339,(R u57 Z2074 57),Z2793⟩,⟨⟨(R u71 Z723 71),Z4118,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1535 32),(R (R (R Z2301 u46 46) u61 61) u173 173),Z3244⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3641,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z980,Z1778,Z2481⟩,⟨⟨(R u1 Z382 1),Z3946,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1130 7),(R u70 Z1941 70),Z2703⟩,⟨⟨(R Z602 u5 5),Z4030,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1372,(R (R Z2141 u58 58) u170 170),Z2859⟩,⟨⟨(R Z789 u96 96),Z4146,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1571,(R u110 Z2360 110),Z3317⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3818,(R u6 Z256 6),(R u6 Z256 6)⟩,Z1013,Z1829,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u26 Z433 26),(R Z3968 u51 51),(R u26 Z433 26),(R u26 Z433 26)⟩,Z1186,(R u7 Z1978 7),Z2753⟩,⟨⟨(R u6 Z638 6),Z4066,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1459,(R (R (R u43 Z2196 43) u59 59) u171 171),(R Z2906 u119 119)⟩,⟨(R Z840 u113 113),(R (R (R u32 (R Z1612 u28 28) 32) u64 64) u160 160),(R u110 Z2380 110),Z3373⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3904,(R u7 Z285 7),(R u7 Z285 7)⟩,(R Z1053 u69 69),Z1850,(R (R Z2643 u113 113) u119 119)⟩,⟨⟨(R u43 Z493 43),Z3988,(R u43 Z493 43),(R u43 Z493 43)⟩,(R u57 Z1235 57),Z2023,Z2771⟩,⟨⟨Z686,Z4086,Z686,Z686⟩,(R u26 Z1488 26),(R u60 Z2240 60),Z3158⟩,⟨(R Z895 u90 90),(R Z1687 u113 113),Z2398,Z3424⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3519,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z947,Z1741,(R (R (R Z2461 u46 46) u64 64) u176 176)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3930,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u70 Z1103 70),(R Z1902 u69 69),Z2683⟩,⟨⟨Z574,Z4014,Z574,Z574⟩,(R (R (R Z1347 u28 28) u59 59) u155 155),(R u57 Z2081 57),Z2803⟩,⟨⟨(R u71 Z730 71),Z4132,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u32 Z1539 32),(R u110 Z2306 110),(R (R Z3259 u119 119) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3651,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z985,Z1799,(R u57 Z2497 57)⟩,⟨⟨(R u65 Z402 65),Z3952,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u71 Z1144 71),(R u70 Z1950 70),Z2713⟩,⟨⟨Z612,Z4036,Z612,Z612⟩,(R (R (R Z1423 u90 90) u96 96) u124 124),(R u110 Z2150 110),Z2875⟩,⟨⟨(R u1 Z800 1),Z4151,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1576,(R u110 Z2365 110),Z3321⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3854,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1027 u5 5),Z1835,Z2580⟩,⟨⟨Z448,Z3972,Z448,Z448⟩,Z1202,(R u71 Z1993 71),Z2757⟩,⟨⟨(R u6 Z650 6),(R Z4071 u51 51),(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1476 u125 125),(R u60 (R u43 Z2226 43) 60),(R Z2910 u119 119)⟩,⟨Z852,(R u1 Z1647 1),Z2384,Z3380⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3910,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1060 6),Z1866,Z2647⟩,⟨⟨Z506,Z3994,Z506,Z506⟩,(R u121 Z1260 121),Z2034,Z2780⟩,⟨⟨(R u7 Z695 7),Z4104,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 (R u26 Z1494 26) 32),Z2260,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z900,Z1698,Z2410,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3470,(R u1 Z16 1),(R u1 Z16 1)⟩,Z925,Z1707,Z2422⟩,⟨⟨(R u71 Z303 71),Z3917,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u6 Z1076 6),Z1880,(R u60 Z2662 60)⟩,⟨⟨(R Z526 u107 107),Z4001,(R Z526 u107 107),(R Z526 u107 107)⟩,(R u26 Z1277 26),Z2059,Z2785⟩,⟨⟨(R u7 Z704 7),Z4109,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1516,(R (R Z2272 u107 107) u124 124),Z3211⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3547,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R (R Z972 u28 28) u148 148),Z1746,Z2467⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3937,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u7 Z1118 7),(R u6 Z1918 6),(R Z2694 u124 124)⟩,⟨⟨Z579,Z4021,Z579,Z579⟩,Z1356,(R u121 Z2107 121),Z2810⟩,⟨⟨(R u32 Z749 32),Z4138,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1545,Z2317,Z3293⟩⟩,⟨⟨⟨Z163,Z3690,Z163,Z163⟩,Z998,Z1812,Z2547⟩,⟨⟨(R u65 Z411 65),Z3961,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1163,(R u7 Z1967 7),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z625,(R Z4042 u51 51),Z625,Z625⟩,Z1440,(R u43 Z2177 43),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R Z814 u145 145),(R Z4157 u51 51),(R Z814 u145 145),(R Z814 u145 145)⟩,(R Z1585 u96 96),(R u110 Z2371 110),Z3327⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3897,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1037,Z1842,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z474,Z3979,Z474,Z474⟩,(R u57 (R u26 Z1220 26) 57),Z2011,Z2762⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z4078,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1481,(R u60 (R u43 Z2231 43) 60),(R u121 Z2937 121)⟩,⟨(R u26 Z863 26),(R u1 Z1659 1),(R u43 Z2389 43),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,(R u65 Z23 65),(R u65 Z23 65)⟩,Z931,Z1721,(R Z2431 u107 107)⟩,⟨⟨(R u71 Z311 71),Z3923,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1091 70),Z1886,Z2666⟩,⟨⟨Z534,Z4005,Z534,Z534⟩,(R (R (R (R u26 Z1295 26) u28 28) u58 58) u154 154),(R u57 (R u43 Z2067 43) 57),Z2790⟩,⟨⟨(R u71 Z717 71),Z4115,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1530 u90 90) u96 96),(R (R (R Z2297 u46 46) u61 61) u173 173),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3632,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R (R Z977 u28 28) u148 148),(R Z1769 u51 51),(R u110 Z2474 110)⟩,⟨⟨(R u1 Z376 1),Z3943,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1126 7),(R u70 Z1935 70),(R Z2699 u124 124)⟩,⟨⟨Z596,(R Z4026 u51 51),Z596,Z596⟩,Z1369,Z2126,Z2821⟩,⟨⟨Z761,Z4142,Z761,Z761⟩,Z1552,(R u110 Z2357 110),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨⟨Z189,Z3773,Z189,Z189⟩,Z1002,Z1826,Z2560⟩,⟨⟨(R u26 Z424 26),Z3965,(R u26 Z424 26),(R u26 Z424 26)⟩,(R u32 Z1174 32),(R u7 Z1974 7),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R Z631 u69 69),Z4047,(R Z631 u69 69),(R Z631 u69 69)⟩,(R (R Z1453 u61 61) u157 157),(R (R (R u43 Z2193 43) u59 59) u171 171),Z2902⟩,⟨⟨(R u65 Z830 65),Z4163,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1601 32),(R u110 Z2377 110),Z3353⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3901,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1045,Z1847,Z2630⟩,⟨⟨(R u43 Z484 43),Z3985,(R u43 Z484 43),(R u43 Z484 43)⟩,(R u57 Z1229 57),Z2017,Z2767⟩,⟨⟨(R u70 Z676 70),Z4083,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1485 32),Z2236,(R u121 Z3036 121)⟩,⟨Z878,(R u65 Z1679 65),(R u43 Z2394 43),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3501,(R u65 Z31 65),(R u65 Z31 65)⟩,Z939,Z1731,(R (R (R Z2456 u46 46) u64 64) u176 176)⟩,⟨⟨Z315,(R Z3927 u51 51),Z315,Z315⟩,(R u70 Z1099 70),Z1895,Z2677⟩,⟨⟨(R (R Z552 u28 28) u140 140),Z4011,(R (R Z552 u28 28) u140 140),(R (R Z552 u28 28) u140 140)⟩,(R (R (R Z1344 u28 28) u59 59) u155 155),(R u57 (R u43 Z2076 43) 57),Z2794⟩,⟨⟨(R u71 Z726 71),Z4119,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1536 32),(R (R Z2302 u61 61) u173 173),Z3247⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3642,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z981,Z1784,Z2486⟩,⟨⟨(R u1 Z383 1),Z3949,(R u1 Z383 1),(R u1 Z383 1)⟩,(R Z1132 u151 151),(R u70 Z1944 70),Z2706⟩,⟨⟨Z607,Z4031,Z607,Z607⟩,Z1373,(R (R (R Z2143 u46 46) u58 58) u170 170),Z2860⟩,⟨⟨Z792,(R Z4147 u51 51),Z792,Z792⟩,Z1572,(R u110 Z2361 110),Z3318⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3823,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1019,Z1830,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u26 Z437 26),Z3969,(R u26 Z437 26),(R u26 Z437 26)⟩,Z1190,(R Z1979 u167 167),Z2754⟩,⟨⟨(R u6 Z641 6),Z4068,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1465,Z2223,(R Z2907 u119 119)⟩,⟨Z845,(R (R (R u32 (R Z1613 u28 28) 32) u64 64) u160 160),(R u110 Z2381 110),Z3375⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3905,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1055 u69 69),Z1851,(R Z2644 u113 113)⟩,⟨⟨Z495,Z3991,Z495,Z495⟩,(R u121 Z1255 121),Z2025,Z2776⟩,⟨⟨(R u7 Z688 7),Z4088,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1490,Z2241,(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190)⟩,⟨(R Z896 u90 90),Z1693,(R u43 Z2399 43),Z3425⟩⟩⟩,⟨⟨⟨⟨Z35,Z3522,Z35,Z35⟩,Z949,Z1742,(R u110 Z2462 110)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3931,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1105,Z1905,Z2685⟩,⟨⟨Z575,Z4015,Z575,Z575⟩,Z1349,(R u57 Z2083 57),Z2804⟩,⟨⟨(R u71 Z732 71),Z4133,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1540 32),(R u110 Z2307 110),(R Z3260 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3661,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z986,Z1800,(R u57 Z2505 57)⟩,⟨⟨(R u65 Z403 65),Z3955,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u71 Z1148 71),(R u110 (R u70 Z1951 70) 110),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z616,Z4037,Z616,Z616⟩,(R (R (R Z1424 u90 90) u96 96) u124 124),(R u110 Z2154 110),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R u1 Z802 1),Z4152,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1578,(R u110 Z2366 110),Z3322⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3866,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1031,Z1837,Z2583⟩,⟨⟨Z451,Z3975,Z451,Z451⟩,(R Z1210 u96 96),(R u71 Z1997 71),Z2758⟩,⟨⟨(R (R Z656 u46 46) u142 142),Z4072,(R (R Z656 u46 46) u142 142),(R (R Z656 u46 46) u142 142)⟩,(R Z1477 u125 125),(R u43 Z2227 43),(R u57 Z2926 57)⟩,⟨(R u26 Z854 26),(R u1 Z1649 1),Z2385,Z3382⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3911,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1063 6),Z1869,(R u60 Z2658 60)⟩,⟨⟨Z512,Z3997,Z512,Z512⟩,(R u121 Z1261 121),Z2043,Z2781⟩,⟨⟨(R u7 Z697 7),Z4105,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1496 32),Z2262,(R u110 Z3198 110)⟩,⟨Z903,Z1699,Z2411,Z3443⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2311898 ok2311898)
