import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2454613 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244363) (lf 155653) (lf 155653)) (lf 32438747504683) (lf 98530627489893313900199942) (lf 1117020816129425576)) (node (node (lf 5570207763) (lf 3252619) (lf 5570207763) (lf 5570207763)) (lf 3557187603) (lf 1712209) (lf 1071986469257216176)) (node (node (lf 50031738724379) (lf 12214255633) (lf 50031738724379) (lf 50031738724379)) (lf 34638710399003) (lf 136903762043033) (lf 140754602934462)) (node (node (lf 1466535) (lf 126456051843126) (lf 1466535) (lf 1466535)) (lf 69823216705591) (lf 1144036915261587614) (lf 3227941))) (node (node (node (lf 79791760533807327459983364) (lf 3473751) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4094042157) (lf 1663051) (lf 1941709)) (node (node (lf 83418980732527781374738436) (lf 3506557) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 1387141674136125460) (lf 14698586323) (lf 3080313)) (node (node (lf 4093911069) (lf 16643981329) (lf 4093911069) (lf 4093911069)) (lf 105015911211163) (lf 121510733373595) (lf 3326211)) (node (node (lf 99517413531813) (lf 15301640264) (lf 99517413531813) (lf 99517413531813)) (lf 1144019321196232862) (lf 13134568226422340206660) (lf 3309867))) (node (node (node (lf 1417373) (lf 3195235) (lf 1417373) (lf 1417373)) (lf 1433647) (lf 14832738507) (lf 69826438291503)) (node (node (lf 47832446984211) (lf 12482723845) (lf 47832446984211) (lf 47832446984211)) (lf 34638307581975) (lf 121510330671253) (lf 8523833435)) (node (node (lf 6375612447) (lf 136349643374616) (lf 6375612447) (lf 6375612447)) (lf 4094074925) (lf 995415378645057692) (lf 3293453)) (node (node (lf 15503532199) (lf 138552827412566) (lf 15503532199) (lf 15503532199)) (lf 5033746499) (lf 56631493189671) (lf 3506487))) (node (node (node (lf 1433759) (lf 3244397) (lf 1433759) (lf 1433759)) (lf 16040452267) (lf 7449731147) (lf 17114718415)) (node (node (lf 1261021641035644936) (lf 12482723847) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 101717107974313) (lf 1540282755446259734) (lf 140754468700348)) (node (node (lf 14966841503) (lf 102266661453876) (lf 14966841503) (lf 14966841503)) (lf 1135011022429913260) (lf 69825364451407) (lf 3162391)) (node (node (lf 10920688686960707141640) (lf 139654889193596) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 97926681079912863791333380) (lf 66527500754985) (lf 3522881)))) (node (node (node (node (lf 1161964988953313284) (lf 3178833) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 1417387) (lf 15436726471) (lf 15973843146)) (node (node (lf 3422773267) (lf 3449251) (lf 3422773267) (lf 3422773267)) (lf 12282405043) (lf 114912791199888) (lf 1007715)) (node (node (lf 10404368998033204142098) (lf 589841) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 94902964506261946789871642) (lf 136354006220952) (lf 17249067261)) (node (node (lf 29140078370853) (lf 12482838586) (lf 29140078370853) (lf 29140078370853)) (lf 69823216672799) (lf 193520355377184) (lf 3227943))) (node (node (node (lf 237585) (lf 3391835) (lf 237585) (lf 237585)) (lf 7315365933) (lf 14698520779) (lf 15906676909)) (node (node (lf 117108525703317) (lf 3408255) (lf 117108525703317) (lf 117108525703317)) (lf 101716973740181) (lf 46734814781461) (lf 141303956185305)) (node (node (lf 14832345243) (lf 17046683665) (lf 14832345243) (lf 14832345243)) (lf 846779546229620890) (lf 999920078253867162) (lf 3482023)) (node (node (lf 1026919682631073957) (lf 17046683720) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 4228259873) (lf 13134568226422339960868) (lf 3260721))) (node (node (node (lf 253969) (lf 3424613) (lf 253969) (lf 253969)) (lf 7449485359) (lf 15906513101) (lf 1958119)) (node (node (lf 84023517546408279781031942) (lf 14630469637) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1396146124410372118) (lf 972894631594852500) (lf 2072701)) (node (node (lf 4228112407) (lf 100066832859176) (lf 4228112407) (lf 4228112407)) (lf 8389107741) (lf 1826911) (lf 3244303)) (node (node (lf 12282355879) (lf 136354072559706) (lf 12282355879) (lf 12282355879)) (lf 97322144410151951708749891) (lf 13208337187768711561254) (lf 3440955))) (node (node (node (lf 1187857) (lf 3211631) (lf 1187857) (lf 1187857)) (lf 8781505959783715651750) (lf 100949364644900102929465414) (lf 16040960233)) (node (node (lf 119307280507029) (lf 14630469639) (lf 119307280507029) (lf 119307280507029)) (lf 136901614297257) (lf 119311441748119) (lf 69827243663423)) (node (node (lf 2214846489) (lf 119858847760436) (lf 2214846489) (lf 2214846489)) (lf 1564735) (lf 105785658223678075989245982) (lf 3375385)) (node (lf 10920940892388331913224) (lf 15302492357) (lf 57731139051561) (lf 3178821)))) (node (node (node (node (lf 565253) (lf 3391829) (lf 565253) (lf 565253)) (lf 12550791339) (lf 57729796874311) (lf 15973564586)) (node (node (lf 46730922074131) (lf 3187075) (lf 46730922074131) (lf 46730922074131)) (lf 1499315) (lf 5704933443) (lf 811059)) (node (node (lf 102265185861787) (lf 14362001425) (lf 102265185861787) (lf 102265185861787)) (lf 94905178115550791936065562) (lf 12765696389844703002650) (lf 3162371)) (node (node (lf 10773132750418941878276) (lf 125356808634426) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 140200551866551) (lf 6778806339) (lf 3424553))) (node (node (node (lf 368645) (lf 3318163) (lf 368645) (lf 368645)) (lf 15906218155) (lf 5436448843) (lf 15906676941)) (node (node (lf 116558702772373) (lf 3539327) (lf 116558702772373) (lf 116558702772373)) (lf 846777897163571364) (lf 1531270608053633044) (lf 140754200363224)) (node (node (lf 12684861589) (lf 100065759117336) (lf 12684861589) (lf 12684861589)) (lf 4094124077) (lf 121510733455565) (lf 3178761)) (node (node (lf 56628540153895) (lf 126458065109076) (lf 56628540153895) (lf 56628540153895)) (lf 175926021685280) (lf 129757943210148) (lf 3424565))) (node (node (node (lf 647175) (lf 3359079) (lf 647175) (lf 647175)) (lf 7449468967) (lf 8707854109071898132676) (lf 17114718439)) (node (node (lf 118209782210711) (lf 16912449541) (lf 118209782210711) (lf 118209782210711)) (lf 105015777091751) (lf 52232641470535) (lf 1711436586065690684)) (node (node (lf 10805829783) (lf 117659019165736) (lf 10805829783) (lf 10805829783)) (lf 103916399665325) (lf 6376087583) (lf 3424531)) (node (node (lf 1035927981531660455) (lf 136354743648356) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 46734412128323) (lf 1071984270166769830) (lf 3244351))) (node (node (node (lf 663569) (lf 3342703) (lf 663569) (lf 663569)) (lf 3288703017) (lf 16040730831) (lf 16040927409)) (node (node (lf 119309428072601) (lf 16912449543) (lf 119309428072601) (lf 119309428072601)) (lf 136901614280857) (lf 122609976533143) (lf 1720444884832075838)) (node (node (lf 270365) (lf 138550545711156) (lf 270365) (lf 270365)) (lf 8523341883) (lf 140202699612367) (lf 3490073)) (node (lf 128105521160357) (lf 47833655337027) (lf 128108608659625) (lf 3375433)))) (node (node (node (node (lf 581639) (lf 3539285) (lf 581639) (lf 581639)) (lf 3020251173) (lf 12101424440460528091144) (lf 1639370194458083372)) (node (node (lf 46731190542357) (lf 3391869) (lf 46731190542357) (lf 46731190542357)) (lf 33538661834773) (lf 5839151123) (lf 1720498)) (node (node (lf 2214830107) (lf 15301640209) (lf 2214830107) (lf 2214830107)) (lf 105016045559963) (lf 122610379350227) (lf 3227907)) (node (node (lf 15369314469) (lf 139650460008506) (lf 15369314469) (lf 15369314469)) (lf 140200551833759) (lf 57731139264549) (lf 3162411))) (node (node (node (lf 9887797121271134814212) (lf 3473761) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 12684992677) (lf 7315529805) (lf 139104127590605)) (node (node (lf 47830433718291) (lf 10200743941) (lf 47830433718291) (lf 47830433718291)) (lf 846777897163456660) (lf 121510330785989) (lf 1153058409375531192)) (node (node (lf 1302559) (lf 117657945423896) (lf 1302559) (lf 1302559)) (lf 33539064504349) (lf 139103053766813) (lf 3178765)) (node (node (lf 88859811120685952419553286) (lf 119861129461846) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 4765294659) (lf 1892455) (lf 3359031))) (node (node (node (lf 9961593105864873607174) (lf 3506535) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819243183) (lf 6376005711) (lf 17114718383)) (node (node (lf 1253401) (lf 10200743943) (lf 1253401) (lf 1253401)) (lf 855785096552530070) (lf 1540282755446358086) (lf 141304224522429)) (node (node (lf 12819095707) (lf 136350717116456) (lf 12819095707) (lf 12819095707)) (lf 139100906021021) (lf 8523604047) (lf 3227925)) (node (node (lf 26940786663433) (lf 138553901154406) (lf 26940786663433) (lf 26940786663433)) (lf 55530505183301) (lf 66527500755045) (lf 3408193))) (node (node (node (lf 1712273) (lf 3424627) (lf 1712273) (lf 1712273)) (lf 797232803100295312) (lf 14966972615) (lf 17248886993)) (node (node (lf 7969822186296669536392) (lf 11274616849) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 1116994424628740248) (lf 999917878962077846) (lf 141304358756543)) (node (node (lf 1368229) (lf 116560447045686) (lf 1368229) (lf 1368229)) (lf 8523341871) (lf 1144036915530088654) (lf 3244315)) (node (lf 8560118005452542083208) (lf 56630687899719) (lf 16712016101) (lf 3490121))))) (node (node (node (node (node (lf 155655) (lf 3260747) (lf 155655) (lf 155655)) (lf 163830319906859) (lf 98531217785703672605851654) (lf 16040960203)) (node (node (lf 1812127763) (lf 3375481) (lf 1812127763) (lf 1812127763)) (lf 3959873587) (lf 5436465225) (lf 1153052362329948336)) (node (node (lf 50031738740763) (lf 12215001142) (lf 50031738740763) (lf 50031738740763)) (lf 33539064487963) (lf 136903762026649) (lf 1153061708313116862)) (node (node (lf 1466539) (lf 136351656640566) (lf 1466539) (lf 1466539)) (lf 69823216705583) (lf 6376005665) (lf 3309861))) (node (node (node (lf 79791760605864921497911300) (lf 3490135) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7315267629) (lf 50032947060803) (lf 1941677)) (node (node (lf 83418980840616371454885892) (lf 3539325) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1387137825643986964) (lf 14698602707) (lf 25233924200)) (node (node (lf 4093878293) (lf 16644186232) (lf 4093878293) (lf 4093878293)) (lf 855787295844221098) (lf 122610245001371) (lf 3350935)) (node (node (lf 125905692598437) (lf 15435874376) (lf 125905692598437) (lf 125905692598437)) (lf 1144019320927797406) (lf 13134568226422340206628) (lf 3178801))) (node (node (node (lf 1679517) (lf 3309923) (lf 1679517) (lf 1679517)) (lf 3288719403) (lf 15906480331) (lf 1648386740300070958)) (node (node (lf 47832447049751) (lf 589829) (lf 47832447049751) (lf 47832447049751)) (lf 11437260579116744491030) (lf 990910679573217476) (lf 8523833403)) (node (node (lf 2080595991) (lf 138548666662936) (lf 2080595991) (lf 2080595991)) (lf 4094074909) (lf 1135028616763703452) (lf 3326221)) (node (node (lf 100617059377319) (lf 139652339056726) (lf 100617059377319) (lf 100617059377319)) (lf 5570617411) (lf 61029808136231) (lf 3522871))) (node (node (node (lf 1695903) (lf 3309933) (lf 1695903) (lf 1695903)) (lf 12819226791) (lf 6375989319) (lf 17114718383)) (node (node (lf 1261025489527685128) (lf 589831) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 101717107974297) (lf 12617996332616565440534) (lf 139104060407996)) (node (node (lf 8191210140627843104918) (lf 12080185396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1135011022429913244) (lf 69825364451359) (lf 3211543)) (node (lf 10920940892388331929636) (lf 97926681115943859833552900) (lf 57731273269289) (lf 3547567)))) (node (node (node (node (lf 73733) (lf 3211601) (lf 73733) (lf 73733)) (lf 12550774955) (lf 15436792007) (lf 15973843114)) (node (node (lf 82814444134824463330082835) (lf 3473785) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12550840499) (lf 1728595) (lf 1007699)) (node (node (lf 120407194837147) (lf 1187912) (lf 120407194837147) (lf 120407194837147)) (lf 94905178124558541550665770) (lf 136354006204568) (lf 17249067257)) (node (node (lf 55528357437477) (lf 116560715481146) (lf 55528357437477) (lf 55528357437477)) (lf 96114251522628260181950494) (lf 193520355377184) (lf 3309863))) (node (node (node (lf 368657) (lf 3440987) (lf 368657) (lf 368657)) (lf 11879686315) (lf 14698537163) (lf 16980484301)) (node (node (lf 117110136316053) (lf 3441023) (lf 117110136316053) (lf 117110136316053)) (lf 103916265447589) (lf 186922681647172) (lf 141303956185273)) (node (node (lf 10805813397) (lf 17046839422) (lf 10805813397) (lf 10805813397)) (lf 855786745484361882) (lf 999920078253801626) (lf 3514795)) (node (node (lf 1368103) (lf 117661971955796) (lf 1368103) (lf 1368103)) (lf 4094042145) (lf 130307766132933) (lf 3309873))) (node (node (node (lf 385041) (lf 3457381) (lf 385041) (lf 385041)) (lf 4228243499) (lf 14832738501) (lf 2089199)) (node (node (lf 100615985504407) (lf 15301640197) (lf 100615985504407) (lf 100615985504407)) (lf 1396149973036613654) (lf 990909030104334484) (lf 208915598884972)) (node (node (lf 6375596055) (lf 102265856147496) (lf 6375596055) (lf 6375596055)) (lf 68723570810925) (lf 6376087639) (lf 3260687)) (node (node (lf 15503581351) (lf 138553095848026) (lf 15503581351) (lf 15503581351)) (lf 1613893) (lf 13208364209916567142438) (lf 3522875))) (node (node (node (lf 139273) (lf 3244399) (lf 139273) (lf 139273)) (lf 1450033) (lf 14027448523) (lf 17248936173)) (node (node (lf 119309428007063) (lf 15301640199) (lf 119309428007063) (lf 119309428007063)) (lf 136901614297241) (lf 122610110881991) (lf 69827243532351)) (node (node (lf 270367) (lf 125356405981236) (lf 270367) (lf 270367)) (lf 4228341815) (lf 122610245099727) (lf 3408153)) (node (lf 128104447402149) (lf 15302557893) (lf 66527500509225) (lf 3227973)))) (node (node (node (node (lf 73735) (lf 3424597) (lf 73735) (lf 73735)) (lf 1532075) (lf 44535120453641) (lf 1941613)) (node (node (lf 46731190509587) (lf 3219847) (lf 46731190509587) (lf 46731190509587)) (lf 1532083) (lf 5704933395) (lf 679987)) (node (node (lf 119857371906203) (lf 14362484822) (lf 119857371906203) (lf 119857371906203)) (lf 94905178124557991190806554) (lf 12765696389844702937114) (lf 3187075)) (node (node (lf 10773348923201055662084) (lf 126456320278586) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 140200551866543) (lf 6913024067) (lf 3457321))) (node (node (node (lf 368669) (lf 3375457) (lf 368669) (lf 368669)) (lf 11879686309) (lf 5167996997) (lf 15906676909)) (node (node (lf 116560313417877) (lf 57349) (lf 116560313417877) (lf 116560313417877)) (lf 846777897163571348) (lf 186922681532436) (lf 140754200363192)) (node (node (lf 14832345237) (lf 102264782405656) (lf 14832345237) (lf 14832345237)) (lf 4094124061) (lf 139103053766869) (lf 3211529)) (node (node (lf 56628540203047) (lf 136353669906516) (lf 56628540203047) (lf 56628540203047)) (lf 1441185969645944864) (lf 127558718357668) (lf 3473717))) (node (node (node (lf 385055) (lf 3408231) (lf 385055) (lf 385055)) (lf 7449600047) (lf 1695823) (lf 16040911055)) (node (node (lf 100066162573463) (lf 17046683653) (lf 100066162573463) (lf 100066162573463)) (lf 105015777091735) (lf 52232641470487) (lf 208915598770236)) (node (node (lf 12819112095) (lf 119858042454056) (lf 12819112095) (lf 12819112095)) (lf 103916399665309) (lf 6376054863) (lf 3490067)) (node (node (lf 1384489) (lf 138553766936676) (lf 1384489) (lf 1384489)) (lf 55530505150531) (lf 127558852591782) (lf 3277119))) (node (node (node (lf 1187977) (lf 3482023) (lf 1187977) (lf 1187977)) (lf 11215841098488869093392) (lf 13893198023) (lf 17248919785)) (node (node (lf 6789122479188201341064) (lf 17046683655) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614182553) (lf 999917878962176198) (lf 1720444884831944766)) (node (node (lf 270361) (lf 139650057355316) (lf 270361) (lf 270361)) (lf 4228309039) (lf 140202699612319) (lf 3522841)) (node (lf 128105521160329) (lf 56629748359235) (lf 16712016103) (lf 3408201)))) (node (node (node (node (lf 1122313) (lf 3359063) (lf 1122313) (lf 1122313)) (lf 4094009387) (lf 12101532526851584983048) (lf 1639378441399271468)) (node (node (lf 46732801155093) (lf 3416479) (lf 46732801155093) (lf 46732801155093)) (lf 29140480991253) (lf 6107586627) (lf 2039929)) (node (node (lf 1946378261) (lf 15302008932) (lf 1946378261) (lf 1946378261)) (lf 103916399648939) (lf 122610379350219) (lf 3260675)) (node (node (lf 12148121765) (lf 14227767368) (lf 12148121765) (lf 12148121765)) (lf 860289795624386718) (lf 59930162520133) (lf 3195179))) (node (node (node (lf 1286289) (lf 3490145) (lf 1286289) (lf 1286289)) (lf 15906218149) (lf 7315497029) (lf 139104127590573)) (node (node (lf 30238650343447) (lf 11274616837) (lf 30238650343447) (lf 30238650343447)) (lf 1499191) (lf 121510330785941) (lf 8523849851)) (node (node (lf 2214846491) (lf 119856968712216) (lf 2214846491) (lf 2214846491)) (lf 68723570860085) (lf 139103053717709) (lf 3195149)) (node (node (lf 10847144912193109417990) (lf 125358687682646) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 5033730115) (lf 61029942616163) (lf 3408183))) (node (node (node (lf 1302673) (lf 3539303) (lf 1302673) (lf 1302673)) (lf 16040468655) (lf 7449747535) (lf 17114718439)) (node (node (lf 18143619768341) (lf 11274616839) (lf 18143619768341) (lf 18143619768341)) (lf 828762948696850582) (lf 12617996332616565440534) (lf 139104127525053)) (node (node (lf 14966579355) (lf 138549740404776) (lf 14966579355) (lf 14966579355)) (lf 139100905971885) (lf 8523603999) (lf 3277077)) (node (node (lf 26940786647049) (lf 139653412798566) (lf 26940786647049) (lf 26940786647049)) (lf 55531042054213) (lf 57731273498697) (lf 3440961))) (node (node (node (lf 1543675923) (lf 3473779) (lf 1543675923) (lf 1543675923)) (lf 1466419) (lf 16040714439) (lf 17248886961)) (node (node (lf 7969822190145161576584) (lf 11275477032) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1116994424628641944) (lf 999917328870719638) (lf 140203773386943)) (node (node (lf 1400997) (lf 117659958689846) (lf 1400997) (lf 1400997)) (lf 8523341855) (lf 1004422578034032798) (lf 3277083)) (node (lf 8560118009301034123400) (lf 47834057990211) (lf 15638241449) (lf 3539273))))) (node (node (node (node (node (lf 548871) (lf 3342667) (lf 548871) (lf 548871)) (lf 11745468587) (lf 127008023109831) (lf 15906463915)) (node (node (lf 3422740499) (lf 3408249) (lf 3422740499) (lf 3422740499)) (lf 3691405331) (lf 5436448841) (lf 1153052362061512880)) (node (node (lf 50031738707987) (lf 12482723857) (lf 50031738707987) (lf 50031738707987)) (lf 67624059232283) (lf 136354006221012) (lf 140203706269886)) (node (node (lf 97867944738980) (lf 138550679928886) (lf 97867944738980) (lf 97867944738980)) (lf 69823216705567) (lf 23623090256) (lf 3162407))) (node (node (node (lf 10201727113) (lf 3539287) (lf 10201727113) (lf 10201727113)) (lf 4094009381) (lf 1486230763086635074) (lf 16980484325)) (node (node (lf 83418980840616371656237060) (lf 3359103) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 11363464594523139899412) (lf 119861130461395) (lf 25233924200)) (node (node (lf 10537361557) (lf 16912449553) (lf 10537361557) (lf 10537361557)) (lf 855787295844221082) (lf 120410684874907) (lf 3416479)) (node (node (lf 125906229469349) (lf 16643981384) (lf 125906229469349) (lf 125906229469349)) (lf 4228358193) (lf 13134550210374361710628) (lf 3211569))) (node (node (node (lf 1679533) (lf 3375461) (lf 1679533) (lf 1679533)) (lf 3288719399) (lf 14027432133) (lf 1648378493358686254)) (node (node (lf 84022336846697872777953286) (lf 14227767301) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1396149973036711974) (lf 8117540287063797563540) (lf 8255135803)) (node (node (lf 4228112411) (lf 139648178307096) (lf 4228112411) (lf 4228112411)) (lf 8389107765) (lf 1135028616763637916) (lf 3162383)) (node (node (lf 127005338443943) (lf 125358956118106) (lf 127005338443943) (lf 127005338443943)) (lf 6644359235) (lf 13208364209916567371846) (lf 3359035))) (node (node (node (lf 1695919) (lf 3342701) (lf 1695919) (lf 1695919)) (lf 16040452263) (lf 7449731143) (lf 140203773452495)) (node (node (lf 1261025489527668744) (lf 14227767303) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 136901614297269) (lf 122610110882003) (lf 2089087)) (node (node (lf 1318945) (lf 116560312827956) (lf 1318945) (lf 1318945)) (lf 1135011022429847708) (lf 69825364418639) (lf 3227927)) (node (lf 10920940888539839889416) (lf 125908377247941) (lf 66527500738633) (lf 3391811)))) (node (node (node (node (lf 172037) (lf 3342673) (lf 172037) (lf 172037)) (lf 12550791339) (lf 44535120453701) (lf 130857723052202)) (node (node (lf 1220629) (lf 3506553) (lf 1220629) (lf 1220629)) (lf 1482931) (lf 5839167571) (lf 1007667)) (node (node (lf 120409073885339) (lf 14227767313) (lf 120409073885339) (lf 120409073885339)) (lf 94905178124558541550665754) (lf 1794139) (lf 17249050873)) (node (node (lf 55528894308389) (lf 117660227125306) (lf 55528894308389) (lf 55528894308389)) (lf 105015911309487) (lf 23622975520) (lf 3375401))) (node (node (node (lf 630801) (lf 3490139) (lf 630801) (lf 630801)) (lf 11611234469) (lf 119860593524939) (lf 16980484269)) (node (node (lf 117110136348821) (lf 3473791) (lf 117110136348821) (lf 117110136348821)) (lf 103916265447573) (lf 186922681647124) (lf 141303956054201)) (node (node (lf 12684894365) (lf 92369177608216) (lf 12684894365) (lf 12684894365)) (lf 1548349) (lf 990912328639266970) (lf 3547567)) (node (node (lf 30239724216359) (lf 119860995244116) (lf 30239724216359) (lf 30239724216359)) (lf 1441185969645944864) (lf 128108474179749) (lf 3375413))) (node (node (node (lf 647185) (lf 3506533) (lf 647185) (lf 647185)) (lf 7449468971) (lf 15906480325) (lf 1958095)) (node (node (lf 118208171548823) (lf 15435874309) (lf 118208171548823) (lf 118208171548823)) (lf 11437260579116744491030) (lf 990910679573102740) (lf 1711436586065690684)) (node (node (lf 6375858207) (lf 11274879016) (lf 6375858207) (lf 6375858207)) (lf 68723570810909) (lf 6376087631) (lf 3293455)) (node (node (lf 15503646887) (lf 139652607492186) (lf 15503646887) (lf 15503646887)) (lf 46734143692867) (lf 130857454854342) (lf 3178813))) (node (node (node (lf 270353) (lf 3285391) (lf 270353) (lf 270353)) (lf 3288719405) (lf 14027448519) (lf 16040960177)) (node (node (lf 119307280490633) (lf 15435874311) (lf 119307280490633) (lf 119307280490633)) (lf 101716973658265) (lf 122610110881943) (lf 69826438225983)) (node (node (lf 2214830105) (lf 126455917625396) (lf 2214830105) (lf 2214830105)) (lf 4228341807) (lf 140202699612375) (lf 3424537)) (node (lf 128104447402121) (lf 125358554316997) (lf 15638257893) (lf 3342661)))) (node (node (node (node (lf 188423) (lf 3473749) (lf 188423) (lf 188423)) (lf 1417261) (lf 44535120437257) (lf 68726792429645)) (node (node (lf 46732801122323) (lf 3309947) (lf 46732801122323) (lf 46732801122323)) (lf 1482805) (lf 6107619411) (lf 1666398938913718322)) (node (node (lf 119859250954395) (lf 14630469649) (lf 119859250954395) (lf 119859250954395)) (lf 105016045559987) (lf 12765696388194831515674) (lf 3195139)) (node (node (lf 11611218085) (lf 136351925076026) (lf 11611218085) (lf 11611218085)) (lf 140200551866527) (lf 1594330349893869634) (lf 3506473))) (node (node (node (lf 630813) (lf 3408225) (lf 630813) (lf 630813)) (lf 12685025453) (lf 7315497035) (lf 16980484301)) (node (node (lf 1237015) (lf 139269) (lf 1237015) (lf 1237015)) (lf 828761849185206420) (lf 119311307530437) (lf 140754200232120)) (node (node (lf 14832607389) (lf 10201137176) (lf 14832607389) (lf 14832607389)) (lf 8389107771) (lf 121510733455517) (lf 3227913)) (node (node (lf 10846928735012546469894) (lf 138552693194836) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 175926021586976) (lf 129757741613220) (lf 3506485))) (node (node (node (lf 647199) (lf 3424615) (lf 647199) (lf 647199)) (lf 11879702699) (lf 5436465227) (lf 16040911023)) (node (node (lf 117658348617879) (lf 139271) (lf 117658348617879) (lf 117658348617879)) (lf 101717107859607) (lf 47834326425623) (lf 141304224653533)) (node (node (lf 14966595743) (lf 125355600674856) (lf 14966595743) (lf 14966595743)) (lf 139100906021045) (lf 8523604055) (lf 3178773)) (node (node (lf 26940786663461) (lf 139653278580836) (lf 26940786663461) (lf 26940786663461)) (lf 55531042021443) (lf 130857387475110) (lf 3350935))) (node (node (node (lf 1319057) (lf 3359091) (lf 1319057) (lf 1319057)) (lf 11879702697) (lf 14966972619) (lf 15906709713)) (node (node (lf 7969714099905612644488) (lf 10200743953) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 833265998702641304) (lf 999917878962176150) (lf 1720444884026638398)) (node (node (lf 88521290514576) (lf 102266795671606) (lf 88521290514576) (lf 88521290514576)) (lf 4228309023) (lf 140202699579599) (lf 3162395)) (node (lf 6789194545579406164104) (lf 47834058006599) (lf 15638257833) (lf 3424585)))) (node (node (node (node (lf 40134926082057) (lf 3408215) (lf 40134926082057) (lf 40134926082057)) (lf 7315234859) (lf 12101532530700077023240) (lf 1941733)) (node (node (lf 46732801187861) (lf 3441021) (lf 46732801187861) (lf 46732801187861)) (lf 33538661720085) (lf 6107586579) (lf 25233924200)) (node (node (lf 4093878299) (lf 15435874321) (lf 4093878299) (lf 4093878299)) (lf 103916399648923) (lf 122610379350171) (lf 3285391)) (node (node (lf 15369347237) (lf 14362001480) (lf 15369347237) (lf 15369347237)) (lf 1144019321196298414) (lf 55531981545509) (lf 3244331))) (node (node (node (lf 1417361) (lf 3514795) (lf 1417361) (lf 1417361)) (lf 15906349229) (lf 14027432139) (lf 1957999)) (node (node (lf 47830836387863) (lf 12080021509) (lf 47830836387863) (lf 47830836387863)) (lf 34638307680279) (lf 121510599237829) (lf 8389615707)) (node (node (lf 2214846487) (lf 125354526933016) (lf 2214846487) (lf 2214846487)) (lf 68723570860077) (lf 139103053717661) (lf 3244301)) (node (node (lf 11745435815) (lf 126458199326806) (lf 11745435815) (lf 11745435815)) (lf 5570601027) (lf 61029808365639) (lf 3424567))) (node (node (node (lf 1433745) (lf 3178861) (lf 1433745) (lf 1433745)) (lf 11745452199) (lf 5302214727) (lf 16040911055)) (node (node (lf 13745439023113) (lf 12080021511) (lf 13745439023113) (lf 13745439023113)) (lf 855785096552431766) (lf 1540282755446358038) (lf 140754468831452)) (node (node (lf 12819095703) (lf 139649252048936) (lf 12819095703) (lf 12819095703)) (lf 139100905971869) (lf 69825364451415) (lf 3293461)) (node (node (lf 57727649128485) (lf 138555109113976) (lf 57727649128485) (lf 57727649128485)) (lf 55531042086981) (lf 57731273498665) (lf 3473729))) (node (node (node (lf 1812111379) (lf 3506547) (lf 1812111379) (lf 1812111379)) (lf 3691421747) (lf 16040845519) (lf 1153052362330144976)) (node (node (lf 7969822190145161560200) (lf 12080021521) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1116994424494424216) (lf 136903762043093) (lf 140754603065566)) (node (node (lf 1466533) (lf 119858981978166) (lf 1466533) (lf 1466533)) (lf 34638576148527) (lf 1144036915530088606) (lf 3408159)) (node (lf 8560118009301034107016) (lf 56630687883331) (lf 136904835899561) (lf 3162443))))) (node (node (node (node (node (lf 548883) (lf 3440975) (lf 548883) (lf 548883)) (lf 12550774955) (lf 14362984647) (lf 16040681643)) (node (node (lf 5570224147) (lf 3424633) (lf 5570224147) (lf 5570224147)) (lf 3959840787) (lf 12396576851988690042896) (lf 1153051262549885104)) (node (node (lf 10404224882845128286226) (lf 12483436602) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 34638576115739) (lf 119311374647448) (lf 141304359002361)) (node (node (lf 1351717) (lf 139650191573046) (lf 1351717) (lf 1351717)) (lf 69823216672815) (lf 23623090208) (lf 3211559))) (node (node (node (lf 11275468937) (lf 3359067) (lf 11275468937) (lf 11275468937)) (lf 7315234853) (lf 1486237360290627659) (lf 15906676941)) (node (node (lf 99516339658901) (lf 3383707) (lf 99516339658901) (lf 99516339658901)) (lf 1387141674136010772) (lf 1744981) (lf 25233924200)) (node (node (lf 12684861595) (lf 16912621692) (lf 12684861595) (lf 12684861595)) (lf 855787295844155546) (lf 999920078253867210) (lf 3449251)) (node (node (lf 125906229502117) (lf 16912449608) (lf 125906229502117) (lf 125906229502117)) (lf 4228358177) (lf 13134568224772871192612) (lf 3244337))) (node (node (node (lf 112161730035856) (lf 3391845) (lf 112161730035856) (lf 112161730035856)) (lf 4228259887) (lf 14832771277) (lf 1648386740299874350)) (node (node (lf 84023517438318590189256710) (lf 14362001413) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1396149973036711958) (lf 990910679573217428) (lf 13946306041455445753914)) (node (node (lf 6375596059) (lf 98967321215016) (lf 6375596059) (lf 6375596059)) (lf 8389107757) (lf 1135028616360984732) (lf 3211535)) (node (node (lf 127005875314855) (lf 126458467762266) (lf 127005875314855) (lf 127005875314855)) (lf 6644392003) (lf 13208364209916567371814) (lf 3391803))) (node (node (node (lf 113261375897744) (lf 3162479) (lf 113261375897744) (lf 113261375897744)) (lf 16040583343) (lf 7449862223) (lf 140203773452463)) (node (node (lf 101715094462613) (lf 14362001415) (lf 101715094462613) (lf 101715094462613)) (lf 101717107875993) (lf 119311441748167) (lf 69827243663455)) (node (node (lf 2214846489) (lf 117659824472116) (lf 2214846489) (lf 2214846489)) (lf 1135011022027194524) (lf 69825364418591) (lf 3277079)) (node (lf 10920940892388331929608) (lf 14228750533) (lf 66527500738601) (lf 3490115)))) (node (node (node (node (lf 303109) (lf 3375445) (lf 303109) (lf 303109)) (lf 1433771) (lf 40136939708425) (lf 15839346858)) (node (node (lf 29138736029715) (lf 3539321) (lf 29138736029715) (lf 29138736029715)) (lf 12550856883) (lf 6107603027) (lf 811091)) (node (node (lf 120409073901723) (lf 14228267092) (lf 120409073901723) (lf 120409073901723)) (lf 94905178124558541550600218) (lf 12765696389844703002698) (lf 141304291885304)) (node (node (lf 55528894341157) (lf 119859250413626) (lf 55528894341157) (lf 55528894341157)) (lf 105015911309471) (lf 6913040483) (lf 3408169))) (node (node (node (lf 237573) (lf 3277151) (lf 237573) (lf 237573)) (lf 12684992683) (lf 1679437) (lf 16980484325)) (node (node (lf 98966516727957) (lf 3506559) (lf 98966516727957) (lf 98966516727957)) (lf 103915996881045) (lf 1531270608053633044) (lf 136904835801273)) (node (node (lf 14832378013) (lf 98966247473176) (lf 14832378013) (lf 14832378013)) (lf 4094124085) (lf 999919527894007962) (lf 3383707)) (node (node (lf 56628003282983) (lf 125358553464916) (lf 56628003282983) (lf 56628003282983)) (lf 175926021685296) (lf 129757943210180) (lf 3391797))) (node (node (node (lf 385031) (lf 3539301) (lf 385031) (lf 385031)) (lf 4228243495) (lf 15906611405) (lf 1958063)) (node (node (lf 118209782161559) (lf 16643981317) (lf 118209782161559) (lf 118209782161559)) (lf 101717107957911) (lf 1761367) (lf 208915598884924)) (node (node (lf 86441664369572614550798358) (lf 116559507521576) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 95509714816837451367415836) (lf 8523604059) (lf 3326223)) (node (node (lf 127005875364007) (lf 126459138850916) (lf 127005875364007) (lf 127005875364007)) (lf 55530236715075) (lf 130857454854310) (lf 3277117))) (node (node (node (lf 401425) (lf 3309935) (lf 401425) (lf 401425)) (lf 3288719401) (lf 14966989007) (lf 17248936169)) (node (node (lf 119309428007061) (lf 16643981319) (lf 119309428007061) (lf 119309428007061)) (lf 136901614280873) (lf 122609976631447) (lf 1720444884832075870)) (node (node (lf 2214830105) (lf 136351522422836) (lf 2214830105) (lf 2214830105)) (lf 4228341791) (lf 122610245099679) (lf 3473689)) (node (lf 101716705222821) (lf 1630279) (lf 136904835916005) (lf 3342663)))) (node (node (node (node (lf 319495) (lf 3490133) (lf 319495) (lf 319495)) (lf 3288703019) (lf 12101532530700077023300) (lf 68726792429613)) (node (node (lf 29139004497941) (lf 3375485) (lf 29139004497941) (lf 29139004497941)) (lf 33538661834789) (lf 5839151171) (lf 1728691)) (node (node (lf 1286173) (lf 14630920282) (lf 1286173) (lf 1286173)) (lf 105016045559979) (lf 104576584825607806998102042) (lf 3219847)) (node (node (lf 12148088997) (lf 138550948364346) (lf 12148088997) (lf 12148088997)) (lf 140200551833775) (lf 1876069) (lf 3522857))) (node (node (node (lf 630829) (lf 3440993) (lf 630829) (lf 630829)) (lf 15906250925) (lf 5436448837) (lf 16980484269)) (node (node (lf 30238247673875) (lf 1187845) (lf 30238247673875) (lf 30238247673875)) (lf 846776247694688404) (lf 119311307530389) (lf 136904768684216)) (node (node (lf 8117414157133615939732) (lf 116558433779736) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064504365) (lf 139103053766861) (lf 3326217)) (node (node (lf 10847144907794660253702) (lf 139652204838996) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 175925887369248) (lf 1062977070777794724) (lf 3522869))) (node (node (node (lf 647215) (lf 3457383) (lf 647215) (lf 647215)) (lf 11879702695) (lf 5436465223) (lf 17114718415)) (node (node (lf 117659959279767) (lf 1187847) (lf 117659959279767) (lf 117659959279767)) (lf 855785096552530086) (lf 52232641372183) (lf 141304224653501)) (node (node (lf 10671579287) (lf 126455112319016) (lf 10671579287) (lf 10671579287)) (lf 139100906021037) (lf 6376054815) (lf 3195157)) (node (node (lf 22542605918217) (lf 136354877866086) (lf 22542605918217) (lf 22542605918217)) (lf 46734412161093) (lf 1908841) (lf 3375425))) (node (node (node (lf 1450129) (lf 3391859) (lf 1450129) (lf 1450129)) (lf 11879686313) (lf 16040714443) (lf 17248919729)) (node (node (lf 7969822190145161576596) (lf 10201735192) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 1116994424628740264) (lf 972895731106496662) (lf 141304358887647)) (node (node (lf 88521290481808) (lf 12214403126) (lf 88521290481808) (lf 88521290481808)) (lf 8523341879) (lf 140202699579551) (lf 3195163)) (node (lf 8560081976655523119240) (lf 56630151028807) (lf 136904835915945) (lf 3457353)))) (node (node (node (node (lf 79790579942186610048679940) (lf 3424599) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3288703013) (lf 12101532530700077006856) (lf 2072813)) (node (node (lf 83417800140907063963435012) (lf 3473789) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1387141674136125476) (lf 14430150867) (lf 25233924200)) (node (node (lf 2214830101) (lf 15436226662) (lf 2214830101) (lf 2214830101)) (lf 105015911276715) (lf 121510733439179) (lf 3293443)) (node (node (lf 15369412773) (lf 14630469704) (lf 15369412773) (lf 15369412773)) (lf 1144019321196298398) (lf 59930430971941) (lf 3260715))) (node (node (node (lf 1679505) (lf 3539297) (lf 1679505) (lf 1679505)) (lf 8707709976289488486564) (lf 13758980293) (lf 69826438291535)) (node (node (lf 47832447000599) (lf 12214255621) (lf 47832447000599) (lf 47832447000599)) (lf 30239992635415) (lf 121510599237781) (lf 8389615675)) (node (node (lf 4228128799) (lf 126454038577176) (lf 4228128799) (lf 4228128799)) (lf 68723570860061) (lf 1135028616763703500) (lf 3260685)) (node (node (lf 12282306727) (lf 136353804124246) (lf 12282306727) (lf 12282306727)) (lf 6644342851) (lf 61029808365607) (lf 3473719))) (node (node (node (lf 1695889) (lf 3195245) (lf 1695889) (lf 1695889)) (lf 12819226795) (lf 6375989323) (lf 16040911023)) (node (node (lf 1261025489527685140) (lf 12214255623) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 855784546461073558) (lf 1540278906820018198) (lf 140754468831420)) (node (node (lf 14966579351) (lf 100067638165556) (lf 14966579351) (lf 14966579351)) (lf 851282596235411612) (lf 52232909938719) (lf 3326229)) (node (node (lf 57727112224777) (lf 139654620758136) (lf 57727112224777) (lf 57727112224777)) (lf 97926090784102505085681668) (lf 66527500755017) (lf 3506497))) (node (node (node (lf 3422724115) (lf 3539315) (lf 3422724115) (lf 3422724115)) (lf 3959857203) (lf 8781650092566125297862) (lf 1153052362330144944)) (node (node (lf 1269787) (lf 12080783412) (lf 1269787) (lf 1269787)) (lf 1531963) (lf 119311441764505) (lf 140754603065534)) (node (node (lf 1400999) (lf 125356540198966) (lf 1400999) (lf 1400999)) (lf 34638576148511) (lf 1144036915530023070) (lf 3178789)) (node (lf 1400875) (lf 56630687948871) (lf 16712016041) (lf 3195211))))))
set_option maxRecDepth 524288 in
private def p2454613 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x199437e4a7b801a002c5954a11805e050c00088b314220aec06487630e2e1ddc0838173016a233c53d836906022c045a488bc96972aac4194b49801e003400580e5054e2ccc3b54ad38dfe2b4c3804a7b919e00bc0a180011166284415d80c90ec61c5c3bb8109020e231c0b98a7a968f098c0334b458e4e20da50fca1f114929ee008800d001603943b5876d0e4a1c9c3d788110fb620dc54688bd168a2cfc27e8a7a968b0ec419a88d10e0e234c5a1c54f0b0d2d062f986b0967f0b9435a4b3d96661f6259dc7710e5622343504b398ab22cde2c58b3588b61bba599c89b0f5d2cc62ef86a2908f226c4234b2f94061e32596c8cf16571a84072888d165320f43b84a119422231a593c7b9114e1f5a58dc727110d2c6644887749513221c44487da949b17cc2ff88cd036222ea508c8bf02e602d4008800d001603943b4876b0ee21cbc392872b0f722294408888d14220da454486a1119e293446986f3058a15243498b18949b0da416288b7002200343498283095e23044628a4d0aea298a544c3690eda1c9c3ed87690e5e22940a182bf151223441b488b7005e22d400088b307620ed419a82451182041c3bb87170e8e01642298a4d11a62c5e37984670de12a263b8872b111a1db439387db0ed61c9440887690e5e2294008800d16361a844678a8909fa2c5625988c494231dc4395888d0eda1c9c3ed876b0e4a20443b4872f114a1ee40a180ff016a00440068b171422234458a8b270eda1c9c3ed876b0e4a1ebc45b800f001a2c9415388bd07620dac460828b0dfe1c04195826115b92c5605a8011001a2c54593c8d306ee1bcc16286a10a921a4c4678b19895e298c4624b158d421c2c4674a1181fe2c5450888d306ee0b1413d827d050622f458688c0962b2c5446983770de20ed41248b18962f050c1608b1711a21db439387db01fe0ec4592c32d068a0cd445e88c116470a2c1924b178ee21cac446876d0e4e1f6c3b4872f114a00bc45a800111662c6c50888d3076a1bcc3788245162d2c8602c81090e8e2c7e449877695131dac39287af001e003435a86b1163a22ec1778a88963b06c42f988cc942322dc37f87010aee284258dc3b5048a2c6458a88d2963300bc45a800111661bcc3788b1788ce01643a387170eee153c0844b158e0e1a844674a91805e00045484b1196221eb2556c6a1155a1bca589c4d908ca1bba588c72f114a1bca587c6bf0d7623041c888d2961b0d541924b05802200345824b0b883622ec1fc81c711992c2633086fc960f0f940234b05891a12ba581c4af11892c0614482e505b12bfe19a86ce95fb1ecc0f28afb8e521e4a57cc63b008d2bde32886fe95eb1a8c579c6cf15e32214577c89b11312bb639288990d9d2bae27e86b695d313f435a4a798022003453c4ae7893e13da572ca030f592b8e2a786f295c3152427a4a839506079254bca970f252b7e56c87b895bb15d42bb806695b72b2c14f4ad98e5e2b5e44186a095ab192c37e47b78e5a1eda569c5770cb2019a568cac910212b3e39788a50de12b361518acb8f5e2b263928ac7910a1a82562caad0d412b0e351888511361ebc1514ac18e56205a55fc4af157b212c439881495770a8c55cc817156f20f43da4ab58fe62ace44d881095630bbc35b4aaf946a1eca542ca8508352ab64418aab914e2292552c58f15492aa62e28aa794da220a552c011001e2a8e2d28aa1948e1a8a54fc56d09f52a7638e810895370fdc2e24a998b1e169254bc87311151e66389879904051e264408788952b0cbc1854a938c92173a548c1070d8a04223e2c72f0f892a3e39788830d452a3613f8a8b801e00341514a8395061e4a544c2a311792a1e2f786b08ff31cac3fc4a858fee2a0e394888b0d452a0631286de94ff0ffc26c84670b8929f640f8889115529ee4628a79891e12ba53bc6510d092916351879f948a1eba38ec77b0e3a1e7c1014a7585120b9416d4a738ef629c6436879e94df09fc19d829e94db229c4284a6b8896011a534c3db0b49299e2c785a294cb04d42a28441089e183a527c441149d298e24f84fd09e9298613e88a511561cbc39387ad0fae1ef415083b101b60b1a52fc5b30b621134319804694bb16cc2d8844d07cd295623d8a5494b7084c3084a59838217dc2e94a578c92184252ac26700cd294e38586fc94a3229c3c64a4f88861b7218ec697063a14a2526c3950726019a525c65714931c2437e4a47908e291644d88849487030c06089f694831efc51fc87310ad28f604684ac9477061c2da4a39872a15dc3824a37811a0a8a51ac729109528ce05f82c694631a2c517c3db095528b60d882c4945713742568a29943e206a513c64b0dfd289638a800894471c9440884ac944302542564a1f8e5e203a50ec72f10361362504c009031e282250dc537008d28661ac89fe942f182c308823d0886011a50ac2630309284e0d5818703092846331866100cd283e3a3873b80721c5c39d47118e220022506c09d14170024504c0390e22224439c4a07858a28164418a03914e1ee2500c745112220224ffc62d0c56011a4fec42b0ae2149a4fdc3810de127e61a286cc93ef06cc4fac00900b21c54449874693e71d1c02c49f18d9627be393889c93db21d4453888293d7033c27b49e9838e174a4f3c1970569279605584c893c70494088805b008d) (q (ReplayFast.packedGroup 6 0xb225f6c27d058d2fae0b5837507692fa617781fc97cf025c1504be5865e0ec25f1c1ab0b8d2f8613f832f053d29de03c80770e1229da5efc73900712f762b6891293e327c44434bdb891a2f6604d84ac8e2717941ed85a08e231c4c3884bd787f213625eac09b05412f4e1ed85a1157a12aa5e8c0590c8a1d34418886e979f2abc2d143ed91221ff21b1c43f07d90d861b1804106c10b560bc82d505692f36250852897971b8436f853d13fd2f262c7864913ad2f1e35d86cf112e1cbc45289fa978b071c0fd4bc3889211142d74bc18caa072c2e74bbf949e10b25d0c40517412ef622583e69777194448f4bb9935217a44ea4bb7803a03925dac9c309fa26da5d9cbb1134617a44ab4bb18bb617744a64a1b8a72286a573c4ff15cd2ebe32485cc975b1b043794acd959a22fa5d5c6c116f12ea64088725106a161a5d3c1bf05b52e964558ba396361a723fbc8730fed2e8632985cc973f184c2d74b9d89422e6e1458698973306ac2ea4b9796de2c125cac1cd05b52e4e2e7836b03560b125c8c38116492e3e12483b4971b2acc4424b6f902e1a7c395888c963b08e40234b038dc21b7c425c53913fd00c601888cf000222e45b7868d001e0034581884b171622f415187af0e4a1ad43c782eb05e622fc58e88ba97170bc435a4b038d1a1a2c008800f001a2e2445e82a30f6a1cac358881716052e2617886b29607140c5814b6f919e00c438588d30d762dba5c3c1ab05b5212e2818501118a231c4258b0497072aac44b4b758a021ada3c9cb750b9100c646780310f2522d61968a808f27000445c8793117a2e0c4638b870d661ad445a884b902a1ca44258b70970f003c00682eb05e622fc45d827d05461ebc3da87250e561e3c40b8b1d0d6222d628188b4970b192c5294b83800222e428086b5000222e42808793117a003c00682eb05e622fc45d827d05461ebc392878f0d622c76007800b0bae2c725c0c72f114a2c925bfc55516f100c64678793117a1c34468834500612df645388448063003c006803096f70d143674b7986ee1bca5bbc555164a2d9e53e84d89533222440f4a4d9452136250fc8a710351e4e526800111720bc405a8a1f0d661ad428188c5160a204440a87250e522d9c3c988be943f2a645268a1f016a2ddc59288a50e5e21145b84a1f9532000445c82f1016a2ddc35b8503118a2c1450f8b24963b2c740f24b7786d20ddc58088be95331c2c4694a4d918e000445c82f10a021adc05a8a4d117e29d40d58a9896eb29b44224a998bae003c00585ff153222ea5b8c5d70be617e45b6cb6d119929362ff88bb0bae003c0058a4d153317cc2fc81e5119a2a644654b6d8602232a5b2c1a50bf616c25a4c61f0db92cd61fc85c4962b128434c4acd801e003413e8acc961f06942fd8b0b8c3a16c23b8c45916691d3e008800d0965000600088cf001a002c350888d0e561dc45a7472380b21c8c3a74001816a2c5405f8001117e2c2c45e868d001e00340058b4896172c3c006800b16ca1e4e3c987f716152c3e346800f001a002c58788bd16930a8c5b687ae961f2c045878b6e83d70cec1864001816a2c5405f88bf000207ac0b98011001a002c07287690ed61dbc39787250e52209c40887930fee2c2c45e8b4916e20cb446886e10966231429988c916e712542a5851096e30d145a441eb917e07ac356817300160034072876d0e4e1f6c3b4872f114a2dc458082d9117a0a3c5a4832f11812dc61b483b1164a234c383839111a20cd446041eb82e6002c00680e50ede1ca43c9876d0e4e1f6c45f81eb117a2d241a28b6f8e1a23420f5c00f00162c0453a828905ca0da40d586b70762175c19681e5056207ac45d4b6d8e4a1dac5a74b6b9022226c41a4b698d2612ba5b3c78f001e002c2eb8a4d03ca17fc45d4b658e521dbc5a74b15918e02d4008800d001605cc072876b0eda1c943938811106e2d945318b1496cb15242c34b6384fa0a8a5b0c2e50d6d2d3e0b980e4965b0d543714a99969e0c02548c631008d284644781e50f2f1cb43cb47918c3a1a023bac63f0ddd0c16444879080630a9c017cb5f0d9d000605a800d0016050c0b98001142202fc45f8b2d15221dd438987cd01fe1a34018802f001e003400580e50ed61db439287270f5e1f6c15188bd16020da41d8832d060a23041a78b510d76234a508c173001a002c5968001118e05cc05a8a1094f72afc5344a118d160044006800b01ca1dac3928811095e231453185490eda1c9c41b8586800305cc0008a7b119d0c06008800f153100060b98a11017e22fc05a800106d22c0418088bc96bf27bc3d8430186d203fc5a4832d060223045aec28f0649000650880bf117e05cc0a180b500012d6e4f7881296b3163c2e24b5787f22d4e2c785c8916b2c14462400181b2003400580e50ed21db43b7872f0e4e1ca445287db0f261fdc45a8b0b117a2d240008b5311a52d560e385ce96170044007800b14ea0b940d586b30bae079458588c296a7133c07f832d16a2230419a832f11a222f414482e5167e1b8415984bf0a0d2d46147839106490006005800d01ca1da439788a50eda1c9c3ed800107692c962aa86f2916b03fc1d883b50002234c38388d1164a0cd41c888c0800300bc45a800111661bcc37885650aba09245904b4f908e1e3a508c17314f628425a6c5751657) (ReplayFast.packedGroup 6 0x146402f805b097e1bdc385857b1246128428d86a1110a1c9444c872915fe2e6c4834aff8d7e2bfa394c92711fe0d1466c86d28e4f1afc5bd44bf99ba249c66d807900ee00f401d8729120633ac4918cdf0bae17cc2fc85ff123e246c47d858f097e339444e87271092192c37f86830722184c1b28b7d0b4623fc0c38c20897f146466e8927065a0d1447f82e5167e0a2425f82b299bf01e403b8cde99d7249c325807900ee1a1462988850e4a22646728335120e33a61c886fe8e53146428e891319b63374493807900ee1ca4491864b0d0a1a0c6298613110a1c9444c8ce50d960d1419a86bd11fe241c5ce89168e53192c394472f943e20ca394c92700f201dc34286830bae17cc2fc85ff0c26247c48d88fb121606c42c783f90dfe17241b4885110ae1cbc39488970f7e1b2c673c68d0589339603c807719c61b4a564cac91131338e309864b0d05338639288990d95337e325868499bb147428c805f00b614cc2bd4a518d2a0794528887499b7147402f805b0b01334e35d807900ee334a602c58f180933261a28cd0997b1b3c0c68cb191461edc14f451d999232c465e854900be016c2bf851d124e240c49586bb00ba016c1d18b79114a1cbc44b86cf065a0d1419a88ff1646241a66cc6130c11335e05580fc99a32e0c3674cc999a2332466ac6a11245334e34386850c2618f43658b830ddd33466588cbd124e332449586bb0a9201e403b8883110a1cbc39288a511321bbc365863d0c26333e387868293e327c434f4ccd866a241a665cba50ddd3326658892b197a249c28c854909fa330447b8cc90d6e1aec2ff88fb121600740b98587106620d441b872f0e4a1c9c45288990eda1bcc36780e306d20d1405a8b0111fd3326658892b197a249c35d854900be016c01e803b05ca0d9c47f83450d9e225c39788a50de60da41b88907051e15fc28e8324998f05cc1a28cc58b0e1b3c661caef1069330603a8073019e32fe17580fa997b146402f805b0a6615fa65dc2910d3132e61b482c4996f09f414f4cb5865a184c36f4cb386d21bfa64fc08d193d32c601d803f0ada1514657c70918892b9e0678ae6995b0e9c2c34cab85ee02ac17d4c9f879613225bec18d14cd2d765be87b88a3300fc01d851916ba15b42a04b5d945614644878549007e00ec49585410946146c28e8c9f16b9328e0c685a496bb01dc03c861f0d06192448f863d16ba328c39788a50dea0dc4654c377120e329e4818ca5851e1a62651c5d710662114441869d124617fc2fc890b11f6246c1ed858f0b0e16940b9818d11ee23fc650c5011715327e5ae861f0cde18225aec61f00f201dc64e863d0d0e1b643868923158a1bbc37a86c306d20ddc4838b5d1205327603c80770d0a1b543404c9b80f201dc3868c998be61a1264bc63d0ddd325630985a099272d1434e4c9198a223da647c09b054532360d885c699170bac47b4c89858a321e45587bd91121ef2642c8ab1907222442a4c8191fe2cfc4814c7f831a0a7c5578a6898fb22bc56084aa98f701e403b861f0d0d31e604d8ad195a212b263bc50f0dde108431e860898eb187c36f4c718e5e22945bc4a2b807e00ec2a345199456152428c850500ea01cc02d803b18e20a3414880b301ae03cc2834c718d5e05f46384c738c5e16c250ec3ef143931c64858913121e017c0c0840714ba174c48d8c5d123d31be411883d0f81146628c869898db207444d887698d706c447d4c699216317624683f914530f6c26c8a290955312e14486989457243c4898c5d124628ac2a4807500e6319c47b80f5011a312a633c1730d42161c5a2cb45110d317602f805b007e00ec62e85810e0e151a62ecc5d0d69319619686ce949b293461a4c5d9456243c489848d0a92017c02d803f007616042a3870718ba23fc59f82f1120623dc631c0bf02e61374630c81b0e5e317e419858698bb243c03a807300760a5462d88f7016603d262dc09b186a20464088725106a31460b985869457244c4878549016a316c4918a2b11fe314447b809b186a20440b987250ed6037a62dc913016a31662468c5789ba2b6656c881a98a301d4039803b18a20bac62ac0b301f9314602d80d6945728ac6284c538bae1a8a628c07500e6016c06a80d705c603f2515c0b5122602342468a2a8a3300fc01d85190a81313e50f8882989b17ac351472b904602fc1b582830e561f041634c4b95a230d2624c05b0076044a623c0bf09b9311603c80770c96310e30f868298830da45808902987f18f43404c3d865a0a7a61dc48d09552f1603b807305d22f1261cc32d0dc530de17786b2986b12342564c339542168a4f6c69513da1a8a618c1cd0ba930be2f2890a985b0dc45714c2b8e121b7a614c371184f05cc1d84c258e121b723f0c3b10e5b1cb43f04c238aaa1bba4f7c9ef1091308617282890561307e03b807305d207f260ec5d90d39306e1fc85c8983301dc03981c703e9305e2e3891e982b0b14609c1d5075d30461ec85a0981f0f3c1f8841a981b125c3884c0b817e30261b582c6980f184c3714c0583621722601c4910926282a600c1db01c92ffe2f9870d0d652ff60718bfb8f72229c3b44bf991ae22dc03480910132282a5fbc37705951c564498714944b05cc1db47178e2e0f545124bf582e2283e507805897e702fc26f4bf1844a087c1db4bef817e))) (q (q (ReplayFast.packedGroup 6 0x2124340890b0c260fe4365889d112e226444488a71136207c42a88a5106a13842e48b7f164a161c05a81ab12060da40b98c8b05b9212631e8a5312561aec48d84a10bfe23ec6b586130ce61b2c44e88971112229c42488a516fa2dfc6404d7787f2242a6b9c61d0d0d35c628f86989ad317cc16984cf00be101c5d7479180f201dc32487909027222440984aa9acb2d6c2554d5f9112204a670c6bb19c11d1e444884885a7104425f805b1226128c3a3892305a614046af84fb0d320a440694d5b8526356a6afc9131aca357a169c7471246357c2088913094612fc02e805b09ea35a438387010d6a0b4c678839a9ad3104448984a3197635a23b6c8890ed935a649587471246357c3868d689ac335844564d69920612fc208891309461d1c4918d5f09ea13cc1bb86b50d6235a42eb890307de02d402d891f01a60bc417988ff11f609f40d882c70f7e21cc42b8d130b95357e6af87471246244c01d803f09fa151a6afcd5f1206249c4898411094612fc27a80b51ae223fc6b98293120e1afc1b587ae9aeb0ddc3d74d73882235644894d71882228ac3a38923097e244c25184f51abe016c66e80d299eb33d41cd47af84fa1ebc5bd4d6f9112204c3d882a11abb1a4c2564ca38bf21ada63dc58f0bba328a3fac8890fe91d1e4898747124e104425186a1110a226c44c8aff19e2241a3dcc1210b0d1ebe44e87bd058d1d1e4898d5f1aba24ac2088903094612fc6b284fb016a1d1c63d86d50d42221c4418889114e22ac3dc87af1adb18f46b54c7b925631ec68985d70d3a221c4418889114e22ac3dc87ae8f871f8c3e14d659ad235926b5cd670d3135a620884a30d32187c3248d678306182a6b2c05f0811358e62588fe9ac328fc2e24c9d8c9232726afc9130822128c65d4d5d995e249c6ae8a778d3a221444d889915fe29da6aec07900ee175c693891f0ca21a0430e8c2f1235356e02d803b0221356625186989a9b1a2c5bd4d378c7a182a695c3db096534261468698992309ec34c4a7799ea241a3d7c2c70d1a1bc23a3c3771205104601d803f0a8234ac48d8c91124635342088917097e00fc69b8d5712561d1c2a78913093e13d41f484c9185e02346aa869d0c7a22144438c9d113622242fa87af1a1223ec47b80cf0156240c47f827d0eef063415147479922248c6a684bf1a6e355c49589170d8234ac48d841111ae01d40398069092a152c53b85d70bea23ec6aa869d110a221c441889b1112229c3d78829106e22ac684881b0a1e14442c386f311ee137423080830286046412980b500b203d43a380ab112623fc3bb818d17c2041a6abc7090d4935563608cca94ef32444918d4d122e152c69b8d2b1236327453b863d12561b0437788ab1112221c617869c9aa70fe46a7c4d90b8a2a3e51f882090a32a3c4284d37923e353c64889231a56246c2ec8d4d122e1b643848d369aa32e943794d4f9922248c48f8d2b123617646a689171a9e31144954d4f8d82153c6898cca992312fc6a78c9115aa24aa648cd4d122e153c3608d4f1a56246c2088d131682247c2c786ef1156229444488a710aa20cc63d8c6b1206324435a4c6b8bae17fc6354c9185d63242689c07900ee344a6a7c70d1a9b00ec01f85449a9703d447b4d4980f201dc30986490d01351e0e085ce9a5700ec01f8d2b0a8935164428d43913622645bd4d419112221c3504d3f86d20b5a69ec5ef0b9d34ee57f8ba3113934e6444881f09b134de495854f0d821a9c443888911561bcc1b4805b00760ddc1b88903120e0a3c08983249a5734ac69b4c6b98d6171a69bc05f007e189469ac42d0c1134ce02f803f02f634c6216860e9a5718f448b864b0c9224ac48f8d2f1a56248a697c62f00f201dc3868d2d8bf21a1a695c54f0d821bbc4558889110e34a634e8d278bbe242a55bc49f09e5205e40b8ab7054134961b886f09a471794690c3db1a3f2dbc2554d1d913607fc3e3830a9a3702fc623837718de0b1a64bcc970b990b0616085ca9a331a441624d17858e290c16247498e920162554caa90d393416219842498a717b42d747fd91221ff421246a58cb61bf2208c917097e00ec01f85410a8a314c2088d0d12551046281892309fe244c48580d91a0a1b0424a854b08222c940a486ef04a618f446b8069193a175c35288851106226c45388291036143c28884d908ba020c02c874b10da1d9c5bc80c4882322ac4528889114e207c443883309b21a9c20885849a2718f46214c53897e314c49184fd1216244c24a854b1a2624ac3608d150e1a01e403b891f07f21364411883d115e310c64b892a9a2b192464d4d138e0e2b52688c62f1855343e0b9858c98a7314c49584bf1a1b1c2456a4c5391ee153c628883b107a22bc2a786c11a1222244438c529a1717ec47d4d09906e3142683c3c108493416360854f09fe140c4898923092a137440d8823114e20f444188af18a71bbc31e8c531939340e40d88a710663142680c63d0d0533fe5a5858699fb321c1634cfb951e1ee2649c1731926161a67cc5d70bbe29dc48f4cf7907a20ea67ac03f0076151401f803b0a8e33ce2508cf185261a62677caf10da533b6109832a99d7192c3824ce5811a0a8266ec07500e60bc42818cd699b70fbc05a84e08e531254623472589161a6228ec68b09b9146634485c8897f33744938cdb0a3a) (ReplayFast.packedGroup 6 0x4c010401f8026007a011c013004500e63ea803880131f5400447378faa1cda3afc7d50ebd016641880588e3f20c438f475d90621d7239fc86d0e7d1c8643687208e3721b438d480390da200a3d4c86d0f511c6644087188f0322043c0476591021d923acc8810eb11cd644087348b2b224c2ca48299126217a3ffc8930ffd1e6e449879a8eaf224c3ab478591221e123b0c8910ec11df6444877c811722240454827913621da1e4c89b0791208e44d88288f8f226c3e34753914e1d4a3f1c8a7104d1f2e3f187ca8ee71f8c3b9474b907a1d2a3a1c83d0e85201e41e882c8fcf20f441146c7912a1b1a34ac87f0d291f9643e86948efb21e434a475390ea1a523a8c87b0d29165642085948e9b210c2ca4469900e11a21e4c7e507911d2e3f383c8829f1df40a7408b8ea2022a3a1c753011501663a680588e7f1d2c02c40398e8600e239ec73d00711c8639f803880131c84004471f8e3e002238dc71b00111c6638c800898ff17a463f4bd38bb62f4a521c015148527de00b89f6954f163c55342d585220b525c8c6c3172136ae1488daa961b0a2c5864b7d8bba2df2063c015018d09ce03782728143003405040a3801a028a4fdc6c313f5064600781908327003c0c940c9802a0322062c015018906de00b81b6836b005c0da41b9802e06e20ddc0170375100600c84008807006420143e180220f821f1c01107c500860058020803f002c00f40a5801a0292243c071090d008e0058022813f003404f4e138d7627e2708c6bb0de1112603c84489983140466047918bda1e425e2c5f71789122603c848884f301dc13c417780ea05da0bac07502e9383e2fe86b69c1b0a3c6d74e0b826a151c704c04506cd381e215860e9c0b10142ea4e0388561822238c67f08e21a1a700c5e51745221e4558889110e307223fc42b08fd37fe25184f29bfb2d2c2c5489991321a826fdc29f0f6322243d84df9834616c26fbc6270c1210fc2d74899913222126fac15b064937ce3108623008d37c64ff86de9bdf082c19147458e8a016240dc3f9103537b622585b49bd7170c1624de9869a1b3a6f3c25304a20b126f2c3891bc7156c3794de1812e0d341504741807220c43a04ddf8aba377624a84d89bb71a3c2d04dd984fa02fc1648c6f09c1375e3678dd595de20726e9c6bb0d9937462c789ae8e2b1c5400447eb91021faa6e7c247048a0b126e6c2110645372e1968ce49b931a4c6234dc7830205fc1914dc58d7a1b2a6e1c0bf126d226644d88990d99370632d87049b7f18f43824dbd8a3a1a72500c487140201626aac54f1aa936ee10983229b7315b43824db78ed2038a0b1c10f02c5206e40d85c490e717f4359485790e618f442b85ca9b6b12544d6481b8d1e137a28ec883114e206c4438889115614743774db386560c8c0938a169523189430546338c662a426d8c65b13610f7e2d185a90b220f7a6d7c1c705ad215644488550b8d36b61418381061936ae0e682de9b53128429986e1179a369e293823d024e293c0234da58a66161c2a58968873f05740b08a62873b0e7c030839c9b47177c1fc869d189e13826d0c89d106e1ee43674d9f871236762b386f299cf215442b888910e622ac3df8ce70de1366e1c78a5495b71a3456d4d998f3e0a7a6cbc53d0a76011a6cac54f18cd364e021804506bd36360b083a0954f176434f8aa70b91361e15a82b1026202c2224c44909112f4e2c78bd29aff1c2c5134d79850631161b582c4988717fc61b4ad39b0e31143858ad31b1a096432c870b188a361c6bf8d79188521de43b86949b2310342c24d8f87b6267a6c6cc451b0e019c2bb8b849b1706642d84d898cb20e4c37f4d878aea292a6c2c98b1312263c517c48f145d360e36e8687026a360611a835e9aff19fc3428635091135f613f827d12e935ee24f84fd098d35e633a8489088e1b72622c70b188933d61cc85770e0132760c68c9d16f9334e0ae84fa8e8b22443a24c9d955e0a7a636c69518da1362090c121114a249c40f8a771245048648f81211256229448d881f124612fc02e805b0bae179c47d86510e0a173c0e38cf494572b243654121914a249c35d881f1246246c1698069116e1554515869d110a221c44d8889113220dc45586cf0d9616142c38c23164a048411486150ee2094c39cc0390c8a1ce4433c89110cd28ae49386e50bae1c3c66948a5923628ac48f88a50bae3272452c2d3082214cc487848d103e22944914d6980b203143a5886d0ecd28ae16984110a66207c5158922988309fc14f4abd89562af42d24a2b9236243c2ec848d114b347c424c3db121520ee38386fc903f207c3868c450822207c299890f1a5e246c1698d69123e24ac2aa8c68903f28ac1698d69123e12fc424850311ee242c1fc8927170a24ac35d855502e6161c41b88351076222444d883d103e226445784e116f62c945bc80b5188223fa424c411145635a416984bf109217e4452892b1ad71c2c35848a5897e10441698d69145621242fc891f12160fe4493807900ee01d403985550c3a1a0431e8c23115622942d78889114e130440f883309c2161c05a81731a952126493891b1902247c2c7890b07f221242e28855111222ac6118b851255308e35d8c2299171aec365484992362124640c91f0bb6242a424c63d14a624ac2aa86bb1236247c2c7807900ee)) (q (ReplayFast.packedGroup 6 0x179c34e888511062acc50f84d91d1e13725cbc48d172e394e46488e9122a254c4e48e51831a340e3508e6711092e5e13f848d172e2564681875315ad340e5cb8e530df92e5e2468b971ca11ff668189af119623ac4b589bb138a09fc24687fd1566208c41384ad0956143c1e3809508663a0c26c8a1f10661614731c4551cc53a0e2558433095a02541e388eb11963a0a3fec48d04fe207441a84d90b0a115c74987530fca203c40384ab0a1e0ee4206843707c21fa63fe87e89d27161422b88eb11960f1472a880f0fc6144428781051d2939561e284ad0956025420684371d01340e681894f135a26ac4b289b5092a09fc41d8e751b63163c6d84d039a0627044dc89671076123c13f8e91101e1d4c2c78e549d2312ac727c3db1339340e2468d0312a625a44e5827f107639d42c7865b138d340e2468e4f117a23744b8883b1d263a445598823104e12b425585110a1e0a1c1ee83d502021c44741875509b2340c04f4e9191ba22f4246881d106a13642c284571d22203c3f185110a1e04141e08e958862398a749c58f0cb625b2748c4ab07b6258a727c48d0d3609fc728895b1076394c3f28ac11c9d394e2c7865b12ad393e24684ab07b625326c2ce391b0a39fc7278e530de622ac4548d5f15322c6c7358e91092a136426e8e8f0d4226ca747c82314f212b428784ab00f60f042198e8e9d231a844df4e8f80323a0a746c27f104d39ae35089c89b0b38e46c24e4f9c7239fc72789b7135e253c58889649c9f39fc71c8e4f1376270c4a889b912ce1bcc0c6848f1cd622a2727ce7f1c9e27344e28e8792a62c444b44e4f891a393c46588eb12d6275413f86f3115622a44578d5f15321df44118cf7095630d426c83c50a1e1614219840d012a3a02727c48d1c9e25cc45e88dd0de622ac4548d5f1532208c2558c3509b2137428783dd07aa01ec7414e4f8d36393c3798e5112b9393e13f848d115622a46af8a990efa208c53c84d90a1e1174737459d9c9e1c0471c859d1b0b26644c8898d1d0e2acc6c24e8b89ba050c0838e898e321de2743c98b131e123c71f890511c2207441a88a909b213742c285870de61bbc22b813d04a61cfc3bd8e870a2220ac6af8d849d0f04f40418119020d3a1617586b28b3b39fc71c859d12e625944b588bd11ba23f44b48967091e39f455988230956144428783dd07aa040c0828e8309b21f9c45786f30dde0e0c23089f49d0711747314e718b1e39c273fc6c30d8a27322cece390b3a26dc4d78b11129d39b622e8e71084a17a41ec84350b51167613f8e390b3a232c475891913aa26ec4e284951cfa2acc4118827095630d4288850f077e026c04a8103086639fc7368e8187c21c443f44e7f8fce22bc70e4e6d89b2137422e840d0b0a20cc55586f31c2e0e0c6b44e698eca1d222cec27f1c7239a42478e6d12ba23e445d88db1cfa2acc41384ab0b3a399a73ec8a91c3939ee70b8e79904e22a2736ce390d3639b4728c48f1ce6207441a84d909ba1614018807108ae00640c6848f1cf21644737880f10321f8c3db85110a1e3104080810508623942737c5910b1e00642558c3507b602547374e79891e39de13f8e758d2a1edc42f4e739666217a738c01908ba39be20180090fdd39b658889c29cd7239c48888c71ccd39a671c89cd1622254a733c27f15662ccc41382a31882164404e8095066e1c445ef8e6587ba12aa731c4251cc31c644004e5f8b1e209a5cbc27f0bce06343508b971a3e2214441888d07ba0f545598b33143e33dc61a829f09b2161404e8095066e00640388a0a9cbb209c2c789bc9c9f1c047274e5b8a96263272cc9690a96259a72bc9ad0a9626aa72ac65b1379393e71c8e531c7e393c4ac89d1132a2c444b74e4f9ca638fc71c8e5513162384482894b132225844c7898d0bce123c34e8d55110a220c4468ab31046287c5558cf7186a144428784dd0de6161404e80951c9d39567298e3f1c72390a729ce3913be275446988f3125225744cc89c31c5626dc4e68973031a125434e86c504fe221468f8ab31666208c1ee83d5095a0a7c288807d0236394619b8a0a96230dc4588885e9c9f050c083845504a6393658f89f29c9722144468ab31046209c67b84ad0a22143c2c8858500fa11544fa4e4993e61d5c04f4e478ffe1092722c49509b9390e3508e4191062aac70e485f865e217a71fc6c30d82263a71ec6c31c3138e671c8e3b8a9e15544dc4e399386152c4e64e3785060b1271ac2050c1938ce1b58335075d38c61098db29c5f02fc2704e2d803a07a2715c9d50bce2572714c633008e389e1f285b49c4b098413281849c47072c2ea4e21842637cc3054e1f9be6182270cce191c3b0dc43794e1b82b6044270ccb7912e9385e1c086f2980b27544ae89db180a261a2bec0610b0115e62be80630af1385633786730c11327635f86bb13312a960af80d4914f1a2c34684dd113731bc164489580e6009a449c93b017e25f2448c183085a1842444c87d0d9522062648133098521fe02f805b0af521f635e86bf131d21ee4c1817f05ad21e60bd85b490ef24bc175895e90eb0634537486d92fe0bac49e485f84fe210e0c6829e90830dac1d742318c1208c4308483d85060dac0d882c5164e0eba418c18b14cd20b62ee8c9c8fab1764552402180d6008200fc06b003d008e03580228043) (ReplayFast.packedGroup 6 0x20b44e64ee3803a39ce0b980e2905b25cc13f89e112ba24ac47988d313aa0bfc73989df09fa217c19787b30f5a28d45a0882d13b53b865128841128a0bac4c3482d89fa1ac42eb818d0b1e20b43a985a50c2610ec5e5849d09361b7409a835f042a186c388885c9dbf211c59985a5193e0a8a739c9d512ba38ac34f8e7311093b6624f84ff1d07033c27a49179d063b642a789170782272a76ec49b104d3b6e0d789f49d073a0c76cc92b0782278276bc32f05413b5624086829da313fc2614e839d063b444ad89dd1cfe38744558b1b1da71a7c2f589a69c83390434f4ed19cfe38744558b1b0d42248c1e04ecf890a1612766cbe11d9707741d74ec98c5e19f2763cbc309113b1606782d89d870cdc75ac189053d3a0e018871f89fa3a9a1e0c6250782365c36e43c18c761b7c117860b0c1e11dc5df40319cfe38e41e085970e3e00c44da897111e223444e089e104fe38746d8c48d115622bc6af8a991b621df2018c5971c7239fc75b803113be234c47989c3136e3a0c4b940319d6e38e473f80311c8626fa018ceb71c7239fc0188eb49d832dac2554ebf99ee1612018c5d7006225bc4b48ebb1aa900c601885d713921a74681c88315563af2018c27f0bae165c75e8495115622bc6af8a9916361df467b84d909ba1a7400c80311a0626ca75ec6ef1d7718f431286090dba3ae636f8a4f1d653ade2fc8eb58c4a1b7436f85af08963ace09a85409d631c6c3b34e6182f2297238fc3c11cfe1c7c7308971138227842fc86b10a060dc419789431d5f2c946138ead8e5a22c2730ce61125617e431285b10dba1b7c11c8d969d53120c5074e619c7239fc730896912ce12541b88b25115622bc54c8cf709b23aa435885031d5731444974ea98bde25b41fc89629cc338e473f8e611c3a22c43968371065e309c49c85031d4f17e43584e6184fe129c73f8e6106e20cbc5928ea5915622a445887b10f8e1cb474fc2a1061a309c1d8811900fa04ec747c10901423a1e3ac87789cfb0e041634e61892a09fc2538371065e2c9445588a911621ec454c877d0f8e1cb462082a109b213741868c27001e01ec00c83c502023a725c0c47b080d1d362f785cc8e3f0f0473f871f12e625bc5c089668e3f165c71c8e7f04fe39844ef88d311e6270c4e684950d4222144418b33104e287c26c84dd078a0cbc150807b0e3e1d341fc89a89cc338e473f8e611c862562730ce391cfe16744558b1b1cd622c43968e7d0f8e2ccc13f84a706e20cbc61382a1061a0c2c62083af020204140c48da584de1e6605087990ea9167673f8e1c88db11b424443c19c7215e473f82ff0b3a0f044aa896b13aa09fc72189d11c3a22ac45887b10f7a1cb41b8832f184e31041d7893d03aa140c162886d0d690f062bc82ff0b3a38e473f8e611d1e38e473f8e871c7239fc74f8973128e22f446e88fd12de25a42f384951b4a1a746aa88851106208c4138a1f15560a1c26c84dd0de611940a48383060e1d2428b83c10e313a8e1c28383141d3a7e71c8e7f1d3e277c4ae8ea19596217a74fcb1112b22e0635083711702220a730ce391cfe3984743c9c312a22c444b34e619cfe398474389cc9d3b028438d875a9d1717cc3594e619cfe39847458e8f92e23a3c4ad4e8b86d212547458973117a23745928da5115622a44578a990efa208c67b84d9050e3a7438c88010a1e161422e843108493a761f889629d170da424a827f1d161d4c41387ad11521bcc42f895c9d37175c2d14e8b9d363a2c4ae4e9b8b2209fc1b48b1111a623cc42f832f0f5a2ccc3e287d9061a0c2c1d7810504de09c438c879d04053a662818e9785d61ad2730c4951cfe39844b989711b4a0dc459288ab115e2a643be8cf709ba09ec14180b512be0b6462888769b4b23f446e88ff117a12542c88371164a22a4457882319ee2d246d28d970a1e16142888171042a10c474ac1051415398624a8e7f04fe39844ae8e8b104e39f2745c8db117609fc253859106e20cbc59288ab115222c43d887c70e5a0c346138101020a39d6388875501420a82730c27f092a1a6c73f818d1cea3a2c4f08b25115639843be4e8b892a2d2429e881f1b2e217c4ff87ad0dbe1f8c1178e6d8a1e10843074e618b22163c24a88ab11521d1c54c882309b21374288850f003200c40828e611cd939d613f84951cfe3a2c73a4e8f96222782745ce730b22125434d8e7f103a20d426c84dd003200c40a487fd0b0a115c42f836d0f5a27cc3f18715010614426c2c36b130d1ff6038806d0b1516762ce83691b0a1ff44c588c111c224144a5899112c2263c4c6818d091e152c5c289950bce1a8468f8885110622341ee83d5108e2acc50f8cf7095a13642c2809d012a115c73785a31ca22b6c1148a0a9ca3208c7458510987b30f436f48038ef6200c21247fd8ffa395c72c8e93170a39443628953139206347474e519cb239444dc848d1ca53946247854b137e2544463891111ce3942749c9bb0a9627123fec7fd0d8a27144a98969031a2e144e48e8f865e2b6a5cbc91700cd1ff63fe8b97135e274446588eb12d626ec741c27f091a1a844428883111a2acc4138a1f1b6333dc26c8d039caa16125cbcb97135a26ac4b289b3092a09fc3508885104e36c437e4b97972e26fc4a888c71222239c4dc8967031a123c6814b97891a2e5c4a3896f12d2)))) (q (q (q (ReplayFast.packedGroup 6 0xa826d4c09515392c0e458872d11521f1c45587b104fe0dc4197830d06160a841d7807d0212090c726446d80620bfc23686c312562c0c4f0446d806211b46d48eff13c1398e4ad8e6313b93c06150811b06193bfe4ad89dd0a1a398a77ec1790b653bee30e8ed28c5318a42da4ef7890a3bbe00e841e9da717b42d84e63924a23c41b88e430de21bcc233855b1d3e3b4a6d4cda912ba26dc4ef85330dc21b741968a450c4a27526d4cda91cc626ca75ec18d0b1e2df43208eee9cc7253c472890d1cc6156c2ac8ea58d423a7e442888f16661f1c3968e8f84fe0dc41978e8e9b533a7c29986e10dba0cb47528e1d0a9236a44918a450c4a246a522c18d0bce29146204ebb831a16a2752c50d1c853a7e4ac8ac50a66128447d8da70a923872236c0310a1a11b44da895b13c23a7c2a48555138213f47748a63016a3a942fc89d29d4b1ad413f837110be0cbc3d68b3314061f641638c27130a0bac4a14e9f9c3a390e458872d11521f1c45587b104fe0dc41978e9e88db0bfc236892b160722d44db446d84fe1434721890f129e24344728e630a92156c2ac85551356128c6d3853714362c0c4d7863b06e20cbc752846d0de21f6c3ec87b10f8e0a84186830b00fa046c590c24d16413a96197827f115622a445887b10f8e1cb4747c2a1061a0ebc61383b100fa046413780a10eb21d22581c90f1cc615242aa89ab0946369c50d85390a6e2c0c3ed88ab13fe11b636f832d046a0dc461386f1126e18f4280868308da13ca6d3c6e10dba369c2944b03831a243c3d88c41065a2c0a731c27f0a1a0dc41978ea50de5392e03e8e8e9c870bfc72188b58a661b7431288b49c8714cc37086dd047a0bfc01d835e916b14cc37086dd047a12846d488b50262011c5278d039c3614b245ac4a10a6620b62658307889a0fa2018ce7f105a00c44b98965128e22f446e88fd12e225a445a896f060e25ac35089690a9e340a183c48f0a9e179c34e88851106208c55585110de6040c1c183071c9522d64b28969091e22d44b58e4312d2153c75e4e439156357c25583cb0bf218bc2d748b58a9e237445e88b51c3a0a1c24788ab115222bc6af882319ee12ac287858507aa0f741ed84550e222aee4048486916b153c46e88bd1c3a123c45588a9115e357c3be882319ee12ac2c885110a1e16141ee81051cc516763e588b0806320b40188e7f0b3a234c479892912ba27844db89cd091e2aec4ef86a1110a2acc59984ab1c86275475d88b518813bce21b858c9d770f2c0c38e538c4a16d2721c18d1ccd2aee4db848f12ba09fc55d89d51df2251404d8efa957709fc0c68abb128a1404358885f0f5a1d4c2c789178be6276a2cec27f105a00c473f89170b3a390c2a7855b0ab226b446488e9122a272c72989c50d4222144418ab315563aec3a48ef3104e12ac25683bf012a1c62761c27f1d853bce4d688e91192124424987189ca71a844428b33108e1a6c13f818d0bce394c753c2a30ebb1a3c25485a48b3b39fc2ce89b5139627742a78e1d0a9e123c4558d5f17b2250c2808b111d4e274a2cec27f1cfe1d742ce854f0ab615644d688e9122a272477989c51d7627cc77c893b01363bdc77dcbd910321edc76b4ef78a9e12442498ef69df314047534ef791d2232438a4ebb87063aec3784ef58312300a779c54f122a23a446485590ab609fc0c68ef3157624ec28086b505d625f4692837110be0cbc3d68a030f8a1d4c1638de7061a16444f980830e293bce2a7854904fe122c779893b0a021ad427a82eb016a25f41b882c715cb2b9442f4ef3831a026c15187b515823ade6c784b290270f6c4094abb81362aec5ec475d9152208c3ae89b31392123c2a7850f08422c444e886250dbe1b7430781350a82112c43c475d91561d742a789ad1d6e27142fc891511d223243d88d5f04fe1ac4280893b133e026c15182a103120ce45ec84b315160f5c5ef4eb791561ec442f475d8eba2c4475b89c49517124424987108ebb2c44458872d1152208c3e388ab0f6209fc1b8832f184e0c3462082a106160ebc5458101020a062413782030f421e743ae80a1091e143c3be83c70e323adc475491792a6245c4ac8ecb958a30b248bc953129e123c2a788db117609fc2678371065e1bcc45588a911621ef43be87c710461cb4186850f184e041408183c7125a1c5428087630d6a031c17582c7129121b62a480b514c520b648b80311cfe20b4436894712d625c44b4854f06e21bcc45588b10f7a1cb4765896f0bce3902765c4fd0d6a3b2c0b988771de338dc0d88b4112d93b2e47f83b1065a2f2a6e7c49d0e3121b64168917006239fc13f8dcf10da3a844e2854f06e20cbc37988ab11621ec458d872d053e3b2c34f4eef8b4a27cc21d873a9ddb1d243b280c89dd7186c01c886490db39fc77589c513a2153c27e8e1d0d6a22ac45887b10f7a1cb41b8832f184e0ebc620886d03aa38da775ce7f162209fc2a4854f139213f435a8a63016a0dc442f832f0f5a2ccc50187d9058e309c4be82eb1275373e13f882d122e129c0188e7f12aa254c2a78371065e1bcc45588a911621ec43de8b1b0f8e1cb4186830b184e0404082892d09fe373c4ac869f0bca25326e7c92d065e09fc35a82eb075e31041508949043e373c3cc4ee989fa1ac2773c91d11da283a772c5eb134120b648b80311cfe) (ReplayFast.packedGroup 6 0x3d561ed841a9e633d4468f4f2791fe1a844418aab0de21bcc592863d0a923c9c36f86dd1b263cc450d43d18e8a27cc1e88f5115a10f4604c809117be0f4438a4f1f8b221c52236c5551e210cde13f803108da0cdc4f08f1f12860dc448b4f5397b23d4624884930e293d3e3da8ac10f6628d47994f4d879616ca7a0c7450e921c641e88bde9e3f1b0c4ad827f0a1a3d044ee83711e92217c4e98ef913822c9445588a911621f1c3968f0d1e3d3d263d68b3315562c9437989c10a92128c28084f51e8e033c4c24f478f7622a416386f315c302d45704f418d86249447886a1110a2ccc1b88f3f9e122f8219bc46d00620cdc361895d0d120cbc13f82ff1256129c4d48c7f13aa2a043128d930dba286c11c841987ce16d219bc33704fe3cfc20c8945122f0cbc78d44199e7e257420c89df125223cc469850d065e245c4e18f41130e3d1c62081871e923d2e42f89d49e9317e46394f47865e09fc3d687b51666280c3e28ac10fb20b1c1868f0d07620ebc060811904e236a4084491784fe3be42808f3d0d6227544c3885f0f5a280c16281b1122d3d1624689c29e7f257420c89df04fe3cfc4e18f45128a026c19788169e8b257420c89df06d6261c7a0c2eb0d6626a47a0818d1e8717e44ea4817902e30d20ebc1d70b913d061978c410f661ed451a8ac10bf23ccc4ea4f3f84fe0cbc1b589871e7a251404d817305421ed45948bb713513cf62808e96883324a447988d304fe14343508885111e2acc59987c70e5a3bfc761832f054202546d484191e1a3cee084830c88331a844428b3304fe24a447988d3065e0a8404d80951d863bfc4418a1f06d60db41b784191cce270c2a9848d09ba136406283fb1d6136a63bc877b0e320f4439044198d422214599892911e6234c6d489d517c23b0c77f888d19ee222c3fb836d06de399c20c89a90906161220cc4a3030e24ac2a4845908c6369c50d89a90c7617ac20c84169e73211c5598f329e6f01ac03781e89e6b07fc3054f3387b617a4797c4ab0d1e29a2792c24904a2078a733c6a1110a2acc7334f098d42220c55586f30ab2156c378888516663bfc3e38ab3001e09fc4258f09092212ac78ec3bf104d3c2638d87190ef61d24084824d06253a9e3a28bdf07ba12ca733c7450e922f7c1e8884b0e3136a6599884704fe06342f38ea71ccd212e249809515a10f4624883d109550cde30f827f06e20cbc286884b066e36a4378863d1e1215542ac855b0a923c7462087ad0f6e2ccc3e2888f0fb20c3418583b1075e03fc08c824d00da09ac13886a1119e23bc4df86830e8a128c5ef852f085e3c9278ec50d10960cdc784855b0ab215541b88da90de23cbc0c481870a920bfc36f86dd1b2614e46c08f1c9e5f09fc1978f1b182a1a84795c27f11de248479587ad14061f141638e6901060c32795c27f1dfe0a8404a8f2a982b220c4478a030e5a3052795c8ef124239a479587ba9cd30b1c6f38e69018d3c7613f8371065e3c6c79787b7111e1a844a08f1d13053cbe13f8371065e3c6c2868eff054202547998f1d1306237c4808f2e9e67250447a88d91e5f1a844428f2b8f8e0c34590830a9e3b18f4197837104fe3c743d687b70f8a223c18686a101fe26fc25186830a5e3c9623584889e3b0cbc1b8827f0a1a3bfc150809503be1f24186830b0212093438e41df831a357c3fa8b1b0d4223bc49089d1137e128c06784fb07de26940ef8ef5895610661e585b483bf003c77a84a9090a10640ef84169e1314346d48e1c9d231dc42c24da991561ec47618eff04fe22c439688a90f8e0dc41978f0d075e0c3418582a104de36a219bc27f0a1a23e446d895906e20cbc19b86a10de21bcc442855b0ab22ccc3e38eff05420c341858095164129c648188f71982244a425cf0914e23c7413f82ff1e563cbc2a485550dda3ccc7928f270f92212c370832d18820c343da80ff158214a424584a31d213cce17f863d0dbe1b746c9853906be3cc611a822f0d061224235860c9e5f3c2478e8f2511563872796c3db0b513c76787818d05fe38742a485551e563c9c78e4f2b807600f440f835f0dc13c9e31289bb0946212c6d34f1d85fe1b7c36e853906be1b7429c881f1e393c8e2fc867e9e1f3c8c1c28f0e9e4714347914a7194e23c9c6924f29813634aa793c8ab1e4b1ec45f04a719a4a3c2479285590ab60dc445587b11dfe06342868a7111621cb419783b100da2c0c31788ea94e322ac3d88eff11521f1c0c4827f0a1a1b7c19682a1061a0c2c04a81090ef629c4458872d075e09bc1014f258dde22c43968f25070a3c32792c50d1e121bbc791c8ab11521f1c458872d1e3d3c8631286dc9e3f1ec477f827f06e20cbc1d782a1061a0c2c13782711b513c4e2fc86b29e1323ec78985490aaa25442518da7143614e47848f1d8c7a3c5a78dc09b184e3c6659e82a09e2f27fc78ac2090c153c2647d850d11f2236c789855b0a9215544a884a31b4e286c10a83711e121bc2789c3710de60cde458872d11521f1c45587b1065e0dc446d88f90a1a310478683371e113c4624684dc9e1f22c43968f0d865e05ac1d84337866e09fc10c837106153c2e05f892c9e1322ac3d88eff11621cb445487c704fe0dc41978b03075e0c3415080571e0f01f4084877b0f5209ca782c48d0ef93c0e0b885869dff09fc19c8e4d813a)) (q (ReplayFast.packedGroup 6 0x2c7c0848d8315722882616c50d10962a72029c6a10f3e3bfa018c2ff0062327402989731ada3ec46164d6d80623ec46b64fc184060c4a10ec33d0d9a08741854fbf870a0e0c4f94fbb89060fd420e4d6d80a600c417f8c9d12e63eec6b6892f1f7b2bfc451872d1f413eb630b88309cfb0a0c73e4fa186e23e926b6cfad12ca3a644af83811c2e27ec5c885491ada259c5778fa09f77014c4b78f2700613ee63798383070a1b3c3658585066e0cf421c8a0e9f6f0c2c187828702113ed67da85eb12c53ed6124825103ce00744b14fb38bc206c4503ca070d3d3eb647e88bd05fe3eb44b4854f091e30b445588a9115e2bbc4118cf711121b3c288850f045210d419f830300721df440283c7084a11542c24c2d985a25a26b6cd6d0d953ec660188a89f5f10f42444fad9e4e25bc1b88aff112e228c5778aab0e5a2c9437989670a923eae7d0892f1f4b0cd46134fa18946369c280895f05063d1a7c8c8ff00cd35b62aa89670946184c6b64f278d423be64428c0395de2bfa211c3db0c2a300c25540538062014c7c8895d06761c9c44b87c505fe327413f8fa5139a0c3408081051e4e26dc4508cf70fc6227458d87b11d860a8443a89d50d42277c7d08c51125223cc469894501423be43aa875b13861c4439084950846143a7d2c95d1e4e26dc39388a119ee227458d87b110ea275435089df1f423e9462889449f431c7c71c4f9180a600c417f8c9d1f22254c1b888d49a7322ac1fc8d389f23014c17f8031193a0dc446a8f7f0d4227247d488d5122a23a47808875138a3e8449d8f891f213e8646a8727112e2aac5928ef913713e5624f84c891ab153c7c84009884a201401c88d500111c76218858480a71c747ca895d0a1a00c47d080531f531edc45187269f4f050c041810880a73e044ef82ff193a3c0449488d304fe0cec76182a10e4e227444b88a10f7a1f1467b830d06163ea47d380529f5301f44db89450142140c74b8755130e2c64163814302113e8638e8f95136e143413f803106760bfc64e8f8113be1c9c44e889711421f1467b8fa5128a3e9c7c5827f0f622574761892911a63e843a083110f42092a7d3c9a9090a343a7d2c5031d2e36127d1c58f0bba16927d0c1451ec5092e12582029f3f2c7c0844f9d8f621f227cccacb05413e56286803105fe32741b88f951f313e6e28186b49f333e4478088db11f209fc19d855b0ab21c9c44e88970f621f1455582a1061a0c2c378807d16413e5617f8c9d1f293e5e03e80a09edf260c7b789409f2b3c047ca40538e82014a780c27f06763c02029cf630f42014a7cac50d04fe0cec393889d112e1ec43e28aab1d860a84186830b0de21bcc03e824d0ab62a72029c05304053e4e35088ee9e0337a444e88970f621f147804f8f9f1e3e467c286f29f1f2394486850d04fe15543938f8913562bbc49b84a31f1b14047a34f8b9bd22d7c6f04f898ab2156c13f833b0e4e227444b87b10f8a2aac150830d06161bc47c3c08f16413e167be88a89f07390c3794f818d423dfe4428f7d95de1c9a7bdcf2311413de610c82029eef138426c808701893dd603d849909b93dce241858a9ee3120c4f94f6f8a92155476c89be9edb13f428189389ed70034005800101c13da64bc89371b4e26aa7b3cec314153d9624c808309b93d8e13f8ec305421c8403e877b02113d865658ec28e3b00c438e8f2712b93cce09f85869e4f1c9c44e8b1b0f62357c49488f311a609fc19d82ff193a1a8477f8ec3054221d44ef8095013627544a28ef91386123461d877d077e1c445ef8ef187ae26a238ec03105fe32741b8871c9d5709fc44e88970f621f14186830b040600cc0c48109012a0a92748c27f113a225c3d887c51b060c3238ec727112e2aac37985590ab61bc419d827f0f8a0c2c126830d113a357c286874f14421c7447c88db0e7e27cc3bd8109013a3d442564da789461404741471d8de6156c378824d0f621434761871d1b0709fc77f82a1012a0422510c49314412c4e2b28b1299fb119426c4acf8aca2d9c3ba43378ab23a42018c2ff00620cdc4b988ff12e22b3c45a8964959f25c44a38f2712de0dc46c1896b0d862b3c37988ab115e1ef467b8da712ce33f47554da78d862b3c37988ab11621cb44578cf71532123426c8d5f0e8e23f446e88bd1b4e062c30f86df065a0ec41d78585187605ac0b8826f08ae0f745074da79e66258a67ecf3d0a023bc44af4acf8d8623fc2a4855512ce128c6d38539143633f449781731ec61f5c7b08ace9ec723fc1d8832d1be13d8631e862d0dbe0cb411a83b10fbe33dc76a858c99fb23fc2518da7143614e479e85011e2e257c27a863d050627ec05a8cfc9ebf02640724f5d915e3d660b98f2399ee161a6c1c6c305fe23fc79c8f230de622bc67b862f0bf2360c24085849e4723fc79c832d0a9215544b384a31b4e286c36d82351eb224bc0b983b10fae2aac378863d1e453d662518da7143614e42808f170d6213cc23d85ef08113ce637086df0c76286a793c6c312e223f446e88bd128e0bfc1b88f270bce1a74442888b1106223c55987f714062aac39686f10de62c9423385490ab6259c2518f3903163d5c1378251076a38dc2c1895f1eb23d6e0b9892e9eb3033c4b184fb07b60fbc20b4f578e8a27cc7a88ad109560f741ea8bdf01261c5279ccf3912c5) (ReplayFast.packedGroup 6 0x392e27f84c69c87091c0f34d83894214cc26349e38f620a82029c6c304fe278c364833b00a623e446d8e4b0e4e227444b8d5f0f8a2aac1b888d5061a0c2c3798b25162e1bc40a3824d0a9225444f98b1f12a6128c07f894f0a5214bc2208547022e288408448419efa1f62166caef0f75014e4f1833b00a61b0c13f8e4b06e223546c18e430e4e227444b88a30f7a1f14555872d061a1bcc5928b170de2051c2a482cd1d5601bc4208fdc9c87360c36188d5135a390c78086f3164a3e3c2a48f68859b005400b88e911b2239c1668da711bd3aae13f88970f8a0c2c12680590e7e1e843bd8eaa9b071b0c19d827f1f0a1bcc6c18fa917a9360e6c186c304fe3e2c46a88e51f113f7648a88f51202369c4884f699ed226b27c1cb5f0541360e486809b1b05392e4f1833b0d8609fc2538f830a9e156c1b88fdd1e021c9c44e88970f621f141508e4b06193f767ec87269fb7127c2508e389fb3228c7e5c72d1f49358631f83f71ac21dd27c1c4a70d860dc446a8f829f8f125c26c4f8795de3d1a7a4c72719861612431c8630c313c5e50f87f09d1f185c5ef4b038bde1ada4f1c9e30062014c386895a93c7014c361827f0062278c38688f1124a26d41b8832f122e250c747854f0ab615642aa89cb13823d242518fcb0a023bfc4c28b0313f63d1c3e38b209d1f0dc448b8943065e234447886c304fe2c4437989d3115622c42fc87b10f7a1cb462083af03aa38dc6d8898513820bac5ba4da5891a136265fc0cf0a0232fa4f1c6c304fe129c4f18e8f1396153c1b8832f0de622ac45488b10f621f1c39682a11d860c2c1868fcf075e04040828da486730ce4761873a9d1f00c4386805293c7014c253850d06e2278c7e3892511e2128425386c304fe1bcc5928b170a92156c4e084fd14c602d478b89431db226141638f471e92280c3e387d71d1d3c5e36186f30ab62c5c378892511e2143413f832f1f9e3a943ed87d90f621f1c19c82a11f0e0c2a4f1c3710a1a129c36189e31f8e1bc24f1c0530a1a129c36182ff0c7a3f647e384a10a661bcc59285491eda149c5e684c7098610fc74f80a913c600f478b4fd98a66143425386c31f8e3a9437980ff0a922f327e5c5490aaa3f2a7ebc32d05413f2e6d389c09e7f3cfc29340538062014c7e4c6c90e1d3c3e30e85ae9deb1d640504be78b6a1e660bd860e80af027461a405380ae014c56289b313ba256445488231156357c361879917ce2724247850f08422c444e886250c1e05ec77a479980a6015c562895913661b0c787405780a63f247e5895913923f44361892111de129c458872d11521f1c45587b104fe3b0c1b8832f1e1a3a3c186830b0542015c08081050f313f561f78ae69fa717b46394fd191621cb47e7c3711f9b0cbc6134fcb958a014a766c32f1d993f2628684a700a63f1e3618e42980f0cb46034fc582021442029c6c300a638727e0c8230a2d3d8600e841a9e7f056c2964f2b839e175276bc4210c113a7e09280ae9cc7119420b405380a61b0c13f82ff0a92153c73189dd139214cc5e680ff06e23a7c752c27f065e309c18687c70fb13a7e2a789c9094215544df85491ede250427f8ea516663d1a731c54f00a6129c3618e630d4222143e3854f0a92014c361827f1d3e254c2998bcd01fe0dc41e84e9f8d4222142ac855b0a9e014c25386c306e23b5c47489151d3d3b5e3e385490d8609fc2998bcd01fe0f42502c5e103621a7c5028e369d4b128429984c7179a023409281110542016c19689ff0dc52c8613f82a1061a0c2c04a81471641014e36180531c3a2f9e2a788e9122a26b44e4837117cd2d1631286e291770fbc20e43d1865e0c32029c0531ada09fc2ad85590aaa0f4447c88bb11b625644a789490d420e044fd884b110a220c5598a031cd2379c5ec85959ea227ca1e8c5590ab61434361827f0b2a0f4448688e5136625e43508f61070227ec442888316661f1c5018339058e379c05b89f3163e1e6c0848fc087a3143404d8d8307a2260c1c0891687a315642ad83d107063a922cac5550ab2156c361827f168a243447289b312f20e044fd86a1110a220c5998a031cd20b1c71b8de7000e01ec04381b113e60a8c413818d0b292d165a285550ab2156c28686c31dae260c1c089fb065e3caa76bc27f0d42220c501837117ce005400b82cd11bd2f9e350888516661b0c79f40538d86014c70e827f17ce25644a78c2d8d42026c4428b331dad2f9e2ac855b0d863c24616433984fe0ce45f34fc38a1613d2784c371122f09fc48b4ea5813615642ad86c304fe1a841e88885009e2ccc78482a29b0701c4036806b0b1a03943b6883687a3026c3508f61110a22345598b3316522a341e8801500260382029c6c300a625644a78e1d11b622ec47c86c304fe156c2ac83710de20cbc42586a1110a2acc59987c717c23bfc1858219049a3d02029c6c300a638726b6c6c31c39014e361855b0ab2014c616c90d11ca3a944d940538d8600c41b886f100a62d16038806d124216345a286a083bf128c741405380a61ec477f805316361a844a089dd0f6215542a4827f065e217c62082a113a2061c31781de80a718f42aa85490d8609fc3e48c2d0672014c185830d13ba26fc0ff80ff094614a436a860a985b1f6c3e485590ab61434361827f065e0ebc185830d04de09c461688ef13e6))) (q (q (ReplayFast.packedGroup 6 0x1efc4238afb0fee28fc2d081e7083e171c309826b09023402841c0fd01f203340ba50818b221c427a7c18d1e9e0a8a83fd07f1e353fc61ed8a6905461a3c7f8507f865a31d283ec50120f70bcc35a507995de41de1a286d2a0eb1644505451983621462839c0fd01f205440ba50718dde18f4837c61f0c1141b61ed818d157941ae1b48af69eb33d6445050698d161b2a833c5c9017a3b6a832c3dd07aa282a831c753112d418633186fea0bf155471e505d8c2e0d1c369505b8362164c16480c10e31416605582b2a0af0cb415b505589be2a3e54785c8a0a706c405f83f90bc600745f98821104a2bec3b987c303ce038c1d482caa0a30ff41ff89f4a09f0d6c1ae804694d71b7c36e835b06ba29aa58ec6df0dba16c409a8b1ca09b1f0c34a504b891e2f62823c239208d41262a98e2ea08f049c1b3504582520ca2821c325045e0caa820c1a50b6140fe1a2818d207b1d1c3d8903b8b4640e6348829ea06f0b9453a82d7071e035281ac39106453fbe1ed848f1fde1682819c1ab1a7d40c61a586170d9940be17282d6a05b28d444f86caa057280c3a982c7058a164c05b80bb13ed40a61508ab90959409e0ab80d2a04b118c811c14d13e54086163824f0591407e24b83f109bd40766f4868d1bc1406e0478281054140661a287b10e8e0a9c14f8097011e1a442d185a50c2a185c1e78a0a960f131c2648135160d405e2f3869e8ac315843ba5015913a1c9a809c4f708f21022808c5e10d3d403e5578fa2a01b0f94629500b80e201ac20f8908a013123c28850079ef20c2a7ccc09b1f3140163cf82a0a007026c070500181c61dcc41248638e82218a7ffc8970fc6143a7fec7cb11453fee082810101413fe62578ff795821f927facf1f0ea53fce23984069fe32ae42574fef946a1d427f6c013002e23ac7f5c18d03c92be631c8af89fd33cdc0c689189fcf0f5c20b4fe58032005426f4fe38e6200827d5c039101900c642f89c4804f009c4b986c3077e00c41b88fe10a92153c2aa896912ce2bfc4518aef0e5a3eaa7f0c3710d863ec43794fdf87f23f762e2868f09b13ed62f986b69f1f0cfc3674f63906e36847678bde9e970f2c61d4031877e1b2438780309d4b21c432243bf804e00c44b8870d077d10660b983b4877f009c4b889730d8623f446e88bd128e25bc1df8965083217ac34e8883111a223c5018aab19ee1cb41b88e41162e1bc4592854f0ab6259c4b484a31d4a3bc465d895e9de30a0c1638e69092601ec5684ea586e205cc61483b506660cc413789f30e763a46242858c90eb06c471b43bf804e25bc4a383bf083225ac2f3869d111e1cb44468b2911062aac4458afb12e61b0c1b88e41162e1bc459285490a9e156c7ed896712d214cc2938875125e13fc6f6c4c31b5310fc1f44875894e23f446e801d02e630a47da80e501c60ccc4f9807b0eae028a20cc02712c50efe013896f128e258c2f586a1110a220c3e38aab077e24bc4b986c306e2390459285490a9e3f6c4b389691db214cc294895f168a03fc1968dac877f1a84447872d0bd625cc3618e411852153c19689690a662d12013c053004e106219cccc30b11009e4ae802713aa076e7d48874804f3ea47c089df004e26dc393889d0f7a09fc19d895d17aa251417f8c9d03b615246f68d5f04fe0a8404a8eff125223cc46984ab0efa0efc7788f6683b7234c4ae8727113a357c77f89291d8623cc19d827f054202546d488a30e5a0bfc64e8f491f1205ac0ed83af06da3d0424189a883b7225c3f1889d1abe09bc1d48f411d221154247850e804f3d2c4ae8f8113be0cec13f89a9094e0bfc64e892911e6234c2fc80270a062ed44a2854b0aae154c6f0817303b612143938cc30b19076e19c8f6313e60db475240279fb629bc19d827f054202344d4895d125223cc46984c90e4e0f2c44e88a30fea1cb4013826f03ba076c20d841f08c6160c24283b106d60dbc4c389f306721adc17589449e9725747c089df067609fc15089a91d863d2c281894502e63e267bd87269e97023419d895d125223cc46987271e9222844518485090633dc3968f030b0e009c770c73b02d609bc4f9441980a600c44f0870d083137b6245848d091e270c4e685011b4e13d44c380b518111cd639a873c804f24ac51283b71dc225140b2802701f930560b980a08833014c4ae89df0d4222145998f4b00a627844ef8c150d422214599862f17c2061c7c48ded08313e260c3862f05fe2d146c984189d3b123c2554c1580a625744ef89e104fe00c41978a4513aa1a84442888d111e2ccc594872d17c23a742a48f89128a3e3c76c898706d630527c7cfdb0a920cbc13f8b33054202345f081870c5e24ac71c85330a4e14a426586e3087e049c023822f1256285c3378c729f130cbc4ae8be101b205cc6138a2505fa0da41b581db130e038c05a829105b13a7602989df13c21a844428b33094e23cc4698c67128a3e247c78e7f139a3a744e14f8f89fe277c197827f05420234350888d19ee22542c3816501fa03d406782f69d3b0cbc13f86a1092a221444187531666208c50f82a11f8a13647ba83c51d393e264a2832f04fe3e2427f8d831f1702347cc4f89865e09fc6a08837094e23cc46989c30d4222144418b33143e0a847ba89a91e0602843aa87111e030fc47e34eab80f6031a51bc187146d) (ReplayFast.packedGroup 6 0x184c2aa8c3f0ddd352e1e585ae992f1894694891f0a3a02d43508883155622145998ab3099e017402d805f0b5e16c41e5818723723e446a5890f080e325c04684c118720a9a64bc05d00b6017c6c18b970d82157464b4d4b80ea01cc24684af011a026c6a551b9833e16c25cfc3cb173e1b2a28ed1b91a52247c2aa91bd09c20fbc350851d237f18f42e651bd921634a448f87e7111a1a742f291bb8f22246a8dccd29123e17b42eb8d29007e04842aa869d1106287c26e8f110916243c8dbc3e9098534a669385551a52222c4418a3f236e242c685ca1f1556235c03c807700d222dc1fc8bd709c23f74345868f0932125c31e863f0de617240a4861d1db6342c34051b78aaa246c6bbcc1d1106222c51f85d90b1e35dc50f8aab11ae01a445b84d909c217247ee868b0932125c128863f164a1c648dac1490e9146ce26791b311ee155463351b380ea01cc02d80fd01ea0b8c06b51b18156131a8d7c5a50d220a8a8d6c33512e92f3e2f4818d179e217a8d5c5ff05d21aca8d4c35505160c8a8d3c88314061a3416480c1058a0524344888b147e171c6f39050a3072bbc559868b0956288404e91830da54696109860ea33b0ad415881312339468e14582b123430d441a98046a33f0a3415a82b10b6216cc098844d233b08f4023519b8e4621c250ac603047628546d951998cc61c128cbc5f71561419e5368a1f1fba1364270863f0d1e125c24c90669fbb29b450f8fdca32b127c27e84c2a327113c09a80469b9f126c6e74a01851641620a2c6c10a9e1a744428883111a355468f8823155633dc1ee83db20121bcc19b8585028a094c500519186ae1b7a8c7c6e114321b728c6c9ff06ba1b8281cc7470f6240e42d241c5838a173a608c6151821462e3788b17028209244f95189932e31144c251878022003c2d45185a20e1c62895cb3315de2acc5bd834520ee28843468adb225639348c1c227141210ec4314b99858a18f45cc5181815a044a5b5c09d1e062dac61a50ad84fa42b28bfc27d058945f634b917b85ae0b6c8bcc15d01a945de8ba82c5058e06c405f893ea2eb26f443a898ca2e700f401d839106bd0d2e0c7834aa2e315246334fc787723f1a7a9c05d00b6017c24584a109b2152c5cb4023813605cc0728f530e66008a8b7c13502520c9a8b6c6c10aba1bba8b5c43f085945a60938110955b1b042a78aaca2cf09f46cccd990d3d408e22c9022a2c715542c24a0987ba0f545044dcb89421b8c6e584caa2c329fc1fe84270e95457e2c7915d22c6457c8b0516589be118c26e51639062282a8b0cedb13e6078c111873aa2bf06bc79285c6a2bb062c505515b817e037a5c6cb8d095d456604d8abea2af034416c4fa99f5229ba8aac65f2125454e30484210a1d39062ae8e40a2a31c2437f514f8d4e2214577912b0d9d45363668ff18d12168a1a5d03106962b6a55fc5e907b62afc7f8514b8682063c153514987f2451e24a854b09b1451606891438ade13d28a0c89d211944fe138818b03c544f62ee83f907b63d82894c01d225144ee4418aab15c544e61a486cea26f158c379513581a20b7a1a6c34d012e0a9a896c49522593fc60c68ff10d2229a2899c3cf0b221692898c26b075d2e1e05a8b86a25f06ac0fc512d8aba1372895c68b1a3d44a61f9841aa24f35343498bd89987330c8464ce98e16192c674512586f6283a891c6c10aba1bca890c4950a96137288fc3db1875447624684de95e72bcc350511b8a4e11f430451198cc215c43824141827e050437951178cb6175288ac7050cde1c02889c1730136037a888caef0fb1443e0d582dea21b033c17e510b849e09141d751098bda16ca883c2850926209a882c17318ce440e2c68459090d44061e68a0aa1ff0fe424350fd86aa0ada87dc70b0e0143e635e86cea1ef1c345a050f5891e12b2879cd5f18753ad61a08eb4a1e30d0414f90ef843e0eba10cc21914153e5627f8f94a1db17d42e750eb8d7a2dea39ac735003d43a61b490caa1cf118c2e24c138e761d8a161c27d113a228c3d887bd0e5a0a7c60982c2a1cb350c3ec50e38f764386577908ca1bf099c1d150dd868a0ddc13e88ab11621ec43de872d053e0b1486dc1d521b30d141d750d784fa0dd406182c6a1ab06245054e4d86863932544ca89076115962b283f509b12f961b58be48b33166434f50d382a2035a868c5f70d6d433e108832aa19b1524865c7090e0143262a58c469a9b0d1404d82a10f6a1ec4560889d1a9a12b2863c587218b15245c250c38aa63dca860c6b50d6217fc17a4f4f81363d3a85fc0e117f60b227f8c18d0bd23fc285ecf830d990e261c482c702961bca85dc6150d9542e603e8106a16f0e2405d82c6a16b1a84859cc4f09bd42c625084caa15f153c36086f30a220da407f83248f9f1c843e750ad8b1e31b2855c7c305913cce2ab8f32a153030c26e50a78ea6220a852c5490e093c361b78f0c870b1b0c1c28de2a14710dc61d50a1a1420ec408f8c34a143048c61a509f82d6161a83cd0791109427619a86cca1370cec44c509987aa12aa84bc18f06820a7a84ac3871bce1bc2849c2110c1535166a286a0a1230ddc1624d258d863492847caef0d96166e55988270b3612aa846c6bb16f5422e2f3818d186542260b98d41876235043ed5087951642163bf81909a03163c0d88e370f76)) (q (ReplayFast.packedGroup 6 0x16c02f86c31a25345602e805b00be1bc46928d138d82241c42a8b96946f1aac02e805b00be28da5f1c6ab00ba016c02f8be311f62f144918a378d3a220c5558a3697c71aac5f188ab11522c6c57790171246344c4938c8b0be63522689c6ab17c622ac58d90171a2a248a673c28f0512009c4834be380ba016c02f8a378de21bd469286c10aaa241c5cb891310ab0a3c6ac46ab920628dc47d885518d6247c3558923202e220c5558be298d70ddc2c785dd0362339c2e34c078bd2242a355cd150d5521563558a3711f621544558b1b202e248c452c70d1a2521562cb86ab114a240c02e805b00be2eac5cb88550d122dfc5bc89130a92478242ac855123e18f46038c9b0d55301e4918903146e23ec2f386ab0b2e229402e805b00be31ac7c8818d2116301c8b34c6b98d61b0c48383551963187c3714c6b80b6017402f8bab243a2e5a42ac05b00ba240c355863d146e23ec1bb86e5074606c4689861f0e1a182c49186a1242e220c501917f1c6e23fc58689068d57240c51b88fb06ee1b9403c807700ba016c02f89270d7632c442a86810d06175c38786a90be61aac48f890b0b1e06c4635863f0c8248a44558bab16fe2de45cb89130a92128c20484f2a4530ddc46b807500e601a445b87bd1906424416585c9050a02d41f980fb0e3223dc05d874898d717cc635891e996332c449352278d4233866708884a44709bc3a24cb1920628dc47d8613196223fc02d805d0dca0e8c911522589423422658c18d04fa0d146588e12a447016c02e805f0c2648845cb86bb051a356c3668897155648765bf92191225356e19683351b76241a42ac63d0c921bc448f88ab0b1e17740d88854946f240c03c80771ab618f490e89230bfe1a14340870d0c26249c51b88ff05de487a910cbab1706322a51bc377146e2274709521f80ee01cc0fe817903f548766ad863d12061b9434d86a111062aac5018a1f243a15545bf868b0d1a136484885c3242217d448f521d80b6017402f89031ab618f4350888315562eac5cb8885108e235c03488b712260b4c6a3891f0b1e176431f86411216128c90e89270d7630446f2874515e60d1c1a48bdea43b016c02e805f12062eac5cb861f0c16485c294854916f21b0c90dc213120d485e02d803b042604425d5c54f1755484603c80770d0a1a0430f870e9a8f17d46a34d5ba422248c5628be392060ddc02e86e500b60e8c2cb805f0de2384437a8d250d121b0449385490aaa241c5cb88a50c3e244c25185291ab6084c8d4860b06463e44324832d123e176434f91671116061c51f8be3030948464818377103e484437886bb124e1c345a452118bfe240c1bb807700e622ac51b88ff05de065c0fe4a378f7a1ec440f807700e609f48bf9211242e06ac487891303ee28dc6bd52198946342290bc07700e609f48bf8a33035623dc17981faa42b1234909c51d09b148463de87b100ee01cc13e917f035607dc0fd818705e6323c47b520f8a0a1312906ca9911562dfa905c08d054202ac47f5209921e481e24f8ca4a40b0d14901c27d054148065db8272a3ff12542ae8bd6a3fb017c01f84a1085a296a8fdcca5120d47e6379814909b947de2468d1e87af0f5c2554c5580ea01cc01d8c54a3eb0bac35b51f381fe2c8a666c369199947c60d5917e99b3108466c508f8c3a246a64cc07900ee194464c43e1a11e0f828f7d13d07f2419c3f851ed8be62eba666c3af0722333267ec46719f92c4e50f8aab162547ae46b806906f20dec4f951e98162479e0cf82b69a9718746a551e5915622a46af8aef173e12aa8f1cb5b21e92fe6347859117f212ba8f0c4a30a52356c34c509d8d7e42728efc347075d47761bb8a3293d317c44f451db87422c028eccac50de1475e5aa88faa3ab2aac50186f30d1a28ca8e9c18d1f2147462f283db1545473e1418c08a39b05a42c351cb84460eba8e4c08d186910462998410a38f0cec15051c595b61b3a7d5cfab090d470e4058486a38328fc4568c22a36f12346a951b391562a646418fdf121540b688883b098d731ac7facc850de134a650f8bd699c701e403b8ce2987f0f6c5e985a10d1640b23bbc4951cf2448a28ec3ef175d131661f8d29123e17b426244d580ea01cc17180fa898b30fc2eb890b1a52246c09085550d3a22144418ab31556447c48791b716f214747fa84d5092e1264349848b1a52247c61f85d712361a744418aab02421554442890b1566222c3fb911f121e46dc37986ef04a60524599805d00b6017c48191b31f22470422d8417079617d426288fb011a1dda8e0c8d700d222dc4fa4ff59a52247c61f85d712361a744418aab02421554442890b0a3a2acc50f911f121e46dc37986ef04a618f40a48b3311ae01a402e805b116e017c2b284d913e61d241f783f11fea240c8d985d51f22071c47d8719031a01ec14082a29feb235c45b80c1057a3fd28d9cd29123e30fc2eb891b0d3a220c55581210aaa2214485851d1566222c57d911f121e46dc3798369111a2ca405a828905be0b640d581c705c623ec47b91b3003a079c04683a901c930fe4858d29123e1a844418aab110a2acc267805f187e246c0908555223e243c8db86ef0c7a325a8dbc05d00b6017c01f86c1172e12848db51bd8c26322a64bc4070b9930fe64b89270d761a844418aab110a2bbc03c80770d96) (ReplayFast.packedGroup 6 0x2c4c26e871904a646d2452c3e9099920e61648b2f03c91aae13e8a3289ab334437841df80f201dc3558a370c7a077c68a84d5178a247c2c788a5124e17fc3408c1f0c26061c2d18793946a227c64544d583be1aac26a89131982207c01d88fb0f26127c6bd8c4b015d1e4e487890b03be28dc3c9891f114a249c2c786ab05761354538881f1226305c68a863d00be00fc61f86130d32128c69a47938d560aec0ef84d514e2345451b863d121600741ed879308360fbc2f985cc8f271aac15d81df09aa29c40b986e500ba016c3fd87f70ee620e407280e32456026c05a8ca523b623fa26aca3703be18f403c807709aa23dc485879311f6325c4878d77123e17cc64d85cd0d02249c1f7861318d135de2f4855511ae01a445b91ee8f27242c0ef8a370c7a1aac03c807700e62f14174891f0b1e176c1fc85ff183e1a040fd81870c2606ac3c985a2992f077c48584d511ee05cc2aa84cf146e207c31e88d700d222dc47d801d0bd2325c48f88a507f2249c83387d70ed21fc47d080e50836241c04683cb23fa132a64bc05f0be6325a689c6ad05b113563558a3703be18f417584d51a26247a0ddc7870375344e03c80770be6326c34085cd124e184c1f78c69121e339e2818fb498d3155424684d91baa322a26ac6ab03be0bac2aa8a37114a249c26a8c69121d135603a807300ba016c02f850319ba1adc07e80fb1f22242c2ff808d016a0d141fc88fb09c2063440e8b33054d077e26a89130aaa248c0ef8d77123d301e46b80690e921c8c3b2880d21fe3dda600c3dd1a3d135649181df123e176434e888d19ee2214423858f09aa23dc0b98ce70b423bcc49181df123e176434e888f0e5a135447b8173110a211c6738a6717e222345948a370c8218fc46b8069116e301c2ad86ed00b21d141da83b10f562f7c13981231801301e49181df123e176434e888f0e5a135447b8173110a211c6738a6717e2223467b91e111062aac51b86410c7e235c03488b71a26301c5ef4d1383be247c49185d90d3a223467b8f0299cf248c0ef891f0bb21a744468cf709aa23dc0b991e1111e1cb44418aab146e190431f863d0dca235c03c807700d2184c5f186830e1e1b24111861b10ba301e8eb87448447088c11483b697c710e42c644d583be247c49186ab019e135435580cf1246077c48f85d90d3a223467b8885108e28dc320863f0b1e01a445b84ff1216243c8e8871323f6089c37691eb1e063b3c39d44d58bb21a744428b33108e163c03a807300d2017402d88b700be03d407d84d5011a0b9c7c8914b11f606348458fa3054e10ec1a183451dd5077e4918a370c7a1aac372805d00b6017c603869d1116223c57d872d17c6244c67381df06f209241da921102e617d447b88fb019e3c9426a91d283bf2f8c489892319ce1aac51b863d180e1a74447872d111a2ca44418aab11ae01a402e805b00be398c68986f3162e15242ad854f00b22e5c3d584a303be13d447b80b502e6038c48583b5076200747764d139a261aaa776c22104e5398e5f1891312461aac1b8890724120dec51b86ab0c7a301c34e888b0fee16e446b806912160f6c5e884831cc5166e34786910b35339e5f1891312461aac51b863d180e1a744468cf711162bec02e805b00be242c77688f7019e13fc4878ce723f60da43768371120e0a3c16c82df05c60b9c0d58f9111f606342c383a903c547ee1ed869d110a2acc25983db0d3a220c5558885108e1aac46b807500e601a402e805b116e017c04680f305c60b9c7c888fb031a025455191330d121bcc58b87190ab61d22673ceed11ee248c3558a370c7a301c34e888f0e5a222c57d86e506f2092490885f511f6339c79283af030e063419688ff05c60ac2776c92317c6244c48586ab146e18f4603869d111e1cb44468cf71652220c55582bb0dca05cc8f092110bea23ec00e80e501c601ec8eb8f731dda0de45c74f738ab23dca8ebc6ab070a47ea776c8d700d23bb25f1c923098a133c3558a370c7a1b9490885f519ce14142aa86ab146e18f4603869d11062aac5f18e1d120e32068fe8698980f175c2f391d6946f1aac51b85d7180e248c2f385d911f6247c3248b54980f1aac51b8c07190146ce2aa8c5a9903320451b4d158bae30bc4918d15123e177447d82e9243d34566178923180f2f1460388fa982f330402e805b0076017c1478289120e3e440578371122e35ec4874a378d5628dc1b48371120e0a3c68a89230d3a222c51f88831556305c6524dbd8b1e171a60bc05d00b6017c91485551b7a1bbc05a868905be06ac6d58c169a2b28dc1b889070d560a3c1b482bb00ba016c02f91b3121e1a6491688ab115e2a6467b922b0aaa11b405a8b0105b23e441758d14a45b0a3c34c805d00b6017c91692299226344c2519228a45b0a3c02e805b00be155461186ef124e1b045cb82130656149430f860ea457244c538817323c146ce3559207236548a65cb921d8a9e1bba8d9c6ab051e1a64624c28f00b61284624832b02fe0b5c16f82eb01a92f8e02e805b00be1b0434c84a1172d28de5f1891f146e244c2aa91b30de9345662d88f6946f28dc4918be3123e163c35582bb099e29c40b98d15115622bc4588c8319ee1cb42e381ab23c23294372805d00b6241c1d08fcf11fe40be144902ea3c3017402d805f09462d0c5cb4d1380ba))))) (q (q (q (ReplayFast.packedGroup 6 0x24ac0dc891f16fa213c3db818d103e048447b8597007e3a644528903011a2d8a6a4c87f03be24ac5ee812111ee33745c5890f0a02244c485848d17a606e448f487f90fe2f740ef870b1255337e28080d698330234256890e97bb077c4958bdd0e1230623e7c7cf069d30be03a807300b6131c66f80f49833249c5ee8c2f12463064353888515de19bc339860b15fe486a69ac08d0571338e05584ca9973084c3054c2f985e077c495807900ee184c3258680985f248c60c81df12561a744428aef213a241c6178903051e0e446ad86d2985f248c60c869d110a2bbc36981df1256248c60c869d110a2bbc84e89071106280c196834511fe30bc47d8d63123e19442e786cb0356371c3468cb8985f2bbc4238c19024223dc03b807305da07f436581871fe13066617892297bb2f742eb8c6897bb248c5e2892719c61a9c43f888515de077c4958883143e280c60c88fb024223dc02e805b00be2f7417189031ac6247c365868b0d1a1af45cb8d351a91358e4428aef03622a9c6b186ca9aef02ac15b4d6387de06c44418a0303be24ac46b806900ba016c45b805f0d1a1af48d382c9172e244c05a8d1589462a7a5eec87f110a2bbc84e89070516077c4958883143e280c4458a3f183223ec46b806900ba016c45b805f0d961a2c34686bd172e34544818d351a92247c0d88dbd154e0b1431e83690e06469c5ee4d498cb6175437e83ef0a9215b426c89129a6b06ac0e8906b058934560ef892b07220b5c37f8af7035618f46de891e98331a9c43f88851116220c4238aef147e280c84e89070d96048447b82ed10fe01dc03a80730d121a2c34685a3030e07d40d58c1912060b2405a80f3011a02ac568890e983301cc03b81f50356077c4958c190722247c37f863d1b79338e493887f00ba016c02f8f9120f21a7266fc49f01ad1f4655988470fa133060df82d69937211c599903a8b3f0d147c8412183be24ac090891f0b3e28d44458c1d1246213467b8173218d21fe0ef8ce31255212683b8f908b3f048448f858f03be24ac4248bc50b3e326c38589230bb21a744428aef10fe330468488fe9983249c657c3452389326e0ef892b19c63a6c6344c9987fe41222cfc1df125621245e2892710fe05cc02e805b00be167c34c8c811f220d1432590771142228c67b872d07620da4852858690ff017402d805f093e1284489887f172e152c5c28c67124532060b9828b0512241c48186bf066a0dac81686cc8b3f077c495864b1092017c01f86130c12167c47f92250859167e0ef892b178a249c671870b1246167c34e888f0e5a22145998aef0c2a185c0b98069116e06341a2901d1901325e1d883b7048e09ca640c3b1076e1cec12387a504e521260ef892b195e21225e2c1df195e24aa424c90f0242247c2c781df1256249c5e2870b19c631a42eb88490b4131a60ef8cdf12552f164878121123e036403488b700be248c60e8885111a2acc5778cf7178a185c30a8c670a92307c39d880b220a0f6c204850b095630ec24584f31225307e04c913917f31a2c5684bc58242247c60e888d19ee22145778ab30bb2163c03488b7187e299c2d086d30d960f74112868b095a026439d880b22090486090890a950b05e46c347d19bb612aa211c27d059107ee411850e8317485c5e64121978a04840ef892b01b201dc03986510372248c0c58709124e05cc35388851106223c4238ab315de280c50f872d084623ec2fa85cd16aa35241f789030fa22a140c381fd05f20a340fd890f14621b2a0fdc1fb0d312a1646b8069116e16a42d19133229a0f64348834905922f7c05b87108fa30d1c5f8914c88472f140c581df125606e449186a7111a2ca44458afb110a2bbc55981730e12249c3288121003a44fc07281e5031a23fc211890f15fe241c1458c808847235c03488b7013228c421186ca8317077c49581b9124619445e2812100f201dc34286830bea184c47d801d0fa2175455081810d4622144458ab315f61fdc0f2818b150a243c38983db1dee2fe2542c1df1256016c02f8699093e12842bd86fc8fa300745e2812107de1f444818a8507de2f141ed890f0d46222c4418afb143e07940fd818d1ac51f461f7801d178a0484351888b1106223457d87f7143e2ca40f2841d083606343e883db11fe244c4878c17893e34225e2c1df1256179449181b98e163262090c1df125606ac09085d70ca2173a090c1211206242c0d581b90baa173c1f785f50be623ec49181ad003a1a8c445888d0fee2ca420e841b09060f3c73988d700d222dc05d80b713e91f4605f8e2f0b06038a0fdc49f1ea6244a0dcc1df0cb624aa090c1df1256196c0908923035617cc2e74121921606e400e81df125617940d585970b7204840b986a7110a22344478b3316521cb407180b503f60b7c1b483910762241c1968335124e1c2437041fb80ba016c02f8289051e3e4442f890683730a4402f805d00b623ec0fd8f9103be24ac48585e5057606ac2dc81730d4e2214446888f166633dc3968bc505be305c12781b90f0a1e243d187d10b0e05341c5832f17c20edc5f88272982f077c4958bc502e6036402d803b1f9a0ec4483832d064a044c42a80d4978b0da41c88fcd120d07ee0d5807700e60b842fa81fa965f1904708824f1b7928de2aa8a1f1556235c03488b70d1a1a4c1408b250dde) (q (ReplayFast.packedGroup 6 0xb4c53b892685a70b0c25f83cb0242246c6978923077e24ac6128cf905a610448fb890e877f048448d8d2f12460b0c25f805d00b6017c01f87910d3a220c55583bf098a1b8c1aa890706e21b0c70e8d25164a15242a7863d12262e5c2828529242e182a262c92305a61044267920e877f048448d8d2f12461e4434e888314061b9436484bf00ba016c02f803f1f2213142fd85ed11f60efc48f89071902244c2828ca5120628de1bb81b122fd141624f83e6898b048448d8d2f12461e4434e888516660b0c03c807700ba016c02f85b10d02061c31e8be11aaa241c5cb84c51226128c69944c58242246c69789230f221a744418a1f110a2ccc16184bf099e15542628f01146e141425e8c39053d34ce1698ca50dc6240c19691668f23048448d8d2f0f22248a5fac16b17e934b6090891b00f201dc6964d0b893e1a6266acab318751e462ef8791123d22de27386b090d72e2428344bf897e048448d82c30b5d12fe090891b097e17e449144bf8242246c2f684be8d5f0a3c1c882d6897f1abc489891f07f2175c090891b0bf60b0c47d84bf120632042da81870d4e06c446b88b71116220c57d8a3f1406287c2e485cb0d1e1a4467e8f250c8e416c43544bf8586048448d86af1226247c2eb805d00b6017c640892b19aa3e44351888515de2ccc2da818702fa05ec68589270e12309461584bf22e61c02685ca6f120e40d419691c499ab048448d82c317b53206090891b0aaa1a9c4458883147e342a62ac4e1183329f45924bdb833e16d257ec289019e0b8c16d46af8586048448d85b502fa1a642518d328587048484741df803a2bf464740758512361a01ec17b0c1500ee03a889d1636335403a88a30e5a228467b889d1abe00f416181df0242246c0cf803a8b3f1aec5bf403b97d223ec48788d700d222dc01d832d0d32122c2cf82b505e223dc0b98a25095a12ac2c68587076209bc1388099086e1cec811459f8916306201dc03b05620adc17880b080eb00f416181df121e00ec090891b0d961b4c345832d00ea167c49182f123d1167e196812112362b4404691e680eb048448d819f056100f601e805f00ba016c7c88d5f00e500f602f805d00b63e4401e8073913a41da01ecc81120e3154491805f00ba016c7c882c303be243c3d88a991baa244c5ed8c35187623dc04683cb1226017c02e805b1f22243c364807500e600f401d86af0b3e03cc05a846d12560e441b38dc705ad1abe090891b00ea01cc02d82eb1206035c1a2827d01ea0a7c35781870b653bce25286989bab017c02e805b1f220b0c0ef890f1baa1c945ec4dd5899e1ec462a892300be017402d8f9103be048448d8a7104fa0d1414f81870bf22972640cc551246017c02e805b1f220b0c0ef890f0d7e0cec368889d1abe1ec4392827f06760a8404a8a6f030e3bfc090891b11ae01a445b84ab079616cc2fe890b11f60f5c1e68f6698ab017c02e805b1ba90b0e62a805f00ba016c161892319023e4474dc6bf2135320614589070d7e28aa40fc6bf067642f2161c121123617e4161828b120e1afc365889715560a2464088f717120bc435b870b0a0224ac82f891285870b0c47b81df121e017c02e805b1f2209ec6a642c380be017402d8f9120ee22746af81df007602cc40f817d00be017402d8f9111f6243c090891b00ea01cc148859f068a41dc16180f50a021abc4898cdf9e9616ca161c903016a0b0c1b58c558526241a2cfc03b016601d4039805b0b3d207e090891b0bfa3bda2cfcc5519be03ca0efc05d00b6017c0ef86bd0d7e2e5c679890683bf048448d859f1246207c74d81df1af6244c5e2891f12160fe477985fd0d323bde090891b00ee01cc0cc818103ed3bce02f805d00b62fa47c88f531a87350c40e4e9b8b3e248c0ef8e9b17d200ec0574e9b8242246c731c5fd1891376e1bb8a6116f12fa6090891b0bfa01dc0398be89bab35247c84d738d42221457789f8909315643ba459f9592017c02e805b0b3e21226b1c0ab1a4f0bb415a459f978a247c693859f1a11356e05585089a932b2483b4c7198e2225a5f4c1a517d1328e19d86cc98d30cd444c4c498a0630be17986b683bf23ec0ef8c2f17b930fe1bb917e985f178c485459f80ba016c02f84a113e21af45cb41df83be248c02e805b00be1a7c4428aef0da61b2c35e86bf172e241c25086990516167a43fc1810d31077e47d887f03be2f7648f8bc5824246ea0efc4fd03be244a5b1d0ab10b5077e090891b0bf2242c0ef88f700f201dc5b1892b0e1635ca5b1c17307f2235c03488b70aaa419c62f487f8242246c6518121123617e40ef8d6b12561aec47d890b11ee00740b9887f11fe0b9448188a50ed22aac5bc8fdb1a11229640f80e501c6023405f8d7b122521fe47b8173121623ec00e881f052a384c1a282f5113a228c3b6872d01ca30a41d8808d120e0da42638d7b1891077e40f81211236017402d805f19ba140c7c885f91ad624ac7098345113a1ec435b82eb120630bc13e920a8243077c4958bdd0e1604820dcc58f187d048643f8bdd024223dc0ef892b00ba016c02f8d491f2206e463485ff123e23ec4858b7d109a2b0445285030a02243c88f8912914b077c4958bdd0372247c2c78bc518d2242c2ff8bb3124e21fc4528c3f121d229643f805f00ba016c6a48f9118d22f742ff88fb03be) (ReplayFast.packedGroup 6 0x366a6d9c03b1b6537ce01d8df2979700ec5e54a1b8076286a52fc03b14bd009601d802494ab00ec52a40478076011a50bc03b142d27fe01d89fe943300ec50c520f8922124c4fb520b8bb2063c5338229053d48264e5912313c147f62c785d90b4147ee30f860ca3df00ec29a8531008d04be055812d025e416434b84c6a3a70b8c05591d2a3d70cac8f4c127022547861738ec480cf00ec2b8857300cd2b7601d8adc889b00ec0d290410b6611348ce51db94da280c83591d78d220b228d0c03b2341474e82c82b5238b08e48ddc13506c946d611e823b0571469e7d0911121393eae2c28f031f55463601d89ff0c150c6601d835906ae0c640238a1b085214aa5e2c03b05b6174c5e285cea30b04a481b4df582c237d28c1c3f7090610728b9c1b10bba163c0c685a5108a213c50187970f6e0b140f183a5053d29de3468a76a2bb1bd48a6cc851b79447e1bb86f4a20b1a3434585551a3543fe85589e10d7a2732855c6bb0d82272a63ac61f007631d436f835520f2423c71f90ab133143ce1b58d16a18f1d5c3b14c75807641e48478e7f18ea42ae09a904f0882426e01d864b1c3d423e01d85370a72413c6f850798076463436e506b8362178c2e4505188e610b2824c1991c4940ee3338704828b17642478144a06f055c08850358b1e1c4a812c26704be182a811c5ed0b9d1e1608683288eff1e143bf501d87320e5c7c8500d836206427f8c88515de0d243694fc58a2a143c0a390b89f5b06ac6de4f8fa1e622727b3c55518ba123435d88ab115222bc6af8a9915de33dc61d8c3509b2322c367916307ba048c1ff86171f553d4e2358fae9e97009c4b04c718d7631c46454f25845609e277bc48d091e259c2b689689dcf07040fc4edb839e173a738c479077d285601d8429021a28540234e6fa13a2e0c6b64e5595de4272728caab0fc61bcc377850f04a611845e84e3d92c20a0c4af4e1d8a96161270bc48d1bab418c3654dad932206344a54d3382ba0e6a697c52f0a4e04a40884d2d8082151a67cc6cb0d7e41dc4b04cdd80761c045e286fc999b257c497896119530dac7d24ca792da449c49f4a0d89222832651c17317522f62640c1c305ad31060bf832a98730e5c8304c078aea2c225f4c27d017e026c0b98a3317f6037a5eec91712852f160ae8a549777099425f4a9f853a2a7a5c3c68f1ca92d1e2468e6e8373176c0dc4053852a014a2a1c03b024a011a29fc53f0086150a588c4951ca12a7e006918294ef1a448c24a718d862c42504c00f22b924ae0078a08924f00648284923852a009a10ec6bf0439235635f88d480a71b94029491f802e3b6a48dc28f206d244e4668ee6921f0bfc71e490b8d7e3e3a483c6312019240e3628fc49063177441848ff878e39c247dc6bf194523de2ee8fac91af01c481145618d821582452c01920491e463618e168b6f1b0c6d64505851e40d2262c473081112fe01d8066882325640e389d6877f00ec5a342d3936a278423689c0807700ec48542c38ee62062090c6890ddd01e61e585b680ef2ccc620406986d21bc202fc3811c6d016e0d58e36807f067c6c3403b8242246c03c807705860b4c493803b124617e469685b10d021c2c0c3863d125601a402d8903007e23fc5f482e5051223ec02f8173003a062c3ed883711563e846118907245632920c5c76d060a038c5c381e480bf048448d803b1246016c2fc803f11fe0b4c49382c31a5a1c2c49586bb00ee01e4340863d11ee29c466e8c23121e12348f2403f807e0b4c493803b12460b0c696870b1256017687088a880b700ec49182c30242246c2fc85b1030e0b4c493805d00b6017c01f88ab0f62062c7c881d9868a32da0c5c18b121e00ec4918be911f60b0c01f88ab1906357c034807700f2048448d85f90d0218f425f83cb09562f143478c8d123d062e01d892317d223ec01f88ab0eda337447b8173003a2292034c03f00d222a201fc2d3124e00ec49182c31a5a1c2c49586bb00ee01e4090891b0bf21a0431e84bf007e349461186f1120e244c1bb8505194d01a601d8923058634b4385892b05a6249c577908d11fe2fa447d85e317b900ee16982c300f201dc34d803b0bae1044387868680770b4c493803b12261a744428aef00d2220c501803f097e14141618121123601e403b805d00b6017c34c827b03161a042fd85ed11f6247c20481d9120606c416282c906d602d44838a9f05162e5c8758f9083b300ec48982d3124e00fc25f850500ba016c02f8c4b194a3e447c089068317192c034c03b12260b4c493869d11062aac01f84bf0a0a1a6c161807900ee24ac38786bb0d0618f43788d25195100ee16989270d360b0c03c8077007624ac38786830d0e18f42eb8ba5184500ee1618121123601e403b84110d3a222c4418a3f143e192c34085ed123e0fe401d83bf0316172201dc41105a6249c34e888b147e220c50f888f0e5a048448d8077058601e432586810bf623ec2f6891f0fee12fc1e583f9082e01a420d801d090600ec21c8251036207644818ccd214a368c603816b02920ed20c5c121123601dc16180790d0217b448f84bf00ba016c02f803f0d1e2f5c2a4854b0c162e5c0c583e680d3120c1698927007610e41fc812111ae01a440d8fdf0b96052c2c181af0446186441489f288230b0c03c80770bae177c5dd8680877f))) (q (q (ReplayFast.packedGroup 6 0x227444b8b1b15561a7437889dea5ef04cc09a82b6a5eb0b8496852f3931a02fc49952f1940a1b3c43a889ca5df0b8c96852a1a5d20442703c2091c0e12fa844d2a1132e27744b88943065e4222950d2a1126626544b0834521114a8635f83350d9e4b9c57792a112dd28164cb898513b22774502895aa5db2bfc4c848758f7a2c6c34f899512b2275c43a8982a5d70cd457952e988960fa292bc26724ad4b9e34e888515de1b3c8448942a5cb468415b52e3894236a429352e18d3a264477c89d2a5bf099c30452dd89f613cc2809026a5b710fc1f3517592f645d44a852d9932a25bc13f830ca5af08fc02352d597ba25c27b5cf6b11710f4613f83d0985b09fc6164a8d951a2302969c06507354b4614482b4a59f36b44b04ead9d5a35b2966c2ed056511162228488a5971ef458d869f17da260a964c89f21394aa6021804506c9044695481112592409425f44eb89d6101a964c16102b22f32756cead1f410d8e0c588aa82234aa408883630b5a4b2425f810f02c214ac21483e6a5930a4c131820d841a0612963c393072a12fa1b1c36302234aa408852c5993a1b0c4cb52c392ba276c4ef8fb3130d04461f583e70b5a010c21f8111258305840ac852a822312fc1df811104be14b434b8184a57f0e641cb84bea5534aa4250842b0c12495429352bd804e265a95dc1250221306e4e189db183626a243fc87f0ba94aa621592a8971b2e3434e40b381f203ec09580b2a56f264c4b68fcd127d4aa6954806300ca4adc1d052b9931a12344c552b7a552018c95a811100860f9a95ac5710a554ace4ef8d1f136d45ce13e9172a56327842aa89c0a55f15544dd52ad8aaa26f2955c9c3187626da954c42b23494a9e2aa89be909f1cb442752a587ce10fc8d252a384fa3eca1b1c36323494a863dd88850d3a260c4a086ab137d4a7e1ac8046a53b11141f3529b821a04c419452998c261b2a94bc9f705894a5602392938852387a948c28b0c1618846f98785a3421e12428c15d02ae0caa1bfc3ef07f247b44ed437d8bb221446de416986fa0dfc4f9414b82d2161c0a580e2941b28842598a0d09554a3e1ad86370dbd43f614590fc9f173e2c2654f218a663c82946c6830cfa095411585fb04f14a2e61d84ab091e26e2773c1971dcd4a260878bcca50f17ec2265285850e1d4a941c19914b94a0625c927f89fe46c293ec4ff24ee02ac263844b1b2e413c93dc1a1057149e627984f5080a033425f473582e205cc39a4cd999b2143a93bc0ab1f2949d62f885ce9d2b040474a52738e123972938c3db1ac949be14881cf05be13c471148fb867623ec7fecffd061949b608784bea4d72c6408352698cb24542933c7ab192d49962648881015d498e0c38fa8a4c3070c16e525f8bca1a9a876c65121d944d61cc9134a4bb0d141d8525b880a49661c6838f097d495e12c8682a4ab11f40b08267097d494e877827103d13d7e0b68f5ea4a3175432ac6530caa12fa11bc6850cfa08dc13c47818f021cf2927c28905c236ba926c07b0191492e2ba92489d970cd47d28ecb0fb14926330870499030a241708c80a48f2bbc6e25245833e0ad2921c3910e0949062468c6c9fcf428c7f350b3891a42cc34e523f9b121bfc91dc657097d1b6e36d82b3014e27fa91cc1c705b532b62aa86bb15921b3c3508883111a2aac67b8cad16491dfe3bf8528a45b12845e6877f8a4e0434214804683270d1488583af053e43c40ea81b70efe064a915c89d16f5487e3de877d0b26345a55bc4fd156d39765e58e5d0dbe1b7429d904e9d830f6c7608e1ca2773cd41854ecb95de485a72ec635209d12e690f888515de127c25c89c1245a291657f898c8b33083c25f44bba2761a7a25cc61f093e12e44dd84a1137248b44c686c50d2e122c7658d97097648e44b3832f0b32270c615822f04720614915827f148a1a7c4a88885038239722ccc6c506e22b8c2cc88aaa4731a5c0cd835b056d3b2e24f84a1137248b44c686c5184a3b2c4e1459996361ec413f8be10b321df225cc49f245a263425c8199033a067c6cb8625247112e691d86250dc612e42da523d880e175291dc49f245a26347138967247604d43178c250b62270c2fd8052a477127c713922d131a2be42da85b1097217ec91ccc25004d389e91c835b06ba389a91cc697056e48dc25d8af90dc548de34b80ad056d48d6371923386b20d5c02352318dc21b741ac8af89c4f011c57c8e26a45f0ddc4bd522da45a487c4418aab093e270c25089b90d821a5c71c8ae30dde0da431e8e30a45b127c91789c10e1248b45e583571b2d284e50982c4a45f084c90f888515de127c250864b1372182c3098dc4a45b1c248c74cab856232ac15b521f8d3e175c24f921f137a48ac5c0c5d31702173a915c49f243e26f40e089510bd62672914c2130309487e24f85df13392f463788b1717a1472e11491caa1df0894877521b8226011c0ac8def86ae37ba90bc50d10fa1b3a908d21112aa17844e752118bb2179c4ab519393a6179c4ad403b8076464a8cec03b2339468e01d91a2a31f00ec8c7519f8076467a535c03b14d5413e01d904e95f300ec57c4df1807637c258ec03b16392c1e01d8b069e7300ec79c48b5807622d2714c03b1c510f0601d83c09c4300ec7104e31807638c270fc03b1c3d365e01d8d968c6700ec3194d9b8076) (ReplayFast.packedGroup 6 0xa2c1169380a637163c59a431da636265a0ebc9c1134e2cd44ec40f5863a03d40eb938d23de183c290931ea71b082c8f7538b931225344d1839d12ed4e2681f889ca70f3c9c4cc531f8526410a920c997134e27644e08985136a0fe42aa8283248145a68b4931ea70b0dac4c8538392ca06344a75381a3420c8a9bfc37713054df65bc897e84d3070c134537b891a2f5a9bcc46f08fa1a0a9bbc70b1b110c7607a81d7063a4b0e8d2852319d936ee1498dba99db0a4c676431d83ae4b0c3bf820b0a52043c293842b01ea0c741498322863b0c7411c8e311c4a12fa9bac8471f454dce0de8268a6e306fc16b81f103094dbe149821326db12fc087832aa6d711e423e85d4a6d30a4c10681cb097d081e1038184a6cf27544ae897322e6261a9b2c9db12ba26a44e1898720a62512984d30912b54d8e1bb8980a5871284952d2a503ad364e9a0897a9a072cbc507420d841a12fa1f5c64b25290bf66c983e883af075c1f584a105fa4b0c6d480430896340c293457d80ca15f29b0c4a1264a131a9afc8ab1c314d764e7895710be25b2807c18d201e217a9adc9ef0b414d661ce9355859a2bfa8e9c36b130116b63d68a0307390fae17e83ea862b123455e42fd8bf2075e17e81d70a662ef20ebc3150bda075c17e83150b5a175c2fd8bbd0982474c4ca935513ad34e64d289df137e21d469c8b24a6ab25644ef89dd15fe3f8444e88a30f7a1cb41ce8fa11edd474e714828d056e0cb434f8885111e2bbc3969345132e278450291d31852250a9a2cc9d0d9d4c9e4ca92f195fe3e3e5c18d249c531a7c4428aef257a1e0664e86cf066a2664846896083af0bf418a8bbd0942175c0eb899513ba17ec65d89830d7e0cd41b592f0873b06c46bc41d781ea0bf41ce8315177a38a48f784c1094216b41e585d70bf6075c65d8a0483af1a744458a3f0fee221457787811f1e4b5c34486bf1312252c4c98961131a0fe465781d708354b5e367833516f625827c7cc4b056e4d1415c4e299bfe36e423d84088f030cb41178d370f01360e19a834512c11e0636786890d7e26244c98b35131911167c78afe85fb0bf42f6831485fb0c543c084450bf61b74371832d0b5a03d41e585d70cde3854305843f08564b6c0ff822f209e1284714817f024e04c42948d830a920bf44ca89df12de1b0c1b8827f266235b217ec6a71116220c44787f7147e287c396900b004e26244a5899313324b5c27f84ed05fa24cc16e92fb184d4b5e4cc88c10a9216044c6813917ae3f7c78083f90d1e126431f891f0b91446e1b889889e8b0cb404682b69b0b36144cc4f3f86e2264a43ad2a713bd19c67a289b6888b111418a88750942446c3c09358888b4d5418a88750942446c1f287810b5a11142fd85ed00c207442508f3f0bae1c3c99b863d0ce2181c96b8bcd0a9215bc99352d7a5ae0d841468184a6b311149ab870f266d4d5e32784bea6ab21d49a9c4a119754cde946860aa64f4c9c69988ab1532320c58d869d134a275c7ef89bea64f277c34e9337110534ce6928d33132d21d618a85fb0bda1e042d683cb0bae4b6c1f386090c1e18f4326859903063cfc24584a3256621d4013934d264d4b5e995810b0c0e4b5a9a8cd2525f61bc288dc42b22354d3e2cc8184a69b15544c6534b95fe26629a4c28905c20ac299bd33713b6270c4d483f91fb94cbe69d899885f3009417c81f4862326f4623893e8393072425f424b8622092c18653218d7e4cba3c0c7810ae64c829a3c2f701e54d1614682f6a6870fe48355175931a25ec1b59174a68325dc5eb89808f0303d488c878083931a5c0e482dea67f26c44d58bd713351e06325932c83231e040c8533d86d625e299dc28313054016802869e9a3712341418d1aa673264c3c88980a66f4b146655335832a0612999c663040a182a97dc37712e90c5618a84a107d521d602192a9056e4bec0468875132a2e344c548759a4a0dc443a88aaa6631674185532f86760c42996c5990c150c569748314a64708243074315a6460c54021843f1a064c32995c10b26533c540235327804e26544cb8999193a332a992c527262614b2991cda90c021924304532181ea445298fd2bb056d4c764e089d917ae269a98dc36b130938f63888f629afb35f471e53198d2e0b7c16b82e315494c5e16b81c9097d4c561c08978a627056c95d5311932e0e044c250d381fa434c07c530f86e22642986cda907d2112c293530b86e2265a984c18d12e128164cb898506d62812983c99712e23f344a152c38bf20fa2950c20b0c1d0c562fd83e88223261c4b9827d258503d6088930701ea4a842d691ef0942082c34c860b0ce20c52982c9c112e22614355894288ff15c4330847ea5cb192c3054dff8ada37fa844c28b25c9381e190852e863f286c1ab8f38862b0c7c18a823e81eb044407a84a117790e7625e8bbc81eb03d465d839c9a67308c4c640f5a54204440f985f901e907ce28d86fb0c1103de4ca872712dd03d60889305204a4c1c26084bd0a6647bc9848e0726160da42eb839b1a6642240a980f503e603da985d02506d2175c44a908905ee34cc07c4e07a04a0e647035309a44a4c1e5de8110a60b409408884a3177a12f48f784f502ba381a981c02713314c064db89731946251297fc9b5091a270297ec98b136e014c4b252fb856e0ac417180b0a5f3)) (q (ReplayFast.packedGroup 6 0x15642ad890b279e2f7c9ca86f080d315642ad8fad00d1218630b833d1ba50c9e5508326830b04442eb88610c2606144e98ce10d3906164308df30c46184c0c292c50a9204442eb92e1094247bc94d8527024a36a485852e18d3a22144238aef0d960c9a430c861030a04442eb92e09df34bb44e94861a6e203d42a493e703a6175c9e18ef913b2269c4da858f23a21a744428847064e089c9fd829510c14fee4da89a713b2163c8e8869d110a211c193822707b623c446893f9a10e347a9e1c4a123de4a6c29384290a8642c277cc5d70d3a06142eb8ef927854fce9cb932da65a12fa69ac1871a694f0e46088e1120a4f0c4c9532d8c9e4cb29b8c185258a4f9c2eb93f30d3a220c55582091e2a18f4378836926220a449b853f3830a4fca3aec8c112c22384482875d132540de81b9398a7e7175c34e888515de4f9c13b92c518ca4cd60ca8209047d218646888f1134e26d44b883db0d3a347c442888b0926124438c8a8b15661f443fb88610e6212cc30d809b27e546f600f841ea06b2bfc4c94d0395fe26220c2c5490222175c0c286130c4648b434e8885108e2bbc8de89d3064f27644d3903513690616088818513a61aec9f385d70d3a2214577832716f625aa193d3f1266906162a493e70bae0c9c91693f1030a27649d2896c830b1524916820b03091d766f48d02864f175c9f385490d3a22144238ab315de222c51f875d11062aac193877f09464ac410986970c16183c31e85251c220da4195432784260c9c7d68546864f043419353f785260ca299ac2130f0a3eb621491a48f0b0a2c3c280468ebb4fc47d689a3136227644b683db146212ac36784b3053a1d727d6c20b05263c5499a863d1f5906160ca82931e2a061431e81ab06f94fd628f92a0a7e7007c21c841ea7e30d4413b820b034208fa2c4c80b0b11381e14784a11c0e38c4326864f097e043c821929a9c0f0e3c1c684bf08561934703860c9c630a4c71853ef86f24e7a9f6c7b122814fae31f83ff0b894ca67f089948b1327cc243816b0b1101a64ee86bb279601a449088ef119e18f432089f30e76045c99447938c2a1e4c20053e991ee27bc9e053e782221802916d1ef24594f960eb8046a7c7319c49953e198ce250a9e5c28b23424f2a9efc215008d4f76036806f07694f6e5e693d9a1624cac95d53d7a46632c29eac02713214f4e22b8584a53f161c2c281410e8a202424383dd087216826f7d3cb1bde4a7a9e8d04f0dc54f3e4858ea2a79b095430653cb864a0c8c08693b6a78f0da479f93c726c53d5e2ac888515663d5a9e4c36906e20ddc4c58979278f0a3c6f793aaa78b223467b8885108e05cc5f1858d086e47f29e1c8851116220c57793b3147e2aac6458b2f0c2e4eea9e0c617068e374a9dfc4870b194ef6038806d0b194eee35d85590ab627cc89c873aa77306bc3208dbca76f082c02353b5910a2bbc89c53b395de4ec630a8c8aa75f006400b85c8a75b187c9d5820b06ae0a4c6dd939724da0ca40ac84bea757286c3bf53a98c820de437853a7885211428efc27123bd4e9634e93a3963645029d0c5d70796325407a539fa27244927abc55b1ead10061ee86150b410f0e23184d10786100275ec63f1d7938a605a80e28f3f1e7c5f04d9994361b8a291cd251315044608885ab0c5e16d429186dd1e7208e450d4d37816a0b6a51dc5930b89279625089e4903704a429742c187f20b0440d4111822216ac30e8a3b17b627844cc861d0b5625cc13f833b0b6a277c4b985d7030e366251dc61d0b562f6c51d41d7894202b40eb4a3b82224b1430e85ab1c5227744b7899504fe0cec1b88d370f6228ec5374d378f9222ac18586f103fe34da714c1110bf6175c714539d867609fc185539b804e264a721c1af1c8505b60b68a0e8b5716ac07a539384260ca2088c61d02214dfe9bf89dea53747bc5e6516f84fa258c9a18946961315c4584431f934e0fe44e0411181ea04442da831f0a4719bc01e431f863e1b720ebd1ef0995044607a85fb03ae2f6c9cb926d097e043c6768369071e04420efc4bf021e077a0ebc1d701ea49b49cb88790c1e148c25f81df82c233b20ebc5fb01ea175c0eb8bdb272e49b425f85b5021e061c0bd860f033a10a4023916f052633b494d922d10a20e3c0a9934703bd45be0bd819d008e0c9e14981350651075e07a8bdb24da4e5c07a85d7064e1a742da817b0c16183c31e81d706d212fc8b7810f0d2e0caa0ebc8831556222c51f86f11c221a240eb516f885205ec25f810f0a524e4c8b78546a4db193c8494855a04a3732193c5fb01ea175c34e8883155649b4193896d13b203d42eb88550b6a26040c3834522cd49b69cb88550b6a05ec305863d0c9e49b41b48e11254549b60bd926d27250c9e2eb869d1106280c55585fb01ea4e5c42a85b5030e05ec9cd860b12b625c44c2864f0362459c13e84bf058a0cb40878369064d4e6e251939702f6182c31e864f1c220da425f810f0a52382c1935399898a13ea9cbc42b0c9a18226adc4c31ab6132a9cac6410e894e4e5e68327047247ba696c0451a59077e4eb89b312b226944b78983128209f40d881dea54727644ad89dd130a4a8c4b85391868a25ba9c7c55513554e3611786dea6cb0dc46c25347912a4d1a993d32713bd4a96338936481eb03d49525381929e06c44bc531fa112) (ReplayFast.packedGroup 6 0x19a650d861f27ea19a22cac5490c3e128c2ca8533179a149c26190b1085213fc9e88e9e8b2b16544d189b10ab615641ed84a30a924eb44c986c3119a23b448e869d11062aac30f92f90de23cc47df52f98d8623b448e84a30a9218f43768bd104824be42948527085210ac99584bea5f33c5450d45958a921a744428ab3094619a42ca92cb8d862624518898a8b2b1524251858f0d3a222c51f93af110a211c180888315561fdc1e192890b2a402e2a485270852187c9e8869d0786163c334888b147e4ebc44287f70f8e1bb423386410ab64b2c1ed900b0eba27ca965c52901fe262c1e88964a5131a741e185490b1e222c51f93af110a211c180888315561fdc7ab85958de217146de814d049e118c9e483db2016165468f4f579436187c31e8f148ebb163c34e888b147e4ebc442884706020f6c79843c38a92163c334888b147e4ebc44287c71106187c484899b131215642ad875d0a4e10a49e8896304fe1d4c66086ed0706171439187ef078533062948bc781fe0f423aec8831556286c3ae911b0de11d762c7888b147e4ebc44288470602190410a89091ead19a630f93ab06ae05be13b933480d31d740b7806926522772106c291198105be3ae85d727ce269403489dd0d76275c08889d10b1e248447788cf02de12845e388ab11521d1c54c8aef27423044965820d137e356c5eb8f0112de12646f490311415083633493e702de1d744ee86bb178e22a457792cb041a193432784bf02c24a22106c11102de1d745e385d713ae2744455874704194b2e8f786cf0c4609dc1969334978f1d7496589dc8ebb01a408885d70eba274c35d869d11062aac379930f02221d745e389d28ebb175c5d2875c9eff35b44c9475da5f24b14034816f0bae1a744458a3f110a2bbc37985d71e7e4c2c70c877527664e749b98f7f20620dec3ae539d8942312a9b9cd6d12c14be62eb8ba525f219a67188ced0cd24d6e08793f2a5f34b2c03485d70d3a220c50f816f13b2221442382f90d164c741b486f50c7a08361098a5b05263884305842b0082184c9168a670ade061c1df820ca59701a435d82f8974701c4035891107f210721e4c3f91c5d0ae62eb8ba2830b18847d6416f80d204449f385d70a1a05bc46788ef1242275c4e889a513ba26cc2c786bb1ac20ae44b783c911521bbc379863d030a0fb66b689948387070c25f43c987b6163c4238aef080240c46f48bdf0e7a0fb45458427104e0a0438c83f307910ae64ee89b32652277435d82b911520be215cc5d7134a1aec2c78d6107b6211c5598aef14d210042d08187044e4b2c4578cf70d9e161c259832d011a0ae40b982ed12814b2e35d892111de233c37786f30c824e7a193c29b095d05be03485d7064e4b140b7869d11062aac98586f282df0c9c96280690222175c965816f0d3a220c5558f3f0de54b2e2eb929f9bc226427c7c861279d381e6b6898a9bc32e946b643278222175c5e389d3134e26d434e8885156628c42eb8111178e269c4da869d111a33dc4418aab13a60c9c4ec858f23a2089c49288f100d2358437786411d9e186c42e8745199f05042c34bc780d21aec2eb869d11062aac17cc6ef0de60a9631e818586d238c20b7c6bb00d2175c2c7816f1ac21a74442888b1106223458d884715de4ecc5558cf70de628fc37782530ffa0c049d78da1278244920b7c0690bae1a744cd890911c6163c35d85d7110a222c441888d108e28fc5558cf7165e1dd494f4069830a277435d811113a2275c2c7854927ce01a4250816f12de0be44ca827f054a47bc94d852701fe10a42158047021612fc3278275041e4dcc9f983690c2623ea152c99512de04444e889d70b1e26942eb80f7113a1d1c60888970f8a22743d8855b0ab2085413f86bb13ae248447788cf25f20a946f08f6e854b09fc19d86bb07022f1c2db939d0c82046c02c82a50f423de217cc96f13ba1aec2a485d7245a188c13b80f51c0e4cd44c1832d047209f49bf914125961ec43de877d09a60a848bf89bf011a06ac7ca82f882df01a42508549022205bc8f78527261a10a49f2416f830a4f9c2a4806926b626544ee86bb022227444eb858f134a248447788cf0bae08543118277034203d443a85590ab649dc012894127862274450874719ee304497c816f1f1e163431e8481199d4be65ef8ea30e8a190497c53c3a762242c2ad8559124223bc4678ce117be22ac3a28c830c8236f40d581b303ea0b844c1535ba5c248b2034c18513ba1aec08889d113ae163c4d285d713660f6c03493c312de4fc4818861726b54fc646788ef1242265413f86bb0b1e4fc444e87471abe1df4608849309221c6439e809d1a554fc64ca833b26894f0e0c28069132a26cc4ee93e7134a04444e889d7124223bc46781d30bae0a549cac3db0b1e1e4c0dc8617278633849ca889ca7870f6c2c788ab272b1d1c6af8a69210e12aa034c185136627744d2811113a2275c49088ef119e175c034896f1e8b0f6c2c785590ab61e4c0dc8f450c2e22746af8a0c9e8b1aec8188de917be1d143208f4510a622a49b8cdbd049e1bc27a2c3db15662832034c185136627744d2811113a2275c0348613037101a61458185134a04444e889b307b6277435d89d70b1e175c3c981b90c2e01a445588a90e8e357c5778a6909661b3c0c38f44a5c3188c9f84ce18d76)))) (q (q (q (ReplayFast.packedGroup 6 0x175c4f089df0d3a2214577834b2695020604080a08697175c034811113aa081c2a493e71352277c34e8885111a33dc4f089db0b1e211c6088f3b0e1e4e844418a1f15de2c6c47988d312523dfc4b9834b1a42270c5eb8f010d16126471e4d21868a12842b5856f097e09d432782111f32184c6f989f90a6a34827ccc6831f5e18327bfc5d713aa15244d489df0d3a22144468cf713c2163c4238c111e7612847bf8d5b25c247ba7bfc9d50a9226a44ef869d110a223467b89e10b1e211c6088f3b24ee319c4a24f3b95de2acc4ef89e111e6234c49489b71e060f6c8958c9320ba1cf495984b30eb238d6249809e9c0f28fc6024de1853e372e3468b7a8dcf0c645ef4635a2c21c4218cca8b250a1c4215cc3ef16a5081e034811113aa276c2c78207057218d46e58999065a277c2eb86e712e609fc34f9005110a02344238b332742482c85883188dcf0ae41038069022227544ed858f0c6a1b9c6e5c9df0a6614dc50d904f042a0c6231ac2b9040e48cc31a8fac8573081c6e582b919831b8433986e2857301a408889d513b6163c4ef85331436085415c83188a432f7c39d8745101605ac9df43198bae26dc34e888b0fee22145998ab3133223cc469892912e60cbc13f8a2110be2f8477f8e351f3224ac4d48cc10632283215cc5d713be26dc10a89d513b6163c47988d3052a18044d481d307b64fe48e8420780d204444ea89db057222747038de11e7648b43118239046a081c9ad8bcc840f277c9168623008a128438785210a5e10ac24486830c7a0df40d58293040d148629093229e77277c4db89e1065a1b3c71ac5d70d3e22145598a311351381e6e58de180d2278415c889d2695372e10982931b760ca40ac810d1be64fca15cc0690572277a399c20b27ed19a612a86828b2b16945578cb688a3097c19243ed8a662d221e1c48d12f10c6e6f9864f1c690c662428733237901a603486c90222175c30f80f507860c644eb89d1134a163c18d8451132a1b0c2ca83ed115622bc3d88cf70dce25bc13f86691b9626ca334c74707b629a433485a08dcf187c07a93d120f219e49d34669844e23bc467827f0efa2a2c42e8ecf0c350fb622883ec8b2b14cc37389b288a3187c07a866908a2187c334923486374f9c18c89a5022227444eb83c300d2187c2eb859513660c6c4ca86c30dce0fb445588a915321f1c9bd89bf094614a429380ff08524f444b7837107a11b9e1ed8921119e1b2450d82151ada22ac45488af1abe1f4467b84b31d9e161c08f8eea8637187c3738a1b1f7d0c661e180690222175c18c831b253e187c3348fad27ad19a650d851b25410c6e2eb86690636268c7038de11325381e30f80f50bae2cb44b6869d110a220c5598aab1efe1a3451889b10dc642c4196808d20090c6e2eb86690c3e03d418d86e30dba42c433c866f02624e9c023822f0c1534863468f8a8637175c18d8e070d161b0c6904e078636175c34e888315563cec703431b8bae19a434e88831556187c18d86f506d24b0a18dc63d0636010c949431b8c3e0c6c6f7816127e53dfe30f80f50dde1bcc31e8369063637bc228c42908a219e436e431b8c160c6c37146698c3e286c299851b0d3a22144418ab315564a8496586ef0c7a08c218cc3c300d24f9c08885d70b2a0c644e789a1135e1a744418aab143e4dec4dd84a3275a35b44c843198b2a175c33483190d3a220c5558f7f0c3e3efe36e8f57842619bc30543198bae16543348f570d161b0c18c8d21931234844c543198c3e1b74371866f063238c27abc69d1106287c55588850b1e19a430f86ef0de618f41b48e311eae122c25186090dc64cfc41384292236413c9bd83db23a2259c14d8b8c9eaf1a744418aab0dde18f437983691c624f2479dc69d11062aac37986ef0c821dd44468cf70b1e222c51f93af110a211c1808d6d13121c4c8e882271e7519a634e888511062acc5558669134626c41ed8a311a3e1bcc24593c68cd31a744468cf711062aac4458a3f110a2acc423858f06024ebc33492cb1436085437786f30eea190488d8f3b8ffa3b3c781912487870f0c9538111078627444eb80690a92187c9f384a31e7614a42938429169219bc99593f29e7726942a4859513660f6c47788cf03a6175c2868a1b042a156c37389951eae0dc4361858f0de222ac45487471abe1f1c2d284b3095602043498491210e1c6c14e809d0ef63cea798c173013d33067a888268dcf09dc30f835726690f0e08880690a9216549f385d7078626bc957869d110a1f1c4e786e70a92128c9d689910d86187c293842927a225ac9878cc08dcf152425193ad13221b0c267869d111e1cb44418aab0dce4c3c37846e7943608542ad855911d624640e986ed0c8201643d582730dce25ac778c32f075d1b9e50d85370d86280c47589191196413c0d0934912fe0a0c848920f20563bc21e1c5490786165630f80f5094214cc5e685270dc61b7485884290cde150c995835725750f0e2eb861f01ea165495685d70d3a222c51f875d07861a2c373931b1a4226aa1e1c58f0bae1a74442861f1e620f0c24586dd0dc6209c3378e150c1610a411793d1008e0d642aa898d04fe259a3aec55513390f0e34e858f11062aac4458a3f0fee152480583c30de217146de8ba32792093c3ae88a49e63187c2eb8a1b2512147c70a938d0c1d) (ReplayFast.packedGroup 6 0x24644c893e5255e4b8c40e8a9915de20dc4558da11f714f964aa8991043e4bb444e88a30f7a1cb41ce8fa112fe369c49e51c1a3822cd29edc01d070234029ecc55518b94f5e44e8dd2a79f415426f81ab103a0b5c13d8826a62b4c544c5518589e613148c253c9932e269c4ad9337130938f64cd8979266e253a5b7cb6f186918e631c8e3c9487290c5a951858a4e461429753c79436147c3169322a7870dac48b53bf813a402a7fec2830d7e0cd484e836b1ff93c1678289bea75b1e747bc53a78c7606742da52f5834a4bd29d0c975131a19d449952d380c64b4a9cfc3970e094e6611c8127008d2a761d783b1048604ec54e4a7394e60422892d12527a14e364b5858f12d908c650d851f04614d260d093489c07198470150f3850643ca9adca17045e0d929a7c15302ba03ea7abc6731ead19e633c89d6a66f0fe499ac39d148241aa815c61d1971349e325861d1a4e40ac99b421f843e16ac9498068a53f262c9c08e3712f14a4e325861d10f14a1657892d693fb2f348588159257521e643c860a8c6f286c31b9190843f087c03489fd00ce49b43398d889e6b019c601c659253d27f6034911500d2087c1c98395097e300c584481b8856102c40d89fc840f10ac1034c0380d2087c1c98395097e19cc9cb421f80d2087c6018d0d24d2019a601c069043e1c2460180671df31bec719c25f23f6146c5a44c039a1a01a256ac4990aae27da205cdf3272d087e205899513ba0cd435f89d713a2163c47788cf00d2175c10f89b30d9e227444b88a10e8e357c54c8c8319ee100456a92b3137e30ec2468c3507b60f543a98a7f00fe0a0c38a898310163be46014ad58bae27744d9858f132a1afc19a86cf113a1d1c20088a119ee320c54c8d5f112e23bc467866f15aa36e44df8c3b091a30d41ed83d50ea629fc03f87151016300e24391150a92161256ac5d713ba26cc4ca8335124223bc4678369134a1b9e2c786bf0d9e22743a38401112e1f146af83db037212ac25986170d261244186811b0dcd19e61ce8982843f102c4ca80690c9619e456a821f0dfd299e19a86bf15de1f1c84e830b0c263cd210fc40b00d2019c2b88549256626fc32589dd13a2275c49088ef119e175c1cb825904be260c60187d9103a20d44d28f9917ae3c043098df31d9e12649648117146a1c447198a67043e2f7a601c40b180519e60348673250a19cc03480f50cf2192c94993a727b5300e60189dc97470a0c413491d923a2e8c484523f872248fa994d2e313414be64fb85c8857f172415f8752a5cf217c4a752e3939e26bc9bd89baa597264c4c6898925722f5a961c659097d4ace251856d1bfe2c2488a8659097e15b4953c15d02b24e64297467582e6456a205c0690cea19cc2058d890c96019c37e52a18ae612fa94fc3931c61102e33a8df3022e01a432586731bfe187c309840b0bae1bf42a4869d110a220c44688471666287c67b87fd237a234447889d913a6265c4d38971263a27048fe827f2416125c24c83d9141546f64428aef213a26244418a1f110a2bbc4c98961131a46f44fc51b5a5c6128429492bb099519d6034928500d22b540349285236a19e433a84a101ea01a4325929f0a524e9c9ec529f80d219d432592939e2a47ba8dac675094201a48da91ef0efe4a162b993f2a0572b542b884889a4f010c81546758c0201a432586751a4e2c246128a1b0a6e09dc24486829a4f01a432586751bfe349c20585d70d3a22144418aef143e29146818ad50a924a1233acd27081601a42eb87090d3a22144418aef143e340c33a91150a9215b45229285a50a4a264ec937b13694a1681a91c7a5ae46f63458bd68ceb175c20580690d3a22145998aef1566349c38483610cf203d43258675274e4fcc78a80632656054c1cc815d07d6102409b8d7d1a2a02345228c35136a25948e3898aa11f29bc66646758c9619d26b8caff12e9349e034864b211e38c233ac60b0c12060c6b8440b881619d46f9862107d2075a33ac40b01ea46f40ebc04103ad11fe4418a030595102e034864b1a4e19cc6ff86750c020a340cb840b08fe1bfc37e8573077e4d3a8b0c6ff1df32c2495f4dff8ada1bf2693c0692136175c8b091bd272e1804204869d111e1cb4693850b1bfe0a340cb93f30ae644541b48ef9136a262c7d289369df31a744428aef148a2acc61a808d056e0cb477c4d27814e0a340cb8d26948b29144e051b5a36a01a277ccd0325ce28c477c51bd80d20fac8dac64b1e293eae3fe8faaa2c34584021804104261e128b0c06922c24b8430051618c96011c892c4290c11426e384834aa11f4e5c9634d039a06269a815c4292135402e04a892a9f7f1a4c7264f7f8b1e299c49585a09e771a4c6474e8d8d863a3271ec5370db934862aa911e9983163c619467b89460a247418afd1d8a15ac2b783be8697423c83c42afa16a0ff44fb82c8840f08c491641bda36a47ba096c613234904ae095812d056504464998aff128501a6034834b13be0444250853319820cb41f686730cf203d40de89731f1609fc4cc93a7246506f61a581110a6633041f6867301ea42c433d84a127ce081c1578d5b01560ab42b5856f004a07d40de84be8223044403489d513b6163c4d489df136e175c103834b0d3a221442387130d9215244468cf71d9e474411388d312523c0c775434b80d2)) (q (ReplayFast.packedGroup 6 0x8043a44ca785122a148be46e7a53e327418088d311e624a44cc89d5138619c44d48fcb066a163c2ed83f90dce0da49e74301993a4fc47ec869325a902c609280b0859b0b3445a89d9206a22746af93e713620c049cd8ca7185f1404617430186021adc1788bb0860314045d842cd859a461416685010602264490c8bdd12c10c06166850127ca3c245ee8301004e258c4b98971117a237447e81d30bb64e547f05413866a4fd29fcc17306e21f6c41b88ab18520ed419b858d070a349419883330492121450753f58bb61b9a51ec27b0d2628f415953e5a4320b32920d29f118224144c68999132e4ae44c885551ece4b1496b86ef164a2274320837b1abe2a6451091b3924e1362166c2cd24824a7c45a93e51a361adc17282e9004e4c0c7a591b31319346e94f9427253e346c7e553e5859a490494f88b527ca2304482898d1332265c4c885551ece4b148fa8e18a7cb4f9417882f3004d4f9645a86b6a4831ab49208506a7b309fc6a652fd92ce50844b85241a83e4a7c9208fd904f609fc97e896712d625cc9ec8962a5fb34b48dd82b3056203a40bc8a74a5ab4fe49f285db27e936b66a6894494e7143496a8a731332265c96292d7068a22746af87b1224e24cc6d382f31afa36b414f4a73a5aa009c17982e91e12163c53989e1130e361464e87aea5ab262c97e82f306014a7ea15898a97bb2f744c58999132e24cc9629111a5ae3d165ad912697bb0c047a289e126162f727a2c27f193a4b5c44e8d5f0e9e353446c893511ea176c4a28f451fc13f66a15943128564b147ec89d3261e50b27ecd42b1fb2423e4e092b118ba269a7ecc37128590b3645a86b328361ac428082cd1763264c4ec89db1e7e24fc7ec9034859b1acca0d86b10a02504c251850d059a262c4cb893317620bbc6be8d4d12c12ec668482f4859b504c16682ef1e12163c1808a731b0a251448b897294e74b141b892d506e235f43c08335113a225c45187b10efa2aac3e2872d09260e14378830b061a333484786411ef23bfc5394301936a26dc49b89650f0244447e742cda53e0b344f088d311e624a44ea8d8513520cd45d886e6859b0b344e9898512b6269c4a18bb127b50b36180895525da0b344bf430186e2163c5d8833515fe227445187470f7a320c396830127164ebc9ee86e6a53f26d44db933d126e4a7c5938fa0a8270b9417493d528264e6aa0dd3e728464904a0d42cd859a0e72a11ce8505ca0ba401393031e9626344c591b3a36624caa0dc8c1120a2634a12898a9f9727844ea89870ce23274a114d1b9f9626144e092b11a36250a7e5c3711fc22bfc2aa88a31f9624e2920d42b27ce506c1419241286327844ea867113523274a17c58f07b63fda920d3e72856506c14192c506e250b44e9858f248150b69fc93e50b1e0f6c2ed8ff7066a1234463891111ce1b9aa15c9b5136e50a6a1089aaa84f2304482942513194f9e4c989d927ce276aa12c999132e26444ba8f670b3d508e57f858f0506418aa10c5551fc1507e4cc93f1a7e22642a0dc98712ee25ec9ec897ea833262c4d789ab0b1e38f2a09cbb128312f362f18954916b087c7dc9411094222d429986a9098e2f34261812513fe03d2a08cfb91a1a50421a5c7070695504610f85f9043e17fc10f94132822175c8c2850128364e6aa09c21f0bfe5044a09899313b6273c4ab896d255a29c2784c99112d627544d78f09127950764c489632236245c49a541ba8324f527fbcff7095550662c780271e96262c4a58989259e24cc1ed8f4f0d262af273bc58f1ced504ea08941327a9505e4b989a912ba19c4836541587b62af2a09d303004e4fc2a08c21f281a3ee2a07c6c3091a2ddaa06c70d0695134e269921ea07f40fc039540b894614a429384c525b950264cb89b513c2250c4b89407a616245aa02d1ef0c53069c314403f851a00faa01c3db13514fee1cc84bea79f2c0405a93ce9c2f06e470b828312ed4fb60c3808d25a13ee67dc89d9043e2e149fd821f0bf2276c2ff896d13264fb49ae540198762d6c81a53fb9f72276490c821f170a276c4c993e7a55a3f827dcc21f170a17fc7dc93e70942342498153e7843e17e45c28fb913aa26a44db858f13c226642ff895d27ce25cc13f833b18fd4f9e10f8b851f7227842fc8999135217fc9f3889d15fd4f9e4db89d507b625746af87bd25560e742518c4b130d3ee67dc821f134e265c5c292c50bfe009c9858d090916128c5bb89c09f73087c5c285ff0bf23ee425093fb27ce50044c853e789424b142ff85f90bae163ca0088c1120a26344a588e113120fe42aa93e71a1225849678345280624cc80c9140a80712842818e990ce603d4264808d0f022d7c15353e792ea4f9c70c54019a12009a9ffcb270739434e05582f10a06434a9fecc8705954fee27e91849dbf3b7c42953db87b64f6a69ac3db14f609ec3a98845101e29a469a84ae94f70f6c15982b1011a061c53d53e5a55e3f827dccfb9043e2e142ff93e527e2009c10f8fb927ca4fc45c292c50bae4fe4684848b27e94fe63ae8fe0a7eb0cd41b88b77118e244447386e713552dde1fc8b76a7e326344c593d913114f9e642906aa7cb087c2fc8b850bfe175c8c285012432009c460890511c226244b092cf12661e0480c889ca30b128c8c284f49f73087c2fc8b85258a17fc46588eb1342) (ReplayFast.packedGroup 6 0x2622342c5490d0a50649f7943f9fc2270aa0cc5491fc226da342c5710ae61a14385864b0dfe349c1b4833520c6123448888c711ce26ec9fa899c8d0b1c2c32586ff287e0e6c12c8d27089217fca0c44498cfe1124342543f8c9645829f7c48d20c54c6e24b83fd18d94a160f589d72636163c4ca9411052a4fbc3649284a7f30274256531b83d626fc4d9848d132a418c0f58295263627729f7c9dd0f5e274298dc50d03d6265468692d88433003c10c4fab801a3eaa75ec5dd1d790b062ef82c09d970bfc76547778d821dda653c4a3194d002e036800a942b0e5c50a52978bb64c6a93ec61f18493c86176927c9bff123ca1f43c19e420f025a6c65b1bfe2bdc5a686fd0aee0efc2ea84bf04be1844812844320a149be16380c301824a5a8afc5dd22bd486e36193f884330a0c10c4b2188ce2c828d9c06d236539463608e509a03176c680518b8d764fba760c48d1d8145be037918a970f00645c343dfa30e0f7a843c69122dd045690d8114959f0ffc567459d8d86167239ac00f210d002e0058734942b199c93746058c0a28528edc1b123b52cbe2ec8b2ea253178c894481b8ae2206aa20c26727f54ee62ee93b8a63f011498f4ae38d822b8a93ec49f24f950fe35e8514903f09fc40f4c0984fa302282fc2ff20bd19ee171867a8637010418d532184fe4c82940c4cf25014d9617f936489d711e42755245851a4912962c6e5258913be2778aa4807708f401d506384fe1afc83187269a830dbc0b58d40a87b01b403783b6a877027440b51b382d6160c8d9500b8aae427a213c7e70e9613642a984268c6b02542468e652416402c01c8bdf100a18d2a1cc3790c821bd2853c58f214e307296cc8cf11de275c4d989bf12de277c43a848d04fe0cbc36183711ada22ac45488af15321df43e38cf708da164c96c8f031d133e9c7b28e88a86b09cc1d94caf95de2dec54f8caea50b07ac9429434a72f18749cb5285a87225bc4b886bf250950e645a827f065e50e43508f81110a276446888f1124a27044238ab3166612345f082a11c9a061c04a943b1616274aa1dc5d91cca482c7758f7ea87309fc45a89d7137e277424687270d7e359444e83cb1e0a163ca1bcf0f13a150d64d989b51f022592a19d06325ad4a1694286a08f5f18943d751b98c4a46e2a18c37116ed16761b88d250b3a0f42188c311130107ae0f588b5285b1c34a168b48a8471c34a11542d8a6e14e450d89ff0dbe50ae11a94278d0e11c4244542592f226ac4b289371f9a2c9c35554238c7218bc58e5421963204226e1cdc31355290652085caa83f178c4ad541b928a36144c3895d27fe3e92100c6fd0e022c2432c8200a827128c30e869902fa16c29ecd3d9136d07ae0f588b527314f664b989e113324f644a2540b881234529f8ca3d065a4d12606c49918194f960cf919e9a3306c468c8c8ca7370694177919ea73318743d7c5af0f5e16c235cc2f30d713d367a68c3aa72b18748dc52a7a54e2bfc4bd889d0f7a18741ce904112a14a9e9538afea5bb26344cc87810aaa227454c92caa54f22746af8d4b9a9630ea920c61d1b1546166b5870b1d0a141a435cd6b0e1621aa8bec19f14b944be2d787afa5b61e62269c27f0d7e4b5c7a487af113a154c2694ffd85e61aca7ecc98d0aaa4ae48f28e189e9b061c7a64d659aca4b5a6d6d2d30e0905de09b815302ed369e1b589309a374cf44d58979126e3e94605cb2714e5086684e88970f8a0cd435f836b1ffa0c2c03e821897630b943594a738506302a4f1c9bd12da255c49f89a3091a456247dcc8320322d4c0c3912e90ef061c53447cb932626c44b693d9127d0b36141904d0739080625192a7097d07ae5c2820111f607ac25189d913b63cfc81a8bb1193a2bbc6d3850105e235f46d641eb91f6080416681eb132e26d44e989e126161f2c4b892bd122e0bcc4a147cb8b1e265c25182e505de26144ad85dd073a06c43df8a3f0a5217241f792dc83d723ec2518201059a32744f181eb25ae22746af87cb12e64c0c89382f312891f2e64e92d711461cb444e87bd09461f2c27a80b514e625847d08e7d10ed07ae0f589b693c70b94a0548fb84024f9c47d89e3004e49047a549e385d20bcc68d48fb85ca0bc468d430193c64502100c2010602128c47d899313b226c44ed8f3f206a25b413f8c9d1a9a2bbc49f8da70a0236b67a3898099c336b44b948fb8602080445a88fb132e26d44f0930b12e2245c5ba894291f70c042518201193a23ec4cc89b712e609fc6a689451b4e14044c38d8509ea02d43d748fb8602128c10082cd116a07ac35b87cb993a4b5c44e8d5f0a021d3c7848bdd11ba23f44b0896306e2504a0f5cc9d1316231448688e5135e259413f83710a5203fc0f588fb0f8e1f2c30a86171152228c6708d6c86034f9c1008301132e26d44e989e113824ac44b8858f1f971234746cd6d1d1a22a2180c201060232744cc89d50ce225cc13f830f96f6163c8314201859a08044ec89db1e7e40d464e889715562c9418789bc84030b3418782008dcf02c415982b525524e62187c4a31896502a100c50d0dce265c46888f1124a26d44e989e113824ac4985858f258a12346b688ab115222bc6af8a990efa1f1c67b8e6505a6136414182871e0602d41fe83ff130a2c0453a871b0e32098c3bd873d07423e9c1988139061e))) (q (q (ReplayFast.packedGroup 6 0x1fdc60d841b0356006c0fc46d3936e1a341a2892911e6234c4e188172876337c41b889d20161b4c82e8d390c2a2f7c2a9874503660dcc8bf87bb16662a7c14f4d3998ba26a266fc9b71386205c49488f31abe1ec49558c7fa77e0a7a632c9b716f622746af94032555306634d81f30e2f4ddc3858b0925422e122c4c555091a423444e88a11abe2a6467b8e6518762c147f287fd0e2e16225fdc10f0a52382c9c94ba3935626d44bc89b700ba167a5cfc6bf0d8627821a5c6c3050639ea10ccab315de2e7c61d41f383e6265410c89bf13be275c4d9848d0d860dc469c4235834a467a10cc1f3043225bc4ca89d7137e26cc11a858f13a22e8c4ee834b15fe152444e94111abe067c66f4ba38c4a067c8dc8b478b5616d218cc17314e62fec8ad423583e608644b782352136277211ac21903e626cc4ca89bf091a23bc46786bf18322bfc2a48553113a50446af8f05187630d414383cb286e2bfc4508cf7113a357c44b86bf1cca0f6c1ea83190eaa2024243858d02e605c404f41f3843208d434781f312da26f44d8899303d61524a0689d927ce2bfc2b885730e163bdca00889d1142228c62189811abe2a6467b872d12ae0dac61a84d90b0a477c6c890a308ae3eaa0f9c2350432163c0f989611322134e2fc939483e708d410c81f28697164c2c7868f0d120cd4367889d1142357c54c8cf718762c1461a937b1fca3c442c2807b21463a020f9c58f03d615240f9834b281a4a7c26985f917462d1c5f4c2e527c92e8ea1f89c0968f163c26986910d1e1a249b285f9254e234449288f113c226146b68acf243e22aa269c9d31fc227521a5cb4728464e320f9c1eb0ae215cc0f9834b1dee1c2c6218c7f0b1e1a444e9897f12aa4e14325839d14ce1eea1a5d38d17d23e4211ac1eb0a92086411a89b1137a264c4b6848d069615f44ed8d8d0d8635b445588a9153211b405a8b01174626021a5c9b1132607ac2a489bd12da30641a589d8846b07ac10c823512c2134c172898d13164ae4a06899718ca15f44cc8c9d1b1a2c0405a846d103a2acc57793f1104d31962b885731ded134e4c6898b120a23040f58549281a265ca0c8999193a38647b389910bf23f6211ac219046a134a395c72b188d28f65598aef104e319451e4c19891a1afc57f889d1142357c54c877d19ee2c1461d8c351fca3f1c1438f030b0e1c440b98755013d21ae6548938846b07ac2a4886b046a5034386897312ce1b0c9b9848d004e22ac8d58d7d0ef908d62be8d8d0a922d1c11a8b01016a35944e089e126160b4c3618c189acb2c0405a82e50d7e50fc24684dd103a2bbc68183f9279e175c2ed93e51ac908d62a49365046a27044f0940f134d08d635f943f046a0a0c7f08986968f4bf44b9486b83d615c42b9870b10d650347c88ef9192921ae38581eb0ae615c45a38c431dee385c3858c4310d617e44dd895512fe4cdc4d04ef7897e3a261cb8c949c2f1c2c70b8e3da792270270bc6bf0c961bfc1cd825904be3e6430981b91c2e26725a3cef71f2225c464a86bf203a35f4a1944d384322594269940d253d134e0f585730ae212fc4d5870b192a310c1cb8e3c843308644eb8b470b1e27444ca89b3137e4a142a482950a1a4b6403384d30c4a4ccc50d927c89a7265426989dc9c670b9c9304b47843226cc4df8995250a143414a92d9091a418c4ee8067078b19643848e32846b12343f288270fce22a49bd8d6d1351086694285490a1a08d4344868f0d22086447689b1119a26f44c98b47065e07cc4ed8f3f1ada2dac45588a915321f1c23684d9061a0f147444b47843226f44d8854913b2264c466868f0d122dec44e8f4909a6357c54c84d908ae2d1a10cc58f043226447e5c5f927313a36312803d18e5086610c858f0d1e1a2414a8e8d284650949ea4e8d852a009c2ff93991acb274c96a89d489a71a3c344829525ae35947a4889d0022357c54c8b8709b1086674685730ae215240f982192832263210cc70b0b1e12fc32c8c95072e096426989d3043226ea269c5f90891086614a833506d2164c2c786910d1e1a2447588cb123225fc81284d30c262dac6b290bd1f5210dc10c41f38e16192c5a4861f03e61bfa746c5730ae2163c4d78c7f897e2fa65e78c94846b4a1411a89bd136212344c9854917d23a344ed4be9937a15cc2b884bf13260cbc13f89b1091a418c4ec89b1192a0da41cb898117d224fca118ffd139e255c63f89a29e3746ac0134c958e1641822d6c5ad10bd1a161798872846b4a143428549046a26344cb898b28464fbc4c84bcf8c3a409211ad285179e1a142a48295046a009c2ff942d13823f2c4f04235a50a2f3c34285710ae61c2c11a85f928461acc4e08f1b05e60bac9e44235a50a15243428bcf0ae215cc3858c950e162d2429b8539143612244ff8c2b046a4b0c3414c95938212fc4e989a70cb20f6c2ed937b0dfe207412c825f108e32547cc4e339c6649a278dc27f128612fc1978f1b0cb232ca76ac26b1da92f3e34289b5179e0a5401394258bfe50b25e7cbcf284717e4a114bcf8ae615c43868549135e50944cd8ffd129e2f3c30986dd18564b0c28d8a1b045e47ea7fec70d0bfe3ff2a12c70d052a24dc0b994252356253c42f8f230f69509699e9424a5bb28847bf4685852a1a144c6898b25ba50662a4870b27de349c4c853ef98ba) (ReplayFast.packedGroup 6 0x2fea329d29f077e29542e741cb8036072c3298e30a5ab26ac5bf8978a41b4ac44e08985241a13620e5c01b0be60a4c32481caa54f25ac13e897ea54326dc4d4897312ba25148ac89d497472e8c4b241cb8b9e072c0bf936ca53f174c5dd85cca52311dc23985cc88f7173c23d85d29cf30fe48564bcd84fa39e25d9cbb3179a2682942c9bb1342273c4bf934312a92f365e689ce97071aec3798b831ba5135635d84d4a5071874936526fa4de16bc221804687870f0c4bd4bd584fa2f5293ec141076149be2d9823b0b5d49a613e8dee840327044ec89a71286256c829898483870bcc707401b8036070c2b6870b0401467e46588eb1232283a8c2c3d1153a0c2a6fbc0cf05d637dc7624fcb990e3862784d03513b11f2ea0d899882233144088431b932e256c1ce898483d727644e9858f233d070e0e192190035070e00d918503d615240e1831b0f962f7495e9303004e32747a5894b12ea437470c4bdd8bfe30ba3e5d3d928124b1433dce1911522bbc3c0431b803646140f5856f0ad61c345a48a1b0a360c6c25f41c39f96006c8c281eb24d2070c8c292bd0036225433d87cb1e122f747a541c38ade15ac2ff82e903861ada934c70d0c3e2d2436f8a1b0a3608bc307467b8a0219ea228c451065128de4ec897112b628dc4c25261865a2bb290fc6870cfa096c13c4f4f84fa3d3a8dbc0d1097d46ce2a48c50a33f176c534519b84fa0d141bb8aed1e8d461600d915b894633c27a2cf452119447e40684869d631c348d54ce199c225ca279c4a309e613d42628eb0a17b18cc2d750a396f6257a84dc97f073a2552847c2f116e93fa61bb82c69f5b17f49cd467b8cf63c8e06782eb016513b67918858838713b40e18fab85220b6a7c1c2e910e5338613e8ce09c5338a427d4f49813642fa77bc53914362be46fc4eb1a04e14ba70bc23b035108f611e8366974f033c5d34df7877e0b6a644cc890de137be7c186ce94f7163c2ed8a7a8fc30ddc35d8de516f227cc9dd873b114605c41a487e09b331c2c6214d21850a1c6200dc69b03e6006c0c2c28b04263484948864d097e043c19481852341332637786bb199129362468a4c9a43193c108929099933fa44c24c5b980612fc96386d280f3184c03c4c418516067c9144ab9891a318a0b1c041034e297a078c28b2342468c15981a7014e011a075c5b501ea16c200dc69b03e618e4075896700361a6c0f989c3217a058c4e089ab211a22746af889715561aec4738911118e1bbc378855b0ab20ddc1bc89f312f628844ce8ca50916048425540eb80361a6c0f98e1701d625b40788639980618e41ca84bf102f19842158a5a8c73300c88c936e81e3123434d81f313b618e407889d90d762dec44b8aab16262c9412983e681e318f431286090c1610a410580f08c73276ca118c4113b114968cd864687cf1aec2aa848d211a316c44e88971142357c54c8aab19ee28847f2846d16f2402c3fe8d6881d7006c07581638c7a17e46fb83e71df104861e6871481e348cc6cc40eb8d3607cc0908ef70d3607cc00d81210c72426c7a4889d106e1f6c70b8ab90a4a03ac2eb939881d709f424680eb068a1b3ca1e88170d1233246908b3481d70fe431c848d12b6414c0d889430b96216442d85f91ad64ddc38587e70f862c24359937b058a12fc07580f10a920da40b145258a4a175c2f19185129114961fc848d0a4a0d14367900b0d121a346648b351a9a214c42c8ab30fce2c1461d8a2109be0f3475880c48a4b14944c24ab98d3607cc00d81210c72426c7a4889d1c2e2ae46f785d721463eaa6f7c27d113a1f6c24689a7068a1b3ca1e88170d1233244a68c8d1a43214c599908e9573006c09089770a4b17e48c241219e9222ac00d869b03e604844b9855518461bd4690897106d2257c312828f1f5a37ba090c01b2136385c7a488ab113a1a6c0f9911f284604844f0852520ee184c2fc8ab88243308ca0f81208a4b27844c39077051e184c34c91a50856149492c8ceca23f3d2485e88ab223d372e4f08dcb1289447e4d48c23134d42f6a11801aa1472ae4309907695730d142d885af0796061c61d8ab9196d372e6e58d4ca137418400d508f953e32da830c5fd250504862aa8121236d407614782d69fd32784958911e94770ff451d4fd999ee458a7d5c95b0bc6269a7c8c373124d3d2600d8e171abe30ec79cc3cb1df317e47874ef7a6ee1c2c5848f910ae63a061ca87009c2f006c34d8e1703e539ee4bc9381187d18e63838f390c7248ca70bc9651c2e18f48154e178e2e26dca118c41136935967f488f89a7309f41bb926e9993006400a801720a931068468b83184530661ca86d3821e33b231bd3bf196d006e34d81f3003616263868637231d0c561478c4105bd006e60c869b03e6006c47e88bd12da259c4b2896b12e225cc7b383148037306400d89d3136a423c4ec401b9832006c35d86d30b12231c48888e7137a26ec5bd858f113a1d1c6af899d07b6176c0dc8c110c2e28322c4c6d31832006c35d8589255e2dec44e8a992651162624686bb16f6227444b8d5f15562c4c61d8a21164a0f6c1bc858898cb46cc2c346d39832006c35d869b03e626ac66483158d762c941528c228037276c4db89c313aa163c632868d1a9a2514369898705d626a41fc83db0bb628c418a9417101e20540c385ff14da)) (q (ReplayFast.packedGroup 6 0x300c2b985710a920f1475489bf136626544ee848d15fe225c02d81cf04ba173a754cedf07de0f14601856d0a923aa478acd5b0d413b7e2b985710ada09745d74ea9980615c42b6806713161a844418a03080e3aa202dca1f140626fc4c184d906d60fbc02d91169d53198c88b8f2b035625e499e8e369d3722144418aef143e340c5eb8f089b4f42c44d18d658bca273a68dc98b1a3626d26adc88511062bbc50f8da5148934be4ca92b9131a316e56c84d88c6b18d48024b5780c201943298dc09613484434f42759aca23f2134c27504d128965128932913f018c2158d2e8c4727644b68e9b13250c6618c89408a3716d42eb81871585105e21b8584845705ec2d8420790be25620ebc9a713822d5c4e940678c96019c0eb87048217149c2948429021637cc99541d78c96081c0eb821f04aa08ac0338159082d08ae11580670c963aa48da4417a536188c78a42558c3a00f42d8422b80ce192c2c4922c81ef164c98d40dd8d260c32033c1d70ae2192c103821f01ba019c4eb82551e6a26546d389dd045615b42b98549094203dc6ad83cb16124fca07bc21f13ae09544d289bf07f226544b780f70a3509564d285e30bb625644e882750c3a3b1c34040f7879626544eb89a5043e2c2412a889f01ed09563fb841709021a0412a860a9613184c30e92c913a228d42c785a08a3709fc35f89a5137e0fe449088ef119e3b7c4e8858f0bb631b49f986130a364b2451a8c108a37184c6f992c9022e28d42d1818f1611037610381d7043e037462d881b0a361a7240dd0b10bbe178430e90411299146e85e888515de12842a4856d0ae6369c28d83cb01ba316c81d8f351036262285ec56d0a92223467b87fd110a2bbc25085731b4e146c1e580dd18b640ec79a926f213a23044c69119189625d281dc8d1124a269c4e091191896261262dc6a11b4e081c4ec8f35132615cc4428aef103749bc84e40dd8a360f2c2b882071b4e15b42b985491e6a206c06e84bf24d2177c34e888b0fee2474447872d111a33dc4428b3315de46f41208ecf18b6231c473898d12ce242c5f082271e1a1cec4f9848307ee105a62dc5df0d3a220c50f888515de471a06ec8d1124a23c44d389c1097e265c4b891190bbe0fe46d182410d420cbc13f90051116350403d87f7082e106c24180dd1ad1206e93789d9237a1a8228dc5710c96081c0eb821f0456369c2b685730a9212846ad8c5b103508ae29a91ef0a62146c6f984890c1a08ac340481b843e40ec40d90b10d3a128485e91bd24df184c9f9481b894225b440d8992a4d3269c79389889c6738cc4c9516185c60b6288cc5df0d3a220c50f888b147e1fdc1fc8da31e022f5c20b8fdd010e030c347845b25f138a61f784131c51068613b81a103f903ce44a80f2a17b25c440d8996833b06742d850b18bb2177c4d0508995f2011c37182390b6140ee25090b109864c9428480a924dd291e60e8a4723f93b7e25090b10986142405490bc9c673c9c4ec49fd872e38ca40dc27f065e3e2a103c81b040e17b4a094207903612842b682070cb64c344fe8ea98a6a47bc6f98f1493fb27f46e042078cb615b481d8207147212fa6d6c9d312e2422c4ad481b8cb612846d68dc10dfa206c20391170b9a0efc33981590c16082494d425d8cb6101c88b83bf04ba2bdc339860a9c4712147544da78e120fb266ec5e50bce2532332cda71265075e0eb856d14c62adc3858cdc83af075c250935319e6388c32d8665080e21fa711c1d71b5b15c42b98e2286a305c41d8422d851642241a8822d065119963328dac9d171c2c7454e3d8ca2294a693c34524d1302e2c7827d20d6063476f4b09981a2f7a4f2d2d32231075e38581d6837b140c25091b101560bc40de850305e2279407a86b68e2f302c65441d79612192c5c2857303ae17fc2248275097d075e38b864b22c2349c32586ff06d24acc58483ed09424dbc12f82591f32184c3118df323de4e4c0eb84c309960234281936926da4d0c2c78e3ca6874da49b6858f268642744c68975129626249c28932a68722749a18747125a2df449753939b5218429c6c50320f54ace9598ee8964f0b1c593925ca70b197c34990529f4b28cc5938fa4a6df294c37f857307354db649e897f13220c644dd5369927e26f44c9831913014d0e44e88a30eda1cb47d293a09c7b38f44ec5337a6ba264a999c345053d2d8e32f83f90d1e2fca32fc3f9036202fc5b1906a838b197c0e252fd838e0ba496ccbc51b5d4a7e32f86109c13006c0398e090ae60e546e04e0980e6006c704856d0ae2388e25f84070cce388a704c073003640ec704412b825605d281dc3932075382625f929f0035337e3de8bec99a32f0425f4bfb8d76334437741df82f60ca2039c073003617cc3558bc103bd2e8e1bb89848d5711e423e85cc84af096c12b85ce84c3097413085ce8c6f270c4b989870d5625122c4c20b0c46182a0e5c0431c1101ce1498589003617cc0e58369030a19245d782131c424a7c2e783ef0c16043492c81ab0382184c30e832917f60cb424584a30c6e25cc4c389e113aa09f466f80728c6f2e8c96c86bb0d962e0c44e92af1abe1ec425684ab0aaa2444473897b0c6e259a96cc9c1256226144b884d918de45fa94fc42b0cba296a70bc47708e630c25fdc29300362e6c5fd84bf26d2385c8aa4bfb9736) (ReplayFast.packedGroup 6 0x438c8ee44f5892a432226bc995103e25ba1f5c63317b501a602d80690b56465400d413f827e04f4163425d936e500c4ea409389ae26ca033c1a314bd015e2468c1d110a220c4238ab31666287c90580571cca199c2b98a0e80b7024c02d80671c7a006a099c5f7186d042e3f384de8127024c02d825d0c7204cc25f810b1a2a057467541338946227a085c4090266019c4d98d0d13ba18e44ca86bf0126128c12e805b0a1a370432d8b4d080a0da425f8db9027205744c18aff066a042c27a8283113a225c696850b1abe1ef43e283eb01b20c34185811703fe182c30e867309ae173c25981ab00fa45fc084840b9d0e027a0f9c7c707a104ce04984a300b604cc0f9889e846317b42e641f3902e04ce049805b04ba12fc67581f300b6097404984a3097e343460c80671b8236e41b4815d02a6056427a852f0a52142c2148547026634241184319838243b2118cd71268e06ac87641f382ba502a049c05b00ce18e404981f30cb61bf42b8863900b6019c04981f31b820da432d86fd132a09746dc8983050608c44ee8a671dbe1eec5c942319b72260c6e084bf02b2054c32d8995137e019c4d98d5b085221e4118840b12dd08c6684904f046244944ff8137011a029c18c440b93060a0c4df848d0c6a102a43cc87913a118d61978b3305422484477825488170a0c3dd8d4a84ab2acc5998c7f0955024e31c806700b6143468680930cc21bf412a8291272e15c4701840b0c26188c350888515de291431a909d13222bc467c4635936a249446888f113b2265c4e9863512e1102e215866100c61844205817b25ee3a6a31acc1d1106287c4458a3f110a2ccc5598847111a163c2ec848d04fe0cbc5f093f90c6915c6215852594ae38540bf85ce84ab024c31c89e48127024c0338d0d0c72016c7548a3b04aa22d429242558126196c2f682548127016c04992bf19d5024e0338d0d0c72097428685711d52024c71945218506429a049ca3b0126123435088851106223c5598aef0f8e280c50f872d160a2d1c5ab86670ae60a0c1b58c4527ba428416381b313e6030458f85211e81024e24688c111c224144cb8975097e264435081390bb22b444428883111a47dc5778a1f19ee0f7482e8667195e29dc1b989f30e76024c781457180ce343431c805b1b82196c37e83690ae23aa476f85cf035635c414a8a770d4222144418aef140638dc5a34a77891a23044708905132e25d44c886a1110a220c4478ad11566280c3968a77187535c66be86a1110a220c5778a0323120b146b84edf8cb619cc203860b02fe445a74dd16925693a364b28fcd126d1e7e3cf86a09b734fec6e04d5ba58208c429748798c4a21e42d58e8c9a9731140d5923c9a1b016c68647838e7a2f7c38c878301824082578caf1183929de8508aef15661234732905d07aa1c8439e875b14ee0b1c51980c1013d199e1ff8666971b0a245c64c03838e49d25c6c0cb22c12d5e00c8015223a239a3c1c7450e2203048b246678aa63692331c019002a42cc473456d87b62e3226bc9a507b6274212ec05b00ce097400d866714a5097612e806709ae26cc4ee805b23320e4c4ca833504ce1bf41b4892111de233c2b68bcf13ae27449fa89a4884f28fc5a94401936230744d7425d8cc6097460184d71d5236e45e786a1110a2bbc02d8c0309ae0974754840115fe220c50186631b721bf42b68369273e01944c28283084d10064418a03110a2bbc423805b0cc64e7c6dc836916ae1bf42b68e33116a23044708905132e25d44c8858f0bb2100482e912b1a96184c7f886cb18661d043468783201a0b126a5c25900ca4b7c640cfaf0d012d5e0338a3a8adb2d5c3399024884f0b1c05a940a84bb019c267825d084e300c0f9442784ba019c26b805b180622d42138a3b0a4b1a844428ab31a9514867d38308884f097402d8c03099e019c26b82410dca14346408659273e356c71985250127024c2ec82af9e4e2642049c69d110a2bbc976869d110a2acc61d83d507ba0f6c61a848d1106287c7f285570aa62c144468cf71406222c51f8aef15fe417448289750a421c8c3a48093100a29dc21382ae8a4b249446888f1132e274c4c285530aae1764292856c992b21bc3234c819806019c26b8a3b936a3c9c4c545738aae42a212ec4cf00b60184032825d16ad15c64da898b12f21a841418a671109135e02d8570884f155c2c7848d09ae03042e489f707aa109a2b8c659149115b6353888b110628fc5018a3b21e50c2619883af042e0c221e2c3310e75016e2b8857300b612fa1cbc0151ad1016e02d8397192907162fb81c4872f019c00d85710ada098c203911680b7019c2b6805b078a152460181f30a1a356c1cb8e9b137a263452289c1113a1afc58d8d450d3a259c2f08c8112a13a6e033856d00b6300c0f986a10a92300c02d83c51dbe123474d4edf80ce15b460181f313623b7c2ef899a9dbf019c601898b1a7626d26adcedf1ab63aa65648a449ab709046ad8e331e2a00641ff83fd0d422214441888d15662bbc5018cf7160a1ff47544d5b91c224144c986a1110a22346ad8ab319ee0ffc1fc8c3b201616143918417223d3b7e4d589b5131625e419a86bf267a1a8414193b5110a220c4478aef0f8e287c396821d06160c347b28a9c9d5343cc5a3caff1309073e3128b4718e5016e033856d0cc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d2c6db858702e6250c49d84951fe2227445590a98d9e0e9c3794db790662aac3798369039a40ba5a5c28912ba2ee44a289a9031705cc00e8587025f20dc3b6818b27da0392045c08b130e270c4a28119825e2732045ce39094e36dc045897b1d362d2c5d5408b9c7243fc24a8e2921522a6426c83ef216622a4457882319ee143c28885870b0a10c408c8173011624c2859d1bf199142a641b88ab0b0e167c0b98930a00340044c24fa59b0a261c4f089c3128a3e944cc40a58aaa02942cf500193c24ac48829000a01b1554800c0a516fd3dc65298237072a11bc2bd4e299286256c4c289cb134e27040b984f5003a02fc8004e238ed237265558baa814b22ac3de8a991b91022e1bb86bb16fe155445588af11621db43de8a9919ee1cb47b587fd1b9224b446c893523be3c0439e8bdf0eb21c6460680a5050a03047b2808a9b9337248ee4db7939a3b1c4cf89cd12fa26e449d8953112600748ea81731b6d0f0e1e1883f1d52077ca0685f3211e388c4988945126e24f449d893510272eac24788129c4705cc0d689791c5226da0d6cd851c46273447488c912fa271448a898f12a6267c141921b0bd20f6c6af87bd0fea12ac71b90b71dde3d440d68f709c47123c0b98d851c4638fc2a78587106e20cc6af8aab09562eac9be83db12ed388e46988f3125225744cc8bb91352097400e84ab102a20645598afb0fee1dcc39688351dde3d7c44f92530296388a41fc5f30786423c754900d21fe40ec41f89b7139a123c7608aff0d96266430990a78c9232e2760c9b7113a357c12e84aa907f17cc847883f126224dc49d854f1756123c7609220907f3aa40b9883f12f238cc4be848f0b0e20d45778823143b1b2c2878613143920fe0b9883f1c53404c4d6483f86ee05cc8208bab16f22c5c37888e91192271448a89531c52163441a883f15de1cb4365905d076a185412487e09c53152448a88c911d205cc4cf801d0bd20f6c2428e2911421f7c82e93bb20eb09bc1da4e2995822ca43fc84ab0836122c7145041915622a445788b11abe2bbc67b872d0e9e44e436585870b1a4ef41da84390446153c2ac855b17be23a49118952a077250c4c289e1139605cc809c54f19fe2eaa806d21907853b5e49b89b71f7a262a760c8a90c26208c2878a1d8c923b5a1e1c3c31c123aa40ef90ff13ca38e450e89bb1356270c4bd8b79133a204e40988aa943b3aa41e18e091c72077c87f89e5143a404c46f88bf120225e44bf898512fa40344bb8b2518460f6c760825306f6116c61d87451abe3d8c44e93c0943b17cc75489b704ba30ec4078a1d175d404e5bf900d91562a644f285f32425346e5bc897a83bf0a2c386918f06aa1b7c4ff92f70252077a1e1cd1b1b0a19c44f292b9281a4bfc7de92ff25720f0c338942925fe4ae43388693091a124c48888e7148a4bc47f0889d0ab2156c3de8e689a373aa42f98d1b05e22ffc8068f3513c140367f492c51b0a155459288ab1fe32a649094fe9937626ac4ce92711489346e75485f30a0e43dc68d89c11e2f24e44e18fbd1319346e28e8d1b1b0a3c5c64e8f351f5f15545928a7d1b493cd612e899925562d6c57f46718ce2016c4f24f2b8c26374a78bc9a71286256c4c289b51382274c76f801d17e617a478b841a9e5346b44c24db586520c8c0ac90de93cb36d44f289aa9b0b36149b292fa9e3338dc97982ca9e2b224c4dc4edf934e0f6c4e94ec786ee25f2754c19f1df536d64f28db49d37314449c4e87a6ca38da6adc06504f1352e16180e4956317fc5584cdf84fa356a3c0cb7906ee337c455467b8cf6152453180b51a961e02719c54f12f9352e44e8d4b114519ee35d867a9c0727844a1898512e2265c6b88fce815f13f424f80af098e4ba426440af89fa127c93280af00860fa2700cc51128536e64b98987240a27826b8c7d715561f6c3de8e1910da3fa26a5c7bd0e5a352a6adc32f1e322f926a5cd7d1fd2257c4988fcf12e934366868d1589fa127c8098a629a1b034c031815f08122ada67cc5ff0e1a3ba263fc49f24c931163168d969833275460c8e0113bd306612e89b713aa357c60c818d12ba17fc25589b70ce2123c4e688170a023ca44a24c199abe27544db825d18321ec43a38a690bae2ee44ae84ab0d2619c424789cd102e1404647894498331a3c2554bb7a29227325c9c1a7008d1cae3958986968f2edc13880970e750fde1f983f713e92bc64b589c5157f123c6514a77a1021862180c34506011fbe2fb86b28b0317dc97e40e981d20b5616a902e82db0ebc1d8826f02d9100e39187ef091a3c4426c8d69000e100a2bdc57b00b61602533c44f0a8128ee25689e5891e12344dc41f9832e06fc0fc489f84de0db420c478b80fe048c505412f892a1e2a07ec0ad05e2140c09780fc8d0f1a3c9c2425b88e2019412d8ec70cf911c62388ec70d0d224624789cc8017205455987f7106a107c005858c90f3063455e8abf012a027483a481f85e6434240bc81721a2006a40bc2ef05d2261c17986b112e609f44a289b71a9a1c344f0423b85160acc8d180ad0476011a3c5c4cf1c72318a1fdc1b70f0e1e2c38a8059092e154c1fd84d88c6f18dc4a287bd0fb6309a31cc1831122182c22186108c6b0d141bb908d2282228c3d887bd0e5a0a7c86d90908ae30d1414a92170f02151e02d898e8a17) (q (ReplayFast.packedGroup 6 0x318a63ec48f18fa2eaa637cffd0a0e1ac2612c27d0ea6225c5bd4b63836209f405f8b6318de108a5a2c5f9161528de13e8300907f18bc61240418082082c8c644f5a4662d121cfc83f05530bbc0454073855240ec00d80732812465c154903b00e6502441f801a855304bc24f839f146e17cc7da8e290552131a1cfcab11dce04bc4c289e106ee25c470185f90d6e0bd427a839f0f7a3c645f6439f930a22ac5d589cb073e3c5a773cee71e6b0bcc799c5ff0d6d3c6605a8d14873f0e7c3694f1781a63452773c0af025d28de4ec812f09fa250c4c289e112b606c4773897105ea28dc35b87bf0bae17e457d89a713a600747f54ee7982e04ba714c12f09fa1adc24f84f51e2e0bd42648ea925d113d62f982ef1dce2614177897104fa250c4e08e290d5a04bc02d89cb09ea20943e18af706d228ca714c5f31c513c5e2f982a905de3b9e27e8d6b1c063b5e24f8cf09c0727844c2897104fa4b147014e299ad604ba154c2a900b635ac27e8e2885530bd41548d0b025d3b0687f91ef1d7f19242c4412f825e2702727c289089939268c48997050626125cec449173a08da717d04b0d7a383e5ad8b7a9bff26a44b184a7126a5074039899f091e153c6514cef813212b265fc08b05ca0f0a0a9c4fd05e203f4055908282570bc41448cbf1d8a054c0954a77838e17c423d8c03052236ac82491b690cb112c15b92f7098215023f6c98d12663c6488287bd11562c9230cccef0d390f861748e0e8533245402d8928800f2bbc55986bd091e43e436584ab0452048c21d8bdf0e4200e43ad87ed10ca1864003809f053229dc4134007800e01fc1f046199566123c255843b07b618626dbc6bd000e01f46ff900908bf117c2124ca78d7a329a681c5550a96329e4c3805b12f92ffe75f88ae9783153c36086ee943b127c28180fd037a49dc8d8844b0a89095e81e93d681d303a4364808b05e20bbc17282570a9238f441f8a1d1fb6133c5cd898713320a0c7d24b9d8912011413c4a1d943a095c2a480e90d92022c17782e5107e25744e1849f02e6298c4d480b5003a038c3b58aef15fe1476678899884af03a4364808b05de0b9428e8a1d04ae20fc4e1849f02e6161c41a8aef15fe2e6c4cc42578a3a016c3858257169a26e212bc5f3143a3d64328870b1b8a184c33f8b8515ee1aac12b8a2982c212fa28ec51d143b022c17880e9128a17cc3aecd6b170a13ac5d7451d899e03a404582ef05ca17cc0b98587106a2bbc57f851d130e25d4385865126ee3dc437f451d906e2a6428e8e2e81d317cc04582e505de1b24372883f01d22e745e0828b0dca2e6c24f8fdb170205fc3ae8063080e173431e8db5065a2fea3aec17f05160e8c6e3832b06a6044a074c08b05de0b9436486e5107e489404582e505e203a449d89330dcf153c7f040e981d2153c65340e98d763d7470c408b9d5217cc7458bff011603a450e86e71c720444847875d1452153c49d8ca79f7a263a514c9cd1332123c7608afe8dcf486437343c586660f123aeced713691b9e745808b01d21b9c9c789b68dcf3a2c50e8bff01d24ac464e8ea901160a5437380d91e6a4abc2ad85590aaa1d7448888e7148a26347f483db113a225c1b883350d26124c6af8aab0f8a3494186830b0966046c1268e488dcf2ffc74580e925622874514855513322bfc577889d0f76357c3734a2997fe3a2c07492b1143a3c5a373ce8b17fe022c0748a1d0a92155461a894513320234539898705124b4465386e7056608e48dd8528943b03a40458e8b1f6a38246818e38822327842a789ca81d32ffc04585f31f6a03a408889b51356423c49b81730b0e20d45778aff1a06262a088c5f31d523a2c5ff808b01d2287408889c3211e251412e81730b0e20dc41a8d5f15de12ac57f848f13320b5670489cc822317cc5ff80e905aa2acc6af8835113a28a4522908f022128a62f98ea91f6a3a2c5ff808b01d2287435d8d5f113a1b3c196828b056628a4681c5f3175e139c5cd4a29956620d47738e9a85ab17cc7548e8b17fe022c0748a1d05aa26ec5148e091c9e4a2a514cfe113190b562f98ea91d162ffc04580e9143a1aec8478a2909660b5404688a915de1b3c1968b4b851a0aca514ca290516382468183db127a2d2c4e24d03926a267c5a5c17321ea161c046883524c20aca514ca2907b624d47ac8d02945324f47ac92ec85ab12ac259848f011a1bcc1b48a291c320b545804a29851638245a58ec6943b27844e0908f12863b7c0b98587106e20cc6af8aab095635b424789971c12272a074cea917fe022c2f980e9136a3b7c61d880f143e4852074c4cf1d522ffc0458e8b01d226dc12e86711e6a30ec704880f1abe43fc4e687e3113a2872074cfb5011636dc06c84cf0b721aec514889d112e22846af8a99155633dc19b8c23164a1ff4129836908064b540748b0088073ccc2678da518762d5c6c88377080528a62f98ea901163db45d783ef1fc228a266accd5103928a626789911312262c95c8a289edb1aec367832d1b6e0a2c1598ee7814e19247104db79f6a022c2678506969707345e2901c8117339c01285f31dce022a097d0011285022e2f982951d523ed47458bff19ce13f4912808b051238e45a589bb12a23db44ce8e9b003a05cc2f4812e969717cc14a8ea91f6a3a2c5ff8ce709fa48940458e3921fe) (ReplayFast.packedGroup 6 0x1ecc3da8a3515f62b045be913f27f23baa6c9c18d1d6a3934151809520c92dc60fb85f30bfe175c2388b71119623ac48c896b254e25544dd897f139e4ca41fc881d104220945268ab316661fdc51f87c3013a3f9c75a928520b61cf25b8c1f707da27942f985ff0bae0f6c945880f102a206450f8a350fee1edc5ab8d93123a2dc45eb919922e625425b8c1f716e20f6c1f685f30bfe175c386896d12ae09f475d8eb50c2621e4217825aa56b1b1493a52b3935a1b1493852af92e627544cc895d13b639fc73b529b937626344b389511cee26f293ac9a112c626244a68e77134549c64d7898b129e26c473b896487db07dc2f9870d07da006a91ed23d12f9486e325921aa443263424a922098271c346098bcaa4df257c4a48a71130d1cae4cc872b128949a600e8d00835b06b44985265976627344e2899f12a624ec4c789ad12fa4f6c4e352619b9e1cf291ec9c5133e254c4b4893b1e9e26b259ec85f167a3f3a91dc969091e25920fbc61f03ed48b61b8898ea447252c2f48988a44325844c689911326263c4c4854b1cf1486e37f81610df9196625f857b0cb2294a578d11f15e226ba90ac99904fe25ca909c1610dfd224644889b6a0030bbc1594b1d937a15744e3484392be25fc421894883ef1c3436e86df026a07dca15804683ef1c3409a80450a76111c90f81f718860d7a238c5f90e1a2c72119c471046616c26b4d0531ad13bce800893694cf15746b641cf8c4a394c0e788648dc31b8453386de97ff2ffc6b64cf5980e30e467a84be9cb3259c72c855500b625ca0c0c1811de532166428c8c8e9b0fbc31e874ca40b05842bd4eb38bfa30da12dc6dd1d661b7a119c25b046609e28eac2790d0138a63de8e28a38f029c535c2e30565219643286e287d7189483c8a8114d604d41f54bc39786487a23ec47d0af546fe4bc938121212e4e5c982b08217042c3f251bd838e17d496c4eb1a1e6276a33bc5ff01b2074c253892911e6234c75882e913c226a401286b7176a0d140b9867713aa43244ed83f911f61f6c41b889d184e0edc861900b20ba091c3a287a3192d23ee2ed88fa8cef46ac2ff82e901b200940cc81fd0cee16c2491c9992482248a8ddc9d519e2128430e91b7842616bc813916b2349028e07180e500f6028a8dac64d26ad3d0e4db801b13b607b44e18e39135231747a1503d80c640f21e9c71507a61cea5aec27d16fa2d7451651ad85160ca28d1c283209a38da709caef1c25409e30584770c1d381632e8e0484cf409c145806504220c8c1338cf1219f128c221c60b0c22110c21650278516409c15882b302f6433c194502785160b9410983230652200c0ac9027097e15d43308c070d5a13e48cbc4730c21433e60b80b0979b2f345bc4a298dfa1bfc6c48a289127136426f854b11253d768d082ad098e112c2644c6f871a433a609d2330e1a14ec8c7453f8a060bc405580f883ef382429f870d03ed200e194832302b20e8a336d00b0b0a041c22a880283ef382429f81df03ee19b42ff8c6e8cdb3ac483e8ad30cda26b44bc8937136e3d745d5466d95a641f42678eb1232e37fc3368377234622ac45788b11abe1db43d887bd19ee1cb47b58f031d9e1ff42c3817302d624bc13e8bed144243c460980c6a3472eac5bc868b1ff9465e4be895f157e24c2578caf112792ea604d8173175212ca83fc84715664b727fec969194624ea336c9cd091e4c020fbce090a9207dc4d6854f0a9626dc4d58701180e4b1a0fbc54903ee1bf43808267072a48ea0fbce090a7e077c71c8ffd139a25cc247907d128a412c40c87b7128a00947588987232e2f540c3832d0dbe184c4d485ff0c5e27545e989db038207dc33685ce9ffb382429f81df0a9e25a48d58e331d8e09f47fe907f127546664b1937b12cd465e13e8c8ea313276c4c3895d073a266251dca991abe279451d933ea203123c87a84ab07ae02640489100a2d3084c9fb43838c820e0c37851659ffe371276ec5931db9458699389dc889b17c4226511d8886414488e512b8a9e1e42892c54f1351447e4ea854f1389334e0b08cd294ab125452a511d8c06173288cc4cd0996127c2844ac99592371287bc67d1ea61822879c5f503822a4a86dc25d255543260e385f515253cee4db894512e63cec9505015894e4aac6af9014a17b15744e550b38d762bbc4f990bb0e7542be36186c51386016c4dc4fab958a1e425b3c2e31d892b865708e7c94ef448c53e912c94ab15745b3912293d3300c53b81c713d229540ae8faaa107005400b842311bd414e37782530de52c7631286dd0b5e112c58e40318062254a824d2d30dfe11f4380503d80ca0e8a800c3db12693fc617282b29fd3082c6cb4fe395561f8c85741eda11e04ac57e81ed11293e962a78d6c9f23105c2554f718362017a7b6c7750c7e118c2e54f598d220a0438c891f0e9219042e34e438d261a3c2f08c8d0dda3eca683c3551a212f9e3128be68583220c50181b1111628fc2f085c70d220b2416281490b26172c50f8afb058202fc06089270e223f8c72147438a2a10d4365421b892a15742878d0709b107ce18985b70436080a0a7c7e7111a3072081c6c50206059c1b7855f017a07cc0a7410584fe125408280b9011e406c3a187b49e2f0b2416582851f213b9e9c2868f20a538a64558baa8a1709f42854e038a96))) (q (q (ReplayFast.packedGroup 6 0xfb40fb85f30bfe175c43b8e39102521de25389c312ba276c4a292a5227a163c17287f300ea211c43b49e3894e048440881df07da07dc2f9870d194238e45388813894e28bc4078aab143e3e94965481183be13441f681f70be617fc238870d138a273c4ea930f0d82204c4088f3d16ee26ea408c47103be26441f689c503ee17fc4aa85d7127a00744084813939e26444e2897f1c52426a408c955127a0b941448075030e323a090c4a707da11c43868cb502423cf4578870d196a048479e84d107da07dc2f985ff102620444a9896922b224ea409c96d12ae456449f481188e207dc26885ff094e1c3465a81211e7a4a841ed8811128e24b42a78ba8902311c40fb84d10bfe129c3868cb502423cf49508813125e153c4088a2e90270f6c0c68fa3109a2b045174121894e13441f681f70be617fc2eb8471102604844b989d512ba276c12e818d0b1e2af2409c9c51372254c4e3896907b606347d188451c7234a2090c1f70be632d415d84a709a20fb42ff85d708e21b0471c8813119623ac48c896b139e26ec97183f9103a2ddc5678a4d15660de41bd8095251604844f9481387b612ac4078815143e28d43fb8b571026247463d8c5d1ad203644f14c7b937a31ec4b34d698d820f6c255880f0fc6402450f8aab0aca44b47b281431ad132d623881f70bae17fc2f983ed155e109c65a854f13b532d623881f70bae17fc2f983ed155e109c88f83ed196a38cc4c34cb5996a153c4b94cb583ee17fc1ed85d708e232d42a7895c996b09f40d887bf21224d9a557c9c512a625f44e389cd12d209f40d8923c89a30fb40fb85f30bfe175c238870d0d2613444f28ad31122474c930926f250a2abc65a848f12fa06c48df8ca1247648f63df9090a37f32d42478aaf03ee0fb426889e515a617cc2ff84710e1a48f40ef9264996b2abc0fb85f307da134494289e515a617fc4d688910d2625e471491be955f0fb4268848b155e312c91d4c8f9f4a05cc1b14aaf87da134438689e51e7a32d40fb926f08e249842ff91d30d261a3c2eb818d25a229a45578c8ea5a307dc2ff83ed09a2474c38689e51e7a32d42f9928524de11c49308ad311221a4c34785d7135a4b0648688c5031a0074364854f02e6161c41b87470eda1ec45be85a501ca3ad41ec92c0a593187c30552c1812e3baa953c54f13594a164e3848f136149be4cf848f133549864e2848f135d474e4a9848f129d32d649b848f127513462688cb509fa122c38681f70be60b3e35a8d15059e1a6265ac70d1cba1c342688e9918261a3c1f681f70be617fc2eb8471196a231c4dd89b91222239c4ce8951131a24e44b3801d031a217c0b987b30f6a28d457d8b290b4a38b407283d904e2025c9304cb5892a125c24c89c5133e254c4648969127624544c789c710be00740b987b30f6a2bec3fb8b291969466660580e2996b038c7f59183181702f448f44d19826122c1f681f70bfe22542f985d708e21c3465a850301ce39b48698495084e27144cf895312d225f44e384d11815039e28184710e1a328435a84270a92298c07384c7099214ec1f44cb58e1a07dc2f984710bae17fc60983ed196a3434736c9bb133a25ec4a889bd131a0e743df8e5d12cd32d6349868f092a267c4a9893b12fa197c4e34c3d92f612544be4b5d938612544e64a71938631744ed4843a62a26da409c94d12a22f5c4ab442787da07dc2f985ff08e2109c569881312d625544bf89c5139e27540d883771c5245fa409c70d08e207dc2ff85f3084e2b4c2d6884312da26044ab89db102629c44c9481383ee17cc1f689c71826204c4d84843884e2b4c4218b5d0b1e1c3423881f70bfe17cc2d68c3d130e32d49378974996b07dc2ff8949031a0fb44be858f0bae304c73d848f282930f60fb85ff0be6109c5698471187a4624609825d26cd30f613e8ad306ee28b41f681f70bfe254c3608027179a252c2478c13129d2d76386847103ee17fc2f985ad07da25cc4a3896912be0e744b08c1310262592421c42715a60fb43de88ab108625cc4b48bab12bd210e3dd88470b1e1c3423881f70bae17fc2f9842715a616b45ae8843129235f40c68c1314d225e2421c7bb1666211c386847103ee17fc2f9842715a616b45ae8949108632d45be4b5d8f7a22ac56983ed03ee17fc2eb87bf12a62eac4ae47bf8f7e28fc57d87bb108e163c0d8906b031a3fac2078fa28b5b26844b1894d12ee268c4d4827d031a06c41bb909116ba1eec3098b331879109e1f681f70be617fc2388427182635f42d689a1133a26244cf89a327161254362858f209916b62138c1307da07dc2f985ff08e216b44c889bb138a273c84d87c116e31f9c8a445ad884e304c0fb85f30bfe2dc44c6896712f625442d689bc96e3109c6098d7d03ee17cc1f685ff08e22dc44b68993138e4cdc8e984950d8a0cbc3d687c50fc60c2c0ff861f1cd92dc62138c1303ee0fb42ff8b7112be25244ba897d092a45ce3628e7696e311c40fb85ff07da109c6098b7107f2163c83589531296251c24a86c51cf12dc64298b3316e212546c9c9690062263a5b8c8590fce2f5a213c1f70be60fb42ff85d708e227945b889ab135e266c4a789b112f24cfc0d883f9084e20825b8c1f707da27942f985ff0bae11c43648b7111c6230c4d08963129a24244bb89a304fa06c48b983dd1b26) (ReplayFast.packedGroup 6 0x722138c6970e0a09c489a82cf8cc24b0a138c70104b61c14330869708122eec0688d1309f1096e3858b4c83ef17dc45b8a58837737fc4cd417d98e61ebc24f817d0d31041604692f48207061c63940e78bfa33e43d7403195ee196c35281610af6412423c8c308043039c01083ed03ee17fc2eb870d0062133c5698f3d0206077c1728b3f051213f45da8d87133626b44a7898b126e4a9c360818706e200740b983630de5040e0188ad3004213441f681f70be617fc2388103133e266c4d48c130d8249d2081c1030e1a039c018802109a20fb40fb85f30bfe11c408284fd093e0b3a090c0271295042e3b680e2820b4acc4c541038e1a039c0188f3d15a6008426883ed03ee17cc2ff85d708e2304c462890d11ca26bc4d6894f136226dc49b89650b1e4e0c36092a7258200740b98d610b0e20dc41a87470eda320c411913301c614440a18f588063008426883ed03ee17cc2ff85d708e21c34018918f182626bc4cd89ad136226ac2a5858f07f2353c31e861f04b6011452784470d064f3413c403181ce008426883ed03ee17cc2ff85d708e21c34085803113222414460894b131e264c4c5898d0b1e3a64499801d020625849678105255e486c5e58659065a114c2a58173229207a440e8825108e2ccc3b9913320364662082c01d07f2230447089050aba354c833863d0f1a1fc430f8e2d1daa1072081c70d004239744c540318216039c01084d107da07dc2f985ff08e21c3401889ad136226ac3629271167e141c09094311e8500c608584d107da07dc2f985ff08e2109c08189c512a6271c4b489b900621eb473b8a1f1cfe43145eb41038d8a042c213870d01ce3a6415d84d103ee17cc2ff85d708e24a6c08188cd139e23b44ab893f26ba25b400e818d0f661edc197827f15f61a540828feb1c5a3c7c13781ba820711c40fb85ff0be61344362810b084e4a6c38680e71d32175c1fc873717960cb490d865908a6195c52586ff0a920da45eb881d104220943f38b3310461fdc51f87730e5a2474408881312d6255400e810302e6240c20e83ad090a09bc138919e90270fe42c78b531026251c45e801d02e6303c07280e300f6302a409c27f0fc9204649e892d10be24ba39bc1f70bfe009c213c70d1cb907a61fc8a8f17ad042e01084d107da07dc2f985ff08e21c344cf899b13121b1472e927481cf13441f681f70bfe22542f9847102161cdc60980e721a607a44cf92b5131107a639b81f70bfe11c444a810b01ce434c21383ed1d261cdc0fb85ff08e2225408580e721a6109c2a485f3182607a426883ed0bae1c347368811252e18f441d92af0aba2aba408c73703ee17fc23888950216039c8698c1307da214c5998d930e6e07dc2ff88950216039c869854b084d1cde0f4810b00420fb40fb85ff0bae11c438689af133626b44a789790b1e1cdc4d58ad3194226dc4b287bf1cf51cde1fc906b0cbf2dc442c41e9804207dc2f989b1021617fc44a80e721a6197c0f440e78216127c073465f804207dc2f989b102160fb42ff889521a62c74213410b8cbe07dc2f9870d0216008472e89b08cbf042c3868e5d0216077c01084d107da07dc2ff8471135e266c4d6894f12f224dc4c593810b1e1b14141865f234626ac56988428217008426883ed03ee17cc2ff85d708e21cdc0858c13133626b44a789b112f224dc4b293832702163c00e827d03ca20e43c78dc31666209c56986c11e75042e01083ed03ee17cc08589b11a1a109c58e81e983d2276a085cd7d0e6e008426883ed03ee17fc2eb858f0216266c4d6894f126e262c9c19381003a1b14528410b8e6e13441f681f70bfe042c4a4897d12ea45cc4af410b83ee17cc68687370b1e35f426883ed0bfe20444a9894d12a224b44a583f9017e1b14085481183ee17cc68687370b1e35f426883ed036220444cf899d131224d405f86c5209a0b22408c1f70be6343439b858f1afa2044497865f12cd20460fb85f31a1a1cdc2c78d7d09a20fb42eb818d102224ec8b98932902306c400e865f03ca263485787970d291cde01081f70be617fc238896b12aa26844e789af12fe24f46868b63137516b655282d88043008425383ed0e1a2d2430f864b1d7218220f4d0c5084d0486386928f20f20bc456983ed03ee17fc1448c390db609e412d84470d06195c32c9441171900861f68121133e26a40108935224a05cc6ff858703be20cc4c481ad95563e92010c0d903ee0fb4090899f13521b042f989a308e226842c789090bfe253446188e309a2175c3869125035a0bfc0ef85ad12c63cf40c6899d157a2b3c5b583d507ba00842438e1d106e20d46af8a9914422c42010c80b101a1cec39b8271004207a43c78ab314421c520d6c9a31342163c4a688c3131249d46b68ca1115622bc4ce8a9919061df467b8bff27720a1c6324121894e13441f681f70be61c3409081df102206b44e389cd245a38fc4098ca116ee26e2409c3ed03be263c4e681f70be6271c2ff895307b6129c26884710e1a24ec93282e5051201d453d8187065a3e8c4278c28835b129c090870d13c6204c0d682e5167e0a2403a817914ea13a434c41ad8242077c6c289e3094e20441ed81f70be617fc38681ad12ba276c4cc894524d2261a0d6c12103be0fb425389e303ee20441ed85ff08e231f40d6481393c6129c090881103be)) (q (ReplayFast.packedGroup 6 0x3984017889d112e185434982810f6240e43f186dd054d3b864c88021132e26645e989930cf6252c2ee8ee08cf713f45ee867a9dc325d45e98993132206c47708549156e298c1f780b516a6216c3e18d8505953b864c9897503622f4c27e849f004238b44cc89911dc202d427b83ef16a628fc4568e189dc30084716899312ea06c44cc8d851dfd3b565e98991004238b44cc89931daa25d4770894b0bba06c427e849f1b0a3bcc5a983ef156e13dc2a480b51dff4ff470c4ef390b628fc3e188ad059621b470c4ee189fa00844cb89991cf619ee558867a9dab2f4c760c49f19753a1e882900c97a7262c00d898f17a6266474389330a9e05cc2c388371d73357c6db4e8780362f4c4cc898b131e26447438bab1156357c51789889d0f3a1c280897517ba02ca743cbd31332264c00d898b131e26444c68e8713112f4e4c8801b131e262c0108e2d0e1626241ed848f13262f4c2558613101e287c3f18b850c96152437f850f2596108496f8adc9d0f157462e4e818a061ada73dc2f30036140c7994e79837a006a2e0c6910b820b22736c989113a2c6c92f89950f7a39e4736898e9cf317dc02d899921922a4c4ba8d7d03564242736c89d1636497c4ca85f7114233dc6af8a2f131622dc49981730b0e152c2a7898d13321c2c7744e61a71227e2716c997173e016c43e4e298d163002713c5ef225e03aa712c5590a9a151e2a389989c3f119c12487449c1f0a3415b4db7891e12ac1e5898907b63be44c84055891e1af4288850f1b6e041c02a84249c07067c7134a0fa7662cbc5074d9d86f63672667c55b199d37fe2ad91cc800f2acc00390f49bf70a0404a82a29bef3c7c1e985a09b9710342554dc78e0e1bfa6e1c58f03d1352e6a584ac9ae31aec82046dd801a1b72590ceff1641332615d8d70997f1b9490644278132109a593c27d164d31e63728cc88623133c188478b801a1e2a62ac55518a91efe2f487be8233029408c4c6f85763a1a1e1c2a907850e0e3618382985b3b045cf481780b6205a5d3c291174d2d6e2508b5a8a7f4f1c29f484f851a213a5b3c289238d2b063248e1e90f70aa465f46af851e31ba277c28916cd134632d860881a31a5c06882db05b24afc0bf861d204d034634b805b01a213441c886af02fe47ac6e344d189a2127c067803f091613bc499896118f2262a277c0d1019e13bc34b887b0e0a198498b487b893e0da495f887b125e3e04525894290f7016c43d8c2d12d23b2c525897090f7016c5258c6489a3127c067803f0e1a034434b8941136625bc2688ac11329134602d82bb072221ec2684ac18136016c4e4832f04fe0a843da8ac12095364e2a8909e9b0f220c50f931c9ad3272c2a589c09aa7061c0174d4d9a9a24ea694c4951c05248e8dd89229a2706c45284ba397462782681c9e312bd335e56e8cbd9d0212fa65ac1731285323e5eb899e86230c449a084dd17ae02fc49a4c7b86d63b2a632c9b5135a262c765893698b7203c6af8a03113a3c24444831a988f15749174b9f973e32744cb4c139b0622625ecc48d18b5248e4918972979733b492a8a5a977712345894ba9870e379c37a42c19116220c1608a3f1406287c8ed906b01861a3c348905b19fa379c3a44b958c7a4a5a5b8c02f113a027404a8d5f0efa0f5c2c990d48167033c1758895025602ca5adc0a90a6a131a29fc53b1b2e18b40a8d3230412409c21640d785e2140c44a8cd70a7e05440a980d6963b02ac9774b11819e3452578c4951cf12b4e3d38c96955f163c0d886cf113a228c3a38c830e5a23dc6468b5307620ebc23281711dc12946871917e941709f452846dd8a22143c08d83bb141505d65e583571432365c36e40fb8942329207cc2d901f603e49a780a902e92a967078c3a94a306345284a8f950e17bc2818a7b9cc22e02538c34504fa00ba52cc34504fa32f2017c02f053d29468a083451bf513c617580cf09e21a5c5ca44f18a023a0c4f584f10a0227ac2028e8302c20a446fb44f189e236aa329c1610ca5288e055907293cf13f455849e386ee25ca48ecd0312f522de281881e819b128c28080cd228521de17490d0909f0bbc4f347ef85e61fba421c58b0e5e311a409d2311b2e18ec8c8481184c6074239bc5f91ad51c36096869705d61c345d388948e1b140424f8f228def09f431a44e7a07a433a272ca5909ce43420e4d1e316f504b60e4849f0946122c01086f721fe04b449b89b7254e331c4da412d80421bdc1e6812d1286044465143cd928a372c5ad8bd8825b008437b812d0a9e06ee7a2893a825b00840dd86f721fe3ff409684e52096288425593f90e9e2dec2fc8a5d11b20f3444b88a1030e1c643f18cf71f521de4288858702d6041a096c02121fe203c6af87e3113a143c1b189f9084204b237bd0ff11fa237445e892f12d225944b1897312e2153c6288837106a357c5779101068e1b3a272cbd909563bcc49e43ed928626d41f689a689a30cac8f4832288e3128c138925519da47a46dd44478d2e1602213cf5f14461daa204d04706550fb64b8895b22b2274a1d6c93b126a3fbc49e41c983921c2c60392bf218213945c2436390fa4b5a0e4d24b039243ea0f8c943130a25c44da93c3132d07260e4869709ca15dc25f83630dfe1ac435a8e2503e20bd21b1c5770dee09c62cc90ce839309c42bb857509de) (ReplayFast.packedGroup 6 0x13f463f8d150d6e1ad405a86730e1603d44b98d0312d24ff45d540418dca340c8ec895f0dca340c497868d0d761b04361897112d2258435088831556280c37a8a330a92259c25193ab0082082c1ab82931b693d0e8d0826689cf2e6c10984e71c613cee0928a249e4724ec04d89ac96ab17dc5aa4cbd8cae32f22afc4950abe02f426e4f1f876e09ac3414de386f6378a78cc34915e93bfe2e482510b893bce1bd927c9dc30b8c82c4ed5a05a1b3a75cc70b26ee335e6038cd69cf73fdc2558285102a1c443fb91289cdb13f417582e518fd02be4f38bdd015d36de3d88a99053e1a4c5eb47b98a961ee251ec48f14791ee64428883111a2bbc50f8cf70d9e08a4411849509ba1ee42c393bd104e144409e808517be0c0c9354d9d8a062d026c6c273076935962fa81c70ba1350e24a8d4309b1339e8588d64993f321c5c84bf58136352a5b1c2e7019e2d1e1489238956b159c8fc4a9b936a32844e08d6918b9290e44e889716362aac35086f30a9e2722512c15702251cc62c2858708722fd220fc7750c7e439a00fc3db0bca1a3c5518713031a063c545873117be10e4259841f0136007a2b8c63f1535158e2b1837b0de5151e17489e880632d340184403956a30ea0e1c4752409062e0c585f30042265c2018a251d5225846b58571133224cc2a381c30dee252a512c021132e062c51280e912c128960c585711266151c4c88403004238b44cb8a59103e252a2a3c403031617cc8fa8974880700847168997031617cc2a3898b0b7224144c48a2501b214044c692b9148626445478ce70e16227444b88a123ca26646af8a9919ee2c94589855506f2100a521c54713160f6c61d8d5f113a339a512c9330ae3008471689970a8e262c0c580e9222225822a3c8c1120a2384521896116c624cc2a3894b0042265c6c181730ae2227445088a30eda33dc3968a25184e09bc2c68587131212145a388d68a8f00840c58c9f0bde2d8c4998a4312c2265c6c181730ae222844518cf70e5a309c6c684fd0b0e26342aa854b0a8d363643b8d6b1b09327e5218021132e327c4b0818b0ae239b44c84447888e32ea64fca43259e2d8c4b089911266230448288e10042265c64f889d1312488c80c4ce78042327e52189610ae2265a630c5f31525316e0d58a9296c7062c5b18bfd85d6339a5b1c18b116e252c521896112ea140c01089971c5a296437b8991133217bc6b54a4383160084074899690e70b9414481cd10e5022e172808a90e70b5c8bc8a74896b05f45c042c3895e0b0c07040b38a0202ca082c1050959062e25a801b131e262c01089971c5a062c2fc887316c62ec438589990a9e36dc4078ab31abe2aac41a889d0de6290c2c34b63931212d44c5801b131e00844cb8e2d031617e4439899312c24b5c0e4889d01362a64499914905d62dd44c64873831621cc4b08d7d0042265c7168d830fda00ba521c3a721f121ce4398999096a262c00d898f031636646db870b0bf2008400d8c5b0c2608ca439c4b5131625d400d898f17563ae445547ed830e2d1225ac7ed031621cc14485f9096a2d82439c9890fda264c010899710e6140c27e8933131a05cc2be8a430a8d21ce010899712c2062c2fc8873129626243f68d6b0d6e26641758933003a05cc521898d1a2a02d4071876d2281290e0b989930afa15544c784a114851fb64ba88731296062c4c985f90fda1c2c6b58ee9193e2624281898d12c22d8c49947ed90e6252c4ba8c6112c236144cc89930362262406b89330fda00740b98d15016a2ff41654c9f831617e44c98873129625d4774898d1312035c773893298c300844cb899310e6252c4ba81b1133225d46c28a5090e7062c2fe8c6110e6263467c84fd132e35ac33d899890e7318443982f3126625d4743899900b634a44c7487398c225d40c585fd132626244398aeb131a008438589971c5a26646c280a516ee24cc24a8e7b131d21ce439818a98c3062c2fe83e1052212d60c5861d0b5e12d434c4bd382e615f2521c587106a2bbc8468c4b12c11cbe39791488317062c5218bd318171c2c8d54bd39486062c02d898f17a625d4010870b1b3217fc7168ee92441290e4a5818b17a62644010870b132e38b452185031d322e2c4ba8a5912c1290e0c5805b131e2f4c4c4894b132624cc0b9801d0afa26345c285490b0e20dc3b68f1901c515f62a58c612291062e4c4818b131a26642aa857d12ea008471689931322163c46089050bb60fe46b08c0b1532320c2708f011485302e4cc80210316263471685550afa4d7a47dca99190613642708b53010e302a2bec18b131a00847168997132626645e989910b1e230448288e10afa140c4998989004a15542ed83f9238235843208c9f1532320c26c84e11e022d4c04380b5017a06ac48f8a75129625842ff82e911f5327e44e93c10aaa22ac7b18d9d0e8915f677f818b131a26644c98555004238b44cb89910bba4fa42be898f092a3bcc1728289131216b65bb90331b8515f64c98bd31332062c01089970942327c0de82e505122d847dc857d1b1a16b264fc9910bba074c4b092cf1b0645043d89039193e0a9a0c5c02113262f4c76a898f1dc213f40c58eff929607b61748f328317265c4cc854f132217749f48ef305ca0a240f6893303162622779c1d3132e2644716890511c225849678d8325ae)))) (q (q (q (ReplayFast.packedGroup 6 0x18745a289db030e05ec2f181b107f2076430588570f6529c606c80d31352008443c85f310f627844b98a7124562c465f78c9c85ab276c00d8bb681f303e406c80d3135200844f088790be6022c4b9834514e222749a290f905a929c64b980d31352357c60c92ab07963bf45c04879804227844db89c31252234c47989db003627348a48007103903e617588950a063a6458380fd004219cc981828f01f2032c9f98d3c8fe7009c0c5439f89e22c420a9c02113c1034e44a80d3073e26dc0a98ed726050e7e06989a912ba24a446988f3094e00844f0839f0166261c3f98e09112243fc43c89db146625cc2fc908e9467349c5bd834504fa2dc243cc021094e1fcc70490ff01a602cc4c3839f13c217bc8478a5d12e6061c53847f381a6129c0598021073e27840c58aff113a1ef48c485ef211e29749318972873f25745dc89d5094e00844f089a901a60e7c4ed801b0b1e273444890ff20da28bc4b98d5f05e22274367832d1a690e7e4ae8bb9094e008412e89d513c226a4069892911a623cc27887f3139a224487f8a2f1abe0e7c44e8973217640c443c47f39c1248640c589730e4e306444e442783162e7c19d8dee81a7034c4db89a9128a133c4ae892911a623cc01089e1084e0aec3f989d517720974519824e8fe725740b989b7135200742fc8a330ed6039404d917d12e5109e069895d004227844a289b7135200744c38ce110f6276c00d889121fe109c3f98b038bf245f23f9c9b7135224a446988f313aa09740dc858f1b8d093e0b9801d0ed61e3c3ec87f3106a3d7c73980e50296106c777858700f6032423184850ec61d9c39d873f227e093c8ef4a33804227844db8ab315de449c57f8973031638244e690f9146643d23fdc41b0ff61f2e3b98e7289931c9c4b940d39d82343406984fd16063aa417a40d3893e13f406987cb12ba2ee44ea8945130e127c27e89a9003a0fbc5a79195099214ec298808d13c243fc0b98a5901ca25cc3b780e91c0d2d3e1f789a9128a0f2c225841b1af61fec0468773169d13de24f84fd01a72adc27b815f01a51f2e3e584fd07d231fa3e5c02113c203a44ed8f430f952d365a689869b8f39ec30a8e8e924727542f789228d0f261c4e186871386261c05f83f903622fcc82a88250d221f0c5244dbf8426285c8b44d95851e19aa6acc60b0c1e11dc2164d3d851e46941099027085a072c66ad25906452fbe70490fe969b09f43a940b9817a02e44fa4b4b99aa369241dc83b0ca6371a583c2eb1d012b2e23c883a9493270c5f7898694473f447d240fd85e2140c07e8a229467023419685c090cb1924305472987aa1692340c5971c56176475841a78d02069c5838b4a8d030a3415a466b962a3822130c2611e4a1a022d9c5b30b5e05e43358d3c8b830a247f8435b9b2e0d6c6cb81a71c1e365c0d3853d15f213042da455f90ca16d20b6c28b1c061a6207acacb054d010649780f512de157c4b48d59008225c44a380f512de05b44b6892f0e5217024f1c6fd0dfe0e4c56e47298c7a25bc6338549149117062f0895f036224bc47e88bd11ba1a8c4458883147e280c64685cb0d22164c2e082c5016e0dcc38a88a518cd157e0b6896d01ea25bc4a3805b12e6340c2f0895f036224bc34f8fb31116220c3468691147e2aac5018b790b920b2c2a483ef016a02fc4b384a309f501064a380f512de05b44b685e112be06c449788fd117a237434f88851116220c4478a3f1556280c396839d12c2157c4b4805b12e6340c02086bb1eda4ea49da91df059618f405d90b3205625aa2afc883143e280c4b781b111fa22f43948967017e125485a855f1e2d1ca64b7917112de222c51f888314061ca405d80b7016a1af4447872d110a2acc2f081b111fa22f446e89e3276a0b1434885c9191a0fbc2328a3312ca127c27d4a33a3be43d47a080db20e9278e1b48ceb13c51ca62f081b105960b241b489e30d2245c46df8c8c82db03d44b7895f02da1a844418aab0e522eac4b9472981ea25bc5a689710d42223c3968ccd125e03d44b7816d169a25c44af8a330d421ca44b39171111e1cb44428ab3125e251c47e88bd11ba37041b491df0526342c4b2910112c51ca64418a1f017e125485a8729225a0fbc2a489731b2a367e1b48dc09b2b02fc6b882ca969b05b4497895f169a259c24a8e5918c535c60d59116969b05b407a896f125e2d346accd9512e52d363848b4c946703d456f896e82db03d44b7896902da2b7c4af892f017e25bc02d89730082340c47e88bd11ba4774165868d0d260a1412886a111062aac50f8b131b3e27cc38a901f12c505b64b380f512de251c4af896900b625cc0208d03125e35644b1827b0c7a23f445e88dd003a17ac353888b1106223c57d87f714061cb48488de7216e494c0d585d507de107420d829308b610dc4b089f3078a05b207ac2f501ea28cc4b38e8b1ae225a417a8fb509fa009c704818a9ae30bd407a895f1466259c74589731a0624bc28680211f6a25c427e896502e635c2519ce8b125e257c743897281eb24bc4af80f512ca28cc00d896905ea05cc01085f912e21acc38589731a0635c66b88baa946703d400d923b12d225944a3895f12da06c4497896b12c63b9c1ed896718fa12ac4b9880f10323ae4501872d0042333472440f592be251c17a896d036224bc4b18ee712ce) (ReplayFast.packedGroup 6 0x177413a4153868a50f43ec8aef0fb61ec45a281871bc101be0ca892100de246430e8ed3030e07e42f5890880df01bc0ca892100d6179c0a9816f202d06560ca81e101d2249214ec6bd0531078614e81e11df624620f0c8fd032a24940a98a93035607841a28afb0fba50f20f0c18d00de01ac0f0429d82f6061c0ca892511fa054c037806b00da0d141db87db0fb20c143d88f7d03c2076414f89050356240413d85cf08f6174c66a8d9b081108d630e886483f31a7c54b8f36832b054c0ca891918e605e425a4195804224842f3815300de01ac34f816f91162bec62d81e682a7054c2f9892082a705bc4458afb02a505be015802d0092012c02680290bda405c8cf41538bae01bc03581e703561a8c44587f70bae01ac03886490baa22ec48440f991d245b447340d3a206161a033c15301a600842ff8067136e205c4488195079a2ac44b9406781a600844f085ff03a6234c4798067139a43fc0ca894501f205bc0b98973011e19dc1a28b7b1daa261c44b88a31b0a0dcc13e872d005e0edc5f8827323761e8c3d390811b9e2d320cac0d302a63cd20b7c02121fe034c4f0894501f225cc33b8d27130d03e606985ff02a6279c5b080f880cf034c0a980670942131c0468cf313324d84214816f128a05cc0fc8973015a065402341f981a619dc66f8986832b0bbc0ca416f804206f45ad83611be605bc023415381a6054c2538503176a25140fc8973004219dc4f089870e2e0464679899883f3034c15481530a06251406981f912e619dc14e41f98042054c28189e101a60bbc01285ff03f2054c28184a7176a26a44a2817313b615f44e689870e2e06144cc4153846a054c44e802113c216545bd41539352034c60c84c902a508d64b989a9046a21ec00d423581a625cc17789b7139a224401085ff10f616544ed823513aa28bc2ed858f1abe34d444e8794853b276c4a2898711a624a425384fd176a26a41e488330fae1eb43b4829d03b2054a14ec987128a0a5406981d311e624a40b9867517e2430c14e8637076e0dcc1ba805908471eac13943c987f202fc5018a1f08462fcc80f83c919322b52264c6c90bfa26dc58884c9130e09f435589c3068a2dec44e802f1abe3d32355c987136e0a542fe8c2f19c113264db82950bfa0ba43558b750e1a27a44a2801b013622442568d5f113a329426446ab9352141c06c844710f1194e2c789ba8c7723bc46789f48a3b1aac3294427945a06c452043bd80b623a21d2c5eb083506861de8f1c815f1a744428ab31442347c9fc906480cf016c1d280d300ce00842ff89e1015e26dc00d83c31c12205c4b989990342140412e90148343016c4b9802113c2382490a89b7128a026c21341958bfe06f401281a0815f016c1d280d300ce02bc4e191ef094200844f08987032a0bcc4a287170a39065602d80d304ee17fc7408025032a07f21d2c05b01a60ba42ff90c9003647bc5838945004a19dc0d0897280cf016c03380d30c3a1ed2033c05b074a277c350888515de019c31d9283272e12fc1c786d28c774d2c4f0419d866a2bd2075cb6f1385019e02d819d01d6019c4f083a5943618ec9d340eb80b6087c42680d280cf016c0ce89db130e019c4ef885712e6058c8f789b70d4222144458ab315f618745b280eb0b5e25740c383cb0bc206c40f1914f09561a4c1d28fb280cf016c06980670035215e02d82950d9206742868299068a215c4db801b1246277a42bc05b033a276c4c3853500ce297c4d480d312ba061c4ef85e322cd067602d89870a1a0a6448d89df0bda06744f0885712e6248c13e8345136e14d46168d5314bd248e4b989e111e61a844428b33195e36e248dc05b01a617f477b89e11d5225cc1a2827d00ce1654017818714b9019e8f7853500cd215e2f6816323de18745de85ae909b17f410f47b5833203aa31dc5ab033b286c31d819c8f2b0cb43ca435b9c060d6c6714795a1fe1b3c4f044c989922662102c64f0c16081494a437f8dde0dfc378472b8356246a343d3b90c820de47fa4595a1fe38245cf437f988e3b1a1a6c49f1eba099a16ac32d04cd03e64a289c3130e38e45ae81190e56077c4f040d3869a25cc07c89451352034c4e1895d02e60b5475489db0bc615f434389cd273a006a16ac02113c20d344b980e901a60d344b982d501f225140b989a91386276c2be922513990b564e189a921b6203c50f887b05a90d364ae89a901f2251400e80d3069a26dc338809b02e6352a1a6c153069a25744d480f9128a007406989c30b2a1fe41bf861d168a3be40bd83cb0836178c3c6c86513b516563da834d12ba03e44a280d3135218745a28ef9030e05ec1f28a6f0316182c6ac86490942276c65285e30d0d0d364ae80f9128a26a400e892911a623cc4ea8bb9031a00844f08595109a1e543da913303ca0d340d5878d16fa31844ed478d8c2a185c39e834520361c622cac7e71352034c4e1837f0b2a38e45ae84d88b2b26a44ae8bb901f2251406989d5094216544ed8cbb0d0d16564ae818d01f2251414a89a9003a034c2f98699152609ec0d581e50f1a280c524828f260503e606989a912ba03e44c38a710a06035c4b9802113c2215c2f4818d068a07643d98a3f14b21a2487f859509420f2c2618c2d13b606c460d485794e2275407c898701ae25cc4ae80d3004227844e189a91246)) (q (ReplayFast.packedGroup 6 0x5434f888b110628fc50191d7275d01e602d88e9091e1af400488ef038a23742eb85e111b60694350888515662bbc25580790d950a6600488ef002e005400c82991116220c51f8a03053a237c16486910b920c162ef88e2853b002447780030972071462588dc838b0714479805b11d21c2447886bd16f6227458d829980123e4a0e2c00911de071456f9082838b00244778003038a239425c8cba838b1b940048019002e23bc55388eb0e1e0a5400188e7002a1a84445888d147e2ca488988d901ce236c01385e111c2172c0b7c63d04262a42073c2e7174d0026385800911d6005c00c80e7038a2d4a073c02111e223cc4298a3f15de22b40738aff11c1039e01088f10d76000c4738cf109460be42a788e880d3285c109935a8013039c03480090dca000c47385f9004e062c30e8f0f168a05ec305860f0c9a456c8b5406980d2042e01088f080d301a4073c70b11e501a600188e70b72039c47484a3003606f446c810b00d216aca02410b8006239c27e8017002a2d8446f837705961ef43ed8fa11736062a073c5f90006239c0098015211e23649f282e511be388c739400980123eb446e40098006239c00488f30216239407388f10bfa30bc7a288d88217039c47886bb002a13f41f080bf9aea237a004c00311ce17f461788d901ce23c4009801500b623a435e81731f5a23745bd810b1139000e00188f300121c2c05f816f038f23ac0e2c5db11c505be0e288e9092a005400c80090a96138c41287c3017e05bc0e388db0bc6238a10fce7311b1071e7c18c3721062372004c8ef038a23a424a8005802a006485a4003838a23a424a80150032157427187e7111a3e4c00c81c511d2125400a855d09c620744118aef0d820144002800311660084478850f0a22071c6e286cf0c2e185408e8008838f07144748495002a00642ae84e3004223c440e882315de22cc0fc40bf838a23a424a8017002a006405f88f10a96138c40e8821104628fc5a985cb11d618f430e81c683f3002c35e8dc50d9e143c2888229086a047443141c78d7a454a05fc0bf004223ba05fc1c511d2125405f41c5838a23bc02d88f3003200542aa8ad909c107162dc801b00b623cc0b78555038a2a6441b88ab038e314446c41c7804223c4583859f11bd071602d88f30aaa005400c84e082df005c00a80190bae05bc4758b5310b21f9c0e288e900b623cc2aa84e0838b238c00c80170bae05bc475865f16a505be0b785f911dd06567f588da82df16e434d821f11d212542eb80bf8d46313c7f240a58776391a037c289038e493c1708bc480db21f436289ca80d701840318cd51005013601089c8809742f44e04049a5fe32fa015c02b05e63a2a016c9c11ad226d476f8b4a805717dc32d8049038a2d54015805b009600b44e089cb1a522612016c04b0bee196c5aa85cd07de173c0d581c50056016c01689b91e2a25f402682a912d101360b98dd9164e15246cf402d809617dc32d8b550b9a0fbc2e781ab038a00ac024805b005a013461e891d02e6161c41a8aef1046143c2108dc50c261342026c04b0bee196c5aa85cd07de173c0d581c50056012402d802d1a52013474d85491c790136694883515de2dec1548966809717dc32d8b550b9a0fbc2e781ab038a00ac024805b005a24e449d89430a960aa46a1892e805b00b449d86bd128500b601689c11ad2261405f88a680931734565883a805b1a3434586bd13723c544be889b112500ae56e8e3c80532b7493c400b82de24841e48195122a006c1e6892505321aec2508029001624440fc80a506e224046528904805323d4036816f12420f2400d89150092012c015804d005200b4489800b00d62442036c00b12220124025802b009a00a401683c9122601b4037857d121101be1e4816f124201bc47c89151cf223f414c8503053a07b4480429d879a10220cac00b12220124025802b009a00a401683c9122601ae484872f0609002e1e4816f124201bc47c800b05de0bcc47e88f5032a249467c801b00d624520cac06f11f205bc490800b05de23f41a281950fb22bbc367908d0539002e0b7892100de23e400580718bfe2baa005c3c902de248403788f9121a006c48a890900164ef448c8837106a039c6af8aef124a43d457f90f90d7a2dec0468905065a23f4145900080170f6c024804b00560134014802d0792244c2ed806f00e2002c51743c980de23e40b7892107920aa447e43c987920f344928cc327791026492806d06ee497487087d8879b05bc010892083f301b403881f91bfa2c921e4c06f11f205bc49085f700da01c449482990792249438387ef186e1acc47a88fd05d201ac4808ee9122207e424a8842879324a40b7892105321af4745816f124201bc47c82ef11fa43940ca43618de61bd43468dea860b152c3fe4275949e48ca0b7c16f0d4107e62a585550531038e59d80e282a7065c6b1406f82a62484024804b00560134014802d00de244c2f0869f02df05bc44641cf8c3a394c0e78609087e413a0a9c153004224920f0c89501f901ae035806d121a123c5fa4195868a50f20a9c15311fa0654a1e93dd065a0cd41b4890505160784480837712523ae438587010dfe37d423e41e1984205e481741958fbe05be67b93bc82a70124025802b009a00a4016806f1226074c14a8345287a1f6c1828153233e) (ReplayFast.packedGroup 6 0x5e0368e2c802b002c00187c7050627ec3c883811cfa42541c484671cd2016404187a103e5004e1858313023a3e9a004c6bb194d00162478ad08007000c0028050800700244778adf0006237c00b801519220b22001c0510006001600488ef0972122c0024003802623cc02d88e90006239c24a8009000a23ba001c01311e600244778079000623b402884ff1db228540144013801223bc03c800911de013c46d800311da004c00c80bf11c63134070888b030e1fdc1d283cb2211038600488ef002e004c2f58a11189902fe028800911de005c00988eb202e179c4458afb1fda079446e81871639013e00188ed009e300c31e80bf11b22d8c028800911de1a844418aab1a4a03e407d88e0809f23ac00188ed009e02fc46c82e7168d013e00488ef11c6179403c800911de033c473869d1106287c02740bf8012071203cc0e311b1014600488ef00260054472813311b6014446c86a1111622343fb8b2901c205f404688dd017e237c97a88eb00f2238a05fc00911de02fc47986a11106280c00b810a80a3073c09988db017e23cc472800311da005c00a88831406287c5ab8b6300a101e600488ef0026006403c41cf80123e4a099c00911de04cc2f588e28267239400488ef0266198a0cacba515c504ce00488ef0d3e02fc479800311da005c009888511162bbc57d81e5030e04cc46e8fed1fa64234478417d8026005480141338266237c4468b29000623b40be81cd15f905f60098015043d04ce00b8883140602fc479810b802a2fda05fc8e3017e236c472805b11d2123c00488ef000623b400b80130bd631345418885030e2acc2558a2f0796442447540bf80060c6447640798bca3d52028cbf711bd002600488e2809f005400c84e12242155405f4009801201e4473800311da004c00a8019009e23cc02d870b11d2367424a854b11b2136c3e58824809f002c03c88e7000623b401088f100a2013c00a88b30032155435d84e1103a2a64577883711563b3c611810b11d603a46d088dd20621ce2085caef004223c400188ed1d522dec46e400991ca002447583db00f2239c2468015003230ec4078a1f09b611b42a580be8013065446e800911b2239403c88e7000623b4028804f151e008438588f107ce23ca05fc3bd11e5002603c88e711ca000c47680bf11d600242468013002a026c0708769143e3f9205fc07911ce2394246800311da004c00a83db0586026c46e80bf0552236a05fc8e507b601e44738013003217a4201841a80f3004c00a801900f223ac471810b11b204cc46d85e9017e23941ed87fa817f000c47680bf09fa2d02099c10b11b2000c47680bf002e004c00a81330bee07dc65d88dd1dd2237c0e788e48217000c47680bf11c601e447580170026005427885011942237c46e827d02fa042c46d417d8bee1ae2085c5e9031a20e205fc021000623b405f84fd0a021ab446c8e8b11e2239400188ed11e603a47a288dc817f23c400188ed002a1c2c07488f311ba1aec08588db10ee02fa085c07911d6042c38588f300f223ac00188ed01d2237400b80131fd643843c7410b8bd2238a03cc079021605f417288dd000623b427888d900260054739876b15de008438588f1211a23ca085c07902fa0b9446e800311da13c446c85ef002a3ba447291130ed62acc893810a82fb042c0be88e9032a237484187bb04672bbc875417da432000c47685ef02fa23c446e90830f763df40f7c18b038f0a4c3354079800623b4004800311da17bc575807911d2382447084a316ea2364472809b04fe071c65d88de838f005c0098015217d01e600188ed0bde2dd446c8aeb11ca004c00a807910321dcc0ca900311b906560018ea911d901e600188ed2096002675488dc800706540e3800311ce01e400481950bae3ba447280170026005435888e30a02178c46c88db1f063acc46f88dd039f09f47a4419580f2002400b8019032a163c475861d039e172c31e85f9168a19fc35981ef0465079e37f86fd204a2b720cac01700264ebc42d8797039e23ac0f3819503ce4ebc0e788eb10b61f0c42c87f900f20a7414c88e2853b0ba484142998006239c03c8009002600645748f5511c9079e03c88dd275e073c4758853108e216c004800311ce0a6446f82e503ce2ba40c388e514d2238a14cc00311ce01e43e18017002a0a620e7c85b0f861e5c00188e700f2002400b8013002a073c46e8eb311b607940c381e711be0a6616482cb0506062c1bb8eb911e5079e65082e515d201d20e7c85b0f86216459481cf11ca420c03c80090006239c00980151e7a400c46c41cf80f20024001871f11cd01e603c88ee838b23bc071c013002a05cc071407980f2238c2ef8009002e004c00c869d11161fdc51f841d16a6172c24088eb0c7a18742fd867c80f3236c2f08009002e004c00c86a311162bec3fb8a3f03ce2d4c2e5826b11d618f430e868311c6120420e4009801223bc1828079053a237a03cc29911d6071446e828900f223c48dc866f033e073a14cc00911de005c00c8aa680f30024477801700322a9c475829911ca002447781c511ba000c473801700320f2446f83cd00b601e4474869f0d7a222c57a8a3f066a172c470863d248628e45cd857508e10f360048fc887930a64472800911de005c00a829d00f223cc1bb8adf05950a7600488ef002e))) (q (q (ReplayFast.packedGroup 6 0x320c5778aab083e205c38a8de30de21904164446d8372185c2ed858f0f2605cc1ed8c511ee611b425984ab0122026424887ce8b674534378446d901e357c555889d0e221c5432086f087cf026c06c83451ade22745bd868d1a99070e04d81bb138a1a6c4cf8d2b123220646af87b7113a42341a2806717aa302c4be41bb838606ec385806687c317f4920439f8c7a429210cc50107c20e7c05941bb83861b9448d90ff139606ec4a983e70bf208642368ea912d216cc1e588a512fa2c1c27889ad12132a944dc48a5a1ba294437881ab0c7a408a236c5f907ce06ec4a9891b1396271c484846d211e2dd44b482eb114924262fc83e70376254c48d89cb11c22c1c452896888db1b9448d90ff13960f9c2fc821913722c944558a991c72242210cc3691d8e48b41758b07051e2dd44d682d9137202d4236821910390f9e1f3850b8c3a3b4c0bd823487cf0f9c48d86e5127606ec4a989cb138e142c4b480270316229430e8d3c914b25f47638d128a17246c37285f913962fa44be8119182e26e21f3c93b123626b44e58f45160625a20ddc9150a1626b42fe891b13961b9487f81bb185e26e44f28e3916f6225c5558b1320a60f9a0ddc50b135a246c0dd89ca8a1717f448d89cb0dca43fc731893b0a160ba44528aeb12d226e41a28eaf06d20832285ce631236272c37290ff0a1624567d689688a1724ec4be8ec7052a09f428589b9025a13f47c38b7a921327943fe41c38d360134484893b122a070c4e5891f023226e248fc5f90386019c48a89091396247c4b48ee922f9247e49d850b146e26e47748f229213247c48489c6923f1a144a981c300ce24541bb81b11236272c52889690bf22e2248dc69b0099245634d8915123301344e5491592fa17e47428bb1127625a42fc81c300ce3d144d68ee91c72244e35d8cc6922305cc662490d83164ddc65e86fc92132a1c2808a8e920b096422441e9937206c477385e303d224ec28189e4862b0e4491f815f02b60c520e1c61d0386192c0f3451d8a3a1a920e1cb850c3a192c37f81c30c11147628e8af690e307644b4457b8c3a17ec304846b0cf9019616188710c8d018603280610af524062528d0891fb0b9c3c481b491f7208c40e48f982e639cc92680e48fd32764756893e87c70eec21987e907c521b63c8886d1cf923d6148917a91e71c2c5298b9d08de08da478c1b1145a42441b48d7f00cd238617888e091bb237421248ef86d24072471c0ab1b2e1b6447148ed836222ea475c49f1c9523a624f8c4a91cf019432b91d491cb0a2477048e385da49ea470c0ab2489237e0bc82b48cbb1974308413392be04cc4b341538d2e054a46ec7ff0609236e24f88d9839a2e0246bd21f284e356c244442380b2108a45dcbab190e4242459cd6b00e522b60e08b80834f127c05582e309fe069a453c5fb114b0b84727489b92ba3e944a548939742195476d84be91234dcc4b9487998a224f243bc2210cbd21d60b98a890d4d218e4b491a9131d0f8e21983e290b748444f8485993be27541be89da90af033c4fe8adc909b013c3a94843937e21d42a5805b139120ee0b8816b107350840f24817a78244e40f244df9106287c4458a3f057e137a3fecc8f138d1fee1e387f9877a1dea3f7c16b018d1f861a183508fbf37444d846538ca626f23eeca6d140634623e7c31903c918ee16481e48007000c690400b801618ea3e5c00b10c502be001800b015d007e001800b003d02e6001800b0171093e0058003049d1cc6001800b0e611ed6001800b14651e5e00580031bed1e5600580031c3d1e2e00588fa8f07002c0018a0e8dbb000c00586dc8ed3002c0018aae8583000c00582c0800f000c0058006878b002c1e247498006002c83f43d38016000c1e947458016000c86a43f78006002c1fb47418006002c3c5473f8006002c83243fb8006002c1fd41918016064239ec00300161e0a12ac00b0006095202bc0030016015a1cbc00b072d1cee0018c0c8e73000c73a473580163baa397c00b1a711c8e001800b0fc11c8600580031f1d1c7e00580031efd008e00180228e37000c0058d168e33000c39a47158006002c8c547118016000c9dd46b98016000c50646ab8016000c5e841698016000c0b446a38006002c74a46778006420233ac00b1ecd19ae005920e8cc7000c0058e508cbf002c3e741458016000c0a246378006373a2f7c00b0006419a2eac00300162a7a2d5c00322dd167e001800b14111386001800b1255136e005800322bd132600188d6896b002c452447d80163d8a23dc00b124d11c60018f50884f000c545441d8016000c590441b8016000c75e44098006002c73344038016000c75343cd8016000c75143c98006002c73443bd80061c6a1d2c0030e290e6600187188633000c38843058006002c4f942e78006002c3a442c98016000c3a242c38006002c391429d8006002c39f40598006002c02c429980161c8210fc00b0e8100e6005803883ef002c39e41f380161cea0f2c00b17bd073e0018db0838b002c48f417d801627da099ce87125d042e1fc8a4c81f3256c4c289d9134e0c7c2f1842681c73374772895481c346942208d5881ab1a0c92b8278817f272c4e989b5091e3b7c55e407994ea40bc1cc80d480db00844c2405186aa4114370404fa6762652014d33913b5006630884750885) (ReplayFast.packedGroup 6 0x250c1f0844905d22bac4da801b038604442478c51194620dc4b88d5f0209112603088b309fa006c81d43e180c217e45ee8ea90a8e22cc27e81f11c1240ea1b2c06120750c6e704940703150c56030812e859b0a2402d8c21056a04c4954935b06ca4674330822f1a6108061c88e3080c3269c16689c100b6046424a8d690e160c5403083e11b32274c10089d9263a0c7c2ed858f0d66302c4128d4f05e61f0c31e8cb3260908060158061862a0b344e0805b023212546b4806113b24c7440e88210fee28fc18d82011d12192c479431b96662acc16689c10e161ac44d3895b0bc60c7c02d81191ad223445c489711d0a140c4c289b5210e146475a8edd02163f9c33f40618ca238f403088f2862b269c16689c100b6046424a8d690e16175c2ff85f90be6256c4e989d9263a163c18f8dc3104a353c0d581b10ee618f44c28a53062a062c00b8e7712e20b9453a80b51dc6250c7cd8a9a859b192c12d89d90e16269c02d8a53180e1bfc4f18add257e0da40c5801704b2261422485ff0bf2256c18d89d30f821efc2c78b2912e24cd465083ef128632d427b801d01ca0b344da84a91a011c9e76787448e470a348f34715824e289237bc1871615071e0e381ef0e1638e22e0c32d066a17040c5839116a23cec580467f812a02743e741c780b6019c0e3818b0cfe247437b85ff0e2a03a472c8f7d0f76316c61f47158dee17fc33f891d038e062c00d8c490d0e39647be87d90d7221aa37bc1c7031619fc48e805b00ce1bdc01380e926b24ab233fc05b00ce071c0c5867f0e2a022c0298e588e2b016c0138687a44a006a33fd3530713432400d41ef8a922e1471c81ef0a922e1403386870d920bfc33f83890c7a3ec4699467f8a922e145d88f1a871315245c2806706e21aec343891d050619fc37b8c431cb23df439187bb0fb222a49568e7d1af20e2458b81b305ce28dc3b286b919523aaa33fc549170a247419a80670d0e1c8c956883d073a09ac3dd87150cfd1c8e54981ab02fe017c43287bb0e2b184c72a47038d7226f237bc9510d7315542a5806700b60462343d0c51c7215242f988b519e6006a236c01d113e08dc47c44459cfe38fc4cc43c3910237ca08ac53d0a76365c2999233022a1cca0a8c53b1b2e14cc0a8424f843e1eaa11bc76505cd07a62f3818d158507862a785491c7626b449d8ed912f906ee1a382231131046608c895303c225a40dd89c5031a00844e5804d0e16192c5c286ff03b6062c6c48a29072211bc4be823704fa07642f987ad138e280c47841e18786271c0dd89c50042272c026870b03c204644a988c9133e07a40c5801708da25f459f844512761a1c4dc84fd135a0f6c57f8aef049d1a1e0b9833515fe331476a889d0a920da46418b950e0511160f4818b023222544cf804d0042272c0dd89c50e1603f465089ad13720f6c222446d83d2062c4cf81bb138a0f0c4e3858f0042272c026870b0232254c236933512760fe465089b883d3267c0dd89c50786271c2c7804d0e1604644a982ff1b1224342a48add062a26e44be8ee703d22e2c49d446da7fe32a21e1c02101d2272a0f0c1bb0232254c4e285e9133d049609386ae80d70a2c15982b102f646b403581250225013634d81e1009a43fa0f0c1190786062c01381c3135a046423681e1127511b6033869b009a272c1e18fbd03150f0e033869b009a272c1e1896908da06ec4e2811912a6282c4be446d8d3601341e1811912a625a40dd89c51396267c2f48e610c2634f21f3c3450aaa36dc8a043c38d3601344e5806701d2070c4d68cf10916127c7ed89b905f229f43fe41c38d3601344e58067038625f408c895307861bdc4b443c387ce26e471c84a700ce272c58881c312fa06ec4e288c90786271c33a8b7887cf019c4e584a71622070c4be81bb138a04644a988c91d8e1bdc4b483c3138e163c2ee93e90d0e31ac3c9863f0ed21c8c1968335069222ac454818b03ee357c3de910704ce1d64516873f01b2027c5b441c3894e070c48d89cb08da24ec0338b1107ce05cc7de896903160b94253807504ce0cb476a817911dd11b608c80b283871a6c4dc8e39133e01340dd89c507b6129c4e58b1118ba2a944e3887b12d104660e189ad0d724e3449d846d12d200842ff91ab13963ba44be89b9068a04640b98717121a1524662868b18c51ae62368969038626b401085ff0e16272c0338345211a22844518cf70e5a312449d8173184e3b1c1748aeb1c72161a272c49f09fa4654440854488db070c4d689e71886070c4d6899f05de06ec4e289b9004217fc38582a913963a040338e39138e24ec0b981190bb60fe47f0858712fa062c41b8c830e562d4a0e1c46d0386310c4b441c3838624ec236907d1236272c272806703762714236899f07b6129c4dc89e52516203c6af8a1f113a1c9c486802b0a921ff2272c1bb138a070c49d846d133e0f6c48d89cb215641ec280890888db267c48d89cb0e16019c35c89c7055225a4846889d1abe43fc0e1893b05e606ec4e283db2516140427284f108d91ae638580670bfe246c4e581c3127606ec4e288c9133e06e430b86150d7225a484789b91c72317235cc3db211a22746af86b888db466c4be41c38386246c4e541c3933e1b240e18969037627144648d990552019c87f89c70b1e06e42ed87930c2e11b441b88351066)) (q (ReplayFast.packedGroup 6 0x3e403386c9094e16542a7937d023a28bc5598d5f106a22748548586823b2eac4bb40f991522bbc08880f90231044636484a70b2a1b3c00d8e0910f6360a07cc6c9094e165403388a915de1b3c64582291046123c2a7850f0a2210d408e81111fc203e40c5411191961f2a07cc6c9094e165403388a915de153c28686cf065a22bc67b88ab1abe28bc1a28c5112c624d4066c2f100d5032e45588a9115e357c67b8a79017f161c0b9800680eb1874713406183920462026c937127a163c1d6404b9152208c4558d5f095a046c28840498ac6414c182402d805a012c14480bf112a013402489a701f226d406689d300c221ec4ec812b022231744e0404b805a012c8648074809700b4025828f0635012e016804d05d602fc44a804b0e1a14040678ec513d63a0c16d934f1ce1012e02480cd01f226d476f89a713a601844f089c10096317418a8b4a817f00b42c0807593b2013402489a701f226d406689d300c2044462e8bdd1381013607c89b500c20124026848f005a033476f89a713a627844688943004a01d44b883ed22b2026c257880f102a20645368a350e5a111c4ec81d703d6163c2ed827b0502061c0c78297017e06ac5a985c707e619041d283f70f4a059c1bd9434817f0ba416b81f506d244c2045c1bf245101d6016808b005a0b9407c80750092269c07c89d9019a274c2ed858f030e02fa039ca2f1369012606689d3134e018407c802d0712256c2f48049261238240c5897104fe006c4da8edf0b2a2784985832f10be40e43d987c9146a0c2c75d81ff0c262192024c02d05ca0a2407c801b00c216544da89e12432270443981cd05ae29d41b480cb1f5e0fbc928402d81f20184016801b10f603e40168e09031601240308026805b01cc0f880610a024ac407c89c1019a274c4d389b5005a317418ac3ef23da27620f8c0cd13a6269c07c89b5130a01244ad89431e9e25c4039850724320d92024c061009240ec07c8049062a0184704887b03e10c5602480f900360d92024c073134e03e44da80cd13a6018428089c12562012462e89d8809301cc28085f701f201844f08595175e0fbc024407380e60c541df881f12b50efe03089e1130a033407c89b51dbe0efc7048c7d00990efe1df8315130a062c06689d300c2278442f87ad1406017c0d58c60877f25c4030831501f221ea18ac98500c203e400d804d019a26d476f8c7d13c101ce030807283af018407c8595136a03344e989d90036163c026848f1ff103e618a80f909fa01840eb8072862b075c07c831483af01844f081d7258a03ec85541d783ae270427e806103da256c07c8943134e0074254854902222adc53180b51ce61dbc3fb83ef134e0efc4ec80cd13a6256c2ee84fd01f2250c7b083cb0d0e31fa254c0f903ae27040308cb513c233fc379849f00c22784678930a83af0efc4ec80cd13a6269c2ed806113c21554267831f01f2250c46881730952256c27181ab09da075a271c2e9099e23d2254c1730bb615541f0c5ef18bd0efe1df83e112b50efe22383be87c303e44a180cd13a601844f083e1130a022c4b88b3d132e481c03089e107c226140458971019a274c07c8943167a265c14784a9162a42aa254c0cd13a603e44a183e1130a01844f08cb5011625c49588c5f15562cf417c899688931dc4224447985862032224c2c915750f8615d83bf8be603e403088b309fa04ba0decc9f1cf903e607c812d8bfe312207cc0f9037a0c6c14780fb02590c6e03092bc825b04b407c82eb160e140c18d849f1d0627ac0678ec508f20b6c0b083be8637018487f804d13b2175c06689d313c2270402584950b5a269a0dec12d13b2018407c89e1037a2c74026817915fa29d481789c1009602d41b48495241222ac54c831f09c504b65fe80f981f2035c4ad898513b206c403089e1019a274c4b88c3f0f7e269a07cc5f31d020bc403089e1130a009c4cb895b12e209f407c8cf3139503e647688bb18b62762066c12d01f232d403080cd025e4ac44f08d95031633fc6b6412d81f232d406689c1134e018495889e1009a15f42c3812d13b103e606685f901f2261458388d900c2165406692ff136a27044d392b113c2276400d928916ee2b3c026881d15320dc41bd83790216208c41b83050a222c7c78190b881f301842fc80cd256227844e089a705760ddc18d897101f2256c62492ff0b2a2de40248b7711560fbc4ec87bd23e2174a18dc061019a27044d389e111c24bfc2ca8ea916ee276207cc5f9019a01844f0897104fa03e44ec8b81035622ec4e58a7b02f2140c5ad8a5e81f325c413e81d300c227841bb82bb019a16e407c863d0c3a00f45a2412d906e20cc54c8aab1bbe1d348b6410580f60e5a066c1051d520334096894312e217e41f0831b09fa22cc8a28892863701844f0831b13690f8603080cd128604147548971009a04441f08abf13690f860828ea9019a04b42fc84fd197622ca066c1051d5225c403089e109e2261413e80cd009a22ec0d582058c92408a066c5f9174203346684105820a256c2fc806113c227641f08501211e2dd44b882eb130a09f447689cb0c3a4e5c00d8b5b019a081425f43e1928617e422483e11d82006a1f0c5f900c2278402683e109fa127c5b08971144633c44cb43e18bf20184088804d136a123c6518be912e104162fc806117ba) (ReplayFast.packedGroup 6 0x9c4bd8ed703150bce6ce82f192f2013403642a7854e0bc402d84a105e612a2017c6c116f62d7c01742a7804226140268979025a2524281897d001222fc7408d6b05e2261c4af8e332146227444b87b115561f8c01787ed031a25fa017c345005e3ea415386930a22143c5fd811b08c20992254c02719e2062a23fc68f15de208c66c888886b70f941ad445d95ca19e21f9cd97045e14f4325918c87db4de45254317872a0e4c25f86570c3e292c23a860d062e1b7a06ac62f0dfe3b242fd80d480a341e402d835505161b84028817b25ed0f5e36586cf227208a421d87ca877f1af4415889d0e8509860d98373058904fe447872d1106280c1ba813f076108d611a864904c10eb62f081b108fe1a7a1c4c96509de26aa1b2c4850b060f141d8431b84fa221459982a1111e1cb44418a0321e22fb461381f700f63bd218ac88d19ee220c5558cce861f220c5018aab002a221214bc5d9239643bc6604265a11a225c3f186bb0de60dec829834500920b9c58f86370a2204746f78281020d096e03386bb068a01340f6825b00ba34340e3405d80ce01741a280670d762de4488893084b7006c49b8979254e376a0fcccf10cf507c61098dbb039635620f5c37714a1079e2b185610591075e1bb897883a30e6440041c9a522101a0c4c07b058d06063058f250d05044613e83771e8d02fe0e8881104ca38c2052c421234901d657f818a80c31c2c82492130cb10136026807500c2016c2538900809b01d40308d990e1602fc02d8119099e3ae4650818b170a192c6038add0dfe0da45e7825904be2ecc7cc8613014a0134765893e809b0a0c35e84a71d960132052c0a5031601d402d81190d7a1b244a4893112ee3ca484e81731d96331444e88a306de15343b6872d08d903de3b1854d0aa20c14063902080c301d4030805b0232123c07b410b9b12335a07bc70b00b6046435e8b850c96152456e89e303ce1bfc12f8d830c26184436884211ffd018607b810b01b2029405f807500b6046435e848f0222075c05f81c700ea016c08c86bd091e2dec1a280611a86227444b88a1198a357c54c87e319ee05ac61d850f0a2238746c8841708ba0624243906310122c6408e411192f6259c3298c24821703dc05280bf00ea016c08c86bd091e042c4bd89bd118e259c3858685133a1ed44a8410b81ee071c0f5810b014a02fc4c0827d119a036403a805b02321af438586851346255c0e48d43068a2dac003809507e200bc41a8726821707ac07b80d9038e01d402d81190302042c00681108303165c06c80a500ea016c08c86bd091e25dc461827d16f6001c44e881d106a357c0c041eb81ee036405f807500b604640ebc96d117a258c088d149000e207207bc0a5038e03dc088895f1572259a088c0f700ea016c717811881ef029405f807500b6046435e848f126224fc497827d01ee0c3c49e40f781ee24bc052893104fa01d402d81190d7a17f41a286f7005d03de49788b9127202fc49f80a51262129c0e3807500b6046435e848f125a03dc49e85070e6d03de13e80f70b1e42b40c688270ea21a543a98ff707fe1e3c40e8853146a1edc40783dd0ae637ec9fc84da817f17cc253811100ea196c05f418183ae1df2088c25b00e902fe02d81810b9d029603a80a5017e044409ec3910df200c2088c0750e1601d457b80a4817f029403a865b014a01d405f92bf16561c2c03a40bf8e0a01d2052c111014a129c28380be814b01d40f580a500b617041a28962814b04440f5899d134603640e382bb00ea016c08c86bd091e129c87c8cc5113a225c6af8a9914761f8c2558f110cce3dd42878433027a0314052876283d704440e38075094e0a5c0f581f12652207457781f883d701d467481ea852f01d402d8119145e357c44e8ce903160cd40fcc05b21f204620f8c2eb0e163c4a0f5c3350315075e6d28b05170e38720c4c6531b4a2c1470e8f6511fe2e1a05fc07519d2044403a870b167e360c0c581c700b604646058e97017d044603a870b19ea01d205fc6bd017e3d6c66240bf84fe1af424790eb068a328c0e4889d112e00bc4968935012a357c3f1818907ae1b7425540758d92129c2ca806700ea046405f82950a9e032c37986ef20a6158c31e81d7106a161c19b83a705ce43e43ac811083af153c2478aef104633646454111891e227444b88a11abe1f8c67b84ad0a223144781807d013d02fe03380750232153c7f0848f0d92129c2ca81110a9e3f840c588bd05f222a44578cf7017d070e31f804880eb01d4253801b1c1221ec0c58389004d04468468345113a225c5fd8d5f15561f8c82985630a1e14442308305163e1ffc08e84b10776341207ccdff059101d625380f90222070c03a801a8223019c08888a915de153c247882301f2165c0eb801103f1075e08888ab1abe3a72088c48f01f2044479c84aa823b01f408d81068223019c2a7848f0d92129c2ca880f1abe1f8c44e8c8b0c2631da07cc0670d92129c2ca80f9023a070c7048111031636144518aef164a1cb40f581d712fe26ec1418ca909463e3449e41eb9c1236140c580670d9216544bb899d050632a42518f8d1269075e033811d038604444508cf7112e1f1444e8d5f094e38246c2818b01f21b242ca83db066e4d441c284ab09661a4c2498335061a0c2c08d824d02cf042458f8304823b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x220c5558a03143e11f44be84e319e2263c25484ae89c7122c25c8fdb09b22c9437a83ef0d1a2e6223eccbb091612e47ed84d90dea0fbc31e8c3088df2734237897d023211f44c789c909521a8444184af823227245558a031722017c4dc84b90356381431c8698895304644e489cd0c7a2b144fd447d8c9238c2237cdab016a04644e48cbb091612e47ed8c5688c3156c4418aab1406108e84a86aa82c300640b0817f26d6166216ec65b1c62296c10992c70032182c5958673252104f609e898f0722196c718413d827a04644e486a10846221209ec13d0e122bda09ec13d1aae04644e48ac705ba263c211caef15fe272a1fdc355051207341098e0519a905360a4814d1e210fb606d896883bb077444e43e786d60cbc13e888511062ccc3e38a031c9a3024150830d012a050c08488270ef212441cc43e3a3420f945ed43e18a8604c4056916905e50b7632d924285870b0c75241c5933e04644e48f011192271c3fe8da30bbe0fe43ba868f093202d42e481ab038a0b74170895287a3443c76343cf85c62c3405890fc869b0a3c66a871506550bce4b480db131d064e528827d03250bc69db8d5885ab39f485b80b702f909ae13e9094848718540f941dd96360aa20eac58f083e1e0a0b3c3750609051e191832b06b2289206dc32f04fe0bfc08c89c901b62734222922d023e34946b68b1702760ec41d781410f2a1d54154888516661f1c150841d07a205c40b98f9682770cbc13f87db0fb21ec43e382a106160f44126814700fa046c0b3411f865e09fc45588a911621ec458d87c70e5a2f84150869f06160f441d890f1075e077408f824302763c1a06dc2ff01b6152413540db865e09fc17f834d05aa25f41b582a9110a220c44782f3027e2ccc501872d17c20a846bc91cf21e20ebc88581d500f6036c17842d58232272416a8f8113950d3608c89c90d4222144478f7d0e5a272c5f282d512f90bce4c788851efa272c447872d1106280c599832f0232272413f826b0a920bcc16a8d5712fa271c1b5813f04c23ecc2a990f108460eba17ac7a304e50bce4c7827f065e221459982a1111e1cb44418aab0f8e2734222922d0ace0ebc1d883d1023e16ac03e8f9e84d7263c08c89c905e609ac350888511063df455589cb1ada03544e642f38232272426786a1131e0cbc13f88851106223c5998f7d1556280c3968be10542272c6b68f0d139a03544be836b1af2473c87883af1f9a0754885807b05e3031c13987a90ecd09ae08c89c9065e25f41b58283119226e43508d41110a220c4478b331406287c3968be1054235e487883af1eea0754885827307f61e8c2dc873b0ff903563848a27023227243848c3905aa2b744dc92bf0df611bc135896924e64a3c14489ad20f203544e28c6712760b8c36d867d0bae363c8fb426ba57e0da408c89c90e12263c19786a1111e1cb41d7826b0c3e0fb216ad0cb14964afa154c1191cd507e608c89c90d4222145598aef03f2399430a906883f30d2411288c903ca109c4648349044a0d140c881191392179c11288c9069207cc405811913921a844468cf71106280c4428ab31a3e12b41ed83d50e7e1d0403d82c7074e034a0edc9c500b627520e8c293245103e64da8d451365035e6b38d0a8113184c3198899015a415a036c58f16a63bfc47e405d8d3a491c442402b917e035c498802b1292076c4c082f103f225fc2c785dd00ba261c02d897d00422614004806d09fa25ec48e8c3d12ee0fe48a4801d18da2074410884710461fdc608850f0a22303c7dd842501120742036c05d130e016c4be8021130a00240ed898105e2035c498817312ee1c2c2be90c10d6a2e144bd834d0a923ca4662405d80da25dc0fc82f103b626044bf80090dca00ac4a480d7126222fc07c897b09fa3ef40c5805d0a9213cc719405d81ae24c40b9800900ba331416a895e81f300742ee858f07f21ae48e085ef1ac2190442288330fe223dc607878b01f211f20fcc0d70056076c0fc897712620aa44bd898107f225242f18987117e24740b983e085530bc40ed80d71a1907e64bb8021130a016c4be80090b2e0bc425381db130200ac4a480d7126200742f185f90e163ba44bd8c3d123a0fe48a4881d1042208c3fb850f1f760f8c7b041db8056035c01085f3130a01344bc80e905ea2bac48e80210056035c4af898512620bd47458913130d00ae06b893103b600ac48e8021055226144af8009198d00ae0ed81f90056261a0fcc6e5004226140268979093e07e2153c3cf0b41076e17880d7004226140ed84fd054e257c179825a854f076c4f382f083b7035c4988173054e24740ed897a854f00844c282f101ae0a9c0e384fd07ce096c79982ef12bd0f9e010898505e20a9c0e384fd05e717fc6b542a7854e25ec17880d7126205cc0108985001233141a289e712bd0a9e06b893102e600844c28009099e30f46628f29068a06144af41db8b0e20dc54c831081af035c0ed895e81af0bc406b85ff054d076e15385ff054e17e44a48295054e076c178897f004206344c2870b0be6261c4c083e712ed0a9e1788503054e1ada0edc97700da0bc428186b10bf20bcc4c0800905e2140c5c5895f271a25244bf8461130e016c0ed8b8512fa062c2a4810b12f60fe46a1446192fe0bc42818b8b12be4e344a482f3031a260437283e787ce) (ReplayFast.packedGroup 6 0x4f64e684af011226b408c89c900a224ec350888d165205cc1788969027a061c15b808d01be02d4568848b13ca324c2a48fc2827b02244d6811913921a8444288471e5a267a028c119139202241788969139a11f40a684a90c32272c09e898f0e12014209ec119139202244d6847d029a12a434e88850f8e220c501888f0e5a13244be82f112d2273409e89c71982061c977808d156635744e6813d138e163c1788969051204644e484a90d3a2214392882689930a0c1b591cf07620ebc186830b02e2020c10b8a9c8953046425489c8829b04644e4814d095317944cf414d939a0bc44b4839f0232272404489ad0d3a22142cd814c873f184c21786151396413c615414d939a02244d6847d0232272434e888515de223467b888f0e5a05344f2839f0922123424986931106280c3e380d905e225a446484a90762472c0b5883b03ee0c343b2898f018e0b1c4be839109dd12a6464836909de25f41b5898f09c61f3a1cfd13902e23c0c4e583b10a9243a20a6c089023227244d6869d111e1cb44468cf71106287c4458a3f110a2acc23e82f112d22734464882704f605344be8283220e263c254837309c60e7c0b88f031a3e16341ea83a50991138e309861713960d5461544a98762472c0b8839f8e7e347a0a6c11913923994464813d05c6271c0a689b915fa13bc0d58369257e0df41d883af2396114c0b58171049218ea0a6c13d138e04644e48e65119229fc0a684a906d20b6416b80b503563c441cf837c89530ebc8e590a103ca0b24885824906f905360b5814d076111f604489ad0232272435088851566211c178846913960cb44e684a908fa3994347899f0e2612be3098c2a8953221455989ad02463ada23ec089135a04644e486a1110a0bc406c88c91b1e11be5598847095612cc3478493013e1d6c14c82250452169a234c0d9023227244d688c90d420d1c1a4888515662bbc365861503ee1d646c784ab1c6a12ca1f6c0ab25990f86371832d1f150f460ba86d51fd2182a178c2f11396036c4c789cd062f192c38483170dfd0d9e2dc88c90a922b744dc87fd1e021a4c24c829f044e1f3a18dc11913921a844428b330c262c6c1a280db131e273446489c7027a13448aa897d084209f40ec831b027e089c1b48373043e07cc675830510de152456e848313720fd4321846885e70a041cc42f1823235144e4420f888218220b0c569053a20ba0a3c213204d04de282924304222b72044c08905e204da044c137011205844e3811913921a840a381559106280c4428b33139604644e483690d1a005c1c8897d1f660b144a981ab03a2061c0cb8870828f272c08c89c9028e4bac4c74147910a2bbc09b808904264b1c33092990c1504de044836902c2271c08c89c91192273409b8213028e272c87f82a9110a222c4418aef147e2aac70882f9162e18f42ad8e210c16045c309861d1ba627142ec8783044a33020a3c13704262734044836902c2271c08c89c9028e220c5558a03143e083c4be8155091612e47ed836109b1083e1c791b5259105566788136828f04dc0b089c70232272460e869d138a175c31291b6826f05844e381191392263c10789c5110e02241b489cd131e111408c89c9164a12e40aa4089826e33ac08c89c9011227140b089c70bb2051c4e5869f11062aac4428aef1192273487f93b310920bcc4b48d0909723f6c59282f90e42263a179c1191392176434f8883155621244458a3f110a2bbc46490311efa37a44c787830ab60be20a3c2f1028e3f6c65d82f1028e3f6c71c82f3139a04644e48161138e02244e285d90232272430f8ec702a2183c30586e308ee45ac19684c309fe21d449d4147828e04644e48161138e022460e89c4828f0bcc17889cd023227240b089c7011227142ec888b110628fc555861f0c1635b431e898f0dea36f4149814707a10bce1788119139205844e38089138a17640ff82130412263c2228d97139a129c30f86e3065a0dc408c89c90d3e2214441888f0f8e2aac396830b1ada30a414181e085e31c240ba8e5d05e5022609b811913920bc41b3898f01b625a4146819f05ba272c00b8089222a16c216ec62505b90d9e178864b1c610bc6107898f1c6236ec67681270c660bc402283e507c63c3c337881306cd083e4e68e7f041e272c30e83ed05bb05440cf93d107ca394a107c11913922b1c08c89c905fe05844e38f7d12d2083c34f88831556280c30e8b6512a63dc44be88e9137248b4592420f82c2271c08c89c90307175c40d4137826e057e6dd8ced02b647a209bc137131e192c2bc849f02ab34241f641378032060c0bd8e31131e04dc23a860902aa1bfc0af869913fe1b5c91b83ec82bf184c4c781191392272c00b8c68826f00640c1813702ab342c2bc41379c62263c00c817f0306083c25f815f05be25f4141815b02aa05ec37f81370c1245ac8a8898f02c2271c08c89c91396005c35088851efa25a468485b50916397c4e241378232272430981371396005c51541378306082434c853f0c5627fc36b83e1026d0586237865b02c2370400c817f041e445c9b58add080d0586237865b02c20da4237865b0d4a11f424f82dd1fe6149216ec46f027a25f432d81191392445c2e681ab0bae1a9c4418a031c6e0b744c7447d8cb61a6443f8183232e18e2237c46f06d204644e489cd0d42)) (q (ReplayFast.packedGroup 6 0x280c4458a3f0d761a3434481191392490c6e0897d138e09842ef8059192a2cd20b7c11913920144350888d19ee1b2487f887d08a6120c25f85851472154c4dc416180a21b2432590fe80d70144849887c80a304644e4806b12d201446a289ca81a343248aa86091ea60602064c61d0163182c3048f532519014608c89c901a2263c05889c7019201441be863d0c3e32e2028c119139202c44e380c90bb2014415488831556378c9d4884905ce1d9450f88c902c21bcc5bc86ef0b8605bc47e89b90bde3dda0b0c0510aaa1b9471c8119139202c44e380c90bb2163c03589690552220c5558de3275221241738789060a0b24447872d1406222c51f88851666211c464816102de1f8437881e50b86106c0da93c504fa2fb415f8189810e0f220b7c1ab00d60aa44418aab0232014405889c7275221246f180d1131e0da47638377051e23f416f82d703a644320b0c5d90b1e482c14b818f05021bb455183a507722d62064c0510552220c55580d1131e271406486f106d218940a38e31236e46943378bbe81932714068816f131d02c602886e5019238e44dc80b106ee0de408c89c900d625a415488831556378c4428ab3027a31645dd82e7186a1d9404a809b0189032602880b11d8e0da4064893b019e36aa064c4cf00a202c41bb83790232272403589690552220c5558de3111a33dc594817316720b9c3b2813d2226212c064413d811226b2058c05100d625a415488831556378c447872d111a33dc068898f11921f8459286f30de226e431e80b112fa058449d8173184e0ed41a08795027a07920b0c0cf1b56496c618414d819e13ec92d8daa827b3a444cf40b180a204644e4806b12d20aa44418a03111e1cb44428b3304fa43c4555826b164a26e458b87e11bc603444c788c908123b5c4d6406b8232272456b806b127605cc08c89c900a22324555813d06f202c44e586a1110a22344478aef19ee1cb40dd814d0b0d02c6555813d06d203444c78b0d052a218c1aa80511d8e01ac14580b102f602241e740b185660b640588157230104f60288de300d624ec06886f30de22c5c0b0813d139505860b981191392014446486a115e6290c446888f068e33dc39683b5049205363888be3191504f60b9811913920a5436486a1111a223c5948cf70e5a0ed41d882490f2a08843d187cd10120d3c01a81230b1a4804243406b852a014406c806b12fa3b1c0448119139201444d686a11106223c5558a030e5a378c5bf86f1162e01bc56880d581aa1d5403f809f02460d4203fc07f031103563b082c91d560944165406f8d26124c1e4406b8232272406a89cb05c603444c7806b01e210bc2cb806f12a601444648cad244e1a844dc8885111e13bc577872d06d244e48ef87ca81ab03444c7806b033e04f2035c2e301a2263c02886e501aa0d5403540d580de254c08c89c9138a405c4418aab110a2bbc15d80d901a2263c14a8051029a129c0f082f880df0b8c15d80d901a2263c145829500a204644e480d5034a271403786a1110a222c4418aef147e2aac50f8de3029a129c0f086f306d213bc6d781c5137105360a689ca80df03540d289c505c603444c7828b06aa0acc770808d135a01bc4428ab31d6d01be08c806f1391035617181dd01a2263c14580d50561053623486ce81ab03444c7832d06aa1b3c4e5406f8d3a30742eb806f138d034608c89c901b625a406889cb00a20dc437286a1110a220c446888f062a2aac5018cf70e5a34946b68b250c7a38e406a814d127600544be8afd02c2010c0bf918c83f30dc42d583ab163e07cc10b8fb682c30b8c144904f16ce2e4a0a6c371119205cc61483b50b1a0cc4199879503ca12144cf40d58232272402880d50d42220c5558d6d1a4a223c396888d19ee0c5444289ad06e223244e2814d02e630a41da8331066609243ca81e50f460f745f182730bce1f420a6c051023227243508883155635b41b88b251a4a280c44280db12d203444e5893b002a25f43728e3915fa18f40bf92c881ab04644e4805106e2129c3508883062a2aac6b68b25162e035418781e081ab220c5558d6d1a4a223c396888d19ee0dc44648173076a1634124830506ca267a068c11925d62722028c08901a2272c08c89c905e225a402889c5135a1a844428aef15fe1b3c4c7832d05160354046872281ab04644e4872515a10346178896900a227140a6898f02c2413c217832d139a2324068893b02e60aa444781f90e5a25f41d8836901a903464e682f112d201444e2814d131e0584827842f065a04644e488c906b603444be86a103f30a0c1b588851106223c3e38a030e5a473c185830d07620ebc10b8083107503461718c4b01a212920b0cd1113990536178896900a2271468389cc827b0d5414582b7014e2be42af4051827a02244d681191392014449d86a1111e1cb44468cf7110a2bbc559884702e60bc44b489cd1192272c89c81bb15fe1b3c62886cb131e15241cf864b0072490c406897d01a607e41ed85e51e5d04f608c89c900a224ec350888f0e5a223467b8883140605cc1788969027a0a24145897d131e0dac6bc91cf14e60ed412280bb18a2163422c8160827b04644e4805112761a84447872d02e60bc44b489cd027a0cb41aa83b1131e0da41b5897d01ab433406a413d939a04644e4813d0bae17644e387090a39) (ReplayFast.packedGroup 6 0x13f456e825f04b24e4c1e18f98819b225483940a58c2610848b240898422455488e929e805f022475c802e80c7431c063402f804200b40268063118a382402886bd005e00ac17f89e5038e26ac052896504fa2dec693889d112e1ef43be87e321ae1444287807d0ff60472052c0631c122402044c021005a01340318e0900a21af4017802b00ce4a9c5bc88a915de2dec4b28901004200b402680631c12014435e802f0056019c9538b7911522bbc5bd89650d9e0cb40318e09019a099a031c02f01f6077c31e8ed719e2122c25080891b7633b409380ff00c605d44ff80671fb64694360837f08423f04454406381f633c425081f11dae00b40e38cf10942022435e80fb19da36ec07f832d02be122c0ef863d005e018c380806718f222a457788230386029428b406381f633c46dd8ed7005a071c25080890d7a33b407f832d0916018c30986cd112e1f8c288406381f633c46dd8ed7005a071c25080890d7a33b4093811300c603fc34b848b005e469421085171056208c54c883501c2140c25b86ad0d52101c15a81790ba60c4474d40e181f633c467684a1234a36ec093811300c645ac07081df099a0ab411d41f199da36ec09381f0847719bc35b41df81f638c20e5c44f0882183207dc1cb064233c42508159005e03ec2218019170a40f20e5ccf303be084c8b4823b1ab200840e5423ba2d22864309832d19e2127c1098cf306d208ec963866100322e1211dc02d038e2e0c03340e1842600ec07041df99e601440ef802d0d7a0da40178cf10916127c8b4832d06a636fc31e80fb072a019c37888a915de208c0e191a50842071c28741c39e5600b207dc2cf21bd00be01780fb038505d638381748387070c11d8391005e0a3c08a8dbb042629920e1c23b07220a3c0e182011b7633b410982cf024e214458081f1847a07c211dc23b004200b211dc6c9047634f4122802f0d92019c02886c10c2618846e288971556094418384e484a3019c0e382f8847700bc17282510c42468411d42518426409c92c834d16010916364861d09a634f211fc947125e3b8c4b1402f9c120914010802d19d2019c11f804d118a382402892a704a22594846889715561f8c017818727062d144d7425185ca094428081c509d23422128cb611eae2cfa122c4a5197508fe01082e9051e46f4016804d1c1241844d788c500a21af4174828f05fe33a44d88067254e08fc12293b10d9e41741a481f3009222ac4578a9919ee161c0b9893717ba279499f40498ac20122122c89d112e228454c8aab19ee1bcc2c3836902e60b6449b80b5225a0e2211fc6bd068a2dec5fd8cc5112e18fc0b88aab04c907760b5837b0761070e383918e827b062c4ca411980ce277a06dc6a111062aac007818f031a226c87988831556036c3a9858f13b63cfc57140db911e1cb44418aab110a2ccc2478637093612743d383a5077a1d6c06d8999065e325c150817302e2028206dc54f15c61bbc0e18f3e80d70d5c10581dc80a304644b480db131e04f44e2821300d6272c0288625023225a4154888516661a34307860b08ee45ac72985af030e0a7c113c32d0cde2a02110c8550c1e182c401847719a904f609e899e83c305cc069413d80a20aa44428ab3146204f20eec277047d069603589cb023225a406d8317131d0586149811482ab0cb491983b7085e05c40f24119823201ac4e580510e1231d208cc161023227240aa89ad00d6272c028868b11922734222828b06aa43f43508885111a223c5688ab319ee1cb40ee8ec703c24b340d2893b138a05cc04c8c67146239942c683b1076a1564110816e83c32734763897d00d6272c028861f088a1a3408c89c912a63ecc4e3915502f6200a0eec0510d1604644e48155135a01ac4e58445139a05841aa828b05661a844428ab30956223c396888d19ee2b4473f829511920b8c49d81730132319c2c686eb086e106443b83b082c302340b041c585122a1416d4161823227240aa89ad17f201420aac06b139605546cb853b0a7a01440b08445041627fc6ac416180d649cc4e5415580d6272c0288155165a49cc222415580d6187c4e5406b80a21b2487f864b02c2271c028887d00d625a414586c921fe1a3434581191392055409c8a39072a26e467586a10a9237d4441888d18ce46845018a1f19ee24ec2178bd709b216145c683ff12fa121c130847882ab055409e416f83e6470a0aac16f02aa12fa0b7c05110fa01ac4b4828b0d9243fc10883931b650556253806b12d2240408c89c90d4205844e380510d9243fc2ba81552491058608c89c9011226b435088851566014434584ab0796267c51889c50bda3c3a035c1191392014435088831406222c51f888515de0d1436490ff10fa1aec346868920ee184c0b0806b133e05bc0e28b9703ba1524921897d027e07844e38dc109a20da42398d7122fd07862ef8261053a0164417886f0ad2191c59a41dd82c204644e480510d42221457790770c2601ac4cf816f068a2b6c113868d16660a844468cf71106287c50186c921fe21f435d88c91d9e3c0c39885d506360d9c130924312f907160b0811913920144350888515de41dc309806b133e05bc4468cf71106287c55986c921fe21f435d868b147226e40e285491d9e3c0c2c284d917ae372c18d41c580a21b2487f887d147226e41ca81391106))) (q (q (ReplayFast.packedGroup 6 0x3a400d89a50842016c0d289bf1086125405e89d717ae23ec07040e98152187432587092519038600d805b034a26fc24a88430012143a05ec2310bda0722054c61d25c9026600d864b00b606944d28cf50e1200244ee809924863b644ca89b3066a1b3c247889d1abe12ac1e592930125026600d8cf50e12277400482bb0dca233c2a48add0df2215c12084ef12b225bc9c886cf198a01a444e817102d61f6441a87b11d9e161424182c9053a07943e98ec30716477a017c01b12de1c2432589dd128200bc0b985491f1101a60048aec805f006c02d81a50e0a490c1b48017805e2652004c00921fe192c00b40198d1a281a00bc00900a21af400b90ff040226147188a5b0426110c00c8cb90c3a006c004801700a21af44ee83690c261a3434489d300d219cc88e89d90bb21a7c4428883108e280c2d182c5030e01e60d581d080d3006c229800900a21af44ee88d121fe1a3460386a51ad227044ec8c1d148e220c5018a1f1f8e1c6a004c05b173e00240878293042601a43088db3197218142159259074501a602d8b9f0012043c8da400980b62e7c8b4807900b62e7c034805b173e01e4196829319da02641b4800880d30d4c034409994b633b421592588013016c5cf8213001101e602d8b9f052601e4214842b0c0e180c1958329204a0da419691a1097e0e3c004c01b00b61a3400489dd12e202644c240098d1a1aec004811912e60266350888315b6280c509407980b62e7c03c852b0426183c01d916880f3016c5e58b9e80eb006c4ee89c12562053c26c407184220e34134406b895612b404c873e80cf006c1f68caa809b49dc22583ed1ac63c848d091c4805f006c4a08ecb13b900b624f802d194a261a016c9e1128a046401689d5005e25cc13e8061110a2ccc026808d015207a415182a113fe25740c3832d0dc601ac6cb40618d420462026c9e1128a23ac7ca853b005a0fa2017c11905160454940402d82da04644b9827d0d422214599802f011a3f5c016402f82c223aa016c08d01522be437184c10a3616ba015c5db1b8500861fc849518d9006e00d85f30eba00bc0c58071004e019c010802d009a00bc0c586bf00e200ac4b28f7d06e21f6445488d51d1a3f3c6b68b2500a215240e384a31ed21404088402b8036111c00d88b700ce00bc010802d0cf602f200dc02f0316008401686bf00e2006c030806700ea04b403c802b1afa02f427e8cc904b6333205ec071005e062c0e381331f0a243a03cc06700e200bc0168d8303161afc0f684fd038e01e445e896d125e258c4b3889106e205cc5bb83f9115222bc2be86930932315457787c719ee02f4485821d061a3b3c41c4079805e04840c5407580c201c408940618036018427e850300e20382030c70b003635ac2ff807500c201c474c80e080370084016804d00e2259400d802f03162bfc44e87b10d360144373811901d201e4095870b235601d2074c02f031600840168f7d103a006c02680e90a02279472b933e81d31c2c010802d009a00bc0c5873720f64b9c4d740b380b60692038c02f031603a4038801b00a21b1407e8021005a013403c89b1126e02cc19a81731b3233142a7806680f30134017818b15fe228467b893702e6071c2c34071804201c407e802f01f60184172807902f20b3207dc14b00e301c40748ae905de01d2038c02d01fa03a438580fb02be01c403a415f805e062c016870b00ce071c7d8802f1ada062a0a5c0e900ce00bc0c580fd0d0e01447d2802d00a203a4033802f0316071c3f488b10e5a22bc67b88ab15323a6c8a48fa1126903ee033802f03161afc07482ef05ca01d46c281c71f9603ea07ec14b01fa02ac42788948297052c010802f0316016c0d280e9005a01344d8899b15fe227454c91491356423c2ff80b28297019c0748e7900a2153c017818b00423f84016412b805a0134017818b267a3192074c02101d200b2090cf851ad9044e01787f281c300bc0c580e10e0625b449f817300423e2401640e181c2259c49c8173005e062c010870b005a07bc7c440e1805e062c02d81a50d8a152c07083f9022624bc0108d430059044e02d8bd3034903862a5802f03161b144b1893500420cbc0b98cc5005901d644a802f0316008401686bf009a03842fc80751362255c27e873700ce3cfc089802b0506332431a8ca912da287449f4113809a26c427e802f031608645b0896d10824ada03ac021005a02cc07085f9005e062c27e873715d6009c172807481670134267802f0316253c4cd85e315fe227445088a30eda1ef43fa8cf70e5a0e7401580b3126e00748c1814b08d90386010802d009a2254017818b01c2253c4d8899b135e2bfc44e876d0f621ef442f839d12ca00ac09582e5038a24dc05a8ee281c3305c070407580ea00aa070c021005a00bc6c181131e96016c0d280e10e16485c0158ae9113a0bac3b68d15016a08fa089c02f0316044c574870b004d044e017818b004200b47be88a90f761a6c089802b10da018408c4113805e062c010802d1efa1dac1758e6d0796345405a81210226255c49f8ee3134504864aa893d1dc62682089c02f0316403c090870b19e903ee017818b00560a0c8bb8e7d1e1645d203ac067005e062c3618283093e13f41c08f4715de0084016802f00e9038615d8061805e2e14385864b00c2301c06486ff093e) (ReplayFast.packedGroup 6 0x265457f889d1abe26945178c171365038632580311971029e018864b014e424c00d80fd00b6192c05481130112029c3828549022a04b42778009026627744ca80e1128104ce004921118ce250c0ce8932825b006c004812d12de25c44b09211033904b600d812106c622743d88b1b1612274410389948243006c4ee899713a63a844ad4115803609040048a05022a48440ce8b0910b623044c88993129625d44468617036233dc553837d08ca1cc208ac01b132a25649aa867881fb029c0189024814f006c04480a90c02192c053803100b603f48288045087a475207ec64b00621822053c64b006232e4053864b15ba1c1401880fd07364b4c66990cf0412182413c8c8081fb192c38292bf0062192c8138609041211ac47340a7803602240548600811300c43258cb90062192c305817f01110296577805b014e0692044c01b0062134408980a900b6069488b90ed152611cc2eb8407011227744e88995134a256457f889d1abe1ec4517885f1366305c4b7408980b60694044869d110a2bbc05280a79b06485a052c28d1a162bfc976898b13121c94691408980b606944cb89d3134e256c92f888515662ccc039885f182e25c2018c05b011202940188673223a2a4c0bf8a56814b0224309811300b6069405280a701ee03f4085cd6927c103f656480f7803600244ee89951282210c070c3351221029e00d805b034a02a408986130112029405382bb0012036407088cf13ba27444ca89d7137e210c6e283350b1e12549238cc5113a1df440e816b050e377472280c5818a0ff41de876681c32b244e989c11ad2276460e84951b0d029e0538ac9132e270424a80fc814f006c00489dd13a2275c4df804f0b1e12546ea40a5803602246f981170c26044c05480090c96016c0d280a5014e27744e8899513ae371419a858f113a225c45187b10f8a1cb404c804f130621341b5848f024a0c2c4d9927703fe4e4a053c0d9022e016c0d280a7159223444cb89d313b2261407080fd183a291c253849d093622141e58283166649dc4b8832f0e7103864cb89b5091e03f2053c117014e0a4431180091a161c9407392110d42304c938888513a61d244b840a785c6029c57e828911bd029600d80891be6045c30981130152192c02d81a5002e038407b88d113ba265c4e989d9196a250c3508885111a223c0528ab319ee1cb414482971a1601cc633858d278a15340b740f78036016c0d280a90226184c04480e10c96005c67a8df3022e371444e88a11146357c58d8cf70e5a1a8446789d1132a275c4a0802f066a05cc14483b31a1626cc2c3858d091e06e46c98e650a9a034c0b7880904da0b22070c64b06d21c142a4808901c24f8c09e40e18036192c1b487050aee15d413885490152044c3098089002e33d407093e113b9038632587050a9202a402d81a5248e20d444280e118ce21e460e893e81c3312c01740178036016c0d2801706d21c142a48665063a491c63387d9132a32a44c14017802e00243508885110622344478aef14062ca43968dc51ed6265c4e989d9130a32d414b85d90b1e0a0c5f2812d19810296442888f15de1cb484e9306802f006c00b40898c26016c0d280a51592038408586730c9637cc08a8a39014a045c3108613022602a402d89d3130a03dc04489d881ef234426782ff0012016c0d2858f0bb21a7c4428883111e211c501872d0b4647f407b897105164684090870506d243bc09682850e7e342c4da412d904e3b74516849d0632421207bc5d90d3e221442391fd0b1e168c447872d1106280c411827d2116063c4138edd04c2127431b83a50ef21e9c0fb8273278a10cc5f580f7020e144a070c0a51be6045c30981130152002402d81a501c204b456488d113a627046b4898513b2291c24a858f0bb2307426f89ed1106223444783fd050a287c67b872d0632448420b82bd052e0792096c64b04010386325805b01c217341f780a50c26044c0548009034a28ac095c9c1134e451c3f3888d24be274a070c64b0ce61bf4514847514b5029600d82ff1be6045c309811301520024325805b034a27744e88dc5113a225c45088a30f622a643f18cf70e5a04ac0528591025a26fc42180e10a2226947b28ecf0cd904b600d80a913a2192c08980091be6277402d81a50c26371444e87b111461cb409580a50b1e275c51c810b0ce602260448ba1097d04ae00d811700b606942458495137e045468481258036260c24d849d091e1a4c467939112de29640ec8739031e05cc31b8ad2814b006c08989dd00b606943098dc5112e1f8c3108df30012192c6ea827b014a04544c1827d12de4684109832901fe14542108a5a82432b7437c8dcc822b490c09b812515b9029600d811313ba002402d81a51086192c05241138c3e30ac3848b4902260c5c325813506be08bc8c641138c3e1c2432586df20f2083c82741118842144a052ca5b014a32e207ec00913b2261429089d281f7208c2888aef08fe485c181882681af164439e40bd803626fc4d2896f15e22742054c64b0c3a32e430e80a90456175c325861d0c12035c7a980bd084202a4946870901f6002402d81a50d3a221457788230a1e125452240fb80b606946b4869d110a2bbc074caff1cb5035e32580d6817b192c05e80d78c3a182406b92db252502f6325861d0c123d4c325861d0c12)) (q (ReplayFast.packedGroup 6 0x6420f7c0450459022e149808a83db127c45641e1851e33520efcacd01f5076634081188393464c06541c79c5604620e2c7d501f5070e2958050837314bc02841a58bbe2cc41fc8883143e3f747bb863f0c8208da0cec6c30de5062e19793308037006c22e40f9803603e20c2c01b10b105d600d884282db006c88c404f8036013a005c01b0015057e00d8d2e829f006c26b414b803619e209bc01b1e0904d600d92a28267006c9bf412d80364e42095c01b1409049600d8caa822f006c208411580363dba089c01b1791042e00d82fa81fb006c4ac40fb8036233a07bc01b05ed03a600d898281c3006c38740cb80362772054c01b1349029600d85088127006c4df4089803626ca034c01b12dd019e00d8940807b006c4eb403b80362742018c01b0c0100be00d802f13ba005c08c8009006215242a78051094600ec31e91b522c21b4c08783690a5e14a426a84290c0e34b43c293908077006c004801713ba26cc01780310232153c02884a30ab615642a488cf007a227444b88a31abe1ec43e2872d007626548b08371066a019c03480ff0a5e14a42148d2d008e045c044830504920eba044cb1f08e2042403e84ac80d3006c4ca84a3061a312c0274067803627744ca8335002e04641b8854f001210744b7403b894632e4710821305261624086832900761dfa01ec01b002e04642a7805113ba00245bd8aff12de061409e4031802e04647f0813d05f2006c4d98099119e22a44578aef19ee2dec36586cf18a216141a384390f9611bc2cb8092805f006c4ee89b3002e04644678009137e210c24680991fc204f40178051007a0d1c0188043085e10a40f28ac113ae2b3c02d88ab115219d46af8aef07ae30ea02dcde320a60b2201ec48d0d9e331444e889702e605ac6af8a9915562c4c25684dd1eea2de482983968063006c4679391068e4f2c1b486f31f5e22ac4578d5f19ee30ec20b8585081a115c0b7402f802e04647f0813d01960be200bc0a90226022400b802f00621b94338805b00120694033803d01c22762033c0111196233446288c70bb247da01ec03d1362395c4d587df00d226ba01ec03d1d26152c2a68d23137a176460e8af51a3e22144468349068e0f740038cf702de343a01ecc67000e2b1a018c01b13a2275c4df8843136631744d2402f803600c402d81a50152044c0448017005e002401e89dd137e4e44367889d153245244d2403d8d42220c50f803100b6069405481130112005c017800901c235144b3914912c500c602d81a50152044c0448017005e00c4004864b051a00f403380a507da42c41968af501c30c7c09540a580b606943258113015200c400b8089005e00f40338295094e002408580a5118e26ec32989390bb230740b98c6715ea222c44693c50aa215341a48347147e2ca467b81f703ca16343ac82c902de028c053c4131dfd029624a854b18ce22e449e858f00d3307403888850f72491a033c01b051a00244ee89bf00ce32e407b406780360fb44d2832d1bae452201ec01b00b606940178009007a27744e889bf1086256400d84950b1e233c03480671972207407d899480d3125403880690132079458c87cf07fa451c40e8a9915de208c41b8aff0a22402c0834099869205c466240718c2a491c8b288350e3901a682e89ef11ed019e7228495010a3d943f288070a2100f6908869d110a211c5b6888d19ee220c50f888b147e2bec411805b034a00bc004803d13a627046b4895b0b0e163c24a914714fe4484805858502e2143c28883fd010610c426d403da422002402d81a515ea0cb401e8cb924221a744428aef01d204ca01ec28d1dc200f4033402f803600244eb88cd13b2273c4de84950a963514633896d127e0a3401789572422405c4f88af5110a220c30b86150692208c50f81e50f7214447b28676805f006c4eb83ed13460cb46738af4802f00c43258cb9005e029c04481130152002402d81a500e2005c6be806911a2265c4e989d9130a0c744b8832f0bb2163c34f9167110a220c3e38827140618dc18582612759005e07080a902260224053802f00e2016c0d280990d4222144238aef1e1217645b6858f111e1cb44418a0303a600243258997130a0c74141882704c2123c31b89b50f4e029400b8cb523963632070c0a902260224017805b034a02643508885108e2bbc78485d916da223467b8dc5242e185c30a8aff069207cc40580e11316123c69181e1000d03860548113011200bc02d81a501321a84442884715de3c242ec8b6d1b8a185490b83490c2e0a643ad81f310162bfc2c7888d19ee2ca44458a3f052a129c0528933192605cc0518e250aa2034c2c684131dfe0c12052c02f01524a04974927681330abc4e9407180b606940388c1701320abc1708ac700122bbc7848aff0b1e28f44c5409993a626d42478d23134d01c60e9800900b6069403488d1132e274c4ec897104fe0cbc2ec858f200a1a7c442888f108e2ccc3e388271dba1cb4905848f093a18dc18c879d0f4e1d541258c9702e63fea034c0a5158d00be00d80a703a6022408980a90012016c0d289dd13a203849c880690fb203f467a8071132a026401740fd80364e44367889d0f6225bc4eb858f119e260c13e8cb70efa063c092863702e22b4a038c0a70c96490c0388adc81c3006c02d811313ba02a44e881a501c2) (ReplayFast.packedGroup 6 0x2ac010802b014a01de4b98119242a26644ea86a1065e1b1444280db00ed0296015802101561b0430f80a500d2024c01d813d02ea09fc19783711ada1ddc4548d1d069d029630f802b0d820084055813f0d422214441888d16662aac67b8a8d243a2b8c88d930f04a61bb47678c9101b60a7c151832d02461b8c6cb8337062a085431d402b84ca00840558b490c3e1b8c196811106be3604117823901ae132c261808d014a03b40778a170cde07f401392cf027a03d44b04021804209946cb802b023226a44e186a11106287c8a48ebf13b500ae6cb820b188a099405586c1005601a4049803b02ea0d3c24a8bcd194a03a2015c2650d822b1490e863d07a10086055861f0dc60cb4919835902ca0704054811900d2024c01d81750d821254165808d09960f2c6d48ac1007a45245bb80bd0b1e2b3c0158021103a0dec1bc88fd05364dd2165c0ab194a0a9616580e91b921eb20e0c1650d42220c50f81c11352270c8a490a713b507063508883155605940dec6c115c60a9490e4165848a0144086c10d021e46d20a8c5f50382174209fc96b12c6259c4b085e51c8104c636082f8822304c409384cb1b520142079cac505f1035e6d4860e816b08f46f68276815749cc0a8904f0a7604440de928101560d5419680d705120b8c3508883111e2aac50f872d061a03cc1b481ef05b202d4890813e81e72b8c1d889a9138605948a4912113b602d486480f2827f270c6b6898c81af0544827853b037a044494082dd085e0d541968d85061a1a844428883111e1f1c5558a03143e1cb457183af11a627544c3899913860764141813f0d8a0c2c24a81ef01ba27b410b80d6861b18ac29d823d048a09dc028815b236a18220ded2730379086e241854d0b1506f618688e902a2413c2178355065a044405281bd0d42220c50f8aab110a208c1ae833906c61b0490e8371043611946ef898c86c726644d489c306da152c8a391211e020fd4000435d9106223c555872d184e0ce20dec53b047a06f42634339927224cc533894484370dec1bc8371060a26343ff821a861b49cc0a883551b0a0b741968111061a0ce44ea894503b221d219ccd8515590c360a8904f06aa14ec1ae823d048a0ce2178caa10b510b6e70b865c84b30da48d48d84841b12543608ae30aba0da48f9851082fb07bc74d41519962365c316815081cb1a844468b291ed633dc2a785510a9a44944ea8945130e276c0b98d0f01be039405b841302fa2a9a0f7c54b0a9e270a088c1111cba07bc19683550db20b7436b9273027a04641b886c30512305c0498175164a22ac4588a990e5a30a40338b1d01560b8c106848b09ba05e469b420d899636a43cc41ef822202a4472806724e6187c08c86e302e609946cb86c10a9e4d242c380fd106e20cc00e876d155603947d286f3011a04f41b4931e837b091416641119cba0b7407492730c3e0464099820d015606f41328d970a7a1b6447186c11756153c10a80fd115622a445787bd15321f1c4118cf70222013c09e814b0c92463430481ff062636a493b82f082230a2c10581ef1b6a03fc08891fa837b02ac0748b2d0dc623ac027813d065a024c0ba86c320be06f445588a9115e22c40608a990f8e33dc39685b706160ec41d78171042e0bc454e420da4e604cc08c861f01d2019c0b9820d20260992106c0e91d0e024c24f8b2d27a21b8c027813d065a1b0c61487d90fae1f1c555830d175603fc122805083eb127c93f415d8512065c0ae41bfa36a47ea0aec1bf041a0b6c0fa815d04b20e821adc1cd11e9028603f80a086af1544182416786e6059a1a8c0471b2e131c09886e2869f044c305434d848a183a19cc0511c3609da086c10d1c410cc60ac81c286570e1c32081b30b650c86190859307310c862e385c503660fda0ccc1990382074218ec33904750c5e18b8608863718242c48317848a011a188c58f00790c3e1228276855b055c16f40f185c603c2146c07d096100860ba80a90042024a0cfc28d093e13fc93b91b108960ab40cf92f6860f20fc1f98d10860703f437280e9026606c464480e885f717c46fc42f7893e3b42178c0a901f6024c7808ecf0d450bbe11e8ca485d717b446d8ca485d308fc34c42e595562c4c02d42d79bc62c5c18242cf84b6094425f418b81d20e0417f818b1c310b3613b931300a10b2e034920301d10b0608083b0857f03a42a780fb00d22f343f0816b8c6e07da080c17102d618ea06ec8230f8e240c08080dc857b17942b6426395fa098c27742b784aa09da06bc68f01ad015e13e8056845b152c11642198bda086215ac3f905810abe326857a855b14342a242a98a1a15fa13dc50d0a8109e6286842c80a314b402842778a4e0142138c52900a109b6298805084d714d402842698a720142086c10d00a1043e087805084cf147c02842658a66014212fc53700a1096e2b7805084ab10ac02842518ad60142122c42900a108fe2518050847b1284028423b8d9200246f442378d92002436742358d9200245bd40d78d22035a10dc6c1043508c635e87b8845b1af46a1422b94da0afa10ec2552051086630e8234841f461c3cb40498d820122025c48f0095079e36081e681f3002407c420788020222100cdad0195071e0e38c0481731764660400d801a19fa000c001017107c63608562832300441e9400f801e)))) (q (q (q (ReplayFast.packedGroup 6 0x264446086a10bb2163c4428883065635445598a030ab2156c173800313da19ac84840038d264264001416d9302264c350828308c23eaa098c9791362081c1bb88851106223c5558a030e5a262c29186c30f220e745c88383070a119c00a82c90261058630f810d06aa2cb48d6826904be4eda010c61f0c9241bc305824527a209a4104802082af33dc6c940f581ea262a024c54f0d8201240f88b1f158e040e2478ab3020504fe5d58978826305cc3d180a0805712342aa8b2500561bd45ec868d19fa379c1b082c2824f05c409180d3076e0ec440482470591026e4468b29110a2acc04d82bd004503be11f80ef023b098c16741118cbe087c9334103904612b408e900881ef0f5455140859bc6209c22480850b1605cc1cb40f380b204043d580a081df2bf406781ab057213ea076c25f061d03967df93f881bf422c0da40dd8c4a182c304817b25b6394a06dc1df1179033658288c6818741e4134825f209e37c2060c27f065e401c5f040b79556280c0f88422816b0ebc4af832f12e902ae4c58a9512c902962fa818081430ed477683b0808b27fc010804527a101de20e8d2480c70a2c1aa83fb09ce084c6da4041908e2acc413832714d100b62478e648057159c0618c58804327fc18b400180420c1c0008119015601a40108625078200ac09e827f065e1b0c1b8802d1f4a22a43e3830b03fe183c30590270cde16bc1f28278805b02ac0008069005604f4197827f0042189408c823d014200b465d80fd007a0dc4361814b06061eec31e87c7227500b631285fb1b1500ae0108625000204640558069014a00f4015802d093e3294074827d11da03f42fd8c730b5e068c1f28d9709e900b600081190056153c36080a5007a02a40499149153222ac17c4001802e00b405a8021008202ac00080631352266498189db0bf62cc44428b3302062f82031cad70a9e1b045558a1f1f4a38644c98989229241c44c684c515ce4f8a000c02d016a008405586a1110a0004599899926062f842fd8102800302ac02080b5005a099411e80210c5e1b8c196800100c6096c128932c80c708f41388277024e40da000c6a1110a222c441888f16661f1c51f8aab1406287c3968a8d00c607746b6899313122634a1c85df1b462f5c7ef8f01093218fc3978001072d00b601580b500821b24060849f0d42222c441888d147e280c5948cf7019a234c4d489db005a177c0b9821b194a261c13e8261016e01dc1738059192a0c8205bc08f016e037a066c02b0d42220c55581bc818307bc35088831556287c0668131018103363508883155607bc09889da818326a48a489c2817b276c9b18bac816b02ac4b980b512c203d405a8021015618bc02082650dc60cb411e897312c20dc44b689630bbe1a9c43a8883125e2aac44885491cb209c413b84ff11d64aec0ab84c509f102d605580410056258c4b9896d0bbe1a9c4418aab143e2eac8a4895f09723292015c23d005501060108fd3030e010405280a10f3e17b44cc86c10a9e1a844418aab0dde18f40bc85ce814b0084317890701dd0106010862f18a6241c0558973008225841b88aad014317b43178fd3120e099411e86e3211208e4093835110ca192413884eb02fe1742020c02101560bac91986e31b2e14f425e84c105f6010407b80cc8043005c010407b9fe6296a03bc37501762fb2031d34d0d86152472c934d04e20dc45e3402b84ca187c3718165246500860558021047a00ac03b849f047a122c36080630152024c09e8371004e2ddc01e85f503d9018e11e86c109721a8407288831556287c90e8ae31bbe18f488d83ef07f230c479f402b8042127c7ed848b005604644d489c30d42220c50f82130c3e2f5c3c6402b8056008424f8093015601a405481611fb608f42458063231e01ec4558a991bbe2f5c1f7803d11b619bc618407b826208f2031c0fb0d8204cc0748b2514ee295413e80c1115622bc45883f10f6233dc396839921e23b3c3f081f68057008411e86c11fb603ca010c0ab004202940318973023248544cc89d500c222144468b3319ee2f8401586c501b500ae13280bd005646cc4a24063814a008405a80ed094e02ac2678063027a01a4511802701ce019a031c54f027a0dc4034832f0d82386407482a5144622ac45488b10f021ef406e872d00f60284786806281eb2b147d240ed814a02d465d80e58a9e1b045628e18816b32ec05a40bd84ca23ac17b8da9059902d6055802104ca00ac2a480a51afa361405a8069027a03a41978d6d14c222ac03387b119ca23aa05ac0ab004209940158549014a02d44bf8fab132102d60528d8501560084132802b0a9202d44b189890d86047c6b640b5815602940108265005615246be925f11062aac448861f0dc60bf41f040a5804202ac36480a5016a25cc016861f194a04644d481730d42223467b821b1106280c4428b3313aa234c4c3827d212e429c4ed858f04c24f142c386a1110a211c06c8551060a20a40f9861b012e02f407240b5994a02ac05280b50076187c09980ed085e03be91981610dc503b603480e9175622c4396827d11561ec487886c1057e044c65c40d78c7a32e205ac0a50d821a844418aab016a0be205ecce7054d02d62a780a5804202ac132802b04b60b3c1328211037e187c1229234805702d4138827709fe3a7c6d4816c8043) (ReplayFast.packedGroup 6 0x30c4db89d503b21a74447872d111a33dc4458a3f110a2acc42389db0056266402b8297001e021c36c8c51128a0b8c07782b32392270a043c9d511a6187c36493d1085e1cd412e91fc801f27540ec869d111e1cb44ed82970056266402b8295111628fc4428ab311a6187c3648549010e06145ac81ab08c6030406d80af035e003a06dc557016a270a060c61f27a204c40218245066246d2043c2890186076434e888f0e5a276c31e804304d2097c36c8047010e09241da8173128a026e171819b0561021e23382950d3a222c51f88d302b2191c2ab8869138607cc07793c5128901de001802b05760004364807706e24c3c1bc837b1182262c06089610d4203dc442899315662ccc2ec858f01ca021c34686e91c52425c04d40878b1e176435088831556222c51f8885108e107c04382e708120bcc0c78728818300ac1b8898b06e200ac0228993183a223467b88831556222c51f85d9052a0dec1bc83690c3e036c78180c10dd20df45ac81ab02be4f4409882450086193c8da82cf02b6014698c805082bf30744468cf71e064f4c05741318512187c9e88043048a46d415681c28183163c2ec82950c3e107c665863d008602be134825f27be056203bc02b015e01dc09886a1110a220c4478b330f8e2aac396815f0d860e141c18057162e0b5c3cd80c112d6059e14b815882bf1a84447872d11062aac44286c91322258446085d9052e1f840af8e2902fd057e58b8de327521022098c077015e0a54015861f0d921a84441888f15561cb409886c31a4a0e1402b8383162e2c9431e804304d2097c023821502b202d44dd415985921d543508885156607142ec840303ca30049e28e348263223c396888d19ee220c5558295132223042ec8297026238a406d94390dea3c0c31f865f058104c64418aab0de6036e05a934c80ef02bc001802b0002036c350888511062ccc3e38aab01ee25b44c9832f0d8601dc6b640f78056192405582910d3208fc9a6815f07de30c206dc0030056011406d899281bf091412f861f0086070c8da81591719036e3508883155635b495680b5847e3422022c61f0c92312c304826700874f440218044815f000c0158001135e262c05589b10bb21b0c4628c1d110a222c441888f1aa22ccc3e38a3f15561cb42ac85550ab64ea402c89ab060a1e84060896501de24dc61493c5078902ae30f86492192182401382451896099c9e8402b8c3e043405a82452349008e0768271003309a4023400380021b2400188d3136e27544c381d90d422214441888f1566280c396801913b6163c0118d8513320a5c141839d00ae003c1f3832f0d160872007c02b1cca003a02bc17106660ec2007c00f0e6a02e2015c58f084e1c6442e80b915460f7430d40238b1e1a844468cf7110a2ccc559884703b2234c36482ff02c225cc13e80e5241600ac88389ed00461c7c23887350872059c2c2846308ce2aa2015c6c71c52087a011c27d0d42220c5018a2d058e098402b8885108e2ccc9058ab301ca163c4468cf71652222c3fb910713da1c7c238801f0e6a2f8c3b180230fdd0066879802102224c0a001c001003202ac0158d8502621a84447872d01b6000c34586c3132225844c985d9052e02ba001cd7d0d42220c5018aab110a1f1c59980db26a2378c58b816d0c820c14001879b03460304413895f0cd60b12043c58f0bb21a844418aab109227b42388304805702ac00080190d42223467b888516662acc42380db0d92021c344868b0d1a00ac37486eb26c60de41bb8d0312f225fc072920b1f22026e1be81f30e6a1e1c06f402b810e1a34345868901560064350888f0e5a22145998ab301b61b2407b809b005625fc4af85d91cca0a5c072817f8e6a1d22015c61f0d42223c3968883143e280c555802b145a0b1c130817f036715642ad829d00b21d9c3d580a102e606ca04dc6a1111e1cb44418a1f14062aac4428b331566036c4e7898112da399401582c5058e039487881f30e6a1d8c3c3908b013606d45d481b6836b156c0d9ceab15a103de043868d0c3e0434055800100321a84447872d1106280c55580db135e25e44d88a2d052e098407b817f81ae1bd207bc88f0e5a03cc21780b5a46645a2043c0ab000200643508883155622145998ab301b6378c04380b526c60de41bb8d0310920b9c182897f01ca17642c784710812209c0c780f705e502d630f80d70de1021e35088831556378c447872d1406036c4d7897913621f7c4b285d906ee2dfc9d48297109209f45f687e113da1bc416b808703e64f141e440ab80020064350888f0e5a220c5018aab110a1f1c559861f0b72192430581ff022202ac6c280b50d8626445188988816b35f49a88de30d56379c12480b4815725e44b2837704fa262c36180aa8223187c853401982c23614000802102620a54364817f0d161a343618975132223044c986a11f661764441888d111e00645558cf70e5a06cc600829701e61bd4781863f02020442079c5590ab603ca0bfc1610d4222144418aab1c3200040108161026236140b6800326a2068c30f854927520b5c0bf8827091603b49e88269008e08540da88bf08e106d62ad855927520b243d185550d423ecc441888f04e6280c39683b502e600520d1c58f0b7e16ec4bf8cfb1af105fe3498283050e25fc45f83a50bb20f5468f400392ea)) (q (ReplayFast.packedGroup 6 0x40058089091e0464360854f004204f48dc8fa51c2a22a421081fa8047002c01d80030002002c044848f02321b042a78295004204f47d28bff115622a4457804b1abe208c67b84ad09563994804850f18a20f5403e8455084a027c3af88048043000c000800b0112123c08c854f000a0a241aa8fe3101e20cc2568c51011a29ac033400b8006000400589b7091e187c3508885156612ac1e58bdb00060004005802a8033153c24786c1110a220c44683151566208c555866319ee3e44255850f20a615841dd88dc8017001400180010d42220c55581f10032220c555888510461b0414a854f15c63e941b4898b161a03fc6338b73071224da002c003000200142cb800b004203ec08c808901d201a42a78bab0d82123c13e8ca30f022f3445481cf1046143c80483c70106050c1de8767018d008600580050006000401089b7130e25cc24786a1110a2acc59984ab0796394c7878187196e089c06e4021800600043508883155604fc0f88019891e153c3318fa50091002e002800300020a54587800b0232022409980e901fa153c5d586c1091e22ac45488af0f7a208c67b850f18a210848378649236a052c00c400b800a2c3c001861f0002002c4db898712ba123c3508885111622345598afb147e33dc2558d930796394c6298f0f030e276c2eb81b113522a0c0f1840f082a09bc2e580650b09002e00580030d8200149b291b90bae12ea005c00300021a844418aab027e07c4247854f0092198a002c0030c3e0004364800500161b140108119011200ec074854f1f4a123c1a5802311510086010802b936e27542478d23135100160028119011200ec07480691756153c360848f11522f34011c8230226454a002c02111a626dc4ea898712e60184247800503b209f4442809d012a087468f84e106820f7439a81e50cee30ca010c54f0d821a844418aab027e4df42478145062a198a00dc3770d82221444188270b1e02da005c00300020a540058119011204cc074813d0a9e1b042478bab06aa0a2c45488af104633dc2888c5101fe2c3422883a3003304e445587bd1abe22a4247804b095a040c03f840a8017000c0058d85155a2662005c0030c3e00041aa8b2d0516002c4db848f15a2023487e817b065236d409481cb04f5002e00583550006000400c8063158a1b0409f937d028a02f200cc6c10d422b144428d1b10460832005c00300021b2400588d3136e275424781ef0a9a15440ec86a11a3e2b446918063111a223c1ee808d13b633dc39690fd024e061c05c8735052e05ec12c400b8a9e000e00080030056002c00c8027027a000400d802b05220ba43508883143e26649a680f72595006e00180010056002c00d8069023204f400c805280370004001802b0016006c00c8026803735f46c28001133225d43508883140642440d5820513263ecc4a580198bf61eba007c6a1111e1cb42ac855b0cd606ca005c61f07d646e470a824525b64f4431480188007000400180890076003c00d8069001600ac09e832f04fe04641b886c3004200f40ce858f115622a44588d5f0f621df43e3872d01ca43c424991848017000c08c800f005604f41b880010112006c034891700ce00ec2a481750ab2156c11f80cf09f602a4015813d04fe04643618021007a13140dc80ff285e167424884930c82002a010c02b015604f200dc0030076003c022803d0b1e0464015813d06e20aec30f800100360674458872d0042097c371832d1852077403380df023a06744558a99007a1b0c04480fb012604dc2468faf09ba0a1c062402180060464007802b027a0dc40ce88af19ee0a2430f904f27a209a462880470136019a00dc28905d205d2007c0030076000404481190c3e04cc074802100d209f4007802b027a1b0c197819d031622ac45488b103fe1ec43e3872d069e393487885b7220e2a72007c00301d20084034827d026600ec0008089023203ec2a481750ab2156c021823f009e00f42c78023027a1b0c00d832f001e1f243ed88ab06160ebc692824d042e1e5417a4023821a48cc3998022809f1924088813d1a8e009a021c54902ea08fc0764021800604640b0813d0d8600ec010803d0b1e013c07481330002022407d80430de60d2c45588a9115e22c424884930f7a1f1c67b872d1cfa098478183990ef21e740098fa70612080a021c0030232058409e86c30076008401e858f009e0a5407481330002022407d861f0a9205d42ac855b047e03b49e88269008e085400787c90fb620dc455805707061b0c2c782c9060a1d5458f879b03ca0f747fb84930cd6042402f83130f763de44238ab30b4e100c7988be2801f1ef43be866b18dd000e001802b00021b2403b88d3136e27544cc81d901561a744ed88851116211c5598b330fee003c90a8973212e393419782a1012a1c7c39a8e65003e26a2007c077000226dc4ea81d90d3a223467b888b147e000c01589990156276c14a800f06d20dbc1b680c11e06010c0af80af0b0a116c5ac40438c3e4f440438245008618f432791b5030a0b3c0ad81ab00a1010e30f8042818300ac4cc836d06de0a544ea81d90d3a223467b888b147e221442389db0b1e1b242a4808704d2097c023821500ca2d6423184b5059202bc4148809006a05c430d871301a501962338064810f187c02180c10c7a06ac0c2400f8512) (ReplayFast.packedGroup 6 0xcc4f0823512e500ce00080090bb21a7c4418aab111628fc4428aef108e163c01989710106378c0434033801200042ec869f11062aac4458a3f00c2163c20f8a1f110a02bc6f18305006602dc4e08075092e12641d240338012176434f88831556222c51f80610b1e107c6f182c90f460c14414888f0e5a22144238033006a0d0c0b88c970c362df205bc0090bb21a7c4418aab111628fc030858f083e378c1828757111e1cb44428b33108e129c05b8341031e482c8a58c9b0502305411140b78012176434f88831556222c51f80610b1e107c6f1830503e64f1400080091286133c2ec869f11062aac4458a3f00c2163c20f83050eae0b9c501888d110a129c05b8693010207a405c83770de206245f640b9800226147ea806c816f002400081f3108e209c13e828105e62614107819115ce10d41f7874a815f17649d240ab801218544f8409f84da059204dc009013502761678255037101d6004858f104e0a04000800913c223444e08075156a11ea04ac0090bb21a7c4418aab111628fc03088852766163c4238aef0106223c396809502820dec9da824f0141025600485d9010f3c6402040838012185c36682250b4501f600485d90d3e220c555888b147e221403e833f15e901f60048aef10c217642c7841f27661e0c1e6913680c7002434f88831556079c78c81e48037005c00d402194062aac1c08ae10339006e0008021003627844ea89a924be22144238aef166608ec8798001001227844ea90310bca234c4ae818d217644cc0fb82f32665006e00080090042018c000801b004217d403e80e10c9243dc30980870d4101f6000801b0bea00844d3925f1106280c8648a93130a06ac61f4037800200244688997261609fc197811f1a4a35b458b813b1de2020c1d882490f2a1e8c1398033006e43c47ce81f880370004004801b004216e4006807d13a6255404a89f9113a228c3d88b1b0e5a1a7c04e809f05de25fa04fc377032502764c8930f1d99025600080e1011101f6000802101c201f46a480898c26192430586091ea619a40c0407d8002006c013800d047a00840e4895b2612265c34f8885108e2ccc044809d04023aec34883cb054601f404a409d8002009c4cb800d0c2602563249155063609ac0114089800200240e4869f1106223467b92b11556414c3778de30b720cdc16140879c26221203ec08d1be609ac265401ba1e6006a03cc009143e2aac24a855d22da2c4c55a90530585006e010801b01c6000404489d28037008400d800113c2257403e90168037002401080791ae6000403c80210b72003425388d10392256c98482010d3e0bc434786910b22221444181e9108e2ccc64d832d02460254090801b212e26140f281f7051e0c643f5808f07be250c04389c10972053457384051bea0aa204ac00107b2269a03cc02100f2038c044c69f00fb08cc44240798002008446881c926121a7c09088851116223417f88471666208c57d8cf700fa01e40448171168501f60048035087610d42d291af0d1e16447e285150ef201f41cc40798002256c0e48215227e06a403c40898002234439a4021812a25cc4b580891a060274000800912be25ac45e89710d3e221444193b515de2aac9e08b790de22c5c010408992d6022404ec5e512c500862a489f1001218f4006823d14062aac2dc86130c2a07944338645048242546be831b04d60082044c9730b72022204dc54f1b4102564b580950bce43244a34095a19225cc2dc800d1e960bbc044c00100121a7c4418aab1bc6223467b89710a9e35545718af520a60b0c1d38b36810f002450f8aab092a448c8b68ab50aca094c161408380123bca03bc6a1110a01965778234808300240ea400d800200bc000806500020024006801f93a635144b5400d80ee1a844428aef046a0004350888b0fee22145998ab3108e23444d38edf0bca039400f82bd1cca01043488591212e003203bc0010012005c4b888bd12e6258c35092270bca0f6c69188851116220c44683150c2e185457a868f0d26124c2488ab3147e2aac5018cf723a212cc19b81230f0607cc2cf896d060a251c84a90c912bd019607c896480c735144e94061801219049b840538012159c6a881491b4501060048040809f013c34e4051800203a408c8a0b0195013e0038884809717944cd400980020022022c5e90151010e00c869c805b05e457e402b80321a82011c23f059e008615b8271021e12fa005c43f04f1000600b8000800b15341ab400385120b8422640018002000c002800b0042022408c86c10a9e008c01d802d0d82153c7d2802b027900b624788ab1152357c41184ab0a1e0f2c2108be68057187c06b86ee8047123c08c86c100d203ec0158023027a009c7d2827f219222a4188882680471b042a782ff051e00b445488af02ae008a016c2ff091e1b042a781f120a61bcc01187d9106a0cdc2c3858500b60ea42248037005a203c0aa8fe280472acc51080228057123c360854f145e203c40a8ab3155628d441a81f120a60cdc2c38ecf0cc604042c785db031e29a2010c00b000a000c30f80010d4222145598021136e123c25583cb005616bc72985fb02f64c0c5f380dd204e19bc13a81e080472acc24784ab07aa1fe4081402180021a844418aab0006187c360854f0dde18f465c801901e9002e01183eb0006))) (q (q (ReplayFast.packedGroup 6 0x39404d8782802b48445848885108e2db44418a03111628fc57780150052276c4c381db12ba071c2c782830156242c47b8c8d145a07cc2328168805348445848885108e2db44418a031556222c51f8029139e25547b8897e80532bbc4308045130200a4055890b070a0a0c0ad85590c7501165778861008900569088b09110a211c5b688831556222c51f899312ea26644a5899111ee03940ab878306920522009c0d7015e00d404b8083018604c42ec858f0506062434f888511061f1c5558a0315c603dc1c2805f1cfa016414e801505aa1e843bd816100263de4551406d83a601b46d38d3a80ef1a7c4418aab00ee2754895897e80ef1a7c442884716da220c5558149067a0cfc03b89db130e163c14180ab02d603ba03bc07d0a9e00a2036c9931182266404a899080d30a540064065847e329202ac8ab019d014e22f8054809304dc04380af011e014c0d2404595de242c1c28040801b005c0064037871e455a013c993131a26248ff8c4f1661008e4c990111295003e2f085df12990036006850b001d007e4468cf711062aac2a780cf028a05fc07a82c2801f007c0178037003e003c02280270d422214441888d1556287c67b8065024202bc024814f001201a4086802280d3052c09a4023847e1abc04e8022801f007c017800f006f025c03b8972801f007c01b804500ca02bc350888511062aac50f888d19ee053c00482ff009203140e9800d021a0abc007400982ae2acc04381370282046c06e8da526f6033c7c885bd0011003e35088831556053c17f8049017a035c50184cf0046052c06180c704fa0b140078bec80470a3c3578023097e03b41c7832480cb1a844468cf711062aac4428aef156600342cb92270e9e05fc11b80f504524e8c4b68111029e0b243e5875508762f8c25584b302e638d2022c0f912c900de0e986a1110a2bbc02280650032049c01b4065816e3df44c5401f801a007c0608069023200f400d80fd004e04f4062806501d2481c049806901820324054864d07f24964116810d19d901960d881ea803f007c03689db012e25cc4ae834500c901b600f802700da1a844418aab19e23f6c09d406d806a360c4c9894b00cb17840a4405b8c7a0322022c1270179007e006801b8bf64902006c017003600ec006801f023201a42dc85d701822a4c02281ab022e07ac07440518c2601fa00fc03d0bb602a2006c0c500360304096811900d200ec07d800d02ea024c00f8065007a024c0ba80c50232030461180e11ada18f41b48133027a0a3c028903f20ee03f408b889d1aca0b7c54c8cda80a3184c068401f8b1e007c45588a91162320c577872d27d602140ee830506f21904885915c803f163c0ab815501be051402d82e7207e41dc44e8c8300da0ff423d82f30932044a006c0c500360464034801f00a222a40064051807603047be80a4801b006c062801f099e0464034803b001a0144052c13d018201fc309903f01fa17d48648a9301d206ac0f5407f8c92455430490f71ea60292028c155018209fc7be8d2506e235b43dd87d908ce3f34180811500fe0f2200fc01b023200ec00684a7007a007c060812d00d20144032c0651151014624f81190182055c0aa8051207e41dc12b80fd113a228c0c78c830e5a018416487a304e6325c86c817306d204cc033828f23c1014608c80c101f6185c30a805b0a92153c04f810d04e206e41358255211a011c149889d1146410c641872d06d24964030805101e5016e30a86170c2605540ab9439019e016c08083050c7a0794042831d114612043968f1e810b040c9d8823b03e50026004808483130024195418780120b92000c001033d00be000802e80b7002402d409980120262038c00900e106160008e00802b002400a4181801211220bfc009062901ce000807281f3000407c4171801206ea0b6c00910b5059600489f082c300240d0415f80020c7a009c0090025056e004909482b3002420f4157801221220aac0091bc5053e00493a8829b000465a412f800204ba0a5c001174505260048af4828b00248294143801208aa0a0c00125fd04fe00493508277002417c413980122dda09ac001026904de00092b082570004095413180024c42094c0011a65049e00492d682470004985412180024af208fc0090d5504760048fc482370004169411380123752088c0092271043e0048b12821300245794103801240c207fc009159d03de0048b1681eb002419b40ef8012209a076c0011c1503960048de481c3002459240df80122de206ec00916fd036e0048b3881af000446840cf80121bba065c0090de1031e00486f2818b000407040c380022612060c001019502f60008970817300044a140b7800226d2057c00113b1025e00089e0811f00044d3408780022702041c00113a5020600486ca80eb00044ad40358002265a00fc0010012163c03480cb01f604f413f8f7d0676214c454841f00c20e141738059060a1d643d0801f006a1b340a78257113a225c7bc877d0f8a4c8408d8080806b002419d827f0c2e00cc11d88971bde1f1408d824a803f000400480cb00d204f419d80fb003e00cc366814f04ae2274047818f0e8e083a019c6170485007e004833b04fe025c6f7401b8002002400f8017003600cc4b68ac7000201944ec40338002006c00685d90d3e22144238aef16da) (ReplayFast.packedGroup 6 0x2db403b816d029208a400389b7008226ba008c0051612220c0088037006600140008b09110a211c5b6888d19ee220c5558823002605b40a4817d065a02144ea858f0c2a08c201bc23d00ad00467608005002600b40b681490c260cb442a880302f6018a003c48f00260bfc34e81491a3e22141a4834700222acc577882321ea020421d8039053220143bd811d0776014a002c017000a074c03b869f110a211c5598aef16da016424790f9010208a400390f51d3a0444048843b00d61f2a012c23f005a009401b86af013a12fa002c165002e0012019c9bd00f2276a002c69f110a211c5b688831556004c032806d000a26045d589da800b004c036869f111a33dc594888b147e129c0e98001011a27544a286170c2a163c0a48349006607dc3ac880b02e6324c03480d30b1a029c002408d91062aac04a8bab12fd019611e8013000200b4032809f021a01740238325008a09ac0bb4073871e01ca03ec07d19490036016823d0d31000600b80008007000c006408b97b60032042c20d001901fe0fa800c809b0134006407d82a60032034c069014501ce5c6800c80df31040064065a5c20032031c125001900fe01f800c80bb4684006405b9402003202bcd0900190126591800c808b02b4006403585660032016c28b001900ae1a9800c80530aac006402585c2003200ec2ed00190006006802b00260a2c012801d00ea01dc000802d015d000600685e10052000404780870d4e313c8a4402b801a004c1458025003a00ac016c5ed009500ae00680491352004c1458025003a011434f888512ba234c06c89db0056261c15a89c3005a001c00089b6805b003402488d313b626a4009828b004a0074022869f12ba00ac4c382b5138618740a4832d001a08fc062828b021a49b401a8221059e181c0dc402b801a0124009828b004a007402280f10c6200ac00682e300260a2c4db8149065a0acc158808d005a03aa024c00d004a004c145801d0092013e2eb804b8046187402b404980ee0094062869f11062aac02d8bc0805700341f188e4803b0034176801c804b00ac01280750106405c4428883111e2acc396804900d202dc0478a031556025c06c807302aa012c0a580c301c203dc06580d500de0af2025c0971556055405b808f143e036400982bb00ca0504043813702360af40878145020901260068025010600ac03a901711062aac04b80130092052c07080cb010e18f493b8da914b50126006808300ea405c4418aab012e004c14582e3163a05e457e80871a7e0382020c9b103e20102012c02b01b2004c06280e300ee009402e804f0c26018c4db40258056038c06280130d3a22145778025006301440404025801a00ac0188025018a004c1458109065a35dc0bd8323100636d481e8904804b0034071802511c901061a48040805700340158097010601dc17680d90026023c2f2819506d2052c1bb8e0d09de0122015c00d00ee0bb406c8013051600ac4ea89a90bca0524027832d20b226da015c07700fa01fc015804a80ff01dc03e80c501b2004c02e804f0c26018e03f806280fb00341768013051641641968108809f123c027404b809626ba03bc01300bf0034086805e80db00340cb808a80c7369c34e8885108e2db44418aab111628fc57789af13361f7c4d893c1276215c40aa80610f061c4404c405f842645a48d08621069901664db89af012a26c2027cd1f0022013a01ac6090c16091412a84892519009619681488027005c009401f801a0b84073802502b9004e009850b003e00d4041808f0bca1a7c4418aab012e35b409b854f004d015e0628bc311ad007e00f850b002501164ae85eb1351007e00b804501c64cbc02b804501c61a7c00985b9003d015e009804501c61a7c4428aef016603140448080808b43cc0094043801a08f40218df3015a09ac4164043804e19243048ff302a1009e05a800c8047058c0064013802e004a00ed2870019004e0068023003a025c01a80af0026009c00688a700ea40440d688828047003400e80350026009c04b80af0036008a013cb0f0255008e03a901111062aac6b68015026d00769c38043002600740068b0f001e34ea00ec00d003a25d44608d85008a004c58780231296003c4c488831f660eb43ee8aab0d221a4c14281430c8207c41fb401d808600340098b0f003a3c9c02288c11316008c4a5848f110a220c58d85e1029205945598aab068e0d242b081f1029e018c14e83bf08761dec1468106803b0034009804503061a7c441888d15562ca42b081f1029e34ec006829d0ece2c3c15d80271296262426781a71266007447c4045a70e010c02285e100b23c9c4a540458026031402b80150d3e22144418aef15560204022813e80b30034587801280af1a84442888315de2aac0408129008b184c31e80b080873c9c4c94029816e010c04b4015847e32ea007c00f134617ac4ab4013802600540578035012e020c2ec869f11062aac09b8d6c802701a40098015015e00d404b8083016e176434e8883111e2aac3968383070a055c091805702cd00560369211161222144238aef16da40d4976932f0b1e221457780810c2a185c4468cf711062aac4458a3f165e056404087110e61004e2678ec1002601b45849211110a222c4418b1b108e28fc5558b6d002a01dc4c989751332252c4c8856111ee)) (q (ReplayFast.packedGroup 5 0x5d40288b82800f00040018005027a0cd400388a915de485c02140078002046409e8371000a0384049801f1a8e18f409f4005802e00040178001000a003c01e80070126000408c855d0152002c8a4863d15320152003c001007a004c002801b01fa02a42f1800f0232481c074800b0a9e23b431e8691000d003e007800d0027000408c813d002634944548aef15fe000a009c0050c7a002e06280c8800b00040058013007a000401d80010232000400180050126157424a807101fe026400a83790c8250e426a8139115e0d1c0b78fd8802b000c24a80ff0aba01c400a9247103a20d44549149201606048b140158006001430b873103ca061c4194013806e003e000802e80170004017849f00ad0026026807e800f32140674005800203ea001c0c10003005c0018005009e0002002c00301c60002001d0f30002003c00d8da70003005c0028001002a00240018019025d000e004800700060012003c0050012008c0038009800a002c009801b0011002e03b8015000a006c03a80af012e000405c80d70016021c0af86a70aba17bc44140238002004c01685ed0036241c011810b00ba011c02280348007000c2f68219253a3c3a00ac005002a00962f6801b009500660098001005a342c0058199021600fa005c0010026481c005862700ba00fc03782d11b75005601280150002006434f8885156603342538aef128a307c00089450d3e223c3968885156600142cb92ab02e6059421d81710f95009600a80190d3e221455980cd11062aac577811100ee43e464580330ac207c474e8229029e0b2421d81e480330014009801b0c3a002c0044015802a001434f88831556004c02f803300020314064863d178225144e18bd313510056002861d00361a7c4468b291106280c555888b147e00040098f6b003226c44db8937129e053c00589792702075c06f9091075a390c34882850176050c1fb899a801700540a3808b0016469200cc0050036004c9038009817e01ba002c0170026001401480b700021a84447872d11062aac04b814d003205540868009015e00941b4804900ba00ac1228ac0804b032c5c7811e8013001404b8029016e000405c86a1111a33dc4418aab029a036c0aa8019111e1cb450f888b147e221455988470106035c009806100120b2418287a3004a01d42388cef1cca07941118830804b074c012814b014100a601b8005002e025c000869f111a33dc2a78184800b005c0024007802600b46858001042607341ad82db03a200a40f04005800a1a7c4428aef000d00460168d0b00f630c2003c013018a00c2002c0170022001458488851116220c4238a3f1556) (ReplayFast.packedGroup 3 0x802f002e001401280170002000c0038067001205cc0628119000a01440068dc50a9e3dea004c001000604f408c800700ce001400480c50112469a004c003000204f40038067001203a438b8c7b004e024a004d0c90009001e00b80030002046400280c5000e00dc2a7800901d201446384009800e001403986550021001e0008003023204f437380030002001c00480e9023204f41b88335018a001411e8089213a2e0c44b817509fe0082004c001000604f406280070232036400282bb022a022473740078006000400e8119000a0314003802d00fa016c0048133065a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2454613 : (runProg 6 (evenMask 217) (s2454613,get4 s2454613 0) p2454613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z447 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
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
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z967 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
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
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h46 h48 h58 h59 h64 h81 h100 h117 h120 h122 h123 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u53 := (R u117 Z2700 117)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u117 (R u81 Z2532 81) 117) 121)
  have good : Claims4 f s2454613 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1006,Z1768,(R Z2697 u100 100)⟩,⟨⟨(R u1 Z377 1),Z3854,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u57 Z1226 57),Z2011,(R u120 Z2908 120)⟩,⟨⟨Z590,Z3985,Z590,Z590⟩,Z1431,Z2259,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R u81 (R u65 Z832 65) 81),Z4071,(R u81 (R u65 Z832 65) 81),(R u81 (R u65 Z832 65) 81)⟩,Z1547,(R Z2433 u112 112),Z3491⟩⟩,⟨⟨⟨Z163,Z3721,Z163,Z163⟩,(R u6 Z1071 6),Z1852,(R u120 (R u117 Z2782 117) 120)⟩,⟨⟨Z443,Z3878,Z443,Z443⟩,(R (R Z1292 u28 28) u58 58),(R u121 Z2096 121),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z647 6),Z4009,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1468,Z2311,Z3327⟩,⟨⟨Z882,(R Z4106 u100 100),Z882,Z882⟩,(R Z1584 u96 96),(R Z2562 u58 58),Z3524⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3767,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1110,(R u70 Z1940 70),Z2824⟩,⟨⟨Z490,Z3911,Z490,Z490⟩,Z1339,Z2161,(R u57 Z3117 57)⟩,⟨⟨(R u7 Z695 7),Z4029,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1492 32),(R Z2377 u112 112),Z3378⟩,⟨⟨(R u81 Z928 81),Z4130,(R u81 Z928 81),(R u81 Z928 81)⟩,(R u1 Z1653 1),Z2610,Z3578⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3813,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u71 Z1152 71),(R u7 Z1974 7),(R u117 Z2846 117)⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3951,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,Z1403,(R (R Z2195 u44 44) u59 59),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u71 Z732 71),Z4049,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1529 u96 96),Z2396,Z3422⟩,⟨⟨(R Z972 u28 28),Z4167,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1716,Z2656,Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3689,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,(R u117 (R u81 Z1037 81) 117),(R (R (R Z1795 u67 67) u97 97) u100 100),(R (R u117 (R Z2747 u113 113) 117) u125 125)⟩,⟨⟨(R u1 Z385 1),Z3861,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u121 Z1246 121),(R (R Z2059 u100 100) u112 112),(R u57 Z2923 57)⟩,⟨⟨(R Z602 u5 5),(R Z3991 u100 100),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1449,(R (R Z2274 u100 100) u112 112),(R u120 Z3292 120)⟩,⟨⟨Z856,(R Z4078 u100 100),Z856,Z856⟩,Z1553,(R (R u48 (R Z2459 u46 46) 48) u64 64),Z3501⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3735,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1077 6),(R u117 Z1886 117),(R u117 Z2786 117)⟩,⟨⟨Z460,Z3882,Z460,Z460⟩,Z1298,Z2126,Z3095⟩,⟨⟨(R u70 Z668 70),Z4013,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1479 u125 125),(R Z2325 u125 125),Z3335⟩,⟨⟨(R Z897 u66 66),(R Z4112 u100 100),(R Z897 u66 66),(R Z897 u66 66)⟩,(R u32 Z1595 32),(R Z2567 u58 58),Z3548⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3778,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u7 Z1120 7),(R u70 Z1947 70),(R u120 (R u117 Z2833 117) 120)⟩,⟨⟨Z500,Z3921,Z500,Z500⟩,(R (R Z1346 u28 28) u59 59),(R Z2167 u122 122),Z3158⟩,⟨⟨(R u7 Z703 7),Z4033,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u32 Z1497 32),Z2382,Z3385⟩,⟨⟨(R u81 Z935 81),Z4137,(R u81 Z935 81),(R u81 Z935 81)⟩,Z1661,(R Z2618 u59 59),Z3593⟩⟩,⟨⟨⟨Z315,Z3820,Z315,Z315⟩,Z1158,Z1979,(R u120 Z2886 120)⟩,⟨⟨Z557,Z3961,Z557,Z557⟩,Z1410,Z2200,Z3226⟩,⟨⟨(R u48 Z746 48),Z4054,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1534,Z2408,Z3432⟩,⟨(R Z977 u28 28),(R (R (R Z1742 u66 66) u97 97) u100 100),Z2663,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3708,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u117 Z1045 117),Z1805,(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,⟨⟨Z425,Z3866,Z425,Z425⟩,(R u121 (R u81 Z1257 81) 121),(R u57 Z2072 57),(R u57 Z2927 57)⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3995,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,Z1453,(R Z2299 u46 46),Z3317⟩,⟨⟨(R Z866 u17 17),Z4083,(R Z866 u17 17),(R Z866 u17 17)⟩,Z1573,(R u57 Z2496 57),Z3510⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3756,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u70 Z1093 70),(R u6 Z1909 6),(R u120 Z2791 120)⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z3886,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,(R Z1317 u122 122),(R (R Z2142 u46 46) u58 58),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u70 Z676 70),Z4017,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1483 32),Z2360,Z3351⟩,⟨⟨Z907,Z4117,Z907,Z907⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R (R Z2589 u113 113) u122 122),Z3566⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3784,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u7 Z1129 7),Z1952,(R u120 Z2837 120)⟩,⟨⟨Z519,Z3935,Z519,Z519⟩,Z1353,Z2181,(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R u71 Z717 71),Z4038,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1512,(R u48 Z2386 48),Z3405⟩,⟨⟨(R Z949 u67 67),Z4150,(R Z949 u67 67),(R Z949 u67 67)⟩,Z1698,(R Z2643 u113 113),Z3609⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3825,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u32 Z1174 32),(R u71 Z1994 71),(R u120 Z2892 120)⟩,⟨⟨Z572,Z3975,Z572,Z572⟩,Z1417,Z2214,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4061,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R u32 Z1538 32),Z2422,Z3437⟩,⟨Z992,Z1748,Z2677,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3715,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1063 6),(R Z1821 u44 44),(R (R Z2776 u53 53) u56 56)⟩,⟨⟨Z434,Z3874,Z434,Z434⟩,Z1275,(R u57 Z2080 57),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u6 Z635 6),Z4001,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1457,Z2303,Z3321⟩,⟨⟨(R u81 Z875 81),Z4089,(R u81 Z875 81),(R u81 Z875 81)⟩,Z1579,Z2545,Z3517⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3761,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1100 70),(R u6 Z1921 6),Z2796⟩,⟨⟨Z478,Z3903,Z478,Z478⟩,(R Z1321 u122 122),Z2148,(R Z3104 u122 122)⟩,⟨⟨Z686,Z4022,Z686,Z686⟩,Z1487,Z2365,Z3372⟩,⟨⟨Z923,Z4123,Z923,Z923⟩,(R u1 Z1644 1),Z2594,Z3572⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3791,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1144 71),(R u7 Z1967 7),(R u120 Z2841 120)⟩,⟨⟨Z527,Z3943,Z527,Z527⟩,(R Z1371 u123 123),(R (R Z2191 u44 44) u59 59),Z3200⟩,⟨⟨(R u71 Z726 71),Z4045,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1517,(R u48 Z2390 48),Z3415⟩,⟨⟨Z957,Z4156,Z957,Z957⟩,Z1705,Z2649,Z3615⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3837,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1210 u96 96),(R u71 Z2002 71),(R u120 Z2902 120)⟩,⟨⟨Z577,Z3981,Z577,Z577⟩,(R Z1424 u96 96),(R Z2221 u123 123),Z3247⟩,⟨⟨(R u81 (R u65 Z821 65) 81),Z4066,(R u81 (R u65 Z821 65) 81),(R u81 (R u65 Z821 65) 81)⟩,(R u32 Z1543 32),(R Z2429 u112 112),Z3445⟩,⟨Z1001,Z1754,(R u120 Z2684 120),Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3666,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R (R Z1027 u5 5) u17 17) u53 53),Z1769,(R u117 Z2729 117)⟩,⟨⟨(R u1 Z379 1),Z3858,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u57 Z1229 57),(R u48 Z2016 48),(R u120 Z2909 120)⟩,⟨⟨Z596,Z3986,Z596,Z596⟩,Z1434,Z2265,(R Z3262 u123 123)⟩,⟨⟨(R u81 (R u65 Z835 65) 81),Z4074,(R u81 (R u65 Z835 65) 81),(R u81 (R u65 Z835 65) 81)⟩,Z1549,(R u48 Z2444 48),Z3495⟩⟩,⟨⟨⟨Z164,Z3722,Z164,Z164⟩,(R u6 Z1073 6),Z1857,(R u120 (R u117 Z2783 117) 120)⟩,⟨⟨Z446,Z3879,Z446,Z446⟩,(R (R Z1293 u28 28) u58 58),(R u121 Z2102 121),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u6 Z650 6),Z4010,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1476 u125 125),Z2317,Z3328⟩,⟨⟨Z884,(R Z4107 u100 100),Z884,Z884⟩,(R Z1585 u96 96),(R Z2563 u58 58),Z3545⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3773,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u7 Z1113 7),(R u70 Z1941 70),(R (R Z2828 u53 53) u56 56)⟩,⟨⟨Z493,(R Z3915 u100 100),Z493,Z493⟩,(R Z1343 u28 28),(R Z2164 u122 122),(R u57 Z3118 57)⟩,⟨⟨(R u7 Z697 7),Z4030,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1493 32),(R Z2378 u112 112),Z3380⟩,⟨⟨Z929,Z4131,Z929,Z929⟩,(R u1 Z1655 1),Z2613,Z3579⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3816,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u71 Z1153 71),(R u7 Z1976 7),(R u117 Z2847 117)⟩,⟨⟨(R (R Z552 u28 28) u44 44),(R Z3955 u100 100),(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,Z1404,(R Z2196 u59 59),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z735,(R Z4051 u100 100),Z735,Z735⟩,(R Z1530 u96 96),Z2398,Z3424⟩,⟨(R Z973 u28 28),Z1718,Z2657,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3690,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u117 Z1039 117),(R (R (R Z1796 u67 67) u97 97) u100 100),(R (R u117 (R Z2748 u113 113) 117) u125 125)⟩,⟨⟨Z391,Z3862,Z391,Z391⟩,(R u121 Z1249 121),Z2064,(R u57 Z2924 57)⟩,⟨⟨Z610,(R Z3992 u100 100),Z610,Z610⟩,Z1450,(R (R Z2275 u100 100) u112 112),(R u120 Z3295 120)⟩,⟨⟨Z858,Z4079,Z858,Z858⟩,Z1560,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3505⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3737,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1086 70),(R u117 Z1892 117),(R u117 Z2787 117)⟩,⟨⟨Z463,Z3883,Z463,Z463⟩,Z1306,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3096⟩,⟨⟨(R u70 Z670 70),Z4014,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1480 u125 125),(R Z2326 u125 125),Z3337⟩,⟨⟨Z898,Z4113,Z898,Z898⟩,(R u32 Z1601 32),Z2579,Z3550⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3780,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u7 Z1124 7),(R u70 Z1949 70),(R u120 (R u117 Z2834 117) 120)⟩,⟨⟨Z506,Z3925,Z506,Z506⟩,(R (R Z1347 u28 28) u59 59),(R Z2168 u122 122),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R u7 Z704 7),Z4034,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1499,(R u48 Z2383 48),Z3386⟩,⟨⟨(R u81 Z937 81),Z4138,(R u81 Z937 81),(R u81 Z937 81)⟩,Z1693,(R Z2619 u59 59),Z3596⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3821,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1163,(R u71 Z1988 71),(R u120 Z2887 120)⟩,⟨⟨Z563,Z3965,Z563,Z563⟩,Z1411,Z2201,Z3227⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4056,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1535 32),Z2419,Z3433⟩,⟨Z981,(R (R (R Z1743 u66 66) u97 97) u100 100),Z2667,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3710,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u117 (R u81 Z1048 81) 117),Z1806,Z2753⟩,⟨⟨Z428,Z3868,Z428,Z428⟩,(R u121 (R u81 Z1260 81) 121),(R u57 Z2074 57),(R u57 Z2928 57)⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3996,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1454,(R Z2300 u46 46),Z3318⟩,⟨⟨(R Z868 u17 17),Z4084,(R Z868 u17 17),(R Z868 u17 17)⟩,Z1575,(R u57 Z2502 57),Z3512⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3758,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1095 70),(R u6 Z1912 6),(R u120 Z2792 120)⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z3895,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,(R Z1318 u122 122),(R (R (R Z2143 u44 44) u46 46) u58 58),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u70 Z677 70),Z4018,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1484 32),Z2361,Z3352⟩,⟨⟨Z916,Z4120,Z916,Z916⟩,(R (R u32 Z1611 32) u64 64),(R (R Z2591 u113 113) u122 122),Z3568⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3786,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1130 7),Z1958,(R u120 Z2838 120)⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z3937,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,Z1354,Z2183,(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u71 Z720 71),Z4039,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1513,(R u48 Z2387 48),Z3408⟩,⟨⟨Z951,Z4151,Z951,Z951⟩,Z1699,(R (R Z2644 u113 113) u123 123),Z3610⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3830,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1186 u56 56),(R u71 Z1997 71),(R u120 Z2896 120)⟩,⟨⟨Z574,Z3977,Z574,Z574⟩,Z1421,(R Z2217 u123 123),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4062,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,(R u32 Z1539 32),Z2424,Z3439⟩,⟨Z997,Z1749,(R u120 Z2678 120),Z3653⟩⟩⟩,⟨⟨⟨⟨Z141,Z3716,Z141,Z141⟩,(R u6 Z1065 6),(R Z1823 u44 44),(R (R Z2777 u53 53) u56 56)⟩,⟨⟨Z437,Z3875,Z437,Z437⟩,Z1277,(R u57 Z2081 57),Z3052⟩,⟨⟨(R u6 Z638 6),Z4002,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1459,Z2304,Z3323⟩,⟨⟨(R u81 Z876 81),(R Z4102 u100 100),(R u81 Z876 81),(R u81 Z876 81)⟩,(R Z1581 u96 96),Z2547,Z3519⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3762,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u70 Z1102 70),(R u6 Z1924 6),Z2797⟩,⟨⟨Z480,Z3905,Z480,Z480⟩,Z1322,Z2150,(R u57 Z3106 57)⟩,⟨⟨(R u7 Z688 7),Z4023,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1488,Z2372,Z3373⟩,⟨⟨(R Z924 u17 17),Z4125,(R Z924 u17 17),(R Z924 u17 17)⟩,(R u1 Z1647 1),Z2595,Z3574⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3792,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u71 Z1146 71),(R u7 Z1968 7),(R u117 Z2843 117)⟩,⟨⟨Z528,Z3945,Z528,Z528⟩,(R Z1372 u123 123),(R Z2192 u44 44),Z3204⟩,⟨⟨(R u71 Z727 71),Z4046,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1525,(R u48 Z2392 48),Z3417⟩,⟨⟨Z963,Z4157,Z963,Z963⟩,Z1707,Z2650,Z3616⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3839,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1216,(R u71 Z2003 71),(R u120 Z2903 120)⟩,⟨⟨Z578,Z3982,Z578,Z578⟩,(R Z1426 u96 96),(R Z2222 u123 123),Z3257⟩,⟨⟨(R u81 (R u65 Z824 65) 81),Z4067,(R u81 (R u65 Z824 65) 81),(R u81 (R u65 Z824 65) 81)⟩,(R u32 Z1544 32),(R Z2430 u112 112),Z3446⟩,⟨Z1002,Z1757,(R u120 Z2686 120),Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3670,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u117 Z1034 117),Z1789,(R u117 Z2736 117)⟩,⟨⟨(R u1 Z382 1),Z3859,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u57 Z1232 57),(R u48 Z2022 48),(R u120 Z2910 120)⟩,⟨⟨Z599,Z3987,Z599,Z599⟩,Z1438,(R (R Z2270 u100 100) u112 112),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R (R u81 Z840 81) u113 113),Z4075,(R (R u81 Z840 81) u113 113),(R (R u81 Z840 81) u113 113)⟩,Z1550,(R (R u48 (R (R Z2456 u44 44) u46 46) 48) u64 64),Z3498⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z3724,(R (R (R Z189 u66 66) u67 67) u100 100),(R (R (R Z189 u66 66) u67 67) u100 100)⟩,(R u6 Z1074 6),(R (R Z1875 u5 5) u53 53),(R u117 Z2784 117)⟩,⟨⟨Z447,Z3880,Z447,Z447⟩,(R Z1294 u58 58),(R (R Z2112 u73 73) u97 97),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨(R u70 Z664 70),Z4011,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1477 u125 125),Z2320,Z3331⟩,⟨⟨Z886,(R Z4110 u100 100),Z886,Z886⟩,(R u32 Z1589 32),(R Z2565 u58 58),Z3546⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3775,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1116 7),(R u70 Z1944 70),(R (R Z2829 u53 53) u56 56)⟩,⟨⟨Z495,Z3917,Z495,Z495⟩,(R (R Z1344 u28 28) u59 59),Z2165,(R u57 Z3124 57)⟩,⟨⟨(R u7 Z700 7),Z4031,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1494 32),(R Z2379 u112 112),Z3382⟩,⟨⟨Z931,Z4133,Z931,Z931⟩,(R u1 Z1656 1),(R Z2615 u59 59),Z3589⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3817,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1155 71),(R u7 Z1977 7),Z2849⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3957,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,Z1405,Z2197,Z3211⟩,⟨⟨Z739,Z4052,Z739,Z739⟩,(R Z1531 u96 96),Z2399,Z3425⟩,⟨(R Z975 u28 28),Z1736,Z2661,Z3623⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3696,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u81 Z1041 81),Z1800,(R (R u117 Z2750 117) u125 125)⟩,⟨⟨Z421,Z3863,Z421,Z421⟩,(R u121 (R u81 Z1251 81) 121),(R u57 Z2067 57),(R u57 Z2925 57)⟩,⟨⟨Z616,Z3993,Z616,Z616⟩,Z1451,Z2276,(R u120 Z3301 120)⟩,⟨⟨Z860,Z4080,Z860,Z860⟩,Z1571,(R (R u48 (R (R Z2461 u44 44) u46 46) 48) u64 64),Z3508⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3739,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1089 70),(R (R Z1900 u69 69) u97 97),(R u117 Z2788 117)⟩,⟨⟨Z466,Z3884,Z466,Z466⟩,Z1307,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3097⟩,⟨⟨(R u70 Z673 70),Z4015,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1481,(R Z2327 u125 125),Z3339⟩,⟨⟨Z903,Z4114,Z903,Z903⟩,(R u32 (R Z1608 u28 28) 32),Z2583,Z3563⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3782,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u7 Z1126 7),(R u70 Z1950 70),(R u120 (R u117 Z2835 117) 120)⟩,⟨⟨Z507,Z3927,Z507,Z507⟩,(R Z1348 u59 59),(R Z2169 u122 122),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u7 Z706 7),(R Z4036 u100 100),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1500,(R u48 Z2384 48),Z3388⟩,⟨⟨(R u81 Z939 81),Z4139,(R u81 Z939 81),(R u81 Z939 81)⟩,Z1695,(R (R Z2641 u113 113) u123 123),Z3598⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3823,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u32 Z1165 32),(R u71 Z1991 71),(R u120 Z2889 120)⟩,⟨⟨Z568,Z3967,Z568,Z568⟩,Z1415,Z2203,Z3231⟩,⟨⟨(R u32 Z751 32),Z4057,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1536 32),Z2420,Z3434⟩,⟨Z987,(R (R Z1744 u66 66) u97 97),(R u120 Z2674 120),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3712,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1057,Z1812,Z2770⟩,⟨⟨Z431,Z3871,Z431,Z431⟩,Z1269,(R u57 Z2076 57),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R (R Z631 u69 69) u73 73),Z3997,(R (R Z631 u69 69) u73 73),(R (R Z631 u69 69) u73 73)⟩,Z1455,(R Z2301 u46 46),Z3319⟩,⟨⟨(R u81 Z872 81),Z4087,(R u81 Z872 81),(R u81 Z872 81)⟩,Z1576,(R (R Z2511 u17 17) u53 53),Z3514⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3759,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1097 70),(R u6 Z1915 6),(R u120 Z2793 120)⟩,⟨⟨Z474,Z3899,Z474,Z474⟩,(R Z1319 u122 122),Z2145,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u70 Z679 70),(R Z4020 u100 100),(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1485 32),Z2362,Z3353⟩,⟨⟨(R Z919 u17 17),Z4121,(R Z919 u17 17),(R Z919 u17 17)⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R (R Z2592 u113 113) u122 122),Z3569⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3787,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1139 71),(R u7 Z1962 7),(R u120 Z2839 120)⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z3939,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,Z1356,Z2185,Z3198⟩,⟨⟨(R u71 Z721 71),Z4041,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1514,(R u48 Z2388 48),Z3412⟩,⟨⟨Z952,Z4152,Z952,Z952⟩,Z1701,(R (R Z2646 u113 113) u123 123),Z3613⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3833,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u120 Z1196 120),(R u71 Z1999 71),(R u120 Z2897 120)⟩,⟨⟨Z575,Z3979,Z575,Z575⟩,(R Z1422 u96 96),(R Z2219 u123 123),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4063,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u32 Z1540 32),Z2425,Z3441⟩,⟨Z998,Z1751,(R u120 Z2680 120),Z3654⟩⟩⟩,⟨⟨⟨⟨Z161,Z3718,Z161,Z161⟩,(R u6 Z1067 6),(R Z1824 u44 44),(R u120 (R u117 Z2780 117) 120)⟩,⟨⟨Z440,Z3876,Z440,Z440⟩,Z1286,(R u57 Z2083 57),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z641 6),Z4003,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1460,Z2306,Z3324⟩,⟨⟨(R u81 Z878 81),(R Z4103 u100 100),(R u81 Z878 81),(R u81 Z878 81)⟩,(R Z1582 u96 96),Z2551,Z3521⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3763,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u70 Z1103 70),(R u70 Z1935 70),Z2806⟩,⟨⟨Z481,Z3907,Z481,Z481⟩,Z1334,Z2154,(R u57 Z3111 57)⟩,⟨⟨(R u7 Z691 7),Z4025,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1490,Z2374,Z3375⟩,⟨⟨(R u81 Z925 81),Z4126,(R u81 Z925 81),(R u81 Z925 81)⟩,(R u1 Z1649 1),Z2606,Z3575⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3810,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u71 Z1148 71),(R u7 Z1971 7),(R u117 Z2844 117)⟩,⟨⟨Z529,Z3947,Z529,Z529⟩,(R Z1373 u123 123),(R (R Z2193 u44 44) u59 59),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R u71 Z729 71),Z4047,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1526,Z2394,Z3418⟩,⟨⟨Z964,Z4165,Z964,Z964⟩,Z1710,Z2651,Z3617⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3840,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u57 Z1220 57),(R u71 Z2004 71),(R u120 Z2906 120)⟩,⟨⟨Z579,Z3983,Z579,Z579⟩,(R Z1427 u96 96),Z2252,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u81 (R u65 Z826 65) 81),Z4068,(R u81 (R u65 Z826 65) 81),(R u81 (R u65 Z826 65) 81)⟩,Z1545,(R Z2431 u112 112),Z3462⟩,⟨Z1003,Z1760,Z2688,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3683,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u81 Z1035 81),(R (R (R Z1794 u67 67) u97 97) u100 100),(R u117 Z2742 117)⟩,⟨⟨(R u1 Z383 1),Z3860,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u57 Z1235 57),(R Z2034 u56 56),(R u120 Z2911 120)⟩,⟨⟨(R Z601 u5 5),Z3988,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1440,(R (R Z2271 u100 100) u112 112),Z3291⟩,⟨⟨Z845,Z4076,Z845,Z845⟩,Z1552,(R (R u48 (R (R Z2458 u44 44) u46 46) 48) u64 64),Z3500⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z3733,(R (R (R Z190 u66 66) u67 67) u100 100),(R (R (R Z190 u66 66) u67 67) u100 100)⟩,(R u6 Z1076 6),(R (R Z1876 u5 5) u53 53),(R u117 Z2785 117)⟩,⟨⟨Z459,Z3881,Z459,Z459⟩,(R (R Z1295 u28 28) u58 58),Z2117,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u70 Z667 70),Z4012,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1478 u125 125),(R Z2323 u125 125),Z3333⟩,⟨⟨Z889,(R Z4111 u100 100),Z889,Z889⟩,(R u32 Z1590 32),(R Z2566 u58 58),Z3547⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3776,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,(R u7 Z1118 7),(R u70 Z1946 70),(R (R Z2830 u53 53) u56 56)⟩,⟨⟨Z496,Z3919,Z496,Z496⟩,(R (R Z1345 u28 28) u59 59),(R Z2166 u122 122),(R Z3129 u53 53)⟩,⟨⟨(R u7 Z701 7),Z4032,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1496 32),(R Z2381 u112 112),Z3384⟩,⟨⟨Z933,Z4134,Z933,Z933⟩,(R u1 Z1659 1),(R Z2616 u59 59),Z3591⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3818,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,(R u71 Z1156 71),(R u7 Z1978 7),Z2850⟩,⟨⟨Z556,Z3959,Z556,Z556⟩,Z1409,Z2198,Z3225⟩,⟨⟨(R u32 Z745 32),Z4053,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1533 u96 96),Z2401,Z3427⟩,⟨(R Z976 u28 28),(R (R (R Z1741 u66 66) u97 97) u100 100),Z2662,Z3629⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3707,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u117 (R u81 Z1043 81) 117),Z1803,(R (R u117 (R Z2751 u113 113) 117) u125 125)⟩,⟨⟨Z424,Z3864,Z424,Z424⟩,(R u121 Z1255 121),(R u57 Z2070 57),(R u57 Z2926 57)⟩,⟨⟨Z622,Z3994,Z622,Z622⟩,Z1452,(R Z2297 u46 46),(R (R Z3313 u96 96) u112 112)⟩,⟨⟨Z863,Z4081,Z863,Z863⟩,Z1572,(R u57 Z2490 57),Z3509⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3754,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u70 Z1091 70),Z1905,(R u120 Z2790 120)⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z3885,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,Z1312,(R (R Z2141 u44 44) u58 58),Z3098⟩,⟨⟨(R u70 Z674 70),Z4016,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u32 Z1482 32),(R Z2328 u125 125),Z3341⟩,⟨⟨Z905,Z4116,Z905,Z905⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),(R (R Z2588 u113 113) u122 122),Z3564⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3783,(R u7 Z293 7),(R u7 Z293 7)⟩,(R u7 Z1127 7),(R u70 Z1951 70),(R u120 (R u117 Z2836 117) 120)⟩,⟨⟨Z510,Z3933,Z510,Z510⟩,Z1351,Z2170,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z709,Z4037,Z709,Z709⟩,Z1506,(R u48 Z2385 48),Z3390⟩,⟨⟨Z942,Z4147,Z942,Z942⟩,Z1696,(R (R Z2642 u113 113) u123 123),Z3602⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3824,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u32 Z1168 32),(R u71 Z1993 71),(R u120 Z2890 120)⟩,⟨⟨Z569,Z3973,Z569,Z569⟩,Z1416,Z2209,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u48 Z752 48),Z4060,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u32 Z1537 32),Z2421,Z3436⟩,⟨Z988,Z1746,Z2675,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3713,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1060 6),(R Z1820 u44 44),Z2771⟩,⟨⟨Z433,Z3873,Z433,Z433⟩,Z1274,(R u57 Z2078 57),(R u121 Z2944 121)⟩,⟨⟨Z633,Z3998,Z633,Z633⟩,Z1456,Z2302,Z3320⟩,⟨⟨(R u81 Z873 81),Z4088,(R u81 Z873 81),(R u81 Z873 81)⟩,Z1578,Z2541,Z3515⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3760,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1099 70),(R u6 Z1918 6),(R u120 Z2794 120)⟩,⟨⟨Z477,Z3900,Z477,Z477⟩,(R Z1320 u122 122),Z2147,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z682,Z4021,Z682,Z682⟩,Z1486,Z2363,Z3359⟩,⟨⟨(R Z921 u17 17),Z4122,(R Z921 u17 17),(R Z921 u17 17)⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R Z2593 u122 122),Z3570⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3789,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1142 71),(R u7 Z1965 7),(R u120 Z2840 120)⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z3940,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,(R Z1370 u123 123),Z2188,Z3199⟩,⟨⟨(R u71 Z723 71),Z4042,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1516,(R u48 Z2389 48),Z3413⟩,⟨⟨Z954,Z4155,Z954,Z954⟩,Z1704,Z2647,Z3614⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3835,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u120 Z1202 120),(R u71 Z2000 71),(R u120 Z2900 120)⟩,⟨⟨Z576,Z3980,Z576,Z576⟩,(R Z1423 u96 96),(R Z2220 u123 123),Z3245⟩,⟨⟨(R (R Z790 u96 96) u112 112),(R Z4065 u100 100),(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u32 Z1541 32),Z2427,Z3443⟩,⟨Z1000,Z1752,Z2682,Z3656⟩⟩⟩,⟨⟨⟨⟨Z162,Z3719,Z162,Z162⟩,(R u6 Z1069 6),(R Z1825 u44 44),(R u120 (R u117 Z2781 117) 120)⟩,⟨⟨Z442,Z3877,Z442,Z442⟩,(R (R Z1291 u28 28) u58 58),(R u121 Z2093 121),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨⟨(R u6 Z644 6),Z4004,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1465,Z2307,Z3325⟩,⟨⟨(R u81 Z880 81),(R Z4104 u100 100),(R u81 Z880 81),(R u81 Z880 81)⟩,(R Z1583 u96 96),Z2554,Z3522⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3764,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1105,(R u70 Z1938 70),Z2823⟩,⟨⟨Z484,Z3909,Z484,Z484⟩,Z1336,Z2156,(R u57 Z3112 57)⟩,⟨⟨(R u7 Z694 7),Z4026,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1491,(R Z2376 u112 112),Z3376⟩,⟨⟨(R u81 Z926 81),Z4129,(R u81 Z926 81),(R u81 Z926 81)⟩,(R u1 Z1650 1),Z2607,Z3577⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3811,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u71 Z1150 71),(R u7 Z1973 7),(R u117 Z2845 117)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3949,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R Z1374 u123 123),(R (R Z2194 u44 44) u59 59),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R u71 Z730 71),Z4048,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1528 u96 96),Z2395,Z3420⟩,⟨⟨Z967,Z4166,Z967,Z967⟩,Z1715,Z2655,Z3618⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3841,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u57 Z1223 57),Z2005,(R u120 Z2907 120)⟩,⟨⟨Z580,Z3984,Z580,Z580⟩,Z1428,Z2253,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u81 (R u65 Z830 65) 81),Z4070,(R u81 (R u65 Z830 65) 81),(R u81 (R u65 Z830 65) 81)⟩,Z1546,(R Z2432 u112 112),Z3488⟩,⟨Z1004,Z1763,(R u120 Z2691 120),Z3663⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2454613 ok2454613)
