import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2438909 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 139650460008506) (lf 548899) (lf 548899)) (lf 132503030849705) (lf 6241755205) (lf 68726792364093)) (node (lf 88520954929301) (lf 101716973658265) (lf 990910679573102740) (lf 3326221)) (node (lf 14966579355) (lf 9298023808194401697948) (lf 121510733455517) (lf 3342663)) (node (lf 8560118005452542083208) (lf 5167947843) (lf 13429788193594314162220) (lf 3449251))) (node (node (node (lf 13691617436) (lf 138551887888456) (lf 13691617436) (lf 13691617436)) (lf 1482805) (lf 6376005711) (lf 210015244632126)) (node (lf 1270046982769180699) (lf 11584825526706189451290) (lf 122060287959190) (lf 3195163)) (node (lf 2885984291) (lf 69823216705567) (lf 69825364418639) (lf 3408215)) (node (lf 4094009381) (lf 5839052867) (lf 8523735087) (lf 3441023))) (node (node (node (lf 46732801187861) (lf 131956025983066) (lf 46732801187861) (lf 46732801187861)) (lf 4228276263) (lf 8781650092566125297862) (lf 141304358969537)) (node (lf 6241394717) (lf 33539064504365) (lf 1117012018962530456) (lf 3457325)) (node (lf 12081004709) (lf 1581121) (lf 23891640356) (lf 3424613)) (node (lf 4228259887) (lf 119310502125765) (lf 1657386792661942320) (lf 98967321215016))) (node (node (lf 47830836387863) (lf 3825541145) (lf 12470404365078758056002) (lf 3260675)) (node (lf 2214846491) (lf 106115557187741) (lf 122060556427418) (lf 3359035)) (node (lf 10920724719606218145800) (lf 141300197728433) (lf 16040960203) (lf 3309935)) (node (lf 16040452263) (lf 7969930299079227113608) (lf 2039929) (lf 117659824472116)))) (node (node (node (node (lf 145138219417609) (lf 119859653066816) (lf 145138219417609) (lf 145138219417609)) (lf 132504104607917) (lf 13758980293) (lf 1711436585126035516)) (node (lf 88520954929289) (lf 136902151184553) (lf 1761367) (lf 3260687)) (node (lf 8191210140627843104918) (lf 1564735) (lf 139103053717661) (lf 3342667)) (node (lf 1342097980676988962) (lf 5704884293) (lf 16980484301) (lf 3187075))) (node (node (node (lf 1433759) (lf 1736788) (lf 1433759) (lf 1433759)) (lf 11363464596172608782372) (lf 7449731143) (lf 141304358887647)) (node (lf 14698127515) (lf 103916399583387) (lf 119311441764553) (lf 3277089)) (node (lf 1351717) (lf 106115691405487) (lf 140202699612375) (lf 3539287)) (node (lf 11879686315) (lf 13826064583) (lf 16175194287) (lf 98966247473176))) (node (node (node (lf 12147957909) (lf 1966192) (lf 12147957909) (lf 12147957909)) (lf 1396149973103820822) (lf 1513271052884099148) (lf 141304224686273)) (node (lf 10805813403) (lf 68723570860061) (lf 52233044189211) (lf 3375413)) (node (lf 3154452519) (lf 11806208975238779568160) (lf 24025874502) (lf 3408231)) (node (lf 7449468971) (lf 114912455614601) (lf 132507057856721) (lf 116559507521576))) (node (node (lf 10671562903) (lf 35737953542169) (lf 46734814781461) (lf 3416479)) (node (lf 2080595991) (lf 139100906021045) (lf 1810525) (lf 3178813)) (node (lf 128105521160359) (lf 9445602264933595545776) (lf 1958091) (lf 3457393)) (node (lf 35737416622121) (lf 8560262142083443753096) (lf 25233924152) (lf 136351522422836)))) (node (node (node (node (lf 13423018121) (lf 138551351017536) (lf 13423018121) (lf 13423018121)) (lf 1080969475564880044) (lf 14832771277) (lf 140754468831452)) (node (lf 6789122479188201341064) (lf 1116998273120764072) (lf 52232641372183) (lf 3277077)) (node (lf 1297071879269629980) (lf 4362592287) (lf 1135028616763637916) (lf 3342673)) (node (lf 12550791339) (lf 14228717765) (lf 1135039063399170220) (lf 3416479))) (node (node (node (lf 1237141) (lf 139652204838996) (lf 1237141) (lf 1237141)) (lf 11363464596172608667668) (lf 14966989007) (lf 140754603065534)) (node (lf 120409073901723) (lf 855787295844155546) (lf 119311441666201) (lf 3375401)) (node (lf 29140078370853) (lf 140200686117023) (lf 140202699579599) (lf 3490139)) (node (lf 12685025453) (lf 44535120453701) (lf 17114718383) (lf 116558433779736))) (node (node (node (lf 14295670933) (lf 136355548954736) (lf 14295670933) (lf 14295670933)) (lf 1515577) (lf 114912791199944) (lf 1157564759124345024)) (node (lf 10805813397) (lf 68723839311917) (lf 12765570287955625000986) (lf 3506485)) (node (lf 319523) (lf 141300197744829) (lf 136905372803273) (lf 3539303)) (node (lf 11879702699) (lf 128107132035269) (lf 9445818464107210014928) (lf 131952670539816))) (node (node (lf 117658348617879) (lf 66524279119897) (lf 1531270608053633044) (lf 3547567)) (node (lf 6375596055) (lf 106115557138589) (lf 68725718605901) (lf 3350935)) (node (lf 128104984289445) (lf 9445602263833815416992) (lf 1941613) (lf 3424627)) (node (lf 62126769446953) (lf 13893214411) (lf 141303956054201) (lf 109963645616186)))) (node (node (node (node (lf 147339658756124) (lf 119860189937736) (lf 147339658756124) (lf 147339658756124)) (lf 3557187619) (lf 15906611405) (lf 1153060608667254972)) (node (lf 7969822190145161576584) (lf 94902964506261946789871642) (lf 1540282755446259734) (lf 3424537)) (node (lf 105563922088092) (lf 4228341807) (lf 69825364451415) (lf 3424597)) (node (lf 7315234859) (lf 47833655337027) (lf 7584210991) (lf 3539325))) (node (node (node (lf 1220629) (lf 136353804124246) (lf 1220629) (lf 1220629)) (lf 103366442524820) (lf 16040714443) (lf 141304359002361)) (node (lf 2214830107) (lf 35738222026805) (lf 136903762026649) (lf 3162411)) (node (lf 10773132750418941878306) (lf 1144019871287689390) (lf 1144036915530088606) (lf 3342687)) (node (lf 15906349229) (lf 1477220814650114056) (lf 62129856946225) (lf 131951596797976))) (node (node (node (lf 117110136348821) (lf 139654620758136) (lf 117110136348821) (lf 117110136348821)) (lf 8120639541) (lf 5704933443) (lf 3187075)) (node (lf 14832345237) (lf 95507501207548606221221916) (lf 122610379350171) (lf 3424567)) (node (lf 1384489) (lf 141300197744801) (lf 136355549880520) (lf 3342701)) (node (lf 11745452199) (lf 128106595131529) (lf 9445818464106941382832) (lf 102266661453876))) (node (node (lf 18143619751945) (lf 66524279021593) (lf 121510599237781) (lf 3195149)) (node (lf 12819112095) (lf 139100905971885) (lf 12839352759550854397980) (lf 3522881)) (node (lf 101716705222793) (lf 5570617411) (lf 68727060930637) (lf 3252619)) (node (lf 97318524526761) (lf 1679437) (lf 140754200232120) (lf 1523770))))) (node (node (node (node (node (lf 17314627618) (lf 109964048269376) (lf 17314627618) (lf 17314627618)) (lf 132504104607919) (lf 7315497029) (lf 208915598770268)) (node (lf 84122774184073) (lf 136901614280873) (lf 120960776315028) (lf 3162383)) (node (lf 12819095703) (lf 9298023808194401632412) (lf 139103053766861) (lf 3424585)) (node (lf 8560118009301034123400) (lf 5704818755) (lf 16980517101) (lf 3473785))) (node (node (node (lf 385055) (lf 139651399532616) (lf 385055) (lf 385055)) (lf 33538661834789) (lf 7449747535) (lf 210015244501054)) (node (lf 1270064574955225115) (lf 11584834533905444192282) (lf 118761685827734) (lf 3244315)) (node (lf 3422855203) (lf 8523341871) (lf 69825364418591) (lf 3424599)) (node (lf 7315234853) (lf 5839118407) (lf 13503584177088541343790) (lf 3473791))) (node (node (node (lf 1243022086335823893) (lf 136354072559706) (lf 1243022086335823893) (lf 1243022086335823893)) (lf 4228276247) (lf 1712209) (lf 141304358904001)) (node (lf 4093878293) (lf 33539064504349) (lf 1117012018962432152) (lf 3178801)) (node (lf 1368103) (lf 35738356260913) (lf 23891312676) (lf 3457381)) (node (lf 7449485359) (lf 128106595147973) (lf 1657386792527724592) (lf 102265856147496))) (node (node (lf 5838675991) (lf 8120639529) (lf 1744981) (lf 3293443)) (node (lf 2214846487) (lf 139101174472891) (lf 999920078253801626) (lf 3391803)) (node (lf 10920724719606218129416) (lf 141300197728417) (lf 1941707) (lf 3375473)) (node (lf 16040583343) (lf 8560226109437932765320) (lf 3080313) (lf 119858847760436)))) (node (node (node (node (lf 145140366901257) (lf 1572928) (lf 145140366901257) (lf 145140366901257)) (lf 132504104607913) (lf 14832738507) (lf 1711436585126035516)) (node (lf 119307817394327) (lf 136902151184537) (lf 52232641470535) (lf 3293455)) (node (lf 35736342749209) (lf 4362592315) (lf 1135028616763703500) (lf 3178833)) (node (lf 102816082665643) (lf 117111747322053) (lf 16980484269) (lf 3219847))) (node (node (node (lf 1695903) (lf 131955623329876) (lf 1695903) (lf 1695903)) (lf 11363464596172608782356) (lf 7449862223) (lf 141304358756543)) (node (lf 120409073885339) (lf 105015911211163) (lf 136903762043093) (lf 3178789)) (node (lf 29139809902627) (lf 106115691405471) (lf 122610245099679) (lf 3359067)) (node (lf 11611234469) (lf 14362935495) (lf 140203907735759) (lf 102264782405656))) (node (node (node (lf 14295441557) (lf 2031736) (lf 14295441557) (lf 14295441557)) (lf 1396146674166186006) (lf 132505178595533) (lf 141303956250817)) (node (lf 10537361557) (lf 35738221977645) (lf 51133398278171) (lf 3391797)) (node (lf 3154452519) (lf 11806208975238511067168) (lf 24025874470) (lf 3424615)) (node (lf 4228243495) (lf 128107668906183) (lf 132507057856689) (lf 117659019165736))) (node (node (lf 14429659287) (lf 66524816023605) (lf 51132995510293) (lf 3449251)) (node (lf 4228112411) (lf 139100906021037) (lf 51133398294605) (lf 3277117)) (node (lf 128104447402121) (lf 9445602264933595545760) (lf 1958059) (lf 3482023)) (node (lf 62126769446959) (lf 1663051) (lf 25233924152) (lf 138550545711156)))) (node (node (node (node (lf 13423149193) (lf 139650862661696) (lf 13423149193) (lf 13423149193)) (lf 1080969475564863656) (lf 15906513101) (lf 140754468831420)) (node (lf 7969714099905612644488) (lf 1116998273120764056) (lf 1540282755446358086) (lf 3227927)) (node (lf 106113677910169) (lf 8523358271) (lf 1135028616360984732) (lf 3342675)) (node (lf 102266259734699) (lf 14228750533) (lf 1957999) (lf 3441021))) (node (node (node (lf 1269909) (lf 119861129461846) (lf 1269909) (lf 1269909)) (lf 103916265447573) (lf 16040730831) (lf 140754602934462)) (node (lf 14698373275) (lf 103366643761306) (lf 136903762043033) (lf 3408169)) (node (lf 3020234789) (lf 140200551866543) (lf 140202699579551) (lf 3277149)) (node (lf 15906250925) (lf 40136939708425) (lf 1144046262788145326) (lf 117657945423896))) (node (node (node (lf 99516339658901) (lf 138554572243056) (lf 99516339658901) (lf 99516339658901)) (lf 4362543157) (lf 131955422773452) (lf 1157564758855909568)) (node (lf 12684894365) (lf 68723839311901) (lf 12765570287955624935450) (lf 3522869)) (node (lf 385063) (lf 106115691389105) (lf 136905372803241) (lf 3178861)) (node (lf 11879702695) (lf 114912455598217) (lf 9445818464107210014896) (lf 136350717116456))) (node (node (lf 1253401) (lf 35737953443865) (lf 12544200348022960848916) (lf 3383707)) (node (lf 6375858207) (lf 139101174472885) (lf 68725718605853) (lf 3375425)) (node (lf 101716168319113) (lf 4765294659) (lf 8389533805) (lf 3473779)) (node (lf 11215908654132681343016) (lf 14698520779) (lf 136904835801273) (lf 116560715481146)))) (node (node (node (node (lf 1417373) (lf 1638472) (lf 1417373) (lf 1417373)) (lf 483379) (lf 8707854109071898132676) (lf 2089087)) (node (lf 7969822190145161560200) (lf 11584834534455804051498) (lf 119311441649815) (lf 3490073)) (node (lf 105563922088088) (lf 4228341791) (lf 52232909938719) (lf 3473749)) (node (lf 3288703013) (lf 4899528771) (lf 69826572574799) (lf 3359103))) (node (node (node (lf 29139004497941) (lf 138552827412566) (lf 29139004497941) (lf 29139004497941)) (lf 101167217803412) (lf 14966972615) (lf 141304359002353)) (node (lf 1946378261) (lf 35738222026797) (lf 136903761928345) (lf 3195179)) (node (lf 99517413531813) (lf 1144019871287689374) (lf 1144036915530023070) (lf 3514795)) (node (lf 8707709976289488486564) (lf 1477224663142154248) (lf 1657386792662171728) (lf 136349643374616))) (node (node (node (lf 954862087519273109) (lf 139654889193596) (lf 954862087519273109) (lf 954862087519273109)) (lf 4362543145) (lf 6107619411) (lf 3195139)) (node (lf 14832607389) (lf 95509714830349899919622172) (lf 121510733373595) (lf 3473719)) (node (lf 26940786663461) (lf 106115557171377) (lf 136355549880488) (lf 3162479)) (node (lf 12819226795) (lf 128107668971721) (lf 9445818463007429755056) (lf 105565196386356))) (node (node (lf 10330428896601853558792) (lf 106115288703145) (lf 119311307415701) (lf 3244301)) (node (lf 14966595743) (lf 139100905971869) (lf 12839492372788972978204) (lf 3547567)) (node (lf 128105521160329) (lf 11880072519325024026691) (lf 68727060930605) (lf 3375481)) (node (lf 106114751783085) (lf 5436448837) (lf 136904768684216) (lf 131953878499386))))) (node (node (node (node (node (lf 1122313) (lf 116561118134336) (lf 1122313) (lf 1122313)) (lf 106114751766697) (lf 7315628109) (lf 208915598770236)) (node (lf 101715094462613) (lf 136901614280857) (lf 118761551593620) (lf 3211535)) (node (lf 14966579351) (lf 9298010295745849426076) (lf 139103053766813) (lf 3457353)) (node (lf 8560118009301034107016) (lf 5167980613) (lf 16175177933) (lf 3506553))) (node (node (node (lf 647199) (lf 117661971955796) (lf 647199) (lf 647199)) (lf 33538661834773) (lf 6375989323) (lf 1720444884026638398)) (node (lf 120407194837147) (lf 105016045559979) (lf 999917878962077846) (lf 3277083)) (node (lf 2886000675) (lf 8523341855) (lf 12913148743045081579550) (lf 3473751)) (node (lf 7315365933) (lf 12027664488512367419458) (lf 17114734831) (lf 3539327))) (node (node (node (lf 1243039678521868309) (lf 138553095848026) (lf 1243039678521868309) (lf 1243039678521868309)) (lf 3422871575) (lf 62127843418185) (lf 141304224751857)) (node (lf 6241361941) (lf 68723570860085) (lf 1117012018828214424) (lf 3211569)) (node (lf 2751782947) (lf 35738356162593) (lf 195720318058532) (lf 3539301)) (node (lf 3154468903) (lf 119311039013063) (lf 141303419363561) (lf 105564391079976))) (node (node (lf 5838725143) (lf 8120639513) (lf 51132995625029) (lf 3326211)) (node (lf 4228128799) (lf 103916399665325) (lf 120960977551514) (lf 3440955)) (node (lf 101716168335525) (lf 141300197630113) (lf 1941675) (lf 3408241)) (node (lf 8781505959783715651750) (lf 8560262138234951729288) (lf 25233924152) (lf 1474612)))) (node (node (node (node (lf 110512261243017) (lf 131954281152576) (lf 110512261243017) (lf 110512261243017)) (lf 864788446912544936) (lf 15906480331) (lf 141304224653533)) (node (lf 101715094462601) (lf 136901614182553) (lf 52232641470487) (lf 3326223)) (node (lf 35736342732825) (lf 69823350956091) (lf 995415378645057692) (lf 3211601)) (node (lf 11745468587) (lf 116561924391109) (lf 139104396091597) (lf 3375485))) (node (node (node (lf 1695919) (lf 136353669906516) (lf 1695919) (lf 1695919)) (lf 11363446580124630417428) (lf 14027448523) (lf 140203773386943)) (node (lf 12550660251) (lf 104466222637226) (lf 119311441764505) (lf 3227941)) (node (lf 2751766563) (lf 140200686117051) (lf 140202699612367) (lf 3391835)) (node (lf 12684992683) (lf 14362984647) (lf 140203907735727) (lf 105563317338136))) (node (node (node (lf 12147990677) (lf 2064508) (lf 12147990677) (lf 12147990677)) (lf 1396149973103722518) (lf 132505178595529) (lf 1157564759124410608)) (node (lf 12684861595) (lf 35738221977629) (lf 52232909905947) (lf 3424565)) (node (lf 335911) (lf 11806208974138999439392) (lf 24025546790) (lf 3457383)) (node (lf 7449468967) (lf 119310502125705) (lf 141303419314385) (lf 119858042454056))) (node (node (lf 118208171548823) (lf 31339638497305) (lf 1531274456545771588) (lf 3482023)) (node (lf 6375596059) (lf 139100906021021) (lf 68725718605909) (lf 3309885)) (node (lf 101716705222821) (lf 9445602264933595480224) (lf 1663147) (lf 3359091)) (node (lf 35737416605737) (lf 1486230763086635074) (lf 141303956185305) (lf 139650057355316)))) (node (node (node (node (lf 368669) (lf 116561655005256) (lf 368669) (lf 368669)) (lf 434227) (lf 14832738501) (lf 140754468700348)) (node (lf 7969822190145161576596) (lf 1116998273120665752) (lf 1540282755446358038) (lf 3375385)) (node (lf 106113677893785) (lf 69823350956079) (lf 1826911) (lf 3375445)) (node (lf 1417261) (lf 116561924391109) (lf 8523751535) (lf 3473789))) (node (node (node (lf 1269911) (lf 1753174) (lf 1269911) (lf 1269911)) (lf 103915996881045) (lf 13893198023) (lf 1153061708313116862)) (node (lf 981886983952629915) (lf 104466155389082) (lf 136903762026697) (lf 3457321)) (node (lf 3557105701) (lf 140200551866527) (lf 1144036915530088654) (lf 3342685)) (node (lf 12684992677) (lf 44535120437257) (lf 1974385) (lf 119856968712216))) (node (node (node (lf 117108525703317) (lf 139654083887216) (lf 117108525703317) (lf 117108525703317)) (lf 3825639465) (lf 5839167571) (lf 1157563659344281792)) (node (lf 14832378013) (lf 68723570810925) (lf 12765561280206010400794) (lf 3359031)) (node (lf 1376423) (lf 141300197744825) (lf 132506789159081) (lf 3244397)) (node (lf 12819243183) (lf 128107668906181) (lf 8892402629997261095088) (lf 138549740404776))) (node (node (lf 18143619768341) (lf 66524816023593) (lf 1531274456545656852) (lf 3178761)) (node (lf 10805829787) (lf 139101174472877) (lf 68725718556749) (lf 3408193)) (node (lf 128105521160357) (lf 5033730115) (lf 7584194637) (lf 3506547)) (node (lf 11216124826914795126824) (lf 14698537163) (lf 140754200363224) (lf 117660227125306)))) (node (node (node (node (lf 1679517) (lf 131954818023496) (lf 1679517) (lf 1679517)) (lf 417827) (lf 1695823) (lf 69826438225983)) (node (lf 1269787) (lf 11584834534455804051482) (lf 122609976533143) (lf 3522841)) (node (lf 105563922071704) (lf 8523341883) (lf 69825364451407) (lf 3490133)) (node (lf 4094042157) (lf 5302198343) (lf 69826572574767) (lf 3383707))) (node (node (node (lf 46731190542357) (lf 139652339056726) (lf 46731190542357) (lf 46731190542357)) (lf 103366241058964) (lf 16040714439) (lf 141304359002305)) (node (lf 6241361947) (lf 35738222026781) (lf 1117012018962530504) (lf 3244331)) (node (lf 11544101029) (lf 1144019871287591070) (lf 1144036915261587614) (lf 3375461)) (node (lf 1433647) (lf 1477224663142137864) (lf 1657386792662171696) (lf 138548666662936))) (node (node (lf 1237015) (lf 4362543129) (lf 5839151171) (lf 3219847)) (node (lf 8117414157133615939732) (lf 106115557187765) (lf 122610245001371) (lf 3506487)) (node (lf 10920724719606218145828) (lf 106115557171361) (lf 131957033337000) (lf 3211631)) (node (lf 16040452267) (lf 119311039013001) (lf 679987) (lf 109963242962996))) (node (node (lf 10330428900450345598984) (lf 106115288703129) (lf 121510330671253) (lf 3260685)) (node (lf 10671579287) (lf 7084401006900703232156) (lf 121510733455565) (lf 3490115)) (node (lf 6789194545579406164104) (lf 1613893) (lf 8389501005) (lf 3408249)) (node (lf 132503030849709) (lf 6241787981) (lf 1153058409375531192) (lf 136351925076026))))) (node (node (node (node (node (lf 40134926082057) (lf 117660629778496) (lf 40134926082057) (lf 40134926082057)) (lf 132503030833321) (lf 14027432139) (lf 208915598639164)) (node (lf 119307280507029) (lf 106115288604825) (lf 120960574849172) (lf 3244303)) (node (lf 14966841503) (lf 9298023808193998979228) (lf 139103053717709) (lf 3162443)) (node (lf 1400875) (lf 5704851525) (lf 16175177901) (lf 3539321))) (node (node (node (lf 148439304618014) (lf 119860995244116) (lf 148439304618014) (lf 148439304618014)) (lf 29140480991253) (lf 6375989319) (lf 1720444884026638398)) (node (lf 12550643867) (lf 105016045559963) (lf 122060220711062) (lf 3211553)) (node (lf 3422871587) (lf 96114251527134608856825886) (lf 122610245099727) (lf 3490135)) (node (lf 90673421238059478307651620) (lf 118211393167559) (lf 16175194319) (lf 92369177608216))) (node (node (node (lf 1243039680132513813) (lf 139652607492186) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 1396149973103820838) (lf 1513254010252525640) (lf 141304224751809)) (node (lf 6241624093) (lf 68723570860077) (lf 1794139) (lf 3309873)) (node (lf 2751782947) (lf 11806208975238779568176) (lf 195720318058532) (lf 3359079)) (node (lf 4228243499) (lf 128107132035271) (lf 141303419347177) (lf 109962437656616))) (node (node (lf 1252047977422454807) (lf 35737953542185) (lf 51132995624981) (lf 3350935)) (node (lf 6375612447) (lf 103916399665309) (lf 122060489179290) (lf 3522875)) (node (lf 128104447402149) (lf 7121298999747529801888) (lf 15906463915) (lf 3441009)) (node (lf 1450033) (lf 8560262142083443769480) (lf 25233924152) (lf 131953475846196)))) (node (node (node (node (lf 11275534473) (lf 136352327729216) (lf 11275534473) (lf 11275534473)) (lf 1080961229026328744) (lf 14027432133) (lf 141304224522429)) (node (lf 119307817394325) (lf 864792845361676440) (lf 47834326425623) (lf 3227925)) (node (lf 1297054836638056472) (lf 4362592303) (lf 1135028616763703452) (lf 3244369)) (node (lf 12550774955) (lf 13691846853) (lf 139104396091565) (lf 3391869))) (node (node (node (lf 13825851550) (lf 138552693194836) (lf 13825851550) (lf 13825851550)) (lf 11363464594523139899412) (lf 14027448519) (lf 140754603065566)) (node (lf 14698143899) (lf 104466222637210) (lf 136903762043081) (lf 3309861)) (node (lf 3557072931) (lf 140200686117039) (lf 140202699612319) (lf 3440987)) (node (lf 11879686309) (lf 1646665) (lf 17114718415) (lf 109961363914776))) (node (node (node (lf 14295474325) (lf 2080894) (lf 14295474325) (lf 14295474325)) (lf 1396149972701069334) (lf 132505178579145) (lf 1157564759124410560)) (node (lf 14832345243) (lf 68723839311925) (lf 12765570287955625001034) (lf 3473717)) (node (lf 3154436131) (lf 106115691421881) (lf 196819963920422) (lf 3506535)) (node (lf 7449600047) (lf 119311039013061) (lf 141303419314353) (lf 1376296))) (node (node (lf 14429708439) (lf 66524279119913) (lf 1531274456545771540) (lf 3514795)) (node (lf 4228112407) (lf 106115557138605) (lf 51133398294557) (lf 3277119)) (node (lf 97318121808009) (lf 9445602264933327044768) (lf 130857723052202) (lf 3391859)) (node (lf 62126769446957) (lf 1486237360290627659) (lf 141303956185273) (lf 105565599039546)))) (node (node (node (node (lf 630829) (lf 117661166649416) (lf 630829) (lf 630829)) (lf 3959857203) (lf 15906480325) (lf 139104060407996)) (node (lf 7969822186296669536392) (lf 1531963) (lf 1540278906820018198) (lf 3408153)) (node (lf 88521290514584) (lf 69823350956063) (lf 52232909938767) (lf 3391829)) (node (lf 3020251173) (lf 1630279) (lf 7584211023) (lf 3506557))) (node (node (node (lf 10335994004) (lf 131955757547606) (lf 10335994004) (lf 10335994004)) (lf 103366442524836) (lf 14966972619) (lf 140203706269886)) (node (lf 1286173) (lf 1548349) (lf 119311307448473) (lf 3522857)) (node (lf 3557138469) (lf 864796144299262110) (lf 1004422578034032798) (lf 3318163)) (node (lf 15906218149) (lf 1477224663142154308) (lf 62129856946257) (lf 1245208))) (node (node (node (lf 117110136316053) (lf 138555109113976) (lf 117110136316053) (lf 117110136316053)) (lf 3825639449) (lf 6107603027) (lf 3162371)) (node (lf 12684861589) (lf 68723570810909) (lf 122610379350219) (lf 3408183)) (node (lf 1425575) (lf 106115691323553) (lf 136904835670185) (lf 3309933)) (node (lf 16040468655) (lf 119310502109321) (lf 9445818464107209818288) (lf 139649252048936))) (node (node (lf 13745439023113) (lf 66524816023577) (lf 121510599237829) (lf 3178765)) (node (lf 10805829783) (lf 139101174472861) (lf 68725718556701) (lf 3440961)) (node (lf 128104447385737) (lf 5570601027) (lf 7584194605) (lf 3539315)) (node (lf 11216124835161333678124) (lf 119860593524939) (lf 140754200363192) (lf 119859250413626)))) (node (node (node (node (lf 1679533) (lf 136352864600136) (lf 1679533) (lf 1679533)) (lf 3959840803) (lf 5436465223) (lf 210015244632158)) (node (lf 50031738724379) (lf 11584834534455803985946) (lf 122060287959238) (lf 3162395)) (node (lf 2617548835) (lf 69823216705583) (lf 69825364451359) (lf 3359063)) (node (lf 7315267629) (lf 5839069255) (lf 8523735119) (lf 3408255))) (node (node (node (lf 46732801155093) (lf 1785946) (lf 46732801155093) (lf 46732801155093)) (lf 846777897163456660) (lf 16040845519) (lf 141304358969585)) (node (lf 4093911069) (lf 68723839311931) (lf 977398781112287384) (lf 3309867)) (node (lf 12080971941) (lf 1144019321196232862) (lf 23891640388) (lf 3391845)) (node (lf 3288719399) (lf 114912455614661) (lf 13577312605488510795824) (lf 139648178307096))) (node (node (lf 2080579607) (lf 8120705081) (lf 6107586627) (lf 3227907)) (node (lf 1302559) (lf 106115557187757) (lf 122060556427466) (lf 3522871)) (node (lf 10920724715757726105608) (lf 141300197728441) (lf 136355079848104) (lf 3285391)) (node (lf 12819226791) (lf 8560262142083443769540) (lf 24830951474) (lf 116560312827956))) (node (node (lf 10330428900450345582600) (lf 136902151184565) (lf 120960776315076) (lf 3293453)) (node (lf 12819095707) (lf 9298023808194401697964) (lf 139103053766869) (lf 3211591)) (node (lf 8560081976655523119240) (lf 4899512387) (lf 8389500973) (lf 3424633)) (node (lf 106114751783081) (lf 7315529805) (lf 2072701) (lf 138550948364346))))))
set_option maxRecDepth 524288 in
private def p2438909 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27fa520c2c50c0d19a6334878e8ce71d1c339878d0c05230e2ef815f11861db251fc5950c3d28f62f28573139928ee3ce87629473265c3034a37939a179251ac5951346187a519c215045128b601c8a2c9463014411e4a2f8522015c14a4a2d86fa12124c8c1350a811b564c886d4945715ac15a4a2989662672513c15b0b7928962b8853e9447236438a4a21895e17ea50fc03f045928760a6854a943719cc3b682150bbd24ae495876e94330c4c4c78a17848e1e8436cc7810db128563d08a138f021d2a508c13504521b3c46b4a0f84b2179a4e1c9c30bd1283613b85e68f37179c3bd86730f36263a36ec7270e761b72505c7210f221dba44bc455073e0e1c249889708d9282615b8606940f04d42a14a0583e20582450c4551141280e38f877a940311544ffc063092927de4fb822a93fb07c42de49fb856e08a24fcc45508d927de38f86c893eb0a0c2fb49f388aa11ba4f8c9a70a8127be45e854093db18ec30946f98c761842338c6710df127ae10d824890d721ac3a049e9870a14fa4f3c45d0cad279603189e3861609224f0c14d0a99277e22c888893bb2214124465b8f16196a446c88d004d276e031849693b3018c12549d7842a09224eac03b0455251601f894493a70ae41a449d18286152a4e7c26b042e0ae411446778cee00624e6c86d0efd272e22a89c9807e11ba488c3870a7d1966488853e8caf196432b49c7873e124a4e2c5e3007e270e3c2891508dd27061678606937f00fc11549bd870e14fc3a1846c8e0f1e24383430188120e4a17fc30100360bfa49ec6491376246c2c6893c93771854309850912b926e6339879b10f1246e17b891a936f10341fb438d882a0e324dac4af106926ce20a8392936326bc2c7858d112a008417b8614935f184430982f5112926b625083c5094d2256282889493570bcc11c49a984d6179a4d3c8bd0bc519a6334877d10c11c5e23887170cd226963be85e293471e8433585e28e0b1dac38249a1921a1df24cfc3130c41267614285f893370a142fb499984a217e24cbc9010f19265625985fa9327169446342318d9e08c24c8c79d0e79263e1898622931b23b424947238f021c8a38fc79d0e3d262e46c873c9313154c32846ef8d121d7c3774987873e15224b2c42112c9261623e823c924b09ec492473985ba08da346c7390ccf009c333868c93070b1414e49818166139a4bfc215045925f6174861692f70bcc30a46b78ce21ada4bcc59f0c3d25de480873c92eb244446b495d8b1a25724b9c86b0d9925c6435871892df16542a4496d8b2a152a4b5c73f0d651c760ef802e8cdf1c74303866f0f2d25a61cb854892cf1b2c37a49658846187a4b1c6e905b5258613f85f88d971e44365495f9232187a39fc7910e7d25762c780208d63220c358469b8e761a6a4adc5510be9256636a879d0de519ae335877e8d3f1e2434f49578aae242a4aac1070679254e311842b0c41254627482b70c291a1601380a30d0a1a863c586a0929f15cc2a0494d92921b22481c5e71206188a4a5c4930852187a4a4c6730f36188a4a3c2e9055d251622a84708d6b0afc303466d8cda1ad24a1c5df0d921e743b649418a4e24fe1fa84e6927b141c308493b8bd224e630389378efa24d63c8878e926712ac2fc4931895e17d2497c8830d9124b6196887a925719a43a449298a2a1282493c24711e61b52492c20b06e1248e47182288da719c436949218b5a00ba48fc7170cd224763be85e692370bd401049199206179a48bc5e90efa1e44365822c922b19bc38e49138c8e17e2488c4710e871d0c3b5871a921f08b438e873b0da124363c8871692170a0c2fd49098a861b3e45486ce920f106428849058b2a17ac31089038ef624063ce879a91ff23643bd48fd8efe1e043b348fb8a52129a47cc39d0a9123de32c86b9031123d614d86e18ce61b82479c6730ef617a2478c63d0c2123be1d1849308561522476c7230f021e82475c27f11d3192c2fb465d804e197434248e788b6145c1d184928cbb197435d818891cb12a425148e38bd222ee45d86ca91c318f446fc2f30c25237610b82c50451236e10a8255029a08b42a686c911b31e743a348d7870e150a46ac23d11a70bc4468c2ef00411036205840c919f12ac25048cd842a1e6c3d086730cd61b2437986d904560d2403a8248919710f4464c1e3005d231e31f862e918b1d1c461c79d0d611036206861091830cd4199802e917f16ac31d862e917b1cfc45dc7910ef922e60328872916f1edc01f87e4916b1b6c3a6c76b0e9922ce01c846e91630cd42998636915f036c15748ad855e041c27048ab81661382454c66d0e85229e0318248914b053412348a38f6e2286031803f092a11bc44bc8970e3d227e1cf881a913b14bc44dc52d005d2266334871708dd225e3398714910f000c09b8886912b140c010489385da2202448c5b1111f16bc017488d8d0a222e00c86798cba19e232bc6570005222600188878032195c3c48676910b1dec441c79d0da922062c58589004121fe1fa887d8a5a137a43dc2dd055d21e618e862090ef15cc43ac2cf0c0921ce0a8815310e3000c013865b0f161a12437c685004d21b6301886b8cd61e4a434c5df0bca1db43ce877a90cf0f9c1f2840f08a5219612f880c90c7015c242486184be179a42fc25904be1f6a42ec0cb0041) (q (ReplayFast.packedGroup 6 0xc8418f888c96832c745a04661808a19843484b498cbe1af40c44b478f422d1610d868a968712e459b4b41909e21343e787e5129a202c59fcb330a12141c593c8811236184a0a2cb27028a1fe259ec2150e5511ae25d85f8828b20a43f2883508aa085c184884d0f9e2cac09a86d70d121cf438a86c908d611b41c18144941f1a243bd8a0e9677085c4344b398e561df2592c1f10e6d151610d872a828b09541238145164911ae27486110c2a15c415b854508d608ba59bc28b0bf12cd6311884e964f18cc59387f8965b197c3514b278fca085c58e8b2d10622094413845b0e562c9a599c6110c2a0bde17b888096631a4c3434b2d965a20fa597c72b0f3d2cb622b8b1d109e2c9c595c2170e552c9610b822d14ee010415b82c10cbe185433d84e916492ca62b884e90c212c9e3cf8afe964b0e24236494d861a25343af4b23964609d413587c096471f1413787da9643179c58fc26304b21f023afc2b90ebd2c76427883f0a3220d258dc21b048d2c660c6856e962f14c4299802e962b10c421d83e696270c2c15f834696230f3c1ea85d4961f016417882388933018c24c4b0d84ca098c3d34b0b81f6045a584c10500e12c1e21d83ac960b2bfc4c787ee95ff0c74311495993c21f5a3cec43f0b6614e6014853c8a6b14e401585348f23096c12e87a68f131e243fc478b8f16144423f478b890a036423f47898c0a0b143f247818ae6180a3bcc2c50ae61dc43bbc9730c091dd60a687738e561534247c48f04951dc609a88dc8edf01443b6c23b047206d409e476b87e6135c1c7847e8ebf085c133873b826a08a239bc21b0616096c0a682470e6325641a3472d82661502378c21515fd0066378801880071bc400140278e6e009a331c7370cc519f63af867c8ccb1d7c33246618ebe198232fc7790cbd1ab63bc86ac8d271de4349468f8ef21a3a35dc78b0d751ae63c486b88d171e04345472b8f221dba393c7910e591b8e3c886e28d131e7434446fb8f3a1caa373c6fb0dcd1a7637d869c86f71cec1bd47138e761cc237ec73b0e4d069e3b581a68bbf1ddc2ef46c18eea177a345c7710bbd1a263b685de8d031dcc2ef44618e2611821bdc6fd06f5069e36081a6804f1a2c013467d8d12009a00cc681003119ee33d80188ccb19f400c40038cca000a331c6630005198633080028cbf197c00148cd84ae2332193c595064d26c632489b0958f0a345634ac3851a2b0a581c1ab02812b263238ac8960309fc39c4aff843a04e42a04afd81b6144c57dc01f060d2be61fa84de95ef160c3094af5887e10c42ec4af38ba610cc2ed4af1876216ea577c3f508812bb612b88a68f1f1e3c2f34aeb86461882574c00d01352b9e2b384e48d9b1e04366478f8f1e1df2572c101055d2b8e2c2858700412b86440861295bf063c15646838d06009a56ec1cf039a091a56dc0c5045519fe00c87370cfd2b6628c845b0925104e2e984130bb12b5e07d836e95ab0854031825704961b7424c4ad385c6184c30a836906d606cc20c8ad181aa008232dc65b00052b3e0f98679803219e43624acd83220ab2565c03904552b261718612958f155c25d85fc958b155c2fb4091801a0242561c00d09760262560c0630f612afe47689fe957b265c302478f8f221e3c3024abb897617ea55cc1ab05591bbe0a8854a864f165c2cc80270dde0c9a55bc43f005d2ad60c8802e956714cc4484ab18a5218da557c1e7028605f207ac2590fbd032607a80c9022d23fe47f85e2954f16f409481e702f928ee2b98aa68e8f28ec3a34aad8aae2882555c5570bf52aa622d8826954f16f430289350ec92a9610d831d05392a8e27084df0372033420680208677040c08388ce86730cec014833894070e7c2f18a0309312a861928a638a46188a3a5ca630e952a7e3e78849109e1fe40f8830d068d2a762848507004105ce0ba817307d12a6e20f84929533007400f82fc952f179454ac8ff0a992a4e20984509523096c547c21b0616091a545c55313e91dbe3b785de950b2a2c31f85a50c6223045424a8d8b5a0ccc3184a8b8a6222fa544c4af12b52a1631f862f0c6214c42998a83150a17d4257833703aa174c2ec858d08a12a1631f86310c5e14c42998a830aa22a1419b81d50b06175a543c4ab09052a162e4845108221842541c32f005d2a0601788c114ff14cc3194a7b826a29ec4c84a7d8206129a4b5c96b02bd24ae1cf85df12561522341c7890d0529ee3678228931715244c5853e9417177c505849294f318dc317832d0ca91d6e3c4875a94ef085c114474388da1d0c2a14a758c7218ba539c63f0be929c60f885c290db15cc43647198f021c62436c38708da21b438c47418f021d0234cc7810d3129be53087a291b704d446d4a6d8c8217e2535c64b12c129a62b684e694cf08544e0825314c919ce2b9867312dd1c0e3c08702948f0c245234a658f261b6412446df8df61b7a52dc31314b5298e3c087a10c4129863a6854894bf15b415a4a5d806a0aba52dc6210efe1e8252cc74d0e4923ce479874694af25bc50a8622939b15cc4e6477f8f021dfc430479b84ea1e6a3b4c76b0ed126862f189a108d92956186862094a70c244824a51849222e412346878d0e009a4e6c9cd0bc5293e1cf8496949b24dc2f14a4b8b26175a524c2710bcd291e02e8248948b15cc29f4a4388b6) (ReplayFast.packedGroup 6 0x18843a383b10a92262c33987491426100439f89350ece150430285bd018e068433f83430d8e1bb40f98991063a0b621d8c5950d5e188430f85730762109c36287670e82284c2a0853f12da0dcc51386ff074a122c3b14a27823e196a3b1c2410d151b162ca86af0c3e109c1d886210e8e03cc2b985bb0d061c2c362853f11521e5430183fd088d1b1621383fb088d1abe2ca85730f421e7c3d18741142624d43b485410a7e25b451386030c0a16f40d0811f080206fc063888b0cfe1b1435781f310ea04e21d8c5950ae60ec430f87a10f461d043b48af10a7d0ec61d885950ae61d9c3b287630e8224d448085410a7e180c302862103420e14063874711162f421d8c5950ae616ec2de8445076214fc39e88a912021e5431086030c0a1d1c5e880c7033a222a3a3c5950ae6072c0e0896d0e8e16f25e9c27d0e712f4621380f310dd234658788d0979f0e2c0a24bcd8a3a25e25e5c4a3179310ec1d44bc786fa11fa5e2c45709a12f0e10485d6917700fc52488bb04552efe37387989767245436049bf84d226fa346c3c3071d14963468524973b0c7c5cdc59d0c412e1e22380190e212dfe2f28b870ef50e661cc87e48af70b2430342c7858e15ec3024a2792da15cc513854096e70b1c3024a9f829a2c6a4a6c1470a951b96204838e8d0b1cb4445467d96e61382249c39f076d0e6605c884e85830e642494145895211fa095c4ad0905038627f84828173085c0a28bb30f9e04ac42682c50582192c405830d04ce1a1441480e10c46254c31085a1153e02e43c9878d0f321b34370867116fe0a741a480ed0cfa043a05cca4109da02e2070c267058a085c3d0879f0f4a1b3449a86e30ce22dfc520829d069213b427a80e117391a16133830d058a118c4a68685098e2c743728a410f261b343af42c1828a2ecc095884d10920c7416085950c412a7e162821704da2efc36486d30dc21e6414e8a4101da13b45cd42c1858a0b02372c21709d21324543829d00721b9232ec6cd04550b063cf89350ae61812095c7cf042e0a5c323864510160c3415c8267153e1bdc37a86f30d9a1b8c48082c114ee0a7414d862312a6188409580ed039219725e0c9350dad25ce4b98a40977f09b44df4bbd92e608aa537c59f073a29bc4bc449388ba124a5ddc60d09bd2ee61868622976f00cc2704baf975e137a5dac31d114d2ece3e7884b04de0c745d64bb1820200da5d7c10109c919f633e86a8975b05342f2888516352b6e44086168587085c1618ada975710144454ba9825608b24eac217058627520a2c1450fc90666163860503320a6a5d3c321063e21ba5d2c57f0e592d3610d8b4c96f3013c06e4927829a249a0e3c40708a1051642787cf04aa1f3c0e38217028a0b1441f831d0ee21b2436986e112021e6414e86230992290247ac0d501351cce4cb8622838f1ccc4274189838e0622399cb79098e05143e7831d04aa1a1610b82c50e661e4c3c686cd0dc22404115829d0c42188c4a980bb0b4203b43424733842e0b145208605080a23d427c80bd018a0a74372c22b0d9a1b9227cc4f90cca1cca5d1c0c511c7238c1154ba184ae1e9a47ac21711e9065e090819703112e761608b998cca1a940514b79909e085c0a2831d0f9e2de45cc8b9d04ce09b440587b7166e20d422a8523165e188a5cecba10c462e743d04ba1842e0b14076829d0dca2e76366877097331f3c2638b9d04aa085c16285a1173218825cec7cf098e09545ce4b9f8d161e4a5cec217058a2e6c4a98b998f421e7c36689350dc62dfc1608a41053a13d45cc869f0ced2e6e10b82c50cfa1a0c3528b9b1482181427a84f70cee23d6160819911ea1b225cdc2170f261e3436686e117320a725bcc7cf058a212c1378b7897332dfc05146818e9a1a024a5c52112952e5e2148492828b05143f24b7789fe18445bb8614972b16543f34b93807a01fa0a2c145109a213c3e784c7164e202c05cc75f04ce0ae418682170d921b2c37089010dea0a7414d86210c460d2407681c9085602e43424b9188b2196a494c6d70f3e0924311805d12512e3e22a883c971b1a2439e8540971702742704b89838607340ae4b3184922b745988066970f24045824b85895e0fa25c1c45509292e0622a868a96ff085c1618b7d808208aa5bdc00702c12de609a88e314ed151e09a854696ef246c206841716eb13945b9c033090d2a8e30a8aa30c212c9e59985030a0a2c9a5b4c4ff0c2a18440dc8b6901ae00842068b6f806613925b4c4ff0906121c25a8b3b882e0e3a0a2c7e516d20514425883f10521f3c1378457167505165b48829107e115c5b7814496e31b9c3d24b6f8f9e085c4a1813516de085c116875f007e202c59b87b696df094413685f909661eda5b6c59510910b0610b82c088d308b42348542939324bc3af490f84da00fc48789c896d7116432b4b3789662cda5b4c84d107e1f9410b87cf109e2cfc405830d0ebe0ae44a686c90dc20a74266868896cf145402e88ce92070c3413a89028eb3160400c875896cb2c8c2f24b63895617d25b0c135145b1cfc3658543145a08b25afc45f0e552d760a5814710e12d6e15c822a96b3246457f42c185822d5e098822896ab2a743084b5381b614325a8c8ed0c3d2d3e14585fc8d47028c022868f0d452d3618e824896831e7c30f41458a6a0a5c5a081449697))) (q (q (ReplayFast.packedGroup 6 0x15c44de4d4d94aa265c65b4d4b932e2ee26a4c935196d262e1cf898a9a8f086c3ec49e384a6278a6a2cb9f0c05350e3fd83270f85350609a87c29a7f1f6c3ec82bf18cd34f608183369a77006c2894d398ae61fea69bc03f1a2134963198d250c5d34d641484ed107d34ce216840708a534c618084e709be033c20a85129a5f035c1834a5188aa282c2ef83a307421b7c5284d2d8a6234ae2d7862e9a5316c43184d2787ca0f9c20783929a4b040c4654d23801a060a0f0c1e1005d32ce0ac8d228173088405c49f784ba32ca287c21513ed142e285801d0a1d348e30d839880fb096c03e40b98c3602e25f7c26f17dd27de12b89f69893099c62442cb84ce0b2a690c1d90325347e21a83a89a3b099c3bc4d1b809600da68cc2e30c29345e28a8afe9a2b0c7458d4a3384a628ca689c2590455344616287769a1f00fc12b822a9a1b095c50f4d0b80ae3426140823a9a0f0b143024d0584f608da681ca870062233a680c31318d133fe24789fe980330043a84b4f8c962d3a67ec641168533ee22a886c92d325a41f04cf9896e120a67bc05704790d3614084b700ae2ba2193c573064d07061a4834d038207d267ac5a50c8633ce196863092f718f44bd4cf1842a092a677c6c911062c6a676c2d10c0933ae08f854099d3168431081cb0a95339e1be853e949b29343034ce58afa2232671c73f0a7d2bb610a8aec99c328543124cdf833a07d266ec12911ad336e13a85e499b315dc33b4cd78626053466ac74b0a95334e0a0818499a3160c3084ccf81820d22666c45b0a32271a665c623199303bc24a4cc788aa2682662c2d3198713dc3034cc1983a263a65fc09d055d32f612f824c98c707ac6314cbb90e61532575c4470b8516762ce8aea997331b41a44b9788562e5a4a5c71f1202252a4b8c97116ad327e64f877c996f0afc3024cb5884210ac2dd4cb38626229a658c387195532be0cf8346995b15c42dc8617056e0d1a655c5e3117b22f42a14ca981660aca653c2c50455329622d8b3c99470b3c1154c978ae6325a650c9a70a7d327e49a8c9d89da180a64dc53b0941326605984e4992f14fc64ac8a90f2a180a649c25514f5324639586d7114d2ea622d8b2f1875086610c8ba881330264018809a991f015c2414c8d85d20ab2247c5dd091d321e11d823701ae321a645c23719130b941738020990f06e40104b9b83822e6a642c8d90a91320e1418285001d320600783e298ff12ac23f4c7d8832036c0104c7b88be197a63cc2eb0c2531de30a861105da257263ac45710d131ce44082fb0c2931c62be89e898df192410585da98db18844a980e5038621ba5eecbdd09c131ae10a8a0a98d30854129824698cf1f043f387db164a1f62632ca9f0fe90e361ea838c8cb30e1c32c4c6383de2232158c0db019e0ac2193c255064d318628c861e98bf12dc0494c5d88120fda62dc9a30c4531660d5819298af0e1c4d04c5581a20db2628c0d5022d248e12c8215124519ce11c823d050604f2305c2cf0c150fbe1c483830ce50dee47783a107de0dea396cc530e5a2e2462a472d8a821cb46284c5596ba21bc0ae819f11152e260a58b890a95314e0998c51825a2222627c12f043208b2626c5530bf925ce4b988dc989718ec3184c3f800e30fa624c2b9042e29ea623c51f0c45148629089789887116c6214c4586fe150a621c5190929310633a8008987f0e6c1dc4c3d862e223261dc5190c4530e632085f681cf16bc296863681cb03940738622986f18dc2e28632986b0d1c30289350de930ce0e581bf068d30c620f8448985f0ba411e4c2d89da181a5abc45709da11ba165c2cb16ad30ae16582291853066c1a34c278b4a1952612c4ad0909308e21385489843078c19e4c1f83220ccc15a4c1d859e0c4c10a82530f421e9436686d90ce208a41238c1b82b63062399c4ed0a321ccc4e04c19859e0d1a60bc21504a60c44032824896fb0b345be49d384a60c2c4e94c158706197a609c62312a61492608c66913812b560a6839f15a9303e32585510bf930365c8886e98170c9412480f10c4530262008602980f0c9402f8248980b13fc24346eb85b619943754c03873e282a600c6df04950b6633286eb05b12ffe17182ac97fb075c10748bb84e222ea5fdc45708dd2fe61a580bf068d2fde06380c313e52fd625884a097e70c8c56e862097e30c4c1234bef826a27be4f785e497db041c08082b094972dac355813882c3053458d86d70db61cfc33687050e9a14fc0b083bd0a9615c40f3844314952fae09a88d697d312cc5f3c28d0bf12f960f8815c8eef1ddc11549db873e1b0437e89da97c71b8c270809d154927de22a803f13ee27fa07bc09b012e03dc08c4be18e561c844ff4bdf87120e0c4444bdd886e13925edc0ff066d2f6607d811894b30a1434ec05704710d1652c854c80fb0534031839f000e276c39287290cda1a7436f816100fa0d141264bd787420e8c4384bd585f20bec0104bd18c2618542c58a9c978f105c0104af18e561b5a513c8130616200247ec2af035a0ad2193c215132229ec0a6873d059e2364441854b0496091c0778326910f204c3eb8763857e2c923a3c5bb11fa1792376cbc70a7d1a1622386850e191b16302860305a60b441fe8b868d5f1d042a04673825e221a16ac2d50afe18121d8c2190e5507ce2b985950d5e) (ReplayFast.packedGroup 6 0xf641ea8395082a1a3454f8e7306620cbc4478e6a9ce739dc73985010c5e17bc73d8e69820639a272ec2b91cb939ee08c8337013639e671f807109b600da73bc4ff0caa39d63178e7383c639c619b8e6f81fe15a42734e6d858a0afc3ed4e6b95de00ba54fce091cc20f4420a84e906fa16941c9847d09fe365454f864317852a7e2d288c7153e0cdc69e8e6981fe00da733cb230f22203a54fc5550b4a0c240ed81d50bae387c3b78251153e1e4c7338bad8ffe215c5d687d49ccf181c15b823d0252150c45487830bca1ff435a880e953f1b6433585e50ffa2a7c3e94e61882a0e3a1cace09082a1a347308529072939867048e61020e135c732ce3f067d398670484150d1a0e561ca83d5093d0e5620a83950dca11dc7304e6391a608e26e2c1e31b8939862528e5f806a139a72ec7ff1022214c59287d49cb7178c72cc77d126a395e303884c9cab215c64b88509ca700b419f4e518c8e2cda727c82f1076331c42b4e4d9c7a22aa725cc89047938266b78e091c9a38f47268e4b1ade382401681e30666391c37283d50786120c01888e50a790c9e19388549c9b22ac7044e4b9c1239261808c988b6715442d94e478ade0aac2724e459ace2be657c802e9c1338246b7833f1ade3824721c87f005d38c626f84e10dca00cc7014e099c1235bc1be802d1c7e1b941f983d50786120c019803109c22394718853c9c83216470bce1710ad38c60288da103aa076c184832f0c5618447188129027e155c65587e90a861cfc6f14e098602382471f802f09be10fc1c9801f1afd38fe0f18b191afd38f60178437193138ee42c8e250bc938e64698a30977f085c5df4e37806a129a71ac03509c538ce3fe885901721fa2632cc650f9538c6028804f05fe06ec0104e2f9bf21fd44ff87aa9c5b085c15c829c9c570e644004e29805a0cda713c64f0bae15626a0cd410fb1389612c87ec9c4338842eb85ed0c9d388e14082389c430f4420784509c3f173c2aa8643027e0bfc0dd4e1d827e06ea70dc85f04a6203a70cc6490bad385e0f988509c2b268c7054e13803a007c1814e1187860e4256ac7d1103a1ee456a88369c1f0cd40174e0d9b661792705cb6d0c4122ee3fe87f311761eaa704c10701fe138a703ce05073220040f987fa9c0b0e643ff4e0387aa120a4c1c2171305380622a88349bff20ac22a88369bfb05343e74dfb9236185a6fcc7f508aa1fca6fbc3d50786127a6fac7a10c450d4e1aa83530bad37ce13e869c9be3178c4254def995621626f6c20d0c9e175a6f5c283046d37a63ea87eb01df085407743278fae0c9c3f64de78c2e184417186529bcb09ac10a89269bc71b5c3be85e30f762bb441c4de190ea202a6efc2ed004137760d2888c9ad732246b54305803a007c18248f3826a099c0af431b91e6152a18cc319063621ba5e4c4a3179212826edc2f90b1e184a471c4870072238a6ecc9f908da115c4194c6d8042234c6364dd7882a234a6eac06f094d374e2568c2500ae120c20a8a9d17aa374609d823e9b9f12b46474c2580ae309204fc09f1111373618083e29b9718ec2c64bbf858a341c5df829c9b9302c40174c4b8b5a312a6b4c4a91ad1371e01f87769b8b07542eb4dc3887e041c4644b93821a2e4a6e0c6ad0cf52e2e35a829d09d22e2a618c3b918620ef26dfc5a904021752568c28906d20dac1028ad09b7b064c2b74dbb866218c2636c053047130662e785c703752f1e5438c7f01ae2f1a5d5c4e109be02ac4cec3f30041067e16786f70f261e8460c834910ea27040cf8c6d01822eaa4cdc99b133a12ec2ae4967868e259c1144db98c962a226dbc4ab093d36d61758ade9b67099412f87ac8b1b26ec2c68dae9b6312d42a88a729b5f184c308850717a936b630a86110b1b16345ea494392861d7a6d5c647167d23de18588f69b5318f459f42e185c20b7c0104da78c2e369617682eb004132be31d8caf13760bac54e4caf8c7631da517c237145e08f2614c1a5195d2ade0d08c2883bb18c431981dd156d35ee1558d7a9b47169c2d4802e9b43012c67c4d9f834a0b626cec45510d1366e22c88729b3304dc2a081a50451365e2c1856e9b2b140427e802081a7034c34e4d93842e09ac43448d180ae23426c8c1b50281363e0db823c9b1b14bc0174d8b882e10642434d8990aa0c4c4064d87893a2c2247bc25f11ee1792468c69d047623446c2c1b501b60c0a572c1b9036e08fa4b5c05304fa08e221cc43909ce00d447d4963820e2b921a1c96b0a8503be12a814d026a150c39e874511b2220c35b86d30a961534123824b17120574114822d085203bc0ce834301861a0c4b14d838726007c0a04a15942a152a670c59519c225b26c0c4fd09c935fe6bd856e9afb16942b786311af7076c0c94d798a0614146bbcbd515c131ce63986109aeb036411c4d738c8e2c9a626c2890c9631325d8c105176135c621a83f69adf041c6b34d6d870e0eda6b5c0ab056535a61d3849e9a4715546914d6781fe13826b2c14d02a204e2619c445070a0eda47bc7870ce21dec441877d0dc624d415f821b0d6a32dc1638b1b053a0a6c20280bd0cee30cc09288f69ac7135426780ed0141358602780369abf16ac3174d5d830e06ea6adc103006d05e60bc800e9ab310b40e34d5780c61ea26aac31d0436093a6a9c3990fb135460f987e69a9f)) (q (ReplayFast.packedGroup 6 0x215c4288e550ae613a429f8483115201443ca8d070fd1180614f8e1f0ab20c9c1ea83d91a620f0c1e88aef1cee077429786011b2a235626b802f0ddb16c458c4601853e387c2ac83d507860f445778e771a6214bc19383d903ba0e2c30084830072013c01089a5064e1cfc365802f0b6207e40c681e502ce06ec6a382b711aa1bb468987ea8ddb15cc37648d59a261f9a300ce9709d211f446a8d9483bb14bc1be89b307260c0400f84e516de027401785b10ade061c69081dd03a2195442585e30efa24347468d831a8e05f41438601107620bc3f589450f7918062f1877d0dc61cfc72c853f1a7218041504e8d84f608ec744c129195534c614f8e1f1d1239042ac8d31071638c4274847d1b2a23547208e5910993a2614f855907a20f0c1938e889cb3178c3be89351d19235609d823d0476235415b82811cb23832746c9cd1d171fec52087e69d132bbc31b8e858b6238e62b484e7015e00ba710c5731a0d387e14f855a96e314fc4358d06963f04ec11b48bd847205d411e4395835a08f214fc3951cf21be445e8e850aaa10241c88e8109ca2ebc30b893d0a2a027415b8da30ade061c58f87f9063a2bfc5b8829e963f200442c88130bc6086c185877d0dc60a6245ec55f07860f541ca8e790df2334430b85c5117a0e2c5ea8e7292ef0c4c3f748bd9cf20e4c180801f09be13945d78b1e872b0df470f88bd12ee10544d98e85072a38e40948cab109537be038803692ef25dc5d786e507aa0fcc74283011c3e0df42418051072b0e641ca87fc92ef22f470f837d1c423a142aa820b003e10241c88e8109ca2dbc28a809d0906368c2b781871a42064c016853d095a00444bb812902fa09ec6a38def0ffa215c42c87e9063a2bfc1628b71053537be6a385e30efa1dec37189011bde3a0e57f87f89bdf200442d87ed058a0a824bbcdef19561ff42a1897715fd38866d1855f07860f5470f8e211c62120c5b783f50a7a394e01884a29c430e4c180801f09be139458fc56f006a064c251802d0a7922f670f837d117a10544d9847d1b2a0e3c74283d11c422c7c2b480af09ce041401b4b1f9c42193c05785d7035e06c401b823d00ba0e642d98b1f0ff938863278da30bae06a40fe8e52917b387c45e8e850aaa007c204839116de2ebc6d1856f0326120c01682011c4122f674188bd0ad22eba45ece830abe0f441ea8e1f1d1222f42414e8980520e4c00f8dec9d07368c741431b829a0c6a741c55f1c3e0f0c1ea83271d060e2c2418b6f07ea15b4748802f02aa00840fe81e49d0716cc1be830109be139428a809d006a128c74a8e891a8e2c143d0879f0d163a0c6fc48bd86fa01441cc87fd1a822c8c45e85e49ccf013c0104e1f9c3e1054346838f07a22bbc2d289b31b2a399c29784d7163200ba733c327186d387e2d2832710fe3a341e88e1f0c8618d42eb852f040600ba58fcd47163e2c843be877b0e7e1b2c4418e671a82150a733c24906161f143b887da9c3f0c9c61b85a50c623a342aa83d507b23a445ec8e9905220264733838b090600840198e1f0ada1392733c37d060215bc2728187013a212c73385e70efa1b8c6a38e8b07293a6674a8e9780a2120a74ac3930602007c70984e5027a3a4e019823c9d2300741c9804f09053a362d286e5071e0e44740855f0ade139400f8529030e02740198d7d0906190c2618e131c46212c2f1877d0dc63a32747c83b138e2082746cd470ff23a2e15082a31cda0c2c4084d47842a351a744c80110b21f5c418821b029a098c2f4877d0f061dec39f872b0e9a220c2a1845912b2152c123812d0cb610a418c4e87863a1ffa56ec21b063a2a9443c8c0b0332254c1648add11193a0e3718e6d15493a06372838f082a137a73fc7ff061a204273ec1350fd539e627f89b29c13080c2eb45b38ffe215c3ea881104c60c2c5d6438d9042215c41d839f1b662a5a19fc27f04710c9e7048415071a39ec19f829709d20c241be868d07260e3c27f8d9507a2155c0c78e790b66136c15982b7191237a41938a391c1516ce2b781e30b6610fc4c04e7b8aa20e3a737c1db03aa06ea44dc3331135385e220802e871b38247378e7b082a39f4742847d071a0cfc1be868d071e385c6ca82df1c77063c6544e1789fe36542808e7f1d023a0c184802903c62c6408c84db006e01c457482511d0e38ec2f28e169d0f1df43bd873f1202382c522c855148a216a740cd951d02078c58c84d7093d3a162aa838e9cfb156c7048e6f1b2a11f419f84151d0a0b7c1048e7d1c3b063c70e4e859c1210541c783d11cf639bc27f847d067e193c6e28e83867a040c05880369d030cf40818107094939fe6448e7d9c9606ac6544e7b9c120cfc20a868d071e0f4473cc335066600bc577c52d0b5e2bba729ce530add39de294849e9cdf26cc704438d88ee0e32735cd3f0fd539a606784e71ca70fd4017492784c6249a70ac0d901b608f254fc02b1ca5247e0f1862e8927124c40d4353923e27e219fce0906a6135c71f8107067e041c44d43959a8232aa1a9c3951c120df473083d507b20f444d9847d153e0d4c70a8e69067239ac1458b4306b2026270ace69067213fc2748309067e077c0ea8e6b0ab60a1c0be81291bde385472a43538aaa0d4c2d48e6f067d0d4e19c83530ede39ce1cc87f89cd739e419f4a9f9c1239844d9847d07a2) (ReplayFast.packedGroup 6 0xb325c4c61d14392d76291886f028e222a166c14d0599051e27b8bf70c0d00060008147074a1532248c3890afa14fa166c54d049a12440788524843309bc2c087530eae19fc02082190cad005609a826f0bca1df439f854307062fbc20187830e9a19b45c487870ce21dec4808b5d0b3e005418b82cc802b09bc34187530b02005439642cd985216043a987570d0619fc07282cd06912d7609a826f0bca1df439f8543070609bc2f287830e9a15242a5877b1202257c310842701e62d7276dc27504ee1e9a76cc051090d3b5e3088dfb0ca53b5610d8e2d13c603a44394ec784ca1ea2230c4b710c5000e00184608797129c1e584a08893016476343b98cce1c441dc43bb858a085c14d43b987720eec1fd84489da704344464ed19932159c1594d898c46187c2ca8d889d9f014c14a4ecd9b2a1382765c52d1abd3b2615784d9186d3b1e6ca84869d8b00c42424ec3816622ac47e82af09ce365406d840b0a2531b613e8c6c9d83347c2534ebf88fe121c02b84c28d8723f46ca41f78d061b0c0fb4d3b803e34ea75ecbc3004137963ea8857102237943f54ebb84fe1db2118c8d30375024e04982309d730c745134ea1829a1f22193c13b0475024e75083270126365405988fc9d6f3654297852d11a926be32389ae9d6b1fc43e38a9110053ace42687f91a96202a4b0c9610ef53ac615681d106d127664ec87b082d307fc1b3816903c93abe0aa81e49d5b1f7c09a87c89d5711544e34ea984be098c3e24ea7886210fc2eb4ea58c7e2a32750c093064e3a8464c8a5f89ba297a751c52f0166307c71e4ea19156024a74fc5a50c6d3a6e10685d69c1316b43218e089d330bac30b4e7d8fae03bc3f64e7b82ce0792724ce7d0fa92ae66448ab91c951d9601a84a2846326cc11843d199d22232118ce4901270df4049823107a217fc73c86110c2e191432382b70eca2a641c7855718ce0e6471ac0ef0f851d9604983d11cf218442f6861717aa10243b28b6f01c11d961e88e790126185c5ea84090c2217bc1c8855716de1db21e8c09307a208c43b285511cf61b9400f841510a612ac26f8baf0a7a00b42d38dbc8a7300b429c476581260f4411887650dca0e3c00f841510a612ac0c9c4df175e064a429cb6f09051d9611880930aae381c3b283d10126155c13f876e8ecb08c404985570eca38d442987d510223a362ca8cd69c6b1d94708c1f310911d963b2885a9a3b229c51686d687a3024c1c8855107aa384418089b304620f4426f4a1993c61f1205ccd470ff202e43f387c10f5205342ca8261063a285c43c4945943a1f02443c25b14311d96400888710a90c1671a84a0846308c4049863916d226cc3084231864e024c18287651a3a08c2490cd430fb124264a286308ecb1b941c78e81082a14bc2968b6f005e120c2d885ed0c6108c61938093060a24843b2837d0aae08c474d87fe8463024c2ab8327060a24843b2837d046213a44848d410ff634e43ec87ef129e21ac305490998ca1e4c3668c970fa220343af87e68463155c1ea89210eca0df4241803912121f0c6a087fb0fb21fbc4a782cf04ce08c2484ce8d0fa2203448487e69d1b39ac2b98b70924318fc61b86310a5e14b449047658eca1b941c7855d082a384c1418b6f04711d96426855706fa1d9474c84e9192e1f44746880c9d3b2f0435a47658f861fec69c87ef0a7e1cfc3b289fd0b2618c42f7876e9d330f5474b4d1d8c82291256acad50fcd2ff6364896191062a42182c327012626cc1c983910602007400f83d50aa2155c68e864112c218cc31883050a5e2ff41b4836d0516045a68ec7f91d3234744244e9b8faa20443f58909826a24243af4d1d909a1f3c3f28d1d10153a66709801f16de19ca74acc651099397672e88109d232a443e44e8d8d6a1e4c36c8a909a97352c35a4e598efa24d46324e558d6a265c52a4e41900a331c4034a91829a2a4270fc5e30efa24d44268d139a26181a632c6071cda31943ec4b8f971e20c26f1c79d0c3d37064058a550ff1360e02a84829aaf2b743fc4d3181d6028a690c011052605f214cc77d0dc61fe4405830b04360a620c4c2a103120a72052c0a50041344e3f282c50ff1319616787ee948b18cc522863098ab1fd4403830b18c92ede41289c710292bbe06b8c54948b16c444e49458b6200ba064c36906da0a1c06448bb91761f62478cdc102710a7e38b80c51341077659c85e28127077473c829f01262ebc1f986171236184432981dd1cf2024c5d783010dca0f54070852f176d0f0e41e883114021efa049c1dd1cf20a7c193855907aa0f641e180930c2e0e2c07086111c620adc6fd8bd5007200cc06b865305fa2f742948629036206b46a388f10ffa1fa44078e1b1b420c2c11586cb1bc523c66d0802f1b6607942f581430efa1dec36588831b6608ac1258d570fc1024e73c83930602007426f84e516de00d428a83d1013a14b4294802f0b6215bc30b88f1030e0adc08c80931096178c3bd871f0efa1b8c4a28e2e934b0c2c402494584360a82300c2950ed9077614f837d1a6214540ee8e410bc61df43bd86010e7e2404522879d8b2a2bfc3fd46018efa1dec39f89010c3e29121e8c9b307260c0400f84e5175e00d425181938f3a14f42b7802d0325077670f829f0ab20f541e18e771a620f4457783d9064e0df40ee86010ffa)))) (q (q (q (ReplayFast.packedGroup 6 0x37b4410882f077a1fac1c38cb1026e04bc00484050b021d4c3ab8b6b053d37b62aa85e30efa1dec40d8829181224d4486873f070e32c448881a30fca330c097867716d61a24113847097ef21345fb80f51c4e29bc2f1877d0ef624044148623181224d439f89110afe37b25fbc84d01ea0004713882914de32c42f181290efa1e0c3bd873f0e9a24044888ce90c4615fc5fb880b1a0b0b746824e278002155440d49df82a6152a020c47508da01044ef40f581ea212a5b9c5871df9269e2bf8b72877b269c69040f581ea2b8c2c385710a2a00042aa83bd1b2a3b3426f80cb133b1b9424343bd8bc61df439f881b122220a207ac84d0bc60ef407a85150efa24d47138d1309d22672713c0f50a2a389c4cec4e109be02a44ce429f853e19fa713c00101ea1df449a851509d2181c15b8e2707e600840bac0d902ea3852713c4e7006622f20bac1750471372635a8e411b922b761c3880481eb213428a80f5012619f41de80f5000213a456e85e30efa24d46894ce384b21f9256ec4e90276178c3be89350463282451840f5877a145442680010aaa178c3bd888312021df437189351a7608c427084df013a00d468f8d470d12129c6fc8e0101ea302456e475590f21fe2118cd3b0002081c00f85550276138426f80af07ea368c57c8451031a08c47134009904220bc3f583871962178c4d0812f0efa1e0c22c865f16d6243467187050eaa19d423a8581007e00226e4c7f10d6a200a1dec515000215541de85710b0e0b342f1877d0e7e24d469085710c0613a45d54d219042244441743bd800215541de8515059a3bf4103818f003e02cc7618ca909ce0b7c0da83f50c9e11446e28d5b0096055c69043bd8a2a0ef45d585151b920644780851307e62602780c0d90156139c1fa8d5b9d86356c0174dc98a2a3c046e485129e0302ac06d82b29dff008464480d9047d35d66ba80209b930fcc2b785a70b5237242734d6b9ad600821decd3b1155002600483ff07793bf61728207031e3bee09d81ba9da332247684ef9842a1a2a77bc0b31d86250415a852b15693bb62cf83a30a910006000884a9c070ca4195802e9aaf1b5c548486b974a21ac5ae42cd9b2a2eaa000c55f00021e6c16684ff0b06024c30b8219090e035c01082eb1ce530f63ec8bef0f85240e6ca844900b2380a166c55f00021e6c1668c3d0bc60e643cd89030ef6240431183090ff20b847774c3d9206178c3bd89010c460c2461e8e8292071f3c4818b6519db1dec4808b89931e202a481c5e30ef6240431183091de2202c48187f8859b157c00082cd0f3716141f9844f071613f420d42cd8002145416685871b2a3b3442e89a7144a121a166c7cf1346178c049855f00021e0c3a68ced059a2e2473987830e9a3bac3be877b1106118476c84e91b2a065442689530dc624d460486070f6e09e43fc82c9111621bc0768d56859b3bb417085150f360b345d58e1d84123872166c2e1059933b64058093000233b418982750cd63bdc1cc8e05033e1f6277bced909d21df442689351deb1ad43fc4ced8efa24d418980010a2a18842c9879b115613a416682b70c0e37923cdc515191222ac166cd95031e33b42b74001859a00043cd87ce9d27107c2a44ced89b60aca3cdc79b19d939262c183f3089e140c20d4ddf87e6113c20d42439dde36d46ef421997aa185a000c7cf000220a200ac7eb1c9226446cc854307060862000c263002a0b342af85e512be1df43bd859f0e7e240438f8a250c46090c40580011d260fe42c283f3089e106c27484d9109a1dec480862306121df439f8935174a181c15b82af1de71fe41648b4a9d271dec480862306120ebc779883b0a4e14ac0178ef51c0a0b8456640018abe0ebc16685e50ef6240431183090efa1cfc5128ef7003e16141f9844f083613a4273813d00023b0c74340018bca1dec38f877d12be167c4808623048624d40008607056e3a4c3f24ef78abe0ebc1668015101617943bd871f12be167c480862304863bcc4264ef5861230f47434ef38ef6240431183090efa1cfc49a8c09174a00043f28c3d1bdb1fe45a5857b89ee15ea00ac2cd0abe20a41a0864f19b609d42da895f002a164c00f858507e6113c6f685d71d7b07442b74e7f95c63af261ec8d31cfe21ea00ac3410efa1cfc3bd89010c4630f45d280149de33224777c2af1cff0ab40558ee6987b0d043c1874d1dd61df43bd890112f2188c5fb80159cfe00543f54bf7926a302461e42cd859a1f3c13185e51052160c2da8bf719db26c44054bf78bfe00543f28ced0ef624044a98bf699db0c2418687f912fa36d444a4bf78f061d34775877b1106131c5fb42cd859a1f3a5aec57f19d90b362f18263109a20a43be873f174a1e0c3a68eeb0ef6220c48084c716ba254c1664eed8b262872775c14b0b42152a73fc3091cfe322415682af031e04f442e823c9c9f20bc1c48e4f1dd3101429f4ee7831e0082772c5710a81333e3c386710efa24d41698ccf0c0d302649a873f0afa302429f40018efa1cfc2488ba50f061d3449a81351986150c445867b07061bfc000865e96bb1df439f84910ef624043c1874d19d224d4486861d01e615242138b5d0a493b8e44a8baa9dc30fcc20d4edf8806180a661c2d7198528961be8a2501253b760d5813c84872e0c1218d9c987b331461e4bf784ea) (ReplayFast.packedGroup 6 0x1df439f8192821f1d343b485990a9606fc2de40018002213a071c0e3021d0006000884a87df220428283c7912618520c9c54107de14fa000c0010ab20ebc6eb8f05032615c444080b70fca198c2f185950efa1e0c39f87690e9a150429f85bb12de04dc1fd841f170d07164d482710f59064e6eb8001038a0f1c23a801f07e6379c0c944758002375c0e28ed6878f07140498dd70002156423a8dfb07e63b8427283c707b61d9223ac0011bae07143298610838b375c44a850309fe13a40e28f050002156c45d891b040a11d471d89c58bc61dec4dcc9010b2a1d5223ac7e70f7220ac1388a49007e27143be85dd121a1b2c121847502520fbc0dd89d5031e1fea45dc0011e0a375c27f865312d22e442ca81c50c2638346a382b70ef626e445d49698a0636943094433912a1834102836887ab07640ab41c5838a212a17bcb2b1681071633180010ab615646eb81c5050e003478282f707b612dc1ea84b10bc61e0c3b4874d12da050c4b485710866246c2818ee08867178c3c1874d12da050c3be84330c2d25a62ca8aa713e110ce1438895040a05f45818829106a1f94654845516561fe217bc0010ab2375c0e2843305c6246c17a82f70a060fcc049841b078e064c3b284e48867198c000855b0ab2003421985711e1110ce21986171bad10ce33180010ab615646eb81c5050e00347828503112a162c10285e30efa1e0c39f874d12da25a40a18d3308a605f42198b030add198e000884886f312dc23f41c59e0a375c0008aaf10a2203c65c82b70ca607144498f0a838b16543f487fd061a085c52a87a10f3e1b34509868b0dc625b44b78379053604940e286630d7e065c5194f0b9b4a140c3084cb98002375c3298cb91102141430a4cb98c26375a557cdd71e1a3c4465c8571112600042ac855b1e16178c2ca800d0f061da43a685bd12da3c4c5574cb98002194c65c86111bad3c560da81b102f93c4e2ca82510bca1dec48087549e233c3465c8f051bae000440687e704d617943be873f144a194c30888811126035c2438b909e1f0fcc6d24f0d9972375c00086530c293c2e09489f0972320343f38b9105721fea784c5e30b2a1df43c1873f0ed21d342dd844312d31654512896899733c146eb80010ab2156c27f88951e123c2c15b82eb03623c3412885e50ef6240465c87549e1b00340be8b91028623fc4b64cb98b2a2e4640687e710561fec13585e3061a085c3be877b0f0e090c39589010ce204bc5c88cb901e93c2e0008dd70ca614145704f098002375c32988950a0a06d45704f059bae00042ad8f0b10a216547828f0904f60bcc11b82f30c2e15c409485410e7a240417986170b1622042c48ae710f21ff2785cdd71e0a0bcc000855b04f63c2430b857113e204a411b4ae781562b9c6b54f0984f60bcc58f88949e0f185c711805311013c166eb80010ca635e2781c309191935e66bc8c729baf375c42744f795ca3652232c9350c0a180c0d080c70802119427c41398cf6048c356813888cb24d43028603034213dc16c84650ced375e000884903e6213239acc251c82375c6f944fb80321cd427d4f0184b2275a77ec7ab0f5a1ad43de4ef3905607cc4174ed1906e07cc41d4d31842e0b1446e812f032e062469883ba9d0f175c0e3856e9c8312dc6474e2784ca1efa1bdc72b043e1cfc24884f70cee1c1c232837b0cad11961c184650e56087c32b40018002213a6f6c1db055d35863a886df04992fde0c582ac8eaf13fc668446995c616a458c42438e7e1b2c234872a801309ec09d817c8003212c000800904861d5a2c0c89509b232c2121cbf70b02178c3bd89010b06024c311830904860fcc20d85cd0c2118666d286188b03225426c85e30ef624042c08cb185d630360c782b28eaf00043ab80088e2f089c38b4bf78bc62d2e3bd89011d051d5e2f1877b120203042c0c9b1160903265dc880a8003212c00480c90001070604e8e2c81eb0ae413583468193145406485830126072a064c5550b06024c0e085550192178c3c1874d01ea0a8e40d829f930e20d2064c55509d2032440d8829070e331a0e0c5150382072e27f867c8383178c3c1874d0ef6240424484c7019203d431085490a9603cc0e584270a4903d628a84df07e60fd422885830432138404e85e301821df437185930c3a02bc3fc87e5005e38b41008e19101503262f1881b0a2a03043c1874d0ef6240427480c90c4215242a580f30396109c07a83871962268408f8c0c81eb21e43f940c9912a081c2748583098e187421585a10bc61df437187f9105214941c38cb101da268409485dd053a0a8c15b8d5c81833b8c1758e3a811f03040e040099096268c04780f50012178c3be80c90efa1cfc3118a251db23a1c4bc87f9053e1f92064c62312f23a1c6ca819509d224d46048ef30c0d023e4d18581001203d400085e30efa1cfc512861f0c46164c18480b31d863bdc47e82af0a723654726808f020a3584183408f8aaa082c064847f09860a1c1708367011e121a064c58507e6360420d856f055217340644581801200045b985811b2a1d4e1f98c988b032dcc6ca8ef11ad6008415584491da2024a004c00910950ef614087ba801300045fb8008853f085c162877d0ef624d436586e31812240452089a70c462e9c5a586bb018a02f4117812f031100262aa81590b6a)) (q (ReplayFast.packedGroup 6 0x18ec10f4167822e00042d2816719f1087e1998cb882cf059c10f84bd1af602ac22482b4897b2bf4156844983221d9210fc333066a18ac7268afd037b02cc5348ca8802b00044ec801482e333d40004015822e00042248015112a1be200ac11716ca12f43bd8883164600042d284c7002a35f431883090ff22c6c0b88ea0802b000408b855f097a130422480931bbe00842d285b50b9e02dc30d80a910fe1394270852f0a5218ac017856d16462d943be8835037a1e0c3a686cb0e7e131c0f281430ff2152c2a684290b460e843ae86a10d76196c10f8663105e1f5472780148cc71fe437186cb126a39b43028d9d0afe34c43ef46198efa24d474a45c989d21722260c4e9022e2d943be8935097a13022e4cb650efa24d4260cc650b6512f608b84490abe024c00084bd0c76392444a8618897b045c22480010b4a13046bd80ab097a14b42e48001097a14bc296862b156a0ad2260c0010b4a2bf42608cf88b93230431844c18002169426083f30ade198c76444c18002008405584bd0c563bba25ec001186e24fc4604449800216940bb84490c763b2c31786310a5e12f426b86f8897b38fc0174449800205dc2d2813f05fe1124765862f0c6214bc737802e8893000469d817705fe04fc60c818d113a0b9e7228c3682ef00040b3c5a5031e15bc1fa88c114be30da08bc167022e2b8c2c3836d12062cea08bc00102ce169404981770bc60db417386431682045c6ca8d7b1759045e13d836d02760bbc492823f00ae045a1b6c01b08910b9e049800105ce0fcc27e8b7485cf008476c813b16e616943bd8883117613a417382b7035a15bc26b84db00a200dc74f8d0900ba0c246d9893913d61ffa173c13b146105de0498167000216942af879b08c20b9c00d81770c862d0446982091786045c2268a8306d90b9e481802082ef059c049855f08c205d614a876e82cf00040b385c702ea16944d44175800222ec2d281670b8e35f42f1877d126a1cfc571857105ce155425e81751036348430282b7009a35f441a862f0a2a14bc501805d02ee046c1c9c0a901b905de1408177012d05d60ba8ae282ef05dc11f42e7800222ec2d281670b8e161457185c90ae2157c1738cdb1afa178c6b3800f09820e4c1f0887f0759336e45d84e901b2036c66d82389afb14a43174d6780a61df43bd89350e3e02a401b84e100ba01ac28a88350b6612545c18df9196e201266dc251190f17943be89350c0616ca173c5850b0e2b8c173813d190e3b3c11e4bad972200825a0c3310a5e18d20b3c00102ce27662d2864313533b2c32189619b7611d65418630871b0e1c40d41718b6617943be8935106a1dec38f87830e9a1b8c3c281710ff20dec10d819882e316cc2f2877d126a2aba0b3cb41071a05c400085a510fe11d42aa804d0152138427280370a5e14a42b6802f04023a1c31581e502ce26a4038447588ea01343004475803604f42af800100a611d43b6823d04a203342f184e1006e1df43c1877b0a2a01743a688830e3e31545c184950f9217743ba438d968205c40498001071a00841f98ee10b9a35f21c6c001117625842f187850ef61c7c44187830e9a1df449a8b4102e216942638195175a21fc2aa813b040e0ea42628e7719b630dc28a852f005e06340f281bb028636cc71782b7071a181c41a837b0436276266dc195098e336c0178e6f056e20a42f187850ef61c7c3c1874d0efa396c41a837b10992eb62af800f000216940ca88bb0bc61df45a081710126359c18484c7161a383414a87830ef61e143b6874d11061c7c01984e10a2a14a47178c55175a3a444024d67800230dc3188ab1160e17345244cdb8a5e359a4b0cb4102e2000445d896119b6008418183f316de388a66dc13b135125865a08dd7100a1fcc3e4896119b5375e04981710abe377c01081951682000445d855f0bc61e143bd871f11061e0c3a6877d126a131c23a80490eda094462a8dd70b652eb649a8bad1baf2abc1bdc45506f61fe25a0c17100022d0400e80ab1de2307c19a8e4c968305c40008d7b16e62d026bdc0930b4a00841f98ee11c8e17343184b4182e2024c2af8ddf00422a9e6448e3a82e3000445d85a502e234ec3218b411af6036c06a8925154d372609e823e9af734ec5c8851296830cb431a84d910f522ee31d8d7882e313a40008171105e201445d855f0bc61df449a86b516821fca67cca8d0c6232e67658e0e82e3000445d855f02e22d040ba8d3b0bc61dec38f877d126a243427485a50a260fcc6bf8c371562145426c8e2f161200dc01c89f31b9220ea5a0cb4102eb036c0ba4b419a76169428983f30ade06443b283350cc63b2c017417182e2036406d8e2282e30a0469d85a50a260fcc208856f02e226a60248d0882e305c40bb85d70cc630dc5588bd9097a026245dcd3b0aaa22ec4d48aa71a7600042898b4117230fcc6be49a98aaa34ec000813d13522d0400e82951dfd2d062e68555001e34ec04980010b4a144c1f9856f0cc630dc5588b07149313041f048bb8aaa22ec5244aaf9dea202a524cd3b14922a9e09e8e14949334ec181813d009208f245dc0010aaa34ec09e88bb1353385469d85a50a26113c5468e9a9177155469d813d0002169470a851307e615bc0c886630ecb039c6c68c368cc718ac6bd84e688eb14a403583ca837f015467c41938bc6) (ReplayFast.packedGroup 6 0x23224c5c0f50d76157425783cb093e34942f780310ed915a635d8401909207cc4274213870e208a0aac55d01ea12bc24f83a70796397c2008155006215a42b68ebb0672079410981af036208f227dc455070e261c4c587490aee15d427d49d9909a2ad435d80f50ff2213c447883510521154424880b0ae627625a1c7d10eca355c406488f8c8218cc317832f0662223a55ace110d7703d44c9884f01ea154455a8b451686154c2a887f9106a206c3e7839f0d76202a5b2c2850edd2d0e07a8551156a2d145a1881a968b12ac5344b4396861fe2516ca2d0e912d0e07a864b156a154c5a188350f9e0e7c3db831d029a278403182611ac12d063e588070fc2099c10b8a10964f1bf43604b2384fe234c4ba4161870e05824bac387047208dc01c812912e92ad607a8ab515fb1fe42a8881b0aa61a063e7883510520e7c22a8680956b03d44c985530aa22bf453485f31ce62ad468f84e709be033c69d8303027a08da534ca6909412bf607a89930aa61544739827f156a347c27384df1a7604f4019823a956b129c71b8e5f09c200c41f9851301b608e20b0c007063a09840b044fb921a13ec4fc4a83863a1fca27dc4fb08e129a624f8d1f1cbd1b0e3ff88210faa1b0c4084a4989fe2a8a27dc0c509f51a0610d868113c1291e05784e093b332dc4d4cb450f2503d607a884a927307ac2cc8a3a924b203454887d0920709dc3d44465836a033401040f5802a156c00080f50b6216bc71c4401879601bc01740f588ca000407a81938c7a2c9a0bdc4011dd103d60008465120600542ac817b0002119400a85590bc61e1c338877b11061df437186cb1206351c42f8925127226a407a84e1013a0a7415b86170ae2220405b81930fbe36743f041939c5a064c40240f5912a162c07a49a9927226941858d9d100d03d631786370c1e0c2407a49398fe636743fa49259a8e249207ac0f5100a1f6c40382171b3903d63f28217139e0ae407a81290536079c6ae417b927205ec26f83f30ac608620bdcd7900022254281860d0c1e04ec04989a90056114c1d6823d046e01240bd8a48935304ec31b8e6f066d24e66bc83cb156234f401a84e109ce158c44a860f027639ba492c3cb148e2ac2481c4ff02e123560dc823c919700ac7144439887a10e2232c465109922ee465863288cb000400a84650c6618bc0f185af005e0cc407f84e109d222ec2f148cb83c6045c4658439005d22ee3be89351113180c3038d390ae60afc4064465909a00542f1877d126a1cfc32a8341098e1fe44248573129e341c232853e86e70dcc2a4477384f6398a3b2cdff0a891d7620c84de8df316b419786348d870e7c35dca91116a2782350c3351d85163e44a858f18f1198e44e833308923a8a2e7c62d0b93076c6cb84d719a10b9e31d82e68b03086c1628c92802b0054425448182761db223ac77b11061e0c3a6877d04c6053410d87728893136436142458a9a091434443db904a261c40a4385805600b42d583370c690dee2948d7d1d9630dc2d6802f022f14a408180ff022e139a0b3c2b904d6085c471411787963b0200ac0010b4a00542e38ae3022e00045a081670a5a11d20b3cb410c6a0cbc7348e42822f000400a85c7022e2b8c0558c1f0b4a2274317411782ce00542c18571022e178c3be89350e7e1fe410f85b30aaa34820b3c167002a2b8c05b80010b4a171c6be85830ae2045c0b8851506f615545b2877d126a30f410f85b286f7178c3be877b0e7e1b2c38f817710221ffc41087eb1d1e20ec4f8853f04d6085c6cc845d025e0e1444441778efa24d40bb821f9cda18120bbc77d126a1f6443a87ee82e338c433e4167802a2b8c2c18571022e13a428085e30efa1cfc49a81670aaa2c8c643416798ca348200ac16702e200042d281670c862d0400a809306f605dc43f821f005e38241ed847e843f000432185a50abe112410585d682ef0004321837b0b4a2d042808d951cfe112422688d516822a0c31a4167802a05dc3ab81670002045c00a8177043e3adc297852d06f6169404985810aaa00bc09f82ff0b9212045d645c985fe169473786308b03157c22885d709830804017421f80020b9c0bbc0150126045c00085a50c7617340b382ff02ee157c260852d0a5e18ac75b8ee1005e087c010804f090d087e2e7821f031a39ea260c015012619f4000863b109a045c0b384e91cb2178a25ec9230fb105de000863b022e059c17f8015012615540bb852d0a5e04fc75b802f0f36087c01084818152013c24080dd096e046a10fc18d183105de00a80930cfa000431d811702ce15542e44167802a00040bb8d951d462eaa00ac0010b4a00542aa8167043e190c10585d706f61126173852d08a10dee00e801f1759087e00085a5043e059c00a855505ce14b4297802f0402175c7438451031a2e42173c5a50c5d087e0b380150aaa045c00084c70c76178c3be87830ef61e1449a874d0e3e206c10f8c370a2a14a441a82e718ca1fe473686050afe0dec41442e79d5620ba10fc0010c56045c00a855502ce18ec2e7821f0b9a024c77085e30efa206c365873f05fe0b9c0ed84e110be02a401081bb02521fe422488d7105d112646e87e4843f0c242f1877b1106169469d8d7f07e6136c01080d9006e017442f8d470491059e0008cf5000216940b3863b043e18d42c086f8843f))) (q (q (ReplayFast.packedGroup 6 0x78c6b98e70935f2b0441247718c5e18cc76585ad0ee10dde4d787ef0ff61f0c167814d03e20dda4d7ca65043d259e14685fc928b03b412e87a892430f9c1d6843d119618da487c7790f6d23a62c9862e918b0afc30287930db21de610d825d13c903b612982570f59000e076888f000511963ef882b0ef21f22001c84d0006119414188c50ff223264c5884888cb000c46287f91092202c2b98cb70f261d044a7812908ca08dc11d8e13009a144c2704003918a000c46488e9105209443fc88491a8e1f943db85731a6d23a6462800309660a34250805d1431000e47480cb118a288453484b300061fe4424880b1a8e1f943db8e6d0ae609a46e3400391d2122446284c70fe620143ef882b0ae621dc10b800291d32314464c8291092202c6a388350fca11545cf8876918b264c0764771895e00bc07f81031d82139a076c0ed080119765c087a0860715cc10b82571a2105565a3861e81db03b40aa8303109a20a43fc884f10160c3415f865d0fca351c1cc8521051a1eda32ec84f10160a0c3e78a9117c61b5a193c68b033d0c0e076832706051486134803f090319740cf4303909e0554405884d0ff220a441a845506061f946a38b2b0d161e7c3c98dc10a422ee46f08cc516ba16842918ce48607213c0aa80cb09020c0c2fd4481905220d422a880b0ff21edc10d872b0dae27da181c155105220d422a80ed0976206c4ba84e1019a0c0c02484810475119601982390476384c2324327819617ec2578b7482ab05541938251051221343fc884f0fca1f3c6fe8771063a33ba193c0cb11d103b6193864b09d2131c42688290ff2213c4058eb3155e0afc1868e5508561e4c3c685a10dc2086c14e868b01da115429248bb851a17ea459c5dd116608e22c0c89710410c9e065832709d217dc2c085f50966122426387f904a22134427880b1d661edc5578e55043610ac3c985a10db2301c2924681870e25122c0c84d10521fe441a8aaf08aa26a22b0c4190ac10c9e065832704160a242c080db01aa0dc22c0cae30a26158620885da864f39cc0aac0cb11d503d63fc86811035032e07a832702aa2da427f85ed0906138423f80cb1102024a0aac32701ea055453a86390c66078c2c985ff098e16042ab85531192274419b80ff0ac213a44b38837103a20ac1c38987144627e22c0c921064e03d40aa8a750c7218cc0f189af0aba22ec4e88d47066e03fc492856109d2141457082b70b02319c25d87f91392201c40287c50f5a04d422a890e8b030c9c07a815513a218e43198a7503c60cdc07f85810ac318e453a86110ac2138a2c0c0f5064e055431c85f904a224844d789d114ea157445d89250c66232c6a383090b26140c282845315c20eb473c82b707c2319c00288c50f8635042c087ee918b319c49288c513932c943e748c58f8a053409a815f118a2872492c7d10ff61f9c40689c9124927466438154935f0c9c17381549243055419380f5086718e46bc415582aa0c9c07a89d11242155c2a98b7514d217cc2f684b3002210cc424884f0b2a1fe43f287b710160c744d749a58fe61f7c40289a50f6226be43c82b9119910ce44a8503135e246c10281b7086605f41b88a9f01f21c724e8c32701ea24842ab8553109217fc263884f0b2a259e41484fb903613ec41a4945976611b2490ce7302ab0c9c07a81550aae248445ac15907b722d4110884f0ff2165443c87a114260f6c2a5881b0e820e1c46b853f0346047c10d8a4b0d15248607a82830aae0c9c5ba8503112a2f5458f48b58d762122398cee10431055607a83270d7605546b987310eef213c3e78e8d10151cc65a187fa8d7719146ed88951b5916060f8896686ef1cc4634432781ea276419384ab119e30f44648df71d890c9e07a83270d760ddc2ab8e070b021fac4478c928b031aec19380f506ee155c4ec8e07096a27442b98d471242160469f821f1cda1e4c3a08a25132212143e2803904a61dda2c0c5811a8e03d43208cfd14da18cc3178251061205c42c984e9116a0b1453d86090f4e1e4c36c8aec916b351c3e08945116a22924e8c7fb106e1f443f38135042e27443208cfd14da18cc3dc8251061234724e8c135101a099c62489d112e50dde1bb884c96930eac22049d189d215c4049847e86ef32e407a89d9187a1aec2ae8463064e131c2b98d4713a21fd43f082c50c0a000e3c987410d16253c29f8377025e000a4e8c7f91a8e15cc4e8821f0f261e543c686d914261a2c08786e108ba2d244c385490a961f7440183a319b70c2c76a4b498f261d044a7878d0dc2164c31b83090fca0eec0978137169127463208cfd051218cc31780110662164c0b88c5109d236543c082050f260dc450989d11e2932e635d884893b30c9c35d80f5187a27644648557079612bc02e849f1a4a19047358a19192739743ff4a199cd6351c49088490ae6087c3c987410db2264450c48c9919203d22c0c7e10b021f2a643c88f01e931e66a3868a987b1aec2004b7589c2137c68f8e3688031004426459183be055a2b4c4190b210c9e5ba856901ea155c74080f505063b6402883271b29306613f8a6c96eb15a435d855d16ea024c1c58bc38b222eb60dc8b91836e28c25bac6bb01ea157425a8ab580a212124c5c7cf0ec6202a2b4c84d13b215a407a898b0aae232653485ed022f18cc31781171a5a) (ReplayFast.packedGroup 6 0x2b9c4ec8afd097e37ac07d8c8b0072113c1eb82b7000a16141f98ee109ce13a428a8b35100a20c44d787b1062609744a4869500f52dd6408885b19ae1f5259ec4e910522cd64f987190f26395a4ecc0b300562b9c57e82351952258c4ec4afd816600dc5848af295cf01240348036958b11544144433958a06d42f080f50866227a562c5e101ea06d42008abb85d238ec44a897d0b122b9a549c3f3191127660598bab1d86139c15283f31ae925a642a80e7117519d64ec8c7682630e842a4400b8cea19dc005813102c522d63e482671d4208545f841b58fca202c41a8829036a22d442789690f420c4c705496988aa3be245ac8b50bc203d4487c63907df0fbc4b48610916b06d445a840091771a8401748b5836a178407a889f8b1e221e350802f10ab02cc60f46a18a5e1a823b2c4bb0d83155c45d458f8a5a039c1fa85af10fa139c69d8569055615ba287ca130db2085460b868b08ba2f5c32f85490b2e1a1a0dac5e101ea06d4193c6450b1e31da0dac7e5109a20d441481b5109e115440582150626094c19341d38aa22aea0dac5e101ea0606752863f1d9636344c941559de620c207ac0f5109503ee0c2818103a6055a07ac0f5036a03ec3fc88350a1e000c36085151052115442788490b2a0552360cafd11d5198610d8c0281f7000c28a87d90fc21f7c22a80fb0fce143c54987ec8a1f2cf400140fb8cc20e642a9850e81eb1fe40da882901ea2b140018515113e1b043f0883d100e20dc6c487a10db22a443e5890f01f622d2360c1b510522b1400185150d82213c40587cf1bfa086c44346c1836a000c41480f5158a14543b2884f121e086c07d86c08ecb21546c487650f3d2b1644f86391af21f92504c28315891b764ff86dd0ef1227e00180f50a2a227a464c90d126a1cac50488b2913f2134464883508aa086c44f48c9919220d43f2895709761154528c5bf0f6d03d600180f50a2a251410d883508aa1a2c3d08b348b9f2d1c57f45bf84362f8207ac0030a5a14bc31f80f5005e173c2df40f58c7e000c29785150fca2a2c52880f48d871b0c41d4a518c7e15442fb82510b4a18c4184833703aa174c2b88b751076086c5284b7595ea1e4c4d486d908aa315257accb7101506d60da884a8bfb0a242ab85fc92cf154c4b34ad79df21e82549c5950c3e31e43d046c188aa1b0439586fd0f3e3aac4018bb91045143e325828904162bd429e810715ad0bde2ec8a930ba506d65ba81b5106a1fe44148b3d0a1e145422a884905ee213a59ec52f0a5a19040178ac3865e34a2287c50f0ff1272659e87208a1f08844e4850e93ef0a2c25d8c0e93930a2c32586610732082c2a98af50a7a041c5c2450f9362145441488350f6e2134162850e8cc314b4297802f065e16fe31f85ad0c6106d60da87f889f72ff43af41b5836a20a427d85be81f712ec0068557162a14f408280fb158516fe42788490b2a27da27dcb75036a20a42df85150cc213ec41a495188ce08aa27dc80b098e0ae4426863910922724563881b09f60c2c12983871d56225c390872909d21cfc3388cad0a7d19865ba85bf1052145442688350c7219843d688a18a1e254445046618f6e0ae428745c984a628cc115812f0cc106d63fc8b750b7e172411081b5109917265ba85bf0b912d0640b82b91681172631f852f0a5a213401785ad0b92312a624c2b9042e26fc3af87a6987b06c42eb41b58732154c0da4be38aa212ec53945bf8ff216fc414880b1c02085c34488490f1a21da2dfc7f90a2a085c2df8829106a115434587a1178f202c5dc884e913f227c50545bf8a5a14bc414863f0b4a18c470082170d121e34364880b005e37843af81d50ae21f3c2a985d2884310ac21085be970b044c1b742f78b2a0bda5c0c577026e15025bac00310951486167852092d70bc44b54b438502374a4d2c19513492b9e573802095e702cc6ad4ac186523ac255cc22119650e1631d83849447007c55c4a19842e34424f1c21513c506fe28081be88d3006c2344009840a00224f2cea31155226e083889a934b06e45e34945852e3ae237cc3411289197632186f887b713fc23f41e38442386a0cac1b918f905e6445867710de053c32b417380ca2e0a0a7c599029e152a046c59710dd01065cf8c648007032c00181e313ca35cc1ed80411af2023453485f116ea22543078173163e1dda0b9c9e51091023625784a10bf6397c6418d3306020fa2020c7f913ca000c6b980cb03c60f6c0468a690966288c4248b75073213a444a8159032a351c2ca88790f421d0438c8a130d1625b44d2881b070e235c29f811f0aea0104525408d9ae612bc25085fb0bea397c6998301170a0234147803502f205cc27088950c1e18342b681ba87b727940018d7303c6288c50c865d10921fe42ca88790f42284c50e83da9433032c5608a19050a2aea50cc003144635cc4f288490ff2243e41a859510f21e8436c890f14321eb2487c6d9121d2b0651181e3000635cc4f2865c93ef085c4fb880a8cbb351c3fc8eb9105219747054a2383c6213a50cc779101527de52a865d8cba20d24f2c003019606d63228cd113b206d41eec4bb0be906d63228cd10b06184c44a86bb13b206c42e985a90bb606d44d885f70bea0a3c1ee815702fd27662818505112a257430981b113a3176c579845083c7000c31c8a750c66)) (q (ReplayFast.packedGroup 6 0x11fc24284e9007221341f7c3ef0fde28643ed43ef8c160f866a387930d9a328c3f242338176282414189f50bf2032c296852f0466242205dc0bb06ef0fbc4b480e9113618ba074c5af118102ee5228a1107c206045b48e6b1926351c23184c7061211ac25a85f91a862494128828f00e615cc5df8a1906ee02ec07486a288d711ac25c855d0be911ae147855d0bed0f8608b8a4507c21b0c641846b001d045e5b18529022d0f860c08a1111961b0c25a85f5019614bc316833703b63a5c6ca84fd09ae114c2b783ad07c206540db89848d870604508855d0bea08cc31785b11d020cdc69e867d01fe130623c803684672844297862d066e076c1198ed906f71b9459d856e8467365426b84790ade06dc46a41819d9636c42d289930a5e06042a984c105ed06060c08db10b4a18c41bd8ecb0eae284451c81db03aa3a1c2b8858715c6365459d836d08fe12e46a38a330d8608cc65b87f50f861fc403e87aa8c17087c30587d8949712e45f3437b86f62d8a03eca170bba01f251cc8c70c6214bc19b423384661e4a519c7ad100e200c50b87c48b0312d42c04a118c822844561802f0a5a34aa49fc52d127d285e1cf814d04c2018c60089e09423190429783310c65276651c861e93af3b74159401d803a2bea4dfc02d00560cf24d9c6471a31254618984be921f0e7c63541d183a20ab20b7c16f0f79236e1898215029a165425f4771830e07923a9cabd0c451c0e0d882b28d3303441b846758d9228ca2e8c011030916a610a8d0e82df07cc3dc4005842a094c1924003800a05bc29480030c7e0dec3b885f48b1f0cb43194003800a05bc2948003121e163c002816f0a52000c487888686df1e04745416f800a01ec6b9816f1b7210020b7c07b000a05bc001852b0a4e17443258539166e39cc13f802f0eda16a4101804d15c62c2c74381db06dd14863f68d510fd505be290807b02de00122e8c4010a4335cc03d434382ae060a0b7cef701660cac1948941005d01ee03d80030a2a05bc4278b050f4208ce36c81bd90161fe454887ce82df05bc0de800500f6000c28a855312160b2c14184af109e20a400880fb0252254440541bd800a01ec001851502de08cc0de82cb1c0a38ac1cc8d530ea61f0c60e8b048597154c46441bd837a213a119c00500f6000c295852702de1914668889509ae11a4017407b82de0d0c2a88005095e17ec1658c83050a349c1d380b300f614ac6c3802f006e08cc193cded05650b2e0028343095e05bc2a885fb0a420a3c19382510b6a24a428a80b300d6128c01b839700720b2c3eb88db0fd90b2e14b89b3105e1fac40887d51bd208540a6838917e21b5c39f86cb13222df4165875883af176c2e881d704190d0e4df80050a4219d40b7832700f61454293852b13ae213c414880b10361e443db8dfd0f9e263c00383870f420d0c3a086990e0631c45c98c3f18a5275e5ba802f0b2606446548c890b0a0fcc2b749bf8a4219d414280490ed919d60b783270a4219d440987d70fda216c167882304ce20c410a8a10935f14144ae467582de19d419381bc8ceb05bc1938521052e19d44d785151367202c3e78cc10fc926be00284b3125301ac2504675905e20841c38de88a43213c002816f0aa61484257890b11922a2432281bc8a43213c0b785530a42001433a8283119200444944951931e1e843a088d7103524a677b80b300f62504295871d005e08040c146758cea05ba44fc215059e0c4c1298929126a1b2c39589510c0d19d62a98521000a23240de45218c8a19d20dec829101621343db87e506260854290416f82de06f40018515000a227c25789571a8e252442786250f421b343ce499584922d344bb479d8ff220a440587b70fca0ae44df46258f3a2bfc4bb86249293155c464c28d13291cc62a085430ae20df4398489f837a000c28a8159113e088442787f91052202c424881b15fe0c3467083870f42173c0a887410a8614fc2bb8a4a913f213c3fc880b1092206c3f28aff061a338452b87a10f3e29bc1cd86d90dc6336a3a9c3990fdd1aee129825b0f811a5612989d6837306e418341bd837a1002337c4af0b03155c2fa41bd87de00140598581195206f415781910a560cf22c0c60f0ea63692002c005106912fe50b8620864b2ef430340059052178407a8455000a0c9458084bf0a72160409e881b003e2c8a2c0c55111d50c9625f85e101ea060441484bf000a26c42da834108aa1f94427884d042a1cac34486b30dae1d2439e85390f9e37f409a82551dd62e940ae82471dda0c940fb45398c96154c14485f6897f00142f080f51ae6227c0028d73080100160028834886711b411ac21d182906d631f8a8a82df1ddc42440058bc203d42198181036a178407a807b0a7210cc2f080f5036a1aec002816f1b4601ec28a80b3067a00bc72688fd055e10c42748195041a0adc2eb85d5105215442f785810eda00e433789f282df01ec4b1810717620adc52f8039167a326203dc0b3037a2a4c2734005836a10cc2f080f516e602cc00285390322139c1f98d6a800b178407a81b508661aec05982830aa600146d1833d005e39347788ec3055e13a44d981950896145458382b70baa20a403d823b00722cd203dc23502de00dc1f1805d08aa2e0c39088c90b0100162f080f5036a10cc35d80b30506154c2fd8b730056) (ReplayFast.packedGroup 6 0x12dc23541659db222742d88529077a121c5b78b071a660fcc01c800908fe12dc05d836d0a2a072c0278b0b004206342b1816510a21fa43fe885706061eea0b2c5e30f061dec3a688830e3e07e46a38167065e07940a181650a9a0adc1ed842384b23b1a1edc8e30f5233fc3f043a39a8e217c3f287f9194e21321b6c529001202ec27f83db180a12dc1de8b6f07e60e8c1b6888104310e8e01c8da90a2a0c6642581678bc61dec38f88830efa1b2c42f87f90fca059c62788070f5a12641d18aed0742196c18c43fd86662fda135c21917aa363a0e5c55b190103f62b98bbe801302ec004884a80cb0b3442a816b07fa22ea004c065017600242d28015039603f40158a470a02365427e8ae308a217540d881af146103f60e5800901fa169403282c10a023654571826b072b00b41fa856f00a231641ca41cb801216940328637001203f40e5806505ce0cc407f84e109d21b0a0e5c1cb001203f42f1877d126a09ac43f84e91d96190c632426b801202ec00a802f0b4a0194135863685833a0433e426b83aa3a0433e850109fa2b8c2f941cb80ca0024173884c81fb01942d2816b118218da004c06501760b041358423088629a425681cb09261dbc01580fd09d236540ab87d90b26178c3be89350f061d3400887f90d6a27344068009143a1f423eccab10c5e0cc432a476f80ca072c53480bb005e34b443f80e70caa13f423c83550ee61dba221c4230886206c26388490bc61e0c382877d126a118c3fc82c7106a0e7c2b989cd1866181416484f8888702ec032826b109a13fc7408ebe84d7108c22185e30efa24d4135884c81fb13841d480fd11f509ae0328e8104d619f23b5c9e70e55124e426844380ca072a211c2c100ca0b341fe84230b5e22ea211c065059a0ff405d8a7887fb13fc2c58e98876f2bd43fc42c1858201942d8832f0c6d0b0603285b10176072c32a862e83973a040e540658176212c03280bb0a5e14b4160801510a600ba160c52f0a5a00bc40d85150a5202ec03287d9109a16c41db85e30efa24d41608ebf09d2365426b8603031a15c42b743b7903614542948065077a1f6442685e30efa24d4160888904d713a41b741778bba0a72032c0bb109614b429785e3005e01943bd88830a5214b405d84230d421dac0bb85a5002a23141de80510906130c40e8eb480cb14a428a876b06fa09ac05d85290a2a1dec44187830e0a1df449a852d08461a843b5837d02ee20842d28015118a0ef4032857100a2120c261881d076e1f2c13a8c54876f14541cf8a03076e017422180370baa137475e4065996e01943fa41778ed60df421186a10a52145423183bd1042206c263817704d7019440341778bc605dc2f187830e0a1df43658935106a1fe43f28d130926273c13583fd0586068c27c48219042019441d476b8a5a108c2d280bb002a1dac462c5011b2a13f426b8ae308a2226e2b781a90ba9108e05d84231095207602b8e231c260e3a211c423077a178c3be8935103a22242748aaf109920762118529077a207428a82c0911302ec3b5c5290ed6130c23f481d903a208440188f70fe11dae0258486884714a428a80bb08462224261876a9113145429484230dca012c6024423903613fc5b78c0505830df441a80658bc61dec38f87830e9a1c141cf8a0305820edc6428065084632ea1dec8551139081e5488779077a1f4a0c2c20702760612431c63d1491214e2d6864304060bda3ecc63d16ed1b0e30c85e282cb08141b3816503751b0641d877910211a8e317832f0ca91a8631d87568c5b2a3c40541698c6205a432a462980a216e22f9c4510ba916e672582e503560aca0a0c3ad10cd00161678004817702ec31c821f028113de1fa8980846708544f081351459087e42a81818d4200bc0b5c0b3127d0506508880b028205ac06584b90bf60a3405d863f142218e41bb8e6b09ee324a0a0c16b019602ec31f8639142205044678b45006a397c27084e9109a34cc25585fb04a206044068573192e0df424283e90072320c1f74181895617ec12888cf00ba1fe410d830b14ca22220a0c0bb0c7221340b580cb017618fc5088181096a17ec12885b90282045c40687ef0ae61f6c10f82331431050605d863f028116e625a816b019602ec31f8a11001e248469984df09fa114c46580e68303284440580bb0c7e212441a87f90f6e206c1cf825d0ef21b5c36d86d9126a1d3437b8cb70a9216e4589416b817618fc31c8a110a5a14bc3158629030205ac27b880a82d70ddc25c87eb005e324c14686c10bf61dac42985011b2a2f642f9816b013117ce0c681f903c913de1bb84b910921fe43f2898b04a60a342fd857310ee28643c980390e822894242446b809612121bbc4b9191e015c14284f709720a1443180930bf5060650880bb0c7218fc2948181101508ce3c980390e82339c2424181909a05061f088350ff223143db4117896a255a05dc377142202ec73a8632817714b429789090176292c5b480bb0b022134508880b0c5a28442978337022e2c24465871d03b60754119818108d613040a083e18ae621220a0c0110466351c05d83e10bee05f40948141036e024c24380390a821d1436987e50df208b21f0c011046602ec12885f302fe050400f838f090e00e41f0860b996e1fe2260c4d9098111ae5b485f90ed609442b785711676))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30408c882883cb18dc613863283bf16644ef41cb843607720e3cd470f39030609f80c109ee221a0b4c5af0c5e0fd443e8ee30c1a063c2b740c1827e03020b3c38d105103d600480031096178c3bd88830efa24d409f885502ce16c40b4865d01ea20d455883090196075401687f903962bd42b88e3f0baa071c4d6805d00d636cc4f541cb8ef6220c3be873f0b622ac406581d503be0c2432e802d102216cc10d825f0492017447d84a107520f341e2817f1b7e04a477241bf926a1b8c0c64169827e16c40b38168831b0afc5c54167827e059c42481f9027e00b442a81930b6206fc558830903be07540e581db0c5e063471f83f3040e04fc06585e30ef6220c0fe821b124e1f1410c885f0492017447d81e5094107f612f85e30ef6220c3c1874d0efa1b2c48681fc84332f5410c8efb1129081e00483a914d2131403588fa83fb086c5488b1b0492017447d84a1072e0ea42a481e50962165c62482950f4e1f043b6805f043200e46cd84e908dd07e642a87f883cb12c41e6818302fe0a4c09d88950431072e00480cb0fe6201410d825f10c2249c3be877b0f921cfc441824900ba23ec25083a909620f141e6818302fe0a4c094813b112a1cc20dfc0f5106906362b18bba83031fe4185880a81eb0024244818110aa03d20c0c0fd08aa21540b8c5e30efa15143fc41678b5a005431d816703aa174c4d78aa282d734cc6e641678b5a18ec31a41658576222a09fc52f0a5a00bc294883501fa2154294800901ea04663fc821b0bc6115459c40fd801220a205dcb410fc102be10d8a0a815318b43fc409383ce1dc2032c82910363aac41a400f905227cc41a4009801e169405d8015023214046ca8ae30012190c0b34009801e169407e8009027e02bc0288037020618da004c119001e169427480a901fa02ec00486a100ca04fc4258093095201bc25040938c6e0c2407c8d3d10be024c706877d02d624d477e80631069024e25b804b012504fe05d8009001e005405481190b4a36542808ae3005e11341fa889a823321fc05480fd148e00ba054c0fd0176002400780150f361694350802910aa197405484e90a023654571811908d206340fe84db0baa18dc1848171027e014401b807108c20d34468837d0b6609440b287fd1072203c74e820682cb179c3be873f126a150c0948230827f0bfc0dd812902ca04fa0b8c4a9093e12841df8ec482cb059425b804b1a362ba402e825102d6179c3f487fd12e6215a0b5cd4713b9059642580711c1a00dc3be80390d960e8a054c00902ca003c07e84e10b4a00cc3cd8483015205aa0b2c67d01fb02ec007801501fa059444e41678412174a0b2c00f0c8600243cd85a504060cbc0b285d90a022bbc24383cf090503f644e800f02ce03f40048e410a52003c3cd85a51db20144241816b015202920b5cae3004207f458840fd801e227407e81679b2a135c234416595c600840fe85d281fb02ec425852f0012003c6d0811b0d42198c17f816702ca002400780fd0d42198c17f837d0f362b8c010818d1d1206ea0b3c79b03fa00840df811b02c903f600780fd1b2a135c234889c81fb198c2948515017603f42438039063105960548b7881fb0de400440a5961200da049c09518be0034148400f801202ec0b2838b0126059c02880fd043e032c5e1816b02e200ac05780a509c22b9c01b84e908ee01bc0a0836f001d05c60178af90b5e0e546ca416b801205941c5809302ce07e407ec4ff148e03f20b3c093001205941c585290a5a14bc028802f0b62059c6d08b09006e13740548021175a2c620b3cd9509ae0db458c40fd80a2002427f8da904322f546d0811b07262202049c093001202ec0b580fd1ad212a4250806f030103f60b880bb02ca024c1be816b043e059c07e85af03ca00ba07ec17102d6059404981cb077a2be4274847d01f90ef605d816506fa024c10f816703cb02bc27084e91c3d072e00480bb096e012c31b862f0caa0cc41aa8359005e02541fa8e5e82e302ec0b5809303c905ae049800902ca0df405d84ff09c2218c4f28da102e200cc07084a907ae05aa049c16506fa14b4297802f10aa024c05d8167109232842b9884c812714b4297802f10aa14a40b28009017613fc6d48da11096351c27f837d10be3834650877d0ae21b2c30b8093056e05ac3f283d7045600e4070416b8526212c2ff885f194215c430b82b71b2203ec633816b1c69059e42888570ae6059a052c0a51d9906060f2802e82d7178c3be877b0d96220c53b8c55026a1e9c3bc87c482cf1fa43fe8b7110ad059600480bb02ca059c2748d9509fa13fc0c0846100a21214254816b06da0dbc0e585af0729072e22983ad03950dbe028813b0ee628c415b8df10efa1dec49a88830c0e3bf436087fe86db06546c7416b90aa05ac57943038252392a0c0c0bb02ca059c27f8303030213a470f884a81fb060405d8071006e027431b830906da21443f487fd01fa215a1b6cd470bc61df43bd893511060dbc41d87bd0fd609c4453430389fe07e605d81e58b6205a6351863682cf19f40b2c52d0a5e05940b3802f09ae365437681951721059e0b380bb06da14b40b284fd08a6135c26c8d9509d20ef429785290012314444e85b1031a1bb42b88195075a072c5848037098200e41ef8169065e21341f781e383c6217c3f441678012) (ReplayFast.packedGroup 6 0x504016833c849311b42308abb0c8a18e4323845305d209ac0198031064e092419e802b12c6375425084af075109ae55d82e90ce6007c00d850d04d511de2368abb08c218e432382e9146212ac037833b1dba0cf4159802d006a326a236c2e9128e00cc511867288d30fdc2b74249906a2c7410987b7157e0922232c18f15391186174861515c2006c06c867288a70ba41428451809208e2221c639109d0cc658a886683fb18e413f81fd05e625ec198863913350cc6198836b0c660354585433186620cbc62883710366083a21ec641158634b4017833114fd08b6116822901860694375443984c6053468a442792f2167c213854e884b04bc63d872a87af239c22d839f07ae293a20bc215141d0fbe10b894287cf310c28c8b5084f312d413c41d98626094c10a81d887c7192457b43df8bf226242fd43db890a105454343d791721532112c21b0ffd010e49a890d08ae30b4301846d034a030c20186650d22010c112872a879f10941f643cd882a14421e2c01b0a210af636c83bc82cb0af40b243bf906a0ef640587b70ef21fe21d6c71118610e8e414839d82ce11b21cac64518ee0ba4309895d1c2a033c4eb43938f6e20d440586dd0ff10e36562883486cb2e3c0048212864b0acc15680ff1841084e192821310490d36513894512ed0c961098aa885ff251458d422b8aa6242a0fcc8fd1a5e0aba070c1f90a2a233c02e80e118ca13a45438039071a24bc11540e181c21e4a0fcc4ab05fe00e424184e903f10bfe58287a10d9a2134115cd470fca08ac16782c50fdd09a637989010dee1b645828b671329038636c838c80df12ac192890b11920d34323863905fe01bc63f8485153a00e401980311ca6233c1cb8515196209a2037c325119212ac485834d05fe01bc1a188e5074e18e4467839701c214ec080833b0716191c01b803906ca0de66d282ae86cb233c28a834311ca0e5c13440e18a2a0d0c1c586470c7212ac070852b007200cc1bc8269909e18943d08a1306ca25141348a570fcd0d964b787fa84d30d9431287a10d9a351c4a2826914ae20321bccda51dde0ce6193833c80df12ac037803101c101be19284ab121617ec128834d05fe01bc2848031150d01be1a1838b06f236dc6b88d69006a191c31c80211a0601bc01783930c1e0c9c19c43939ad2017431c86471a0601bc017860d11fa213c58c8593071a1b643d08754871b351c4ca437980ba18e432384ab0a2a0414018853b090600b4307833d14ba351c42786250f421b644ca434389560d0a1b7c06b09450db63f2880b06261a52192c55709560c9417843658f7e1ee43d5894514ad0c962ab832505cd0d5e58f802084d309a45ad42e789560b9a1a6c4ab0b020d0e17882e7064b12ac01883198906141c1c742ff8aa619145b142f1890a00c4173cbcb119d0aee2ba8cd8852704d42b986ae85230e6c1ce887080ef085439e874511061adc3698cf102be01dc11642798c96256a0adc5410b7a33ac0cd815b11e109264248a3f109d07fe69a884c83d3085463a41d9859e12020c1c1951b5d05ae1a3834903d23b4a0abc105043d024602489aa810f021c02482871355021e13c84b709760a1c043839702ae082c691814310962a542f14087810e07640b5802d0305021e043828700a6045404841d98052060e13c84b70976060c0ec820b02af055c0f0c00908010766143800d068505ae13c84b1096e12ec143800d009200bc11881ff02d6060e2aa824882d700bc10f818303c207640b5844f0baa105c1f1416b82ae05ac3ae856e84f3021c143800d0092025a124c00102ad087e29b80090a79026630984190a19022e298849e810f021c0458057090a390420a87728117022c2ab80010aaa021c143800d013202044d5815680030024000421388ae11544194157909621244268d351399022e04382870116044c0188ae88117021c143800d00922ba4124808b005e2c5421e89ab02ae060c105836506ae18d4200408b810e0924143800d03fe060c035821e810f0a1c0438239011612dc25d82b705e600246f8877d126a213469a860681170a1c043808b13561002045c08b010e0a1c006820b0aaa09e446982f1089e084c5718da30ba909e61a1802d005207fc0c1871d06cd0926143800d15d20f9c1f28115081e08c64698dd10041087e0ab802d07590866768883c842701a4089809081a7016414284b901a6026a103c457108d07f617986470c2507e6582899718c9067e16783131382067c3cc86cd0db219c41148c1b17e1064e36c819e82d3102c010413f842620c208cc25d0f7503f63e282790f5903063628a708013002400180c081eb11943f940c18182212a073c2570649030609f80c101fa046421c862f01ea190c55880e700120fd443f8d3b0ad235fa08cc0fd018202cc4a040f58872232c55840e781fa030409f80f51282039c0b4819317b503f6060813f01ea00bc07e83311562164c08c83971ba904662f18a610f0503f609f80f5005e03f40f28103001203fc27084e707e6144c06c803681fb030409f80f5005e07e408188fb075204641988e0d0f061d341cb8549027e03d4060802f03f235bc07e8331020623ec1d481191b6613a407f80df05ce0e5c01b80391386116470687830e9a1534424859710e507e609f80c11d0a2ac208cc06d17e9030642588350012)) (q (ReplayFast.packedGroup 6 0x504077816100f615442a988150f921ec43f98ea104c2086c50b8577104a2a1409f426b81de058403d85510aa609ac29e88150f921ec43ef8ead1d4209b40038215118509ae6a380ef02c201ec2a88553068620543e487b10fbe3ab4750826d04d50d0e03d85510686351c0b08553072a1f1c3e589db0f4d0e5603d85510686351c0b0814d072a205c3ee87af00c60954578824a872b01ec2a883431a8e0e543d48a170fc10e5603d85510686351c0b08553026a09541ca87ab07de24f45194395829a09ae00388c281df09ac077816100f615441ca8d47042a26cc56487dd09d2353a1cac0ef0c8a0ecc03d855102c2118c1ce426b80f603bc32285b081df03bc542807b0aa609ac1ca80bb0a2a30dc45f8335040d11ce3098a990c690bfe28a899284d703bc542864504d508ce185857681df01ec2a8881b01de0504231864502c231cc274847282bf13a463940ef80f6154c2ff82330f8a1f6c1c3814d04aa057c17f80ee84671f9403d8553070e17fc3e782150d76053427d8a9117e239f20ebc7cd108e20243f18215029a136a0b0c35b00f615442a986450bba08cc1098a8503ae122c29685cb08ae05340b08e511452202435084db84b613ec5f841618b96115c03d855106b608cc1098a850aa6191426d814102c1172e11988288b6309fc17985cb0c2514b640c84571029122e3e684570f9108ce29e835b00f615442a98645127a14b425c80850a6e2d9422d80bb0f9a1f8c24582550465021625c807b0c8a28a42fc80bb0a2a233c24f808509061214283868c8a5b191403d85510aa614f449e835b0a5a0d0c29bc807102e1f2c3fa8a9109f616343f0452d8bba116c40c87cd142e1ed21d9c4e916650d1618e87f8827f2a0c41840bb8c8a01ec2a9855101762a141a285ff07661f9409f87c5029a095417f87ef01de14f456e413f87661f9403d855304a602ec54285510bfe14dc3eb852d152214f409f8e7c8a6f08545428313114a0d6c03d85530f9a0e642b487c308ae14f43e443b38fca191403d85530aa202ec54283450a6e057e36d874d0cda1b5c39f87c5029a278409a82550766057a29bc07b0aa61f3c27dc6db0e9a19b436b873f029a278409a88f307670ecc2a143458fba1f1c4018823042a04d412a814d06262fc42d886d70ae21b2c4fd861281770d6c03d85510aa602ec29e8d47068a205c40c8eb508b62bc21a2c0bb0a7a01ec2a983450fea1f8440384fb0f950d1603d855306b602ec29e8345073e27843e687c108b6243a1a2c7490d960d1422d87e308a61fda1a2c74f0dfa271a05dc07b06b615442a982130176209440a87c9176e05341cf8344817701ec2a8881b0c8a02ec63b84e900f6154414b835b0426154c2ff83871bb21c5438f89c70a6e03bc3e540bb86b6084c03d85510aa6351c05d87f518061fc205dc2130d461abc1098d47180602ec40346b78fda200440983ef0fad1abe3ee87f10f8e0fbc40146a38fe61f243ef83ef10090d6e3228757000509ae13582070b4a0d6a29ec6450a7a26ea0b0c84710321f343da87f702c2209a26dc8190f9a1f8c3da84db104d1a863f184570fbd16b661d87e08ac31b646fa407b8b0601ea1adc631020e18ba103c02f043e16b446341d7840e20c203dc6450c22184c06d85f503ae008448d81b113a212d431a800900f5075e32285f701b6007c2b0850708220d6c0eb803f15160bf234cc64119e519f64b5895c8133026430a466380a623d22e5c2f312ba172c34c82388c6b18445a986128c5b08342ea4629806608e221fc43f043d17ce1b5837103aa083a2f7c5fb0bf215443284047808e01fa2ecc5971d2616ea2d8c21513221b54452457784362bc458d456995ae263a2a2c4150909015602a80db090514f66d286450a0e31da0adc28b1225049e09384eb09de056c5ef853d0a85056e5c0857702b514f6093821511e111ce41487f9044f086c340403f8006142c0a087e5105213a4001850b0a7a151432286390ad220fc22b82270f6e00fc2d84227909e212440589491036059c2ca82270f42267a113c7410e321a2c46b822708e516c650d871508dd15a6001850b028215a43f2458185660ab407f833c8ad3000c29e85450a1618e441f880b106a213c10a831317511516414854509d215a45638be9106a225c40d45699052000c285814109d215a4337883f0fca206c22b82150d0115a641485450006142c0a084e90426158e3f288a31069151641485150a8a18bc2a7c0e90c651516001850b163a19bc0a084e9107e115c3f28215073b2ecc1ce453d800620fc001850b028220a43238ac908320b8c5688309065a0a2428680d506e2082c2b88457109e21243f28595042a14f459786268a7b115c14484e9163a2ab44de881a8a6f1f7475587e08a5f0854686452d90261f5c54888008a5337f4502431f8b420c7c310451386560ab2284c10714f9124e22d849286af09ec58788d306ad13de17f8bc1196d1376276883089b704d412a8215143e1b3c5f544d9829a2a5a18dc31b0fa11306480888315fe12345a64499987623b462144938a32263461d44819b2a390223bc41501b61442236c6fb0f19118630f81cf0c45114e404875f0f9909ae4658631087e18ca124c27f1225050617484610c8e18e4322846d0492014423b82390ce6320c2f785f1003e1214314838f015a) (ReplayFast.packedGroup 6 0x10c41f41b3896e015c14841378542021c0d982ef1be609f412c8137035e1ce20d9c2a1010e06cc12c813705ba083c19481d0826f2c7413e85e70efa1dec49a8901026e09645e9884f0c463b7478142598bce2c745a5884e826f1784326884f16b2188c1848369056e0b7409b41b3896e015c12c8c6c813318f404c8613022a19f40d942a184c60a820d9c371036617ca150c0870f9d0a466f988d304b30e2c242422f8cba00ba10bc5a51a5a2582105c2dd0b1e2b0458b4207843a197a09bc7f30ffe30b43fb4121866a02b4157411f9016212429487ce81d7160c03d864911be1fa407581210c2503ae03d85830c92207c309807b0c922cfc41683870b06237c3f485b505c61ff44d8821701d6115c09b811f04161a243e9873d140d04de48d864908222cca08fc07b05c61ff42da891b136203ac3248b3f105a115c2c188df0fd2085c1fc82b7070e081c70c88590b262cac34485df0e921cf437386970a92152c2a1839b023e04dc04f865b174e0a72090c91b0b0601ec22781210fa61554637420785ea246c17186490b061694704840d1b79048609a807b0c922cfc41685b5136203ac22b82e30ffa085c15b86890d92095411440eb908201ec42140c5818a13cc278867e818b181c30182d30afa19fa02ac28d00ae1a746478377090a01541e64045884a011442740a385221532022c045010a212a022c6cb126a0b14303804504b20b0a022c9351a0e0b143038405008a068c37182170cca1a9410380c502420a6c15083210145031602289351a0e068c1628607080a19fc35f86650d4a1b8c10b81890146008c07583ba808b1b2c10b82c5045e24d430380c514ee2cac2338045126a0b143038d07080a1a4416a86648777065c1dd44cb8ae620aa229c009107d1096004883f040f021449a82c5042e341c30382d5080a212c279867b084a248a042c085126a341c37181990ae20b1430384e907c218fc6d889930b4a18c418481070776061c2b7837b086e31fc103439580120216042884e8307088436a8ba0810b066404286cb058a114c40584cb14ee09543e7855303060e52265c129026a17443e74453926a3884424419980060662022c2570089066649a85ff03fe2902042c6e3126a085c18689c113061e9c04280030996209a042c6cb0ebe186c1108297010a0c34371893510ea114c10b818d130602744e084e917ba131c3cd80bd080a066414b80e1043e037c5cc4453926a2704371830d13060d043b586cb042e132c229476b8f360a5c070879b0aa6186c58e8835126a2704371830d130602f443a84050776085c0cc86cb0f56094446e867702421daa3d5cbb90f421b641a082970d1a0ef23d3c935058a118c616879d800620fa3cdc93510ee21222e8cc4d0aa60a2410584b9096a1742265c4cb0e551de6279893a8ee7365422488fd006a233a0c2c55306ee00440c243e9896200041f4477189522ad21e3c3c70c2102fe06b803680ff02fc061807e8e9702cc2728f0f0df90c5677585a1062a1d2a3b7c57d192a12423b6c2190a3207cc422475d8ac620a23abc04b09051d4641a883f0fca1c443db474f80a208e23a2c28b0d191cce2558a870e633984242471d84fe30e2388c45b04ae085464840f9953a06540d980f881ef018c62140d3850a12e406980f68dfb1bf419384e109ca10dc01746fd816222b237dc03303f11be622d81dc8de7166c28e895e8b3318bc3188333162d09b630d826c811b166404646ed88b63242375c573196d1ad627686b48dab095413087a884670534119406188b6146c0308494808713b402146d3850203da367c54d039a1522362c63f1d4a03bc54046c38306154c5b246c1895629aa35bc52319951ace10480208d5f25e42cf8c228223039408846a38bc624dc66146a184b2085460546978b3e23e2165c51f062e188a115c73f126a1cac4a782230c09060e25c8b4e81db2f440c18c7281c312ac03d82cb045614e407680e082b712ec0ad468d897217ea121c12f04860ec2012c45709a2133c050802507d913d601c803686a7179c3be893509ea3b7c1a943d198120f4233ac31714c5010e486804316ad090e2ee82428cdf18e4318416b84e605aa0c9c253032504fe01e813e80ef098403b46458c36362231ac21b176905ce28d81728bdf115c41445cb9012115c40245b1892a271c03187ae868b0d14705458d88aa252a29ec97b0832184a213c05712f609f46d78ae5153907de10a825516c105760a686b30dae1d243cf815d18163bac21381f68327064c634453780521602296cbd105d6224c5aa44fb86261cca26dc215026a1a2433a4443842a04d45c643ef897217e21cec06f073903de02b80f6876712d42f7439d89562d8c2fd82890ca10e5612b87b686b71f6c18987ec81f30dc41b480f918a10d0e12988da852716544a8426d8fb61f043f68b9519ad067e10a8267033d09ae43b82930f25075e69a8971138105be29c839882c305bc3df413f972613bc44c869681df14c46af40ed8df203b43ed40bb888619ba042c3990f8501ee0b0807b0aa2154c09f826b01de14f45b286af04d603bc03d85530aa204fc0428b650176145429e816106b6191429b826d130e164c53a86b70a32075a136c7510dbe09ac077807b0aa614f40de40ef81de20a2135c0ef127a20a2042c085027f09ac322858d04d6))) (q (q (ReplayFast.packedGroup 6 0x30f2102c5ff08021454319862f066a16bc0fd40418a2a01040658b1c83c3096c161404190161fe415f8835001220fc22d81e11a8e01042ef84c90dce060414e41e190160bfc4248835001220fc22d81e1105226a435a41e1906a002441f845b10160afc28a862f0b262c9410d87cf1256045c40d41bb837a0a341de40499ada16dc4884001800202546d48dab127a213c5b68049109502566d48b3f1b5624f404a8de7153a36d41aa80511355025659f88810b122c3c02c835706aa30bc76e8c8c800336ac425800105c609bc49e85e30ef6240404a8a9d031e2db431083090559025649e800105c602546d48dab1bce15c441f81bb1091025627f8adb01561bf2000c93d109202541378287002236ac49e834109fe000456d8617016e15c442587f90fca178c3be873f0ef624043c187691092078413887b683c32e7455c8b6d10361d1c2de8b81088a2b3a000cb3f056e36a46d5800105ce0e647198d41097906ee49e8b3f04de36ac2f187e50efa1b2c2ac828700221edc138829f05ce078405b803b13aa220456d8a9d040a1fe40c781bb025225fa173c2f506c20d7c66941e18bc61df439f87830ed209c4379859503c228d42dd851f103611143418b810ced0a7e2f1877d0e7e26443e742879b5224f4424884f127a003440d85951b560a7c47f884a84df36a44274095850e02541378da9127a108c0068b1d14690a1e6d48dab10b23894137cda9109e24f404a85e504131dec4808344812b36ac425400d895a025c59f84ad041236a46d5800d1bce0b8c54e818f009601ac156835906aa0252006c4ad001a1fe204bc04b063211aa006c26f050e0034025806b012d09be6d48398841709bc10542e588b61caa140c00d0502198c369420b826a245a036c27f0c8224b42c7820b00da1a62162c515111d057609a821504aa08a453d86cb0afe0572161c57303e230d2122c245150d0a86146868c8523075417b4029805a00a410f40d981b20bec11c427d84c2229212cc51509c62c72122c03105cd08fe5f6853a846b14c46b4422f805a16ac3164225803e0f12106c2811ba108263068d83110106ee30b81bb1539080e3db883500c60db20fdc21f005e247c31941f7893600da0f0c5950f061dec3b48901173616f2083c0c709f102fe05880bf09c213fc766800911fa0cac0c7853705ca040c27480370072213440580050fc902fe083810508922ebc05882af11fa0fcc05f802083a32d746628676836f1dec38f87830e9a091424b4113907e018c089880a836712e43db41af83ee1b5a0c5c6c30f6d04de4278b1d0c8a1e84109868a8123056456a85950121044e1898498816b0e1c46b853f034623c204cc7490e9a24d43d18cc505962232048c14d142a187a044c2190a321db4420408380c6098412640818bae3714106406d820210fa029c5f70bf212bc2ae404993461d5200ac0990e6a0a84048801500920adc0ff893b1099012613e82370092007c043813c8093005404c84b101020124029808900da044c29d81e1162901b602980990962128c0448099002a020402484b1010e09f4036853b162a020c11f813d04fa08fc0d781ab006a0d9c1598a9e8113014c04c80150102012439a84b104fa06cc252806d047208dc6368083035606dc0d7803507ca0d9c15983011cc9014e04c80150102012404884b10bc20e9c494827d0a7612740898107012a0dac1b380530d661932024c27d026e2c5c299832f0316045401081fb06d2190c044849d07fa02d40248036811312c425180890661062e58b832f010e09f41b381fb0042014c6e44137896224a2040c0990962021c2f08225022a044c0108081026e127c2ad83a7045d04de08a8021010e09f42f08b1703f60cbc1b486430ab5020604385e10ab6044c00a809909120a84043827d00e6082409b8369010214ec01781b306520742040c4b1074e06cc04081b71d4d04de10482a10132005408984b1010e09f403985c706b2171409b81b30a7610dc04081ab0add0206040823e826f17142448397074e04dc017818b1d5d005604c84b1002a080a112c0990962080e13e804900d602520e8c397026f17943c1877b0e9a24044418959026e13643e14137843621e457f831d181610ac59840158122026409b81d1009209f4731811301320e9c01782030bc2005425882a104fa113c1128515094202241f48409082a0c12112c23900120adc1b185db082615c42c9895f0f1e216a0f0c08909450746258836e8103020425141b3896212940408238826f0784048c27d01210266043827d026e00240d981d105e602620e8c2a1026e06cc2f3807300120742107c27d05ba114209bc137041e12041778df2841f04dc150827d109e083c2f3877d126a08d415b88d305ba0fcc14888290c0e089412c42918bce1df437184e90ff2086c18e8b59053a145404e84e2846b20a41488235007208e211ac8350bce1dec2c6890115421df4486845508e2367410d87f9046a118428a88aa846b08d4343429189d220a42f3877d121a22cc12cc5e70ef6220c480877d126a24346058bf3106a21342c683530c0e180c0a38ddc841f0a8409b884f05e6179c3bd820f112a38ec48089b10689083e179896b15b504de15081370366213c58e8073041e192413e85e716b21dec480862306122b4c3fc420f8bce07463be884d1052) (ReplayFast.packedGroup 6 0x2a0207ecedb01f905260a9830f048d04fe13a814d0bca221465e412d98522adc4f84113805e14ec2508031006a120c2428477064d033e2ab85f50ca2033c2c889bf067600bc6d182010322044c2ab8d91134a05fc2ea83c907a6394c242411399520c9c11f80350941033e37d8483090a1dcc20a8511019e22ba050c2cb179a1a0a04cc6d503061f02036c1350a5d014e3f087cb04d6201a007c11308c604b404c8003107e115c69a800f0bfe10042ab80a10c82306413f806d00a6266c4da87f9000a2942089c463025a0264001883f08ae003c2ab87cf109215cc22187e48133003c4248573025a118c2ff8003080220fc69a845701421c7432087e5088602643e78ac70bfa1edc4e589b48143003c4248573025a0ebc4058603192e35143c9879507060e2410e82070e82284c3b486570e1e1764355844714e2170c0f786f0813315cc38a871b0e321a244548793129e088c304400f825a15440078a21095e29cc4278db91016118c05087e519060a0c00187cf1bfa20fc69a8463062a335c4358d270ede167c1cb80990a9902860968551001e12bc539884f1b72202c189822103b2064c45b87651bf9003e089884f0c7e118c0018d35000a04b42a88be30bee04fc128880b0f6e20d42318003107e0e342b1806314021b740da87210e521f3c6fe890d0e4e1b7c041800f13f2133c268824b062200f41ba821d165a0282089c463000634d4096811313ee074c3b2880b050a1f3c0cf87e4822720d423180031a6a001409685510f6e044c09fc38d11d61d72096c13f0292192c0968b371036118c0018d35031904b6231879d025a05bc424412d827e118c3db881b0b6a14e40b380030f9e20fc69a800708ae0e8c3a189bd0e3604b42be8705186230fc32b870a82930524424418584ae18d418e8c07173a304a09fc463101604fc3f28185116e000c0cc419b82ce11c20ccc46303ae20fa0c2c463027e1f940c28849033606640048d35031a206a0ccc63f0966259c36287f9037a066436b419b909e066c259813f0fca227c405419b827e1f944058463106a000c27d883e827f08844058463000620fc69a816f027e213c40d876f08ae118c0b383a3137a1d0c34087150e3215fc09189010f262f341658cc503a223c418a8682827f206c0c6884908ae118c0b3863f036a1f3c51487b70746001c13989bd0e3604fc2be857f0e0a00641d6418d906a001444b41859016118c3f2816710ee15cc3c987410a7d05be276845710da206a0a4c81b08c6000c41f845709da21b2068c0d1023904ce6318346822f12d45554085842a06bc452404180120ccc0c882b10ade102c2884005800a1454447884f00821fe430d8b1d000a145406581f3109223ac0b740418c362c740028515000607cc424864b04f209ba002c515101601040028b1d107e18fc04287cf109207c408b87670f26061469a883509e213cc28d851704d615cc4fe80c10fca18142c983af05a219dc5b287910c6e1a0c0a487b70612020c3588132830b00140208b1d0c7e212408b87930f0104ce5bd881a822f20d40028b1d0a2a02143e780410c7e21242b9880b030a180c3ca876913fa164c31b830903e21e643388133022e096c5fc4133810a1f3c0208005163a18fc42485731016061430187950ed229c41fd8c96822f001441f851b1016010458e863f109215cc04287cf030a180c3ca876914e207c421089fd022e20a467d84470e161c34341888b03920b4409981a6822f001458e8515010a1f3c020863f109215cc40581850c061e543b489fd0b2618dc1848a7103e2108413587e50e821b6408b868505860ebc139801301a61eda0c2c0850f9e001441f8041163a18fc424880b04d61f9436c85151a6a20d427884f3030a164c31b830903c2045e002883f0a2e146c04287cf10160adc16886770d0629640e68116830b001441f88350a2e146c27984f11a6a02143e78041163a18fc424880b04d61f940f88a3b056e0b4433b868314b20524187811781061eda042c00500822c7431f880b010a21243f28877059e1e4c49c8741129e04bc2878834810b045c0948159000a20fc0208b1d0c7e202c41a845b0a36145c4248573129e021439e88a905a20b4c46c879503be180c34184f10ced045e1418159000a20fc0208b1d0c7e202c41a845b0a36145c4248085056e08da042c5730c0a24e43c987950d0e1a0c3a0868b0ed21ab4103870b0a7e253c378837f0702066c5754005808217fc0048651031a154c00287f9109e000c15081170fca021436b8202822f063402085ff0012194400185150506045c0c28d950581063600287f904360024405884f0f9e2a4436b89350dc60c3428a818c800b202c0018515059a007c4558aa7016613a43f288fd13820c243c986d90d2a001402e84f48083145402081fb13262c740df87f9000617d425a826e837f07ec28a8993163a213c4058297061a079c10d85931b8206fc3cf41e783f614544c9884f163a079c3e78a8b0fca021436b80031496080a0f3c1fb10160afc02087371522079c36b85d30ae235220fdc80b040a1fe415f83e1008220d442481fb109e002441f845b164a086c3e789f5173e1e220fdc2050ff20f844058b6d1a99010628a8041040a154413886330c5e0cd42d581fa84e3145458e800304df02fc1668da30b0e063c2b78ca91ab2)) (q (ReplayFast.packedGroup 6 0x86406f83e6809f00ac040804f014e28aa027c02b0102013c0108287006628aa027c081031e013c07f8a86809f020456f82eb031e007c08a85108057020404480bf0322063c2b68053055e00ac0388e9708fe120c0cc838f081e00c412283ab009e007434c81610a6a026a027c0810056096c044818f00e2066412283ab090600c4027847f071e103c029856d017e06443378dab0a6a047404dc441021200ba038c0810056096c02980890ada12ac038807b028219bc6d5884f04b2026c3224071895621340408089017e014c15782b700e200dc02881f906821a6442780a301be1f8476885b50a72057206fc0630365028e255884d000a039c41f4071895621340028081011202fc41f84b50056096c029805d00e2041406f8637014621ec073c8350fca08540b440a3909e20d422d849502d21264392821d04820c4c191874d0146200a015c08100a60abc15b8089017e20fc0c784e901b62a74010884d0056039c01b828700ba055c31b884f04ae181a0aec15d0f9505a622d8b270929039e0448191005600bc04080bf031e2a744268053055e036c010841509d20adc01c80510062012c23c81f90d320584084853505e209e4073416186ba0d8c2fc402b8102022405f818f153a213402982af01b6008427482b70ada00ac0b4803900a200c4025847903f21a640be88cf04de039e2908161042a039a0bec43b050105a614f803680a7022404083d50ada02fc41f8191031e029c01982a9015a0084339802f050e2c0c0b48a9d082a10444268005090a12d425c805282d302040198089031e029c0108287055219cc5818191015a00bc1ea856d0aca02fc41f825b0906185c24384b5109a103c002805380220eac22085350d3218c431f85f1042221240be80530fca116c4e485b0817f06440c780bf059a365471e40898102022408ac0b305690226040808901ff00cc15a4089822a0224067c419081615ba044c081022a0ac404080211b6a144408a408181020aac07f80b30066029c044821f022a033c13588810a0e26fc23440cf81020aac01980ff0112087c08a80a70166033c28883f11b1615ba08ac483090e12d41bd40cf8112020415580b30066029c07f821f019e230420040cf95c615bc067811387ee31742058486819f26fc21b88c681130204059883f014e00d401982ab054e0c246d58e03065a0cfc04480cf022609e429c8ae306f638742b78169090d044e4278521046e0862067ca87050e1442044cdab109e20fc18485931b86169c467808904321484313845b15ad026e3d086d90405020604d8193019e0c24040856d056606540ed8113003a0cd41fb84371326045427481b883b714b430781b8832b02042b682b3032a14b46d2860f081231fa0cac4ab010215b4159809b0326033c089801d06662c5c6b8849e8103064c067830903b60cd4199802f04d6020431f862b022a13a412d8751046a091208ac1150062012c4678750822b213401b8115109201c425c846b06fa325a08ac2350e65020606781db04d6213419a8333005e09c404d8193061216643178431032a0acc0c78565037213a408a803700e212e42358be706fa020464b88488373096c3a8419583b609ac19a82710136064c152856f03720654027825b1bdd09ae31c852c83b709c404d89bf022632c454e81db005e040c01b804f11022b6c152856e83b7076c19388930add044e04d89bf0326033c184826b0ea212ac19d811284d7012c12d8037044a040c135833884e3026c0c980cf0612087c19d8103006e045602587508137064c067830901360d441a783ef12661d4204dc32d019e36ac1958e0303260acc0c785650ada15ac1388037053e008404d80710e6609e4200409b851612e434681150f16026c1ec838e853f0a1c03884b90a8a096a143c4ab07b509c641f8309009e00c4025802104e210c421d828708f20a02143c41b08f60a06729853484e3233c137852102c21c4410c426f84f2112c5a4419383260b74028833e8327014401b81030326087c137818f054a19ca137c2b30ade362c644421f912230820c9c56d056632242058409090d033e00480bf03260cf406781db056632241f98d808327380c5ee84fd1b2a0b8460640cf817e002418489bf067a308413784e104b6064c05f8009043e091425580ce84df00244278193109a13a46ca8327056e06543038b190f1a135c4808623000a12ac467849f00d6347c067c0cf051e0eca135c0db060d096e25c875684af1e4c3918c431069091e30287e5059e202a11fc565014e0aca11bc215175108a654e8198844704d45f7820b0452030c15d421788061d62102c0571c45080630b81fb88ca0ab20b7c5a50c7605bc31841f385ba08f411c827b0279079e2b68437086a38dc15941e18c86085a0ecc2f307c5075e2cc862b162e064402082b1120d07462a08911156e2e1a071c1d101c5050e1cf868318820ee2049c7870ce21dec441877d0dc60c2c10d82bf151e2c4c14d81430125074e0db85e883a3199435441cd8d5e0f420e4c087037f12dc1408e40836b33ac10e8246835f030c16c41a78ef61c7c3c18769172e32d454d8746833f179c3bd894b06a622320ccc47f09060e2c733419389fe1d2a0c6c37f0a7d060e2a982a082ff3a9c1c2416f866a0ccc01785ab0b0622fc21b856f054a184a077c0ef151a) (ReplayFast.packedGroup 6 0x1fe40078005104a1ec43ef805313fd013e02a804e80ef13a42b140758006084c00887f9104a16fc3d8404f809e000c109884f00221fe458e85ce809f004c00887f9095e013c6268a6b0731013e00984af00221fe403a804f04920e6203ac84d001e0552037c43d0025015640d84b5002609e402a828904fe0a2c42487cf1bfa1f943db813500ee36ac4a7884c80ab004c53689130801014e022872080270154029801300e60a3c00887f90302014c3e7880b00de21240f8801304e601d44278009107e06f459286d70db61b6415b82bf121a19b437b884d023e0d2c31c807901da185441484e917f501d600887f90436014c3e7880b00de212400982731bfa0a4a037c0131016014c3e7827300221fe403d884d001e0afc414806f00ea213c1868dfd04361cdc13484bf03da0d2427b859f021615f40b540759b620202037c07b109a004c0398011106a001403787a100ea002441f845b072501d60088bc70ff101be0088835002601cc15e405580221fe402a80131016014c3e7827304650156009880b00a61f3c13980110ff2015442481f100de213c1868b6d14aa1e843d187a514261da433885490a9627f42e083470696052c20f83ff02ca042c437406f80a61f3c02a8849101600443fc8009107e116c22b8835105224cc31c87631099015603d884d001e20a402a8009107e18fc032c45b126620d202ac07b109a003c41480530f9e004c40583b31036020403e883480a7202c0ac805300aa0194427806f155a20a4007884d00f6212400887f900062db441f8a5508ae1e843d187410e32284c34587690746049c4b6406f80de12ac1ef4065801220fc029801300ea01bc2f7806480eb01540298489109a003c414811700e1019630d807300de18e405d88291036019432c89bd02be22da032c61b0176206c03788290c7200443fc85710c2213a4113405580a6004c039801105060154426806f1052071c45b86d1122a019430d8009107e02ec22b819a80cb004c03982830022014c02a884d00de071c36486e11106240403d88490ff2202c3f282b91a8e213c57f818514361334552405580a600440078829095601542a98a7301c2213a02ac0110ff20a0c3f280450dea1b5c1288013101621242b989d3143201d44f1405380ca015403d884d106a00443fc828300a606ea032c05500f621340078829000a00443fc880b057e154c41a85f7022e18fc40d884f073e0c343a980c91a96124c2be857f0f421e7c27c87230dc602f40bb89c680ab20d40098073002206041de86d90f420154705884e80ab00443fc8009107e202c009825d0436060437688348027021400987b700aa1d9403d880b00221fe4032884f061a2db470587a114260a8a042c055002601ec3db880b00221fe40378be9000620a431c883f109e115c5b68b4714a90156009880b00221fe43e78055010a351c3f282b904ce026c0048639011215c453d409b810a02460088e72810b004c03d88490f6e266c31c877680ab1edc5b287b709721f3c40580110fca099c0c080848027004c3db884d001e20a425c828d03060f7c42480550eca206c2b980110ff2202c37587930e8214fc1bf8c71129e1e343708009107e1f945c0812f013e06047164013909a004400986d70379004e3db800f105212e440580110ff224d402287e5050a034c2fd80130aa21bac42440658f6e004431c80910dae1c843a481bd14961d9403282a30a2a23a2048c639106a1cfc48686cb0122292c3b2882902ce14fc59489f8812318e403d880b00221fe43e7899b0ebe1f92044c01108e5020603d884d001e016e02d882880e320d402dc4ab048a1ccc23e82f080a71f9402286d6809f0a24489403f948620d2008c011007e21340078828807f004400180530112213c0278ac9028201ec038805b0c2e00fc32287a10db220fc13682150d16115c45a85ca80b701c400880530112213c040804f1592050403d82ed0122026c02d8644813701ac04d405b8f3e1c9c3d08003107e016c04e8bc51051026e25989491791016e36c805b006e01741b64091856e01c400880530112213c0278ac9028201ec32280030f421e943668671109202443ed87c5042a095439d409186261aec1a381f10f82122c2b440898c7216640748ab30c6501c628a808900e2213a044c04f1592050403d801110921f9440580890c2e00fc1a187ce8113013c5648011000620fc405831302821f9412982150a3e147403d884910520adc6d283f9011218843d087a50d9a19c45be8132811301ec5b64081809e2b240a0807b0022000c41f84e91016185c1e382b71b4a18e41fc884f0626382c40583130f421e9436686d90ce220a43f2836d0b5213bc10a82531856038c1a44053810200440278ac90282014c01f83c70c72213c0018213101615a43f240538022000c0278ac902821f9403d8215026e18e430982b700a5020600880030a2a2c74038ca750c72153a029c2131016136c3e7404f912600ae11f88808023013c0158593010201c405380b3015a15ac44882ad002213a415b884f163a014c28389d91099014e6d28510802300ac03880ad1122368c00881410801004612d80710066120c25a8011009e02cc01580ad11222c7441f884f010215ac1568da30b263644029852d0be217b407d80910f9d014e029884e80e300ac0408a2a80a7)))) (q (q (q (ReplayFast.packedGroup 6 0x253401185a28027213400183410012293415b817500ae004c76e856f022604f41f88225090e39041c7400f806a1694032807b01de00140388077001e00240ff88b1118200bc31b8c1f0a2a027400e80450efe1cba007c0030a62003c226842f093e129c03584c4801f1694032807b00fa003c00480770a1614c4020808b09420e9c21a80310722106c02e40418a62002403b850b001e01ec03e8b730b4a01940208021009a01766448e4b047222f40b685d480830fc420d844107820e4201ac07b00fa169403288b100ee01440408085006a121c1c786e506f6103c0c88b17005e022431b403580f61694032807d00a201dc0408085000a01c41a08035009e003c5b988b1001220fc30d84e903ae010431b802f0612107402e840b0822033c044c441055607da02ec5e50f0e19c43bd88830f061d343be89350e7e16d40108e4b016e029c094803700ba32f40a881530a860224096821713e10226303860305a215f4062867b0ec2197c2d18372810b1cc474b4081916212a411a8e97008200ba03ec0030b4a01ec0778005001e056403b8071068216d40f1884d123a000c1a081e30682002441f8935048e186c040860709e613c43f2857f042a031433d876100f9020649a873f001220fc30d82b7059e0b4c168857d018a19ec3b0807d043a081c03c88f10c6e150c62288c107061f7411a87de80fb17943bd88830f061d34395814918f605443778a970852168a03dc5b500e2003c00281590682002441f88610efa1dec3c38935110619c403e860b0afe1fe40c080c5057e086c12f86c7068e05240fa4035801e373c0e4802d9cc2309200ec009107e2c5c03c8191183e0adc2b7809d0c0e0fac23684d2801f000c032807700e20d042d28009107e00d4016800f0c6e145403d8191055a15bc15b83eb07ee307c00f801d013a00cc09e8113047607fc12884d30e5e1c4c33587970bca181c42b407b8b4a003c01a807100ee000c1a085b310963aa42f280930ff1003e0018035005a01942d28071068201dc004833303aa38fc62e83f71c26102c2038dc50baa18ac2af83cb028a01ac01881ff052a08e400740358006169458b8637006a01ec017810301020f2c2af40818b4a2c5c31b803500f600bc081806500e20d0400480811ae2007c203862c8103169431b88c100ca15bc6bf83a9035226b42ea407b8006019403883410b4a0e9c21a842f0abe15bc2ea81a9045d00d600185a5162e18dc184806500ee01c41a0807b010222c446084a700ba00d4018806b023618043f28de5010a15bc22082a5031e112c01080dd09d2299a042c06500e20d042d2842d0ada1754381822e8103169458b863700e20d04284833680f7169458b862f00ee01c42e680030abe2c5c31b8309068200241e5849f0a120174254802f03fe110419b800500f604fc3ea407b949a0adc0f3406580f615c403b8071001220fc042800501021ffc032883a810b000c03d8ae30ae201dc0388085109601cc05b8009107e02043ff80890396178c650846308be1df41be821b0d9630943f582b90b9102263ff882f08ae072a042c07b0ae201dc0388341000a38343be89350c162132040c6690c1501ee2c28ae30ae201c403b8009000a01ec03ec077109901ee1a088610efa1cfc49a8603048e07fc02c83030a8101e658b862b159901c6038800480ef16940b7863b0b0633444f6807905ea01dc48d40798c76334403c858302de169400480db05fa06c40d6817f136e365a03cc5830c7605bc2d28ddb0c2631cc5ea80778c62102c6bf40118022373a038c07119ea202a03ac4170fc901c6004883f1016078441a806f8ff2019610d86f880b71b3c2d140558d72195c0cb8c4480a70e7c0e9404f800636cc08c880e808b002441f882f03fe2f1201ec03d17bd004e0018205145d00466128415040a342c5a18c891b09003e30c80050bce071448187da800b212c001c005008a000c02984008007004c001800f04fe002441f864100c90016007804f075e01c42448053109a0014027839f002202bc3fc4053802636ac00740458026000c3258a8b00a601143e74053801e004c0c58002808b053402980450012004442787f9063a09842bb40538026000c3258a8b0f9e003c00980030d861edc2ee80450012003c42780110ff20c7400980030d8201ec42680050ac209f2022c83f00a6116c0224053801e013c1d78070808b01ec4268013001e013c1d780030d82001400887f90cc201c2007c003002620a4007884d1ae620fc22b804f05e609fc4ba400380260114001853900120242001c045002200244278003002635cc42687f90a420e543cf8de280070114004884f002635cc42680030022145400280cb0e8a0e7405c404580a6013c1d7805b00a620fc027801300221fe441487e5106a36ac22d884d000a011439089c680a720fc02780130022003c22b884d0c8e351c59984e90d01013e40d8013009e190402a80530aae1544037807703fa266c426800f000a01d203bc055009e186c037836500a615442ab80130c8200443fc807900ee056c03e80810fc216fc3d4408180fa01d400986410f6e228441a407d858a004a03cc09909762662037c06f009d01de00880771099014e009864107ba24c40294077801e03d2029c013058a004c30d83650e3a014c4268641166601dc03a40538022) (ReplayFast.packedGroup 6 0x1e0c3a6845310921b2c39f8b810f6e08540ef811516be0074395803b0622017c780403b8d0e05e463d803b189d00c6002801f000600c400940378bce1e0c3a6877d042a2d7c06e813a8063179c3be87e508a6329441a401d8aea27a2009c84f000a007c0018919003e004c018801d160900c600f80030bce1df4009877b12021b8c0518b050a2a1f9440587f901720c340e04013909e004c00240238c460c241004013803e000c00989190a2a2e22009c013006201dc6d284a9004614b402685830226063c01b80891b4500de0c780771b2e35a406440318046007c00185e70ef624040998127039e187438f877d00aa00c422d8ad901e60ec45eb4031931e201a011c0a30a5a01342c18617013a3692009c84f000a004c01b801f00062dfc00ec0031a8e202c3fc87e5069a0ae42f2877d0dc60a742668b2a8027007c01180a30062145401b80fb1a8e0d34025805b003a1fe415c8bb9119a1e8400986cd159604aa025c037014600c428a806e806f213c002801f006e000c67685e6806f007c00185e70ef6220c3be80370a3a147c3f2880b042a019468040378046028c018809b0126028c2968191009a047c2c180911b4d00c605c807100662672011c84f000a008c018801f0006179c3bd8901069a04ca011c0a30062016400f85830c2e2a641c7848708fe012c01140318062213c00280a3153a0bac00f8003123204cc18481fa8063016400f85830c2e3694002809d017e213c00185e70ef6240404e8133024e0c242c980310906121c01186e5081e0dec0c882a9075600dc22080688063012c01180d1006600c423f81090dca103c1bd81910756385a04ec09101c5016600f884f00b2027405180050006246409381330c3a189204ec059009a2f44308888101ae033424386e504b20014427806f869a316a02cc04d0a5901561ad85ac805300a4175822880532b6c00d8228803f007c5ea850700aa373c41a801f000a00a4174806f08a500a600f8bd50a0e01540028dcf05f20ba408d834d01da01340a285890a0e024403880bb005204046d18dbc80ab007c5ea82e9000a046c02a8077026d015600f8bd500b2372c17482b7000a046c0c083f91092202c2f587870ce21dec441877d0dc61cfc1a3834903d607bc40d87b70ff202a4086821b0cee0a6c092805480b3007c174800502360164427834d1c1a1df43bd890111062c144a980a90ff2147c10d806596be21ca02cc0ed009a007c5ea82e90a0e0adc002811b012201c405d8101013a047c0c382990bcd007e002801f00b2015c25b823d025212141be8caa80b3019402c41378bd61dec44183be80b32b6c02c86170ae2001409b848682632464099412798c220d208ec45b026614641848cbf09a1007e002811b02622a7409f85eb0ef6220c02b811d037a04c454e813f19ee06ac0a080050236162c28381270bd61df43938057014613a4090801f112202742b783eb106a116c26a414182622a7407685070146001408d804d027e0504093834d028b17ac3bd89010266213a0a0cdb5031e02244df80c9023d04fe098806580a2019454e413b90e62a5a032c23d0276019209bc37d194104ce61d88348263185c56d8b3b00b2121a093c38f1849047e6d18d96823b0be4106411b800a046612f880a822f178c02d41158b2e23e2079c0f31991044e0108a9d0906035c30b40ab8146185c56d8589015603bc21b8e0306f1041604c807080cf21cc3438d550d26019a081c3230b42054c66a40ff81660aca07dcce3000903e605580b881eb024403840ef815602ea074ce03055d039e05980b881c702cc05d40938136024c01740e18c26184404f891a81bf31ec33d40dd874a1bfc380865b029e199a06dc23500ee12a44608da50452162c10040d3993e178a034c069005d021631e8084819f131c28840cb898e1432064c4c707ed02fe26385348177139441f40b989c220fa059c0b3107d02c627e883e815f140441f40ad8a0a20fa055c0ab107d029e058883e814713fc41f409f8a0620fa04dc52b107d02661fa883e8127149c41f409187e620fa012c4ed0049011618d80448117183407c40898a2614da00fc01f0b710216179853c810318f4213407d84f608c203dc865008901de2838bce80e3137c41f406b89ce20fa001c00303c50196001860080c7000c0f24061800628ba02ec0030529016e001880e809b000c329404580062142020c0030c9d00d600186548047000c261401d80061fa2009c0030f75003e001855e8013000c03b8071001e004c425861b06ca00240ff883f109a20a441a85e3149a331c3be87830ef60afc16982d107060e24393874d0e3e19dc477869f0e0e0fb46b140138006212c0098009107e01dc00785b50bc61df43c1877b0e9a1c7c00e883511ce1f944268009107e116c49a861b09e613c416a83b10cf619dc32f875b00450076009807700e2213460887e4802701dc038800f00ca16942da8013000a007402b82051a160adc09485e30efa1cfc72d84e9090e0df42a1401d801220fc038800f000a20d422d87b70bc609dc0ee87830ef61d34441871f11de018403181b7043a0e845eb8873061e0932009c0031096002441f861b0bc61df43c1877b0e7e24d4336874d0e3e004c41a88e7109a13cc27887cf04ea2e94062867b0ec20074011c3a100b604c200ec65f0e5a)) (q (ReplayFast.packedGroup 6 0x3ec011406f816601ac04c80e8804302bc01040639a5a16644608ab300c5008e01180048003000406740638002018a036c00108010106000804080d300044084035800200d2033c00110b50126000883a805f00043ff40238002213401787e50046118c0248848805f002401c87e5005e213a01bc0b1013900be2f287830e9a1dec480877d0e7e24d402c8883042a00dc017406581660abc1938e0301260264035405b891e2a5a024c5e50efa24d416a873f0ae628f4115894f0c0a05ec09780c701be041a013c5e50ef624043c1874d19d21df4604873f126a01643c38671004e039418b8ccf0cf20122013c6af19d2073401382d30d8e023c49d40598afe18140d0854080ab17943bd89010f061d343be805505921de202ac935134e1abc1e8831d188d01362f2877b1202028433b82d30ef1012e0048848807f15e42788a36800f001c03f403d8c3a2e2201dc0070f0a1a6c3bd8901111619ec353868f0222011a011c00501f620a43f2802300730004426403785ae2e8c49d402f8d5e1a841e840238bd21df412185e30efa24d416a873f0d46124433b8b6b03ba2f7c38b8caa8007000c2f14017995614fc0d18138801b179c3bd871f12021adc0cf400380861df2000c005001a00040ec8002801b000c006893d00060034324858301c20034001806901d500360028001802e008c00180010c7a25ec0428453001a032c06a82f3003617cc12888e10ae217a43be873f1c2a00ae09485408047000c0008017010a25ec229827b0046032c0018001002e25ec13d80d88047000c470897b0102022a00bc00d01f600043f2845303d220a2006c0011b52000a000c84f00022122005c21b063e077422c8066800327144248001001603ec2f180170ef9002e00680010bca1dec480877d0d960a5c0398003068217fc3e780170fca085409a800b0b3625943a385750459005e39f8003002a02545e9881b19ba20a2005c5e50ef624042ce88830f0619b43b4877d0e7e000c1a085ff042a1a8409a820b0d06248c06186e905b6067415d801702c6170c2a383b50015003600182e3000200dc00680fb002a02540114029812600ba006c00305c600040068015012a00dc011c81b10523c1c22b84e918ad00362f280010fca08540068835006e0b943be400d8fca000c0068829006e085422b81dc800321240008b0d0bca1dec4dc8001161a008c4248a530071008e000803d004600045868003012a00ac590851f0a3a1df43bd88490fca1f3c36589010b3a08543418222804700ec011800305c6012c01480ad013e00840c78db505660d5431440238046000401ec5e30efa1b2c41487b70fca01b43e7403b8046178c3bd89010c460c240348039800621ec6da803303e500ae05180288047000c04a800116421dec48082e30056008a009c03f0f6d000642489c50006000413d89ab006621ec18488490f6e09944824001800203ec01c8d4700d2004a01cc001105200e401b402f820a02e4053802e8073115c03a403780ca00a600182e30c2e2b6c07780990ace380c5ff4001800200a401b80fb1a8e004e42480130ff10006000803780060bcc018c27b0e9d000601480fb0002007e00f85e6800300a407d85e70ef624044248001075e12246f186f30a3e00dc3f240298006025400182e30052028c05580f915b500a607d85e70ef62404000802916da049a014c4a900522a746da8a53109100060008002803f1dec48081270266187474140138bce1dec4808b9d1106302c18e8b59169a304c24681dc8007001400f804d0026114c2f787e50006016200fc005003e013422980131052115c0b8401f90160154026800908a6115c01882e90242224401d859900f218dc18485e313421df43c18787121a19b4338846f007230bc09480390472094422b801f025a388c0ee87b7043a00f201dc055009a002422984570062212441a85e30efa1e0c3bd890d0e9a1c7c0b981df11de077402d86868063015402682e902422244004845309d2202c27784eb18e625f4424857104be178c3be877b0f0e1cfc4418671006220d403c863719420c2409681b517bd00c63c386710ef61c7c3c1874d0e0a1da43be873f04be115c0b981a718c6170c037803b006101be12f830f03a101560098828809b0154009806f009a001408c85e71052115c10d8b3880df0014034c0fb105207a43f24059842a21a2026c0050ff2213c02689a317110136427804d0b0625f427480550026147428f880b1052115c12f85e502061df4343890d00b61caa02ac005109e004c02a834d1052016440540559016015400185e70ef6240418986230a2a039c032c0ad013e00846d2818f01fd01564058013009a0154414834d00b1016e2ee843280b31fe412f821b0bc6040c3bd8d9d1202220c6058c1280ab160c05982e912fa0acc056809f1dcd0136002880b109e2db452d404b98e602b404f8d7680930d2c66f834880631a0c024801700610126437868311160aec1c4853e80631c2c018403b930e0e7c02440318576111c63185c2803f21243e78dfd17c90076666883480270014405801d003e351c00180130fca114c2f2877d0ef61b2c37188830ff2060405482b9139e052414d8d9302a2065c63d86bc803b0014009803101b6202c018801d095a025a00ec013195e007c00187e5103617943be877b1106) (ReplayFast.packedGroup 6 0x8a009cedd00ad001e01b80b3009a0c9c1598029031e0082000c00d00322c342f2877b0e3e0004003800d002620d428c884e800f000c00f800d016601bc02880a4800300640068003161a0d0414b800b003a28dc49d857d00a602dc00384a9000201f2003c00d161a17943e78003052e28dc2be80530f0a1a6c3db800710350076001800b001a2c342f2877d0e7e0d0423184e909e213cc03e84a910361f3c42787b7174a00ea000c001082a01ca00cc02708a6007400bc45709da000c14b85e3002e29344d0877d05a60b4449a87270c06100c00c86650e121a946b18375004900760178027003a00242298159001a20143d8882b0996283413b803f147a27bc3be87830ef613cc39f89350e9a220c02c888b00d2048c02f401d8006007c00e806b006600f2013c06d004e00bc01888290682178c3bd89010e3e00b400bc5e30efa24d427680170c0500b6001800d003e02cc03780410a2a00b2018c02f105200d40698030806b00bc41483410062005e22b84ed00060a5c2f18a4d13421df40d28403002d00c60058002805f00c4025802f006a0564004800d1c1a1df439f804f0ef61e0c3a6893508a628dc27984f1110600342a0805900d2222c091868908b61ecc02f88368097000c0388129006a27c2017c003006200bc022c045000500c60368031004f16d40ac800d009e009a01ac573009600d2022c00900f100d6424800d006a011402740498bc61dec38f800d10261eb407b8806808b000c030805100f500d60188159004f202c013884e8063000c017c01f006100360068038801f24d440687d1106e01142bf857d018a1dd40a687610a9a10a41d085a3040e070c0e78bf90cf50036006805508a601fa006c00d001e00d40248ea90bce016c3c1874d0ed21df449a802f075e1f3c405884907c21764060405b88a601b2024c049006a003c006800300b601d40268067006d00d6006800f006a000c031807f80da003e004800e807701fc01d40238e9e008a03ece9700450146028802280f707cc0114075837e008a039c771004501c6682802280d724b4011404780fe011a034c07f11e1019603f82d880c32dcc011405b9c46008a02bc0610045014e03f8d9e809b3224011404980ae008a020c87b004500f611c8022803f0b74011401d84f6008a007c00f0071006e165803c802b13b440584f10f920054008c86b062a0132007c0730092007c42780230022006c007800d00923aa42f1877b0e3e0104001881b003a24ec15b8cf71dba0ab42c08325137e0a4200ec02309d2373c00e401b909e0044024801b00a900f616981cc8037003475480030bca1dec480801b026200f4093401b8046015c0958c2507160004725801b0279004601c884f00a6004402ac073003d004600680110bc61dec41a89010a322e22029c03900930034021c0030166010c1598327055e25542b6806a8087008c00182b719122934274809c803f178c021877c802f243449a8088801b008c10780028017008c16e806480070034001805b00aa01ec2b9800d0006016c1db80530f25000e005803900aa005c001845307c2007c2f14017802e008c02a800308a6021c024803900cf178c3bd871f0efa206c39f87830e9a0f8441a818d07ad01560048002802b005440240038006213c10485e28087010c41440038006015202dc25f00d1015608c800c80a719ac12f8116802b09d43e440118022008a001c0390006002e005800c8007000c2da8159002e213c01180150bc61dec48087830e9a1c140398e83106a206c1518ce9154210ac0a14017802e0032001c00d0006002e13187ce8007003400b80730016000c0248828802f09943db400b804601fc02981590ff2122403980150bc61df43c1877b0e7e24d43a68901110620a40b3884f10363a0c3578c090af6002c00b80b5063a03c40a8824e80a71fe4006807d0bc6389c3bd890100460d5c0588d1701e9012601184ad06ae323c20a8c24805b0c2431183c2801b00e40168053001a114c2f2877d0f061dec49a874d11061fe442487b7007e0b1c51e821b09e61a24445867b00be31ea016c03900a6003422985e50efa24d402a800d00a617943be893508a6016c024802d005d016e3fc88490dd6202a02ac3e100e900be40d802f106900b6011802d1b9d014e004800c80930054011402f88b6014a00fc77d126a01d2006c039109e00342f2877b12021e0c3a6877d0e7e24d402c80550ff220d403881cd10160d34667400d80aa003401780670092086c2f2877d0ef61304395400d80fe0154006883d1002086c2f28d9d0efa1dec23a88310e7e24d4371872b11061f5c02c845d00b605444f3865f0d561af46b285410afa00c433b82b70c0e02f40c4400d803e17943bd89010f061d34674877d0e7e24d402c890d00aa003200fc055003e008c042827b01021fe2006c83510520e34006405580aa00e2044c07f185a06bc5ab4055909e179c3bd888312021e0c3a6848919d21abc3fc80551d06086c6058524810b1fe442785e50ef6220c21c87ce8103008c2318081056e1d3a040c5e50efa24d44d386e31276181420284f9017a2a9203ec02300ae373c05780b100f900c6018802280ff08840114079806a018a03bc2df15bd00360a3800c804b0f3c0124075993a20a2038c5230642188a02fc1510dde092c02f808c8047))) (q (q (ReplayFast.packedGroup 3 0x1e00480018002001c005800d0bc6005c3bd87b11062209438f80f68017010c00180b3001a001c00c801f00de010428a8b0d0612179462d877b0fae1efc41e8883029a020a003c0010032003400380fd0bca1df43c1877b0e9a24040058011146e24ec0d28017100a006c4184011802a1372005c043000f000c000800b002e20a2000c0030032000400380110092006400680fd0bca1df43bd89010f061d343938003002624ec41a82b7023a213a009c73f09e620d43e7884f0cea2e940e64011806e02cc02680130565001e00180070002006400680fd003a13c440587cf0022213a00ec019001a017407e893b056e) (ReplayFast.packedGroup 2 0xc035832d006601dc03d40098032178c3be873f126a00240058605056e00ac02b400b803200040048045001a03f42f1877d0f0e19c43bd88830f061d3400384530c3615cc0074009803200342f1877d126a001c001800108a60a5c1a0806b065a01dc586807b10ba0fe41f08a370c0a27c427981a100c9)) (q (ReplayFast.packedGroup 1 0x1cfc49a87690e9a1a6c0058a370c0a13c427984ed101620ac3d887c905a2176429f8a71021e222c33d80c1076a21bc347810b008d002e00b84ca8007) (ReplayFast.packedGroup 0 0x50072001c000845300320034004800301fa17943be87830f0a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2438909 : (runProg 6 (evenMask 217) (s2438909,get4 s2438909 0) p2438909).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h44 h48 h52 h53 h58 h59 h61 h64 h91 h112 h113 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3923 u48 48) u112 112)
  have u66 := (R (R Z3924 u48 48) u112 112)
  have u3 := (R (R Z3963 u48 48) u112 112)
  have u67 := (R (R Z3964 u48 48) u112 112)
  have u8 := (R (R Z3999 u48 48) u112 112)
  have u72 := (R (R Z4000 u48 48) u112 112)
  have u117 := (R (R (R Z4142 u48 48) u53 53) u112 112)
  have u114 := (R u121 (R u117 (R u113 Z2519 113) 117) 121)
  have u115 := (R u121 (R u117 (R u113 Z2525 113) 117) 121)
  have u97 := (R u121 (R u117 (R u113 Z2531 113) 117) 121)
  have u81 := (R u121 (R u117 (R u113 Z2532 113) 117) 121)
  have u50 := (R (R (R Z4140 u48 48) u112 112) u114 114)
  have u51 := (R (R (R Z4141 u48 48) u112 112) u115 115)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have u9 := (R u73 Z368 73)
  have good : Claims4 f s2438909 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z4089,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1196,(R u6 Z1923 6),Z3178⟩,⟨Z554,Z1415,(R Z2165 u105 105),Z3380⟩,⟨(R u71 Z727 71),Z1530,Z2362,Z3651⟩,⟨Z1001,(R u50 Z1699 50),(R Z2777 u53 53),Z3861⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4111,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1269,(R u7 Z1967 7),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R (R Z601 u5 5) u9 9),(R Z1453 u61 61),(R (R Z2219 u105 105) u123 123),Z3443⟩,⟨(R u1 Z798 1),Z1550,Z2399,Z3718⟩,⟨(R u6 Z1074 6),(R u51 Z1760 51),(R u51 Z2824 51),Z3883⟩⟩,⟨⟨⟨Z440,Z4136,Z440,Z440⟩,(R u27 Z1333 27),Z2005,Z3297⟩,⟨(R u6 Z648 6),Z1486,(R Z2272 u112 112),Z3531⟩,⟨(R (R (R Z896 u66 66) u81 81) u114 114),Z1587,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3778⟩,⟨(R u7 Z1118 7),Z1827,(R (R Z2884 u52 52) u64 64),Z4032⟩⟩,⟨⟨Z481,(R u27 Z1383 27),(R Z2086 u9 9),Z3323⟩,⟨(R u7 Z688 7),Z1510,(R (R Z2325 u105 105) u125 125),Z3589⟩,⟨(R Z976 u52 52),Z1628,(R u117 Z2729 117),Z3824⟩,⟨(R u71 Z1155 71),Z1847,Z3052,Z4053⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4093,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1204,(R u70 Z1938 70),(R (R Z3183 u58 58) u61 61)⟩,⟨Z558,Z1419,Z2170,Z3386⟩,⟨Z735,Z1534,Z2374,Z3670⟩,⟨(R (R Z1027 u5 5) u53 53),(R u50 Z1710 50),(R u117 Z2787 117),Z3866⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z4115 u48 48) u112 112),(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1291 u58 58),(R u7 Z1977 7),Z3245⟩,⟨(R u73 Z613 73),Z1462,Z2251,Z3472⟩,⟨Z845,Z1562,Z2420,Z3724⟩,⟨(R u70 Z1086 70),(R (R (R Z1795 u67 67) u97 97) u115 115),(R u117 Z2836 117),Z4016⟩⟩,⟨⟨⟨(R u73 Z450 73),(R (R Z4143 u48 48) u112 112),(R u73 Z450 73),(R u73 Z450 73)⟩,(R (R u27 Z1345 27) u59 59),(R (R Z2035 u8 8) u48 48),Z3305⟩,⟨(R u70 Z661 70),Z1491,Z2280,Z3563⟩,⟨(R u27 Z903 27),(R Z1610 u64 64),(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),Z3786⟩,⟨(R u7 Z1126 7),Z1832,Z2897,Z4037⟩⟩,⟨⟨(R u73 Z501 73),Z1387,Z2126,Z3331⟩,⟨(R u7 Z697 7),Z1514,Z2329,Z3598⟩,⟨Z986,Z1635,(R u117 (R u113 Z2738 113) 117),Z3829⟩,⟨Z1168,Z1851,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4060⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4100,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R Z1213 u72 72),(R u70 Z1946 70),(R (R Z3205 u122 122) u125 125)⟩,⟨Z574,(R Z1423 u91 91),Z2188,Z3417⟩,⟨(R (R Z763 u8 8) u48 48),(R u27 Z1540 27),(R Z2379 u112 112),Z3696⟩,⟨(R u117 Z1045 117),(R (R (R Z1743 u66 66) u97 97) u114 114),(R Z2805 u114 114),Z3875⟩⟩,⟨⟨⟨(R u73 (R u65 Z396 65) 73),Z4122,(R u73 (R u65 Z396 65) 73),(R u73 (R u65 Z396 65) 73)⟩,(R Z1295 u58 58),(R u71 Z1993 71),(R (R Z3259 u123 123) u125 125)⟩,⟨Z622,(R Z1478 u125 125),Z2258,Z3508⟩,⟨Z856,Z1570,Z2425,Z3739⟩,⟨(R u70 Z1097 70),Z1800,(R u117 Z2847 117),Z4021⟩⟩,⟨⟨⟨(R u73 Z457 73),Z4162,(R u73 Z457 73),(R u73 Z457 73)⟩,Z1375,(R (R Z2059 u72 72) u112 112),(R Z3314 u112 112)⟩,⟨(R u70 Z670 70),Z1496,(R Z2299 u61 61),Z3569⟩,⟨(R u51 (R u27 Z913 27) 51),Z1617,Z2690,Z3792⟩,⟨(R u71 Z1139 71),Z1837,Z2906,Z4044⟩⟩,⟨⟨(R (R Z525 u67 67) u91 91),Z1391,(R (R Z2141 u44 44) u58 58),Z3339⟩,⟨(R u7 Z704 7),Z1519,Z2337,Z3613⟩,⟨Z990,Z1639,Z2753,Z3837⟩,⟨Z1181,(R u117 Z1881 117),Z3097,Z4078⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4104,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u57 Z1225 57),(R u70 Z1951 70),(R Z3210 u122 122)⟩,⟨Z578,Z1449,(R (R Z2195 u44 44) u59 59),Z3434⟩,⟨(R (R Z789 u72 72) u112 112),(R u27 Z1545 27),Z2394,Z3710⟩,⟨(R u6 Z1067 6),Z1748,(R u51 Z2813 51),Z3879⟩⟩,⟨⟨⟨Z421,Z4129,Z421,Z421⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z2000 71),Z3291⟩,⟨(R u6 Z635 6),Z1482,Z2265,Z3517⟩,⟨(R Z866 u2 2),(R Z1582 u91 91),(R Z2431 u112 112),Z3757⟩,⟨(R u70 Z1103 70),(R (R Z1823 u44 44) u52 52),Z2863,Z4028⟩⟩,⟨⟨⟨Z466,Z4166,Z466,Z466⟩,(R u27 Z1379 27),(R u57 Z2072 57),Z3318⟩,⟨(R u70 Z677 70),Z1502,Z2306,Z3575⟩,⟨Z951,Z1623,(R (R Z2694 u114 114) u115 115),Z3817⟩,⟨(R u71 Z1148 71),Z1841,Z2910,Z4049⟩⟩,⟨⟨Z538,Z1395,Z2156,Z3373⟩,⟨(R u71 Z720 71),Z1525,(R Z2351 u48 48),Z3619⟩,⟨Z994,(R u1 Z1655 1),Z2767,Z3854⟩,⟨Z1190,Z1905,(R (R Z3101 u122 122) u123 123),(R (R Z4082 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),Z4090,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9)⟩,Z1198,(R u6 Z1924 6),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨Z555,Z1416,(R (R Z2166 u105 105) u122 122),Z3382⟩,⟨(R u71 Z729 71),Z1531,Z2363,Z3654⟩,⟨Z1002,(R u50 Z1701 50),(R u117 Z2781 117),Z3862⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4112,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1274,(R u7 Z1968 7),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R (R Z602 u5 5) u9 9),(R Z1454 u61 61),(R (R Z2220 u105 105) u123 123),Z3445⟩,⟨(R u1 Z800 1),(R u27 Z1552 27),Z2401,Z3719⟩,⟨(R u6 Z1076 6),(R u51 Z1763 51),(R Z2830 u53 53),Z3884⟩⟩,⟨⟨⟨(R (R Z442 u2 2) u9 9),Z4137,(R (R Z442 u2 2) u9 9),(R (R Z442 u2 2) u9 9)⟩,(R u27 Z1334 27),Z2011,Z3299⟩,⟨(R u6 Z650 6),Z1487,(R Z2274 u112 112),Z3545⟩,⟨Z898,Z1589,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3780⟩,⟨(R u7 Z1120 7),Z1828,(R (R Z2885 u52 52) u64 64),Z4034⟩⟩,⟨⟨(R u27 Z484 27),(R u27 Z1384 27),Z2117,Z3325⟩,⟨(R u7 Z691 7),Z1511,(R Z2326 u125 125),Z3591⟩,⟨(R Z977 u52 52),Z1629,(R u117 (R u113 Z2732 113) 117),Z3826⟩,⟨(R u71 Z1156 71),Z1848,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4054⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),(R (R Z4094 u48 48) u112 112),(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1207,(R u70 Z1940 70),(R (R Z3184 u58 58) u64 64)⟩,⟨Z560,Z1420,Z2181,Z3388⟩,⟨Z745,(R u27 Z1535 27),(R Z2376 u112 112),Z3689⟩,⟨Z1032,Z1730,(R u117 Z2788 117),Z3868⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4119,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1292 u58 58),(R u7 Z1978 7),Z3247⟩,⟨Z616,Z1468,Z2252,Z3488⟩,⟨Z847,Z1563,Z2421,Z3733⟩,⟨(R u70 Z1089 70),(R (R (R Z1796 u67 67) u97 97) u115 115),Z2840,Z4018⟩⟩,⟨⟨⟨(R u73 Z451 73),(R (R Z4144 u48 48) u112 112),(R u73 Z451 73),(R u73 Z451 73)⟩,(R (R u27 Z1346 27) u59 59),Z2040,Z3308⟩,⟨(R u70 Z664 70),Z1492,Z2283,Z3564⟩,⟨(R u51 Z905 51),(R Z1612 u64 64),(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59),Z3787⟩,⟨(R u7 Z1127 7),Z1833,Z2898,Z4038⟩⟩,⟨⟨(R u73 Z504 73),Z1388,Z2135,Z3333⟩,⟨(R u7 Z700 7),Z1516,Z2334,Z3602⟩,⟨Z987,Z1636,(R u117 (R u113 Z2739 113) 117),Z3830⟩,⟨Z1172,Z1852,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4061⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4101,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R Z1215 u72 72),(R u70 Z1947 70),(R (R Z3206 u122 122) u125 125)⟩,⟨Z575,(R Z1424 u91 91),(R (R Z2191 u44 44) u59 59),Z3425⟩,⟨Z771,(R u27 Z1541 27),(R Z2381 u112 112),Z3706⟩,⟨(R (R Z1051 u69 69) u81 81),(R (R (R Z1744 u66 66) u97 97) u114 114),Z2806,Z3876⟩⟩,⟨⟨⟨(R u73 (R u65 Z399 65) 73),Z4123,(R u73 (R u65 Z399 65) 73),(R u73 (R u65 Z399 65) 73)⟩,Z1307,(R u71 Z1994 71),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u73 Z625 73),(R (R Z1479 u89 89) u125 125),Z2259,Z3509⟩,⟨(R u50 Z858 50),Z1575,Z2427,Z3746⟩,⟨(R u70 Z1099 70),Z1803,(R Z2857 u115 115),Z4022⟩⟩,⟨⟨⟨Z459,Z4163,Z459,Z459⟩,(R u27 Z1376 27),(R (R Z2061 u72 72) u112 112),(R Z3315 u112 112)⟩,⟨(R u70 Z673 70),Z1497,(R Z2300 u61 61),Z3570⟩,⟨(R u51 (R u27 Z916 27) 51),Z1618,Z2691,Z3810⟩,⟨(R u71 Z1142 71),Z1838,Z2907,Z4045⟩⟩,⟨⟨Z527,Z1392,(R Z2142 u58 58),Z3341⟩,⟨(R u7 Z706 7),Z1520,Z2339,Z3614⟩,⟨Z991,(R u1 Z1644 1),(R u50 Z2764 50),Z3839⟩,⟨(R Z1184 u8 8),(R u117 Z1886 117),Z3098,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),(R (R Z4105 u48 48) u112 112),(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 (R u27 Z1229 27) 57),Z1952,Z3211⟩,⟨Z579,(R Z1450 u61 61),Z2205,Z3437⟩,⟨(R (R Z790 u72 72) u112 112),(R u27 Z1546 27),Z2395,Z3712⟩,⟨(R u6 Z1069 6),(R u51 Z1749 51),Z2814,Z3880⟩⟩,⟨⟨⟨Z433,Z4130,Z433,Z433⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z2002 71),Z3292⟩,⟨(R u6 Z638 6),Z1483,Z2269,Z3519⟩,⟨Z882,(R Z1583 u91 91),(R Z2432 u112 112),Z3763⟩,⟨Z1105,(R (R Z1824 u44 44) u52 52),(R (R Z2880 u52 52) u64 64),Z4029⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4167,(R Z473 u66 66),(R Z473 u66 66)⟩,(R u27 Z1380 27),(R u57 Z2076 57),Z3319⟩,⟨(R u70 Z679 70),Z1505,Z2311,Z3577⟩,⟨Z952,Z1624,(R (R Z2695 u114 114) u115 115),Z3818⟩,⟨(R u71 Z1150 71),Z1842,Z2911,Z4050⟩⟩,⟨⟨(R Z551 u44 44),Z1412,Z2158,Z3375⟩,⟨(R u71 Z721 71),Z1526,(R Z2353 u48 48),Z3620⟩,⟨Z997,(R Z1661 u49 49),Z2768,Z3858⟩,⟨Z1191,(R u6 Z1918 6),(R (R Z3102 u122 122) u123 123),Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z4091,Z141,Z141⟩,Z1200,(R u6 Z1925 6),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z556,Z1417,(R (R Z2167 u105 105) u122 122),Z3384⟩,⟨(R u71 Z730 71),Z1532,Z2365,Z3656⟩,⟨Z1003,(R u50 Z1705 50),(R u117 Z2782 117),Z3863⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4113,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1275,(R u7 Z1973 7),(R (R Z3236 u59 59) u64 64)⟩,⟨Z610,Z1456,(R Z2221 u123 123),Z3446⟩,⟨(R u1 Z804 1),(R u27 Z1553 27),(R Z2404 u48 48),Z3721⟩,⟨(R u6 Z1077 6),(R Z1768 u3 3),(R u117 Z2834 117),Z3886⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u9 9),Z4138,(R (R Z443 u2 2) u9 9),(R (R Z443 u2 2) u9 9)⟩,(R u27 Z1336 27),Z2023,Z3301⟩,⟨(R u6 Z651 6),Z1488,(R Z2275 u112 112),Z3546⟩,⟨(R u27 Z900 27),Z1595,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3783⟩,⟨(R u7 Z1122 7),Z1830,Z2890,Z4035⟩⟩,⟨⟨(R u27 Z493 27),(R u27 Z1385 27),Z2122,Z3327⟩,⟨(R u7 Z694 7),Z1512,(R (R Z2327 u105 105) u125 125),Z3593⟩,⟨Z979,Z1633,(R u117 (R u113 Z2733 113) 117),Z3827⟩,⟨Z1158,Z1849,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R (R Z4055 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨Z187,Z4098,Z187,Z187⟩,(R Z1210 u72 72),(R u70 Z1941 70),Z3198⟩,⟨Z561,Z1421,Z2183,Z3390⟩,⟨Z751,Z1538,(R Z2377 u112 112),Z3690⟩,⟨(R u117 Z1034 117),(R (R Z1741 u66 66) u97 97),Z2793,Z3873⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4120,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1293 u58 58),(R u71 Z1988 71),Z3257⟩,⟨(R u73 Z618 73),(R (R Z1476 u89 89) u125 125),Z2253,Z3491⟩,⟨(R u50 Z849 50),Z1564,Z2422,Z3735⟩,⟨(R u70 Z1091 70),(R (R (R Z1798 u67 67) u97 97) u115 115),Z2841,Z4019⟩⟩,⟨⟨⟨(R u73 Z453 73),(R (R Z4145 u48 48) u112 112),(R u73 Z453 73),(R u73 Z453 73)⟩,(R (R u27 Z1347 27) u59 59),Z2043,(R Z3311 u112 112)⟩,⟨(R u70 Z667 70),Z1493,Z2289,Z3566⟩,⟨(R u51 (R u27 Z907 27) 51),(R Z1613 u64 64),(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),Z3789⟩,⟨(R u7 Z1129 7),Z1834,Z2902,Z4039⟩⟩,⟨⟨Z507,Z1389,(R (R Z2138 u44 44) u58 58),Z3335⟩,⟨(R u7 Z701 7),Z1517,Z2335,Z3603⟩,⟨Z988,Z1637,(R u117 (R u113 Z2745 113) 117),Z3833⟩,⟨Z1174,(R (R Z1875 u5 5) u53 53),Z3095,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4102,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u57 (R u27 Z1220 27) 57),(R u70 Z1949 70),(R (R Z3207 u122 122) u125 125)⟩,⟨Z576,(R Z1426 u91 91),(R (R Z2193 u44 44) u59 59),Z3432⟩,⟨Z777,Z1543,Z2382,Z3707⟩,⟨Z1057,(R (R Z1745 u66 66) u114 114),(R u51 Z2811 51),Z3877⟩⟩,⟨⟨⟨(R u73 (R u65 Z405 65) 73),(R (R Z4124 u48 48) u112 112),(R u73 (R u65 Z405 65) 73),(R u73 (R u65 Z405 65) 73)⟩,Z1312,(R u71 Z1997 71),(R Z3261 u125 125)⟩,⟨(R Z630 u69 69),(R (R Z1480 u89 89) u125 125),Z2263,Z3512⟩,⟨(R u50 Z860 50),Z1576,(R Z2429 u112 112),Z3749⟩,⟨(R u70 Z1100 70),Z1812,Z2859,Z4023⟩⟩,⟨⟨⟨Z460,Z4164,Z460,Z460⟩,(R u27 Z1377 27),(R u57 Z2067 57),(R Z3316 u112 112)⟩,⟨(R u70 Z674 70),Z1499,(R Z2301 u61 61),Z3572⟩,⟨(R (R (R (R Z948 u67 67) u81 81) u91 91) u115 115),Z1620,Z2692,Z3813⟩,⟨(R u71 Z1144 71),Z1839,Z2908,Z4046⟩⟩,⟨⟨Z528,Z1393,(R (R Z2143 u44 44) u58 58),Z3351⟩,⟨(R u71 Z714 71),Z1522,Z2346,Z3615⟩,⟨Z992,(R u1 Z1647 1),(R u50 Z2765 50),Z3840⟩,⟨(R Z1186 u8 8),(R u117 Z1892 117),(R (R Z3099 u122 122) u123 123),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4109,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 (R u27 Z1231 27) 57),Z1958,Z3231⟩,⟨Z580,(R Z1451 u61 61),Z2214,Z3439⟩,⟨(R (R Z791 u72 72) u112 112),(R u27 Z1547 27),Z2396,Z3713⟩,⟨(R u6 Z1071 6),(R u51 Z1752 51),Z2815,Z3881⟩⟩,⟨⟨⟨Z434,Z4131,Z434,Z434⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z2003 71),Z3294⟩,⟨(R u6 Z642 6),Z1484,(R Z2270 u112 112),Z3521⟩,⟨(R (R (R Z894 u66 66) u81 81) u114 114),(R Z1585 u91 91),(R Z2433 u112 112),Z3775⟩,⟨Z1110,(R (R Z1825 u44 44) u52 52),(R (R Z2881 u52 52) u64 64),Z4030⟩⟩,⟨⟨Z474,(R u27 Z1381 27),(R u57 Z2078 57),Z3320⟩,⟨Z682,Z1508,Z2317,Z3578⟩,⟨(R Z973 u52 52),Z1625,(R (R Z2696 u114 114) u115 115),Z3820⟩,⟨(R u71 Z1152 71),Z1843,(R u57 Z2928 57),Z4051⟩⟩,⟨⟨(R Z552 u44 44),Z1413,Z2161,Z3376⟩,⟨(R u71 Z723 71),Z1528,Z2360,Z3629⟩,⟨Z998,Z1693,(R u50 Z2770 50),Z3859⟩,⟨Z1193,(R u6 Z1920 6),(R Z3104 u122 122),Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z4092,Z161,Z161⟩,Z1202,(R u70 Z1935 70),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨Z557,Z1418,(R (R Z2168 u105 105) u122 122),Z3385⟩,⟨(R u71 Z732 71),Z1533,Z2372,Z3661⟩,⟨Z1004,(R u50 Z1707 50),(R u117 Z2783 117),Z3864⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4114,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1277,(R u7 Z1976 7),(R (R Z3237 u59 59) u61 61)⟩,⟨(R u73 Z612 73),Z1457,(R (R Z2222 u105 105) u123 123),Z3470⟩,⟨(R u1 Z806 1),Z1558,Z2419,Z3722⟩,⟨Z1079,Z1777,(R u117 Z2835 117),Z4015⟩⟩,⟨⟨⟨(R (R Z446 u2 2) u9 9),Z4139,(R (R Z446 u2 2) u9 9),(R (R Z446 u2 2) u9 9)⟩,(R (R u27 Z1344 27) u59 59),(R (R Z2033 u8 8) u48 48),Z3303⟩,⟨(R u6 Z653 6),Z1490,Z2276,Z3550⟩,⟨(R u51 Z902 51),(R Z1609 u64 64),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3784⟩,⟨(R u7 Z1124 7),Z1831,Z2896,Z4036⟩⟩,⟨⟨(R (R Z496 u3 3) u9 9),Z1386,Z2124,Z3328⟩,⟨(R u7 Z695 7),Z1513,(R (R Z2328 u105 105) u125 125),Z3596⟩,⟨Z981,Z1634,(R u117 Z2736 117),Z3828⟩,⟨Z1163,Z1850,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4059⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4099,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R Z1212 u72 72),(R u70 Z1944 70),Z3200⟩,⟨Z566,(R Z1422 u91 91),Z2185,Z3415⟩,⟨(R (R Z761 u8 8) u48 48),(R u27 Z1539 27),(R Z2378 u112 112),Z3691⟩,⟨(R u117 Z1039 117),(R (R (R Z1742 u66 66) u97 97) u114 114),Z2794,Z3874⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4121,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1294 u58 58),(R u71 Z1991 71),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u73 Z619 73),(R (R Z1477 u89 89) u125 125),Z2257,Z3495⟩,⟨(R u50 Z854 50),Z1569,Z2424,Z3737⟩,⟨(R u70 Z1095 70),Z1799,(R u117 Z2846 117),Z4020⟩⟩,⟨⟨⟨(R u73 Z454 73),(R (R Z4146 u48 48) u112 112),(R u73 Z454 73),(R u73 Z454 73)⟩,(R (R u27 Z1348 27) u59 59),Z2049,(R Z3313 u112 112)⟩,⟨(R u70 Z668 70),Z1494,(R Z2297 u61 61),Z3568⟩,⟨(R u51 Z911 51),Z1614,(R (R (R u51 Z2619 51) u52 52) u59 59),Z3791⟩,⟨(R u7 Z1130 7),Z1836,Z2903,(R (R Z4040 u48 48) u112 112)⟩⟩,⟨⟨(R u73 Z513 73),Z1390,(R (R Z2140 u44 44) u58 58),Z3337⟩,⟨(R u7 Z703 7),Z1518,Z2336,Z3610⟩,⟨Z989,Z1638,(R (R u117 Z2750 117) u125 125),Z3835⟩,⟨Z1178,(R (R Z1876 u5 5) u53 53),Z3096,Z4077⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4103,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u57 Z1223 57),(R u70 Z1950 70),(R (R Z3209 u122 122) u125 125)⟩,⟨Z577,Z1428,(R (R Z2194 u44 44) u59 59),Z3433⟩,⟨(R (R Z787 u72 72) u112 112),Z1544,Z2393,Z3708⟩,⟨(R u6 Z1063 6),Z1746,(R u51 Z2812 51),Z3878⟩⟩,⟨⟨⟨(R (R (R u73 Z417 73) u89 89) u105 105),Z4128,(R (R (R u73 Z417 73) u89 89) u105 105),(R (R (R u73 Z417 73) u89 89) u105 105)⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z1999 71),(R (R Z3263 u123 123) u125 125)⟩,⟨Z633,Z1481,Z2264,Z3515⟩,⟨(R u50 Z863 50),(R Z1581 u91 91),(R Z2430 u112 112),Z3756⟩,⟨(R u70 Z1102 70),(R (R Z1820 u44 44) u52 52),Z2862,(R (R Z4024 u48 48) u112 112)⟩⟩,⟨⟨⟨Z463,Z4165,Z463,Z463⟩,(R u27 Z1378 27),(R u57 Z2070 57),Z3317⟩,⟨(R u70 Z676 70),Z1500,Z2304,Z3574⟩,⟨(R (R (R (R Z950 u67 67) u81 81) u91 91) u115 115),Z1621,Z2693,Z3816⟩,⟨(R u71 Z1146 71),Z1840,Z2909,Z4047⟩⟩,⟨⟨Z529,Z1394,Z2154,Z3372⟩,⟨(R u71 Z717 71),Z1523,Z2348,Z3616⟩,⟨Z993,(R u1 Z1649 1),(R u50 Z2766 50),Z3841⟩,⟨(R Z1187 u8 8),(R (R Z1900 u69 69) u97 97),(R (R Z3100 u122 122) u123 123),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4110,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1234 57),(R u7 Z1965 7),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z590,(R Z1452 u61 61),(R (R Z2217 u105 105) u123 123),Z3441⟩,⟨(R u1 Z795 1),Z1549,Z2398,Z3716⟩,⟨(R u6 Z1073 6),(R u51 Z1754 51),(R u51 Z2823 51),Z3882⟩⟩,⟨⟨⟨Z437,(R (R Z4132 u48 48) u112 112),Z437,Z437⟩,(R Z1321 u122 122),(R u71 Z2004 71),Z3295⟩,⟨(R u6 Z647 6),Z1485,(R Z2271 u112 112),Z3524⟩,⟨(R (R (R Z895 u66 66) u81 81) u114 114),(R Z1586 u91 91),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3776⟩,⟨(R u7 Z1116 7),Z1826,(R Z2883 u64 64),Z4031⟩⟩,⟨⟨(R u27 Z480 27),(R u27 Z1382 27),(R u57 Z2081 57),Z3321⟩,⟨Z686,Z1509,(R (R Z2323 u105 105) u125 125),Z3579⟩,⟨(R Z975 u52 52),Z1626,(R (R Z2697 u114 114) u115 115),Z3823⟩,⟨(R u71 Z1153 71),Z1846,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u61 61),Z4052⟩⟩,⟨⟨(R Z553 u44 44),Z1414,(R (R Z2164 u105 105) u122 122),Z3378⟩,⟨(R u71 Z726 71),Z1529,Z2361,Z3644⟩,⟨Z1000,(R u50 Z1696 50),(R u50 Z2771 50),Z3860⟩,⟨Z1194,(R u6 Z1921 6),Z3158,Z4088⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2438909 ok2438909)
