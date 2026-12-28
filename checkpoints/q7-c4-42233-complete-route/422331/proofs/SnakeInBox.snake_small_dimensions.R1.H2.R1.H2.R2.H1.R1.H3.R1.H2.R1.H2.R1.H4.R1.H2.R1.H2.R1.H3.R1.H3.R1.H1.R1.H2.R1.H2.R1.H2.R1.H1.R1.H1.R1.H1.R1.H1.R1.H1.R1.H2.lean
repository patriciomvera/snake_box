import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2398605 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 131954818023496) (lf 286739) (lf 286739)) (lf 11584834533905444192282) (lf 2072733) (lf 136904835801273)) (node (lf 101715094462613) (lf 15369576645) (lf 15772475619) (lf 3244301)) (node (lf 123156108132508) (lf 5167996997) (lf 129207851638955) (lf 3342667)) (node (lf 7449468971) (lf 12617996333166656897094) (lf 132507192090799) (lf 3441021))) (node (node (node (lf 1679533) (lf 136354072559706) (lf 1679533) (lf 1679533)) (lf 4094074909) (lf 69825364418639) (lf 210015244632158)) (node (lf 87421711769747) (lf 118211393167559) (lf 129757943210210) (lf 3162395)) (node (lf 55528894341157) (lf 5436465227) (lf 62129722662957) (lf 3375457)) (node (lf 401455) (lf 53332287348761) (lf 1974385) (lf 123155503644696))) (node (node (node (lf 10403094675) (lf 128658296356966) (lf 10403094675) (lf 10403094675)) (lf 139650796044462) (lf 140202699579551) (lf 1148553160883421374)) (node (lf 4093878293) (lf 12101460473106039095364) (lf 9076843046387410583718) (lf 3195187)) (node (lf 58827831894059) (lf 16040714439) (lf 132507057823949) (lf 3506535)) (node (lf 11363464596172608782372) (lf 15101272265) (lf 132506789224625) (lf 131953475846196))) (node (node (lf 47830836387863) (lf 6644392003) (lf 9445746397715736690848) (lf 3195139)) (node (lf 12819112095) (lf 1663051) (lf 1117020816129425608) (lf 3547567)) (node (lf 1417261) (lf 132506252353737) (lf 62129856897103) (lf 3391859)) (node (lf 466969) (lf 14967070875) (lf 17114783975) (lf 109963645616186)))) (node (node (node (node (lf 1597587) (lf 119861129461846) (lf 1597587) (lf 1597587)) (lf 104466155389082) (lf 53332690034767) (lf 1121531562716496056)) (node (lf 6789122479188201341064) (lf 47833655337027) (lf 15772442787) (lf 3244303)) (node (lf 3422871587) (lf 12249124497688531386436) (lf 1062978719843958954) (lf 3342673)) (node (lf 91277957943850287122169894) (lf 122610110881991) (lf 140203773485287) (lf 3359103))) (node (node (node (lf 1695903) (lf 126458870415456) (lf 1695903) (lf 1695903)) (lf 68723570810909) (lf 140202833862875) (lf 141304358953199)) (node (lf 120407194820755) (lf 127007486173379) (lf 1892455) (lf 3162407)) (node (lf 56628003266595) (lf 6375989323) (lf 68726792429613) (lf 3490145)) (node (lf 7583703085) (lf 66526963769417) (lf 1657386792661942320) (lf 136349643374616))) (node (node (node (lf 29138736029715) (lf 139653412798566) (lf 29138736029715) (lf 29138736029715)) (lf 4228358193) (lf 1843297) (lf 141304358969585)) (node (lf 1286293) (lf 128106595147973) (lf 136904835916005) (lf 3473717)) (node (lf 102816082665643) (lf 53331750412361) (lf 139104127590605) (lf 3457387)) (node (lf 12349513876) (lf 14564270233) (lf 9445818464107209818288) (lf 1523770))) (node (node (lf 118208171548823) (lf 13624729795) (lf 6778806339) (lf 3293443)) (node (lf 14966579355) (lf 12175256455500821782594) (lf 61030211084363) (lf 3227975)) (node (lf 90673421238059478307651620) (lf 1080987069898653896) (lf 69826438324327) (lf 3375481)) (node (lf 136901614280857) (lf 1843419) (lf 2039929) (lf 126456320278586)))) (node (node (node (node (lf 4899151881) (lf 128657222615126) (lf 4899151881) (lf 4899151881)) (lf 4094124077) (lf 53332690001951) (lf 208915598770236)) (node (lf 7969822190145161576584) (lf 56630687899719) (lf 1603340847750594628) (lf 3178773)) (node (lf 15235113123) (lf 15906480331) (lf 68727060930667) (lf 3473751)) (node (lf 16040468655) (lf 1108007568621101254) (lf 140203773485231) (lf 3473791))) (node (node (node (lf 1543675923) (lf 138553498501216) (lf 1543675923) (lf 1543675923)) (lf 8523341883) (lf 140202833862863) (lf 141304358756543)) (node (lf 981871590655615122) (lf 1035941177416278210) (lf 1612345298024710182) (lf 3457321)) (node (lf 15436406946) (lf 7449862223) (lf 132507057873101) (lf 3391845)) (node (lf 16107577518) (lf 15101272279) (lf 132507192107185) (lf 102266661453876))) (node (node (node (lf 10268876947) (lf 139653681234026) (lf 10268876947) (lf 10268876947)) (lf 1441185969646010400) (lf 12986944728738332016672) (lf 141304224751841)) (node (lf 4228128799) (lf 128107668906181) (lf 136904835915977) (lf 3522875)) (node (lf 129205167038635) (lf 62128917192781) (lf 8855504637150434525356) (lf 3375473)) (node (lf 1482900) (lf 136903761928345) (lf 811059) (lf 1835104))) (node (node (lf 117658348609682) (lf 1613893) (lf 6913024035) (lf 3449251)) (node (lf 53328528793625) (lf 120410416439491) (lf 13355929156955920744490) (lf 3424585)) (node (lf 129754184655018) (lf 6107586627) (lf 69826438324271) (lf 3473785)) (node (lf 1531963) (lf 16980336845) (lf 206716306915384) (lf 138550948364346)))) (node (node (node (node (lf 630829) (lf 139652339056726) (lf 630829) (lf 630829)) (lf 33539064504349) (lf 69825364451415) (lf 17249050861)) (node (lf 50031738724379) (lf 12027736546106405347394) (lf 128108474425541) (lf 3277079)) (node (lf 55528894275619) (lf 1679557) (lf 59930565189677) (lf 3440987)) (node (lf 12819226791) (lf 1108007568553853078) (lf 9372026984762366017710) (lf 102264782405656))) (node (node (node (lf 3422740499) (lf 131956697071716) (lf 3422740499) (lf 3422740499)) (lf 69823216705567) (lf 122610245099679) (lf 1153061708850118878)) (node (lf 1946378261) (lf 1646665) (lf 127008828350631) (lf 3260715)) (node (lf 1333096279248781320) (lf 16040730831) (lf 130307900350637) (lf 3359079)) (node (lf 3959840803) (lf 136904298930391) (lf 141303419347177) (lf 123157382692916))) (node (node (node (lf 12147990677) (lf 138555109113976) (lf 12147990677) (lf 12147990677)) (lf 5033730115) (lf 123710025179345) (lf 1157564758855909600)) (node (lf 4228112407) (lf 8560226109437932765320) (lf 136905372803273) (lf 3440961)) (node (lf 129205167022243) (lf 12396716473473078771788) (lf 69826572574827) (lf 3482023)) (node (lf 8120639541) (lf 1558297154224275530) (lf 2015458) (lf 1966192))) (node (node (lf 84628054252196339615170568) (lf 1459221259950268482) (lf 15504023779) (lf 3383707)) (node (lf 6509830173) (lf 981897982156300482) (lf 130307900334251) (lf 3195211)) (node (lf 4228259887) (lf 1613973) (lf 110621361578709332299202606) (lf 3219847)) (node (lf 34638576115739) (lf 1843357) (lf 136905775456441) (lf 123158724870216))))) (node (node (node (node (node (lf 548883) (lf 136352864600136) (lf 548883) (lf 548883)) (lf 105015911211163) (lf 1135030266031079580) (lf 1153058410315186392)) (node (lf 101715631349911) (lf 15369609413) (lf 15504007363) (lf 3326221)) (node (lf 2617548835) (lf 7315497035) (lf 1071986469458690250) (lf 3490125)) (node (lf 4228243495) (lf 12617996333166656897046) (lf 140203907735783) (lf 3473789))) (node (node (node (lf 13691617436) (lf 138553095848026) (lf 13691617436) (lf 13691617436)) (lf 8389107765) (lf 69825364418591) (lf 210015244632126)) (node (lf 102815008792731) (lf 127007486189767) (lf 127558718603460) (lf 3195163)) (node (lf 1368103) (lf 6376005711) (lf 68727060930637) (lf 3408225)) (node (lf 7583703087) (lf 66526426882121) (lf 62129856946225) (lf 125354526933016))) (node (node (node (lf 10403111059) (lf 131956831289446) (lf 10403111059) (lf 10403111059)) (lf 139650796044446) (lf 8265145767599913156766) (lf 141304359002361)) (node (lf 10537361557) (lf 12101460469257547055112) (lf 9076870068535266164902) (lf 3375413)) (node (lf 58827831861283) (lf 16040845519) (lf 132507057823917) (lf 3359083)) (node (lf 11363464596172608782356) (lf 16711950553) (lf 9445818464107210014928) (lf 136351522422836))) (node (node (lf 1252017190694215698) (lf 13356277955) (lf 1859683) (lf 3219847)) (node (lf 14966595743) (lf 58829979623499) (lf 1117024664621465800) (lf 3178821)) (node (lf 3288703019) (lf 1008921229322191048) (lf 62129856897071) (lf 3424627)) (node (lf 991289) (lf 14698504347) (lf 17114783959) (lf 117660227125306)))) (node (node (node (node (lf 1597603) (lf 123159664394326) (lf 1597603) (lf 1597603)) (lf 12550750362) (lf 69825498701915) (lf 1153058409375531192)) (node (lf 7969714099905612644488) (lf 56629748359235) (lf 8634112179769926238370) (lf 3260687)) (node (lf 6644129827) (lf 14027432139) (lf 1071985919098699946) (lf 3359063)) (node (lf 11879702699) (lf 122610110881943) (lf 131407411994831) (lf 3383707))) (node (node (node (lf 1695919) (lf 128657893703776) (lf 1695919) (lf 1695919)) (lf 1564735) (lf 123710025162959) (lf 141304358953183)) (node (lf 120409073901723) (lf 127008023044291) (lf 61029808136231) (lf 3227943)) (node (lf 1324114368627269666) (lf 7449731147) (lf 110016824881924623630434348) (lf 3514795)) (node (lf 925745) (lf 53332287234073) (lf 1657386792527724592) (lf 138548666662936))) (node (node (node (lf 29139004497941) (lf 131957099724906) (lf 29139004497941) (lf 29139004497941)) (lf 4228358177) (lf 1585320401457315920) (lf 141304358969569)) (node (lf 1302559) (lf 119311039013063) (lf 128108608659657) (lf 3522869)) (node (lf 129204361732267) (lf 62128917192783) (lf 139104127590573) (lf 3195245)) (node (lf 1507509) (lf 16711884953) (lf 9445818464106941382832) (lf 1638472))) (node (node (lf 118208171532435) (lf 15235342531) (lf 6778806307) (lf 3326211)) (node (lf 12819095703) (lf 12175328513094859710530) (lf 61030076801067) (lf 3342663)) (node (lf 11879686315) (lf 6107619411) (lf 61030076833871) (lf 3408249)) (node (lf 12416614552) (lf 1794253) (lf 25233924184) (lf 128655343566906)))) (node (node (node (node (lf 145140366901257) (lf 131955757547606) (lf 145140366901257) (lf 145140366901257)) (lf 4094124061) (lf 69825498701903) (lf 25502392380)) (node (lf 7969822190145161560200) (lf 56630687883331) (lf 1603340847750594596) (lf 3227925)) (node (lf 124256223805603) (lf 14027432133) (lf 62129722712109) (lf 3490135)) (node (lf 11745452199) (lf 999917878962077846) (lf 140203773452495) (lf 3506559))) (node (node (node (lf 1812111379) (lf 139653010145376) (lf 1812111379) (lf 1812111379)) (lf 8523341871) (lf 140202833862815) (lf 140204310388927)) (node (lf 981886983818403986) (lf 1035945575462789314) (lf 131407277777123) (lf 3506473)) (node (lf 15436464295) (lf 14027448523) (lf 132507057873069) (lf 3424613)) (node (lf 3959857203) (lf 14564384969) (lf 141303419363561) (lf 109963242962996))) (node (node (node (lf 10537312403) (lf 136355548954736) (lf 10537312403) (lf 10537312403)) (lf 1441185969377509408) (lf 1585320401054597152) (lf 141303956250849)) (node (lf 6375612447) (lf 128106595131529) (lf 136905372803301) (lf 3350935)) (node (lf 102816082649251) (lf 62128917192777) (lf 9298240007368015970476) (lf 3408241)) (node (lf 1515577) (lf 9150593986187843141784) (lf 679987) (lf 1867876))) (node (node (lf 1253401) (lf 55530236715075) (lf 7181459523) (lf 3482023)) (node (lf 6509830175) (lf 129206509461699) (lf 13355938164155175485482) (lf 3457353)) (node (lf 1433647) (lf 6107586579) (lf 69826438291535) (lf 3506553)) (node (lf 34638710399027) (lf 16980336797) (lf 206716306915384) (lf 139650460008506)))) (node (node (node (node (lf 147339658756124) (lf 123159932829786) (lf 147339658756124) (lf 147339658756124)) (lf 68723570860085) (lf 52232909938719) (lf 17181941996)) (node (lf 50031738707987) (lf 113812943986883) (lf 130307497681093) (lf 3408153)) (node (lf 3557138469) (lf 15906480325) (lf 68726792478797) (lf 3490139)) (node (lf 16040452263) (lf 1777753) (lf 8855513644349823500462) (lf 109961363914776))) (node (node (node (lf 5570224147) (lf 136354743648356) (lf 5570224147) (lf 5570224147)) (lf 140200551866543) (lf 140202699612367) (lf 1153061708850118846)) (node (lf 4093878299) (lf 44535120453701) (lf 9076870068535266394310) (lf 3309867)) (node (lf 1333096279248764936) (lf 13893198023) (lf 139104127639757) (lf 3408231)) (node (lf 3959840787) (lf 136903762043081) (lf 141303419347121) (lf 125356405981236))) (node (node (node (lf 810733705035423890) (lf 139654620758136) (lf 810733705035423890) (lf 810733705035423890)) (lf 5033746499) (lf 141302345490641) (lf 1157563659344281824)) (node (lf 6375596055) (lf 8560262138234951729288) (lf 9150666052579048063176) (lf 3473729)) (node (lf 837765199746654370) (lf 123709085573321) (lf 62129856929871) (lf 3506545)) (node (lf 3825639449) (lf 1558297154224275482) (lf 17114800375) (lf 2031736))) (node (node (lf 84628054252200188107210760) (lf 13490495683) (lf 15772459235) (lf 3178761)) (node (lf 6509830169) (lf 1053955576194228418) (lf 130307900137643) (lf 3244363)) (node (lf 7449485359) (lf 14497120404) (lf 132507192090855) (lf 3375485)) (node (lf 11584834534455804051498) (lf 16980385997) (lf 141303956185305) (lf 125357748158536))))) (node (node (node (node (node (lf 141841429446674) (lf 138551887888456) (lf 141841429446674) (lf 141841429446674)) (lf 12752216234) (lf 1826911) (lf 1153058410315186360)) (node (lf 101715094446217) (lf 1026932878649893058) (lf 15504007331) (lf 3162383)) (node (lf 2885984291) (lf 5436448837) (lf 1071986469458690218) (lf 3178833)) (node (lf 7449468967) (lf 12617969311018801217558) (lf 140203907735759) (lf 3506557))) (node (node (node (lf 148439304618014) (lf 139652607492186) (lf 148439304618014) (lf 148439304618014)) (lf 8389107757) (lf 105784551419033653416149022) (lf 210015244501054)) (node (lf 102814874558611) (lf 127008023060679) (lf 129757741859012) (lf 3244315)) (node (lf 6912532515) (lf 7449747535) (lf 68727060930605) (lf 3440993)) (node (lf 401453) (lf 48934106505241) (lf 1657386792662171728) (lf 126454038577176))) (node (node (node (lf 84672462880915) (lf 136354877866086) (lf 84672462880915) (lf 84672462880915)) (lf 139650795946142) (lf 9371954918370892693662) (lf 141304359002353)) (node (lf 1286299) (lf 12101460473106039095304) (lf 9076870067985174806694) (lf 3391797)) (node (lf 10994520702001000833058) (lf 8781650092566125297862) (lf 139104396091597) (lf 3391851)) (node (lf 11363446580124630417428) (lf 15101272217) (lf 9445818464107210014896) (lf 138550545711156))) (node (node (lf 1252047977422446610) (lf 13624713411) (lf 6913040483) (lf 3227907)) (node (lf 10671579287) (lf 58829979639883) (lf 1117024664621449416) (lf 3195205)) (node (lf 7315267629) (lf 1080978823360118984) (lf 69826572574799) (lf 3506547)) (node (lf 8120639513) (lf 122610245001371) (lf 16577781975) (lf 123157785346106)))) (node (node (node (node (lf 13020446866) (lf 125358687682646) (lf 13020446866) (lf 13020446866)) (lf 104466155389082) (lf 53332690034719) (lf 2072701)) (node (lf 7969822190145161576596) (lf 47834058006599) (lf 1876069) (lf 3293455)) (node (lf 11476983971) (lf 13758980293) (lf 1941613) (lf 3408215)) (node (lf 11879702695) (lf 122609976533143) (lf 131407411994799) (lf 3408255))) (node (node (node (lf 13825851550) (lf 131956428636256) (lf 13825851550) (lf 13825851550)) (lf 4228341807) (lf 140202833862871) (lf 141304358953151)) (node (lf 120409073868947) (lf 127008023109831) (lf 1612349146651181126) (lf 3408169)) (node (lf 127005338427555) (lf 6375989319) (lf 132507057873125) (lf 3309923)) (node (lf 132503030849709) (lf 66526963769369) (lf 141303419363565) (lf 139648178307096))) (node (node (node (lf 1243008891927830546) (lf 136355146301546) (lf 1243008891927830546) (lf 1243008891927830546)) (lf 4228259873) (lf 1585320401457315872) (lf 141304358904033)) (node (lf 2214846491) (lf 128107668906183) (lf 136905372803303) (lf 3359035)) (node (lf 102815948431523) (lf 53331750395977) (lf 9298240007368016167116) (lf 3285391)) (node (lf 12349513876) (lf 136904298930377) (lf 9445818463007429755056) (lf 1753174))) (node (node (lf 86871620378770) (lf 15235375299) (lf 7181492323) (lf 3350935)) (node (lf 14966579351) (lf 129206509478091) (lf 13355938164705535475786) (lf 3375433)) (node (lf 15906218155) (lf 5839151171) (lf 61030076833839) (lf 3424633)) (node (lf 16644513972) (lf 2072795) (lf 25233924152) (lf 131953878499386)))) (node (node (node (node (lf 1245321) (lf 136353804124246) (lf 1245321) (lf 1245321)) (lf 8389107771) (lf 69825498701855) (lf 208915598770236)) (node (lf 1269787) (lf 56630687948871) (lf 1603336999258325028) (lf 3277077)) (node (lf 3557072931) (lf 1712333) (lf 68726792478821) (lf 3359067)) (node (lf 12819226795) (lf 1108007568621101206) (lf 140203773452463) (lf 3539327))) (node (node (node (lf 5570207763) (lf 126459138850916) (lf 5570207763) (lf 5570207763)) (lf 8523341855) (lf 122610245099727) (lf 140204310257855)) (node (lf 1286173) (lf 1035945575865450695) (lf 128108608643271) (lf 3162411)) (node (lf 3288653861) (lf 14027448519) (lf 139104127639781) (lf 3457381)) (node (lf 3557187619) (lf 16711885015) (lf 132507192074449) (lf 117659824472116))) (node (node (node (lf 12147925139) (lf 138554572243056) (lf 12147925139) (lf 12147925139)) (lf 1441184869865881632) (lf 15101321433) (lf 1157564759124410592)) (node (lf 4228112411) (lf 8560262142083443769540) (lf 132506789388489) (lf 3375425)) (node (lf 129204361715875) (lf 12396644407632502292552) (lf 1957999) (lf 3441009)) (node (lf 466997) (lf 1794139) (lf 203416228479026) (lf 1884262))) (node (node (lf 84626873552489231146975240) (lf 55530505183301) (lf 7181459491) (lf 3514795)) (node (lf 2214830105) (lf 129207314800843) (lf 131407546245323) (lf 3490121)) (node (lf 3288719403) (lf 1777861) (lf 69826438291503) (lf 3539321)) (node (lf 34638710399019) (lf 1843405) (lf 141303956300009) (lf 117661166649416)))) (node (node (node (node (lf 1417373) (lf 128657491050586) (lf 1417373) (lf 1417373)) (lf 68723570860077) (lf 69825364451407) (lf 2089087)) (node (lf 10404224882845128286226) (lf 118210990497987) (lf 130307766132933) (lf 3424537)) (node (lf 6778363941) (lf 1941709) (lf 68727060930661) (lf 3318163)) (node (lf 16040583343) (lf 53332287348809) (lf 9372026984762097385646) (lf 117657945423896))) (node (node (node (lf 3422773267) (lf 138553766936676) (lf 3422773267) (lf 3422773267)) (lf 140200551866527) (lf 140202699612319) (lf 1153061708849987774)) (node (lf 2214830101) (lf 44535120453641) (lf 9076870068535266394278) (lf 3457325)) (node (lf 1400875) (lf 16040714443) (lf 139104127639725) (lf 3424615)) (node (lf 11289668610479358230546) (lf 119311441666201) (lf 141303419314385) (lf 126455917625396))) (node (node (node (lf 1237015) (lf 139654889193596) (lf 1237015) (lf 1237015)) (lf 5570617411) (lf 17248821457) (lf 3162371)) (node (lf 6375858207) (lf 8560262142083443769480) (lf 1117024664621465828) (lf 3506497)) (node (lf 1053937981860438178) (lf 132506252353743) (lf 62129856929839) (lf 3539313)) (node (lf 8120639541) (lf 1558295504352788506) (lf 16712130791) (lf 2064508))) (node (node (lf 84628054252200188107194376) (lf 15369543875) (lf 15369789635) (lf 3178765)) (node (lf 123705863954585) (lf 1053962173398221003) (lf 131407411962059) (lf 3260747)) (node (lf 3154468903) (lf 1761367) (lf 140203907735787) (lf 3391869)) (node (lf 11584834534455804051482) (lf 16980385949) (lf 141303956185273) (lf 126457259802696))))) (node (node (node (node (node (lf 1335443) (lf 139651399532616) (lf 1335443) (lf 1335443)) (lf 12752216218) (lf 53332690034775) (lf 1153058410315055288)) (node (lf 101715631349897) (lf 1630279) (lf 15772442819) (lf 3211535)) (node (lf 2886000675) (lf 7315529805) (lf 1071986469458493610) (lf 3211601)) (node (lf 7449600047) (lf 12617996333166656798742) (lf 140203907735727) (lf 3539325))) (node (node (node (lf 1433759) (lf 125359358771296) (lf 1433759) (lf 1433759)) (lf 8389107741) (lf 105785658223678075989245982) (lf 1720444884026638398)) (node (lf 120409073885339) (lf 118211393151171) (lf 129757943210180) (lf 3277083)) (node (lf 6912598055) (lf 5302214727) (lf 68726792429645) (lf 3473761)) (node (lf 7583703085) (lf 66526426882073) (lf 1657386792662171696) (lf 128653061865496))) (node (node (node (lf 1220629) (lf 138553901154406) (lf 1220629) (lf 1220629)) (lf 1144019321196232862) (lf 9371950412022486253726) (lf 141304359002337)) (node (lf 1319069) (lf 12101460473106039078920) (lf 132506789404901) (lf 3424565)) (node (lf 10994736874783114616866) (lf 1712209) (lf 139104396091565) (lf 3441003)) (node (lf 11363464596172608667668) (lf 16711885001) (lf 8892402629997261095088) (lf 139650057355316))) (node (node (lf 118207768879251) (lf 15235326147) (lf 7181475939) (lf 3260675)) (node (lf 12819095707) (lf 58829979607107) (lf 1925227) (lf 3342661)) (node (lf 7315365933) (lf 1080987069898670284) (lf 69826572574767) (lf 3252619)) (node (lf 8120639513) (lf 122060489179290) (lf 1144050661371723990) (lf 125356808634426)))) (node (node (node (node (lf 1122313) (lf 126458199326806) (lf 1122313) (lf 1122313)) (lf 4094124085) (lf 69825498701911) (lf 25502392428)) (node (lf 7969822186296669536392) (lf 56630151028807) (lf 59930162274341) (lf 3326223)) (node (lf 15235080355) (lf 1679563) (lf 62129722712165) (lf 3424599)) (node (lf 12819243183) (lf 135804653068439) (lf 140203773485263) (lf 3441023))) (node (node (node (lf 1204243) (lf 136354475212896) (lf 1204243) (lf 1204243)) (lf 4228341791) (lf 123710025162911) (lf 141304358887647)) (node (lf 837756402579759250) (lf 963883583378350274) (lf 1612349146651181094) (lf 3424553)) (node (lf 11678310562) (lf 7449731143) (lf 139104396091627) (lf 3375461)) (node (lf 11879694508) (lf 66526426767385) (lf 132507192107217) (lf 1474612))) (node (node (node (lf 99516071190675) (lf 138554169589866) (lf 99516071190675) (lf 99516071190675)) (lf 1441185969646010416) (lf 1585320401457250336) (lf 141304224751857)) (node (lf 2214846487) (lf 128107132035269) (lf 132506789404873) (lf 3391803)) (node (lf 129204227498147) (lf 62127843418185) (lf 9298240007368016167084) (lf 3309935)) (node (lf 12349513876) (lf 136904298930329) (lf 811091) (lf 1785946))) (node (node (lf 117658348617879) (lf 1017924579749298371) (lf 6913024067) (lf 3416479)) (node (lf 14966841503) (lf 129207314784459) (lf 13355938164705535475754) (lf 3408201)) (node (lf 15906250925) (lf 5839151123) (lf 69826438324303) (lf 3449251)) (node (lf 16644513944) (lf 1794205) (lf 206716306915384) (lf 136351925076026)))) (node (node (node (node (lf 1638537) (lf 138552827412566) (lf 1638537) (lf 1638537)) (lf 33539064504365) (lf 52232909938767) (lf 208915598770236)) (node (lf 50029725442067) (lf 12027664488512367419458) (lf 1603340847750348836) (lf 3211543)) (node (lf 6778298403) (lf 15906513101) (lf 59930565189709) (lf 3391835)) (node (lf 16040452267) (lf 1108004270018969750) (lf 9372026984762366017742) (lf 1245208))) (node (node (node (lf 1812127763) (lf 128658162139236) (lf 1812127763) (lf 1812127763)) (lf 69823216705583) (lf 140202699612375) (lf 140203773386943)) (node (lf 2214830107) (lf 1035945575865442498) (lf 135805726957799) (lf 3195179)) (node (lf 1333096279248781348) (lf 14966989007) (lf 130307900350669) (lf 3539301)) (node (lf 3557187603) (lf 14564384921) (lf 132507191877809) (lf 119858847760436))) (node (node (node (lf 12147957909) (lf 139654083887216) (lf 12147957909) (lf 12147957909)) (lf 4765294659) (lf 17248821471) (lf 1157564759124345056)) (node (lf 6375596059) (lf 7969930299079227113608) (lf 136904835899593) (lf 3408193)) (node (lf 129205167055019) (lf 12396716465226540220488) (lf 62129856929895) (lf 3457393)) (node (lf 3825639449) (lf 52232909905947) (lf 2023651) (lf 1917034))) (node (node (lf 84628054252200188107210772) (lf 1459208065542299714) (lf 106993846205060452603936802) (lf 3547567)) (node (lf 53328528777241) (lf 129207314768067) (lf 131407546245291) (lf 3162443)) (node (lf 3288719399) (lf 1777813) (lf 110620845065368920025317422) (lf 3187075)) (node (lf 33539064487963) (lf 2072801) (lf 141303956299961) (lf 119860189937736)))) (node (node (node (node (lf 1679517) (lf 131956025983066) (lf 1679517) (lf 1679517)) (lf 68723570860061) (lf 69825364451359) (lf 69826438225983)) (node (lf 10404368998033204142098) (lf 127007083520195) (lf 1062977070778040516) (lf 3490073)) (node (lf 6778429477) (lf 1695823) (lf 62129722662989) (lf 3342687)) (node (lf 8781505959783715651750) (lf 66526963769431) (lf 9372022478413690945710) (lf 119856968712216))) (node (node (node (lf 10134659219) (lf 139653278580836) (lf 10134659219) (lf 10134659219)) (lf 105015844126878) (lf 140202699579599) (lf 1153061708313116862)) (node (lf 4093911069) (lf 48933703852101) (lf 8781695141208057757862) (lf 3506479)) (node (lf 58827831877675) (lf 14966972615) (lf 139104396091621) (lf 3457383)) (node (lf 1482805) (lf 136903762043033) (lf 141303419314353) (lf 128654940913716))) (node (node (lf 47830433718291) (lf 6644359235) (lf 17248821409) (lf 3187075)) (node (lf 10805829783) (lf 8560262142083443753096) (lf 1080992019110461640) (lf 3522881)) (node (lf 1053944579064422562) (lf 132506252353741) (lf 69826572574823) (lf 3359091)) (node (lf 66524279119897) (lf 14967070923) (lf 16712130775) (lf 2080894))) (node (node (lf 84122774184073) (lf 13758963909) (lf 15369789603) (lf 3195149)) (node (lf 88521290514584) (lf 1679437) (lf 131407411765419) (lf 3293515)) (node (lf 4228243499) (lf 52232641470535) (lf 132507192090831) (lf 3416479)) (node (lf 11584834534455803985946) (lf 2072781) (lf 141303956054201) (lf 128656283091016))))))
set_option maxRecDepth 524288 in
private def p2398605 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe0250ec65b0c71286e01280630d161d3434c4a1983660702506c6431419285e2ed86490c05285628a860e9427048c25845ab835616aa2fac5f50bb1284633c84ac941f06ac2d44a0d8bb618e2505c5890c711cce3b787328d3b1dbc34e473f8e7e1e42504c1eb0c111bc63b786f094030ecc5004a0788f217620e6c055039925ee004804312f51406280820c940b17942ec4a0387c6081a500c5e510fd276e322858313b527fe44c871091b3236431046db8eae1b6a484c5dd1211264e1ce899293fb179444749fb8bda1dac4fcc77f0efa250a4fbc3af0be527d62ac89c513011d5e3ac875693e7178c1c849f18bc617624f7c4d50a8d27b629f88d093d708c431149e98bc618e24f3c50f12f927963bf813d0d9e07ea4f1c55f052225064a086208d131a24012487590ea17aa4f0c47b0949277e4e988eb0bd52776263849e93b7178431c476d8f1e1dbc3b685f293b30a444ebc3810e221cfe3ac873f0959275607d845283bf077c2f846718ce217ca394c72b0e51274e288860e93a30024056897a939f229427749cd8bc60e5248fc91f038127264e4844c9397086c309466f8cde1df430749c98e161c8233cc7390cf21dec30749c78bda147443a49c58b4a1e263c489c38f161d424e0c9490c2526fe4a48620937b21d42f648ff91fe1e024ddc44d0c2626e64748722936f155c23684ac936b0ea44d886710bd526ce24485d893630d4c1d4844a935f01cc0f549ad812a0f6a4d5c047134919d633a87289353155431d424b849611324c3c3ad130d269e0f6805703dd2696138837a9347262c2ec49a1823e22ea4cfc3bf1299267609a85a6933714342484999854a13441dd82dc932f0eec304499581f611324c9c353089526463c7898f8ede1cf24c6c4810a0519d64b986750eb5262e003800909152626386877f0ec1261e0f280fb0bde1134338c6710ed926160d58138930706ac2d349818ab218824aac955092525fe44d849292fb119c249497b85f60f9a468c6450c351b7e2f188d08cef19dc36f49798ad212b24bbc40f0c4121ce439873292eb0d4c2d2497386a616aa4b8c569095d25be13a8490851309cc14482c292db1454308496b88ce25a6287849080ef03d402580768cc31de4330488781f219fe33f80248d53006c44386a892cf012c0e1496586ee07424b1c1d90366083c0e0467d8cfa006a43ac8750ed9197e3b5866f0efa220232ec65f0cb92586148838092bf00942bb868d0e3a1d3a4aec8db0925151630d84010a89256e2328467108a15ec42643f383b6004403e42cb872a0b2c1cc43f187e60fc24acc3b7072d1b2e26784bc8d1f1b2c34785ec92af07642f74955913617aa4a9c78f11fa17aa379c7590de5254623c84a2929f015c0e8494d83d2181a4a5c1e90c09252646b877a928f15f445049458cf21e2448a49438446184a4a0c8c707011c3e3b7870e8e171e2c385493f8796182249ec8bd0e5d24ee2368939852212b249bc47b0bb124d61bc81d08d1f19dc3ba466d804a19b4347493386a61142498c36b080e0f6a497c0ad07cd24b613182b0925715cc3104929815a0832493c5410045249631289238f1219e43b485ec8d5f1dbc357492191ae1cba48fc91d0c25151e140849e8a8b15142a3491d90e61b1a48dc55f12331194256491788ca12c248ac40f0c49244e21f89118b2618e2487c2a50975243631088d70e41242e0cc802c8ce319c43924909899a180a483c6d70d8b1dfc36249058dde1cc63bf87308a8f151c01149038ee61a7e395869e92030a0425148ff8bda23f6338876c8d431ddc35048fb8eda1dbc36c48f98c4a0cc431148b58bbe22d2343c025013e1a1c351c7790d4523de1c0832f0c411ac610a86128ce719cc35848f585ea0f9a479c61b07fe1004478c54b004523762f188dc91df160c31d48ed8c2623ae3b588e98efe1df2473c8d70d8523961da860891c7102c31248e1885a0e5246fc4390731237621683b10729236e39a86c891b31da446bc78b0f11235645e876891a71db43b7875491a310dc1cc48cf88ca1252466c6f30eb21dc2355c7670d551b3633c86cc8d671bd435948cb8992180a37ac6750de923261e38602918f1c3c3b7878e8dd31d9c37448c38bca230a462c36b082e0a541c048c3854a0ecc1cb48c18ca6180a35cc74d0d7122fe0d9821b038122f63c587389177119424948b980ae07a40e648b78bb6192c1e78606916b0ed41ca48b382ea051237bc6f70eee1b8a458c4a309420c6c2a18022915f0d0445148ad82b2142a455c57b0a1522a62ee85d8914f119c28a84ec914b1dec3a1c78b0e85228e0ce802c9143176c3248638913f155c41442098292082244ec47f0bb1226e398877f0ed522663ac873e90f321e400248978bc608f422086408e6b19cc39a489587fe008a449c6350bb122462f0888f890217621f8c3f1004519fe34386638036198c33f488d8aae12ba32ec65d0009222e24382f70a112226002801b0cba221e3bb867c910b05b4102453b8a7a14ec01148838a3a2206111861090ff0a941c8487d853621ee178826e90f3009433087790d0d21de343802490eb183c439c6710f0121c613382650a0521be02a81d090db015c1bd486b80ae073a434c86710160ea43fa4867873e0e8c3fc48658f960e8c3e6486383a6072c430c1d90f5d217e406839f104d) (q (ReplayFast.packedGroup 6 0xc240c44ab381f61c9422646b9869219fa34ac53506ea127a12fc4d30992135c42b8849100e0a441c0870b0e42264a085c7af101207c40d9810b1036202c1b58231041e0754312878f0f2a1a2c33b8463146a14fc0bac4d30941042e12f87cd07360e741d0810b0fee058e14084d70c06175c251410b83660dac118820f122a1e3c3c687950d8e1a2c367867703f607f4085809901362acc561860b03a6093c0e1817502c6013434a86b908da051a561c4d309ae2004560c1ab03aa093a559c6690c0625162ee87d48cd3132426b87fc84bf20243e681b304be08c40ea820f122a1e3c3c687950d8e1b3c33b80cd838607f45338251016e00cc0668667813e013434986a484bf0dac0d9823103aa083c48a878f0f1a1e54363870f0d161b3c33b8a1903860e041c181fd14ce0454018825f0132199a23bc4790992177425d41059552202408288310f8a216440b885d03ba0e7c2f7876911ae2a02082c1050f8e1ee43e187590f6a218411889450bdd041624688090366041442d8833103220940ee839f06d617bc3b587710ed21dcc36286e10eae1c2c394846307020e0c12f820f12c6070c08a80310cd22b04559885108ee14d414884a50502201a560c4a10946143429f828110ae2afe4038ab7835625ca559c46d1092131c26588571326201a082c7cd10122adc540878f11fa2acc082895710412ace555882e820b1e5433b8ab30d9e1b140d9823103aa083c53381c303fa07ec50c824f0132026c082811b0342013434886b50cba11cc0a34abd84fa09ba55dc76b157321842f74ab783662acc3708ab586d61f3a559c76b15561f6a554caa90fa508de11c82370cfd2aae0ee85ec928b25143b44aa990122aaa333c04d0cce1a520d2c4cd0c0905a62ee8aa8827f047410881a5027e05a2555caab0f5d2ac629d861a955f1a4c3354aab95562ab6362871c95571e3454087de955313443014aa7899a20a2552c3d10c0d2a8e0d986e0953b2a7404e4aa1819e00dc05b809c82d314640b4400588ca11ac00243278dc21e32002c3270532001437546fb8cca1bea54fc7b7080e1ed2473c2310e3a239c3124a9d8d4621da54dc36b07051c76107871c90132a6c404881b0832202a404c40b081e202254dc8331032101c4124a998296141a54bc43f088200b254ac337067e0b72549c351069619fa548c1e70f2d2a3e3eb85150fa52a360cb819b02252a2e09684c4951329742814a8781da01ba542c0fb089d25c6236897095071f24540c2310c4929ee53d8a7f90a2145441f4a7d8aae13b253dc85114e620fa53cca2314ef14542484a75842a25b2539c46709211dde3bb884b0a2a20e2538c35300220b12537c3430b3a009c2224a6d8b6616e42814a6b890e17623d0ca6b14da0ea41d787a094db1fe41d6879a94d720bc3d483ab100524f613d82d68ebf0e9c3af489f81da01c23c5c48309751dfe44f882a8ef307843cb47778a22147441b4765904e0eb43d1474d8fa61d343d743a78eca202c1d387a08edf100c064c0c906f51d2e1f5874a8ecf05ac2824765873e0eb43ce47639396183c28e87ba8ec312f426282cd09c91d7e417881507421ea23acc7b90f6a0e7c3e1474d823e22fa3a5c3df07de1c54011472d878e1cae26886088e3b06cc0ea811f03811c6e1e3871789ae182238ac50302da142a389c0fb03c20952369c11d1175006e369801a800b1b4c00240258e3a0092334c71d0cd11bfe38e86fe8d031d3434046678e9a199a37ec74d0df919963b386648d271d9c34941bd8ef206f2381c7790e951be63bc86f88d6f1de435b46b58eee1ad2345c76f0d151b863bf87608da31dfc38b46cf8efe1b3a341c78b0d051b063c587148d7f1b8436843098e560c2235ec72b0e351a36395871282d31d640b445d58eca1752345c7630ba91a0e3af85d488ef1cb423b43098e060c220dec6c10379062635f818882d31af40b440258d1a0092340c68b0049006e341801a8cd71a0400d40058cd60012334c6690009199e33380048ccb199400248ad891222b20ebc465127901de0eb807694d3155c49d48ef8bc223ba4abc39f12ad22ae24088aa9167058c4594a1f861a287a533c0fb03ae09422c5c2f50902162c2814a6585ea0d123a4c7590e911df63be85ee94c7048c14384c0921f179448746c78ede1b1a3a2c77f0e8929862ed863a8efb1df43b54a5f81d2081a52ec5310a66008a52dc15104091a16342802482bb05b40ae4a598bc610b431e4a578452184a52ac4150c49294e20c836b070129462888610949f23a43864a3b94761692330c66100091b963bc86e4949b1e242d3477d8efe1df43084a4b8ad21882524c1590409265e2ef8996948f177c3044a45886e1902520c2871481290e46a85ea94830d1c16b49c38b4a1ce64e18738947f0bcc1374a3d8b4e28ee308892791d21d4a2a7c543124d15362a680210a9d090e232855f095d09061218027048128e63c087250c2602fc2264a378846189239ec73d0ede1e3c3114a35905a20cc3f281ab0462093a519c40111290fee1fd83fd004528c61a985570a221692517c2150fd528b618b83628ec31d842ea4905920a0b0a515c587145308ec31d4a2783661f22510c11f14422682512c0eb0731288e232846710811a163bb86849443236c0e04a1f84ca0bea49ec4ad127a12424c4c5d51312) (ReplayFast.packedGroup 6 0x5e4256873b131e23a43aa86110492169a0bcc51d1632157c4ce8621065a2c5c311817901ba119428e85a50d0a19b438286eb04860cb412b8305052e103c1aa499d8abe1e3c3c88733131e1d5c4ce4b17962e147458cc66f0ea52c5e2af84650a3a169415d824389221cd43c1860e82f3157c28e818302f2090c58ac7390b4d2c4e072806c9623120c587c48500192c3619680dd10ed012602481b703852236236888c961715ec25e4b0986da19824eec397067e24b24a0c28313b9107620e86208dab00fc02d428d8aca0a344a040d781ae1f640ea89cb0daa1e1a57bc77b0d820f6235fc6bf0f0d035e0d9872b15ee0fdc42a8231041e075406b4b0785922c161318284919717744654af78fb2085e0ea821693cf047c4f348f192d624844c040d781ae2bda2a4c54911e12c0e23686e095eb0a0450cc4cb12a11b6623c8af48dab19dc1188af6842f08c457b81630c49035e36c86d70daa1b1c36788d7042e28640fe80d703f52bde107866895e70e741488ac7895a173c1c04ac18bba13343044a6783c22bba51cc21f0c2526e63928a390d2a19f24cec2430a3a267445d491d9372183a43fc1e101f6094a238c471024a12ba40fc265061a0a12395c72b0f5d1cfe2ee888e8e5b0f1c08242c185220b02395c04d0fbd1c5e23c84e2809b01343e8469387a21c5a06bc8f90c46045406b818110ee15645794667923a272a066c91d03850136026821b03660334205841504621cac0ea869313961e043bd86c70d9a070c33381fc8e57272c0ed87870cee2baa066c231158e033431241478ae60a3c39f892a820b0a041bd409f87a21caa04cc3bb10fd01360d989ab013e208c2058231041e0754312878f0f1a1e5436386cf0cee28640e1821703f607f4533824f022a026404d81a1009902de2ee872c813f02dc082864f013e2bdc3c7878d0f2a1b1c33b814704621a461078ac0828f1b3c0d9881f0462083c0ea8251049e070c50c81fd03f6085c07c81a100660454026c04d0d221ad432e8aa9028d2bde1188ac30c49027e08280b7013e1e5433b8a6684330cd41b3409f83b6193c11881b30c4a188c47c840b082a207c1078a6715ee159c36c86810d8e1a9c10c81c30092027a580c017012502de05b87da95ff2134233883a94cf08c41078a66816f02dc3c788fd155503360ea80cc816f02dc3e84afd81320f6a57dc011058502de05b8a8095f3030c020805a816f02dc3ed4af78366083c53381fd0d9e1b5a05bc40b016d2bd6265890e95e71adc0a349678a6a129210cc1b30432259a578c5290da52bbe1188aea820b04143d74aed86160d8a575c21501f60942082c1050fbd1a1e1cf8818820b1a1c08282310fa21f3c563c40b1396252431246878d0e1f7a352c349051a0b12343c6870fa11a3e34781c28d0f041411881d507aa06cc10d86930d0e272a349c1b304362b1a343c7810ef61b1c36688d7038607f43128033082a027c35286930d0e0132563ca570f021dec36386cd158d1a1e20984150366086c4e587810ef61b1c36688d7038607f40fd862300921a1a557caaf00992ba63c287290899018e1c383810076018a573c3b507961e7201bc36f006e0e0a572c0d1089923de21088f695c70cbc1c04ae18bba131256fc4670f7d0fc630d854b07e12b76267890e95b711ac234866095b320b42ac882a95af11ec2504ad5821a056a567c3d1159d0ef61de82a5072d04de0bd8185026d2b4e41c8559106d2b462338810959f135c3014acd87760b7a0a7c489029e1412565c20f01e60942563c1c3017207f2559c01102710c0e277830309e52ab623d853909490b1e00882c6954f11e455940b783ba08c406686230c4a0cc420a85ed0ed61dd436286cf0cee02da51ac51f06a2169228bc4670a2e13ba05bc1b30462083c05b4105820a26ae1f687dc819b1e5433b878d0d9e1e3c36381b30462083c066468783021a1a05bc1c303fa093c5338251006602dc0d0804d0d261a22333c0330ccd085e0d9821687e70d4c1d5844a820b04141f98ac71062206c41387b913562ab441749ab836620cc0f883b50bbe181c56281d3135620ac118871d041e239c36186c50d9a235c36b81fd03f6188c51a83d7027a1554297868308c614124d5c1d3076a06cc08f846713561b5c3c6883303e208c41078623146a15a45534ac7958e1eba564c3730cc9249611881e312492b1e3ef83f30fa62b0c47349f58a1e0d4c4fa4ac5876a177c30149ab8e621b1424a89ab03892ab60ee85ed155a1daa561c40b0f9d2ace26384a08a7f131c29f4aa988e60dc437048d9824e049443c453f88f214fa412c8d90bd91c4e310878f11fa1a7643085ec8d2b0d34225453f8a7e1282334c1ab049d085e10b811b038104ae09d8139020604aa1f9c8f30fb9097e0d5871283131324269866906a6210a085c27112a10416554810502161f720b1c6770f29042e404810b1066206441287c703120e6c1ce8163100d06260d9836b04be083c0ea818910920c24428846d13121a0c14886c3100e070c1e38281008e0dea184c47b0a6a12820c4c36b0366097c0ea820f08f2177430183cb078e1eb440380fb00221a544288ab30d3a1b1c387868b00f60fcc50c838108e611d4030805f0096046c143828d0cc2197425184a10cfa11dc260887704e21434171834d0aaa048c11681a10282))) (q (ReplayFast.packedGroup 6 0x6c42a6817096af1e044a1494b83ca03ec5ab43d1929625341e884de920f093c48381c0989f177c1da8390989b07943d34201878e136450b41ff840207fc0dc81bb043e08744444c4b91d2184a624c1ab10fd05560aa802c968b11b45a24c478b2a18ea622ca490019310e3228544934f072c4d381d09757059c5d54c418162008c0738c3f829a081261ec1d3039e218261dc57f0b0200b25c4c20b040a039c5c44c39854612fa61bc3ef07d6008a61ac36b080e25825d1c467174530ce241800c986310ec21e802c985f28cc2a94c2d8bae24021b2c461062a0d9252cc42d14b227a411e88af13e514ee29d85049857249c2d24c29867a309e1f386df184b03145f74c23872a308601f806c94bf03bc52f48e18772238260fc3f507f2008a60ec39d12c1056e281815b0a0d306e2eb86330a05056e244819502b530662008ab0982f22643c8855f12ed305619d826905f1304e2ca864097df03945f74c11898e12f2607c0a7041530361508390981700a40158244981315a43df4c078b0a18e2602c06b0019300e0b581ae980327ac4a48bb697ff0ee41c849bf937e28525fecbb717f72524540495f91ae1b04312862107b2061c195895e94ef119c53b4bf9861e0bea59acb350c1d2fde08f87e697eb03ac11f4bf387ce03140574bf18fda14743f34bef808602ba4bfc63d12fe18e25f6c46509212fae0a9820497d30ccc185836697cf01a41ca4be582ae08125f1c43f17c3163c31c4a79833a166a4bfc0eb115d066e0cd802c92fb18744bf404d837e01322ccc4e714f1130e28c897c897f130c25f45978b2e00ac2cc40d78c3a035a510c51d147925fe0df80d6809b1874026494183ba25fa197c467065d1a960ea8a208a8315044a04261873a1a92002c261000925e623689789227178c4894bc18ad2188a1dec5e50779027e2ee809e951712145454b778bb62dda5c3c589170d1bae12c86ea957b11f455e4ad583262b5224dc33b17810c6e24d831a9627010c589488781e6221a5efc00700b52f7610d8b5097b7086c3084bd98bc217625ebc27109452f563aa85aa97a713242ee860897a305642824bcf84462c845e6c7810c212f2e39a87710bd90436086812e88d70894308410388d6040c249495588ce143c4aa46cb8bc2160c3654a13931e284a5e4c00900b5123e00881e101f606ac1a984510e4a1c9c35786f10eae04ec163848f12e505960b2816704a90c1e1838452978f11942574bc583c617b25e1c5df0bb12f0613482b0977f0dac20c8960977b189406cc0d907052e360d18b8c95c70184211838286630cc457148f78e16235c47b4bbb8a3a21d25dcc01b0e3d2ede10a8610976b0c8c19885a4976706ac12a4bb181e211325d7c26b05612eb613582b6975705941274ba98bd6226c24a4ba780aa074c0e74a438746290c5344ba5815a082a5d1c51509252e861ec84e90c412e7e11181c286af1c1c1ab42438a3a090a5cec781131e12b25cdc8990f2225da5ccc8e913a52e5e13382848637099c18d432786d60c9c5ba44c38bae130a5cac093012201440384b9385ba2c8c16f4b91842a1f224aec11f12ba1c725bec5e116f90cbe28784ec8533103c3108381065e0a6259cc23b02ae164432085d70a090db645e870b158e0e041c385730b9e0db41b78b38958f22f43858ac6959307a400a49d9874a27621b8c37115912b762f282a511862b743c58067161d1c1639986c70e0a12524b7c52712dd0d2634a844b089a0d2405f867e971f11f423f800c91f723ec2f748f98c4623e45b6817b10ed1bf62f6889b12d51a9e17586fd0d4d2e360d4867e86370c6c1424b8b88321882186c30d05f12e2606280b0970f12042f084c4970b01640e84b8191761b4c5c04137824e04dc2574b83823a2e0608b8888838b04640da81c496ff13641e68602917f0f340b446678cce22fa2c6c4810b1a2d025bec5890c752dee20c8980887310e41ca4a21841e06cc51042298452012c0e34421884224aa5bcc27308d212525bbc3c30c96181a5bac4190c492dce1b5840707052dc61a1850296df163c21d864096db034406986248b6719042d9863c96d706ac1118a3c96d323a436b418383062da2084c109020607025b4c177049d259e23d896696cf14b44f049098ca624225b2c1ab16c70d4c2d44b61847608125afc3b706f52d7619684ac96b727e436b4b5982ae08ec1064b578bde23ec1284b558ab2188a06fc0df00e12d4e0f5860696a303343084b4f825e13125a6c56f0d092d2e293860e9693102c31283db045602541034b4784b20ba2572c41115c92d162f686830ed12b2e1178aca94ab08e452a428d88420a325a1c40713252d060ab850492ff047c4bf85ec967f11a4235865c967b00a4158421985b6086416f4b3b8992128a48ec91d13252ce62588b3780c2236259ac6830ef52cce07181009663103c5414b2f83ce17ba4bec12112f92cb629c8537004527fe4ff84b09657136416f4b2985260a5443c4b278a5a1282592c36105b92c8e13182b691a705b4105417d8b4a234c2f6410782fa041c0a2415d840e082c0ca815c9643088c0ea811f13392c7e3c688e9162d2c764c18b1b8e621d4a58cc22701ea095258bc51d0c1d267639986c709261c162e881c08dd70c0413b435588d606d4345424988d606d437041798a3a11942af899d0c46) (q (ReplayFast.packedGroup 6 0xa141698cf5047a08ec0e88cf9192a33ea532c43b0b1e299267dc46309ba22446714c95899e1f740f680930ebe32540a8857d0a0e0bd40164cf999f22f6426e4cf9899e1f740f680930ebe32540a88cf78afa141264ac7db0bd61dac3988c950fa533d621b89f299e7329c0a885050a120bd42ce4cd799ae2162677c20307cd339e3eb85110fb1335e426884510a61f0c651c5110aae2daa123c24704812fd64bb87e29127179c2ec4247848e126465083e91125252e3f789cb0f85224e651824705020de41ba83ed126a224c1238499194e08ac00b894b03da2fd40474ca3848e12644f849a380120bdc66b443581de179421a890b005a0674262489391260fa44d180ef194630dc4d180ef086a339a449c247134612644494ccb99de332c3074cef939633563e089d30f7d32862ed85d8993b32743e04c1b833a18e24d1cc3719ba339411f48fb83ca23ea2dfc3430059091e4d1824707be333c077823e848f091c12044fd8e5632843f842479346335413d837905a60b4412385bf1836176c677819d09f933be2ed8c3707de0fa40a786390bfa33cc0758cee99e7040411f8093199e003403783e30089306e61b83ed07d2196c60d819d0c6613f611f80e707ce13f42ec4c71936600324a5c75f18e21fc441888590f8a1eac107894a98e31d7c63887e50f321fbc3d88223129531c63af82150c2623a46384c1b829e18e42eb8c1b194e0f8c5fa8cec99e3119412145bf93463354167857d10e20de461b814f0b7e08fc5fa8cef81ce33b6022800c8b7f15f40ca818f0b7e1722674c6b10fcd335618c881f050a0fbc1f3800919a9091e18c8b07048e178c21b839105a233a2123c9a319da03bc1ef8ccf048d33b64d18319160e33a416883910726175c0758ca7048d33a640f83ef06ea33a2651cca3088933ae3bb88f10c1e1e043bd873311ae189453d416f833a05ba4d1c9a3048133a61c98bef07cd268e61b89a301de10ec673c02d19cb06540c781709347268c004826519ad268e66e8319050a268c11f4ce38eee336c4b4876b0bd6217c24887350f06183c670c83119bf0e7c40b49698eee25a266bccd707cd337601480e7143e0f9a4d1c2cf07da0fbc1f4802b004e06740c78a1f07ce02bc66e863913461344267865a99bb18b42f085db0b92137266dc83b10b2090c4294cd99446183c3c0877b0e66235c53d84911922188a4b4c73111d2183c4b44cd7818a335607380ae99a710ec0164cd189b213442ce4ccf833a2a640ad4ccd815a00324c8c99117812c560d585570a222c52658c7ef109a21644298cb10f8532963f78ca510b51afe3f7884d10a61f0c0d985110d7d035e3f8885d01ae1f12665c7eb0a221fb2664c40504e2324c006827b10d1331e132800c990b2174642885697ef2fdc3d84c0998121ef2649c6870c4a1e3c39988fd0bd6324a662c0550019330e3f3883f104e1e8c655ccab150133062b48846997f099c2ec4cbd859e0c4c1b145bf8b7e05c25a7c5dd169d32ee0ec87da818701040614969907a213c4b4885494f729ec42e4cb98fe21c743e2415388fe054a65bc2230f7532d62fe81ca947b1f243eb82150356155c2888a3c99670e241574cb18a222f6a655c16314cd1dde3bb8cab1079054e0cc8153022532be11d8cad847a00b2655c84f0a1e2152654ca910bd9329e0ce81950a09329606b87c29443217441f88490fe6214442b81ab0aae08545104ca38056091a650c72b0fe61f9c3f481790fd9030e06180ae90d321a44018815073a20ba64fc02b005208fa4b5c83d10aa25ac42747398e7228c264ec7bd0f6a1efc53487b299370b44164839099331ccc4c78c97192b288c64a4c97906e203441a87fb052225e264ac4950b32047c3df4c93909a20ec53b88588d0f216c42e86870bd6226c53d4c91906e15a441a4c87900a321c42a4c859066201c428884914f62c6c51841d78eee215c421884b1072204c642856903ad32366468c9110ba205c207883099231f7c647817918f731ec4064c8f9052103c4074c8d90ae204c207882c991712144544c8982c63122643c85d102e213c4188847182e29a2642c84305222002641c1330225288e511883708da20d2490c857102620b4207892099032054207882e98ff212c41c88530f82119c4a04c7d90be20ea343c8330d0e216a4a9c9530c49248642b884b1072119c312892109212d56397873511ae1dc42f5884d16aa216a63dc40f104d2ea62338ba891e3215442e884f11e220f263cc82710561bf44174c77901a204c4b588108e6f19dc39b4c7597b2138a639c7cb0fb21f5c3ea8a310fa131c63b58c6f8bd61f6a488c5e1122131b62f2839698d7091410340e581ca010c03848d5978e23542f640f181e2113406d807a9807049c2b684ae831717240c58c0298d30dac203839f0701319e1c887cc98cb16243204c6393e60e541568069005931863cb8c5f80ae2d7a62ec4c5097e11e42724c5b952e280256ec4cf15b93166033804498af279c2878b1c98ab2da434846bf84362f6c35f81fc98a719f4625c6a1013930361d98c0c80b70dec064805a9873164c61c4b4d855600320b7c18f0b9101962e585c302de06ba018c03100c92bae1098a929207196c31e48fb875a23ec62446d7842a2bac62586d680f3079c00885f3120601e2227c90d089d15c62b88b4c98a3) (ReplayFast.packedGroup 6 0x2a0c2b48c8e87a325f426f8ceb07d225f427e8ceb07d2035c4be83791a0a1f7413883d119361f7c67883d18fbe2a0c3c688e90cae0f442ec84631986090c66d4cf199e2323a64dc4051935299e3ee878f0f2a1ccc33b8a670b321f4a632cc650f911a4634887d89a131cac3f84d07990e1f7c1238bf50f1a23a45174d058bf2073a4becd0501ae134c67587af0f9225f43ef4d0581ae12642ec8d018bf2072a675c0d707da33ac2648cfd89a2217a675c0d7022633ac6808cfc9a0720d438e87bc9a03176c32485b319ff18ec21e843b0b0e00b267ec7dd04e21f54678c7d919e21f4a675c0d719bb176c5ed4c558b2200b2164c51d0d49035e1f682c919ba131c1bc8ceb01ae214c42d87ef10b208c40e8894b18aa1f0a06bcceb0592337426389a701ad33ae1648cdd09322f6266eccdd06f233ac3ed4bfb97f61ac2675c3e903a21cac67587f119f71dac67cc8e919c533ce3f8885d102e20c4207892499df1ac44a489ea99d71cd42f640d790c217b43b588e919c6035a66ec7db02260dd416483e9050233741bc87dd10d217ac3b588e903a2338e309821512861ec266ec5e319ea29141a082b0945f184c3078a2f0a22336e35887ec99b31cac3f94cd593d61f22533c7eb109e20ac53387a699a30cfc1584ca58086003264acc8110b531e64bb87e48b17162c3104c7783c6248a5fac9eb17ea1f92632c97d0f5d2fde39587c896e30bd45b84a438fb61f2c3ec87d50fae290c3e642c18f961f443e6835305812f6e24c85d8811307b404449cb8f9625843ea42c18f960b043ea42c987da0fa4164462f8a06065c284458b8faa157c3ec438f8fda272c3e0414b8b22052c28242d18a3a2f6a164c2d1071e044c13884e509ba0b241bc862f0b162f2a317c1d10c5d2f2e2f08c648c5f2f2c06b458b8902162c5be843d0c5e2e1c282819300592f2e3958ca50fce2fdc3d88bf1092e07745e54c7582f21f62168c38f04e20b441bc83e903a21cac06b87e70fd61fb42338242943f0cf450f42d1871e139416482d109ba09c467a85e107d2338c23185d8871f0fb41c74c3d872e2cf601f800c82ab12240aa8504871f0e3c138831906f20fa414284cf03a21cac3ee8b3d0fdd29b640f84e10af626321c7c7dd071e044c536837904e207443ed8b3d90c21a743b587310d8a1d343f38bf7119e1fa2029c0530019289e51387ae94db133c2408b7d103e29b2319c811105618cc48a438f87da0e3a53dc1d310d51cd665d87ae8b7f195459e87350ee231ba06fcb3d0ca9024e403885b14f620cc39a83a90b7d023e04981cd01be023a5aac83f10a2217453d887314292cf63e987d7151e29ca2e0c2310fcd0e3e1c7885f099e1f74138837902a61e043bd873311fa235c53d87c90b8232444f5485f86320a1232ac2310fe118ce11887ea89b7047c3e2438f87da136c16883e9059233d41c787dd04e20de40a987810e6623f42e0883b10be17aa2e0c599109a30f42f645bf8ee217aa26dc4e1071f133c1f5828482a733a43098a15145d044e0a9827d0225091e123855f0ab22102123c8430ad2212a089c24702a616fc31a826704c6044c13d838f194209140ce819915c2137a1c7c2470226054c13383e90b7e18d41318265071e09142fa85c0871f08ec1c7865511420ce401641538226091c18c833702a6136c24c84c9186e328467944db82a60c640898337048e2c1c1428c37059e13440a884db19e612243198a6587c6082a319c507033a33441a1892f0019136e11d823d086b29940164153822610d424c8635194209141238113063210d424c8ca106f20fa40a98632886b0c640898337048e09c414283ed186e134421a84da9243220466a44db8eee08ac66c87dc886b08ec2ed81b10bb2122c0a68170866f134c26c82848227044c13e8247022616fc31a826704c6099418c822b04e20cdc1f4837507da09ec3bb836909b62cf421a8ceb10d21a1c4908ad116aa17ac63b876b081e23a430788308b7f099c1328509194e21c410183e701de16fa21ac43511252cf611d802d0876164c1a24ad1907621342338cda912717941c846558476334a19bc11304ce09941238c3707260cda2dec7cb07521f4219bc3ed048e044c132826307d209ec31a83370caa1704122433784760e3c01685bd066e2444270439382a214221c7c23b047a00b421d85850689054e24c8247063200ac0a9800d015a01144e8838f0bb10b4e430869d18f21dac207873118ed044e1c98113186e0fa4123831905a6126414084e3140a224c0a88505096e24da449c633048a18d60778cdc8c6700ac0138153088a274400642d38632091c1bc8c3702260dd41f483ed072607441158271160e0a1426e82d30c6605442408505096e1762319c6870eee1ebc6758ce3124232ec63c840f0c5b2b4440642d38456280416984050b1a33aa1c9c3ed0726131c140849907d2044c1ba86550b82224c1698b3d048917060158cbd02dd0e4e18c8285099e0b3c583811307da0de41f48375048e19540b782d30bce091407580ab01de33742ec848919d90b4e12280eb01de0e4a099c43719ea22bc4f4411385a60a0424c8c7505a60fa461b82470476131c09984990bb2044c31a8cbd0b820ccc67781708227176431686330316044c666820a85a70fa412383ef047a040461b83ed06f20dd418c8271160e)))) (q (q (ReplayFast.packedGroup 6 0x154c3eb87d90faa339c2368a51176a01e210fc0d7006a31920fac399059a0e5206dc66d0e1207d201ac0350a5a21f44f040d381b6034c03d41f585860b141828358806b00d43ef40f581ea19fa01ac87101ae135443e803480f3087410f81f5060608da01ac7db006a17ac2f68a9118be219201ac3d50ed61dc43b4889911ae1f243ea87d70ad211b44bc897117821f2c49d862118060a3c14582390f9a19b446c871f0376109458183a9006a00ec03c8c6090fb12740eb487181ae0e4e3ee8cfb0d3a1f6a06bc39301ae20e61f78b2c8d57183c3ee40d7934e035a2a9c2470c45035e355839301ae0c742a940d78fbe035c44246ab87261a1e2a18c368cab1f743ed886113f61eba2dfca4f128512ce21d8c0687270fb425983930b7e216c42e86550f8e13f423e847f001a1a1c3b58ba70bd91a1e4288b9910ad195642888570caa23a467846558ed62aaa2dfc5bf09fa18ce4378b8e8c570a7413745bf8726035c27e83d1171d16f6055820681af035c66b459790fa003227ec0930949035e11580d6872712cc1c944b78b022d02259c09313c1126624d839889170bd42bf850287270e4c3ef44358ad2325c4bb43938fb613541f480930faa16f42f5876911ae1f5c5e0839304560f46056820687272e3c25243698d121aac09542d3971e1762159c2f10059044e2eb84a481af1a743b488fd11ae188c60480d717822d5c42340d796ae213a049c31903ae024c26484d1172e22a2049c11303ae024c06b85e10c8212cc2ec4267815600b2071c02d01560f9a06bc3ed03ae024c071826701ae0acc5d48d1485670c64583826507ce03145f78009015e0da413883e904f618cc34342678226280c0eb80930632038c583837511260fa461b837903a209c41f380ad05660b4c1338b0e85a70e4c5aa877715a231fc34e82d30ed619bc47842b38126075c18c80e3160e0dd444983e906f207441388ba9099e21a43ed85eb0ed61cc447487d314e60acc42743698bca237a19bc2310fbd022600b8088859f177c5ff42b392861efa0ebc83903ae176c25b883901260c641598b0703ae044c2ed8c17186e13f4167827b040e0cdc2fa8c3f09150cde0558b3908690ace0eb8cdd1071075e41c809306320acc5838c4f07d20cdc1f683ef04e20da406b800904ca099c13d83e7015e00a41e88a23190e075c12185be86d320e4049831905662c1c62783e9066e0fb4089827106d2288c5aa89690f1a323467e4369986e29bc0a8888a856720e41f48337186e024c18c81130932135c13e836901ae29b410383e3015618ac159834582920812159c59705660d1401643379072024c18c84d3160e313c26c83e907da0de4138833703a21f7c3e987cd0fba326432a8781081e285441543379072134c26c881f01260c645838c4f172e0cdc1f483ed186e0de443883930aaa07444a44bf588ca24e24a4cd0919b2338c4a48bf498f715f44384a6f986e29b424480de94db280c1c94a678ffe0ea4415483981c6344461b811301ae081c0568a6681c7044c13e80d7040a09f461b814d01bf3334103409387c2044c049827b01c5024e04980df0bbe0c6427e80930c57177c5ed44fd972e176206fc0df0126044c2ed83e1040e12de65f8cea81bf0fb40498cc104ce22a41f48c37198209ec25b80df080a09c453784fd1446321c6428d0f048e26fc2dfc839106913f61ef88710a0e054406b44b787c2044c13e80e3840e035a06fc0930632044c26984d9172e038c5e180de81c7192463d40df8126134c18c84d907d20fb41bc83ef06ea0cdc0048017099a0f84089827101be081c44f8b33011613f206fc09309a60c6426c83e907da30dc1bc8375002e2e5c19b84cd080a21c44458b710aaa054422280ed01c6022c3ef8bf50f1e1e4c387898f0e521f343e580df073a2bcc661844c81bf20c45fd87e48127330413e827b09ca29b41f483ed06ea330413d827d096e098c20282710b7e33d404987db01be16f42f545bf896e0fb45368cc107d230dc13385bf087630c465e8587035a172431585d88b7f09ec13e85be94db0f8408982068c5f2c843c044b799820f7c133862f16e200b421e887114da0f4425b8a6a94db330413d827d14d9330608980d719270f841034c81829a083263dc5db19fd13f627e8d0a94ef343401646558fa61f7464c878f0c421f5c6898cc08c6721a431987ef10b2213441d8c810a2a2ff2319c5eb19e61dac3b4873111ae18cc32a8c9314ee31ea32ac5c114ee19522dfc2710126002c00488690b7e332206fc76b0ed21cc446b80df0c49311e2f08c469a171fcc42e82151a15345613d84e493031f5c4c087d89a2730242b48223108d33062cc8cc09a2309ec2704c978f1e11b44c78938982f176c31e4839901a20e441f8c97182e209a687c84110a21ffc408882b1096091c60b89389a1b176c3248a2a8a0318842b487d687cb0f942804d0b907e21442cc885c99fb091c3104c83829a320a5d4c4cf14d92c2643b836f161129ce5d48a730a2a136a526c9810ab229324e7c511139e2942678c22314a1272e4e587cc998703ec3d24bb39766212a64dc15904193246645800c991f2c444544a67987e00322ccc59910e625b22cec83b192216724bec5590fb116760f1882487a3140c317859c81af0fb44be80d719fa035c1e88319066d13f65338bf50c66) (q (ReplayFast.packedGroup 6 0x251c26c83e9060613643e480170e56023c3e687970fa2103c655408f80ae07a41e5808e8607177c1da8237914a0e52031c7d50fba1b4c3ef883909b2134c1f487d30cf208dc18187eb102220ac1ce840f00c50c0e41c84d907d2134c3e98a230cf208dc28a85691802249211bc303046d24963f1893911321e4463c4679989e0a1c3eb85150cf225e2453c00900d922961c8849b11a91b4e41c84d309b219242ed8c170da612cc31c85550b0e00b407383e705c2229449287cc914b1fa441a8841108e145445388a5176d249651187dd11e21e040a948f1931e24e43e5485b8bc627a431e885b14f1235661283e6907320e43ed48d18e861d42442c54b094921ce19e82fa90e320ac07d87a690730fb441c42f188fa1762057c02900120bc405783e680d701ac016486d8f7611943de459b8052009c2cd485b868230a2021c0430f3225ea41cc7dd03de216c43e828b145e1e0447e883890d711b453e4865965a278242dc1ef09b919562f186550c7920e62f68ca903a621ac39a4655833a12644578c290059191607080eb012113f62cd864087e3178c60641ef87e207ba06fc23d01bd0fc600184fd0c8a0fc227ec68709fa11f423f86550fe721bc00647e199f617aa3ccc30f07cd1c2661887038476324a2a9c2f50aa5122e29788d087cb297424543a78bc629120f7c7db07d2000c38487030da60f9451184e1074e07bc3e943a7929e0e9a0f7c5eb0ed61cc409e81ee8e3f23a450a47038e12151438147138c62324a384c4e10e1216e404981ef81ae07ba384c0030c8a1c0e1f282cc8df300a40158585047e18fa372c6c5036607641078acb0dc2042458446d3886e178c2e084b30b66161c0168499886e03ac073849907cd07be0f781ca8d6f1dac47481530fb9034e00880d28d331a74340876a8c232edc30844998bc607d424c46818d8a23a40a9865f997220f21f2c13507c918ae11d8c448c2322043d843e587ca269c1f687350bda1dac4748ce30fb90f9661b80030afa0544282850705ea32bc2eb83e50b65172600e8c368b8310dc4f44307860e20122cec067001905de35887e4806b22643ab8563178e05dc2d34003806a000c26e45538e2a30da1bfc0ad06fd1466414839f101d0a5e3cc86b10f55000e1f6800282ab17245768506800700d4270800310ba0554202883f1092119442d8297178a1e043b58731027a0fa441989870f5a035c4a187c682ab0fb414b8781000600d442e85190d6205543f9429780060a5c42d451990ba216c53f860f0f020a5e47e8bc482ab04d414b852b02aa146400682f5125d14ae055846f186d14660aa802d001a055c5d24517832a081a279c1b30d0512de52e8581153111be0a8820a88d7083c0ec824e88271f8c0d987b486931f940d987b886071fd420787f8846f1ffc2b489be80c70a4461b816100c61e3c3c687930e1e263c474872915e60e1c309844d0aea033c1a44063852211940a386210c4a29542ba83030d021c3439186990d2a113403180f7046d0c0e39888e912de087610e830286ff014462c421d8a52087430841558912122c016858102a90cb624382f70e290c1e35887e085d30a541778508852f121c17b848b096e038a14acc0f0045000e00187da84bb15cc14a84ac83bb05440b8410795e221cc1744003800604d408341bd8cbe17b2083c3ed006a041c0de87bb03ba17b43b588e9128620f2129c48705ee18aa0dec035020e000c1f4809309c2035c3b285eb0eea19dc3b488d70f46079c413883d07d62bbc18387e6820f0fb400181350faa000c1f48093020e00d427083eb04a61a74389876b0ed215cc2ba88d70c4a08d443b87dd11d21cc40de8af104b9094e06b8bc50ed2235c312822b03ae24943f289870f31041e1f587d50006041c09ac533186d041e63b8bc5012600d4270800307d21684196810704621f22083c1e311fa041c09a872b1a122d5c3d8413589ce0ae406b81e30ee2226412d876b052e20c43d5825302690a5e47481bd0d620a5c3f2432d80060c1e183822b03ad0c1e00186230aaa30dc0a88a650a0d0c16028800c860728e411b41d7840e081405381d684a71dcc394876b0e6203ec1d6830708a60c145f64135882a1dc444c825b08ca104c43b87030dca1dac39887750cee14ac3318bed117603e413b8257095a12c430f813504a50ba6294846a852f104c20a887704bb198c113861284b7049c2ba8bc6820f1dd433b876b0e62041a0ebc151004506f64748b4a827b09c44cd81d68007000c3eb410797561b4a001c0030fa900661948b468007041c01a84e1027a288c15c81e30ad206fc1ea85ed11aa20943b587710ed2226446b8979178203741968745024a049c2b48b0d0d121adc37489eb037a1b840018019028a145a0dec32d06fe097414b40038df21adc001413d8ad200d451183d50b3a078c2f6876b0ee21da43a2889911ae25e46018bc1065a08ac58685c10df2081409e84f30606096c174410787da11ba001c1bd00060ba427684f30a32041a237c035059910963de8835044625b2166c69d051f1dac47487d30fae28543ee421f80ba01ea01ac3ed0fbe00d43ed40d7879221b203cc39b10da1d7a01ac21f01ae00d443e8079051720e44f0423988de12b203cc7dd0f9201e42f585ed073621b45484079848e1dac3b8876911d21d143ab88d719fa) (ReplayFast.packedGroup 6 0x5542ed84df12ca180a0cac81f0406141a0aac5210206251c21482010bb615f431d84b3114206540c7813502a90c6e5db87c88407207c18d850a8207176c081802b087612cc60b8639067a0f9c61b87eb14de080c1f68c508fd7040c21d85db09661faa081c1030bb600b421e8c1701ce0f9c52288f184da1762450c5db114218ec21e823e82070fa449482010bb628ac2c385c11336063c2e588a1080a040a0b7c50d02dd040e2a284d30fba05cc1f5836302de143451181530f021e14399870f131e1ca43e687d311e21f543e5849104e60a443e887d7122e30741ce856b02060dbc1c3844d0cca033c34448f18f0223c43ea4b1d9a061fa24c5c31b012524a62ed89290c76170411d83ed13160f2c303894d1662074c51387af008e1f7411180cc9317176c2ec823b13160fb45c7854d19ca30da4c5c3ed0bb61764231898b11922c7459cc7d90fae2b462ab87d49253176c0ce863d086e24a41f683cb1662014430380850c0617645d68b8f0a9a2b4426f4b318c060fb41bd8b31161924a62ed85d90aaa06740cb892907da176c31e8437175a00545c7854d16720f1c16e8ad181262b4416b4b3988c6081458e49298bb624a42ec85db1316232423183ed0c7a10dc58e4b318c0621f41bd4b1d8f921f743ec82150ef228c63eb851114621e9441481ab01f6095a518c7d70fa223c43aa8a310f952c3e21d89109193135c4644b0d8a9a024a47ac43b11e91b6e1d086da96130abc0cd40998bba0262580c6510c052bce17b8bf2815f0f9c06280ae95df2014418848f0f552a2e005802d055e16545454aed83d2027a570c23b188d2b6611d892495a7249c2d54ad1862a0d9a154c593055212ea4e0c9c10c41023e1a9808e83230cfc1a184ba831b06440c684bc88b7116422d8602958f064c0cb84bc88ab115422b8602947328e441e4aad855a0b3a54cc1510a66141253fcad3107d1e66056879893a3053410547998f32274253ec19b121622bc25e4a7383322b8243dc2a910f5130656c8832833713040cd84ba94e30cf419d84ba916f07a445b4a6f87ce02b41694a6d866a1182532c33b05a92956070846089df11b42774a4f8fbe22943ea49eb8052225c11e89eb0b35145e28b820a920f14043ea449b87220e5448382a1149d0c4e1c88395093621c216ec2dd05b60c4c1b3483983d220e2528c82d106220ac67887b8949f2c4c522cbf907cd28e642787c518ae215210fc21f073128b61238cfd0f1e1e444c78757123228b44204a2f9056212c3ff848f0f4d26464c88978945b210c287898293431f4c3eb850f0fb1241e1c8839504d221c658983e6819b033430945218bb6148233dc87117650a5600e88b0852714dc14a42398c562dbc4f5802c82370a4c11c40138cf619f4009811b02751b6e1488a708a43343432484b30a3f00b4238c43d04ef08f431e42578b4e1b6c12a40f781ee113209bc55f1342148428f81ab03aa119439986af131e125409b891b04ba11c412b82770dc61b9c342865d003608d40db8221120d268658e89a09387155c1a989c314d1068e0d185a6944300b411e89ea940700b4315c62b015a2d624f5c0ab19362786013843d01be0bdc071462b8b22055c315848705ee142a4dfc0fb15d1172e2e58a2d0b89266e32485870c750c5e18b83669177148409088ba8167001c059448f8756123a451c5a1114513162f18be2888316242e0848116fa244c2f18639088200b40ca850b194e0c444858c15098925ee2c485db0c9618e42148481086218ec077890b15c200b40ca850b194e0c4460a4299873e0a62059cc41016525c62f28c628d271a4c58043af88da300a0efc3af03bd25b621b8c2692d306cc5ee494f83e22cc225bc01d096d228e25488a292930c74617492f873a30d2492c5e1182523862ef88e0910b11fc4424019860200622a0c33f19650c3623c854084cb099418641298cc619f443b81290cb9104620880f3089904a62b18129095d060e2b18183095d21ce2b0887690cb103c52548398bbe0efc30447c18d622da457746918f922edc3c386770d211ce61e781e90c15173616e82df16460d0424ccc9f0c810ad62e685cb0a66167a031c3ed00c50726004887307cd04f656387510b51018e3ea87dd039220e409e83e900c6135c24c82b510ca1ce43ec8ca30fad1ce63e087b90f66327439c87be90cb20e409e84990e8f176c49b41db83b61e5a24cc1c907d22fda09ec7dd0fa6018c0e4883909320f1c23287470a3a289c3e487af176e08543c08733027a0dec02381d516a11d1e3f687c10cf3047c0ea86668933018c26f42b59072176c24c41c990ca19e443e883900c630dc55681c90bfa1faa0e4cc370cf221f441c8aad09ae219418185db113a172403181c900aa003423e80af094a0ad42868abd05c21f643eb846d10d6155c3a388f191e21f32432c8390cf20fa42e484d700c60c0c683887d10c91fae2ed89248cf320e403184df0fd6176c33c8cb5124b305c31c8c9f14f119e62ed89b30cf209ec3f946798bb626cc1e3837b00aa19e23f5c0630fd62884452c7d318ea1f72451c2470aae21423f5c06309be20e43f5827b10de003468089b28fd7018c41c84df078e34041bd80550da726cc33cca6b0019126611b85fb182e216c4f4849917c6228a047cc2b0c1d018e0318839128e1f7c3ee80631072))) (q (ReplayFast.packedGroup 6 0x236c4f3404595ea02dc0e98045150e2bb43ee8ccb0f021b1c197c74d0f9105560e983c706f60fac023836705be2b240aa87dc8473176c0af83c702061344301864b0402322c11c832f15b212cc0978c3889671e64238c47104f60032238c3eb001a0d9c14f82d4865f040c2ed815f078e1344389860282bf040c0af8437116a313c15682ab065e22441bfc8d505f6291400f8bee865f040c21b8c4f05560ab464582390f3200320afc15f04732244081415f8206176c503815e839b10ec21e8b0882bf057c08185db06fe217a0afc1030bb608e40af8649099a160c1978a1682bf040c2ed815f06f607340288470839b057c1bd82390206176c0e687e70966016c57c8009148912ce02a84718bb2322c61941cd87da08e41f484050ca9057e11c83e902be040c2ed85ff0c020fb43bb87d9065e15540e6432f961e18e431d843d047e06642a08a7c839b07343ee42398206176c11c86490966160c238820284730fa41f6832f11721f7411c87d8865f1c24197837b02be040c0f588a90bf70154588432f82062b640af85db0bfe1a42169c2030b2a30c2101ca290059057e08185db140e057c08181a506ea176c30386090c862c320afc10302be11e459d41cd82a61e0c3ab87d112ea1f2a0c6c64101ce29141f382690f15057e08181a50e3e0b4c0c6815f07da0dec3bb87d9008e1f740a987830eae040c2ed87e70ef2080c3d781cd065e248401385db0c82039c52283e70016120c1348b4e865f176c545802d17e600342ca8925090609a4539415f831a040c0d2871f0ea6009c2ed87e707da1ddc3ec815f0bf6305c31c80e70aaa0f9c170895d109e20f44c188d1065d25760a987830eae260a0afc7dd0fb2057c0a949218aaa260a0afc7830eae15343bb81b102be260c00584850aaa0abc25d47538bb6040c3a987e78b2612623a9c5db005a16544928639033217ec25f8a7d09060aba0d2c5db0c92069238fc2d3080a06345bb83ed0cab1ddc3ec871f0caa054a38fcaef10790dfe24185d8831b040c2ed8a0706fe10ec21e8a7706fe1c7c21e843b031a02b428b802c831b040c64585db186208ec623800d0c8617ec2418ac7031a15340b88c368e3f176c38986068a8312fc241854086ff0b4c38f837e8e6f0734588471f8206322c06f871e85a72ddc1e582d3019210f400b8b3317291c7e6198ca08d232c3c28f40df801202b406f862f80de14861bb804486ff0b4c5bb81031582072c1f6805b07a208ac3ec82391062213c41e87ab0f8a312439b89e685a72ddc08185db079622e456083ed0eee005c16986450c82155451c87d913061d4c181c8e912410b4e47a8b9482bf30dc0af81708593119c4ae429d86f61d2c02884870019080e4b488810c5e1f9a081c1030c861f7410181030c92176c1648437076a313c4f5852105a6126c1f8829d06fe00b4006823b17d50b4e10182c9086e040c321864913d614841da864b0bb60c4c45c837f05a60c0a290c5db0c5626cc34843038eee1f643ea87d10f961ebc3eb835304460c0a164c20302061924325871f05920f1c26b82811202148421d8b8f015a0f9c5f48a648fd71e0c3ab85ab10851c7e08186430406176c32487eb0e3d266e2ab87d68e3f1ddc3ec87d50fa61f5c2ab871f0ea6260a494c43b0b1e0bd42a983e7090e3332164c1030406176c325864905921fae4d987eb0c561a46348802d090e163c2a948f5818e04023f5c02913c10b2616487d48d2318ac06f800d005a02b447a45cd86a61c8c22943038aae28ea164c7d10f961fac3e642398fa21f2c3d787d306a614745908bd48407040c32486430bb608e40318203079622e430487af0fba173445a830301022d7c14082c88b9b080c2ed81030c96192432188b90f5e1f7416485cd0fb224dc3eb8cf10f061d5c63942038472018c08186490c86192c2ed8203076a22d418188d5093621f434887dc90fb11ec480469197d2176c00a8acd04e2176423187d904861f4a101c1030c861f7410186908b9b0f1c11c80630206192432585db0502148448083eb06f600a464f847b171e030c0e4864084070f1c11c806302061924321864b0bb6005410185cd07d60d9c64f8b6e8d231a44081864b0c92176c49b87d90faa1de43eb846d0aae1f2410a8a308d23040c32586490d2108e608186490c86192c2ed8437087608e43ee88b90fa221f43d782c909ae1482164c7d90f921f5416487d2914301441bd487d8faa1f643e587cd0fd624dc3e584050fa6147448e47eb8fb2339c4e187d68473176c081864b0c8619242028437047224dc3ee87eb0f921f443cb80fb0f9a0e845748bb68fd71f6428e87d28d231f643e9851d0f922edc32ac7d10c0b1e0c3e58757156d14861e3828112020fac5d6836705a908e608186430c92080e3ee87d9147a1f520aac611144e1e043638b9f0f5d04f61ce829106a604f2081c5db0206055411c862b08e2080c66986388407163c65741558bb605541e1842900c6180a0aac1030bb61fac2ed820302aa0fb43d787dd020608ac29088c90fb21f4c28e86908a4318141e585210c0518160f586050a43137c43e828a8407195408185db0fd614841018ac9154a005232acac5086e19544f447eb8c7a18ec5b7843d18a9148608185db02aa327c10183c70c06018c31b83eb0e960d9c5d6893505ad080e08185db126e) (q (ReplayFast.packedGroup 6 0x16942868ad717e107661f681d9008a196c02582130b1e2882109c04b02ee0fb40228a1d0c7e175c11e85530059080e307884683b30114025859102ee18ac0ec83ed10d2196c31c863f0bae329c28689ab0bd61dac474831a83b3012c2c88045040617020bbc04b087610a40bb857d011e01140f783ef186e0fac1ef8a5d06c606b6283816b0b8d05de02287db008a10dc2148869080a0fb40d687cb05a617ac3b588e902ee26d466d41ad887a10ec501804a826717ac3b886f305821f62025c3e90096034e02287da80970c1c04785e3035a04cc11b83b70736018c0258c3702c20fb402281d906fe178c11b839b108e20c4402884f0fe21eac23681e513ee03ec4c387710ee61dd444c869f0e5219dc2298323069a077c25685550ada0e9c11582510426198c069887683bf0a1c15e821e83b3196c42d4133860e012c4f883eb0bc60fb461b81ad011e011409981ef06662e5c62f89650625012e1f683070bc60df461b8161035a023c30e83d5067a08dc1cd83b70fc220c440287c50fe21eac10781b303b2077c07d89870d1e1dcc3ba804b0e5219dc2298acb06460d345dc8426867b01141f683070bc60fac61b81ad011e04cc0f789ab10c20ccc47f854086671a1c44e81c9001a11f413e84a28267178c022865b143a27ac31e8a79115e04cc19e8399076e21c2183c333011e06b41838063008a21a452189ab06ff0dfc3c088fd0d6d0dfe61b81530c660a52199c3ed060e023c02288690fc2211c4188817100a213c3e287f108da255c148876b0ee21dd444c8677127612c42b68424860f0dfc1bc81d106fe011443483ed07d630dc0d6808f060e07bc32a868704fa172c00681c9815a1e640e483e70666171c0b58ba486ff011443483ed186e023c18381ef06fe08ec11e86150b5a21a434886b78bde29ec081469182c21dac3b8877311d2226439487dd0d221f5c3098a150c1e089c40687fb104e00b428d841112760c7c2b6867e8d23210450a88348c2b023c02281ef0caa16b634384a686ff023c02281ef035a269c43085ef06fe175c251865486ff18f432085ad0aaa129c3b888990ed623a430a837f0d22184c50a8cb68d2320443ff8bf5106d15062a086128c2b211c40b88051276213a2e5c47f09410c1e022808f14850b260798b8c835b10a421d83eb06c630dc1648c43008a023c21b843d03de0c1c0168803102a213442c88450b0e06b4381829108da172c2e387ef042a18c4286816d0c2a067c5098780860f0b24047804503de10a421d83eb06c630dc0b083ef188610dc4348405186205cc2c381ad0e06171c2a783070bd516ce2f5889b17d910962b586e486ff109442042cd8a9e129a164c08f008a10dc521408f9122023a0c6c5e1140d023e2f08a07011e10dc166818d1886178402285b313e2120c588837f072a21bc1cd82c88b6710dc2f087e6859b06340478583008a310c21b85e115b2225c01682ad07320e441db8c2103a205561668154855320f44a087c4831b023c21b85e1031a164c2ca83eb005a16cc15440a9815229122d9c0e701d6072452288df00162d32154c3ed008a023c1f484370bc2240a0c6c08f07d210dc0c641cd92162e1a047c891011d06662c4818d8bc218e40228202811f178450383e9011d040e54885ee811f01141f68869020615542c180450eee023a081c2a9039a040c0c685e10c821f9c0cc848314f90b261648681157506662f08641047e1f9c0cc82af097d06362f0802903191456430868e8553178450382a8811f14542f58803105e214c04788588a2b1dac3b888e90eae145224ec49d01250aa60e68103008a0aa462185e10b0618e432688690fb61adc2f545158c1e215441889751009073628a85b3098e07322d9c51518860114214843d08761014081802d186e05844348173060e17ac4018815109a20bc41d885908ce054c3c087850e661ca44b7844d0896104407c86b8860f1dac3b988e90e520c1c0a98831102e1134225841101f20d3435c42c9909a20ec10487ef05921f0a0e6c5e108f2254413e81cc8a2b011421485e1080a0fb450388690eee14544018815105e214c48e88588a2b17ac3b588e90c1e0b4e42a8831136a2012081c103090216243158c310aa632b45e541038bc2011408182d30b06131c3848ad90b66276c31c823d0c9a16e4049851517b21214006886f02aa21a432ac5eb0ed623a428f854d8fba15062388cb68a3f184c3ee4515890621ec01642d38bc2281c08182a9808a1392101c3ed0cb5040e2f0810315b2080c2c18641047a00b4154802d05a612142ec4471942a1f5a0aac84d107621641048467142a05543c042d3801a02b41f3833b025e12fa154c5e109060aa2101c3e907da040c0afc0450bc228742c98ad90cb6147a081c5e1087610f40818583040600b4318815e84730d8c2e34209909a20ec28a885882bf30dc1f08208820701141f6810282ab1ccc47e84930d3a047c3e141038bc210ec21e84290cb60b4a022c10302be011421b8a00808b040c44882390206176c02287e7008a057c08183c715ea176c26886030c8608043bb82390c9602dc0aa827b148a30dc23880a9005a24942a68ce488e30f1c2688c8b08e101160af8103078e2bd42ed84d10c06190c10087770472192c05b843b02aa09ec64884d1016e2bd43bb815506f20f8402244b38e3a) (ReplayFast.packedGroup 6 0x310c21b800d07de30dc1f08379011a2ccc03f875f0d021dac056c1030fb5023611d8c8080ff0f2444f806e80d730c4028804b00d613545c7890080d7012c02883df00d6011462187030d321f0c3f7883b04121a94422406f83da0232035cb1102661b2c096800c80a30fa4069804b00a20a0405683ed008a084c3ed88610bda1dac362832f0fb9018e28e87dc80a3014443780ad0096018c2f1825318e1018e025805101ae02b406f819907da0fac022807900d6018c0a482bd06ce01bc2aa80af050e01fc429883b10b2211428e8465142101fe2f5876b0ee223a444c807e815f0af4057407f80fe050441a88430a3a080a03fc83d1232211a037cc37065a0adc4b282d480d702b4315807e80a3037c03780ad0332012c02881d900c60af408985e307e20ecc03583948227011405680df0096014404783ed00de07643ed875f0295023e1e488a080a302b406f81990286018c15e83eb015a037c028805b0736012c1d9814302920d9c022819907da044c2aa808f050e02ba0a5c5eb0ed623a43ee838f0ec61f22047c08f0bd620ec42c8845129611945ce4113808a037c0a180ad029206641f58367186e012c1968112828702b406f806f03b1014606f806f015a06641f683eb186e012c02283c900fe018c43e814906ce050c02885e317cd052601482f517e5050e031836705aa0a1c15b8bad05ee1c542aa87db0d3a050c3b8851918fa226448c41438bd6023e3b5877111d22264047814192321f4a03fc1d9015901be056819907da0fac61b804b008a00ac013862b0b220d9c031828b00a201fc0048a1d0bae178c38a806f056e0f8c29082d480ff02b401580270c560144025804515e6016c1d9811280a3018c02583c906f60b5416f805100fe2bcc4e682b682270adc05740df815a0a2c06f804508760fac1b38437015a012c61885910e9612045d680ae81bf02b402583c9186216443a58489053902b61f480d3008a1f6c02580ad050209c402287350fa61f6437e87d6815b02b40bb804b008a037c1f68a1900c6128c231847f08fa00340178113108a2134429882f0f8621643f78cb10aae144410d87810f061e144e7898f0e921ca40a0814309da0b841f3809500821afc1bd839b076620545728b29136d044e0bb804b01be02b450c8063094611fc23e800d07da052c1f3815f148a2fa416a802907e20f2431740df808a037c41d87c3109a214c1f680ad032d037e1f680ad02ee012c06f806302922fa41f1815f02260b520afc33b04d229120a4c3ed015a05dc1f3814902970104089837a829302b40bb804501be0fb45f9859b05a6052a089c39b039e17aa06fc04b02ee280402283ed0295034e02289a6815b01144d380450fb605dc069818d00960a0461b80df06f6044c13380ad00a20f9c5f4833b002a0b5a089cc37035a32bc10281490059037e0bb80d3031a012c14083ed186e011406f8267037a057c286811281bf012c1d983c9000e037a133c02b00960a045c78c830b2d06f61cd88751355057e50e8a791205034e0af80d2835b08f42de415f82ee057c1378045009605dc1f681ad0eee099c1f8829f0eb221840de426782ee099c1f38207148a08f4159429f8bd60c0c3b5426f986e08e60a48b60835b288c3bb82a882bf0fb40af4177808a1f6c0258177050210dc02283ed035a01e431984a50a1a08de2f5876b11d21aaa0d6c709008a0fb421b81ad0ebe040c0e7c76b11d2332c3ee41ad8e120fb40258177086e101461881ad0d3a1dac4748a511996337a0d6c28107920dec0238af502e62ae4430876b0ee21dcc3ba88e911321ca433b8a511996112c4278855102e1f1442387f1035a0d2c23686e4835b223442387bd0fd214444b4417782ee034a0cbccb10f021ccc4f3418f832e18dc102417787da05dc3bb818f04e20de40e781d30bda1dac39888e90c1e25aa0c7c3ed02ee01143bb8437080a012c03c80d70bd61dac474860f1062261c3d5417787da10dc022814b82ee31f43bb886118fe271c0a541778eee21842f7876b11d2183c0a5c14b0551044608885d88297213c233883c811f023c4234133853e09ba057c4dd002a0b62025c0450fb60fa4025408f90861ef43f482d11069012e025808f008a04cc2be81ef031e02bc01483ef186e0fac52e814f06c6171c0b5888b0fe502be0c78133046e012c2be817707de30dc52e814b029e0bd405787f2831f04cc11b808f008a07bc025857d02ee08e41d389a3035a0ac40c780eb0dbd06b62be82f507de30dc4b68a5d066a06b20c7c04b0afa0e9c0c7802c84730b040228869026608dc3f0414b8266023c02281ef00960fbc61b8a5d005a012c2be8177031e19042eb814a831f063c1f783eb14ba08e2160c04510d2011402581330916023c2f5876b0d8a08dc3f881ef058220f4183c47b164d0b0624587c509b6258a11bc04b02ee087e2be8c37043e2a642eb8caf0c81084e31581d9843e2882099c1770096023c02281d900c604cc2f1823707360fb42f587730e520b041ba82d30aaa0af4109880117761fea109c5eb0ed623a43b887570d62084a169c65b13d10b060bb808f0bc60fb411b83b707361eac418880510aa0d4c4ea4133808a012c0bb81d9011e018c4d58869058211ec5eb813285831f644348bbb0fa50af623d84a2843f163c17a88ad1251084e3f287ed06a6))))) (q (q (q (ReplayFast.packedGroup 6 0x51662b87ae80330ca40a286bb0dfe009420f8018818f031c1b24211845a08bc1088aea82c7058c43f438f8cea0cf21bfc7b5153e103c02187c6835f06bc2e343678c8e06c2120c43104810cce3218c170c76166c1a18140848b176c325860282eb11ec2968174848310cc01641598c12181c26c865681cf15f42c0857f005a13dc073820b048105360ac873f029905660e885170bbe0104369414d8396177c1bf815903a21764243800d167a01041038245005a03bc0a68332848b177c014836704890dfe2ef820504160d7c0738b13005a0d9e21f84c50bfe0e521b1c381080e1f3a1afc20b040a039c122434d8abe2e2a190c4110896027419086a6867b0d4c196433995ee183a096c485025a2a3425e433789060aac188c8930856066e636819b11250bd62408311182a0bd2199c0ef14490cbe2ac885285eb13d425d42c38a620d7c2e142b789022c2a10dc827043620f20e2c76911ae1dac3688ba08003046400081c503820304557429b8c42061c312426b873e113210fc02d08622f820d8c61b07fa15220d4c7df17161f320ccc6730de6261453182c282e31ce402b8d0482db2dec10f415d89ae0bd4140810111922b2422e82de8223168c12a405987722c02005c8b9095202c400585db0c86186c00a831d03a20de42ec805506ce2eb416b4055993e18ec1a1863c801704440e584a903a2015402c8a3300420d9c005800d159205745c9826b0bf21762005c8b900160adc00a837905ad04460e88a3300aa22e4015816d001a00540e581b107da0de440481990c3605c42fb8110833312a4286853d0fa61f7c5168a410952162c12387910eae16943ec416d83a2016414d81cb02bb09ec0588ac905b624f42fe83470c362ac428687d911461f7c4e28cd4829b0e541dd8bae816321bc0ae864f0c86194445c861907da2e24519840107fe05440a68015039624d400685fd0bfe17dc05884a70bb200a452f826b09060d9c62782d70fa620243ea8a2f0fa205b442b8819100e143c4e1416d83321f3414887ca82bb05741f6816c82bb186c0038b851562057402081d082db186c5c4816d146502c605881a885bb0ed415284d114022a5416e432d81f60eac22943238ff6143c3ff431b8022036a186c5d1036a06dc33288d90d1215d4257415382a6186a181c36b0832278a17dc64f0a890b961e682e485eb040438d42e589b22c9216cc01d02a214ea0cdc5e5071a03b40cd42d58bbe267a169cb9300522a54168c461059b031c07f42c185ca15ac27642b391da17b2154c40f080e1f7c14fc0430f9d0a7607c80bb04a9035e43180d6852f1f543ef855f081618820a5c14b0db50a3e0d58353002203ec22987250e4e1abc3788757130a0b142558b6284df157c1ce8253081e173c4f14267861e008a129cb9b127109364ce8bcc843f223c3eb421b8f4626fc674421380aa3242104c86f191d080e26685dd0ca60f0c30141ef97221f720ecc3370f91073e54787dc839311e42668295061a2e1401141bd8f3a265440541ad95861f420afc397072203b40af417782ee30820d4c51718d5066651182470fa606a40cc862283531e3c3c8898f0eae12b442188290ffa21041a9850f0b4906663ec87d70f9e1f2c4d087d108160d4c526824d089d065e1da85df13ba22d20bbc02901da24b4627415f80da00241ff8284807f177c1bd805b007e002445a8cd1072d054e29e83fa82971bb4385892e82930f0c5804143823e14744ce41418886010c2224133887e27ca001c0430005044e19c834308c1040626b8c2c81cb194430d40e3844606ac5ad824e81bf11e450240d7875217ca069c5330ece1712061c5e11415023e2f085950c71023613482ae80ff02ac522407988f2131c25d40718352144c2d3406f81f61e6a035c4791821014658d897280971f4c25987ae808b20ac41389e70f71010e1f48c3700a2010c2be83ef14ba053c19687f300a2010c025804518860e4c10f8050809730c40218051186e0f7c25b4043808a269c021806b00960a0403f406b808601ac028806f143e161c2c280e280df012c021827f008a0144035808f07de30dc1bc81ad00e201bc06b875f008a012c1408051188601e2038c0510096023411d802d07e2039403888d3039102361e883a700e1010e022804b00a2023c1f782cd008601fe022807f00a1010e021804500a2012c04785ac80f31f6c081876b11d2153403c4043835a01ac028804b008a010c621808d005a0fc43ac8c7d19761f6c67085ed11d611c2046c6550fb5010e0228051188601ac025808f0056009c1f7826f01a600240218a45018601bc06b875f059a023206bc04b0bc60ecc24d406f82020f2403740d384de0fac013802b00d601140258051011e2fcc17d826d09460114028826f00ff310c03f40af8bc21e2a03cc1030ed623a428f406b80d621bc0288c43087610f4016870300f2012c140804500fd023e26781ee80f3012c03c805109aa16b203fc6990fb501e6028843b087a01ac0168703086e1014621804b008a023c03f406b80f224d4035407f8ebe01fa03cc5c900a2012c03c8b8f0a9e27ba03fc7db02061dac474829702a6261c418407980d6012c06b8437008a01e40288c4300fd02363e987db02061dac47487d70fba29d43e4407f8fb60a3c081406b887a10ec016804b00d609ec140804500a2) (q (ReplayFast.packedGroup 6 0xf0c03188cb0faa1f3403183c3048a135c3e587d700c60f0c2ed8517024e0d9c3ee41278fb203d658a8a68811f158c4394063811e018c1e1864b024e160c2ca859301ea03fe120802d005203fa093c0630786192c1228127182e067409585850b6a2954016412b8786091404784de824f0f0c122808f00c609042c384de811f023c32585db04c5023e031808f031e0902047c3f70786192c0b485db16fe181c09380630fa6023c10f8caf047a288c1ad811306820b4404387d905ae09c412187dc811f192c2ed83c30c0e074c0b48b7f0fa6023c3ee41278c96305a031c64b0bb604e415880630c96176c1e1860703a6091445b81170f921f4c3e5879700220fdc3ee81b90fae006423384df01021f6425482410356049c0b987810f061e1c39986af027e19dc4b7812b16321aa20dcc7d30c960f0c03183f70fba010c3e688b70f2e0ac43e583a50bb600441948245022e1f24224897b09be1f5431c85a108ca0a4420289890702275c0dd81b90e1a1c4439886f312de0a241628661064a1c1c1ac42b18c96176c08b8263878609143038b7f09a21f4c0e9808f03430fdc3ee417f83a21224662408f8f92023c11587d50fb20ba451e408f811e1f64093c51d176d023e10a87870cee19a43ec4063811e018c3ea40818c7e327c1fe40638fa6018c32585db0786181c0e98245024e023c08b84df03d605fc02185db0c96045c3e783c30c0e0dac3e6842d11c227cc37c8081125a0dea0bfc46509be0bec3ee87c90d061b0c3a6406387ee0f0c12284d9011e1f4c3ec87af0bb6192c08b87c900c6050c3528846827310b431c41278bb6192c51381178c7618e411d8240811f0f0c484808f0f9225ec025c7d700961f6207ac64b188e090460b408f8c96023c570824080eb260c3c48b8a80331f4c3eb856b0f2e2a3c2b981d303d600643e880fb04121f5407a87cb04021f7c337807481eb1f4400883ab0cde1a6c391807b00ba01d43ef80430f9e0e1c22684dd0f9901d63c6873b086621943e64019802a080c3ea83c30ca6074c3cb860d003213643e58011022e049c337869b0e761e3421987df0086111446e842d0f9e1f2437c81ef00ba313c1318bb7056216641bd8783114e09d40238749027e032c03a82c101e9049e09381a1027219bc356411780221f5422485a10f9a045c3ef80430f9e19bc39d8518822f0e9414889910466108200cc2030faa0f0c3298467158a285c3e687df0ad2041c60085810e76226439887450f222e8c24884ed09de292c5e0811702fe00622c0c56912f224ec14382e50f9515ce3e98a8f179e072c3d7455383d2154a2b5c7d3151e22e42a9cbcf0f5d153e3fd8bcf0f65153626c8361079a0054169441b86d6106c030838289630c645cb44ad8962061425644458c9234341f5844484c7313c13183fa88430a444bc89910e82226411a83bd8dea1e44210831a82cf1b1c38781c10ba62582067c4070ed61da43b988e90e161ca430981670da20e7c1b58383077a09ac37083db019e00e433e81f71895151610481ea8a83193451582410c7114ee1ce853a8a7b242c25f453b86d616fc1c041a583d60692211c423177914e6120863e8a6f24ac2b98b5c883f107c11a86248a430f3c58042a383d62f4a0ccc4c9078e0a0416d82df05460c5a085c1e1002211e408581988a3f0f3c4a64519875e036a28bc4d311810c5e1408317094d145608088c88a270ed452344fb88fa331227bc97f189d0e1e20389c9125d036e1d2829106d61bbc3868385118a018406d403b8e1e263c1c08387122e00ec59b44f5881e1e043c78a570842131414d867e89bb101445a44cf8ca2054a262c235146d105620a8b6d089912de20a8bb0896712d45d744af8c8629821d3c465074d12ae1ce85cc86670bec199449b837e1452071c1d501c50b0623682c0814b0ea449940a18b122632006c0a5001901b6050800c809f013c006404180820032017c02f0019001e003806c851f07841474471904620c4203881688bb0e9418141d78a6a1d1c286852d03ae11463ee87d90fbe1ebc3ea855f16d506263de81890fd62202227ca97072111162ed8443952e09de13b802c887b249c4b9421f8bb6192c174823d0476087a174c64b0bb6305c31d859104810a4e20c87cc83af2e1459640a7965a029c29c829309f60f9c59680a70a2e297c0eb802c852711ec14982e883af11ec0218b710a6e302c0eb43bd817e09aa04cc3db07b202e412c888880cf13441de809900ce2c4221dca05162212d40338c6c887303bc103401b8dc61b9c35a86850cba006c459840d06e62bf221bc0f908a110ce5258979080a0a1c627405b8fa20aa43e6400980120f9c663805a81530efc0348438813302644874009801200a40544429957e20ca213c2ab0f1510961e38168811f305c488808f195901460d5850f00a2279a0d8c65103610b365b287fe82870754441822302861e02063c0c7059a044a1fec0c701ff03841b240c786ca031c07f43fb85620cd401482d087d710fc2c289e887c321543d58831067a2012051c0a304190f7e413882b0a1e20b21e8c40b14950eee5be80c301de01540a043a7852227fc4b04393876a057a1a1c52f0a09057e1c8839702be03b4610837a86532ad43e6422f8052009c2cf422d95be1eea0cdc63b01de18e204cc3bb09a20a9404c83430335) (ReplayFast.packedGroup 6 0x33b2091c041000e15540258b3901161f743ec80410f96048c4e987d68247010c3c2872902462d0c3e8412391d2206c3cf80fb0955019e2aa804b0fb22ce400380410116010c07a836b10361fdc41180ff00ce1e7a07fc81d0a22206c3fb835311721edc2d58927128503d640887f51016205c1a9851115a6274a045c5dd141a12bc077814100560cfc0c884bf090a04ba033c7d907560d4c59c804b0aaa06ac00881e100ce01a43ad86dd0b5621fc3bb822b095d01a6394833c80b3016425d40678bba11e423b8059897a0a1c0918068808303cc3ef40079672177402588e500b2001c03381d3167217740258555084e2b140458479090a03d425f82a501fe011c0208b3d198a22d431882070f921f743bb89690f5d03fe1da84b106f503d62428479076a018c2ee84b9187a0dec18c801505ba0a12045c9f1000f01640338b3900961554079885d01160ee456280f500ae11dc22b88b501fe0fa400381d10371001e1bd81d1000d03fe1bc895081eb115c500408b8cae2b1202cc0670fae074c59c85dd0fb203cc025855500b203fc09587ad0982022c07a8a7e825717740c48643141a12bc0cd8913071214f207fc5dd00b204aa045c5dd08f21b6423b84bd100e0a1c09183ab00220d4c034c2c50d662612033c7d71672177402587d901e6019c0f483bf00d201640c484c10f8e201c0288a07107d01a61df81e9167203cc04587c701fe01a432b88ca8117018c59c806703d21f5c3ec808b106220143e2805101be20f2045c06303d22ce43ec808b0f72050c06f882681171f5c3ec851103d22ce403381a703d2022c59c41a78c0a18420c4c6430c05022e0c485550bbe012c213808b097e12ec08781a7152e313a0d3c5df06fa08ec0c9820d194a2b9c1cb408b8aaa012c2ef8897084e018c15682a5005a2b641c4838d140a121430481eb002e022a0c4c04b0bbe26bc472415f83d62392095c01505b9047626288c715c5025e0d3852512e5012e0798b39012e1f7c08e864309a213242ed804b05aa0e4c25a88a88097025c2aa87df023a190c09587c90992012a08ec4d10f9604743ec408b879623d4182808a823b025c3ef85550bb6190c0cd8a0d0992018c0a0811d0fa21f5c3e980510f5d04762ed86430162015207ac8070a1e03d402887c681eb0ed4403835311721eb40af801107560a1c16286f10eaa10a204bc097048203ce4be87d6812f1f6407984c901ea018c13180970ab21f7a04bc06314fe1ddc425884f103a21442b285670c1e212c03188510ffe1e043c1877b0e661c3c3ab88d70d8216ac1a781890922125c08e84690b9e107c33f866d10ee1c0456d82eb012e0f720c4c06310a21ffc15f82bb14a6015c40840f581e613243bb82630312212c42788370ffe03d4415418981e613243bb82630fb206241218831104e050c3dc42438356090c41e880500a21f12121c54f087a274a0c4c0f30992098c3e88777031220141a985ab0eb622e439483e0831306ac45c8189071e1fec3028b1683131e8c3cd80f5962e0d4c56940f384c6091c12187d904ee0a8c15880630efe03cc420851103560e3c0c488b90f4903ce2ab828f0f4e03cc45c87be81e706ac4a1822303aa1e0c3c387570cee095407c80f301e90a3e1d5828e8563228c42442a384c6137a13bc7fd0aae1ffa131c7d90fae13445684243908e21542ab884e8483010c3ef423d8772177c1678397085e229a10fc6f705d5084e2bd85048377107c3428571083906e61da860d03720ed40dd82810546065a0ddc3b50bbe0e5406481bb08aa100c18e84a683770ed426484d7007d06e60dc837b01922f2459e41b98bbe2f6c2ef8a08833b0a0426b83c705be0b6c19a8316831f23b42f5416988fe13ea09fc1d1146610042a48379094a221427d413996ca1f2a034c3bf121201a2095c5e313d218ec11d8a96824f090413b40f583561ffc16689730ac2158c29185250cfd001e0038029054624b202bc0570772031c07a845707ea0fe445a8c4f0daa2c141bd40ff90ba20fc0a1885681eb177c1dc8607018e015c0f540c780ae177c0638ac507ea137c07a84b50bb103d61dc85df059e0e5c2178c21114e0a141bd40c7818e115c16740c78ca2018c52780c707720cdc1fa828504260dea063c3b900ae03d422b837b0772177c6118029018d03d61fa8b06818f12cc2fa40578772177c041894d03d220e462f805708be115c1fa8693160e313a041c3b900d2020c21d84de8107177c02c87dd00c60ee403485df00b2182404185530fa5020e3bb89fd149d01a61dc85df0106180c063847906220cdc1568457072a01a42ce812d0059031e2ef805900c624dc2288ce70fb9020e3d787d9036213242ef87d50fba020665189370fad018e2ed864b0786018c28b82450c0e135c04080f511c2020c06340f580c6192c04083c30bb6145c3ec851f048a135c465812701fe1f541fb87dd194603d43d940ff81fe1f5a093c0ff024e204207fc0630c96176c1e1824509ae232c28b821f05d2075c23d8055194e03fa093c0630c9602042ed851f0f6a0f0c465880f0a2e1f6465181b1102d031e21689f314da0d92040c0630786091426b864b1196176c28b8081043e0ba40eb847b193e329c12083fc8103018c1e1824509ae192c46585db0a2e049c216812b0102166c063412b8786192c52c41278c96))) (q (ReplayFast.packedGroup 6 0x1f7c4a285df0f9a008c3ee82fb00920fb43e780b10f5e02d400f801d01461f441948101015f1f643e984650abe0d343c787910e66263c34583550eae22ec08d81b7146a2222051c2fb01ca133c0d88550812324bc3e5404980461f7405882fb0fb2177c3e689450bb61f7c1f687cf069a1e3c4c780490fae29a43e581010fae1f642af81450fa501262ef80230fba0fb419487cd0bb61f7c3e78419128a0bec3ec834d0f1a1b441ed809508de2252011c5df0f9a25142ed87df0bae03f43ec80490fa2016c04887d30032119405780d30f9e0ca401182e104ca0f6438c86d10d7a1c3c345878d0f0a24bc48a89770c261f2c0f98555078e1f2454c80c904cd008e02487d101a61f3c2ef8329015e251404887d308ca03f43ec80190bb61f7c02d87cd0bae03543e480a302a2055c01680cb01ce2a24011855505fe25dc4e0878f0f1a1a2c47486d10c1e0f6c294803d0176314a073c0d50f92039c3098223170a1eba073c0490fa2034c3e785df0652176c3ef877b11ae1b045a440a38bae14242858a5d01ce028c61d40d58092176c3ef85df00b62fea069c09101fa1f6400c85db0fbe01243e8860d0bbe1f342eb80d301aa15544bb878d11d203b42848c370c2605440f740ed81fa1f64048801901aa13fc2ef87cd0aaa01243e885db0fbe25dc3c688e90c1a0f8c309820b03dd0356069809101fa1f6400c85db0092175c282850305de0bdc1f78023029e05443e480d503a21caa06ac7c9198a1caa069c09101fa1f6409a8018815f03f43ec80910032175c05783ef07c902be07e87d9012200642bf831f128a1f4c23285db0fbe01243e885df00b61f342eb87cf065202bc5448503016a14343078b350ef6235c360891505360f6c0fc803d01aa2a72057c0490fa21f3c2ef832901fa1f6404880190afe0c7c3e985db0fbe016c3e685d705c20bcc17683d906721b4435e85270f1a1e1448a822b043a1f2454c8a49034d024607e87d9012205d43eb409180921f442ef87cd02021f2c4a285db086a1f7a024c0fd0fb201240a4804901fa1f6400c83f914b9012607e87d900ca01242eb84a10f96012407e87d90ca6175c00c83f901220b0c0698022812325143e985df0f9a0a442ed87df0aaa246444c879101d9012607987af01fa1f6422485df0f9a25142ed87df09a613641f487d300321f2c3e783290832012447387c9010e17740488c3a810f175c54c8c1e809310641488465023e076c3cb8011074a02bc04383a713120db4114827504e606dc3978049170103ce07e87d90ca6176c3ef85df0f9a25142eb83f902e21e5c0ee87d30032119411784d907d21f2c3e78329074a10645df89d90e1a155436880f3151108be07e87d907f2175c0ee80190fa6194c0b887970892176c3ef85df0f9a25142ee854d07ea1f2c01180f505220e94069855518762464065874111320ef20eec4d3116103f630685df0f9a25142ed87df0b42229408087cb04de1f4407e87af11721e5c22e81d681fb176c3ef85df0f9a251430685a1114a04043e5826f0fa203f40ebc3e90f9d03f62ed87df0bbe1f344a2834d13f21e32079c2e107b103b63e680f312ee03a61f487d081230f3c00b85df00c6155411780fd046602442fc80e905f6018c3ef865308c216bc2db855501da077460f40ed8f9233bc3ee40e98bce1f7c20280ef01d2081c0ec86270f1e1b1c4c787cd0f9603b40eb8ad681db2c745fa87d2812303f432983cf012203b4305423381fa194c1e781e90e720244076c5b501da1182089c863022508b62be8342842b11fc23e80fe804f009c1af42138a160bd4282420d952e25c2093c5e1024d05f62ab817c8373121407f41278c9a15045158585024d069e103800d004506562868ad7000d0646155823c8293150c60f412f88f633da095c4810425048e0ca80fe82270854159410f8696102422540c182d2128a05fc0bf018201f207fc30506f503ce079862081eb096c2ba82330e7903ce14987ce810b194404240498a4e14a4335822300920424332407b81f6078403d40db97a607240f540af85221b243628899095a036a043c905119d02160328063117e14541fb8a4e80cb02bc1e684d90ca6182c1b0806506f6021459540658ca62dfc2eb84d9158a080c05783cd0c160d84031827b04fe03cc172808707d2307c23080650056009c223406580ca044c17c82b50b3e16c40b5850881e72c8c015834100c902be1b0865309b20f3400a8203158a0b4a033c0850e59018626b82810a2602145af404f80c2017c43c404180d21d6a003c00700c60102025c0f3000e018c59c85dd0096052442e4007809e001c3e6404f80ce1f640278b3901ea2bb405787b902862bd441340af81ea02bc02180670fb218340278007167202dc57a8aed03a61ddc3e981430f6e0dfc3df822d06d60ce417381ab0c1e1e043c1877b0f0e1ccc3ab86c10cee16ac1ed8ba306a21a2c01e829d170503d63ec8067000e1f443cb83a10fae016c3cb89bf13a502be033860d009e2ce4045c6570849019e0258b39009e17743ee8041078e0622027c55500961f6459c80070082022c07a855500962ce4003804101161f743e887cb0aaa1f6459c80410086012c033812301fe0e742ee840716861c94391870f11d21b441c1838112862c5c1ed805d050e025425f8477097602bc08787bb009e) (q (ReplayFast.packedGroup 6 0x1f32049c4d30fb21f7c4a180e30f0608ac3ab80ed01a5021601987d50572019c3e883cb0016180c4a687af0fa6137c2b580850fbe010c33c89470f9e1f2420281a70f9a0a4429d40858fa60f2c0058603129a1ebc5e7850d00660ae42b587d500ce1874041c72b0f9226cc0cb87cf0126077444580fe80670f2c005894d0f5e00cc30140678796002c4a687af0c0606840328033899a1f6426481430fa5002600583cb0c06029c3ee800900860fa432b80330fa6056404c403383d21ebc11186130ef6235c47480430fbe02140ab87d70faa241c040805a801307a43d780a70fba00cc3ec81430fa6088c3e7806700ca11e41e582450fbe002c2f4861309461dec14088d7010624dc00481a880cf07a43d780a70fba00cc3ec81430fa6088c3e886130f061d5c05a8067033902d63ec81ab0f9604e40ca8972814f002c29083ed016a029a054c10d0a09029e00583cb0c06186400583cb03121f7c29081ad0bd207a43d782fb0fa6045451980b901521f240a880a706bd02e600583cb03121f7c29081ad0bd207a43d782fb0fa6045444780b8822b1f643eb800918ad02d601980b50a6a152c4a440b5879602d400583cb03121f7c0d680330fb21f442f48309001204e43a888d702ae241a05cc2fb0c1a06843e8800b0c1206240f487af017203ce1f687ce81731f343ea87d903561f7c2af813d0f960a5c03a878f0a1a02d43e9811f026d02d62a38281042902a617d87d900160efc41c81890f5e085c3ef403385f61f741e587cf001624fc3018a1703a607a432987df0f5e06b40bb87810ef61b1c46b86c1015200cc08f87d28067045417d87dd02ea1f5c4838479154e22c428680b504462ff44e0856f006502a6111891f0cce071c2e981b507b60f644e080b9065600ca04cc2fb0fba0f2c005893f03d21ebc11186030ca6285c3ef81d3023e0934294852701521f3c0d68177123e1e043bd85d3036a06dc36387050d8202640e340a985f61f741e58a170fbe002c49f81d303d21ebc11186030f96047c12685270a52143424680190ca61f4409587d501e61cac3e687c9015226cc61d81dd1116048a0eec151186d04ae15b810d025507063e5851d03821e5c0edc35300d21d6c2d541cb81fa1f4a00dc86b05820b9c00d40fd84021f6458b87830eae1474005814313061ebc07e800682b31f4c0ac82010fb207060a188b90f5d0566306800b078e1f4c0ac81d303d21ebc0bb8223023e1e0439986c70ad6071c02381c10e7e1f520e0c11f134a233a0d8c2e307b1069e2f183eb1456110a047c5a3011e034612780d104a905c60f38ab280cb01940d040cd880e09aa04ec7730e521da446b84148067250c3bd86c10c4a08d414d822302e21a24351837107b600cc06681b70139066e03282230fa21f2c3cb80fb075626ea040c73b0f1a10ca032c7d503360fa43e7808100ca018c3ef819784461f4c3e5811f032e250a0cdc0630102183452740818faa028c00580810fb1065e0ea84650f021dec39986c7131e235c5bc81c10a6e107c186408d94e202320c9c42b155905fe005865316a500ce01980b9013905de4a187ae82e3107c14d887682cf002c16e8a011332134422d410d832604320b2c1eb016d055e0058a0682ab1344454898b0bf61cdc300837a829f0a9c51f40b387fe28cc1f680b313a105263e6839f0fa1051611883268037155c43584ef146a169c00d86ea828308940b2877c826b2f9429c4101811e283a07eca6b02fe1762079c223081e0e740b384f481db002c4d440e788f627c203ec22301f626ea03dc6d10e1900c607d81e100f600c403e401784b20c0410f801681cb07440bb819681c31ba434440d585020b6c16f8335175a2402042c00b126d018603083b5001600fc5ed815e80c30bec042819d00c20052052c0550016018c199864305f6029453c819a81a704e43ec40c9801613dc45a40bb887e0fc2057c02b0b0a06ba055c7d10fa61f643cb805b091e1f2a053cce5068902960058141005a306c60b406180c20672051c00b0786145a048c58300f102262528717094d01fe3aa8725014a0b244b9402993620ea43384017860209e2004c0070011000e0558003002e14ac03f820701de0f9c1f6826d0bb2002c0e581d3005101fe1f680ab087202ac03f800b002e23c41f3407f8a56000c0aa40298fb61f7447f8027951e183a00bc043002e30dc0a88026802f00a452f807e80130cbc42640038012000c2de4009801602ac00489370c6a081a004c0ab040e002c01480ef05160bc403f400381de0024051809100060024051837b134e03ac07083e901be28640448016814702ac075849d0c6a09f405385cb19d9005e1ba8a1907a5002607789a706ee0de404880030996002400b81ed0c890026055837906ee0fbc5ef828b0011024601484a3057a11f403f4049905e205464a840700862082011c55f121a0fca00fc9ad040d002e01187dd07da008c3ee800b003b0fdc3e8400b80461f7417d85df0f9a176c3ef87cf0832177400e87c90b161e34368878f0e1e0ca44a28449125e2bf43e5801f015e1ebc01187dd05f625142ef83c70015007e3e785df0f9a008c3ee82fb0bb61f7c20c85dd0b161e3c3878945125e04043e5401d80461f7417d87d90bbe1f344a285db0fbe012400f801d01461f441f687cf069a1e3c38780910bb6) (ReplayFast.packedGroup 6 0x10c03187cf0fa2005c3ee800b07360ed41e387cd00b60ca43e58291125e0e9c008800f13121c34388812500321cc436886f309ce25bc1ec83db05120984175803d0df5002e00a87df00861f3c03187d1002e1f7400380030faa1f4c0048797001603f40e080fb0f961f641d5864900320e1c5a989470f9a053420281ef1375005e00a87df00c61f4400380090f2e002c30682fb0c861f6400b83c70c0e074c01180c9080a07ac0d580fb016230643e4804b1342260c12b875b0eba1ca433b8a8504223122011c0150fbe190c0058017078e181c00180090c86002c0f580b11832029200bc2fb0fb200543ef864300c61f4402187cf000e000c3ea80090f2e1f2c26f814b158a1f3200ac0030faa001c3e980150fba0bec3ec81a10fa2187400b87cf052e1e3c4c7825b0f2a19dc3c98729035a00243cb8a3302c20104624825f150a02c411a8a9304421eba00bc9ab002b002c00187d5000e1834452801914d6005400187d5000e183445280090786002c3298b7f07d21f3c00b840508320fec633401780061f5400387d301ea005430688a500120f0c0bf800b0ca62dfc3e58449003205e42328797028e2fec3e4814d0f9a0ca414883a5023a0db4376831a802b001c00187d50c1a229400c87d300121e5c00587d1002a1f2c1e384d90c121de40f5810701ea03ec3e087c9029a1f3402d83a108ca11344dd87250e461c84113898f11d2235c12e8b4b098a19fa00ac7d1000e000c3ea860d114a00643e980090f2e002c15c80150f9a0ed43bc87c10f92005c20283130359005e0048003033605343d740158756004423282910552094c1b681470aea1cbc39086ed15e20a2401d89b9096e1a12003c0090006005400b87cb0f2e001c3e683a50faa0a443ef80230fb2028c3e8805b01f60db4390844c804700240018015002e1f2c3cb80070f9a0e943ef87d5060609bc07487ce800f001c3ee802309a61f6400180150faa1f7c00589370fae2e6404040238012002c47281eb0006002400b80e5076a00fc060837a802f002c38d83c703d617640b48104802b000c004801500c6005c3e584d7078e0a0410080d5159a0c5410c4017800e1f7403187d100861f3c24680030faa00243cb80110756003c2698649158a1f34194805b052224bc38687110da21bcc1ec826115f6005c14883ab125e1c34474846d13ae13a4307400f80061f5403187d100121e5c14787d8800f000c3ea8009002a1e5c30682fb03421f643e8800f0f96001c02187cf02961f3409f8060801f18340d082fb0339001e3e5860d03421f4417d87d90fbe000c3ea80090f2e0fb40d680228007001c26480330f96003c3ec800300121e5c02b87d103b627f44d04007801e00cc0018059000e1f44063847903a20de4251400780060ed402c80330f96003c3ec80090f2e002c224806903b6014400386dd13421f74624814d0312076202cc0090006002c0af4033800600242688545132d000e001820300c9000e00480030b4200cc02887dd0c86109400380aa8067000c2d08007006501063ef800900b21e5a019c0330fba1f7c001805b0fa200243cb8041016201660ec8c891505010600185a100120594055403380061684028400380b601043ec820900b21cac3e480030f9e0ca401987d905f61f7410480590fbe010406584a90032139c4af877b02ed016600481a48083003c004800b00820f0c02c80650322015c0c984c917a600b40f581d1025a3312032c0590f96068403187df0fb2019426487d30a3a050c3d7815500121e5c3e683a5002206ac3bc84a900161f3c194816d00ea0a3408e878f0ace1abc1b4406580121e5c3e683a500c606843ef800b07d21f3c0b6878d0f2223a40858b170fa501660d083c300c61f7c3ec8009002a002c0b380b70f9a07ac0ae87d3163e05b40eb4041801e1f640d58009002a1e5c00587d100a21f7402084d102ce02dc1e381890f9a07ac3ef80b10f9207640b1894e8083003c3ec80410fa200243cb800b0f96076c44789a08083003c003c4c900a21f7418480070fb2002400a819900121e5c3e880410f9501463e880090ef21f643cb800b00a2132423c89010f9600441d5835300b21554020c0410271014630687d10fb21f4c0e081cb0115003e004800b099a080c10481eb11ca182402d839b001d00ce00480db076a080c02d839b0392003e17d80090f5e1f7410187d100fa1e5a004c8b90f5e00cc00485fd0796002c007871b09a62f4c3ec87d500ca1f4402886430fbe157c09c875111ae019a028c7d90f961f441a981d50fba088c4a187830f0e1d5c33b80d3012e16ac088808f0a4603e4331400f837e002401983cb00161f4c00787dd179e050c28681cf0fb2192432984cd09b21f7c04187d480130f2c00580090c11003e17d87d300a2002c007888f09bd003e01985fd0fa6047c17d87d90356190c3ef86510fa207541e5809f0faa003c033c29701e5003e232855f0f1e1e4439986af131e1d5c24a813b123616a4138800f148100ce1e5800b129a180c3d780330f96136456787d90fa601440a18c190fb901463ec87d7000e315a019c0670fa2002c1e5894d0f5e180c01987dd05f61f6404284c90fa6014460c87d6810b0bec15c88f309bd00ce15c80670fa20f2c005894d0f5e180c01987d5010a134c3ec8ca30fae11ec049826f1786)))) (q (q (ReplayFast.packedGroup 6 0x12e006857d09021414086804a80a71b1467c865e8097003405084810d962e1c134833b13e20aba006c055008614cc00680530bc2012c2dc82f5056e2b5445540538a1a122c02a805300be052411b405393e22974244848700a615f42f180610c7608ac31c840500aa122c0068489090e14c428680570086018c2ce838b0ef201943b7827100ce20a44c387a480cf019c3b28bed113632a2033c5b304350196001882f10b21fbc36b87a880c7121c2448a5d018a33b2030c57d14ba0034244848700c6178c030843f0931018e602806d00a633b2030c48b0fba16ec2be80030fb61434307878111fa17ac01684870912178c286839b00c218c41ca859d0ef226f2030c4f9091204c40cf400d80c227c452e84890019018602f80550292143424582368097178402540598a4e033a02ac0610fba017c02a876b178901562be805900aa1f2447486b080c319340a9405980061f6c02c8caf0f9219340a981130fb9017e00187da80b315f432684310df2021c31c405780b2193423d857d0a5a140c02b804303160d741328b6680b3010c18384d5098e016407381490f9e17ac3b4870b0f961f443ea892f0f990166073847b0afa14b428189ef0006200c41782e100861f3c40a804906d601644228c1d00f6000c02187cf102a0dac02483d880b3178403c84c70119015e296812e80ab193409a40518006269a027c3231001012e22083ba8083112c226835300dd00fe12c8301064100f63b7831d061e140a006c48709f20034105403b8aba068a019c1ab0306095406880f915260402018c66306ad009e2448bd0801f2ca40db800e80470ecc08240198b3a256200bc3ad01f623ec12f821108a5005610281511465004620080b2801f0dbc370400984e21bf2003c00707920f041d9800880171e5c00189870fb500263e880030fb6016c4c38796800f010c3e780050fae18741cd80030fb61f2c0048449078a0ec43cb87cd0652002c2d08007001e1d0c366870b0836310c3ee80150d0600442b6818502f6061c0c080170faa073c09384f10f920b9c17181ff03ee185c3c086af02e100463858331004a1d3c2bc82910021005e2b687d508f2131c14a8c1e802b1f3402183290662155423185d108ce11d4239846d09d61f4c3ea84c70bc2049c25d87c9050e0e14027818703de07ea008cb2f119a0c6a003c009078a0e6c003800f8ed2000c056400780120fdc00580030fb600143eb87cb00120ec43e688bd12761f541e2879703ca1f74326839b00061f6c2f0858311de049c003863901de08fc3be845902dd002e00287d70fb2002c00187db0fba0e6c4ef400b87ee00263e580030fb61f44004879700161f641a981e513ee1dcc394832c8017000c00483d30fa21f2c002839b18861f7402187cf00061f6c2f187970fae079408180fb130e1dac3b887730eea1014204840d11d2226434f87290cee183c3098027065a050428d822703be176433180df08c621dc25687d4801300143eb839b076e016c02183290f9a1f4400487690e16272c3e587730e521dac474800b0fa628543ee8c4313261f62005c5e100061f6c02187cf0ed21c2c63482870ee61ca400580910fb1002e4c987ca800b0e6c00187db000a1f4c23d800b0afa14b428289ef021a1f2c00787d5002e178c3e68291002a1e5c1e980110c9a2cbc3b886f3058a0d1c0c54015802e178c3e680050fa6002c2be847b0a5a1414086800f0faa000c3ed89ef0f96010c3e783c50fa200544974017800a1f4c005857d08f614b4282810d001e1f5400187db13de1f2c02180170f9a0ca400c805b0fa2005460e40198c9a18e422c818a802f001407387d2801f1784035400b800a1f4c1cd80030fb6002c2868535046d002e00287d300161f2c00187db08f60e6c00783c507621e5c54887cd0bde1dc437980170faa138c148849f04e22bea00bc47b0086000c2f08589014214140868c5d01120a0c60a400f800a1f4c3ec800b0f96000c3ed847b07361f441a9800f076e1e5c54885f30ee21bcc16382710111003e00187db0fa21f2c02d800f002b1a343b980d6801f010c19487cd0f9e000c3ed8c6913960a1c2f0858901523172005c0030fb611ec1cd83c905022a442f9876b11d2129428685350d55001600187db000a0f241e083b30f2e1f4402d8986800b000c3ed80050fb2002c43185ed0ed21c2c3b9848d00861f3c3e584e5001e1f541fb87d1125e1f3403483b70f2d003e02185e10b1212043b0810d0425002e00287d900061f6c1cd8bbb0fb9001e08b81ee800b000c3ed839b000a0df41db83b307621e5c54887cb0fa20044597876b0ee623a434f872909161f74307861301e214a429380bf0cc61a5c018400580861f3c1cd80030fb61f34194800705720f241e0879715221f4402d85ef0ed21c2c5b9836300be310c3b586d111d21f4400187db0fba183c1ec8527000a033a003c04306521f342be80030fb61f3c1cd80070f2e0f143e8805b00121da43858c6913960a1c2408b87021a08b428585050fba0b8428683388013000c63740078f961f342d080030fb6010c3e7839b00e62cbc1e987710ed2112432686f311321c2c20d8007080a105c06187d508ca0a44256831a800f193402183290f9a272c1c085e116fa049c061828701de01540e6400380121e5c00187d5000e1f4c23280150fbe) (q (ReplayFast.packedGroup 6 0x1ebc14f85ed0ed61dc439886d10e8a1d5c44c800f0fa6002c02980351446018400f84c30752200402787fd0106124c01d81190035002e007805107ee2184003800118861ebc14f800b006a17b43b88899003e00bc00a4035876e178c60c89b30c3228cc1ff815114b6025c657806501fd00be2f6877111321d5c00f87d900571f54014c99b16c9007e1ef808080170004621805107ee2184005401590021ffc02780350ff9003e3e9805107ee21840038001001e0e6c029820d0476311c00a86190b19005662185ed0ed61cc43d78061002a0ea44f38800802b0114416400f80022244028800107ee218462185ed0ee61ca43b8875711fa001c00583b7005610143e587d90fa21f5c4d0869500d9002e2f687730e521f2c3ec87d1067a1e5a003c05f000e1f32004c44d0896043c1a88886800f1f4c000800707ee052402888610bde1dac014801f002a1f4415c8009053e0dac368800f053d0026000829f00a21ebc62187d7134200d43ea400780520fdc0288861000200543e888910fa62f6400587d7000e002403440298002009e62187d8803f017c1fb800100a2218400a801f0fa1009607c80cc803f310c3ec80290f9500561fb805a8003014400087c907ee1caa000c0010fbd003e51983db02a20254105400180be0144430892301e600742058001001e238c310822b0aaa0054483898111862b745898206801f03cc1fb87d107ee014443081490bde1da446b8089011a061c30f870b0ed61b4400082b90f5e1f4c3e6836b14a6021412488f7004a1d3c00f84e7183200f42d0800f0aed007e28087d706d6007c03e400f88ca003a00fc2e707b100063ef805f01e6000402883f710c2007c4918a82803f21842058349104e1f943dc8091041e17b43b587690eea1b3c46b867703fa11ac128809b07ae23e456d8aa280031f7c02f800107ee03cc0288861011e17b43b488d7001b00dc312400180be0144430892301e6007c310829b07ee01440068861004e1f4403987d7120e1ebc3e987cb0ade119c1d480d70ed61dcc39886c50e52130c34a800100ea2d7c138809d09221a241b881c4805717944498395055601bc2ce4027803e01441fb80f30fa2218402985ef0ee61da446b87290ed61cc43eb87af0fa61f2c34a84c300f61e5c07b867c803f0fdc04780f2801b1f7c079801f005e01441fb80390a5e00fc013802b001a1f2402481b3041e08c454083270f1a2794021403f81e6007c1fb805500a221842f7876911ae07640444039803e0fdc02880f300ae015443085ef0ed2235c04c876b0d9e01fc541401f803e1f7c1fb805500be03cc1fb805110c21db404480378456005200fc7df00be03cc519816107ee014400f807300aa21843b68089011a187c0c385ef0ee61ca43eb87cb0fa200dc2b7809d0d2a113443b80bd0cc5007e02a88610eda0224115808d0c3e17bc3b987290ed61b44025836b003d00de02a88610eda0224046861f0bde1dcc394803704961f4201bc5ef0ed21c2c46b876b0d8a1f5c4a98825053615bc3d781c30ba606dc3e6823514360e0a017c3f7007a1f7c02a8051183200bc430808b01e500be0178037001a00e401f804913e902663d987b50f620e8c20c823112a5015e3ef802700561f2402b81b3028901fe20c87e30c5a083c11884f307ae01fa04bc81f172e142203ac0751409024e347820f0f91024641982310fc9005e42188290fd2005c3d2408d97161884205880a8097202c046804a811f102c3e8408d880e102c40c4081810220ac3fc882d105226dc15d817c811717cc3b488d70f9a10644c0408991c62dd44054087817608e46578a9718b613f2042c0dd01b1020e3fe87fb009e2fb2040c82b104e1bf4416407f882607f43f1404388c6010c28240358bd625542d9876b0ee2046409086d10e8a1d5c01a801a80fb0dac1cf8b8b0536108c14c833101c101ee14d81ba80f300f44794075890a120c182406f890a2812036c3a906a610dc03f855b12e901ae05d8caf002900060da800080b3016433d404b809606f2034c4830371019e1ea82fc80cb121c0a740638bc6113a030ca670071016662680388007000c39a40498006012202bc00315fd0156001886880a7000c3d0404b80061d7a021c00312b500fe001882e807b000c32c40398006213201bc00310a500be00188028057000c40a402780061f0a010c00309c50036001883a800b003424580550afa00842438c7b0086001401e402180060084025800d0916015402b857d00861f3c01580510fb6010c3e784e7029217ac3b587730e621b44029872903e2009c0178037106220f440b847109b609ac232836b07b20f6c24a80f9007d00de3b588e90c1e184c4a18cb70f6a1ee44368058805b2a6c1b58039006e175435e83da8057000c4148845108e20d4407814906d6101c0f18bc5137a063c3b587690a52149c11386d10e1619f406783db006e2cfa010c02100562f9424587dd00be044c3e4402b804200ac00680430476329c6678487061e0be2010c0030bc6012c02b857d152e19040308063005a03ac01081f509c100862f1857d152e19040308063005a03ac006804300ca3054010830b035d01962f1857d0c8232bc025800d0a06141c0ad8baf02d60b2c2e340638006012c00680570afa0a8419d833509c2141c2e3816b015d018654b800513e5) (ReplayFast.packedGroup 4 0x1f2c2f687710eae00aa008c0270015002600080090502259c00e80010016310c0048af5057207c402887af053e0fdc4308a3302c2004c0a480150f9a17c43b987290ed21c2c3b586d1080e0dac01288c50896004442581b1006100564218011101d004e62185e3010d00462f687730e521da438587710ce61dac36881ab073e101c5b98025019a24c4225898715420d443508012801b0dac40940098002002c006805107ee0004005801d001e310c3d7829f002a1ff440087ff155609dc23687710ed21dcc3ab88990e161a7c3948071136e0ffc008828700361fd42f180090736014c099801900ce2af2004c5e3136e0a1c14f801f001201040b983b700c5007e4db8287080a10341c88399076e01743cd80fb00ee114c1d78a928037219c2038025118a046c208844b005a0d44094401580a22184005800f003a0ea42f887710eae1f540148026801f002c0c68000801b11ec4798a3305b218a449b400b8016003c02883f719b20fdc02687c880171f7c028886101e600742f6876911ae102c006800b003a03cc1e887d68017002c3ea400f80a21eba005c0010a7e0fdc03c80018002017a003c661006500063e9800100a221843d785ed0ed61b1438e87c88003017c0008007001601ac2f18c43010e28ca005c05107ee218400380011886))) (q (ReplayFast.packedGroup 2 0x226439486770f9206cc10781c3008e0dec1e480591552005c2ab888d08da2d14038810906e6001a006caf510961fb442181b3041e17b424d876b008e2c0c011800c801f2bd443083490fca20ac414820f09362d14023836b0046202a002c00b00020044007800500420c22008c05107ee218400787d10022) (q (ReplayFast.packedGroup 1 0x2402887af10c2001c0118047144e024a003c00100a20fdc430800b053e1ebc004800513da00340078af5050205242f8876b0ee21dcc3ba86c50eae) (ReplayFast.packedGroup 0 0xa2000c02f87af13f61f7402f8001000a0a044b38001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2398605 : (runProg 6 (evenMask 217) (s2398605,get4 s2398605 0) p2398605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h27 h32 h52 h58 h59 h61 h64 h82 h84 h89 h91 h94 h96 h105 h106 h110 h122 h125
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u42 := (R u106 Z2117 106)
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3909 u27 27) u91 91)
  have u66 := (R (R Z3910 u27 27) u91 91)
  have u3 := (R (R Z3949 u27 27) u91 91)
  have u67 := (R (R Z3950 u27 27) u91 91)
  have u8 := (R (R Z3985 u27 27) u91 91)
  have u72 := (R (R Z3986 u27 27) u91 91)
  have u20 := (R (R (R Z4033 u27 27) u84 84) u91 91)
  have good : Claims4 f s2398605 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4109,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1454 u61 61),(R u110 (R u106 Z2374 106) 110),Z3098⟩,⟨Z556,(R u106 Z1733 106),(R u121 Z2525 121),Z3375⟩,⟨(R (R Z789 u72 72) u96 96),(R u6 Z1912 6),Z2745,Z3670⟩,⟨(R u7 Z1126 7),(R Z2191 u59 59),Z2836,Z3876⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4137,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u32 Z1493 32),Z2399,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z607,Z1777,(R (R Z2589 u82 82) u122 122),Z3441⟩,⟨Z863,(R u7 Z1962 7),Z2766,Z3758⟩,⟨(R u32 (R u20 Z1168 20) 32),Z2230,Z2859,Z4024⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4153,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1582 u91 91) u96 96),Z2427,(R Z3263 u125 125)⟩,⟨(R u6 Z650 6),(R Z1820 u52 52),Z2644,Z3555⟩,⟨Z1019,(R u71 Z2003 71),Z2791,Z3791⟩,⟨(R Z1291 u58 58),(R u106 Z2260 106),Z2904,Z4059⟩⟩,⟨⟨Z481,(R u1 Z1659 1),Z2486,Z3319⟩,⟨(R u71 Z720 71),Z1852,(R Z2697 u84 84),Z3620⟩,⟨Z1057,Z2054,Z2812,Z3835⟩,⟨(R u32 (R u20 Z1392 20) 32),(R u110 Z2306 110),(R u121 Z3036 121),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4123,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1478 u94 94) u125 125),Z2384,(R Z3102 u122 122)⟩,⟨Z574,Z1748,(R u121 Z2532 121),Z3385⟩,⟨(R u1 Z806 1),(R Z1926 u46 46),(R Z2751 u125 125),Z3696⟩,⟨Z1132,Z2201,Z2843,Z3880⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4141,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1500,Z2411,Z3242⟩,⟨Z619,Z1784,Z2594,Z3498⟩,⟨Z911,(R u7 Z1973 7),Z2771,Z3762⟩,⟨(R u32 Z1178 32),Z2240,(R (R Z2884 u52 52) u64 64),Z4029⟩⟩,⟨⟨⟨Z424,Z4157,Z424,Z424⟩,(R u32 Z1589 32),Z2435,Z3295⟩,⟨(R u110 (R u70 Z677 70) 110),Z1828,Z2675,Z3568⟩,⟨Z1032,Z2016,Z2796,Z3806⟩,⟨(R (R (R Z1316 u82 82) u89 89) u94 94),(R u106 Z2264 106),Z2909,(R (R Z4063 u27 27) u91 91)⟩⟩,⟨⟨Z507,(R u65 Z1679 65),(R u57 Z2496 57),Z3325⟩,⟨(R u71 Z727 71),(R Z1874 u5 5),Z2703,Z3645⟩,⟨Z1079,(R Z2063 u72 72),Z2817,Z3858⟩,⟨Z1417,(R u110 (R u106 Z2356 106) 110),Z3052,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u20 Z161 20),Z4127,(R u20 Z161 20),(R u20 Z161 20)⟩,(R u32 Z1483 32),Z2389,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z578,Z1754,(R (R Z2562 u52 52) u58 58),Z3412⟩,⟨(R u65 Z837 65),(R u70 Z1941 70),Z2755,Z3721⟩,⟨(R u71 Z1146 71),(R Z2217 u105 105),Z2847,Z3884⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4145,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u32 Z1538 32),Z2416,Z3247⟩,⟨(R Z628 u69 69),(R Z1795 u67 67),(R (R Z2618 u52 52) u59 59),Z3512⟩,⟨(R (R (R Z948 u67 67) u84 84) u91 91),(R u7 Z1978 7),Z2782,Z3776⟩,⟨(R (R (R Z1214 u72 72) u84 84) u96 96),(R u106 Z2250 106),Z2889,Z4049⟩⟩,⟨⟨⟨(R u106 Z451 106),Z4161,(R u106 Z451 106),(R u106 Z451 106)⟩,(R (R u32 Z1610 32) u64 64),(R Z2460 u64 64),Z3302⟩,⟨(R u7 Z694 7),Z1839,Z2681,Z3596⟩,⟨Z1039,Z2025,Z2802,Z3826⟩,⟨(R (R (R (R Z1320 u82 82) u89 89) u94 94) u122 122),Z2269,(R u57 Z2927 57),(R (R Z4069 u27 27) u91 91)⟩⟩,⟨⟨(R (R Z526 u67 67) u91 91),Z1693,(R u57 Z2503 57),Z3333⟩,⟨Z746,Z1889,(R Z2725 u61 61),Z3654⟩,⟨(R (R Z1105 u82 82) u94 94),(R u57 Z2081 57),Z2821,Z3862⟩,⟨Z1428,(R u110 Z2363 110),(R (R (R Z3076 u52 52) u58 58) u59 59),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4131,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1487,Z2394,(R u110 Z3198 110)⟩,⟨Z590,(R Z1769 u3 3),Z2570,Z3427⟩,⟨Z854,(R u110 (R u70 Z1949 70) 110),Z2760,Z3737⟩,⟨(R u71 Z1153 71),(R Z2222 u105 105),Z2854,Z4018⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4149,(R u1 Z382 1),(R u1 Z382 1)⟩,Z1550,Z2421,(R Z3258 u125 125)⟩,⟨(R u6 Z638 6),Z1799,Z2636,Z3522⟩,⟨(R (R u20 Z976 20) u52 52),(R u71 Z1994 71),Z2786,Z3784⟩,⟨(R u57 Z1234 57),Z2255,Z2896,Z4055⟩⟩,⟨⟨⟨(R u106 Z466 106),Z4165,(R u106 Z466 106),(R u106 Z466 106)⟩,(R u1 Z1647 1),Z2466,(R Z3315 u96 96)⟩,⟨(R u7 Z703 7),Z1848,Z2690,Z3616⟩,⟨Z1048,(R Z2035 u8 8),Z2808,Z3830⟩,⟨(R u32 Z1388 32),(R (R Z2297 u46 46) u61 61),(R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u125 125),(R (R Z4073 u27 27) u91 91)⟩⟩,⟨⟨Z551,(R (R Z1718 u2 2) u42 42),(R u121 Z2516 121),Z3341⟩,⟨(R u32 Z755 32),(R Z1900 u69 69),Z2733,Z3663⟩,⟨(R u7 Z1118 7),(R u110 (R u106 Z2161 106) 110),Z2831,Z3868⟩,⟨Z1440,(R u110 (R u106 Z2368 106) 110),Z3087,Z4105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4110,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1468,(R u110 Z2379 110),(R Z3099 u122 122)⟩,⟨Z559,(R u106 Z1736 106),(R u121 Z2528 121),Z3380⟩,⟨(R u1 Z795 1),(R u6 Z1915 6),(R Z2747 u125 125),Z3677⟩,⟨(R u7 Z1127 7),(R Z2193 u59 59),Z2837,Z3877⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4138,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u32 Z1494 32),Z2401,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨Z609,Z1778,(R (R Z2591 u82 82) u122 122),Z3443⟩,⟨Z898,(R u7 Z1967 7),Z2767,Z3759⟩,⟨(R u32 Z1172 32),Z2231,Z2863,Z4025⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4154,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1583 u91 91) u96 96),Z2430,Z3291⟩,⟨(R u70 Z664 70),(R Z1823 u52 52),Z2645,Z3563⟩,⟨Z1022,(R u71 Z2004 71),Z2792,Z3801⟩,⟨(R Z1292 u58 58),(R u106 Z2261 106),Z2906,Z4060⟩⟩,⟨⟨(R (R Z495 u3 3) u27 27),(R u65 Z1670 65),Z2488,Z3320⟩,⟨(R u71 Z721 71),Z1860,(R Z2698 u84 84),Z3632⟩,⟨(R u6 Z1060 6),(R Z2059 u72 72),Z2813,Z3837⟩,⟨(R u32 (R u20 Z1393 20) 32),(R u110 Z2311 110),(R u121 Z3037 121),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4124,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R (R Z1479 u89 89) u94 94) u125 125),Z2385,(R Z3104 u122 122)⟩,⟨Z575,Z1749,Z2537,Z3386⟩,⟨(R u1 Z811 1),(R u70 Z1935 70),(R Z2752 u125 125),Z3716⟩,⟨(R u71 Z1139 71),Z2203,Z2844,Z3881⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4142,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1534,Z2413,Z3243⟩,⟨Z622,Z1786,Z2613,Z3501⟩,⟨(R (R Z924 u3 3) u27 27),(R u7 Z1974 7),Z2777,Z3763⟩,⟨(R u32 (R u20 Z1181 20) 32),Z2241,(R (R Z2885 u52 52) u64 64),Z4030⟩⟩,⟨⟨⟨Z433,Z4158,Z433,Z433⟩,(R u32 Z1590 32),(R (R Z2456 u46 46) u64 64),Z3296⟩,⟨Z686,Z1830,Z2676,Z3570⟩,⟨Z1034,Z2019,Z2797,Z3811⟩,⟨(R (R (R (R Z1317 u82 82) u89 89) u94 94) u122 122),(R u106 Z2265 106),Z2910,(R (R Z4065 u27 27) u91 91)⟩⟩,⟨⟨Z513,(R u65 Z1682 65),(R u57 Z2497 57),Z3327⟩,⟨(R u71 Z729 71),(R Z1875 u5 5),Z2713,Z3651⟩,⟨(R u70 Z1086 70),(R u57 Z2076 57),Z2818,Z3859⟩,⟨(R (R (R Z1422 u84 84) u91 91) u96 96),(R u110 (R u106 Z2360 106) 110),(R (R (R (R Z3073 u52 52) u58 58) u59 59) u64 64),Z4085⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4128,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u32 Z1484 32),Z2390,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨Z579,Z1760,(R (R Z2563 u52 52) u58 58),Z3415⟩,⟨(R (R Z840 u82 82) u89 89),(R u70 Z1944 70),Z2757,Z3722⟩,⟨(R u71 Z1148 71),(R Z2218 u105 105),Z2849,Z3885⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4146,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u32 Z1543 32),Z2418,Z3255⟩,⟨(R Z631 u69 69),(R Z1796 u67 67),Z2621,Z3514⟩,⟨(R (R (R Z949 u67 67) u84 84) u91 91),(R u71 Z1988 71),Z2783,Z3778⟩,⟨(R u57 Z1223 57),(R u106 Z2251 106),Z2890,Z4051⟩⟩,⟨⟨⟨(R u106 Z454 106),Z4162,(R u106 Z454 106),(R u106 Z454 106)⟩,(R (R u32 Z1612 32) u64 64),(R (R Z2461 u46 46) u64 64),Z3307⟩,⟨(R u7 Z695 7),Z1841,Z2684,Z3613⟩,⟨Z1041,Z2028,Z2803,Z3827⟩,⟨Z1375,Z2274,(R u57 Z2928 57),(R (R Z4070 u27 27) u91 91)⟩⟩,⟨⟨Z527,Z1696,(R u57 Z2505 57),Z3335⟩,⟨(R u32 Z749 32),Z1890,(R Z2726 u61 61),Z3656⟩,⟨Z1110,(R u57 Z2083 57),Z2823,Z3863⟩,⟨Z1429,(R u110 Z2365 110),(R (R (R Z3077 u52 52) u59 59) u64 64),Z4089⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4132,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1488,Z2395,(R (R (R Z3206 u94 94) u122 122) u125 125)⟩,⟨Z599,Z1773,Z2573,Z3433⟩,⟨(R u20 Z856 20),(R u70 Z1950 70),Z2761,Z3739⟩,⟨(R u71 Z1155 71),Z2223,Z2855,Z4020⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4150,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1575,Z2422,(R Z3259 u125 125)⟩,⟨(R u6 Z641 6),Z1800,Z2641,Z3524⟩,⟨(R (R u20 Z977 20) u52 52),(R u71 Z1997 71),Z2787,Z3786⟩,⟨(R u57 Z1235 57),Z2257,Z2900,Z4056⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4166,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u1 Z1653 1),Z2469,(R Z3316 u96 96)⟩,⟨(R u7 Z704 7),Z1849,Z2694,Z3617⟩,⟨(R Z1051 u69 69),Z2042,Z2809,Z3831⟩,⟨(R u20 Z1389 20),(R (R Z2299 u46 46) u61 61),(R u121 Z3026 121),(R (R Z4074 u27 27) u91 91)⟩⟩,⟨⟨Z552,(R u106 Z1721 106),(R u121 Z2519 121),Z3351⟩,⟨(R u32 Z758 32),(R Z1901 u69 69),Z2736,Z3665⟩,⟨(R u7 Z1120 7),(R (R u106 (R Z2167 u105 105) 106) u122 122),Z2833,Z3873⟩,⟨(R Z1450 u61 61),(R u110 Z2369 110),Z3095,Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4111,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R (R (R Z1476 u89 89) u94 94) u125 125),Z2382,(R Z3100 u122 122)⟩,⟨Z567,(R Z1742 u66 66),(R u121 Z2529 121),Z3382⟩,⟨(R u1 Z798 1),(R u6 Z1918 6),(R Z2748 u125 125),Z3689⟩,⟨(R u7 Z1129 7),(R Z2194 u59 59),Z2840,Z3878⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4139,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u32 Z1496 32),Z2404,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z612,Z1780,(R (R Z2592 u82 82) u122 122),Z3445⟩,⟨(R u20 Z902 20),(R u7 Z1968 7),Z2768,Z3760⟩,⟨(R u32 (R u20 Z1174 20) 32),Z2232,(R (R Z2880 u52 52) u64 64),Z4026⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4155,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1585 u91 91) u96 96),Z2433,Z3292⟩,⟨(R u110 (R u70 Z668 70) 110),(R Z1824 u52 52),Z2646,Z3564⟩,⟨(R Z1025 u5 5),Z2005,Z2793,Z3803⟩,⟨(R Z1293 u58 58),(R u106 Z2262 106),Z2907,Z4061⟩⟩,⟨⟨(R (R Z500 u3 3) u27 27),(R u65 Z1673 65),(R u57 Z2490 57),Z3321⟩,⟨(R u71 Z723 71),Z1866,(R Z2699 u84 84),Z3633⟩,⟨(R u6 Z1073 6),(R Z2060 u72 72),Z2814,Z3840⟩,⟨(R u32 Z1394 32),Z2317,(R u121 Z3039 121),Z4082⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4125,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R (R Z1480 u89 89) u125 125),Z2386,Z3158⟩,⟨Z576,Z1751,Z2541,Z3388⟩,⟨(R u65 Z830 65),(R u70 Z1938 70),Z2753,Z3718⟩,⟨(R u71 Z1142 71),Z2214,Z2845,Z3882⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4143,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u32 Z1536 32),Z2414,Z3244⟩,⟨Z625,Z1789,(R (R Z2615 u52 52) u59 59),Z3509⟩,⟨Z937,(R u7 Z1976 7),Z2780,Z3773⟩,⟨Z1193,Z2242,Z2887,Z4031⟩⟩,⟨⟨⟨(R (R Z443 u2 2) u42 42),Z4159,(R (R Z443 u2 2) u42 42),(R (R Z443 u2 2) u42 42)⟩,(R u32 Z1595 32),(R (R Z2458 u46 46) u64 64),Z3298⟩,⟨(R u7 Z688 7),Z1833,Z2678,Z3589⟩,⟨Z1035,Z2022,Z2800,Z3823⟩,⟨(R (R (R Z1318 u89 89) u94 94) u122 122),Z2266,Z2911,(R (R Z4067 u27 27) u91 91)⟩⟩,⟨⟨(R (R Z521 u67 67) u91 91),(R u65 Z1685 65),(R u57 Z2499 57),Z3328⟩,⟨(R u71 Z730 71),Z1881,(R Z2721 u61 61),Z3652⟩,⟨(R u70 Z1093 70),(R u57 Z2078 57),Z2819,Z3860⟩,⟨(R (R (R Z1423 u84 84) u91 91) u96 96),(R u110 (R u106 Z2361 106) 110),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4086⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),Z4129,(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z188 u66 66) u67 67) u72 72) u84 84)⟩,(R u32 Z1485 32),Z2392,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨Z580,Z1763,(R (R Z2565 u52 52) u58 58),Z3417⟩,⟨(R u20 Z847 20),(R u110 (R u70 Z1946 70) 110),Z2758,Z3733⟩,⟨(R u71 Z1150 71),(R Z2219 u105 105),Z2850,Z3886⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4147,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u32 Z1544 32),Z2419,Z3256⟩,⟨Z633,(R Z1797 u67 67),Z2623,Z3517⟩,⟨(R u20 Z952 20),(R u71 Z1991 71),Z2784,Z3780⟩,⟨(R u57 Z1225 57),(R u106 Z2252 106),Z2891,Z4053⟩⟩,⟨⟨⟨(R u106 Z457 106),Z4163,(R u106 Z457 106),(R u106 Z457 106)⟩,(R (R u32 Z1613 32) u64 64),(R u110 Z2462 110),(R Z3313 u96 96)⟩,⟨(R u7 Z700 7),Z1846,Z2685,Z3614⟩,⟨Z1043,(R Z2033 u8 8),Z2806,Z3828⟩,⟨(R u32 (R u20 Z1386 20) 32),Z2276,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R (R Z4071 u27 27) u91 91)⟩⟩,⟨⟨Z548,Z1705,(R u57 Z2506 57),Z3337⟩,⟨(R u32 Z751 32),Z1892,Z2729,Z3658⟩,⟨(R u7 Z1113 7),(R u110 (R u106 Z2154 106) 110),Z2824,Z3864⟩,⟨Z1430,(R u110 (R u106 Z2366 106) 110),Z3083,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4135,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1490,Z2396,Z3211⟩,⟨(R Z601 u5 5),Z1774,Z2579,Z3434⟩,⟨(R u20 Z858 20),(R u110 (R u70 Z1951 70) 110),Z2764,Z3756⟩,⟨(R u71 Z1156 71),Z2228,Z2857,Z4022⟩⟩,⟨⟨⟨(R u1 Z385 1),Z4151,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1576,Z2424,(R Z3260 u125 125)⟩,⟨(R u6 Z644 6),Z1806,Z2642,Z3531⟩,⟨Z1004,(R u71 Z2000 71),Z2788,Z3787⟩,⟨(R Z1237 u27 27),Z2258,Z2902,Z4057⟩⟩,⟨⟨⟨Z474,Z4167,Z474,Z474⟩,(R u1 Z1655 1),(R u110 Z2475 110),Z3317⟩,⟨(R u7 Z706 7),Z1850,(R Z2695 u84 84),Z3618⟩,⟨(R Z1053 u69 69),Z2045,Z2810,Z3832⟩,⟨(R u20 Z1390 20),(R (R Z2301 u46 46) u61 61),(R u121 Z3027 121),(R (R Z4075 u27 27) u91 91)⟩⟩,⟨⟨Z553,(R u106 Z1727 106),(R u121 Z2522 121),Z3372⟩,⟨Z772,(R Z1902 u69 69),Z2738,Z3666⟩,⟨(R u7 Z1122 7),Z2170,Z2834,Z3874⟩,⟨(R Z1451 u61 61),(R u110 Z2371 110),Z3096,Z4107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4112,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1477 u89 89) u94 94) u125 125),Z2383,(R Z3101 u122 122)⟩,⟨Z570,Z1746,(R u121 Z2531 121),Z3384⟩,⟨(R u1 Z804 1),(R u6 Z1921 6),(R Z2750 u125 125),Z3690⟩,⟨(R u7 Z1130 7),(R Z2195 u59 59),Z2841,Z3879⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4140,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u32 Z1497 32),Z2408,(R (R Z3237 u59 59) u61 61)⟩,⟨Z616,Z1783,(R (R Z2593 u82 82) u122 122),Z3446⟩,⟨(R u20 Z905 20),(R u7 Z1971 7),Z2770,Z3761⟩,⟨(R u20 Z1176 20),Z2233,(R (R Z2881 u52 52) u64 64),Z4027⟩⟩,⟨⟨⟨Z421,Z4156,Z421,Z421⟩,(R Z1586 u91 91),Z2434,Z3293⟩,⟨(R u110 (R u70 Z674 70) 110),(R Z1825 u52 52),Z2674,Z3566⟩,⟨(R Z1027 u5 5),Z2011,Z2794,Z3805⟩,⟨(R Z1295 u58 58),(R u106 Z2263 106),Z2908,Z4062⟩⟩,⟨⟨Z504,(R u65 Z1676 65),(R u57 Z2493 57),Z3323⟩,⟨(R u71 Z726 71),Z1869,Z2700,Z3641⟩,⟨(R u6 Z1077 6),(R Z2061 u72 72),Z2815,Z3854⟩,⟨(R u20 Z1395 20),(R (R Z2328 u105 105) u125 125),(R Z3050 u91 91),Z4083⟩⟩⟩,⟨⟨⟨⟨Z141,Z4126,Z141,Z141⟩,(R u32 Z1482 32),Z2388,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨Z577,Z1752,Z2560,Z3390⟩,⟨(R u65 Z834 65),(R u110 (R u70 Z1940 70) 110),Z2754,Z3719⟩,⟨(R u71 Z1144 71),Z2215,Z2846,Z3883⟩⟩,⟨⟨⟨Z368,Z4144,Z368,Z368⟩,(R u32 Z1537 32),Z2415,Z3245⟩,⟨(R Z627 u69 69),(R Z1794 u67 67),(R (R Z2616 u52 52) u59 59),Z3510⟩,⟨(R (R (R Z945 u67 67) u84 84) u91 91),(R u7 Z1977 7),Z2781,Z3775⟩,⟨(R (R (R Z1210 u72 72) u84 84) u96 96),Z2243,Z2888,(R (R Z4048 u27 27) u91 91)⟩⟩,⟨⟨⟨Z450,Z4160,Z450,Z450⟩,(R (R u32 Z1609 32) u64 64),(R (R Z2459 u46 46) u64 64),Z3301⟩,⟨(R u7 Z691 7),Z1837,Z2679,Z3591⟩,⟨Z1037,Z2023,Z2801,Z3824⟩,⟨(R (R (R Z1319 u82 82) u89 89) u122 122),Z2268,(R u57 Z2926 57),(R (R Z4068 u27 27) u91 91)⟩⟩,⟨⟨(R (R Z525 u67 67) u91 91),(R Z1687 u105 105),(R u57 Z2502 57),Z3331⟩,⟨(R u71 Z732 71),Z1886,(R Z2722 u61 61),Z3653⟩,⟨(R u70 Z1099 70),(R u57 Z2080 57),Z2820,Z3861⟩,⟨(R (R (R Z1426 u84 84) u91 91) u96 96),(R u110 (R u106 Z2362 106) 110),(R (R (R Z3075 u58 58) u59 59) u64 64),Z4087⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),Z4130,(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84),(R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84)⟩,Z1486,Z2393,(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨Z587,(R Z1768 u3 3),(R (R Z2567 u52 52) u58 58),Z3424⟩,⟨(R u20 Z849 20),(R u70 Z1947 70),Z2759,Z3735⟩,⟨(R u71 Z1152 71),(R Z2220 u105 105),Z2853,(R (R Z4017 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4148,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1549,Z2420,Z3257⟩,⟨(R u6 Z635 6),(R Z1798 u67 67),Z2625,Z3519⟩,⟨(R (R u20 Z973 20) u52 52),(R u71 Z1993 71),Z2785,Z3783⟩,⟨(R u57 Z1226 57),(R u106 Z2253 106),Z2895,Z4054⟩⟩,⟨⟨⟨(R u106 Z463 106),Z4164,(R u106 Z463 106),(R u106 Z463 106)⟩,(R u1 Z1644 1),(R u110 Z2464 110),(R Z3314 u96 96)⟩,⟨(R u7 Z701 7),Z1847,Z2687,Z3615⟩,⟨Z1045,(R Z2034 u8 8),Z2807,Z3829⟩,⟨(R u32 Z1387 32),Z2289,(R u121 Z2936 121),(R (R Z4072 u27 27) u91 91)⟩⟩,⟨⟨Z550,(R (R Z1715 u2 2) u42 42),Z2511,Z3339⟩,⟨Z752,Z1895,Z2730,Z3661⟩,⟨(R u7 Z1116 7),(R u110 (R u106 Z2156 106) 110),Z2829,Z3866⟩,⟨Z1434,(R u110 (R u106 Z2367 106) 110),Z3085,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4136,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1491,Z2398,Z3231⟩,⟨(R Z602 u5 5),Z1775,(R Z2588 u122 122),Z3437⟩,⟨(R u20 Z860 20),Z1958,Z2765,Z3757⟩,⟨Z1158,Z2229,Z2858,Z4023⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4152,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1581 u91 91) u96 96),Z2425,(R Z3261 u125 125)⟩,⟨(R u6 Z647 6),Z1810,Z2643,Z3542⟩,⟨Z1013,(R u71 Z2002 71),Z2790,Z3789⟩,⟨Z1269,Z2259,Z2903,Z4058⟩⟩,⟨⟨Z478,(R u1 Z1656 1),(R u110 Z2477 110),Z3318⟩,⟨(R u71 Z717 71),Z1851,(R Z2696 u84 84),Z3619⟩,⟨(R Z1056 u69 69),Z2051,Z2811,Z3833⟩,⟨Z1391,(R u110 Z2304 110),(R u121 Z3028 121),(R (R Z4076 u27 27) u91 91)⟩⟩,⟨⟨Z555,(R u106 Z1730 106),(R u121 Z2523 121),Z3373⟩,⟨(R (R Z786 u72 72) u96 96),Z1905,Z2742,Z3668⟩,⟨(R u7 Z1124 7),Z2181,Z2835,Z3875⟩,⟨(R Z1452 u61 61),(R u110 (R u106 Z2372 106) 110),Z3097,Z4108⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2398605 ok2398605)
