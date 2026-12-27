import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3244301) (lf 548899) (lf 548899)) (node (lf 22542605918217) (lf 116560715481146) (lf 22542605918217) (lf 22542605918217)) (lf 14027382921) (lf 128108474425541)) (node (node (lf 270353) (lf 3318163) (lf 270353) (lf 270353)) (node (lf 8781505959783715651750) (lf 139654889193596) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1712335) (lf 131407411765419)) (node (node (lf 101715094462613) (lf 15301910628) (lf 101715094462613) (lf 101715094462613)) (lf 1531963) (lf 16711885013) (lf 15906709713)) (node (node (lf 10625756950164884652048) (lf 15033573472) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 106115691389089) (lf 52232909938767) (lf 1153060608667254972))) (node (node (node (lf 565253) (lf 3522841) (lf 565253) (lf 565253)) (node (lf 8560118005452542083208) (lf 15705047146) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 120410416455883) (lf 1612349146650951718)) (node (node (lf 14161207443) (lf 3211631) (lf 14161207443) (lf 14161207443)) (lf 12550824083) (lf 1744981) (lf 16980484331)) (node (node (lf 7969822190145161560200) (lf 11275395112) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1548349) (lf 122610245001371) (lf 1859795)) (node (node (lf 11208532131) (lf 102264782405656) (lf 11208532131) (lf 11208532131)) (lf 9445602264933327044768) (lf 140202699612319) (lf 1153061708850118846))) (node (node (node (lf 11342651529) (lf 3473717) (lf 11342651529) (lf 11342651529)) (node (lf 1417261) (lf 126458199326806) (lf 1417261) (lf 1417261)) (lf 7315497029) (lf 1908841)) (node (node (lf 117108525670547) (lf 3416479) (lf 117108525670547) (lf 117108525670547)) (lf 34638307581975) (lf 1761367) (lf 69826438324327)) (node (node (lf 4093878293) (lf 15033491552) (lf 4093878293) (lf 4093878293)) (lf 106115557138589) (lf 68725718556749) (lf 1693423836756508728)) (node (node (lf 55528894308389) (lf 123156577386536) (lf 55528894308389) (lf 55528894308389)) (lf 55531042086981) (lf 141302345490653) (lf 17249067233))) (node (node (node (lf 253969) (lf 3178833) (lf 253969) (lf 253969)) (node (lf 8707709976289488486564) (lf 138553498501216) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7449731143) (lf 16712016101)) (node (node (lf 87421443301523) (lf 12080685108) (lf 87421443301523) (lf 87421443301523)) (lf 66524279021593) (lf 9076770979996205891734) (lf 131407411994799)) (node (node (lf 6375612447) (lf 11275477032) (lf 6375612447) (lf 6375612447)) (lf 106115691405487) (lf 139103053717709) (lf 1040475)) (node (node (lf 8412526040113757855876) (lf 128654940913716) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 12027664488512300269574) (lf 15772459235) (lf 3195139)))) (node (node (node (node (lf 1597573) (lf 3162383) (lf 1597573) (lf 1597573)) (node (lf 89464347826477860678582280) (lf 125356808634426) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 14027366537) (lf 1062977070778040516)) (node (node (lf 1319057) (lf 3514795) (lf 1319057) (lf 1319057)) (lf 106114751783081) (lf 15101206733) (lf 1071986469458493610)) (node (node (lf 101715094462601) (lf 15704563818) (lf 101715094462601) (lf 101715094462601)) (lf 103916399648939) (lf 15101272217) (lf 17248886993)) (node (node (lf 123708011454623) (lf 15436226662) (lf 123708011454623) (lf 123708011454623)) (lf 141300197744801) (lf 123710025195727) (lf 14093889002892771967038))) (node (node (node (lf 1613957) (lf 3277089) (lf 1613957) (lf 1613957)) (node (lf 10994736881380318609451) (lf 117661971955796) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 129207314784459) (lf 131407143526599)) (node (node (lf 29138736029715) (lf 3252619) (lf 29138736029715) (lf 29138736029715)) (lf 1387141674337476644) (lf 1531274456545656852) (lf 130307900350669)) (node (node (lf 120407194837147) (lf 1105974) (lf 120407194837147) (lf 120407194837147)) (lf 11658617006051033448476) (lf 990912328639266970) (lf 17114800375)) (node (node (lf 11476983971) (lf 125354526933016) (lf 11476983971) (lf 11476983971)) (lf 13356277955) (lf 8265145767599913156766) (lf 2105473))) (node (node (node (lf 630801) (lf 3408183) (lf 630801) (lf 630801)) (node (lf 7315234853) (lf 139652339056726) (lf 7315234853) (lf 7315234853)) (lf 14832738507) (lf 66527500738601)) (node (node (lf 117110136316053) (lf 3441023) (lf 117110136316053) (lf 117110136316053)) (lf 11437260579666835849238) (lf 1540282755446259734) (lf 13503584176538449985582)) (node (node (lf 12684861595) (lf 15436144742) (lf 12684861595) (lf 12684861595)) (lf 139100905971885) (lf 139103322218715) (lf 141303956054201)) (node (node (lf 125905424130211) (lf 136350717116456) (lf 125905424130211) (lf 125905424130211)) (lf 14295802051) (lf 123709890961617) (lf 141304224751841))) (node (node (node (lf 1302673) (lf 3391829) (lf 1302673) (lf 1302673)) (node (lf 7449468967) (lf 136354743648356) (lf 7449468967) (lf 7449468967)) (lf 14966989007) (lf 16712016041)) (node (node (lf 711652314142883974) (lf 12483338298) (lf 711652314142883974) (lf 711652314142883974)) (lf 101716973658265) (lf 14564384981) (lf 140203773452463)) (node (node (lf 10805829783) (lf 1187894) (lf 10805829783) (lf 10805829783)) (lf 140200686117023) (lf 9298167940976811344028) (lf 745531)) (node (node (lf 56628003282983) (lf 12482723894) (lf 56628003282983) (lf 56628003282983)) (lf 15503777987) (lf 15504007363) (lf 3350935)))) (node (node (node (node (lf 1335443) (lf 3293455) (lf 1335443) (lf 1335443)) (node (lf 92919941079177) (lf 138550948364346) (lf 92919941079177) (lf 92919941079177)) (lf 14564335753) (lf 1062977070777794724)) (node (node (lf 1543675923) (lf 3506533) (lf 1543675923) (lf 1543675923)) (lf 11879686313) (lf 14295916739) (lf 68726792478821)) (node (node (lf 119307280490633) (lf 16912523388) (lf 119307280490633) (lf 119307280490633)) (lf 105015911276699) (lf 1794139) (lf 1153052362330144944)) (node (node (lf 123708011454617) (lf 16644186232) (lf 123708011454617) (lf 123708011454617)) (lf 106115557105825) (lf 140202833862871) (lf 141304358887647))) (node (node (node (lf 581639) (lf 3522851) (lf 581639) (lf 581639)) (node (lf 129204227498147) (lf 126458065109076) (lf 129204227498147) (lf 129204227498147)) (lf 129207314768067) (lf 131407143297191)) (node (node (lf 46731190542357) (lf 3449251) (lf 46731190542357) (lf 46731190542357)) (lf 103915996995733) (lf 121510599237829) (lf 15906676941)) (node (node (lf 102815008776339) (lf 1572999) (lf 102815008776339) (lf 102815008776339)) (lf 106115557187741) (lf 68725987057755) (lf 17114783959)) (node (node (lf 15235113123) (lf 139648178307096) (lf 15235113123) (lf 15235113123)) (lf 13624729795) (lf 9371950412022486253726) (lf 70926889590881))) (node (node (node (lf 1679505) (lf 3178813) (lf 1679505) (lf 1679505)) (node (lf 12684992683) (lf 128657491050586) (lf 12684992683) (lf 12684992683)) (lf 15906513101) (lf 16712016103)) (node (node (lf 7822230220957683957892) (lf 1187845) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 31339772813337) (lf 122610110881943) (lf 16040943791)) (node (node (lf 14832378013) (lf 16644104312) (lf 14832378013) (lf 14832378013)) (lf 9298023808194401697948) (lf 121510733455517) (lf 1153058410315055288)) (node (node (lf 99517413531813) (lf 102266661453876) (lf 99517413531813) (lf 99517413531813)) (lf 14295867589) (lf 123709890896033) (lf 141304224555201))) (node (node (node (lf 1433735) (lf 3539285) (lf 1433735) (lf 1433735)) (node (lf 12819243183) (lf 136354877866086) (lf 12819243183) (lf 12819243183)) (lf 16040714443) (lf 7449976939)) (node (node (lf 1253401) (lf 14228168788) (lf 1253401) (lf 1253401)) (lf 136902151184553) (lf 136904298930391) (lf 16040960209)) (node (node (lf 12819095707) (lf 1573009) (lf 12819095707) (lf 12819095707)) (lf 1144019871287689390) (lf 1826911) (lf 14020102025498287898684)) (node (node (lf 96218610196643) (lf 14630469686) (lf 96218610196643) (lf 96218610196643)) (lf 127008023044291) (lf 8634112179769926238370) (lf 3514795)))) (node (node (node (node (lf 1089541) (lf 3375385) (lf 1089541) (lf 1089541)) (node (lf 101716705222793) (lf 14631305306) (lf 101716705222793) (lf 101716705222793)) (lf 1044953874094915720) (lf 1612349146718330918)) (node (node (lf 12013707411) (lf 3457383) (lf 12013707411) (lf 12013707411)) (lf 12550840499) (lf 14430134419) (lf 68726792429613)) (node (node (lf 6789122479188201341064) (lf 1187975) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 855787295844221082) (lf 122610379350171) (lf 1153051262549885104)) (node (node (lf 8265006124671624741008) (lf 17046839422) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 7121298999747529801888) (lf 122610245099727) (lf 140204310388927))) (node (node (node (lf 1630343) (lf 3522857) (lf 1630343) (lf 1630343)) (node (lf 129205167055019) (lf 139652204838996) (lf 129205167055019) (lf 129205167055019)) (lf 1679437) (lf 8781695141208057757862)) (node (node (lf 86321931657363) (lf 3187075) (lf 86321931657363) (lf 86321931657363)) (lf 846777897163571348) (lf 8117540287063797563540) (lf 139104127590605)) (node (node (lf 837756402579759250) (lf 14362402902) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100906021045) (lf 53332555767885) (lf 206716776947816)) (node (node (lf 55528088969251) (lf 12886278184) (lf 55528088969251) (lf 55528088969251)) (lf 15235375299) (lf 12987084341976450695200) (lf 141304359002305))) (node (node (node (lf 1417373) (lf 3547567) (lf 1417373) (lf 1417373)) (node (lf 15906250925) (lf 125359358771296) (lf 15906250925) (lf 15906250925)) (lf 8707854109071898132676) (lf 15638257833)) (node (node (lf 47830836387863) (lf 10201636888) (lf 47830836387863) (lf 47830836387863)) (lf 66524279136281) (lf 122609976533143) (lf 17114718415)) (node (node (lf 8117414157133615939732) (lf 17046757502) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1564735) (lf 139103322218709) (lf 1024107)) (node (node (lf 6641602578041397330052) (lf 119858847760436) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8412670172895966150788) (lf 9445746397716005126304) (lf 17248821441))) (node (node (node (lf 1695919) (lf 3473751) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 138554169589866) (lf 16040452267) (lf 16040452267)) (lf 8781650092566125297862) (lf 130307900334251)) (node (node (lf 10330428896601853558792) (lf 14630821978) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 1116998273120764072) (lf 136903762043033) (lf 16040927409)) (node (node (lf 14966841503) (lf 14362484822) (lf 14966841503) (lf 14966841503)) (lf 1144019321196232862) (lf 69825498701911) (lf 140754468831420)) (node (node (lf 783718705347707014) (lf 16643981366) (lf 783718705347707014) (lf 783718705347707014)) (lf 14564253893) (lf 1603340847951945764) (lf 3211529))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3260685) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 89462576903014139050622984) (lf 117660227125306) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 15638143175) (lf 130307497681093)) (node (node (lf 401425) (lf 3342687) (lf 401425) (lf 401425)) (lf 1450033) (lf 15101206735) (lf 129207851638955)) (node (node (lf 119307280507029) (lf 15435874309) (lf 119307280507029) (lf 119307280507029)) (lf 105016045559987) (lf 14564368537) (lf 15906709681)) (node (node (lf 106113677910173) (lf 15301640209) (lf 106113677910173) (lf 106113677910173)) (lf 141300197744825) (lf 69825364451415) (lf 2089087))) (node (node (node (lf 1122437) (lf 3178785) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034123400) (lf 16644571256) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 129206509478091) (lf 131407277777123)) (node (node (lf 12013756563) (lf 3285391) (lf 12013756563) (lf 12013756563)) (lf 837768498751226002) (lf 186923151433796) (lf 15906726093)) (node (node (lf 1269787) (lf 12080021511) (lf 1269787) (lf 1269787)) (lf 68723570860085) (lf 999920078253867210) (lf 1859763)) (node (node (lf 11476967587) (lf 12886147096) (lf 11476967587) (lf 11476967587)) (lf 9445602263833815416992) (lf 140202699579599) (lf 1153061708849987774))) (node (node (node (lf 6198790635083801870468) (lf 3506485) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 4094042157) (lf 128657222615126) (lf 4094042157) (lf 4094042157)) (lf 7315628109) (lf 66527500755045)) (node (node (lf 117110136283283) (lf 3441021) (lf 117110136283283) (lf 117110136283283)) (lf 1396149973103861798) (lf 188022797295686) (lf 61030076833839)) (node (node (lf 6241361941) (lf 15301640199) (lf 6241361941) (lf 6241361941)) (lf 139101174472885) (lf 68725718556701) (lf 136905775456441)) (node (node (lf 55528894341157) (lf 125355600674856) (lf 55528894341157) (lf 55528894341157)) (lf 11953868503918561476612) (lf 123710025212065) (lf 17249067201))) (node (node (node (lf 385041) (lf 3211601) (lf 385041) (lf 385041)) (node (lf 1433647) (lf 139653010145376) (lf 1433647) (lf 1433647)) (lf 7449862223) (lf 136904835899561)) (node (node (lf 118207768879251) (lf 442373) (lf 118207768879251) (lf 118207768879251)) (lf 106115288703145) (lf 9076798002144061472918) (lf 140203773485263)) (node (node (lf 4228112407) (lf 12080021521) (lf 4228112407) (lf 4228112407)) (lf 106115691405471) (lf 139103053717661) (lf 1040443)) (node (node (lf 1368103) (lf 136351522422836) (lf 1368103) (lf 1368103)) (lf 12027736546106338197510) (lf 15369789635) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 3211535) (lf 1204359) (lf 1204359)) (node (lf 89464347826477860678565896) (lf 126456320278586) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 15638143173) (lf 1062977070778040484)) (node (node (lf 1450129) (lf 3375461) (lf 1450129) (lf 1450129)) (lf 11879702697) (lf 1843409) (lf 1062978719843958954)) (node (node (lf 119309428007063) (lf 16643981317) (lf 119309428007063) (lf 119309428007063)) (lf 103916399648923) (lf 136904298930329) (lf 17248886961)) (node (node (lf 106113677893785) (lf 15704342545) (lf 106113677893785) (lf 106113677893785)) (lf 106115557171377) (lf 140202833862875) (lf 141304358953199))) (node (node (node (lf 73735) (lf 3359011) (lf 73735) (lf 73735)) (node (lf 102816082665643) (lf 119860995244116) (lf 102816082665643) (lf 102816082665643)) (lf 120410416439491) (lf 131407143526567)) (node (node (lf 46730922074131) (lf 3375481) (lf 46730922074131) (lf 46730922074131)) (lf 1387141674337476628) (lf 121510599237843) (lf 139104127639757)) (node (node (lf 102814874558611) (lf 12482723847) (lf 102814874558611) (lf 102814874558611)) (lf 11658900734477227884572) (lf 999919527894007962) (lf 16712130791)) (node (node (lf 12013854883) (lf 126454038577176) (lf 12013854883) (lf 12013854883)) (lf 13624713411) (lf 9371954918371161194654) (lf 70927023841401))) (node (node (node (lf 9887797121271134814212) (lf 3473719) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7315365933) (lf 123159932829786) (lf 7315365933) (lf 7315365933)) (lf 15906480331) (lf 15638257893)) (node (node (lf 117110136348821) (lf 1105925) (lf 117110136348821) (lf 117110136348821)) (lf 1396149973036613654) (lf 1540282755446259734) (lf 16040943847)) (node (node (lf 14832345243) (lf 15704342535) (lf 14832345243) (lf 14832345243)) (lf 139100905971869) (lf 123709890977949) (lf 136904835801273)) (node (node (lf 99517413499043) (lf 138549740404776) (lf 99517413499043) (lf 99517413499043)) (lf 15369543875) (lf 141302345474265) (lf 141304224751809))) (node (node (node (lf 1433745) (lf 3424597) (lf 1433745) (lf 1433745)) (node (lf 7449600047) (lf 138553766936676) (lf 7449600047) (lf 7449600047)) (lf 16040730831) (lf 1908905)) (node (node (lf 963853893275631750) (lf 1572869) (lf 963853893275631750) (lf 963853893275631750)) (lf 136901614280873) (lf 136903762043093) (lf 9372022478413690945710)) (node (node (lf 12819112095) (lf 12482723857) (lf 12819112095) (lf 12819112095)) (lf 140200551866543) (lf 9298167940976811278492) (lf 2072701)) (node (node (lf 56628540153895) (lf 1572918) (lf 56628540153895) (lf 56628540153895)) (lf 14430101703) (lf 15504007331) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 3326223) (lf 1597587) (lf 1597587)) (node (lf 128105521160359) (lf 139650460008506) (lf 128105521160359) (lf 128105521160359)) (lf 1044953874766020804) (lf 1892455)) (node (node (lf 1234000593027235859) (lf 3539301) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 12953460909) (lf 14295916691) (lf 59930565189709)) (node (node (lf 119309428007061) (lf 17046683653) (lf 119309428007061) (lf 119309428007061)) (lf 105015911211163) (lf 12765570287955624935450) (lf 1071986469257216176)) (node (node (lf 7084274890716363292816) (lf 16912449553) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 141300197728433) (lf 123710025162911) (lf 141304358887615))) (node (node (node (lf 1122439) (lf 3375401) (lf 1122439) (lf 1122439)) (node (lf 129205167038635) (lf 128657088397396) (lf 129205167038635) (lf 129205167038635)) (lf 981897982156300482) (lf 135805189808295)) (node (node (lf 46732801155093) (lf 3473785) (lf 46732801155093) (lf 46732801155093)) (lf 103916265447573) (lf 121510599237781) (lf 15906676909)) (node (node (lf 120407194820755) (lf 14227767303) (lf 120407194820755) (lf 120407194820755)) (lf 139101174472891) (lf 68725718605909) (lf 16577781975)) (node (node (lf 8338730055520019054755) (lf 98967321215016) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14161600707) (lf 1843297) (lf 141304359002361))) (node (node (node (lf 1286277) (lf 3277117) (lf 1286277) (lf 1286277)) (node (lf 15906218155) (lf 136354072559706) (lf 15906218155) (lf 15906218155)) (lf 14832738501) (lf 1908967)) (node (node (lf 7822230220957885309060) (lf 1089553) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 66524279136309) (lf 135804250415303) (lf 17114718439)) (node (node (lf 12684861589) (lf 16912449543) (lf 12684861589) (lf 12684861589)) (lf 9298023808194401632412) (lf 139103053766861) (lf 1121531562716496056)) (node (node (lf 125905692598437) (lf 12886376500) (lf 125905692598437) (lf 125905692598437)) (lf 15369609413) (lf 9445746397716005191888) (lf 17249018081))) (node (node (node (lf 1695879) (lf 3359063) (lf 1695879) (lf 1695879)) (node (lf 16040468655) (lf 138553901154406) (lf 16040468655) (lf 16040468655)) (lf 14966972615) (lf 131407546245323)) (node (node (lf 18143619768341) (lf 14362001413) (lf 18143619768341) (lf 18143619768341)) (lf 136902151184537) (lf 123709622509721) (lf 16040960177)) (node (node (lf 14966579355) (lf 14227767313) (lf 14966579355) (lf 14966579355)) (lf 1144019871287689374) (lf 53332690034775) (lf 141304224653533)) (node (node (lf 127004935774371) (lf 15033172022) (lf 127004935774371) (lf 127004935774371)) (lf 127008023109831) (lf 1876069) (lf 3547567)))) (node (node (node (node (lf 73733) (lf 3408153) (lf 73733) (lf 73733)) (node (lf 6789194545579406164104) (lf 15033958496) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1044953874766020744) (lf 13208364209916567142438)) (node (node (lf 14161191059) (lf 3539303) (lf 14161191059) (lf 14161191059)) (lf 12148170915) (lf 14698569923) (lf 13429720636300764741676)) (node (node (lf 7969714099905612644488) (lf 10200743943) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855787295844155546) (lf 121510733373595) (lf 2023651)) (node (node (lf 8265006124671490523280) (lf 92369177608216) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 9445602264933595545776) (lf 140202699612375) (lf 140204310257855))) (node (node (node (lf 1122313) (lf 3162411) (lf 1122313) (lf 1122313)) (node (lf 129205167022243) (lf 119861129461846) (lf 129205167022243) (lf 129205167022243)) (lf 5436448837) (lf 9076843046387410583718)) (node (node (lf 99516071190675) (lf 3219847) (lf 99516071190675) (lf 99516071190675)) (lf 828761849185206420) (lf 990910679573217428) (lf 139104127590573)) (node (node (lf 981871590655615122) (lf 14630469639) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100906021037) (lf 68725987057749) (lf 1693423836756508728)) (node (node (lf 29140078338083) (lf 116559507521576) (lf 29140078338083) (lf 29140078338083)) (lf 8338874188302428700867) (lf 12987084341976450596896) (lf 17249067257))) (node (node (node (lf 1679517) (lf 3227973) (lf 1679517) (lf 1679517)) (node (lf 12684992677) (lf 126458870415456) (lf 12684992677) (lf 12684992677)) (lf 1695823) (lf 16712016101)) (node (node (lf 47832447000599) (lf 11274616837) (lf 47832447000599) (lf 47832447000599)) (lf 31339638497305) (lf 9076798002144061571270) (lf 17114718383)) (node (node (lf 1302559) (lf 10200743953) (lf 1302559) (lf 1302559)) (lf 34638576148527) (lf 123709890928797) (lf 1024091)) (node (node (lf 8412490009117514285188) (lf 123157382692916) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1630279) (lf 9445746397715736690848) (lf 9482770506747171569856))) (node (node (node (lf 927837191354318982) (lf 3490135) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12819226791) (lf 139653681234026) (lf 12819226791) (lf 12819226791)) (lf 1712209) (lf 130307900137643)) (node (node (lf 10330428900450345598984) (lf 15033171973) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 1116998273120764056) (lf 15101272277) (lf 17248936145)) (node (node (lf 8191210140627843104918) (lf 14630469649) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691421857) (lf 53332690001951) (lf 140754468700348)) (node (node (lf 1035923583082487942) (lf 16912449590) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 15637995717) (lf 1603338648727093284) (lf 3227913))))) (node (node (node (node (node (lf 1204357) (lf 3293453) (lf 1204357) (lf 1204357)) (node (lf 89464347826477860678582308) (lf 119859250413626) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 14564335813) (lf 128108474179749)) (node (node (lf 663569) (lf 3440993) (lf 663569) (lf 663569)) (lf 106114751783085) (lf 15101206733) (lf 1071986469458690250)) (node (node (lf 88520954929289) (lf 15436128358) (lf 88520954929289) (lf 88520954929289)) (lf 105016045559979) (lf 136903762026649) (lf 17248919761)) (node (node (lf 106113677910169) (lf 15302008932) (lf 106113677910169) (lf 106113677910169)) (lf 106115691323553) (lf 105785658228184424664121374) (lf 8523735135))) (node (node (node (lf 1220741) (lf 3211553) (lf 1220741) (lf 1220741)) (node (lf 8560118009301034107016) (lf 16913006716) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 120410282221763) (lf 128108608643271)) (node (node (lf 7748434236364146507923) (lf 3309935) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1482805) (lf 186923151433748) (lf 15906726061)) (node (node (lf 87421711769747) (lf 12080701492) (lf 87421711769747) (lf 87421711769747)) (lf 68723570810925) (lf 999920078253867162) (lf 1728691)) (node (node (lf 12013838499) (lf 116558433779736) (lf 12013838499) (lf 12013838499)) (lf 1597507) (lf 140202699579551) (lf 1153061708313116862))) (node (node (node (lf 237585) (lf 3522869) (lf 237585) (lf 237585)) (node (lf 7315267629) (lf 136353804124246) (lf 7315267629) (lf 7315267629)) (lf 14027432139) (lf 57731273498665)) (node (node (lf 99516339658901) (lf 3359103) (lf 99516339658901) (lf 99516339658901)) (lf 1396149973103861782) (lf 188022797295638) (lf 69826438291535)) (node (node (lf 10805813403) (lf 15301927012) (lf 10805813403) (lf 10805813403)) (lf 139101174472877) (lf 123709890978005) (lf 136905775325369)) (node (node (lf 95119098552483) (lf 126455112319016) (lf 95119098552483) (lf 95119098552483)) (lf 11953940561512599404548) (lf 123710025179297) (lf 141304358772929))) (node (node (node (lf 647185) (lf 3342673) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 126459138850916) (lf 7449485359) (lf 7449485359)) (lf 14027448523) (lf 15638241449)) (node (node (lf 118208171548823) (lf 1089590) (lf 118208171548823) (lf 118208171548823)) (lf 106115288703129) (lf 9076798001593970114710) (lf 140203773485231)) (node (node (lf 6375858207) (lf 12080783412) (lf 6375858207) (lf 6375858207)) (lf 140200686117051) (lf 9298167940976811344076) (lf 876635)) (node (node (lf 56627600613411) (lf 138550545711156) (lf 56627600613411) (lf 56627600613411)) (lf 13893165251) (lf 15369789603) (lf 3227907)))) (node (node (node (node (lf 1335431) (lf 3244303) (lf 1335431) (lf 1335431)) (node (lf 97318121824421) (lf 128655343566906) (lf 97318121824421) (lf 97318121824421)) (lf 15637979273) (lf 1044961022799544484)) (node (node (lf 1712273) (lf 3391845) (lf 1712273) (lf 1712273)) (lf 12953460911) (lf 14430150867) (lf 1071985919098699946)) (node (node (lf 101715631349909) (lf 16644087928) (lf 101715631349909) (lf 101715631349909)) (lf 103916399583387) (lf 16711884953) (lf 15638077617)) (node (node (lf 123705863938201) (lf 15704662122) (lf 123705863938201) (lf 123705863938201)) (lf 106115557171361) (lf 123710025195679) (lf 141304358953183))) (node (node (node (lf 188423) (lf 3391779) (lf 188423) (lf 188423)) (node (lf 129204361732267) (lf 123159530176596) (lf 129204361732267) (lf 129204361732267)) (lf 129206509461699) (lf 135805726941383)) (node (node (lf 46731190509587) (lf 3408249) (lf 46731190509587) (lf 46731190509587)) (lf 1387139475112755220) (lf 119311307530389) (lf 139104127639725)) (node (node (lf 120407060603027) (lf 12483354682) (lf 120407060603027) (lf 120407060603027)) (lf 106115557187765) (lf 1810525) (lf 16712130775)) (node (node (lf 15235080355) (lf 136349643374616) (lf 15235080355) (lf 15235080355)) (lf 14161584323) (lf 9371954918371161129118) (lf 70927023841377))) (node (node (node (lf 1286289) (lf 3506487) (lf 1286289) (lf 1286289)) (node (lf 11879686315) (lf 125358956118106) (lf 11879686315) (lf 11879686315)) (lf 14027432133) (lf 15638257893)) (node (node (lf 6641530511650192507012) (lf 1089543) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1515577) (lf 119311441748167) (lf 17114718443)) (node (node (lf 10805813397) (lf 15704580202) (lf 10805813397) (lf 10805813397)) (lf 7084401006900703232156) (lf 121510733455565) (lf 1153058410315186392)) (node (node (lf 125905692565667) (lf 139649252048936) (lf 125905692565667) (lf 125905692565667)) (lf 125907840311491) (lf 123709890961569) (lf 17249050849))) (node (node (node (lf 1695889) (lf 3473749) (lf 1695889) (lf 1695889)) (node (lf 11879702699) (lf 139653278580836) (lf 11879702699) (lf 11879702699)) (lf 13893198023) (lf 16712016041)) (node (node (lf 963857191877664902) (lf 1572997) (lf 963857191877664902) (lf 963857191877664902)) (lf 136901614280857) (lf 119311441764505) (lf 16040960233)) (node (node (lf 14966595743) (lf 12483436602) (lf 14966595743) (lf 14966595743)) (lf 140200551866527) (lf 9298154428528259072156) (lf 8389501021)) (node (node (lf 56628540137507) (lf 14227767350) (lf 56628540137507) (lf 56628540137507)) (lf 15503843527) (lf 15772442819) (lf 3449251)))) (node (node (node (node (lf 1597603) (lf 3490067) (lf 1597603) (lf 1597603)) (node (lf 101716705222821) (lf 14228652116) (lf 101716705222821) (lf 101716705222821)) (lf 972891882010476680) (lf 61029808136231)) (node (node (lf 10134659219) (lf 3359079) (lf 10134659219) (lf 10134659219)) (lf 12953460905) (lf 14698602707) (lf 59930565189677)) (node (node (lf 101715631349897) (lf 17046741118) (lf 101715631349897) (lf 101715631349897)) (lf 102816351084699) (lf 122610379350227) (lf 1153052362329948336)) (node (node (lf 8264866511433774596240) (lf 16912621692) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 141300197728417) (lf 140202833862863) (lf 141304358756543))) (node (node (node (lf 1237127) (lf 3408169) (lf 1237127) (lf 1237127)) (node (lf 102816082649251) (lf 136353669906516) (lf 102816082649251) (lf 102816082649251)) (lf 1053955576194228418) (lf 9076870068535266394310)) (node (node (lf 46732801187861) (lf 3506553) (lf 46732801187861) (lf 46732801187861)) (lf 103915996881045) (lf 121510330671253) (lf 16980484301)) (node (node (lf 120409073901723) (lf 14228185172) (lf 120409073901723) (lf 120409073901723)) (lf 103916399665325) (lf 51133398294557) (lf 1144050661371723990)) (node (node (lf 1351717) (lf 11274731560) (lf 1351717) (lf 1351717)) (lf 15235342531) (lf 12987084341976450695248) (lf 17249067261))) (node (node (node (lf 1417349) (lf 3277119) (lf 1417349) (lf 1417349)) (node (lf 11879686309) (lf 138553095848026) (lf 11879686309) (lf 11879686309)) (lf 15906480325) (lf 15638257833)) (node (node (lf 1237015) (lf 1187973) (lf 1237015) (lf 1237015)) (lf 31339772715033) (lf 135804250415255) (lf 16040911055)) (node (node (lf 14832345237) (lf 16912539772) (lf 14832345237) (lf 14832345237)) (lf 9298010295745849426076) (lf 139103053766813) (lf 1153058409375531192)) (node (node (lf 125906229469349) (lf 116560312827956) (lf 125906229469349) (lf 125906229469349)) (lf 15369674949) (lf 8302034753247350751392) (lf 17249018049))) (node (node (node (lf 1433759) (lf 3408215) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 139653412798566) (lf 11745452199) (lf 11745452199)) (lf 16040714439) (lf 131407546245291)) (node (node (lf 13745439023113) (lf 14362386518) (lf 13745439023113) (lf 13745439023113)) (lf 136901614182553) (lf 16711885015) (lf 17248936169)) (node (node (lf 12819095703) (lf 14228267092) (lf 12819095703) (lf 12819095703)) (lf 9371810785588751483038) (lf 69825498701915) (lf 139104127525053)) (node (node (lf 127005338443943) (lf 15301640246) (lf 127005338443943) (lf 127005338443943)) (lf 8486466157489704943750) (lf 57731139018789) (lf 3383707)))) (node (node (node (node (lf 172037) (lf 3424537) (lf 172037) (lf 172037)) (node (lf 8560118009301034123428) (lf 15302393956) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1044953874766004360) (lf 1612345848116068390)) (node (node (lf 10403111059) (lf 3309933) (lf 10403111059) (lf 10403111059)) (lf 12148170899) (lf 14698569875) (lf 13429788191944845393964)) (node (node (lf 7969822186296669536392) (lf 10201653272) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 846779546229620890) (lf 122610245066955) (lf 2023635)) (node (node (lf 1335331) (lf 98966247473176) (lf 1335331) (lf 1335331)) (lf 9445602264933595545760) (lf 122610245099679) (lf 140203773386943))) (node (node (node (lf 9739988966106397196292) (lf 3375413) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 837765199746654370) (lf 123159664394326) (lf 837765199746654370) (lf 837765199746654370)) (lf 6241787981) (lf 9076870068535266164902)) (node (node (lf 117108257235091) (lf 3375485) (lf 117108257235091) (lf 117108257235091)) (lf 846776247694688404) (lf 972894631594852500) (lf 9298226494919463764140)) (node (node (lf 1286173) (lf 14630838362) (lf 1286173) (lf 1286173)) (lf 139100906021021) (lf 53332555767837) (lf 206716776947768)) (node (node (lf 55528894275619) (lf 117659019165736) (lf 55528894275619) (lf 55528894275619)) (lf 1613893) (lf 12987084341976316379168) (lf 141304358969569))) (node (node (node (lf 1679533) (lf 3342661) (lf 1679533) (lf 1679533)) (node (lf 15906218149) (lf 128657893703776) (lf 15906218149) (lf 15906218149)) (lf 5436465223) (lf 1908965)) (node (node (lf 47832446984211) (lf 11275378728) (lf 47832446984211) (lf 47832446984211)) (lf 66524279119913) (lf 8191327264458147414166) (lf 140203773485287)) (node (node (lf 2214846487) (lf 10201735192) (lf 2214846487) (lf 2214846487)) (lf 69823216705591) (lf 139103322218701) (lf 1024059)) (node (node (lf 8412526037914533249156) (lf 125356405981236) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 56630687883331) (lf 9445746396616225063072) (lf 3162371))) (node (node (node (lf 1187857) (lf 3539287) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 138555109113976) (lf 16040452263) (lf 16040452263)) (lf 1513254010252525584) (lf 131407411962059)) (node (node (lf 10330428900450345582600) (lf 15033475168) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 1116994424494424216) (lf 136904298930389) (lf 16040730801)) (node (node (lf 1318945) (lf 14630920282) (lf 1318945) (lf 1318945)) (lf 141300197744829) (lf 69825498701903) (lf 1153060608667254972)) (node (node (lf 1035923583015338118) (lf 17046683702) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14564335815) (lf 1603340847750348836) (lf 3178765))))) (node (node (node (node (node (lf 1335429) (lf 3326221) (lf 1335429) (lf 1335429)) (node (lf 89464347826474012186542088) (lf 123157785346106) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 15638077637) (lf 130307497435301)) (node (node (lf 1187977) (lf 3490145) (lf 1187977) (lf 1187977)) (lf 11879702701) (lf 1712333) (lf 1071986469458690218)) (node (node (lf 119307817394327) (lf 15704342533) (lf 119307817394327) (lf 119307817394327)) (lf 105016045559963) (lf 16711950553) (lf 15906513073)) (node (node (lf 123705863954585) (lf 15435874321) (lf 123705863954585) (lf 123705863954585)) (lf 141300197744817) (lf 123710025195735) (lf 8523604031))) (node (node (node (lf 1351813) (lf 3244321) (lf 1351813) (lf 1351813)) (node (lf 1400875) (lf 17047224446) (lf 1400875) (lf 1400875)) (lf 129206375243971) (lf 131407277777063)) (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (lf 33538661720085) (lf 186922681532436) (lf 139104127639781)) (node (node (lf 102815008792731) (lf 442375) (lf 102815008792731) (lf 102815008792731)) (lf 68723570810909) (lf 999920078253801626) (lf 135255098540210)) (node (node (lf 15235063971) (lf 119856968712216) (lf 15235063971) (lf 15235063971)) (lf 4765294659) (lf 9371954918371161194702) (lf 1148553160883421374))) (node (node (node (lf 368657) (lf 3359031) (lf 368657) (lf 368657)) (node (lf 4094009381) (lf 138552827412566) (lf 4094009381) (lf 4094009381)) (lf 13758980293) (lf 66527500754985)) (node (node (lf 117108525703317) (lf 3383707) (lf 117108525703317) (lf 117108525703317)) (lf 1396146674501730326) (lf 188022327394326) (lf 69826438291503)) (node (node (lf 10537361557) (lf 15435874311) (lf 10537361557) (lf 10537361557)) (lf 139101174472861) (lf 123709890977997) (lf 141303956185305)) (node (node (lf 99517145063587) (lf 128654135607336) (lf 99517145063587) (lf 99517145063587)) (lf 13758931139) (lf 123710025113761) (lf 17249050873))) (node (node (node (lf 9961593105864873607174) (lf 3375445) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4228243495) (lf 128658162139236) (lf 4228243495) (lf 4228243495)) (lf 14027448519) (lf 2040041)) (node (node (lf 118208171532435) (lf 12482723845) (lf 118208171532435) (lf 118208171532435)) (lf 136902151184565) (lf 123709622509781) (lf 140203773452495)) (node (node (lf 10805829787) (lf 442385) (lf 10805829787) (lf 10805829787)) (lf 140200686117039) (lf 8265136760400524181660) (lf 876603)) (node (node (lf 30239724216359) (lf 139650057355316) (lf 30239724216359) (lf 30239724216359)) (lf 14430036163) (lf 15772475619) (lf 3326211)))) (node (node (node (node (lf 1597575) (lf 3260687) (lf 1597575) (lf 1597575)) (node (lf 101716168335525) (lf 136351925076026) (lf 101716168335525) (lf 101716168335525)) (lf 15638143185) (lf 1062975421309026468)) (node (node (lf 1204243) (lf 3457381) (lf 1204243) (lf 1204243)) (lf 106114751766697) (lf 14698586323) (lf 1941613)) (node (node (lf 101715094446217) (lf 16912449541) (lf 101715094446217) (lf 101715094446217)) (lf 105015911276715) (lf 9150593986187843240088) (lf 1153052362330144976)) (node (node (lf 123708011454621) (lf 16643981329) (lf 123708011454621) (lf 123708011454621)) (lf 141300197728441) (lf 123710025162959) (lf 141304358953151))) (node (node (node (lf 319495) (lf 3457315) (lf 319495) (lf 319495)) (node (lf 102815948431523) (lf 125358553464916) (lf 102815948431523) (lf 102815948431523)) (lf 129207314800843) (lf 135805726941351)) (node (node (lf 46732801122323) (lf 3424633) (lf 46732801122323) (lf 46732801122323)) (lf 11363464596172608667668) (lf 117112149942421) (lf 16980484325)) (node (node (lf 120409073885339) (lf 1572871) (lf 120409073885339) (lf 120409073885339)) (lf 106115557187757) (lf 53332555817045) (lf 17114783975)) (node (node (lf 12013887651) (lf 138548666662936) (lf 12013887651) (lf 12013887651)) (lf 15235326147) (lf 9371954918370892693662) (lf 70927023808609))) (node (node (node (lf 1417361) (lf 3522871) (lf 1417361) (lf 1417361)) (node (lf 11611234469) (lf 126458467762266) (lf 11611234469) (lf 11611234469)) (lf 14832771277) (lf 128108608659625)) (node (node (lf 7822122132367603810436) (lf 1106053) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 31339772813353) (lf 122610110881991) (lf 16040943823)) (node (node (lf 12684894365) (lf 16643981319) (lf 12684894365) (lf 12684894365)) (lf 9298023808194401697964) (lf 139103053766869) (lf 1153058410315186360)) (node (node (lf 125906229436579) (lf 12080037940) (lf 125906229436579) (lf 125906229436579)) (lf 125908377182403) (lf 141302345474257) (lf 17249050817))) (node (node (node (lf 1302663) (lf 3490133) (lf 1302663) (lf 1302663)) (node (lf 11879702695) (lf 128658296356966) (lf 11879702695) (lf 11879702695)) (lf 14966972619) (lf 1925227)) (node (node (lf 963857191810515078) (lf 14227767301) (lf 963857191810515078) (lf 963857191810515078)) (lf 106115288604825) (lf 15101272279) (lf 17248936173)) (node (node (lf 10671579287) (lf 1572881) (lf 10671579287) (lf 10671579287)) (lf 864796144299262110) (lf 9298167940976408625308) (lf 8389500989)) (node (node (lf 56628540203047) (lf 14362001462) (lf 56628540203047) (lf 56628540203047)) (lf 15503909063) (lf 15772442787) (lf 3482023)))) (node (node (node (node (lf 873787397950718084) (lf 3195157) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128104984289445) (lf 14362869846) (lf 128104984289445) (lf 128104984289445)) (lf 1044949476048404616) (lf 1612349146718330950)) (node (node (lf 10403094675) (lf 3408231) (lf 10403094675) (lf 10403094675)) (lf 7084346957107568115856) (lf 14430134467) (lf 68726792429645)) (node (node (lf 119309428072601) (lf 1187847) (lf 119309428072601) (lf 119309428072601)) (lf 855787295844221098) (lf 122610379350219) (lf 1153052362061512880)) (node (node (lf 8265006124671624773776) (lf 17046683665) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 141300197630113) (lf 140202833862815) (lf 140204310388959))) (node (node (node (lf 1368199) (lf 3457321) (lf 1368199) (lf 1368199)) (node (lf 129204361715875) (lf 138552693194836) (lf 129204361715875) (lf 129204361715875)) (lf 1053962173398221003) (lf 9076870068535266394278)) (node (node (lf 83417800140907063963435012) (lf 3539321) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 846777897163571364) (lf 990910679573217476) (lf 16980484269)) (node (node (lf 120409073868947) (lf 14362001415) (lf 120409073868947) (lf 120409073868947)) (lf 103916399665309) (lf 68725718605853) (lf 2039929)) (node (node (lf 29139809902627) (lf 102265856147496) (lf 29139809902627) (lf 29139809902627)) (lf 14161633475) (lf 12986944728738600452128) (lf 141304359002337))) (node (node (node (lf 1679493) (lf 3350935) (lf 1679493) (lf 1679493)) (node (lf 12685025453) (lf 139652607492186) (lf 12685025453) (lf 12685025453)) (lf 15906611405) (lf 16712016103)) (node (node (lf 47830433718291) (lf 10200743941) (lf 47830433718291) (lf 47830433718291)) (lf 66524279136297) (lf 118211661586583) (lf 16040911023)) (node (node (lf 14832607389) (lf 17046683655) (lf 14832607389) (lf 14832607389)) (lf 9298023808193998979228) (lf 123709890928845) (lf 1040509)) (node (node (lf 125906229502117) (lf 117659824472116) (lf 125906229502117) (lf 125906229502117)) (lf 125908377247941) (lf 9445746397716005191840) (lf 141303956119745))) (node (node (node (lf 1695903) (lf 3424599) (lf 1695903) (lf 1695903)) (node (lf 12819226795) (lf 136355146301546) (lf 12819226795) (lf 12819226795)) (lf 16040845519) (lf 130307900334283)) (node (node (lf 10330428900450345598996) (lf 14630469637) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 864792845361676440) (lf 14564384921) (lf 16040927441)) (node (node (lf 14966579351) (lf 14362001425) (lf 14966579351) (lf 14966579351)) (lf 1144019871287591070) (lf 53332690001999) (lf 140754468831452)) (node (node (lf 127005338427555) (lf 15704342582) (lf 127005338427555) (lf 127005338427555)) (lf 14027382981) (lf 1603340847951945796) (lf 3178761)))) (node (node (node (node (lf 303109) (lf 3490073) (lf 303109) (lf 303109)) (node (lf 8560081976655523119240) (lf 15436611686) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1663051) (lf 13208364209916567142438)) (node (node (lf 12013723795) (lf 3342701) (lf 12013723795) (lf 12013723795)) (lf 12550824099) (lf 8043744303020015894674) (lf 15906726117)) (node (node (lf 7969822190145161576584) (lf 11274616839) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855786745484361882) (lf 122610245066907) (lf 2023603)) (node (node (lf 1306066984232058915) (lf 10200989720) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 9445602264933595480224) (lf 140202699612367) (lf 1153061708850118878))) (node (node (node (lf 9740061023700435124228) (lf 3391797) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1053937981860438178) (lf 125358687682646) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 6241755205) (lf 9076870067985174806694)) (node (node (lf 99516339626131) (lf 3391869) (lf 99516339626131) (lf 99516339626131)) (lf 846777897163456660) (lf 990909030104334484) (lf 1957999)) (node (node (lf 2214830101) (lf 15033171975) (lf 2214830101) (lf 2214830101)) (lf 106115557138605) (lf 68725987057693) (lf 206716307046456)) (node (node (lf 55528357437477) (lf 119858042454056) (lf 55528357437477) (lf 55528357437477)) (lf 55531042021443) (lf 123710025212121) (lf 141304358969537))) (node (node (node (lf 918828892453732484) (lf 3227975) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15906349229) (lf 136354475212896) (lf 15906349229) (lf 15906349229)) (lf 6375989319) (lf 15638241449)) (node (node (lf 47832447049751) (lf 12080021509) (lf 47832447049751) (lf 47832447049751)) (lf 66524279119897) (lf 9076798002144061571222) (lf 131407411994831)) (node (node (lf 4228128799) (lf 11274616849) (lf 4228128799) (lf 4228128799)) (lf 11732696719070832476190) (lf 139103322218653) (lf 1040491)) (node (node (lf 8412526040113556504708) (lf 126455917625396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 56630687948871) (lf 15504023779) (lf 3187075))) (node (node (node (lf 139273) (lf 3359067) (lf 139273) (lf 139273)) (node (lf 16040583343) (lf 139654620758136) (lf 16040583343) (lf 16040583343)) (lf 14027448525) (lf 131407411962027)) (node (node (lf 88520954929301) (lf 15301640197) (lf 88520954929301) (lf 88520954929301)) (lf 1116998273120665752) (lf 123709622493337) (lf 17248919785)) (node (node (lf 10625473221738958618640) (lf 15033171985) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 106115691389105) (lf 69825498701855) (lf 139104060407996)) (node (node (lf 1384489) (lf 12886425658) (lf 1384489) (lf 1384489)) (lf 15638077639) (lf 130307766132963) (lf 3195149))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x149c183877a8f171e3c33c8a5d0ebe298c3ac8a610eca292c4c088fd15f62a6419e805f16061c743c58523160f112c3bb4b058e4a0c2c2924b038cf229743af8a630eb22be45304afb8cf229743ac8a6106762a663c7867914ba1d6454c8a608f1f19e452e875f14c61d645308765149626044a088fd0aa6155402f833b0f1e1c7c57d8aff16062bf43d14b0395aa1464580c22b06352bfe1b6836b00f52bf633c8a5d0eb229843af87b514c52bee3c782a1128223f414f80170e4a1c7c33c8a5d0eca292c3ac8a610ebe298c2cf842b0a560c4457cc7b50f451e3e33c8a5d0eb229843b28a4b0aa6260447e855500be0cec3af8a630f1e0c5c1298abc95ef128c1ed83bd07751e3e33c8a5d0eb229843b28a4b0aa6260447e855500be0cec3af8a6312820db41b5807b15aa2bdc3c786b70ef12bde3ac8a610ebe298c57ac7b515e71b643cf4af1911a2bbe46088ac95db037c06e8ab495cf0b0c30c884b15c7229c44c4ab583da07bc548ca9100052ace0da860e8cf319e45738a62955b1cc41b685a50f4d19e65718a610cf22ab411c823b046626044a088fd0ec22ad45258431085e10a4559801700f6017c09b82a10aaa2b92573cae314c22ab433c867b0466260447e8ae7067a017c2248ab895cf2b8c5308aad0cf219ec57387b50ef92bae05382ac95cf2b8c5308aad0cf21a0433d8239046626044a088fd0892017c0a58ae715d60db403d846f0f6a1e7a575caad0cf219ec5718a610466260447e844900be052c573868115d31ed43d04ae38cf22ab411c823b046626044a088fd0eae1d6c5318a4b086210bc2148ab3002e01ec02f8ae3026e0a841b6815706312b9e38f87790f1e0c62572c31902f21492571c679155a08e411d8981128223f43ab875b14c6292c2188ad5002e2b6e09b8524957f0d8c18c4679955a08ec4a088fd0cf21c845598a4b0eb6298455f8ada95c31fbc4474adf81b60b1256ec1eb05852b2e26284a515832b2c4394abf91fa2504556823b0cf22acc55f4679955a08e41198981128223f433c8ac114c61d5c3b08a61149604d409b812f00f62a9c355805f0d0a154c23b8522958319e45568239046626044a088fd158229843ad8a4b026a04dc0978ad515622a9c02f8523159f115c3424ac195822b1c33c8aad130223f40a583130d562b3a33cc6790a56292c3ad8a610d422b0433c852b14961d84531875b157a298255fca4b0ec21b34531467995822ab411c823b04662afc52587610eb6298c530867915b22b6e350868495b319d43c887788cf31c8c33c87790f2a0c6256bc31915a71c7c3d04abf9302250447e852915aa298c3ab8a61157e155402f4ac1955a08e411d8981128223f41868ac114c62b4c530875b14962acc2958ad58b42167c03d4ad39582298c5568305130223f45648ace95a31cbc2f38726959f1ed436687a1159b1c6c3424acb8fea219a551c00303862a8a560caad061a08ec1198981128223f43ab876114c2292c19e805f157f154c2948ab3893a126c00b4aad930223f45568ab30e421c8c18e8abf1582298c3ab876114c2292c19e833b0a522b0e2a9805e95832afc5568ab30e460c7418f87211302250447e836d06d62ac403d8689159229843ad8a4b0b3e14aa55fcaad15661c8c18e831f1302250447e8ab514c60db41b5807b084610bc55f4ab3955a26044a088fd1566298c5658ab10d1a2b0418e831b053e0a845618016958325044c08ab314c62b2c558868d0d0e2ab447e8ac9158229843ad8a4b085e01ec1b58ab7063d2b2e5598a63155a26044a088fd06da0c6c18f8725053e0a8400b8ac10d162b24530875b149616842954ac9867a1aaa560c98111fa10c42138abf94961d6c530833d0676017a559caad1302250447e87570ec229845258ab308622ad418e8ab7853e0a8400b4ab58eae298419e8ab695671a2c355833d0aaa0c743928528955b26044a088fd156605245568135026e2a9c55d8ab114c61d5c55b8a610d562ad255dc6870d1a097c225805e955b2acc0a4898111fa292c55d875b15592ace4c088fd156604dc0958a4b0ec21d6c5318a610d562af63da8778956726044a088fd154e2af409a812f1566005c14f8317157e1a1c34686ab085e298403d875715812af655e813b0296292c3ad8a61158f1a843bf4abd94961d6c530876114c623f44a08aa71302049c3558abc956726044a088fd026a04bc55484310d561a34530875715652b1613d81b2958726044a08431085a292c03d876115830dac5314abf82e226044a088fd04fe01ec371847114c62ad43ab876114c2292c09786aa9577292c3ad8a61156a260447e81490676017c2248aba957b1b343434abb94961d6c530876114c62ae63da8776956f260447e87570ec22984525833b0852017a55ac981128223f434586890bda17bc00b81370262292c3b08ab394c62ac637286e300f5202e4058aaf80961f8c3ff4aad8d562982555c7dd00052aa62f684310d152a9e2f685ef002d2a960018aa380961f7445c87fc95430b0c54fc8ab153b231c4234a9b8d6e017a54cc75f14c62a5e3da877a8d571ab4355805e952b10bc2cf852295270a6419683189523019c3f088bb10152a3e4058066951b0ebc1d586849517125c24c8016951307cc31d4a87819212f2542c9eb05a6274a541c025012e051c09c806900bd) (ReplayFast.packedGroup 6 0x3a25b3c34716cd309e228844d0c11309636b8c2383ee18da610c55d0d721dda60fcb0708652e6e1f98b9a983b115c02f855f0d79306e22983d898331b5c38b4c17809e014404686bd0e31304660686b90d76304260ac5df0c19304e60686b70d6a3046561805f181f0d1c3bd4c0d8eee1de41a28ac29817137c1fe84e4981305a40ba839e958715545614c0788e2119438b4c058db2120438b4c0385de064408f4c018a12176a5ffc34305712ff61f6863497f7122c2ee4aef95de1cfa5fcc6530c6d21160c88b748fe721143f9873a9537054422b8a9a97ef0a541cd4bf5879618325f9caf10e712f36245841a978f09f41114bb38e3209cc3874bb18cd608925d5c1c7173f07c41104b9b8daa18d25bdcb5b11592dae12d805e96a30bb43a84b478fea2ac643984c292171b343c748fb918e222a43bc8b110ed23ce286875491d72b0426148e7918e21ca471cb0f11151df65a3877c91bf203c451885491b7075432f860a91971adc1a4877890671784393477d9066242c3be82d911c51df647980d51066242c475877d1196238a3bec021003a1ccc398890312262d443b187570ec21d7c3be88ff11ce243c47b89070e7a1a9c19988ad0efe1fac2a78869173d232e47988eb11961cf43d4877d12262ac45b5477d8f521d8c3ab87610ebe1ebc473890f11ee241c47d83330d4215243be48cb91e623ac010801f003a22b43f5883f10d20ab425388df11de1234465891317562dec5a888db11fe0b8c0ea8b8111ce1d745cd890e9197232c00c87630ec21d7c47388f7120e0a643938aa7018604dc0524bab91e62cfc4814b9785c62dd23f9c7f3116d2e3e010801d172d2e0614c832d056d2dee0f58b7a91070b8c5c74813892a13a426f47e99106019c3f4881290672d1c4194b398e461a1a41ac495178d20ce479883317020b34396874f0cd2236c16a88e2906723cc5c0883309d623bc4758ba710d221bc3f587f11086238c3968b39106a007c00d864117622eaa419cb8111e61cb400f801d11d62f2c46f88e310660b04156883f0fd620d45e6483391c62ecc4194bf1826e0c7a5f7c6b100bd2fb61a1877a90731fcc41c4beb8d3e1c4a5f4c6690ea52f9e010801f0bf52f963578be387aa18225f0c6b50e312f7e358871897bb1ad454d4bdb978220d2373c6e70f3d2f661f7863497af1ea439e4bd58faa2f0a5e9c27b00f52f463f68884979f16443d14b6b91a2232c5b5485190a20caa5e6c72d0e9a007c00d864117552f2e17387509793230441f4b9b86862e6a59cc01f003a2ce25e3c58709bd2ece3968bb2978b1cb45e1c6690e9d2f06460888c9067007c00d872d0ea21d34178864111b6081c1618a9d10652efe45a8bbd9112207a5ddc6670e992ee63608620976f0f4425b4bb58fda22ba5d9c74d17631944481866d03d6236a5d7c17906ed2eb62d1807a96d71e843d185a50b462daa5d5c2070cd2236a5d4c33906312e9e010801d094d2e962ca8af497472b8c30c4ba18cb61d325cfc4a711dd20de3f78836973b1664217852a95632344465873106ca0d9c1b488e700f61d743b385a3121e241c3dc8ab10f3d2e6e46880190f721dec3bc85610ac62e6635d805e972f14ec2544b9585e21d3a5c9c6d30f412e462b08776971f0a541cc4b8d852a0e825c5c8ad117f230445f4b898fae1d325c3c6510e992e16173874e970713d43a64b818faa23aa5bfca9d10792df61b28a9296f7191c00f801b16f32c9c1034b49969220da5a8c64316a12dde19c877896eb0a541d14b73886214aa5b8c7f310892dbe1788b4a96db1b4c3cf4b6b8db601ea5b4c6af0e312d9e1a2805e96cb22b4460883f05592d8e3f8886e96c3223c453886c96bf21bc5aec88910852d6e460886896b32b844204b5785c6075410e4b558c2e2d4e58788aa96a3008400f85fb169f2bc439f4b4d8b3613925a5c29504452d2645388b296732ce43a74b4781b6238a5a2c65b0e9d2d0e357877896831ee43bb4b3f87de2ca2593cb27106d2cf61ea841c96771ea41d14b3985ce0ab446f4b378d4e1de259ac7c70e992cce280874c88c70f7c26184630c2d2cc617387d50e9d2cbe1f7863a965b2034595c8a910bd16062c083df09852ca624684e909c12c9e3f788b30e7d2c963fa88ab0e7d2c8e369871696431cfc58fcaef107d2c761a183a296371f4c3a64b198e660fbc32b84f50c761c842704b1786460aa258ac7ab0e752c4e16781eb055a1874588c83d161f231c44a4b0d88a6017a585c33f00bd2c1e2248b069613183430584550d66017a3c9c4750f252c0e11d868c95fb1b2c3464afb90d2223425385fb014e06d415e4a978e561c9a3c9c27f00f51e3e39487bb0f3d1e2e2f580168cf319e452e87590ebe2984531878f152e1e4c3c5878f0cf229743af8a630eb229843b28a4b1302250447e833d0676017c57d85250a4e1c742108aff0f4d2bee33c8a5d0eb229843c9878b0ebe298c1838a998f6a1e923c9c67914ba1d945258793025e26043c7875914c223f454c833b00be2bf435a877695ab08d418f47938cf229743ac8a610ebe298c47e89810eca292c3c7878b12822b541b587b515ae1e843bb833d06761c7402f844b0a511e2e33c8a5d0ebe298c3c5894113021d9452586db15a91e2e3c7867914ba1d7c531875914c21d94525898112821e2c3c98aff08e2)) (q (ReplayFast.packedGroup 6 0x22c0448051009e1d1c1d183430d7a194406b4c8d81b6257206bc5f513221d1c4b080d70fd6225c046808b13121c5435f8c898c322bee0f589689093022c0438669044917d606b87eb115a225c42485f512e11ff632187388beb06d42fa87fd12c2022c044808715f60b3439f873d12d2190432187a9043e26240f18c630586266462ec35906ba2cee1cf833312d92bee0458089010e0894320873f0e721ea41d1834318b225923ffc6c10c311ff60458089038219244b283430e7e1ce41668b3a8beb06d42f98051009e1af404580870bea25843fe864118ba08943d482cd0e791ff6046808b010e1cfc39c82cd0f52086c11281e30caa1c544c487498d7e18622fac6490e7e080616b896881af26342fa89610382259406b89710686326206bc5f512c2035c0e08965040232844ae42018bea25840e08965036a26341008c87057908063a489910e9617d44b0864901ae0b3439f88b50fe2207c45587f5108e029c100853581b625a2100c2cd01f20804163896881af035c3a489910e9613042fa89610c9207044b281b50a6a2574170873f115622d43fa87f1108e207c3fe82bf014e25a406d82c7040203e23fec5f512c207044b287e398d20602349c7cd0eed14d6044808700d2246406482bb02320a7407741819932263206bc74913221d2c2fa89610c9207044b281b9037e223443481b5131a321c644898101ae0adc284895d05c2060206bc98d10d217d44b081bf037207044b287490e9622344c8864912ea1a4c6448c87036a245c468807d00da014402688d5059a035c4ca8c8d12ba1ffc29687e3057a2bec06783bf0026023c04d8097000610d43ee87df0ffa012c29a852912f91ffe34984a3094a0efc05547e3931a21a444685f512c206fc0dc81c112ca1d244c886490e963224166818181ae31a44ca40d78e7e22d43f8881f11561fd4439898112ea1a4c48b88d100fa1a442fb83bf0a12257405584a50a86012c3fe87ff0fbe1f8c3ee88250006035c26280f702c20602644c975190e13040da85b30a1e322425280a719420aea644cc870a7626546468c89056d32360898c8c8e9717d44b081c112ca25e43a58c9f19430b944b84c9f931a326444685f512c207040df81b90e9225e43a58ca512ea2644324896510d2263402688d5193e029c15980cf011e3284277898099531f343c04ca18d26245c468807d19420efc00187dd0fbe1ff40258ca78a7a1292650c5f709461a3c296877e993f1d242fa8961038225e43a58ca512ea259443484ef1302327c65083bd194d327e0e08965036a1c9464f4ca7894614b4653834305fd32863a485f512c207044bc874b194a25946508c69194f1dec3e782fe994317d44b081c112ca1d244c886490e96317c2d981b500da01a448c8051009a159c6508517086a0ec463482bd0e3e30a42724ca589d225e2651c68f0f9e1e02650c96111561fd444a8c9d193f31a415e4c9d92322354391829b053a005c4b483bb07b60fc44c48c9b83d618723a5c98d0e9632663ac89948e971d2c27b895c8e9717d44b081c112ca06d43a58c69057e12cc63b877a8e9703c40e08965036a31a43a54c8f85360a7400b46938d260f042fb474b809a235415b82bf053a033a3a4c5f512c207044b28869036a323c3a4874a992f13d44bc474b931a1d2c64ac50112e9324e32887c70e9d324607d8c17908e231c40c474b990e129c05382ba8e931d243a58501182e25d261dc08d011630ea60bc98d0be6022c2538c87014e0af43b3896d0672305a647c5f512c207044b281b9037e21a40da898d122e234403e804d11aa1404283850d12ea26044ae83c1077e02ac252853b0a7a265402587fd0fbe1f74001808f019e321c646cc89057902ae48b88d100fa02ac0588aa499170b9c4b84c8986723212643c299190b1d9c4b64c8385e225c22fac5f5131226342f98655190331d463fc75f133131f6046808b0d1e1a4438c87cf132931ee16682c68fc322ec3f04c79811a021c32c83ef082d202e405806698ef1f3c4b84c75811a022c028804f0da6318c35e87128c37036c16345f590d206d44c685f50c361ea463a874913221ce445587f5112a31c44cc86c10116021c30c81e30cd6087a63ac7a90116021c10d822503c61d1c4c8873911561fd444a86190d8231ce4cc8c718f8625c2637c2eb0449186e434808d011617d430d868f18db19ac38c4c6b92ca31a61a189708beb06d404580870c82190c2fa822513220bac280850d12ca25d44ae8c678166129a30dc88d036a17dc1de8613011a022c043806d00d624643358717043e105c11286bf03c60f6c166861b112a1fd4455873f132213d40fe801507e9319610f86bf03c61862631c08d01161ed45914c618ffa012a62fc2cd0e7d3176046808b0c821c6262dc7cf073d31262b8857518913166169896898af0b7c39e4c5586ca0e7a629c50d18a32574627c0b3094931365f985f6989722b439c4c498a4625f2623c7d912e131161ed83bd082d2aae3ef8aaa98871cfc620c2d912d130fe1d18970987b30dc45a4c3b8d1e1c6261cc08b182d30de5b184a4986b0b3446187ed115e1cf2619c0b3055530c65b084a2973b12545ce4c2f96b217e21a8c3ab088e0f621a7c35100b20d3a616c48f0a492e463e78c2b16ce1ad45c84c2b8ef61de42b18bdc97bf12245ef4c29813e) (q (ReplayFast.packedGroup 6 0x1440268cc312ba32b466b858b188215b439f8cd319b31904046808b01120d0c1cf879d0e2d335e0368069133216c42a489950f5631a266ac5c112ea25e46458991159615c4296806d00d2014402685af0ade25c4661895d1882331c656ccad1155331e046808b01121cfc32087170e321e743ba839e998702340448087023e046c16680a7094a219c43487f50fd621cc45684c30e7e0f6c320841a8b8301b40348051009a17042d7856f0f7225c25e8cbd1115d322e036806900a2013464585c10b5e1ecc2b74c8b92ea021c56580891916047c4ae875112f215c4296808b011201ac034871f0e5225a466088730fea219c25280b3198e25944b883a1065a0de2645c97912ea15c42968c8b1986257261bc2ad186e210a475c8eb0949322e6458cd3987e2592668c61d077a332e1ed84149977322c4b24c3f816612946568866959703544ba89790ae214b40468089010e30fc4b28ccb132213145658873014e02cc3fa895d10ce22ac09084a3059a0ef465d4ccf85de25c2665c9750a5a15c461f896501aa25e4665895d01662b2a665c089010e01a448c80ef012a0484661c2f312e130fe044808700d2246461f8cc3132203b41768120998703544bc808d0112021c0348919098a21cc3fa88671156128c1de80ed02420b3465dc73f1973190420e4c3f81aa25e40538aca813725e403680691232014402685150ada16c42b38cb90f6e16fc65d8cc301351fc647388aa813702340448087123223543f8895d0236026c00b83b3075a10523f8cc3f0116022466582cd0ae20d6429a887b0fe22134666cadf12d1332e1cf8970987f022c0448c3e998f029c05982b912c932ee28a8051009a159c2df856d12fa25d44bc85710a5a32ec663895c99930e844b84cc78a6a21cc3fa8867198e313c4b24cc7867233163b4896c9983036c2624cbb92ea02240438069123232ec6608cc4997725e4044808700d2246465d8cc58236330e05080ee9977022404380a7094a0acc433811f0fea035465d4cc1809a235404d80d0997f219c06d8cbd8fea32ee43984c4988b31141554cb9802a004428a8051009a159c2c8849e990f023404586cd0d421c5263fc98d01ae199c63f85f911161fd444a8cb50e5217f42f9808d0116021c02888d50f7631d438b89890d7e185c1ed85010a1a105c4ba895d07b20eb405983af12ca321c3934cb5933230ee3af898c911f162c2ec486d834e1c9a2fec6670bfa21b43d9818090db17f465a850112ea035c2f9808d0116021c61d85f91116223c3fa87ef112a21b425383bd082e0f6c63a8717131232de35f8616996b14344ae80d70be619042fe8729196a15c43dd8c750e9e1e8c4c482cd06b219144b082eb12d2259406d82ad16fe0b1265ac6410bfa1ca4286895d01ae17cc3dd8c750e9e2624166864512c20bac4b4896501b60ab42628c4591ce20f22fec507130226642bc80d7131a02340438c7f196a219c43687f50fde21cc44784c3188a17f265ac50112ea141c4c084c100da01a42d7808d0116021c0358051009a1294253852d0a7614bc1de899512fa105c3e387170ef61bac1f4843512e2148c2938333093a04e2659c3db082d32b63fa88730a6b14d42624c7f8d2232b44ca42af855e25742868c7e995b1f1c61d4c7f855e25746568991131a0abc4ae81130116022463f87a90f5e26644b88cb1874232161b28c8498ff263406b82af12ba140c0538759132a17cc63f86410c8632044c44c7f92ea1ce445687eb10d2223425285f90a5a1a3c55c8c7e995f31dc38a4cad8a122602157c2af030132ae175874e98fb1f544b84c798eb22632256cbf30bf10abe25687b5055d1f8e57885f8855f03c4157898d00d6013c02688d50ef612cc06980cf00220a7404b823f063a3212256c0d70fc631dc07882af18fa12b43bd8051009a31e2256c0d701e20abc3f18c7718fa01b40348051009a23543bd84b3019e004c04d8097086a14ac2d784ad09ea2642256c98113321ebc2564c7d98fa25f464fc5490ef531f6046808900da01a42888c7d0966139c2d885d898fb14444cc80a70be60234044808700da01a4028804d11aa25d4067801307b213bc4bc85b10b06176429684a510ce21b43fa87ef10e6223c26185f907b6190420b4c798966159a256c4ad111a1fac4568c6998821cf2256c7370fc603c406b808d010e01b403480510bf217f432086490c860ef44b0898918f2105c28785af07d212cc25684350a451f8e4c68691132a31dc3f14b4d886a14aa3f1c2af0d1e2634348877913290abe4c687e30d22265463482ae90931cc45a642af8fc621244c88321014e035c4b282df055e20fc3f588ad0e7e2634320884198fa25c23f1c84913220c8407880a701ae17cc02688d50fc6259406982df055e20fc42087eb0fde22b444785f90c82190c4c48c7509f626644c087af0e79325e04580870c82192411289609093212464b4c99886a14a2424c18101e21f1c33384c10be60234043806d1232014402688d50a02034c06782b300261d3c1ec872b07ea105a2fac6c10c2d035e4b885f51322035c17882e712c207044b240d78bea26440da884912c207044b28b8101ae190464c40d7836a17d44c8884912c207044b28b8101ae32663ea87478116022403580690e9e0e84394837881af06d42fa8991109225840e089650be6) (ReplayFast.packedGroup 6 0x2e2c39c4cc592fa33146714cf38c961822678cc410a122572677cc590b7f16fc4b24cc5895601340288cef198a33c427d856c99e3172c5654cef8956172c62c89650b7e12ac02680510ada13fc675cc4112b93316255873f1156329646388730a1214d629a895c895725f402680510ace15ac2818cc5095614044c844ab92ba12ac4c0809b0ec2266465287a918822b2c39f88b31156229c4638899108e21cc675873112d225e4676c573198133ae3cf87a312d21afc36983591312185c1ed82c509ca036c4bc4ce98d5e2af2565c08d01162b2a652c761133225744c08ce9194a22ac46388730ae614d2674c7b5011a022c67486d313121ff44c28b698cba2da2674ccdd19ad339e033880f114620a40bf4cc5998a338e3b08998998b338c6624ce5964a211a588cb1112d1338e04d80691232337c63887a30e62140c0764ce1858a2a7e54f873c910f22244434cdf86ca25c265cc013026e2d32646cb8b0ee123ee06a82c48feb0b341798c8d05890ac63cb8684813723ec638809b197223ec15889790a5a1fd44b84cdd8c821ce2668c66b12c11fd64ca87f5186b0d9445ec75d12d91fd64b48995011602241d0839f059a0c8466888bd186a1fd44c888470e520bc417987a112c2257436980db131207ac1634cd1811a022c3b887590d1e32de4c686cd0e29026e65c8995013632dc4c887b1130215143ad897c996f23ec394809b0a0232da65cc2b1013601b4034854f0ab216a265bc7a9177504060348919020202540744cb585320c62158c2b111f723ec64ec99519131d5c4cc4b3b86b20c841cc4b118112021c16682d305b225944ae84ed01920482568c08d010e32e247dc09b00da01a42a785590b5923165e887388fdf0f6c65b47eb81860af23bac0c912b91d2e17c80c905fd0ac61588970886f07042fc42b180da01442cd804d0b2215ac3da8c87086e026c398848d0982023404580890562335c38a87a10c821a3c3ba86af06b20e8c4c28969059a1fbc4c48cd50caa26444b0873f115622b43fa87eb108e225444682c50bf217dc06a874b03820ef427089650c4a3274393482391f6211a3f7c2cd0cd62614320808d010e25840f584e90586211c42587f50fde222c44c8cd10bed0ac62cd804d00a216442b587b5011a022c04486bf0f3a1b4c1d0839f13120b34190877506861c644b286410562264433589610e7e22ac3fa889519110ac632082cd0cd2196c4b0898512d207040f582a91622186204dc051009a026c15885910b36159a158c2b10ae226644118981196a331c46287af15a1231666386410d4202340458c770e2a1afc4b88b3b118a1fd4455873915a12cee04580890f120d643b18b3a99b713e45a84cc78d4202340458cc699b3199c5c14cd7811a022c38b87730e253356046808b0f8e334e32887169993199c3968b82998f31dc38c4cc38d1e17da596cb2d00cd32ee046808707de195c27a841a996313d43a94ca181660ab2629c1eb0c312bde32d89849047266404d85870ec225f23f6c6a10dd51f7e05987dd987a1cfa311c5e70d0916fe0458089059a2c744b842b181360144026856f0b0e15b204dc06d00d2026c2df85ae81370144026809b0ade162c2b6409b813625d44bc806d00d216fc4c085a919aa145c28c82b10e361c7c394878d0f36143c311808b01123284664462381e226444b485710a5a246446a896505a61f7c45588ad15ee1fd43f5887310d2131425280d5014e029400b819d0fb90ac6034806d0b7e16a428b897512f2260466a809b0ae214b448c88d50c461c8c62989910a1e1fb4411829d002e03bc57b82b10e7a1cfc3d48cd912e10ac60458089010e0b3408c897105621ee41d1482392d2259407889910e4615c4296891911aa0b4c3ef8af7156e208a57bc8ab115a1fd43f5887310d22bdc26148239322259416985710a5a0234043806b009e25b411e88230e7a22ac45687dd0fea1fac439889510d2130c25183db077a105c3208767131a1a3435f86dd131221860f6861890471ea4643876713191fb62df8cd50a1e03c44ba899112f226042b8852d033a0a6c4b2896905a61f743efc73d0f5232c23eec96912ca245c468807d115622b445787f50fd61fb44398869110a131426184a3094a024406f83a7016a000c3ee87df104621840bf85b70876117423e4cb1998e25c2629c52d18a61ecc656c6670e9d314e2868c5299171abc3054c85809e23540d281d898a725d44bc895d197625a465f8c528ce321ec444884c8c47026c393806900da16fc2d4851919aa022c044891911aa25c43dc86230ce2178c2f285e1002e2634642850f1962044c08580a4990b01a448c804d11aa321417982e701da034c0524c858f72022c0448cb08ce3322c3388ad18cce2642338c5bf191619043dc8cd50e6e143c643898513121ee40448087131a0abc06b8ad1190a046416682ef198e25844b488ab115a07ac3fa87eb112a223430c86710bf13216034891901dd2b4600880130be1188e3dc872715a2177c4c68c750c4632143d04c8b811a021c3c583b5075e105a3c5c08d010e01b448c805111aa0fd41ec84168bfb1ecc32086450e9e258464382f505d617f44ae80b312c9170648c88d50bd21e2a2dfc5bf0b8225c2565c6410e2e1c6436986af1312190c4c245c199aa17044ba89791916264456585710a5a)))) (q (q (ReplayFast.packedGroup 6 0x16e422e815d027e0f8c42f88a9104e05fa2b5c09b16d913c64b884ab0a9e042c08085490a5a026c4c8898109e2184c558856b12d12ac64c289910c8623ec39f88ad1182223441f87b9190e035c2fc868f157a0c841a182a912c923ee3dc8cee89e326143218975011602240438069009a235402888fb13322ac43d48971199a257459a84f1191e0f641a88013093614ac09c836506660e7a278c4f101aa131a59ac87510e62304463886911561294686873e89e30224043811b023e029c17282ef12d2259427889609563190c48b807d11a21ff468388b311560ef41df88a7118e323c44c887308c618742638aed12d123ee32187af0af21ff468388ab077a231c6478ab08fdb1ecc394879e821712ac47d854f12ea042c4c4810119fe1f1c4c287ed0e52321c59a85fd18fd1fb647d87c70216199c3f64b3591f61ca43338b3491f723ec2808cae998f1ca43dd874c995f040408588fb098232763338b24991f02340438cca98ef1ca44cc48fb81360234044804d00a215bc3e985070bb5042e08588fb0ca2331a614c8d51232323a47dc8fb0216179c255872b0136013446a891900a226542b7848f0e4e30a455b88bc987f1b2c31a4c298bce10c429580a3062a2bf25f5c08d01161b2c5f54b1d98e21e7a553c5011a1d23ee0858651011a022c36588fa90d722c443548fb8fa61c5a0c0c6dd0f3d042e0c0898d0cce33fc640410192f2042c4c884f50201207633e852a8f1322c440e4101813612ac4bc84950216264439681010a9e25d426f84db07b625c44b48069123201b402887cb19ee1d443a6896505e60bc4320895d01d230a44b080b31a5e1c9c2f085e7130a2624278c1c116250406080810b132225e4026805109d613c42b74101932a1e2447d88bd0956042c4c8809b12f21cb424a84df09b6022c04488d512322adc1d883a90a5612f4185831102020e644b848fb8956042c4c88995013625e4396849509be1e2447d88d512322c740718727154e31e25e5c7d5170d2c76396849509be022c043806b00d2013c46a891900da01440748095097a3224396849509be027400884db0e4e34bc29585e10bce19f40ef81fd19f20fec10f87bf05ee1d4a47dc10b132225e439689710faa2f2a3c4c09b021626440468089009a0144689856e821725e4085878891930d6447d4789987e3272360c757132916fe3608c52821725e461f810b0e6625a44b8856b933212ac2a489810f5e153c4ba87730e7a22bc45888c91166229c44c88ad118221a44c4891700fa234429687cf0ad61fb468b85bf0c821e242bf857d0c2e186425284a3074e024455a47738116022458e410b895615244c08979187e266424a809b011602244b4877309b6139406a810b18ee2c7616682d312e225943e78b1c98ef1ebc67045bf933212ac2a489810f5e1fb432087391156231c42382c505a616fa427c859109d1dce61f8d1d095615244c089990ee61afc63b898907b61ebc3208b548ee726241ed84ab0a9226043d78cd70c821ce445988a7113232bc3b98d170c2d32be046808b195d34b60f58cd09a3b12ac24a809b00d6013c46a891900da01441f88d1d0e4e2adc051852b086a1a843658687035e08f268ec6250c52335a61fc4ab092a026c61f87b515962db44c4897119f21afc398896919de1cfc45988ab114e231c44c88470c2e34741ed8d2b81aa139261fc9951a5626043d88c3e9a57026c04680890f8213bc2ed4c3f8e6212ac24a809b00d2013448c806d00a215bc69687391166229c44c8d2b0d7e1b4c36689890c2e0f6c61f84e509da03a4697c013013a2d32695c09b1a5534b668a8d2d13113456321898509d23452696c09b0da634ae6388cf89a531a0c18e4d238d060c7a085c35912d2022c044835d12da25c419983990216348a051c069009a028c09c4d2791aa246464787269a4b0bbc1cc4d2380d22464690c0e91852347e04e83189a3b1ee43d18cef06b20b125b6c7b516d9346e5718878964b0234043891900da106c20e83c907e92256592889498ef31dc3f644ab9a3631dc2554d1b895625f43b08999190e1d944c64d1985461c9a68bc08d01161afc36087150d4226323f6c08d011601ac0368cd70fda1c6262ec56b12d12e1e3958b868ad7022c0448c5c8957026c255804d00a215aa68ac6411679344e3e985da9a231f042ed456b811a02242b58c470bb5343e3308b3c9a1b029c16681209a1707544b24b3d811a021c59e4d0982422572683c7391a0b2dec2514d038e62136a680c65d17c533fe357808d01161f1c32d8718987f123426d44ab895630fc67ec4ef12f12d762ef81d50c9e1832437c86f16ba0aaa67dc3bd094533e6398879e99eb1abc046808b0e292bbe5778868998b19c41624c3f998a2644028804d095613f42b6850b12ba25d44be85cb0a5a33d44cc8583187e259467b897099eb12ac66289910a162574028804d09fa15b44ba85cb013614b439487a306b225c44b48cf712ca0b4467a4cf7811602241738b1c99eb036c05984a5058a338e54e8866998b25f425585cb009a01442968cc50b0626646718cf50ad92db63978b6c99eb142467a480d901a019a67ac97512ba33d44b84ccd9882022c0448ccc99eb31040458089159633363ef873f12ca22ac1a188c7073e211c6664ce389f612aa666c35919992d565aa87389717) (ReplayFast.packedGroup 6 0x218430b83df07ba1fe40af88de8ff303ec07b803f01521fe43f0c7e100052ce66ae839e95ff1e8c2b88cc0955b24d44ba8a290e62355a30ac6bf0f421e94398872f0ae228a451880db0e7e22ac463884710e60b1c30a84c890b7357c51c483f96720c5a354c04b07862004454885a820b0a544f6883f1ab227545d889a505a2041406d8665175a25d4478839b07420c84198832f02fa017c1e98aff155a28d46a687550e361c7c28386090c1a35440ca86a903920c7c03a823e955b1cfc5df8aac9a3f0c8405382aa907f2eb44f681051762269406d8d1f146a0b6439f88ad115622d446088c7111220fc423881f052a27b41cd83a106420cb40be8d2113a9347e5d88d1f0e3e2eb449a897511e21cac33687550a0e0a541cd83a1065a0cc41978d51032a0c7c03a8cbd1ab608725d8c29517613516199877897632eb44798a35008227b41cd8321065a27541698bb10e7d23ce33688f29a3f0a544f681051a3e269406d8bad07360e84190832d02fa27541688bc3146a1cfc45688ab116a23044638889107e211c40f8d2185520b1c55681b51aa5347e14a8041175a27b41cd83a106420cb4199819113aa28dc5168d1f146a0b4c3d88739176322b4460883f055206d45d84d1f8cda223265ec1a303bd2f1e020811896ff06ac0d4831695ff089411181b503c60aa45bf82c6955b00ec02089a501b60b6407d4a8b956e0fa431a488d8a1a1d4a1cbc24f062d05a665e8738820b27b449a897511e228a40828a3107de19643998a8b02d2177c6ac8cb10c76275451a81e303ea0b4c1cb8aff1472351439d88ab118e211c16380d5111a13921cbc93512ea1ea439d88ab118e211c16380d509ca2ab44468a3882d323c449a8a29020a28c41f7865915161ccc4ba839702d2138427284f709de0a541cd83a1066205b40ca416994520e5c4ba8935020a28c4478829507de1964545873307360e845e3832d06620cbc0b480e9032a004427781df09b608742c781f500f50e5e14a8396955b1e445564a8b8e661c845448a8a872f28a40828a310cb20fbc49a897511e21f0c51c8bc71a3e357c399897506661f441cb87230e4a18ec27281f51119347e4788975126a28a40828a31178e28e46af83331a420e625e3c7330cb20fbc27b8041044a088c20d81a103ea2a2c27084db01ca11a403d4105945224d44ba81050cca2eb46b18aff8e621e843d18d1f0b46010457f8289178d2ab63988aac91bf019c46f835e820b28a449a8975020a2eb468f8d6394720a541cd83331abd35766a883189a3f1cc43d087a308ee16942c88aff05120e6c1d0833103292eb63e18d60955b2ab45d687a6911b24d44ba888d0ec201ec2ce8a2a95d708ec18b488d8b321d8451544dd8e3a13721cbc3191aa20e62082ca2f020a28a447880411aca13dc020811f13da184c49a87a9072e0e545758a350f8619ac3e78a390446089451b81e3034207f40da8275111a0b4c4ea8299062d223658a8d31115a0f6c4608419111a0ef42fd4aeb8e5a2fa2082c9ed1452035468f86651ab227540828a39196228d457582d31a8a1cec45688ab1182231c41f8847058e078c14a839b043a0c840da82a895d719946588a3513da35644ea80d50f522bac4d282d10e7622b445588b51182231c444883f108e207c16381e31aba0a541118399007605f407d4cb18e5a32c2575c7a91ab2275433284f70082358c51a82d30e7622b445588c1118e20fc42382c703c6088c1108397036a2bac0904d638e5a1d4a082c665126a25d439887c30f421e8c2d285910b462bfc144827d07360e841118331020a06526aec321072635726acc1d51701347e49a8d591472358c6b38d1f1abd35a624587189a3f0ccc1ce8d1f02d203a26b3cd6311e201046b2c2950cd60e6c1128223065a0cbc0d081de9ac735646b0ca390f9e357e3ab8a369abb0aa40da821c9a4305a41ca8d209a3f0a8468f4d5b835207f26acca290e6224d44ba87c31aaf1e843d185a30db62bfa6aac59b0f4d354e0f1821a9a83122c0c78d409aa3059c0a281949a9f2d4c39c4d4d8cc61d3a6a5c7c30f4535263ec8d4789161c5a6a2c7a90f5628dc14a83330735350e24084169a832fbc38c4cbd997a22aa69fc12b063134f61e986089a770c7c18b814915752fbe3598bee9a731dfc37f877a9a6f148c12f8149160e017a1b9c3ed0c750dc61b9807506e12c7e39e8b1f055134d62b1856100bd34ce2ae855f00bd34c6321873b1a5f2d4c30e4d1d85760adc0a980ce9a2f00a43064d138f763322655c66919552f4e01b8bd29a1f1b6c1b587a09a1b0a2c36d871699df17ac670c03704f607e266bc025005212f2666c65b0c2132be498807a9877113c3bb4aff80f62bfc2d287a295630704558843696b3254403d4b3582ea139258ec5250a4e0edc21a480991722022558cb59055122c61d58434915f00940a98bdc90d3009401484be904f262427889990e5e026c3698b1c89e31b041f1c985013613c44c483e30c822db466b89990d9630ea1f1c09b0216264425585491302262441381010a9e25d4260808d010e14b468383e3077a143c42fc6530839209e3d7856b96da26621f1c989020212ac2a78975021615244c089910a5a1ce468388ad115e22ac1df88c11162231c434888510e612941f185790ad626621f1c0f1122e01f426184c50b6a)) (q (ReplayFast.packedGroup 6 0x29242b98a569b9708b43444dc988d211cc20d4dc79b4a0ed42704dc5847634ea6e1c40508161c4a6e0c0cb06820ae26dfcdbf136a0b844cf4dbf85b20b5c4cd4dbd80da01a42d64dbb94da19244e64db982da06526dbc27904fa06ca6dac1f70c7d36ce11d8aad0d0d36c655686849b5f01e42378dad8d1a246411e4dab8ca618d26d4c75d0eb228326d3c47308de0eea6d2c039006a13826d1c17701d9368623983f49b3f1d6c3ac8a509b3336646ceca7b0d2229b26cdc173027136662fb8a6c9b2f0abc4c24d958d2217da68bc0271a2d364e4e68a75193627f26c8c0750b5d363e0138025057516ae2f7829b0e4d169e2d580770b4d3636039806f0b5d362e37a86ff0d0936263ae87571425361e26286718ce20b1a6c2c17701dd360e2f486349b030ae415f829b03b535fe24784bb096e032c45881390a5135f60028007054535ee4fa8939139d35e64d380db13e132f625e8155096d256614e84930e4d24d604d854d126925563ad89518eba28124a6c24d0d0d24c6008829d1261252602d8138928b009c01282be928300e401b863e927b183c488c1a3122124e60e08b16926b145c2a8891900bd24c6061892d85760ae412d81da9253070415449258bc2123c1e7892188620eea48ec6610ea5246634282530d19244612781d891f306fc2fc45fd8e5217f246ac6451561005e47a8016918f23c446348c191da230245dc8e5117522e648888b8915323f445448a7921a229a451c91511452226484888891032384440487f91b221fa43dc90510f52166480885890af237442b483b91d220ea418c8f9106101ee46a807a905f23544174033804600ca467c0271979010e0118042807b01fc01e403f80fe00fa01ec02b007900fe015803e80f7233c03d400f801e01ea006c00d00f5002e005807a802f24e400b48c7926a005a460c931002d22ee49480169173255400b48a99282005a453c951002d228e4ac80169113253400b4881924a005a43fc91d002d21ee4a4801690b3251400b48579242005a41dc92d002d20c649e8016905f246400b407180e2005a037c06f002d00e601c8016806f00dc00b40338066005a039c073002d00d601a80168097215c025400390ae000a033c88100cd200e45188028fcf228c3f347e591521f923fdc8a90ff5205e45d8816905b22e441d481191822042403c8c7100d20ae463887e901f2164407482190b22082049c88901252056444887a833f229c417819e902320b40cf480f9062067a403c82b033d024e40a809280cf20440334803901e019a025c80700952006400804a8fcf200c02540038fce000a3f2c7e500052c0e2f78b0295db00b45764ab5805e2ad254dc08915351f7e16f87de9973127465c4c138f9e304a64ec501193923ce17a88f297271cbc5c94b958cc62e525d4c29917513096322843695971ed45654afd8bd630921f0c5e715f905fe040817e878b00c41f0402180420f121e1c021078500f600d803c88fb021423e403f803600fa05bc01d016d32c63308cb0997b093c65e4d778f9635126bac2e7170135661718d5899ef1f2c67b4beb8c962faa643c7b5190d306e0148c1a967f1ccc59f43f580720fd2066c0250199033e01280ce81a30094068429781160a5a0c9c089032506660448198808700cc021419b8112066a0cac08903291e4e01c879281d300d407440ed806a03b2075c03501d507ee01b81fa83f300dc0fc40ef806a03ba069c02501a5078601381e0832f02240cb41fd806e07f21ecc02907b1077e01381de83b7009c0ed41dd804e07720ecc02703b135460448d509163111c458435180520d426b9c6630ea535c60e381d1047d35be0ab856f1adb01741ab4d638f9e358a6b5c041023d359e21785229a8310bc3454b3987e618fa082cb39020a0d9451c897511e2350451b8761182628aa6b2c6a10ef1358e1998a9b0745358621786849abb062c1d14d5b88ee11a438b4d578e2211ac38c4d41820a0d946ab4bad8bce18fa59cc10506ca358255bc42f08f12a2e1688ade820b041454586d30d9628e43af8a328423084420b467580820482082c10512ea23c45d6867506660cc41978a3700be190414a84870e321a8c3ac8a328ceb2eb45188a8b020a190449a897511e2356c51a8643052a28bc1cf8d4107360bbc59c872307360bbc1cf8d5116720c6c14f8279156e19d44774d5b85e22fda6abc75714712ade304860b156e0f4c0e9805e97371ccc5cd4a8b852a2a2c197897511e20cc402f8bad020a19042284bd98e662f626a9c2f1177f1cac5e14a8b852a2eb40828641126a25d4478839b05e20bbc51a8d5315162efa6a9c6411462190c3888a2f0d3e1abc69fca330eb228da55bc6090c160f2c0e48ab71a7e005a695c1450739348639787a0979f1ca43d04bbf9a922ce2545c7230e3e2a2a5d8c3d30c212bfe0b9831895371de454d877a955b1a8c352805e934b08cc18b48099012019a477c253047d237e3988bce913309ac13482c2900b012c440880490e7160c26148478a6228aa228c71108a21c5a40fc16d0741185669582c6820b07fc4f68105059a0bc451a82ef05c627545d689a50c2a28e43b08a2b12ea23c46098d5e8ff3063c1cf4615860225cc47789330f06185455680db0e7e22cc45588b5114e231c4448899108e21cc40f82c7058a099c57f872f1462) (q (ReplayFast.packedGroup 6 0x23d443487251daa23f44788ecf0a5a002400380051dba21fc76f82a31dc30b9c4764edf8012001c002829911023b444724edd85e623b276dc6d900f53b3e0048007000a15c42bc8573122a20c43dd8ece9db30d943df87a29daf21a402980570ed61c942b78ed58a02335a769c2f111d93b3e38f87250012015c3c7890b0f461b6c36c843500f605c4295486990d223b2765c3c119330efc55248698faa1c7c43488e105ce32b2434c8fd0e4a21a44788005000e002476588b91da6239429d88f50e3e0a94151830b06063b3c48a87a3193215c41798ed110fd3b3e29d85791d9d3266472872510d223c447a871f004a008c0048057000a1e8c3d085711b0a11dc76888d90232061403d85a90dca3262769c8e50a7623d438f80250046002400380051daa22041518ed3122a0d943d187a10ae2361423b8ed111b20bcc08c839b030a09cc03d4ed585ce2512769c8f50af2239429d8ecf9da23b3c46c4ed199822b046274ecf8e3e0bcc28687509d9723b43e58ecb0ef53b3623785289d97001c002834306660a8a275c72509d6335a764c0db058a213440a8cc09d8f05b40cb4ec5838617e2761c0c905713b0602d80590d79346e2638d1b0c393afe333841c95230f741ef8a9099c70d241a5805e961b1de43bb834906962c325b5c7790eee182c0ab8b6a8e870cec19e8d3500be11543bb403d807a29b43a183bd13fa1cac53a872d14920b341ea8a39144e0bcc17889b1139a036c05981eb058e338c2534eb98d3e1c3a01ec743077a1cac3968a49059a3af401e4df987520fd201eca7513fa265c4ab89cd03d607043228e531116224c5878a9d1072364c30c82c7040e0f7c44c80df01b600f23a1cdf90e851d160a5831c8e871c743a289b11d721cb452489fd01b61cac53a82cd0e8620f454e82c703d6273475ec2f1144d1d0e3a1871b059a0ab40da860d144e29b417881c113993aee18c8251063d3ae605380b3097a28e2477ccb5063a09dc4774eb783aa182a75ac16d03253ace33c8769140d3ac63ae8eaf8cf2281a756c981001a002c4544aa3837a2a8a61fc5e7187d2e061728b809d5705bc0744dc18bd217ac4444267858a099c1634b0b9b822c2a6d6c7231b593aa6324873a9d4f003400780349c2f0b7470b4ea58d9618da751c3bd096d0f5e1eb8cf299eb01b403586eb19e93a86149839e9d3f22b439d4e9d85261c523bec1c10ef93a6e3e6877a8efb1df41564e99898a3a5e3f8873c9d2b02cc07c4e8b891e151425d4dd79bae157c7454e93877a029c2534e91805600bc4a18e8f8382081a5ccc6b917313a3610581c113053a267448089011a026c2ee4e8b9bae384c1a28d329d13022404685da9d0f00c401684c6807b20243fb803c90cb012c4324e558c9a3952742c75d0ec62a045478e838f9e289a740c48d09d212da73fc48f0a9e12ea48ec50d123939f6223852898670b6c6194e7b9b3614a2739ce730a4539e634f86089cef09443434e758c1e24443454c8b8c96177c6454e7382e614a2738c431118139be0a380970199398e731873c9cdb0d74735c64703d639a6550873a9ccf1adc3bf4e658f9e27aa731c8b5110e3782730c7cf12dd397e0b685ae9cbb1a6447c4e5b85c21cf272cc2d5139d395e4b2800b001e003444048478a76211a72ac5df17c5394e32285fa9ca3266c16889b49c9f003442b4e4d801a229a725c6670ea9392604884c48efb029c25d401b803a006c3be80f89c8f14045c34e37891e0f5425f4e0f87aa12da547ce37060236220afc15f0b7102be05784a48fc31dec3bc86bb158502b64048a8f1c1e30f425183c1077e318405687e09c8b194c5ec4e438af2131271fce3f1435390632e87109c7f260447e8c129c6f38dc71ec763150138ee1de860c9c7306a411e4e379bb21d8c3b38a7b133224546068a268ff702d40578c6110022aac3fd81e51c5b00f41034c0d9c5a1aac6064ba18a1a2e8271aca2713322454609426984d2288a719c4f707de1382105c07f0106082a134c991121a304a132c26504d20812718c0af187938be27a8b869c5b15546074e0d85e61cb47064e2b8a1a2e1a714c6af1201389e2f782310d0d38964dc88dd12c2304a711c16d073d3886007800b006d387e2ef869f1c31387634f860e9c37177c70cc64b0c15385e0e086490fe71fcc1544d378ef61ddc69b85249c2b23c44ba8c131429384e35587789c2311bc4584c3d987a1cf2707c53d0a722aba706c4f90ea12d7e5af84a89c171cb427a8ba09c13177c3258bd89c0f13ac396874c9c0b261c4a3880a9c0707a40f28a909c0311ec2da4be58bbe192c5f24dff8c1a182412e81d89bfb1abc3874dfb968e22aa6fcc2f3144d37de0ab85669beb02cc29784a49be7196c3054df185e61d526f7c35d058937b635786089bd7192c31a4de985ba1cf26f3c9b1198227f26f2c6410bf137762828ddc9bc70d744fd4de1810a02042dd4ddf8d421dda4becdd70ac615843558b670ef100864be800f0016003441840038042000c42e4ddd85e61d426edc7290f4537663b1876914ad375e3bb877b068e1aaa414c17f0fce20a26eac6570e9d374e29c83c109452e8e45981eb174530de0598c369ba326e416e89d2936726cc16b82dd139d26ce4d982d31369373e3b18761140937366e68dcf1496160c51e4dcf8aea15e451d4dcd94c6) (ReplayFast.packedGroup 6 0xda40ad86bf11a62334029801900ae1cfc45688b311562d6c5718a9d11ce00fc47880550f8602a429685670fbe02bc2d088d90f460614397887b10c2187c777817a8c3f21840c2815b11a6233401280230012001c00c800502de04d408c88e905de215c0f5861f0586127e1ad8a908153001c004800500ee02a445c87770ef60ccc474849f1212335e3b4883092131684291449f8012015c33984348153002400380050eba20ec77485a1026a149202ac3690012001438e849f0b42352a01fc009000e001468b88a705a61cfc45588e711fa056c03a86bf004a008c02a848f106215cc66084c511b203540c2811b007e3b9202ac0070d7e015466b803f120a1b74484823f1dbd00fe0048007000a229c169873f11662b8c430803f0a06236201fc8b5177a22ac4738a9d000e002400288a711fa0b4c46988cd0032036c6608267058e131c2bb81eb1522202405487f7007e03e2049c8e51dae002400380051a2e229c1b486bf0f8a165c3d1871b0e3a1cbc43d8eed0126231c27d8cd681272394169873f11662b8c43088ab11ce2a7445a81890982056c46988cd0012001c00c80051de2142443f80eb01b602cc0bd8267098e048c0498a909de30b4c39f88ab11ce2a744568b5b11a6233401280230032175c29687df015e236408d8eef81aa099c54884c69ddb00a401386410c8618344804eeb8b2e1e8a774c0050012001c773c75b1061345e1b48009000e001439487bf0f4615c42d2817702da23d4771887f198221f442780db004600240038005004e345c44082d1058e078c77388dd05e219b41104ee783d63b9636989049dc7009401182f30231345e0c38025004e345a770c7b10e793b7e0c38009000e00143ac8767117220ec1b28333062d3b6e0c38025004e3b561a182bc9afb061c16682d31af9363e0c382cd059e35f66c788e09a2f0b9c15d443d887610f42514cc5861208f21b9c58b0f45061e0048007000a061c1b988b90f9e23b21b9c373151f1d5c48a4373830e1f0c47642a384721a1a0c3c8ed030e002400380050e3e2a3c48a83730db61b64366807b12120da415187a286e71c7c0048007000a1e7c3d0857102f20d641b9836711ca0b9403d887f0b46331447a4a8f8012001c002875f0eae1d8c44488b910761a846a244eb8d9639120c3c009000e001427589150506001c0048005030e231c27589150052009439284bf0a9e13ce3b0883089d713ac279837311d913ce0028009000e1c7c3d087a30db61b64366807b12120a8e2d087651061061e275871f11da061c48a82a306e61e843d186db0db21bcc40f807a86e70d946be42a3951e1c8c01480270c1e24044768007000a002427588810546229c1b98edb0012001c00282a3114e1cfc4568bc90552070427988dc951f061c48a88ed000e001400484eb11021c7c190877911720c8c41d83651a1e1e843d1839d0db205b403d418791da3b6c0048007000a0a8c45384eb11021c8c0148027030e1eac45c8a8f10ae0b7468b860f0ef224041908b2183822c841544d178012001c00282a3114e1a3c71482dd03822d3c2fc4a8f91da13ce3358cac830f002400380050546229c2758881030e0dce16988ba830f061c3358007000a0024275888111da3b7c4568bc90e4600a4013885706e60c8415481c11202183c34f875f12110dce4768007000a002427588811dbe22b40c3885706e60e6c1ac88ab153a239416181eb0ca624121b9cbc90012001c00287230052009c381860f1202070415483210ef20a0e3ab88b8830f001c002800909d622044768edf11562a744598837115a2f2476d8723004a008c68b8901195a215c0e082a9055a0c8405988d906e60a0c1468205151e06441ce81210232061c27980ee951f078c0048007000a215c3c184a10e3e1c94391805500a6015c547883b11ca07ac4828ed50c6e1b2c23a86f30ec208fc03d84350ef220c466c856f0a450dce0048007000a32b442b87830e3e1c8c1cd83a306b20614547883b06c2239403d81f9058607ac1b98904995b008c0138cac9db7002400380050546229c3918023004e190468b89010c923b6a76fc009000e001415188a70e7a002400380050546229c011802705ba237414a8cdd04493b7632481c10fc61cea66cc17902e60c6a0c3c0250046061c0ba811889d713ac66c89149db732b446e4cd9853225163b188e889d71c7c27589450b46169403d86db0f420d9c47649458e3e2512275c71f09d625163d1879f0db61b6403d836911d913ae47a84eb11ca251438f8053004a008c00285711b0a336466288d9023a04642e28ec706f61e8476bc6db1db533160048007000a0a8c66288a699b315c447a8009000e001415188a7004a008c0b6811910fe331666080db05b23312275c8e5053223a438f835906ba24543d086cd0ece2422151c4eb11c20a6466c89450546015402987c70faa0d4a76ac71f0e4618d4769c63b0dae07e266cc4eb1dc22382151c2a30e3e3362254c86f095113ae33384ea9d9f1e842d285a306ce01ea275c7231a2e240415184eb11e21c7c01480230012001c00284f508321d4c1ed83ef10f63b3c0598edd11b13b3e0048007000a3b4c42b81c10c8a2c4c45d4cad852a0892151c71f05461f4c4344c458166311466048698a0e2eea151c2a3000a001c0048ed711721c7c3e38cac8547))))) (q (q (q (ReplayFast.packedGroup 6 0x375e565873e911f0234044888e9b1f1c94294809b0a5536161d885b3013601a4036872507e216a429480a3062231c45c94d7d82ae052c18d4aa38e3e1c8c5514d4b8a06033266bc503023533162238432997f09446624cad829204e264fc24f047930be0a6839e982f00144178c1310621f3c1a187790d421d944444bf782a206525e7c14b02752b4e56982bc8fe70b4c3f94aa38dba18fa54fc5e70e5e18fa4a2c2b9057a0bac0ed4901800a240248ac3c1077e2a8a486c54f091e1dfc68f84be88bf179c365863884cb194c20b4161898e117c26240f783d2099430c40d981b213140b080f692031f446eb48fd83820ab247ac1bd055923c62838b8691db2dec25348e58cd21d52370c5e70dc20a8a466c6dd0f4121be1928b1e90c31bc42ec476d8ae6130a3a8c5490eed17fe3b68d0689e715cc26241ed8f7e1d3a0c3c53b094501ee3e5874e80af192439c40558a46014e23b8684807f1b8c2cf87a680531e9c37a87a2800b001447640258a661292011c7d3170d006613f8376801308e41b5831e800f02cc4378c4e800b002400380050032245401f8023121a233445c83330f96009464f84f2804f313c2c18cbe804b00fc00280070012233445c8333004624343e5877b0a5a35dc0138d751102006448a88e50052009447e805503da21fc02984bd091a218447a405385a223f4296868f030e014c004800700ae001447885670166251400b872d092a1d443a6872705e219042ff88571202070461782ac80ab23f400380050012015419987cb0ef614b400380050012009c6ba888100f621860048007000a251443088c6951f305c16349458af23b42482c2f30a1a23863ea8e4a804700fc0c38025004e008c470832d0579237636b82750c6d02a60fc8636804700fc4728019122a002400380050046215c46e8901128a22e40148027015224143258c1481530b4c0548b1511662b8c0148009000e001401381eb0ffe22242f08e1c815300a401386410c8e02a24a2c009000e001442b88dd06661f3c714877891d31f445a148dd8012001c002875711720ccc16986490e7e22b446e81c1178217e246ec005000e002445c868f0f9e1de246cc73d11a71fc426340238046233600c8a8e80472394169803f003224540048007000a22e4199802310fe1f3c46688f10166234c3bd852d0a9223f43d78c3c91a70024003800509e523360048007000a21862798029004a153c42ac48f097d1fb619587e710a5008e177803f0666008c0038027052a32b424f821b0caa0d840fe449f8f9e2fda1afc7af153d07b60128023000a0bcc7068121023a0614077407b8a1a236202ac4f5002d00fe00c8945122900660048007000a0d7c45c8d4b0f860014003800906be239401f87ed093e229c3d088550b42167c03d8263000e0014004873111ea1cbc43d80551afa1cfc45588b315c615c43c1801903d92156002800700123b9c45c4803851a0e7a24fc7290f7e1e821afc03f11ca1ee41af8d7d121a2f3c3f68005007e200c6c288e506be35f4486800700123b6c44082d111b23b8c3dc8d8f11ba354c1668023004e0d9c0fe838504350d7e472803f0fda200c0028d850012001c24f835f114d127e40188f50f7215c402980570e521e841ac836706d201ec2cf85951d9223646ee8ee30ace0dec3bd435f800e0014004803f0fda200c47a87b90ae223941af849f10fd200e3dc87311d9d127e06d8cc110fa205442788b5058a1cfc1ac80550f410d7e0038005001223943dc87ed0ae200fc3c18cd706b21e84397873100aa21ec6d088f51b0a1cfc45688b311562f2457188e71dae127c03d82630033239c46988cd0032131426180df01ba0f7c548880300ce218442a88a506be1d9c364449f800e00140048edb11021ee42b888d3119a014c01280230032015c0ad81850b2e168408d8119098a130c17780dd10ae140c2b3877b06420ccc15488e9036e127a76bc7b900a600a40118009000e015c00284690b3e165441884150a06159c3bd83330ed223a266bc007000a00243dc81ed0f420d941b3836911d201ec2cf8cd683db15c446988cd0012001c00c80050e5e1cc402a887b11ea1cfc4558a9d11ce0b0c16281ef03da037c06e8a9109851fb601f88e5004a008c0048007000a009c3e187a506b20d9c1b48ed711721fb43cf8cf9114e1cbc47a80ef1afa015443d81fd0e7e22ac54e82c3058a07ac06d88dd11b20bbc10d838502313ba638e879e97871ca45e14ed78f861e946a5c3650eba23a20afc57b02bd345e06f84c481271f0c3cf403f91ca061c0128009000e00140138ed706d2345c453803f11c2024c3e288df0b2e23d43d1872f00aa35f415d887b05c60b9442b887f03d6036c30f873e812723840048007000a345c453836911fa024c47a87c31a961e8c2b88187004a00240038005004e35f415d8edb05ca22e443f87b11dcb1cf476fc7f11981352e0c380250012001c00280270e5e35f415d8edb10f60b8c17288b910ae21fc3d8873d03d6036c30fc8ab153a0b1a049c36901250ca63f38853065100fe0048007000a3b5c1b4803f002e024e39885a51a9500fe0048007000a239476b8d17114e01d40118027012600fc32086d310f607f432388dd052a087a054cc15120901560048007000a1c6c3978eed10f500fe0038009000a345c45384c105a6) (ReplayFast.packedGroup 6 0x1ac034806d0a7614cc4c0858b004133d6035806900da166c2c880210a62260229fc43f0f162644376872100fa01ac03488d100da14ec29f8975078612fc28180c310ba257472b804b05be21ba66ac5ed0bde20bc37687230e4201ac034806d0ee21d6c3ae8321004225b409b8d290a5132061d783bd0f162644376872100a232044c28c9518aa1904329866b081626244b084bb0ffa22b45e085f70bf61a440e0898d12ca17bc061882e9903180462ac08d01161c4c3c887188f170234043806d18aa1e2c4c285df0bc2178c27a866107ea105c3018c80996f15c42b98f1e99030234045806b00da1c4c38c87bb0dd51e2e62a8501190217cc62a808d010e014464a84f50cce1e2a640c5f30bce1944640898c8f171e2c1da841698fb19f42914c5598fa315264ac3af07b131263908c4898ff04dc2944c558e362eea61ac08d01161a3c3488cb69563022c0448c548ddb1ea461a89951562264408587770d421ea461a89951562264408587770e3633d44cc8f250dda1d3464a85fd99aa2624689897919fe26142fe8c7e9e4b2ac44c887a9011a022c5b44cd58da6335267acc35132a2ac44c88cff0f520234043805119ea17a45c38cd50ca218a428083d9082d33d63d48ab113221e0c046808b00d601b43758b698cce1c5a558cc35132a1ea45588b690bbe178467a4b69956226644b88c35132a1ea41f1877b06661d8c4b64ab1986a26543d4808d01162da44b887a9186a26541f187770d1e1dec1908c87156226144c48acb011a021c035806900da23ec5f68e5711aa25845a785f70bf20ef406b866b08392ac661a89951596321c3d4808d011601ac034806d0c26177c63a86d3130a209c32a87150ef62584347832112e223ec5f68ab11cad3c8e035806900da162c716c75b004130d671689990f5230d44b84f2187420d941aa4f198116021c0f181eb12c20bc43348222986b1c6c61a87a11d471b3463c4e2d8f521eac3d6899113022dfe2838e8881432dfc0fc409f8142027c3934dfb89822cf41668089010e01ac034806d0a7630f4053811b01aa03bc26284f3014202742b88d098a4a0082647c7c11d112cf6044808700d213c2586c64d167918f61de8608895f1c6c31e43ad875a262432983ad095e209c6478e2d09820234043841b07b62c34675cdfb0e79323e04680890ae215e42ea8980961b02240438069059a31044ae84f1823e048404a80ee895f0eb44c48e2d011a0224043864d167a106c20e897507b60ef42578875102a2d6c45a84a70e7a029c1668c411a1112be716808d0112021c26184c70ae215e406a89810baa14b42518b5b115a1cf4166811f19d50eb60468087095e2c3445588e7075a130c1ed865d08350eb627883ac961b13045418e2d0e712a0e309808d010e01b43208f14895f15e44c0806900d601b42c18021011215c404685d50a921b021d6cf1b130215e471689851e3626043fe88ab11ce22b45ad8bc109821e0c03680690b5e190c541895d075a3a8c0448087161a131464780d5095e335a751cea30bf63c6430984c11e3b07044b0866b16493c6e6238e88950738b44c287fd1156239c4568b5b0f061304034806d130216bc1d68f1b1e3a3a8c07887fd115a2f04321806b00d201b42fb868f0ec20084360804f00a21dfc6168a83067239ba1d6c06b00d201b402889750986323c1de83d906a2128c1d6852f1e3f148c0104f1d89763c6e035806900da123c3b080209e33259478bc0c909753c5620d8df908393c4e1de8c8e9c5b1ea43d78e891301233614a87108fef1cbc466478791562a7416380dd01b60b0c0b188b315c620dc30c8899152220240dc87f71c5916163c385848d371d6445f8b5b0a76128c05780b50d361dc2788c23b0d153c2615d82b702a63c22787c299056e3c3619a833700bd3c2e14d85e505760adc305860d02a61154784c25f00bd2b162f7867304ba2b1469d4f07853e0a8445d4f0586d608e43728f038f4e1c6c3434f018e3e0c6418f815704a2017a77fc2eb05da010a77ec45702ae017a77dcef70abe34cc5ee8ef986761de277bc77b0eee0cf45ee434b8d560d2c3bd4ef5891613ec2e94ef38caa07d431b4ef186d21e8a777c7b90dd23bb61b387a09dcf1efc6a94ee392d20034005800f11753b6e3e782950e313b5e5128ecf8f56289a766c65503f1227e24587d90bb91a6e12489150882012c44f869a9d93123c7668c2c9d4f2574006800f001621fa725c153019926ae71482c3058a07ac06d89aa9c532b74520486f838621ba710c3a709852c36035806900da123c2618573004100160028b0c8e8700143a14b0b800a2c2a671c00519c538760028ea6973300145cc4e13800a384a4bec00512f92dae0028b6a9a6f001469b47e1800a1f82606c005181938360028e209b6700146d94dc5800a3712038c00500e136360028d8c9b6300146d84935800a24d2037c00500dd00d6002803480e700140394037800a00da6d2c0051b4900e60028038928300144a04dc7800a371a54dc0051535358e0028d629a6b001469a4bef800a2fba699c0051a6534ee0028d3a955b00145564d1d800a3472615c005185530760028c1c97bb00145ee4b91800a2e42608c00518212d9e0028b66982700146094ac3800a2b0a584c0051611017e002805e9577001455d46ab800a1aaa564c0051591)) (q (ReplayFast.packedGroup 6 0xf8c39084bf130a12dc15785ef0bda20bc05e895d0f162644036806b00d2030c72b82df0dda179c4c487fd115a2f2404b85290cee24322eac54f095508a6046808707aa105a089c5df0bc2026c4ca865d011a022c035806d0d5e1c4c38c87b50dd5026e11481130202180c2ea8051009a1dac2b784c10956026c390871b011a021c0368c950ff61d644c685ed07ea20bc20a85cb0eae1d744cc896d0f3e04dc40e46038c26177c41345d582260404260806d131217544c285e307ea023404383d50cba105a2eac78b1322044c255809b0a5a1bb4391871b0eae1ff44cc88ad117e1fec1c787710eba1d64190896d131a31c42f6879f105e19fc29fc13706390e3e6388c348227044c3c589910ed617544ba862b130a0e3c321898918ea180a1c7c78b13221bb45f98721022617544ba84b70a7e18ac4c283af077a0e3c38d806b00d201b42fd85f70d2226342f385ef105e025406184df1e3a395a3f2c1c119a118ae3908e0e8bab0e3c05381130a7e1e2c4c886ed0e421c6c035806900da01442ea85df0bc2178c2f28989105e10d404a852309be0084541862b0049175629f8089011a044c2ea89810a7612841c780a70f1626443768051192a2b44252862b96b6312a1c7c78b13221c8c315895d071e0b3416f896512e20ae419688bc876b1a442fc438f8c56257429f8089011a044c2ea89810e4212ec4ba853b0f162644376873d187a22b40598b5b12ca128c3fd822902260ed41de808d010e2b441c7885f0be10ed61de808d010e0ed420a462b8a7e022404681130baa260439084bb12ea14ec38d80870242046c16680d50c561f944bc84db076a20bc3fdc5ef18f11f963c589910dda1cf44568b5b11b23c4c251462b8a7e022404681130baa26043c589910dda038c4bc8e971bf517fe5a9873c8a8707542a0c6650449044e08982298bc231e2089c78b13221dac376806b00d2013c03689850c5621942f385ef0bda262441787fd011e22b445f8229059a1f9472b81df1002203c4ba8541022514de19182aa82271e2c4c886ed0ffa22b44378bc916b6044c05985368a83150434b8cd48a6f1e2c4c886ed0ffa22b45ad8bc910de044c05a88b3106e245c03e88d10a860efc48a85370ff625822a1cbc10f16264437685ff0bed044e48b807d11a223d425284a70a86150464c40d38226034a407c06d00d601a43f28e57009e21942f781df100217b4417853f0e4212fc04b8c2d1c591606390871b122e01f446886170c320f6c27289790b020f7406c866b1c062582400c9850dda1e2c4c888650bce26243fe88b315c622b45e0876b0c5602340458087077a17dc2fd840b0d1e07044b08c650e251f964c286ed0f16264443285e713121ff44568b5b178217b42f7882f0ed618ac390808d01161f941c784bf077a17dc205868f0e261b34644438f8bda17bc41789850dda1e2c4c885e713121ff44568b5b0fca08a429f876b0e461c84046808b00d601a4027804d00da014464a880f03b60af43ad80210a46200433b867d06a60e3c38a480f8dda1e2c4c887fd115a2d6c3f2853f0ed61c8c0358069009e013403682e30a6e06d415e83531c5a20063908ada8a6f1bb43c589910ffa22cc571808d0116021c256868f100108a64c286ed0f1626442f389890ffa22cc57188ad16b62f042f685ef105e1c8c046808b010e08a429b87e5057606d425685fb0d1e0ef4400c66b082e1fbc38947e58a7e1c84035806900da029c04b80c30a4a25d401280208a6f14fc391872100d601a40368931125a25d40538097004a3422114c9850dda1e2c4c885e713121ff44598ae3106e22b45e48bc1116e17b42f7882f011e19bc0358069009e01b472b81df0a6e1a5c34c8aab12c20b7449c81c10bf603dc1938229074e2bec30e422991a201f44008917045207943f24327864e2c7a114c91700fa23444008c610fca20b4114880e9557022c043806b03fa086a29bc6ed0f1626442f389890ffa22cc57188ad117e2f042f685ef105e023c29f8721122e022c043807d00d601a4468806d19aa12b42fb8c25038606f41de843f12c2086c0f1861d074e2aac63085430a6e25d401084bf012e1492432c76b0c5626143c589910dda263406b8691095918ae4c2878b132202340458087009e014432086430c9226244b085e70bd6315463a8c390e2618ac3148223043e105c0ef8c9505c613ec3ed453f8a7e3222301c78b1322023404580870c82190c389841b0c52262229fc78b13221dac376804f00a221943478c751312180c4c286bd0c8617bc2f68677105e14fc6478c8119ea2e2c66a4c818e420234043806900da01441fa85a9082a14a464a8097097514fe432876b00a2013c63a89890c061af42f685ef105e1e2c4c889850c861a3c2b886ed0e7222b44558bc1117e239c2fb8cd5077a33d467f897912ea388427d853f1301180e04680870bc619743018417083a133c6d04c75809e01442f385df0d7931562f385df18e921966408c550e420234045865d10ca33fc69448659902315432989890cd6258432e89850c821c84046808b1e4626044328d2992ea12dc25f8d970d9a31c438a48658f1626442b886ed00fa01ac03488d100da1ce445688b3115622d45e08b5b15c6239c4438e5d0b6a16e43ad80210b3625e4252843d08c611f609f886508f9218e431847c99ff) (q (ReplayFast.packedGroup 6 0x22b45e489710be6022c04483330efa316c2f983e312e20e0c3bd477d80da01ac0348e57066625a40458089010e013c026839906b22b7c161897903c6086c0da81df119e0ab46508011053e0c740538975027613a473f416192e205844b082ef0efa25a20b0c06d00d601a41578e570fea26443b1875718b205844ba8827115a2f2401289810f5e01f446881c11dba0aa4156862b049602d422087ec8efb1fd44c8806d00d601a41578e5705a625c441388ab153a22b45e4802513021ebc0458089010e1df40da81c112c2086c0f182c3058e0d6406a83991a3e04623bec08b0112021c3f982ad0642029c1cc88c902310586281882711562a744568bc900da01ac03482af1cae1fd44c88971075a25e4080848d162225a40b082ef0efa25820b0c08b0112021c08f812101aa058459d82c4904f01b40358069055e395c3fa8991004a26043d78c5712ba1ce43f4c2af0fea26444b885f3009e1904324896105de1fa464b481d8a060482157c6c112e217cc157480f8be60f8c65147f58fea25d44b8880f0faa332464e480f8fea25d42808bcb12e11fd6360880f13121cac4b8806b00d201b43e58cf718ba354c72b89610ca21d3c0e082cd05e625a44ae8ca1107a32ec54e87f512f1203e035806912e21d5c4ca87cb18ba203c3c1808b011220741d083a306660de240ec2cd05e225a44b08f190c8a2b9a407c971011a022c35f87d516d1200675f8df908351fee1e08d068fd319dc0ef478b891e0082376c1a103b519fe24e849b105d19de0458087044a06841114625844a088c2c2c1a103bd06e6034804d0372004411d8138837301ac027882f026e08f20b0c0a7055603244b24025988e00944ba84fb1d11009601285091e35044e3968b3c81570224043804d0242047c04a80d0804b25740b08113132a16144c887ab13321ea4620806b00d201b431286410cba19ac39f898512c222b461a8bc116b617e42fb88f903720efc1e080ab004a1294010852d111d18960b08113132a16144c887ab133225c40458ea31a9116160b087a916fd12ae046808b0da6334a0b0c95d02c212ac63489908957311c5bf4161988e023404485850ae217640858c470b0a15c404680890bb212ac4b4862512ba22ac4738511153a16cc4c882d902c1161645588e70a6a1892133c49b0e4d059624e8ada82c3245c03e80db1982099c56f816102ca1fa42c246298a66128a312cc470c49028e04d85250e4e0a64051462592f213bc744456b819e0af2089c7cd02250996218852282273a245bf899119e23a242b58cfd02261dec635898502261dec1328e890c4a0c8441e86a101ae0aa2312c08d0112044c2ec8571194a3a222e0c8fb12e115ae35782658eee044e2a484aa81b32a7456f409b813619fc4c480510226036464a808d010e1074312841481370144036867f1312179c2f484350136265408983e30b8226041328571189215aa2e0c67f1312179c089898501ae014406c8c950f16264404d89950dda023404580870b8212b432084170c521f3438b45c18136265408983e30d1e1a4a132c26512ba19fc4c486770b821c8438d8e330f162644089867f131219dc376873d1156239c02880d9192a023404389790ca632cc26145c18cfe26242e0878b13221bb406a80e31d3225e2132c67f1312014408980d9192a1e2c046808701e2143c1f782648cff1bb408989850f16264432187fb0e7222b45e0809b132a0f8c4b887cf0cfd1fee3c589910dda036408989850c861ce44598ae300a2325404680870eeb107420a83db0c3a34b44b447738d1e2ae233fc7770d1e1a8406b85f88cef1e2c4c8809b132a1dcc4b442af87c61f3c5f640d98f1626440898985013626541f186ed0e4201ac034806d01b20ef41d782af0976029c33b85e70bde26244178643017a030c4ae8e5705be1cec4568bc1179217dc347877f06420aaa33bc98d0cee25e433f8113130a1e2c4c880d9055e0234043841b07de262432183db077a1dd444b8bc1108217da3bac113130a1e2c4c8864301362654046808b0bea185c4cc86bf0f6a1c5a33fc67712f21c8404d899502260f8c15784bb01b21e2c4c886ed0e3619041fd8b2909b6025433589610cfe2b84459873b05ba0b843ba89648cff0abc06c83bd0226261404d899507c601a403685f70bf61a3c0e087770efe2ae44b287cd0b5a0ce46bf4677855e03641de878b1322044c4c2809b132a0f8c37683ad13322b2c55c868f18990abe08980d9077a1e2c4c889850136265437682af131a035c315875f15962662315c73915e217ea157c78b1322044c06c84e909f6102c1de8985013626541f186ed0e420234045806b00d201b42f389890ffa190c4568bc10bee1a3c15789990b5e1d840108c7d0e250abe04d8c871329036604d899502260f8c4c28721011a021c03684bf096e0abc2f385ed01b2105c301ce8107e903660898985013626541f18721097e12dc15780d90b031a8434940d980d201ac03686030042026c4ca811307c61c8425f8985096e0abc2f785ed105e030c72b80bd12ba1e2c4c882df014e1bb42f389890ffa22b45e488f5116a2ef445588e711662b8c04a808f0c86245c03e88d1130218ac274897901b215cc2618a91190e160436389988c57180c0898985013626541f18721097e12dc1578c871b79180e04d89950226) (ReplayFast.packedGroup 6 0x198c045808704510406012898100d601a403687b109da395c080895d18ae0b7c4568bc90a82013406680990eae1dcc4cc4541820201f44c2806d00d601a42768e5712ba180c3ad8e37004104060508ccf00fa261408080a10a82072441780bd0112021c40e45418142333c050807d130a022c043854089db01f44c283d500fa261405081d501361e2a080c0a100fa261404d804d00260f3c24887750982040425b84bf09da2124066477580fa26141e780a101361dd4424c1d50f171994306477580fa26141e784910eea12fc25b8013009a352a3bac07d130a0f3c0b080a1013619943068b250a0625746858603804a26043d886030eea230a301c52d004a26043d887570eba1dc430189988eeb2ed462b422983aa31ba0b0c0a100fa261432780251302026c035806900da2a9c58683d504522644281860d16ba0fa43d8895d036a072472b8c41105e315c24988ad17922c5c4b682a119121cbc39340a192c202840b0898900fa26145f58c7882c301f44c28647154e2642050c961004a26040b089910f6202844c4896905ae1cec4598ae30eea326c01289810f6225a416b873b11562a740f5878b12f21cc4644478b87b601f44c2808d010e0f5420a85030c3625723bac16113221dd40508989004a26043d8896112d20b5c39d88b315c601f44c2809b00d601a403687590eb61d7464d8727131a00844b683db05420a7c492882e8eeb01ac034806d091e38b2050c025130205844c887b112c201f44c2806b00d201b44b482d70e7622b445f875713321cbc36987750ee20c843ac875b0eba2634010896d091e20cc05089708eeb1d5c4cc86d300d61e2c3ab89990e5e026c03e89850e4e1dd441ec64b0c6d1dd60d581f881431cbc012898100d60d94150829f01421e9c4178d851545058603e8aa71309044e089875281631f546f8407d8eea05844cc80b10e5201f44ae883d0f762d4241ec07d12ba1434058482789f203ba3bac161133202c4394807d12ba1dd43d989711bba0bcc3f2c50d01551dd6058816113321eec058807d12ba05844cc897105e610da2fec1a303b5170619c877e87c7140c25d40d784761a1a058c5fd132205844cc80d70c822b2c05840d7932205844cc80d7132a0f8c41e89708957125442443e392e205844cc806d00d601a472b8c59004a26044ca87b100fa257421b82ef12c20f8c74f443781160224027804d1e420e8a1f1cbc110ca10da06bc0d713210e3e1748503019219d206bc0d7131205844cc865318c5035e0b08999190e17cc1f1808d010e0e3c45688b317822b8c3bb868f0bee17e41de80d70ee90e3e0b089990b821cfa03ec025130212ac4c4807d15c222cc413899510be26443f2838e90cb058461a899890bf190c3d88738904f01f457088b30956262441389910c86310a413c97102c226643f285f307c61ddc3bd882706421a3c255898900d601a403683431cae23544b082f117851f963d4807d15c222cc255898902c226643fe87bb13211e2e012898100d601a4036853b0a621e2c4ba407d82c2266403e87e518e226540b08999186a379405847e580fa05844cc806b00d201b44b887c30162217c3f28e5690bf01f44ca8161133225c4420c7c3107b22f41968ab0901f1b343e1877d86ca1e823b9c75d12da01b403580691cae029c73782ab0642337c18c460392da0c8440789708bfb0584639407d80fa12ac0b089990f6a17cc1f187770d1e321c4c485fd01ae14044c886430bf117f62fe816113321ed42f983e30eee1a3c4c4808d010e331c20e8b2513220ef468a85f68bfb17cc1f181611332321c3be87b50eee1a3c046808700da19042fc85f701ae0ef4301841480fb17cc03e83e312ea05844cc807d095626242fe89910c86321c04680870ee617e42fb80d7077a10743358961184a25943f489708ee705843b989988bfb05844cc8c870bfa20b63338cc680fb05844cc899500fa1eec1c7c667016305844cc85f3011a022c38b86cd187101f64ba8161133226441c7802513021ec425589890ffa22b445f8b5b0c8614ec03e88d10bf217dc3b883c1048e1d742528c4f01620ca2413c97100d601a4036834312d20b4472b47e98f722fb21d9c3db004a2604035806900da25e41fa84c307660ec465b44ab8ca612aa360c499092e20ba255c4ab0d8205844cc872f01e217cc36980250136023404380510c6a2f641f4850f07b210723bec4910792209a360c4ab13221fa40b0899912d21b043be861f02c22664360808d01161cfc39e86410f522c8a255c16109562662413c4b71b2e12fa255c7bb0955203e3e18ab08feb195411147e9813605844cc81e3055d1b0616a82d912e225847738990855f1cbc3698bf882c317cc045808700d601a4027806d0fea26441578e57104e22b44558bc9153a058432086490c861fa44b0898912d2257462086c10552328419089750efa0b14163835906ba078c4b6821f03be233c14f83168efb035406d8b3f12f11b060b087e912ba25a43fa89910c86262432489610c82209c4558a9d013602340458087036a325c10f81e318f6036c4bc8bd907de1b2c06b841a82c31b043fa899100da01ac03482af1cae00944c087af0f061df4742896d12c205844ae82df12e20ccc4078edc8efb1d8c4b686c100da01ac03482af1cae1fd44c8816112ba0b7c41388ab153a)))) (q (q (ReplayFast.packedGroup 6 0x20762958523029604e23f4c0590add1f9604e81388f2300940058e1c8f17211c516853314951dce1a8852b0a46052c3a4c4530add1d1e2d186e30f3d1b0637287a08d370094006800f001622e234ac3f50cff106420d844d07b118f602082248c73010411142a784fa01460128050803b0a9c00e45d58d2a3b121d6c71b075915a6012814700bd12be25786388acb159402d8568803b007434d401f803e24522a1c031152114d616e8edc89db0b4462244d38102339a266c9031c090f5e35883d6886f191447c43b388ee36ba1d6c7211b8d08a63228e5c84031b5c77941ab8e6638ca0b0c5eb1b69044e2f78f1082171b7454f403d8e5200f2080c2751c7102ae0d78cbe8147068c64f40a1813a3aaa04dc5e71b810236012800d0016003c43d408b804a32ba044cbfd00d901f61f68daa80db0094005800f001a2502035c0bd014901a60128bd280a30034706404f8a7634143a0404d904221c2012c06d00d601a40268e57004a013c114895c809f0094166807d130a01444c886610a1a044a012c06d00d601a40268e5700fa26140288991154e25d43308971004a260404d804f05e6257405980a3132a028429d868f0c1618240da83bd16be3282043c3330ef5013e043807d130a01444c8866112e2022c044804f132a1f2c3a383330745013e036806b00d2013472b807d130a2a9c4ba86610136013c050863d0d1e21c43058b71036a0764650801101562572043c07d130a01444c88aa712ea25c4178808b0cc2021c11281b500da01ac034804d1cae00944c0810b1aa61cac3e5891d132a257429d8c3680a301f44c2810112c219944b8808d00a22652085c07d130a1994045808700d613b2046c0a10d1e01f44c28665011a022c38c87c3191104063b980a3132a00944c080a10d1e04044ba853b0f6201f44c2809b0c120ef4682806d00d601a40268de91cad040603e898501362f8a051c77312e20146046808b04021f3c38c404d80a226440268161009a0b3403e89850116021c2a14051809a0b3403e8985004a260404d810b0cc232c44bc897119ee2654050863d0d1e219c30588e7039e014403e8985009a0b3465889790cc2023404384c307b60402026c07d130a25c40268cf70cc20b9c4ca80a30e561d3c3df8c88814701f44c2804d12e20b9c658897919ee2654330863d10ce239c051809b01421a3c304808d010e01b46fc81018836143429a40a380fa26140268661013625c467b899501421a3c30581cf05ce32c44bc810b004a2604028c57918ee028a026c07d130a19744c8897100fa26140128981099a25e402689990f5e0eb421b83d5079625d40d5850f185220bc172873d039e2dec33f404d932201f44c2809b076625c402687e9132a18f45bd8100809b01f44c283d5077a009402680510baa15ba0d5c99112f225c401289810112021c3d783ad0e7a143c45582e50176239c0d58118899b01f44c280251302026c046808b099a0f2c61484d30e4e1cc43998969133226243d7873d11662b8c1008eb712c2191c0f587490e25134e03e89850136134a266c09b011a021c266460386ba0b0a269c6c1039e180a266c41d082e134c26683e71a4d18f6050868f00fa261404d86090c7a0f544ba47758da638223b9c07d0cba261233fc07d130a026c3068e93057518f603e8985004a260404d80a10a761a3c31e84a28cef0a7c39346038402182a2eac52d0baa375c68289748a832d6c251443780fa261404d83b384021822051c025130201ac034806d0ae215cc010867f01450c5600880cc840301f44c2868f0d5e2654050c97101421d5c42089988373196c598416184022582080c0251dc22602050c10102c20b34036806b00d2395c050896905a21f944ae41ab81aa390a0b0c06d00d601a472b8c591321040608089910eba25b40d5806d00d601a472b80a112ea1dac4388b710eae25c44cc81610f7e2584558843706420bcc619895c835704044c8806d00d601a472b80a112ea00944c0853b0ed625c43ab89990f7e10dc1798c50820322f401289810f62040405089750a760144026876b0ade01f44c2806b00d201b43ab87590eb63b844cc898d004222b445f877112e20c841b28ab106320c5c11d81b90cfe10c4419878d0a4504060508975004a260429d8051009a1dac2b7809b00d601a40368725020226443d881ab1cae1d744b6829f054220bc4b482d30e7a22b44558b5b11ce1d6c3ab875900422664251898d0862148c1de83bb0b3636141d941ab853222f2080c101054222f2080c07d130a196c080871f166225c2080c101004a260405089750a7601f44c2809b00d601a40368e57190a06ac4ae80b3062a18341de8b5f01360404642807d130a25840d5895d014225d4036806b00d2395c18a860d18660c8c4b6829f079620ba18ac07d15ed06ae050897105e602ae02680d10112021c03480aa820302844ba802500a201343b5856f00fa261433181ab020220ba114c2d112d1058611487bf05e210da055c0ab104e0462080c06d00d601a41148e570e3e1c9401289810a7601f44c2809b0eae1d643ad875d13322634010896d0862363c2918969062a15c42cd868d12f21e447688d4d05ea2572050c07d130a04044c880a100d6198c0b0808b010e320c276c2230cee07f20d5c07d130a022c04381c90356087a114c07d130a) (q (ReplayFast.packedGroup 6 0x27926d7ca81148e15e45304d4d9a9a28fa6cbc5eb152d363e0fd81b29b0b1d5c6bfc75914f535ee53181871471358e29d8d069aa729142bc8a5e9a9b15e452c4d3b8a762962623cd370842311a69bc527060e1dfa373c72f0dcd34d6291848f07b211341fd84789a671ccc2704d2d8016003c696875d107534b60a5805b17f21d5c5968365011534a655a82c29a4f017c2148b7a9a3f0a6434386a3155a23ee0bf88fa9a2b05d40b7831e9a1705bc04e80ee9a13016c02e835491a31f644684b538c8618645a9873a84cb126c1324ca583aa0b8c15f4b2d801a32923fac2950fe91e1e0f588b315c6186423088ab153a1e1c16382c311320f140b18b2c99ff123c76488b10a5133f638a870f04da093432f829699ef3b3c5114cf5878e105c22283ba99e3017c63b84e290df071c4374c0189163002673c4fb199d338e36e87a699bf1c8c15d4cd58bce1b745ec4cd383a20afa415c82b115532261f78c8899a316942d180509893177c6244ccf8bbe19344ae4ae98db62ba265fc4bd197a033265dc2890435129e71d84a6995f328c6574cb7854e18ea659cdb9073d32c6138871498871ddc6218e9a995f05e423b827f194b002c00788a2994711dc0bc827f0019328636a86d70f21327e38b870f04b20a5a643c6d3190d3276218898c99330fc41f9800b0071325e007800b001a005a647c5eb0bd200d2644c659095d13fe27f85570975321e3e187a4922f163448b41c39da23284276853b0a7a14e40e187ec990b190c169873e99071a2434281b10479320632a8eda98fb0da43d048d391a61ce2271c0c50571137626e84e298f7017c63cc70b0dfe098263bc341067e017a639cc730a4931d62478c2d18e7148c097842900bd040648c810098e31f5466449a586762692637c9a305b227aa635c5dd1d6a174a634c7670eca2812632c5011059318e0e4860c98bb1dec3bb8c438d6a2f3a246c48d091e28ec6218769140531663e1871d18b21b6c36c800d06d23baa62dc043082908de11b800c98b31c7477487a102f216541b3800c98ab1ba43d04c5186620cbc02f4c498c9a0222623c77f188b0cf419d805e988712346218a49091e1d8451d4c43891a310c52387b518822cfc19d8b6698871234247875b147531063da8bdc98730adc3a582bc97d71f345f54c35862625c2615c2cd057626ca614cc290bda17bc42b4c298d0a1a2c13c86cf154d307605e83e2982730444e1864714c930463218649138930365358649139500960128efc97fb009477f4bf9804a3c025f9c0251e112fbe0128f0e97d7009477d4bdd804a3bda5e9c0251e1524060128900800b00940024743804a1d0a5e7c02519c52e660128b9897970094709497d804a25f25b5c02516d52f0e0128d368fc300943f04b91804a30325c5c0251b652dfe0128dc496f700946d8400d804a0032005c0250015003e012800e96d300946b14b67804a34d25afc02517dd2d660128d3296a3009469d4aad804a2ab2457c025115d2cfe0128c2a967b009460e4b3b804a2f72597c02517212c960128c10964700945b34b11804a304a561c02515852c260128b08808700940214793804a1e4a02fc02500bd2aee0128aba959300945644b0d863a0c5c0b88bce9617190c0e185f904960aa257fc6530daa0fb42574afb804a0144005800f001a00e42574af78c8617da573c6a10d112b6e01285510a9a017a09fc0c9027d2b4612d81de959700946718779158b097415e4ab1804a003c7264aab804a167c2d08b5891bf00940ea8eb70c1a115478448258e361c744ae40e9804a164446f8cf906da1e4c68184e3093203a240bc7d3199105fe0128f0c827f009476182bb1616096c0ab835281e703141728d80816f12942dc8e49027e03cc0bf80b7102e2092355c0250d561a1a430c4db09ca13dc07446ef8dde2182553c025001e393a551c02519c61abc69e4a9f88e2125429584ab0a46052c3f24a91812a03a2428c17915fd090e16781eb0c8a07042fd888b11262c3c54e883916e2186430e82c3058e03dc10282a9055a11840b18243028220244284a838e3e1c8c31d8d8304fa07e2516c01300220f6402e81de8ab71ebc3154557804a155c2ad805e939f153429449b5932a127424d899991721d5c451499593222a043ad8a5693231d5c3b08a54931b1a2c342827904792626075817a930b0094006800b001e20ea4bac68512ea1a224c0c71b0f321a124bcc0250d9a36c434487a112eb17bc4b8c277047925b601285530aaa338c709434b804a0d2c3bb496982aa0ae24b2ced714f9258601286af1a7a2daa4aec02507aa383c304860d197a115c12e805e924b0bc43ea88e4923b11b41d88432885b0054216823e922f0094214805f0a9604a429249158cb22cba486c2a1053e2202481c6e90f4d1f960b787e491f704bc18e48f98cd6106a47ac66b1b9118e6335863891ab0b644e748d18322176a464c2870e29230e14983a2917b0094388870f052612246998b670f01039e073806e912f05d405248019002009410c804285eb0bd433a42cb86ba0b2a447c24d052d21c601285c7031e2ab438a486f83e60882432c25b062d21260128431085204bc09b805f158a01c2423c0250cce122c28388e10ba60bcc17880431d7e106c1d48c1a9083112421a482f941207044db48279af626d2410c17506dd) (ReplayFast.packedGroup 6 0x1a6c3498c3112923bec726848f152a003c0058859077a3ccc3ce87950b16101c20583d109763cd479bc667114d3cd60078ead001619043d8862b0cd6215c0e08e570196017c74e808a9e67123c2928ec51c9139363498c3112923bec247807904fe3a6c546871b00e2102c1fd840709763b1404a8c2d165239342d7827104fe3a241b84f318c563cbe504876314d925261a88e371e5a25246c78523076611dc64a805d12e925261a88949001e14a41ec872100ba2632796c27f1b9625d2795c1651e4a148a794c00b08de31fe24e8c7e9e4f31dc3f5c29d0fd53c6e53c89fb14e616fc4e54e2990da1624596800f00163c6c34d4c318cba30c24f7ce9d00bd26f64f78e291379235e63b82bc8037006c46b4f11893612744604f0180f20dba618cc311e0233fc183877f1e220d9473d4f1198623c043498cff026e3c9477d8f1106ee0f240384f1186d63c42792c8b1075601ca417c82f13a13c8e4fe82d313cd3c866728ade9e3f22cc39c8a229b831eac6e04f1385d20ae2780cc3119fe05c4762848f1c9134de385866b0f8607741a78260986330c41a88f131a6e1ddc3ca8f011c6e1f3c1bb4f1d83ba0982789c69318623c047898e7a9e371eac4534f1995e23652789c3511c6e0d94788cf0b01153c0661883510d260dac77f8529060e1dfc73d4e0f950a288a618c3511c6e1a4c7078c3106f20d4471b8f0b12923c042934c3186a238dc320837906a23c2c1de894918613c2e2cf85231b1f126c24e80729863363c293800f00161a6c2c588c71d5a222442c853b186236524a4c00f001625241ec4e0f880e09fc1388e0f1e163c3e3e787149e1b32b43bf4f0b86a21a4c77f8e0f0a463c041b84f099e121d8c3af8a0c9e13284c3b38a7a9e031e543bb4e0f86a21a4c77f85291c1e148a762c0971b8936a66d48a110ece29e2707c075081a102c77f827104fe01e420383fb0e2a1ea43ca866b0cce39747848e891c3a0e241be85af1e02138438f8ec51c263a1470789d09e03027478080a09e131e541b84f019b8a048277fc49b093a01c277ece8513fd3b161de8641080e387415b81b51d8a3b9e3158e969d6b113438a474b80b601741a946938e961a4c77d800d1dce3ad2775c1cb04c13ad6775869319fe0c1c3bf874b1df63ad2775c74b0d263bec775800c9df705e40b88c2c9dd73b9c7754ef7831e017a779c62b14d93bae03a8693091e004420584bb1b8a33fa773c5ef1d351a4e32e86929d8708d40d94e7f86d60db400646938d261d2c00a83d906a201747618179001a0dac11a8069053e3b242e08ecf1cfe06ca76ecc6f0e753b3e390877f060e14a2764c1131cf53b16536862b14fd3b0e0898d370a4e04d475ac00d06d639ea74bc75f14cd39ee6c28e968d27005400886930e4218041ec835100b639ec29146938cba1a4a755ce851c66283a751cd890ec6284274fc99b1cd6267a74dc27f04ee1a1a727c9cd14fe279c16e89cd14ea29fc73589fc8d271d2c203801507b20d4471b805b0022003409c827f0a4e1a147278529092a16bc3498d891d2f37ec5404e938b5e3a263ec87149cff19ac0f04e5d9b6629fa727c0110272149c0068e4d84e209fc3ca87149c6f05e40b885269c1f1d8c50889b71412383c5064dc5828e04e2436cdc514fe38dc540474b90da123c3a5807700223b2409c81471c93102c25d48ed91da1ce2721c4951a0538ee591877e9c73102c1fd84da9c6f1ec4531486d8cba199c4364d3b9a7628ba436c74b00ee004400a83d900b604e44364d8f8b3e149a436c3d900ba016c1a8807900ee0ef43208e0306ea149c294858908ee1c846938b111bf6311a3a5c079053e21b476483130e961794302865f0c96363a3a5c6670e9536662fd8d9513c231ee0e089c68e9721b476483070efe31ec23781130c820ef43a585891b3138ce4d9873a9bf71d5c6fd4e1d87060dfc38a4dc59c1a371453e4e0d8f561ebc5304cf785ca3b0a63dc86d1d920c1c3bf874b025e0c4c24786410a461084217846500be102c3358cf70ba61ea463d81cb1c1a384e53f89cd14f62a0453689e71c1f1a4429a4cf7877a1dfc6cc496599ee25926cccd991c1b36146fdc75f14f137766ca8a209b8f1d7c5104d9994fe2a0453187b10e722bc46cc4db38ebe29da3a5cec9025e123c03b80150b3e380c210846d08ca102c206866b1a061d2c5f7c7c10ba51d2e02f8365032e12ec3a584f11cde072c5f7486d8cce197443647419ba21d02623ca7f150228e453187b11ac521b614f8079002a0ef41ec835100b6017422681130ca619ac43687211c06311c2c484770a3e36cc0f081a30b820c741968dbc9b670a7c1808079002237743bf8db31b8d377614f83051b1d34d66ee89e6988f00541a88e030c820ef41ec805b089a194c335886d0e42044c2058c470a4e34d418986f50ba638340da8de91b0a37ea706c29f1c0b01e46c74db59b6a2a02701c59f0db234d2436c1130a52148c18385990b3e21b26fdca7d14d6156c5304de994c629fc5408a6d0f6218aa6f2ca71138a375c5324ddd94fe27345368dd7838218aa436c29f060200443bf8dc70e6a21b46d94dc79b0a36c26e2c7ad14bd370653b8d9514d136f614b87db0e2936d65318a7f139a29b46ce89e70f6214d26d9c07900ee0af40678b8106ed36c65358953132629cc4e589fb0486))) (q (ReplayFast.packedGroup 6 0x17c44588551096a14ac6858ee71de6059c1d08cd705f93bce00581389dcf31dc67b8d51073d384e2c587c10ba62a362a28c1a8e172a3451245f18a463ccc03b88b0836317c40d8800d035a1b6c3d0870b050134ee5108ae1196329a45178d3b1a0d2a363ac8a2081b3199c06c49c385323d2a181c27704e2098206cc0d907960c0a1b8c3af0756126c3458e9b151a0c4c295817906e10c4639984da81b30c0c1e480d8850727d416989dc81b30c0c1d783ab01b20a0c1888ac313862a46119868a93870c4406c82831586101c18183a90756126c1de89c316220cec548864106ee09dc1388cb104c21ea40da8a231dce3bca188c65301b20c0c1d583a9080e2a4420583af0936384c3b9852b06262aa418848219b7e3c743d588209e3b0dd451c4e9788f2003a188c3110e4e39744688f470e6939766e38a269c27036418183ab0752101c54883af02f239ec74d8a8d0d9e003a548c36b06da003c2cf86d908f10c0e3358302938705e454843039e6a0f541418f350a9e15144e1886d15b612d406c8453077a1904329830306c20d8c19782931c260a647a24e13860236c4709823302423c72709ce5d1c2638cc74b88ad178236627a3c0a109b90c0e14184530ca6101c1fd89c31e6a2b6c2a784b50a8a123c20580d9077a19043ed8cb11e8e3d2439a837702ea04d40bc8a911e821c9c1818f4b853e07727a0c7230bde3d02181c2330e4e1a1c37c83029e930ddc0ba817909b93d1e2a7854510da2b6c14c817f1e8b0c1c0da824f03960c7409b8f3d90b218ac4534a6594ca28924e1cf3507aa0a0c79a854501b20d942a8836d032e0dac56d854f096a102c2298359077a0fec2068e431e7a096c127866b13860a6415c831d05fe342c66b4f3d86da0d941b58359060e270a55bc59f0dc62ada4e1c3010c82194c3358db114ca3a7c4e1823302421b34344842f001602345538ee31cd6229a532ca230f62286a4e1ce9f14461ce44568bc11b3227d45328e6b1385390e2cd8e42860f0a641834f3585063aae32e8c1a9c9f0c4c295430f82ea1e42181c30f060609822d5c7350b551e7628b879d0d0930c624d8c309a831d7434d4caf85ae39aa2d5c7270b560a740374c31802610c46184b258f962c92652ce8514252bbe2a5805e92b3283c4f18323095120861ba8a36895328d44e489ad13c602cc16d84a88cfb341c51b455b82aa055c15e43b380ee3cd21c4ca0301b626821c0cc771949036632e80d886f30e041c185da86eb2bbc251437188ee003a06cc3750506036428b8f2d02f20dc456d840702f20de40bc87950f3a3a741b7437188a6306c64a80150766003a06ccf3d06ea0a0c1de840b081a101c65784b50792208406c4121846200342f78d4081b3153c2a2848f06b2190433386530cd621b439a81210da20de40ba816b02e2046c295867d12b23a147558a0313d2268450788ab05b20362090c3710a8a153c4368adb091e0d647138e9d1c3a0e240908f4500de24c47428e4f1412281c507882f0ab53d161bc8e9b1e5a01c407687230a3602924acc9590b5601ba7a1c32313a53d06052806e90430a0c1ba8407081a102c79e8453077a1b3454683d9091e12d42a78adb1c4e2084413c7c31d392086366878f0ca619ac1ac86411e820dbc410816b02e2046c17f806f014a24c438f879f0f523a7c4138f3e9d3f37445114827943e2874511873b0c563a7c45688ab105e2f2454e882715be26f27a0c66b0ca61b341ac827704e23a6c38a85ef0f5201c469b8931059a3cfc3ae89e91416283c73589b69e7f27ec5398a7d1cd6272a79ec3fb092a3cf4398859b0816136a79ec37505063cf40bc85171e5a0de279ec49506ea0fec20584db09ba1c6c0ba8e9b06f13ce663b82b886eb0a0c1ba854f1b5132c613f8cb09e6f387415c4f3580f20de278fc69b15563136007800d00163ab444488590f621a446264efb8f861b6474e4ae19e3e2b846ca4a9180ee05c4458852a86eb0a0c1a884071836004c24d86931b5214ac548817915863bec007837508ee3c3e1498f0e9df709fc1388f0f06e13b3e39f88ad17822d6c2fd84a3145d39f65178d0714d122464488ae116c622cc39c84a3146932be60d849b06a2004c618c6930a552a460bc87950f3a167c658800e8d27052c0b8813886fb1be413042838cba0a0a183c17f05790a0e1be8283091e1a4c3bf833b067a0c1c73e805e8d2730c41418efb06fa32bc5488f290d260f244cc4c3185063bec1be8caf15223ca42478c310d260ef43ca879d0b3e162c5468f3b080e10a420587771e6e1a6c42c8f3509752a4665782831df6123c1be830118621a4c1de807904fe0d841b582771d361b8479c8f3b0e361c8c09b8429063a102c1fd8407183a05fc25d8a9101822ca402f85af067631ac33387a90c8219ac6d887571a6932be1418efb06fa30c4349826502ca30b4183877f195e228c03880731c9b1d5c34d4caf8d2630c41be816504ca0d94460428386fa30c434983511c6e31fc7268f391e761e746578477001e0a0c767868b060a1dfa79dc6850d121c8418985289e7309fc54680709c9b148c293872106261a2a1bec65d06f9359e24e8d67001525260b8806f093a14921becc310d26252477d8e4d1e721dfc3bb8f3306fa1e541ba4f399c9a1a4c61889491df60de472686931862252477d848f152a) (q (ReplayFast.packedGroup 6 0xa641de83d102fe017c18b8cb5045e08cc1158135114e22e40398c4c9d572fbc0d8848f0976030c06580990b8203641de864107aa0f4414c817f00be0c5c1178233114e216445c88a910f6222478c885e97df06c404c85c101b2123c25d80cb0532101c1e88bef02fe017c18b82331cf506c6755840b0cce06c2761c53b146506c6329809901b23c943208ec303623b22788c75914493b262e083bd18fe358c2e08ec89c0700345c08db704de1c520d8c65d01b202647928641077a170463f8ec31ac6044c20382991c0624240068235062e0cb45328f110a463dac0da8f690e3606c27b5ccb10bf618ac4488a3514fa14ec52f4f69801a1b6c14c8b8104de1c547b3c78d0e4d32c66588a6a9ac7229c03888b900e601bc45487b11ac53b0e04c85c1080e03647928c7f17de39ec089899897033b0c006456b85320cb45c0856a9e23190438e8f110052167c28f8ad51ac52fbe2c58bee9ecb1b346934f258532111c1a8817f0c0a0c5c65a8307026e15a4119822f1e49364603c8d909ec7123c41384ba9ec3123c4138cff116201dc76240998cce02626d6cdad146128a65148a469b5b36b45394f5f857a0adc17680ce86e71ca43de83729ebb341c50a4f5b8eba27fa799c29d1e653d6615d838b05793d5e5088a070a7628020b7c17702dd354e6a98a7e82df05bc2934cfd99fa1a1a7a7c0c709fd01562178054850b0a141304053885e014a7a5c5250a52167c4584f478eba280a484c5a100ee0364014871d1212149422388b10d9a3d427a0c82f00bd3cf636687a49a5705246954f3385f20a6c4604d6395620034756869b1ac6231a798c7b10d3530be0a98c2e9e4f02fc46b4ef780b204b4038823c9dd737844bf4a29947a14ec51442b18562148a736c39b073e0bbc6a84e39916205b42cf87a48133197404c414391da050c683416180da05844a04095812a00d26f4c2ff125936b629d8a5a99c71a1413c868a99af0b4c16f899e962b1b946e54a0999ae04741778196905f1b9411686868be31cbc67145ab8f4e148c0b6c47111610276390848f1bbe0d446c5409981323cd455c8b111df902662f883bd0c820264390848f18360f641a8805d0d0a1a2c6c5898d0d9a1b3c11b809d0b1a3d1a04ecea3188d02662f880d9077a190404c8f4b013a114c2058c1b096a2b6c54683fb0cd60a4c4368653105e31dc5048b150dea0e7c604816d02ce3d0426e85aa962b20bc713806f1e4e06d46f44a0988a631dc3298c1b15b60a4c3358a8d0be2036450486f5073e0e6c1728bf69413114c63b8c1b15b612d41de86411c4e282421785170a362c5434382610e361c8c0da8e3919ee03b40528f3c962b31dc116824f00162cb40468985057e229c42b82cd1cda22ea504cdcb0d1236b405188d6813b3d2c04c85f1077a190404e8e7308520d44335840b0ca6282437c8681105e12ec06580c318ee017c775806e941317c404e8e730ca6102c214866b06a202641de8641097620bc06580c31e9d20be7428a0f141226dc4178a1113a2282c50982dd162937a64368de91e623c8204ec0990be2027436886cf1d462cb2447c2d71dc502762f8840707f6102c7a58099013a0f4479984bb104e10bc749888f0d0e1c6c7aa85af0fb2227c74e8ef69eab138404a8da4911f12ec413842f1d26223c1168f539d0a2612749c5ef046e1a1a04ec3d906a2016c02e85230a521a143448d9b013a1c6c2f7823d09c201e41468e92962b2adc58a4dbd8bde08c4345474b9ce610a403a8f51185a05dc2c680a50e9636f27a8c12902663d3e3a5805e9e97026469b4f499d0a3d0e6c48a109a6f3a8c5134ab795e2394a4acc9390d35223e02f823d018201c2413c5231e9214a204cc5f10d9a026460d8adb080e209c2f8809907f6101c55b86cd18362b6c713866b151a12d45328a25111e168449a85170e461a246e5824f04a20af449c488f8be2036432986cd18362b6c33584b5077a1904014871b0e3e1a1c1278251057a223c511493980162a9c4c28ab11cae21647a18e16813317c436680d9152a101c04c87c30f4a1e8474e87150b421c6c1468687001a08f2447c9b31c6622b45e08bc9111e28244db882f1ca6282a447ca1d137224e44e940998cd6101c20585f10d9a026438d86850d0e10a41a884bb12b21e3438a826d111d25662928f330ad2025c3a5ce2700dd026620580d90be21b343d0874b0e46362c3438351035e12ec04c88c08e9703642f880290b4215c436687a10cd6102c2038e13144a0fec721840d0e4e17bc7a58ec70e960be4278895907a212ec02f8ec51a6e1a0c2944959877a3d3c52f8a350a7625627a7ce9f14ca1cf445688b517922ef400d89d30eba3ac44b58a09140627a44d081c314011d2e3a584bb018623023a5c3d906a201743a5852903b63d3676282bc9e97016c1ec84bb018223022f8c5f11e113d260b98ec49e431d8c5074de39bc628421aeca1114fa27ec52389af06ba36fc7904f478816101c2e94d3b9ba2288439d88ad178228746ca8a248be303641de86410be21c7424780291836162c55c8ee70db61e843d487c31a7628927a2c1c113c917c62f88ab91e6b153c60d45f18816101c70980d9077a190438587c30be23b9c36d8f1f851a1c52773c59f0b423c7a2f8c7c308160fec721866b081a1dcc01487a507a21c7c36d86d90df2) (ReplayFast.packedGroup 6 0xa841de864107aa0242486c29f045e0c7a048c0711dce0242440c01b01b202640d885170a5a0ef43208881160a1c8c150890d1e0e1a2c45382d304662b6c1ba88c6960b114c28c8bf90a2a0c7c0ce823315b6306a575c5990b3a003a570c5890b1a003a56acec314b92ade14c832d05ce266618b826d07350a16628828500bd06b67428a108037199c00d83ab093606b4291474b995a3d320d6c01b0756126c00981ad0e9614a47398f0c8e9726640d6801b0756126c00980d90a5239cc6cd8cad0e860514436874b12c927563978c54933326642cf84070036126c1d58e73001e0ebc02a85ab07962752534cae1144127561de864113aa29f453b8ae114d127561de86410e7222b45e08a251bba28724ccc01b035a0eac1d780551e111d2e3ec8589073e0a34007461b94460c2e51387af143506b60d68c41061518164ea81c113750c2e00d83ab035a0ebc02a830b06663972185c77f035b006c1d5849b0a5204bc739830b0c0a1d0c00a83c71c521ea44b2828d035a036402f8c510c3619ac3a546058e86005430283cd0c36017a3a1c59f0b16003c53284070b55186e4b28e2918a20a12185c01b09360eac294812f0e86162c739859f001e101c185416f8e7222b44558bc1153a05bc51f89f50c3626a2419c74b18f10c2e41983af077a19041e48f6b036a0f1c36d805f04560a1c38a82610f1a0c2c3934833879a017c11586050db60a1c38a82610f1a0c2c0ce474b93860c5a142c22b05091d0e00d83ab075e015473d46019982268a223c46908ee1c520d6c22b04f23ad402f4055893639cc02a8ce3001d0676300872681571ca43dd8d0e812336946c6401b8cce02440d6801b013203643a580ab0a4a31cc0ce830d065e18ac4b240ab81b2026400d81ad01221d2c3d488810156111c63f85291ce601c418686890eee1b3471444478f52111c1a8874318a225942c58a648157036404c801b035a02443a587a90c021ddc055883312ca111c628474b8f52266c3c0874b02ca31cc45388b904661eac31588a28e97266c3a58c7f1ce6229c45c80710f6238a42c588a88e97266c3d4852106320c6c15082390d0201bc56b8e28812319ac4cc80d9013206b404888810cba194c00d81b10c82101c3a5488182261484183474b86421d2c5528c7f114e220442b885903821fcc45d4aa58e461484691474b877a20cc2238351188a1d2c366837d0d0e23b4119833100bd1d2e419852112120c7c11982390d02017c198815311da1d2c7944999835a026406c899b0cd626624cdc29f15d5266632e8091035a02640d880d9077a19044cc8723062e0c644288683026e30a445388811bae21624ccc6530cba0fec2058091035a006c04c81b101b219043bf83bd13321b341be868511da14843e18ad693330ef44cc84470a420d4418c831b09761c7c15082331eaa3634476805f031e227a4cccc7f133124261508998906714a4186868a8157006c300805501321b342d0837d0d0e3a4c2038071015608cc4198d270f1a0cc467e4307853e0c1a1bec5a1054204dc0048f28812319ac04881b1035a026400d8c730466149409a8523085e194c06c83bd0c82242418b883f13860df2484c165160a0cbc12d88ed0bde2dfc6db800c91db229c440885910f6215c3a081c1156d18ae3668f02812302640d6801b18e608cc30086870c0a0df40d680990036148c2178525026a31cc11986010d0e0a9c3028165160a0cbc04888c0835b06b43d487770c55219614b8714835b19ac0d6865d036219041de8d351b661a463af8a6713c2375c4e3462b835a39ea21ccd3b144506b6335809900361a4432e865303620364320840b080e10e455c8e131e9604bc14f83bd1dce1b6c11a83170b560d5c14382810e2a06b47b345ab8db61f0c78f443981320a7c00d80d90b5610e438d822f10ca18aa3ffca770eb229f2348c01b01323cac7088c7f11121a443af88a28d23026400d865d1e56384463f8071077a19042c58ab91dcd18ae04c801b053e1c9c484862b0b3e1e342038e028c570a7c2918439116208bc70244398a4614942238397825e017a124c135063d067600d809918e60cec3bf416f8c5617dc3488bee828729dc53389e1138e27dc0e087f2813b11cc23b863e812308bc0d9401b8cce127424a848f013206c41de86410cba0f64203835107f6016c02e843908161034068865315aa1ddc3bf87a906420ccc55c809d0cd62fac37a81e11d9206743ff8dd10e7222b445588b51782239c5de8887072e04d40b785270ae23b1c775811b0036287450a8a1f142e18ac2fb814311da3a1c26184c5049202441ee8aa4872f123c3ff849d01a2065c1cb47ff9b6634d21cbcd35072e1d7c4f04397891e125439c88b315c622b45ad88ab1bca1ffc23c839701aa046c50e8a151ac6319c0e0899a8fff1c943908b8103c628746b187ff18f53b26453888110b2375c42b4d638c561fcc4fa4ad5891e19741a8809901b22b546b181131369358e06c80990cba2b5473d4bef9e8a272a56ac48f08160f6402e805b080e1274392871d0e420ef43208e1300523d946b1851f15aa3b9a1cbc57111ce1314521875f14910c1e11d831e8363026406c829903622fbc22984b515b605fc1cb830697df199c2058bee9d570a641968cf697df02642e081b1091e036432084bb0196030c5f78eab0c96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x380a1e2c17f0532081618c81e9862e04bc6e0400183ca36541028d351c4a19040f480010e7507a616b8b1113d5000670a8001162225ba000c64111662b8c0f48da5115a2f042c08001037e394c1df8e3f0af215f42bf880d16560f143c28616800319042c080011c7d36ce3b18eae840b0814490c75714e510de351801b1b65081610282458eae272a102c6410e7238146ca820505ae1d5c4fd42058c8222cc4568bc1106e1d5c4c98a3714c2000421b81bf048a08140f589fa815b17b4490400191662b8c0f48da5115a2f045f38b5b0af215f42bf80ad00022032702c6410e72122c6ca857103ca22b44598bc115c600146d98e038eae28946f2c6411bc61b1e35f8c5313f507a60f486c70c31110e22185f69bc7122c3ec8dd70d4a3a726ebc05f031e1fa26e0c23300bd36de1198e27155222ea6d9c6a30852151c22c4da5806200bc30e4d958cba20146a74d63958631ca2c0c5490b01353e3ab8a6a998710a422c40019656000228ac48f09f61452002c641077a330c0024d3b849e17f20f2c75f1cf62c4451040ad8afe02b2000c00103ca0f1430e4c4387821a5c2fb489d8a921f3462148059622287234ec2dd0d3a227440280b5055934d65888a1e9a4f151477a4d239a9e17d2688c1c10769342e06a80fa99fb0f9c01c4cf181862152658c1d715861dfa63dc2cd18f636fa64ac0770b1a2c72543c503150d31ee06282be950f123c5434c6789ca100c26f4c55829614aa410c48f01962082623c9cb14e6046c4fd8de311360b5c0f5884f058530a66288c290cf610c40ce831d0a7e0d6414f8098985314a4392831d047626d25c0cc730a4e1c94582c67b06392c061978253062d0bf61cd839f03160bf2579c0c505fd2bbe56d8c2c95d710d463f4ab1825e0d5a538cf2902c929a636d828d050126361b5836512130db4045440d881a3c2a476c59f15e5238e18c85190051232636c871491231b643d2488180162302419c29f063e0a0409a800c8a7f0a8429f482195b612fa403c0950979200e09b81651d760c642958adb0ee6055c224856e8fd31dcc2ebc5d9081e175a3f2c2e519e11f860058ab085471b4415147738a8e2bba3a1c42f0d9e1a12302c361100514562a284b689530b844d7442b9d762b6a0dbc1b703ca201a206c42b00e5101e215800e87f701743f44351938229742df89f2850b32d418e8277047d046e3d58f1a81b3096c1ab4099917621ec4538caf10ad014e24d800f026a14aa00dc653000b199c04c865d06a2006c22983d90936014c08d852b15861554009852d01b205bc3f2813902ce103420583bd0c821ed43358abd000a0c8459182f9023e3a7c25483751d9e1814517416f86762af206cc0990cba0d4400d845307b2046c06c8ac3192a3c2455482510fc1036604c865d06a2006c22983d90936014c08d852b026a2b0c19d840707f6036433587790dea1d0c419411b8cce026432e801b08a60f6424d80130816101c1a880530ee614ac2a5816f023604e40b38d108237036400d8453013219741ec849b00a61dcc1fd816f06a214ac09a811b0f82003c117c6db0f4905be00d8453013219741ec849b00a61dcc2a583510a56004c20584070a5a0ef40b7813902ce176c32087a90fb208ba0b7c01b08a6026432e8c9506a20f6424d80530ee6152c02f8a910816101c29680d9077a1904335828518a2234414987d907360b34440816f104229c44e48a7d14ee27e42df88e31b8105be28a88911cfa36540b742858132006c29683bd0c820a1223ccea100bd0a164b2822f9eba288a0d8c5d1073d05be53b8d071465026633383c90131046e36c87a50e1211e204cc28501b2014c014871f0e36006c258845307aa0fec721854f0a8a2b6c25a8551077a190404c81b10cd60c045fc840d080e36c409b851b026a342c54888c9032e046c5328e9f11da08bc18b832104b61ffc0a181b303c605ba464c5ab1df63134558474384563a5a21cc039006a1372142c3c9050a006c2a783d50a8a21b406c83bd0c8202640d8866b0872153c2a2886d15b608cc3a187230bde3aec09b88ec850b0f241ea801b0a8a153c4368adb0aa2114c06c83bd0c8202640d8866b18a223241428319062e04dc1178ec8850b0c044e1829f05420a140398db100de313445348c998a208cc4cd81dd0cf91d0e2a78adb0d16146c48689091d7519f61498c5104c1090e128868a833b314418d40538cce014a048cb110c35014e33e819d0122014c06c801b0a322b0c1218aeb1e121a4619d8b00848719f400d819d0a922b0c02980910a32114c06c82430f52186c5918293073e111c72f467d8036067456180910b3e16843da8407001e1b6c4644243877a19041e586530cd63c243b58301067632d469a8b110d2228744a7898f14e227244f1824313f1067600d819d0cfa014c048852d077a190473d859f0b42101c3a1800f0b560f2c28a8a69196119f6029858b1cf5014e04883af002a006c28b8453077a1904554805319c62b84007819d0cfa263402c82510fc215ba440cf1d14fd1f866c587788cfb16842968233158621b462387570a2b19f453e419d8792024600d85190a2a114c29680d9077a190404c8bf91102024479a8ac30a9e067419d890d05421f8446388a70f52341a048c453012219741ec409188a614645fc840b0a2a2b6c2a2890d1d76) (ReplayFast.packedGroup 6 0xe8c0c58b3a8cfb140c78b41c5800207146c48a80838b00045408b2b038a19f46c24269984a0b745a741c580022a0432e8b2b04d221b42a381c50ee519f60b289c104ca314445186a31c0507166c2832f0d4a08cc6ca853f0cfa276c45181c513860c72134c00104d22a0432e8a7f1e462d1e5368a7f13ce19ac4e6853503821dbc58f426980022a04595865d14da29fc14c832d04d22d1c2a2ca750c8215142a88adb14c6217c45688b317822b8c002875914f63a4c556823313b60c72134cb2b065a00045408269168f27046bf4269800228e4595832d150229fc1348a6313fa2d1c16b866b13992d1e335865d000229fc3208a7514da1ce44e688b315c6255c4898997009e0efc4fe87871b252cfe0ed81a703463702134ca8104d23612595c001144d276e28d81371b7a228a4e0c16504ca228c11d829f13360c740b8812f11fb2ab471f48d19c7e2cb445182390a7d09a62a58773155a09a41198d950d9e1b4429f8b2d114604d42e2c29f063909a61198d951c4e14fc4514001800209a42e248af8e02381459d487182f2388a0f2c1e50631175e13b83188b8b000469a411b96c23092048c22b062d000600087a90122046c2c3c54f167e377c3bb8b3b115e052467f88548237024400087ab0f5219744368965023629aa1aece6f10a9046e2a286410cd6349c24584fb139615c42c385dd148e06444d782e10e7e22b44558bc1168e00141ed835c81230244588811a86bb17140c88c5a8237024408d80011b8e1ea46ef4091812239ea1a8c641073e0e6c2e28191059a010c39f8b2b082902460008965012221b42c487ab0b1a1a6c146858702361ea421b86d110e21ea414685f50f561904335889f0a120d72048c00106a202441a88b110bad227635b83450f01175e1a8889d0236197400087a9143a28544e986410cd6122c6e889b90ba6142439f89a3115a02cc5e488fc86a319ac00087ab14e62594436811b0f5219044e585d7032226bc170873f11662b8c73d84371bae01746f289ca823700041a8811a8b87003c756411b8236145c00087ab0f52190443689650a9616242c685470ee6170c149869b0cd617d4623861b955a1b446e545f598a20d841cf43518a92024208dc0010f5e046c2a48db2823719ac08d80010f5619044368965188e151c245866b0f561ea43208de30d9e1b4434d81891802176c277835c823700043d587af0c361ea4320866b02362b0c2a488cb1382296c4ed82dd112a0d4208dc66b0cba00043d5861b0c82272c436896514d629e42fa8509135e0b8444a811a8beb122c539866b139619044688043135e0b8439f88ad11662f045718005199617d230dc65d0f5234542a486a11a8a186a68ac66b0f5221b44b2848b086e152c3b989ef155a08cc36786d10cfa1a6c4e1813506c6062468a817a8deb31143c045698d42006c247854f185a148c3bf82650eee215421486f50ad23d4419d8ec49d2f021404085bc9d27123c21887ef025e15442944e7d98a2081272fc48f096d10de2448436800319ac0004e3f8bde1d0c71f800c993b00542f68c9c9c8723040458e3f8da23a4a3f7c5ed08620eec3f78b7a9c771d745034e2580e2086a70ac2ef03220e8a709c5ed08622462406c29d1019086e0378073006600dc10d82e301152e060978773170238160a785d89c0710a40894dc58852055402f4897918e14ec45448038542200c44b800a9b8323ec214868a9b2b17b421887430546014a6afc05f02fe055415f496992d2017a563c12f0a5523ee14c88fb00bd00060008b11158d353e3ac8a768003000469ac75714f931d63f08c29826a3aec5774b7f8bde0a7c5bf4ac78002288a2c0c113133610a462844418542200a0f2c36106c61f82000c4410cba0794000869d158e153c2c08f2e958f19742208d4e900b2b6c63a444183ca000434e84410a9e2cbc350801b0efe21540a9805f06763bf2220c1e500021a7422086a5155a12a47428adb0d1e2b1c40286c496572bc40024ac793a214d44db4805825e30a2254cadb091e20840658e48888324840f2800100361a7432086c51d461d8c3ab890f1326272c25489e517de0b7429a873b115a2f045e48e5316160ab4154844102821fb2254ca8709522caa362c75714491a763518429090e0f442a68458848b30b41328cf110aa3d446e2424195b608cc6af86888003000469a89208003000432e81e5048a09044024581988a2b1a120c2411c4915f60058aa684831604350801b19ba190470a8db30d4219bc39c88ad116622d45e08b5b17922b8c4438be71ba63bac2be852d048216d4362845d0c2d15f63b5857d1c762f9c6e889d31616070434e8534848314b456184a50b7216d4120847c9abf146c18e4cdd8d4210a4243855308b12316214848708b115f65e7877e848b19746a78245000219042be8cdd118a3baa66ecd5f0afa07943208ea30eae36cc39c8a25115a2f045ad80051ba6337416b89fa99bb22cc57188ad17922f044a9890f0cde337459586a30852121c22c852d1a0e0efc4fd8c9b8f0e326a66ec90f13ca2fbc6128b0b0d392cae0f483591cd627ea406c097057915f60f2848b086e20342be8cdc901b16342c4880c93df2ab44f741e998ee0a640f48a92901b3a8c3ab8a250d361f6462887858da20a341b08871073d15fe3ab89928afb22cc571848b086e)) (q (ReplayFast.packedGroup 6 0x1c2439c81db06a6010c2878865093610c4413852902923452432c3d91182105424e8a9507e90d4e0628353093617b4218868d0a5225c40a48ad2901b1aa40aa8157066f0cdc6c047098b3633e21a9c0c51156239c460849d053a04b4052852501aa038c2b88352866f0b3439d88b315c622b45e08a25143e28745f38af70eba36944b58a01136e27a41df8c9a83d31a8c3528aad05320cdc47d85fd17e62bcc15e40b780021b3405b87c3066a38fc33581e887ff3d9459f805e866b0da410dc5a10f4907a632080010d5210dc05b801b10ca231463b833507fe1ce445a8887008607a402c8c9d0d9a076c384868712e208f410d80710e3e3c9a384c7c30e361c8c15b87a111da387423d870887ff016417280c5031635fa19ac0b7003621944628c7700021f0c21b86a90d9a19044f7805f08f61c3424083ff1c4e1ce445a8887066a203438480ad893602b2406c05f18ee1b3438d871f0d0e20bc127880d019e235a384c7c318fa1e843cf8dbf06b20d9c2b88f3f00163ab444b85b4866b0b941d1839b02fa06141b3869b001e002c44b85bd1d5907a61b2880f03d21c6c38e8429056102de33580010d9a24b43438335016e016464e85fd0e1225e4008829b05fe34724bcc8c1053a25e2384c0b700b20004366892d0d0e17f419a8c9d00b6219432080c50e120a6c71f85a11ea2149438e8c2b00520d645384709818a016411e8ef71dfe01c4292829d0ae2166c05280d50e721c24455492d866a02dc02c8c9d10ca1c6c39087230bde19ac49688c112f302fc6f4492d80b2076c0008641018a260415e88c102921ce429280a5115615c406a870991ce0d4e2628a16816f0cd4432801b000202dc7b2805f0e3610a4661870912f102de00080b710ca24b43358352925b1b34713892c86a7010c00086cd086e006c38d85ed04360d646df8a708437000401487a11aaa36843848c5e816f0cd443280010d5202dc10d8f6500be0d4c39087230852209c789421b8d9a389c0e88291169e1d0c3438685105e0944218880d04352d3e17485ed19be02ec71240b7942a0004366801b10ca231402f8e27016e24b63a186870d0a20bc128824f08622304406c49d101a002c2d0852482bf1c743cd8b4f0a4902de3208001086e1aa439c88b5110e22ac47388ad16b60a9438d87210e4617b44c088c1017624b41668a1714e228941ac8cbb0052286c0af8571016e131265dc53b1d6129c665d8a1e866b219400086cd05320cd402d8059025e0f1447d800906da3cec11d8a711ce132d600d86cd1eca017c38d842919863cec38487a0866b219400d88c500be00043668e2704660cd45958aa91181219621b80010d521b3443283fb0f86332c69a815702a22e5c65a86870d0a145c3d28d5f12e135fe3e18b97057e0e740ed8d5f86d238fa69ac3fb1eca2cfc2b74ccb86ca1e9428c8a928d531ed43544c5b86da39fc007800b118d219621b83fb00021b343358c5b10ca332c0aa8157196a1a1c2fe8d1585fe0afa665c3fb00023d942b78ccb167f1c6c214897890cb19ac1fd8001167e2194665805b05fe357a665c7090cd6010c1fd801b00021b347b2856f0e361c842f785ed08521a2461a80291aaa368462fc50f0829316e33584370002316c62f4cbb93d639ac4dc4c5f87f632743668c5f02aa055c6c08cb50d0e17f479982bc996b1c8c2f781db0ab5317e1fd8c9d0d9a3d942b783530e4617bc21481db0d120af411e80bb00e1316e00084370cd60fec59f8c5b10cb0a642ad83fb0d9a3d942b7871b090e343c4324c5b8cd610dc1fd8b3f05320004366855b1eca15bc38d87210bde10a43448239186a00fc0148c478b42022a61ac795186a14aa4c0c59b09ee10e40718c66886f0004366858b0f8210dc77487e91bc626023f4caad0d4a152c3f48b47828a14924c0c7c10d9a162c3cf871f0e363ba43d289811d361a1c2188b4f0a4a2d1c50a4b4f9ea20c4c1b74b478a5a1dcc128824f056e0af416680a718790f8e06383e28bef08cc5958aa91145007e2fc801f0bed2cae119853e93b709d40d481fc938704dc039496d8a0612da1f1c48f07c51fbe210842507e91aa64b6834a8d33074402f454591b20f7455a82c68a3f2464402448583e232ea1a8c2d3058909a60a6814f057105762a384850ba500060008b11165500063358001150205746c441c585ae27f20aec65d0002273454081c50ae229b453a8a7f1226265c3208b2b04d221b4531815d09420d444f38db503820b7429a869d0e761a3c34b869918a222b445988ab00362f0457188e70bf63a4c28f8a491c420c9c354451f8b321674468435194c629b453a864105320cb4428885f0a8a22b44598bc115c600146788e810b5e11bc23b8d851d262c0c451415d838a15c432e800114da29d453f8641147214ec39c88ad116a2f0444380050eb216e453d815d13ce0b745a3415d8e7222d444388ab11ce2a744598ae3115a2d6c14c832d10a2057428f812f026e2ab43f78e3f1145057614c832d10a20a942b88cb513fa0d641b082d703d62cb4164859902ba02dc52442699656000432e8a81038a29fc2c4858d0fb2122c596828d138627345368a750c820d4413489e693870a343478d9d0da23a221a8c5890b1a2cb41b08a6d0c820a64196899906a2317c1ed88b315c6364a0e2cb2b162207124e0c7cf0f02) (q (ReplayFast.packedGroup 6 0x1b6c187436f80ee01e436c836f0f49086e779800f1699084e00b8da881331c2c00bc0010d9a005c04c86ff0e061c043508aad0d46086c1be821306ca203c628871f04090df62c5854b05fb063c2ec421380020cd409e87090d1e19041be85710b3e103c25483670f4215a438e8739115a22ac45a8bc1117e239c4438eeb04260c8428e895314d628dc4f28a4713f6131406e801e84270e6c1cf82fd028a084c294867b050115a62478c2f1c92215225cc2ef074110de3ae8984881f05440ab839f06ce12a21bec3351dd21e7c3d2836706fa2a54254437d829614ac217869b05630034696421b81321a9455687010dfe000410d82b10b162e02158c00101321bfc10d8aad025e0ffc36686a50d42005c158837d0b3e311a1ffc0090e3e343a1becee90f3e31cc295871f1ade2c12158c099155a086c09780010d9a1a942478551100a2a5429485a106fa10c4045824186d62dfc038421b81321a8420a41598eba289204cc159013219ac158409980021b340ac87c3066a38fc10d8b2f091e006c00b809900aa2a54335830304821a6a181c5ab081e12da120c00b130a395c55388590646385a0ccc48f02bf149476284be813300043e184370d9a0cd471f8b2f0aa22b6c4f7866b0902026428b8b150951026619a87a506b20d9c618809882b3086c315858702b219ac12041598002005c10d862b033212e402a85a11c7e162c2cf801b0cd6256471f81dd069e0154247807102be05641ff415f869e1b340af83030f4112e62d08e3f0d9a153c33586a88333086c2b4841482b304b406084b902b2140c0cc46a98b42167c56d8517126a2c542f689588c5700043da84150002086c366862b0b3e16843ca86a906fa015472146a995b6146411985fc8c571b344028f0504661a24315842f1211090610d848f0002090456d8c7306fa015454a85a11c85086e335821a886f016c02e83fe86a70d4c21b40558bda10c402a451586d6242210dc0170002190410d82b116221b343e183351c7e145464e86a911da1e841ac836701311aa63e183ff193a1b3419a8e3f0e121c6c38e871f0d0e38cc4b8823d1dee22ac45a87a50b560a3403888e7110e15c42c5847b185e029406a86a9098a291a354c6a9098a28a2354c5b51c75145636687c3066a38fc74e84810a2a1e841ac8367001e026228ac71b105e12a66a08984856300043668365101e090438d871f0d0a3d9421483310409086e00b800104360ac421bcac315710ac615884159eb62892206c48b168e1762158c0170436006c00082b10f6a337456186f48563005c3208741115a2f2410d88b5110e0004366840d196a04bc1588515082a167c25480010a2a10541be85a10b3e374436684370f2a0c842fe8239001e395c553892910b117f63438723063d145671f836d060d10de00086cd082a167c2d08795107e08e404542b18d9a1c6c38e82b10e861a1c1518525086208ec14b85710b42162c1be878d0e2a1a6c75688971c01103600086cd0ee635bc206843711da12a64c687a0886f000420686cd086e016c2148e031eca1a243908723186a238a21bc001081a017c0978437005210541b68e3e886f1e5428b82050e46362a20ac001005226342178d8f0a551036366871b0e3e1d0c342898d0892081210dc0010d9a090410d87b506a623b43cf87a10b42103428b8ab8881b3cb4045435380b21b3438d86ab04a22af210dc001048a09043668e2703ba0d3c1fd835302be23b43cf87a10b420c0c007888082bf1b34713805d0e361c7415887430d0e20bc512843102be086c49c4353800209141fd8241069e1b3471381dd00ba31e41168353081a167c2d0869b001e24e2206c265005223044a48d6686a71b3438d871d0f1a1d0c51282650a4a3d4449c42458d9a162c3e0848b0f3e1c5438d894c848300043668e2704662aa43438689085e02dc1ac836b06da02660058098816f1c6c5528028802f02dc00b8aad0d4a12a200bc66b002d07a602c8820802f006c05b848f00021b34320869d0a2a2a1c0d38059002e1f0c19a8c7705263a7438481950902103c1d1839f097a1ce4166835906ce3b8c06188ab154e2a744d541a78952017a00bc001016e006c34e86cd0c82389c00b81a7048a07a43d0879f11da1e742d08240848b1a7424786cd097e2a546788245104e16842188e42834f1c6c73b81a683d300043668e27003607a401f80290b4224d4120c5170bda2c5444041e9950e00043ca8c3111820bfc49841a78e361c7c343824f1871005e7138a8705320f140bf8233165609041ac836b06da2aa42068db7154e3a0476e8dbf10f6005c43f80db03d622ac54e82c8816f000405b86ff0e062ab435286a303d219ac0d343378e3e0ae20d3c3370d9a0cd43548353082a1bb40ed81a70bfa1a34217800d06ce29a220ac341066a10543d088ed18f60d641b3800b154e02347358ee2882b1c7438f88d7028e30bc3cd852486a70d040a883a3073e0b341ac8f3f0eba282c4db8e6b13d10cde1b283c483d319ac32080010d5210dc36680b70dfe1c2439c88ad117e1a8c3528aad0e021c0c34781e9101a0d4c00a83d9144a147419083370086143c20a8da107ea3ba454a43378536031419b82bc8a3b1dc43ae8f56866f17bc14d86ed0bfa1a342178337029221943cf851d0e4d219638e85250b421e6c140800c86a7) (ReplayFast.packedGroup 6 0x168456a8c971d4e2b2c77184ed06462c4434d4ad58e520d9c5694acb8016003c5654ad38f762b3e36d87a095970034463430f93fe3a145048f5b0f7616842cf8729144a022c36d8ae9074e0c3a55cc6670a1a331a00fc0af003d2ade14781d30c792a9e5518a0e941304245078aa314112a962438be095471d745888a7c9413042451147878c8a1e1a457c04114111bfe37f88ae92c319744b04a9f8cba2a8a079c34101e51d1e3988746951b1f344658b5918b923a63e888e918422c8a541c2c501be037469441c385a2070a401c137100528262818a08809f1ec402748af804a22ba4ccc36113310a1614c8284909319ec4244a7180ba2b2a074c73101d103ce02c80f291df0a6447744598b3e11621b7c7b506dd29a61b08ab6947b12d47b04a33802a2a0a45ec7d911790f8e2a883e28c37016430d42418dca0902514c6b71e1d273e2498c1c907b177c41e492d8c861cfa035c49300d5245624789ce92071cbc481490b8e66245244ec5ef171521fe3e7889c88fb1f0c23e47958bca1e52404c54f1cbd10b603c842c8d871cbc77743d78bbe0f5a35cc3ab1989009612f80248c7b0bbc31e40b5816a329a181c6431ba62c2c2318c6110121b0c0f7861883f71a7c18141099216059c3e3887f0212178435c41098d421f1c3bc8ddf158609445548cc904ae355c1fa87110da2096c79a892d11e614340fd874d0eaa106438d871d0e3e0424087868b0366146c0528032925b1f1c6ef86a10ef22b0c48c825704b60c842968b11125a1c6451982cd145128ce3aa8411044928a650a89d3000e268a43fc87f121524b649689d28d731ae43578b6a8443282c0ea822504420a240fe4a0b839e2f4a0f6c72903d927ce283892485eb143417a49ef8faa249414a84050e31271e5e989b7844a088414581fc8a17142c176875493571acc304418d8fa6141c245874d0eaa176c2e9871b100206343b98b0916be095438c40a399c6028c34548478fae211a4c0c7d30a0e1d544c08800933f1f5c2858df093031f4c2458c010ba6045475f841b07522a32400c7d30916176c2e981510ee6064c03b8075100225e638c87170d4a1baa485cf49121636a24acceb114c1033e04b8147019d228632288a0929324e44a4856e9273115c49c494982ae05441d14939889e1c62498c3f5082d24b650e89eb142a26e44d181c112530b3c61b49198f8e232c5618c5c91c70b3c16d899e918b09ec0fe48a1838202cc589440f8016103a0b3c66702cd1fa60d0803682cf000444083270002001444086cd0f523ba43cf871b08b2059c122c7a90f4a299423e83350a420034005800f11521ec43f041678d9a3ba43cf871b08b21e943f4848b048a3a6c3b98166910336a443fcb1106f921ee247854f17851ae635c85530eed219652387b1147921764fd87b113e520be52d87b114e5208616789e2901b0b54163479d86ce0da43f047958d760734307474180ee3c02381c7b91721110e21f84428e031b8c6b046f58252149a376c475153d1b1e2178918823f05ac0ba811e8d530b8c79c469788522b3a290c36706d21a6a28fc28f0731001632e80048a3b1ed42c3447d8db60d9c3d2444186da01bc1ffc49d08810c0e2f0874282cf14942ec814582ce05147794213889214aa07bcc2d10aa05c4762400580020c0c0b78004816f2b0c35b8ef8800b000418180f7000a2aac53e8d4f016e1bfc556812f07fd02de11c86db06d60a8c05b868881ef001453e8303000203dc3e183650425116621781a718aa2a521e1c42f0a3d0c0e1818b1101ed0d4e3508352874f09dc57385171bbd0c9e3da86cd0d420d4c3cf4303800a08a6507875d14f9084e3d286cd1a9d069e556874281ef001451140998ae216d200bc7311aa9001600b8099000a299c588851c800b000404c80170c8200142c58b1104260d9407b866b0e7222cc571830281ef1f0c3208a6f0e7222cc57181a70cd6271a002c0991622026400080f706ca001432087c30e7222d444388ab11ce22cc5718029002e08a4315866b060615c47758759121e254c53989cb09860f744fd82d70f0d0c0e3e186410eb229cc1e189ca8453190439c88b5110e22ac47388b315c622b45ad8bc10f8629bc4c589071466290c53c8a5d0952310c252866b08c6271c11481a70ae216e423e85b4834f1e941d389f681ef0264588821280970d9c5744005800202643e185870096147400080990f8603dc3208c4b0132000419383650cd6012c3e18587091e19045e080050eb229cc4e5873911662b8c1e1859f0b421a6c687871f08560c0c0d3868f065a14d44f243c38d8e1e921d3c6bf18a50c9e00b80010d5202620d3c0010f860d9c146856907360e7c6dc810d10a9012e00080990f86012c07bc58b1a4d012e00b800101321f0c2c38a790052290c53384a10f06190439c88ad1782001433586a906ca012c1968eab152635441cf87030df21c3414987a51996069c2908458809729bc39c88ad1782271c11488ab11ce22cc5718837120e262c4f08d9905ba070429a832701ee1a5c557804b114221741e183a708c61b2430b46a98f86161c6d4462b8eb2291a207c00d001e216204cc40f013200040b7cc4115861adc0b740298b3600a2215c519085514763ac8a6a89532b5453c440f802e0df64ff830f8ece2882014c4950e621c2463388ed0052)))) (q (q (ReplayFast.packedGroup 6 0x16244004019803216340b585da831b2b5401485070cce1f4c3a6871f0e361d545f5848b031a26042c4858d1e2a3154333821901161c5c38c82791d8206e418b418d8cce1f4c0c685890b1a280c3598b5f0ee604bc5a6814f06312b5601485070cce1f4c3a6871b09162fc461089810b1a006600c8ad506ed3086333818d0b1a30825f8c0290a0e199c3e9874d0e361d545f5848b17e230844c085891e2a30c462acb81022a2d342a3851917f130c6333821901161b4438b4c2183f61a7c5014bf38bc617940384601942e18044f54bf18b1a25a25f4c2a117e12f5638f871b04722d425d3c25d03bd2c9638e8bf90a4900f601e89e695ab09c438b4a69947229244fe89e709da26c24fac69f0bc20a8a4f7c44b00bd27763b98c7292d3033c09a83ff060e01ba067c07500ee2fca014c0cf0e5a25a43dd8029170526a61b287a292d3033c63886c481a70a8409b800b014a175c0a980d2920f241c4a5898b101523fe47f89431306202a4a4c039006a1392494c0410c7a088c46781a115a20c5a490c2f117a9242603b8075026a01bc029823f08920672468c72d09ea2fa22ebc5d70639216e38c870f04e60a5a420c55516751b1651380cf19921f1c36241c3816603f2050c49509b6137c0e183eb014119c611f831a814302842c0c52b108214921d7c419075e19fa1b8c55515862e640e9860a8387125426d84df0762028429541b984be0d5a067c7371546033c63e80cf149224245888757148d033e4848737154606e40e182991aea0cb4067836518f634ec18b40cf83862424173873715460a6419682b90faa29a46ba81b906e20f3418e8905019d0f366b88d3a86e30b9c14c832d057235d44828667019e2cc418e871b0e3a0f3469d41c392122c443ea87371546070c3948365174e2b5447687a31842307434d85711dc6170c29d8ed1120a30c20e1c909162239ec4848b1103860dc21e6cb110faa0a5433482f1103e25245638c730a4a0164352832f026a0a8c1d180510c7206521b8c92114e9070e4848b1110b61cdc551867903722424588873715460c040e1853b06e20f342c0857913ce27344fe81c1059e30dc48289b08b030dc448287570ce10f3629d89dd13ea29b42bc8ed1120a26a21b8cb110faa0a5433482f1103e1d3c4a482650e361c745638c730a4a1a9419781350eae23420e1c9e514d6243c6d78905132627ec4d78cc110ea2f240e141b992121cdc5518b250b0235d419682e7039e075c32d81b90faa07b438d8a6906e20a1462a81370d62309c304870f079a01cc375437183ae073c0fd8c2b0d3e0dc44948757114625a44684929917225a434d48a9885e363c294458192122c9439b8aa30cb61f542c0872906ca2e9c56a8c2103da23b43d18c1d05e615c4771869b0b863a9c29d8ed08b0324245928737154639ec32d8b250bc207ec615869f0546182c4f78911120a317c1e58c510a7e327445489291596160446348a98b86160445449298bc21a7c30581b5193614ec3ab89e7139a24a44d84c9d8d3622e42c0c3630b0127be32d89ee993727ec3ab89fc98fb1ca405587bb11da307464b4371879a0dc41e24c7b8e521eec6554969826e127414c807718f631f415a853f10a225a263ec137093a02946d1880298f702ec07080a498f32e2c5124969826e127414c8c7307fe14ac182842912d1319e2d0844098c3121c38c4c5f8d6234f262dc05903ae2c2262ac17f00be04bc1424c4b98fe228a623c487082d310e33182eb11bd30e6307801b0c1530d675d823e98631ca405587bb11da30747534c218e523082615c65b168d308605587bb11da395c60ec5a117c30db43d14ba78e5202ac3dd88ed17c22b2c2d08dda96c32e9c5b08be6980300c4016802f1a352fee1b68bfa84830904150813700112fee09a830700ea16842208bf38862014a120c6e5047209042f684310d192f861b58c5a92131cdc551890917a71f1c05bc0b717b92426512890917171d5c5134267885e1b3c1338b0300e5099e2f68266911b199c44649098e6e2a8c39480ab0f7623b46238908958f10bc56381a692131eec05589091bb52cfe28386610ea92a9e55381090b122cfa553caa713fd2b3e3e9850709161d545fe8f14954f274c48c81090b162c12551cb8b15462a9a3cec7c317a623b4555879d159d2f4e3e187a311da1e725c5caa314452d3e357860b153e32c24e3c1d5138d2d1e2f08e7895472a8c5a78b468ce327f44e689b11bce07ac16a80db0ce12d3e5a78b8b12323d0c5c5891916092ece3ae8a3697170b9c33381ec969f04244e88e850b3e168456a8e56968f27fc55181591232274a574c6e50f860a3434f8e4095470c3c5078aa3061e288a1d3c3a715d1239617888e49413141c3308af29407141c3e986670eaa122c50187190c16003412a821503b10c3e504830f0b122d1c59f89fe968f0c3c5a38b11169d2bce579874c97030bdc3aa4b4f8f9215243bd82a50eee097c1a6814f169b141c5fd4b4794120c3c2c48159167f24143338b2b8a0e122c49280431e292bce01e875494071f4c333848b17652686179874e903f1f5417882951ab616bc0bc881e861f28244d0830e8d830d9c36049a1962215c45798a0314023d5c595890513412cae76889e895e724145888af316092c5662789b096273d1c5234b058eba38f2579c5710b3e) (ReplayFast.packedGroup 6 0x2fbc4eb4af192c63a344af4a6f94de1d6453941f7962a0abc0fb807095ab167c2cd857118ca123c25b8ad515e221542818e4b028e14a421a801507722f4c57e8b330f860a341b38c2e9667288c50f8b330c8628725e9c6db0a3a0dac56b87c30e151fae12f825d0fd52b160128ac48ce3140c338481d80ee10bc40e4b9b8cca318a46accd711aa267229bca8513a627fc29b8a24969b123c25b850319823a9a599ca230e7222ac4738600965719342ef89aa88db11b41d88580963b0bbc6b5435d891e25b41ae409186d602420b2c4e90a0600440b24b1986da04d475d49d793ca1fcc4fd421d8b42167c3a9800b15e210d201dc909116a2ef44568bc9150a199410e8223036a00ec4f582ad13ae267406d80f882ff05fc4a0443f8e5e2bac611443b887e10ec2da4b1587d20eea57ec72f1a312bc602d83d115a92bae2f485eb00e12b5624784b71a962152558c2450f3e2a9e38d8458900b09942918525085204a45568f5087871b3440283c301361c6c4c687a687871b8c2178b0307850d76247835d0a4925f63dc897c952f0904045487b8f5221ec6328a6508fa0d943d287a30db21c7c6148988845f0dac1174a8b98ca1e7438f87c308fa0d943d286d918e90a4614881d1044928ce3ac8a6e839b17940e6860a94071ff45788af693872aac4c4cf310b852606148822504ba1c4a4a0c29f001a08d473f8316826704cc2c0490998de1cf2481c28f0732083c13048f18f86142a472c7a90a16299209cc01b19fe3b0409c48c182861d644fd8a6b13ca2fbc3f9481f86d6207c038488d830a3492419c1f5095d207e150842a90131ca43dd8dd488831b4c3c74165891e004c1508137088203b40b284b301491e4e2478809096e32fc21583fe8ea7167c2d0800e8787123c2cf86e3085e0f0c29585ed138519de005800f006519c605e84bc8b1b167c373450b86ce2752276c661166513462478ec5185e12cc0ca8529073e342421a40cd985e0332267c65101a502ae084872b00a602ac3dd8c1c842704d41b685a100ea01dc633851509360a64292821307f619c2055c05302121cac32887bb015623b4069c6d315f502a61b5890280a7042402980a90bd217ac2f380d3026a05e442340d38212194405485eb0e42014c3958677099e1f544908b310e9e1d34276850b0b321344069450b8b5e36440fc8afe89db17ac2f48c8f1b1a00dc58c44cf8cee2f4c08486510152179c2f585e90e461c84029872b0b1a04dc28580790dae36442eb8793099e12bc03484ec899f136426780a505661d4a3c9c06d1ade2baa33bc249021116362f585e91181142e1bb851489db09d45f440a980a615c4084872b0f2619445e987d51662142c2c6859d01521c943a7885105e60c84534875709d902a6029850b0b1a042432887930b3a207c0bc813500ea1cac33b86cb060e02a233bc1090f26142c03a80530b1a167409a81790ca2207c419872b0cee211a276c4ed146d211e03a806f05421452419c6510e5600540fc83e90c75205e57e800c8a171e4c08486510faa1cac029853f0432142c1f785ae8a1714fc40b800d0a15205e36b828d183211442e385f4900734ec18e479397a631e229fc47308ee18d228acc35063d142e2c68ae100162002139c27304de18da210ca4913ce27f454589b0871b2c5451c40538212014c124c7d311e1026e11986a50d0d014e0848bd300a61c842f585e7013604dc0b2819b0a560fec03c84210491066e09b819b02c90de6318871280a72f4c0298e7a842735bc58e806d80b635b2029c06d17a6042432880530e56084c0b0836318f101b65e980531cf62f4c084865100da363c563406d82121cac0b0836300d909262b7823f02ae14fa109c42f0dbe2c0a0cdc213197101b609a80cf00de12740364161843201a43c9863680db0424285872b0a4a14ac6b78449086215bc40081550542175c401405382121cac3288bd307fe058424a83791736014c14f8d9680a701b4029416197a60ffc08486510e56026c0b0807700f21b54044409b8bd217ac04d8759117105865e983ff02121944395819b0faa01b414f8afd001a04d418c874f05e60e344c4406d97a60ffc08486510e5601b4400849b02c20fec48483e90431066e5e983ff021219443958053053e2bf4124800d0d9604d475d8319063e068c0cd805b02ae2c720cdc3570a2a0bb4075819b02f514564468d1c80a72f4c1ff81090ca21cac03688010936058428a83b100a614ac36b812f0c6e15bc1378457089e1c4a400c037007218ea0b0c5230a4a04d410c83b1007101b61ff896902c21b2c556806d128204bc77f8b728a2b2f4c1fd81090ca21cac31d8635006e1b5c153849b047e04d42858d6f0635142e14c8a9689db36bc52389fb135e13b44f24471801e00344a443798bd217ac4a4416187fe25a4370800f001a00e465b816086e70fa451942498c6e07dc0d4824915f50c3e51f8a6d1a9a130a10cc63b054e18d20b5c47108da18d2084c02902d6162c08487291db20dcc3de88ed0a290636236841282d700a440b801882bb0a7c4198317063e095c558401980521cdc00c830f154d0066014850700322384482866709160b9c5958589108e0de428387d70cc21d3438f871b11ca05746288b25062e04bc488805f160237ca00cc0290a0e1f4c333848b0eaa00640c68acf0a16)) (q (ReplayFast.packedGroup 6 0x3194247803b0a4a006c13286cd0396057c23e824107aa0ef403a8ec50d3a123c03684bb12120514456812d178201c450e8e3f0d1e2bdc50f415f80ea01e439785f10bce05820aec01b048201d4247815f007731940e5801b0d9a15c42cd859f0b4200ec3e181431556325c0ae855115b62ab40bfc2930e21057663281cb02861b34771848f02ba395c33e8ea702cb0b64772415d9dc631940e58afb011a1f0c169873d115a22ac5e088e7169a0ef41ea840f0c862bdc2fd868f038223342be41438f861a74366848f051a0d9c0a187170aa230bc42a840509750516556805f050e370a0a1caad00be0a1c38840a1955a3d02048cc65144500ee28e803b082901b64e783e311fa01c201dc5a10b3e2a5c00dc51d0036024401d851d18ca006c53287a900da028438f879b022e0a340a283d1028631dc2a88cf7196505160f48a871b720e7c1d08c770566153442a41178b42167c28e8c65138500ee28e801b012200ec28e801b1c22045c6d4406d8b42167c28e8c6500da29920a1c01b1c22045c51e83d107aa14746328a650f52123c25d840508161c3c0ae8716822f16842cf83d1079214746328a6518a2045c63f894100e22624453403b8a3a006c01d8091812236a2099ca590f6229aa066c0fb12b5024628e8c6501222992036c7970db6033201dc01b007601b408bc5190b42167c2a68adb0a3a319453287a906ca0cbc0ce8bf915ae09e4066c9890f3900ee1ae851d18ca006c532859f0b4200ec3ce80a10db6262201dc5a10b3e00ec28e8c65003629943d4848f0f3612dc42a8503104e087414680cd00261342050c5a10b3e14746328a650f521e743d08367131100ee28e8c650036299401d809190f62a2a01dc51d18ca006c53283650f52167c2d0803b0f3a343c4c4403b8b3e123c38f84b710aa140c73785290632087401d8e4a80371474632848f0396006c0488a6f08fa1f0c05083d507920f440a18c7702ca148c295855115b60a4c6028117028a1a4c1cf40a194de1f0c048851d150e028456d82931b520cfc14c8365163203de5fb839e8143006c53787c301222a1c05081e908fa31940e5848f0a4614946a8817f026603dc369818d18ee11e20c6c48708961fbc38c8417052a010a0bfca870f8611f41b2832d026a220c64387a5073e101c02186d90dfa24c20b6cc130e75024600d851d012229bc0a18da882cb1f0c0b688b109023014387815d85261af20a1c7c308fa0f441ea83bd0a3a123c6288a8b06ca321c3d28e390db2148c2958adb026a0a4c207869b189a39b460840918a3a02446d441338f86123c19a81990aa22b6c2a68293180a086a08bc13304350366236852a8123024400d8c65039629bc3e1836501b21e943d186d90e3e0d742a88adb05260cbc58c839f12820e6c0078677032a00e408b841881b314742478165033604dc29584810319024628e80911b51028639884e9014102a63978d828123057456d82870aa2006c23e86db18ca072c28e80a906d608ac3d382810e361c7c0f189ab01220c8401280d90e26050c17d8793082208945118c131181050e2818a23150a050c0208419143a0f6c4eb415d86ba006e63281cb0b3e168400d800b0db605fc708815d053a030c0dc8adb14de0a1c56287c30e2106e61e88cff18fe3d8c096805f050e1fac6e1415d82ba147400d80110b3e168400580130371072e32980048373207c6d4417f8036166c247817f053a33c40618a870a32368c052417f8b3e168400d800b0db63194247815d0aa22b6c1438a6f11e21f0c1b380050e2200941cf86711b7105762cf801b0b42002c01d806d8a3a36a201dc0130a3a04dc63f82a106d60c6421a8487089616ac036401b8b42167c28e8c6500760ef41ea83c900362aac028869b001a313420780390c8604e6069808c803700ec1e883c9003616842cf851d00e20a6c0bf8a3d02722b6c0e588d70e1504e62cf85a107a20f24038817f147a0a6c70883d50a3a31942478cff0cfa366c6568f630e963b0415c8405038e16ac17f403b8b42167c01d8753001a22242cf85a10a3a1d6434d40d38da6194c257403b803607a42d08a87032a147401d8adb050e1c2c3e18367067e0e7a01dc01b03d21684543819510aa29bc3e1828d06ce0e84159839e803716842cf851d18ca00ec1de83d500362aac34d8c4d081e190432180d30119006e01d83c90a3a01c400d8adb0a3236a41b5890c80371b6c01d8e1107a20f5428e8c65003623c43e1828d06ce001438b87a10e22101438f86bd16023d8a00dc03b079201c436d83d5077a319428e85a10036057409c843f1446289448488ad1782287c50e86431bb9057667f8e6f0db616842cf851d091e250409781b906ae0a1c6e184ba803700ec67f83c900e238442818f630a061b6c2d0859f0b361474632836b128204bc11a81b906ae3b1c0ae801b050e07c438982f9081213c201dc5a10b3e147401d87530d360034086c759111100ee2cf848f021a19745f9895d0c1a317c4d5850315b621547378e4b0a5210d400a81d9051600ec3e18367019900ee56d88550a3a36a41458e6f014e31942cd836b06360bec13a803b1445043636d8c65091e2b542a88adb0a2e0a1c0fb800514de1f0c1b38711004a0e6c1cf8db9022e043425e4a6f8a3a1c2a0fbcaeb03ed275e6988a6e8287304c0a18a1d0eb2) (q (ReplayFast.packedGroup 6 0x28da049c00514ca1ea439788e50b1a024c3ce85a1131102de58880b706f905760ae8a5c830f321445688b311562f045ad8bc915c6239c05a810d060502de00287a9016d00ee1b28b92800b00ec002801b088204220a7c55b1ebd028609a8580802f1acc38940058076001405080170dda33e43e18186807f177c6f540178142001439880170dc610bc5ce803f160604bc09b831300e62ab45544017814200140a783650db2005a0a7c14f0e15061e3768741002d053e05080050e6200ec57a40a1829e00ec0508005092a1cc40cd81e5030e001424a803b01421cc40cd814f17f627fc0ac818780760c9c0a7c0050076028424a8731033603640c3814f1b51036624a817502e20364255419b801611c20c3c0050e621254050803b0036066c0c387a3029e1f0c2388135042607c600a8580830f1cc41b68e7f001e25220a7c0050e6200ec57c4005829e001401d80a1030e1b8c0fb879f0f8607c20fbc42f0e361c74363868d103a004411e41f18e8200fc38d871d08b107961b481b8829f053c0c380a1082a07941b484370a4107960028187029e105401d81b98f863cf20d4c1a903f1061e002803b030e079438d871d0f3206e42178e4f0d190796002803b03721b8c2178b031b1e11642958723026e099a0dcc98d030f00140c3871b0e3a1c7c0dc86e30e022a540128697040906e60c3814f0076001400d80a10d9a25a434d871f0e3a1c6c5a8823318e60ac40cbc6970add061e01d80050d9a1e9a0a7c03b064e001600d803b032e00140a780931545053e0028197014200ec1b2879d0f861c743d286d903ca1f82002c00500db01b46d441058c7218f40d081fc800b065c050803b06ca00143e187a30f4a1c7436c81e5192d001600d803b00da065c0dc810506ca0ffc05081f103ee00143e187a30f4a1c6c38e86d90436061c0a78608830f0d943e187a50d7e1e8c38f801b030e0cb45498317025e0f342b5421b803622c42958523025e1d220c3c53b043622b445988ab116a2d6c57188e7110e2e3c0c38a3302be3a5c3ac89f714ce278408686430c320efc1698e311569086e39e82cd13660a0c14a87fd1252335c4ef41f786ca028401d87c30f461e9438e86d903ca170a0f8c365014200ec3e187a30f4a1c7436c869b03cb04d45928581084a14aa082c365146227b408289bb0f860b5c32387a50e7a1afc5d141b9832e00ec049c72f0da6024a0ccca5b0ffa29620cbc70b00db2c44036418d849e08fa036ca2102de01b20afc3df02bd05fe018802d098e24da0afc577098505763b38a06828b002c007800d130a1d9c44440a180760514050847d082905160508144829f2d7c358812f16490516120803b08fa288401d847d1e2104362bd8d168143028401d814502ce1b6c3da810d1dd209c438888411785051601d836b021b1b6c54c40a196da00ee00d859f0b4200ec05084cf021102862d0859f007600343a9800b0b86006c2b88aab0142051434d88971dc6023400d8acb001a002c01c803300a2022c00287c3029e103c08687390e7a191c169857d1cae0a545ab410d916a221c2da847b021a1b3475c414f8c861ff468388b5077a221c7008416828b00ec2cf85a11622022a050c03b0141050e02880d2814316842cf875300a20034005803901a500ee01d80a10e522b4c09fc01b0212179c39485a10b3e195c0b040a1807609042cd813f0e062c4c0a2803b0482166c00d8143154604fc38183670dca098c2b8814f0f860a3400284510e221c5c08b847b059a1cf445588b511ce221c26184c51d0e16d429d80a0829f00ec09f870312b1051600d803b0482280409f87031765050e478813f8076090420a803b01230d4c04840df877a02b2048c6e50f6a0e9a01dc01b0076024408487bf0a15024601d83670b3e166c00d809101be2a8c36d87c3051a00143ce84510e221c7c6288b01072e079206fc59b0076037c5218b110c55037e048801b00760d9c131857116221b6c3e1828d000a1144388871708f634fc08b82cd0e7a22d406f888714ba12a42da411787360e846288c7704be053c1aa40df915622d44738887098a3a1c2618759014329cc53089fb07be16d42dd8cc101be14f4269409191e200ea047c65104f609c45c384af07fa306201dca21007601b63b389fe80771c2c1b5803b188101ae32c883280772b0c28c86908037006c2c587c11a4d006e28e8c65091e006c366803b0f5201ac08b8ab080d7006c366803b0f5214746328a650d3a11f414683670d82050c38d89350ad2028201dc01b0d9a31940e5806b0aa22b6c556803b0f8605fa01dc01b007614741e1841480d7123c00d8a9500d600ec36688050a3a1a6c03687c30f4a0d9421b406d891e006c54a806b00761b34402808a80d700ec63281cb00361a74366851d091e01d4120847d02be01b4296855115b62ab40cb80a11c26186c11682871c7e1c6c39185e10a361c4c03887a708f60d64048806b0186029406a80ed071e04fc51282cd1446023c39e8c13115a22ac45a8bc1153a221c50f8a1d143626f45f385b50b7a15ec2bb80810eba15144f4406b869e098403581dc812313a468184df07ee201a035c0910a0602f4035867501aa0b340a2873d045105164558a9d058a27ec096c75d13d1024651180ed1212029445680a7179214da036c06d007611f4048406d82ba) (ReplayFast.packedGroup 6 0x2ec005821b051219ac11182a7090e090201bc66b00820bbc0e3801b85de0104148805f05de010414a84870c72105c1e38036800300d41778041023a03bc58e80bb030a00040f881c70426074410e81d103e200d458e818500820bbc08e80c90cb2006c131800f0cfd08763358f1508321134148805e83a319ac01a8b1d00820bbc08e80bb01de00040f88185038e084c01c83e91e2a26dc0e8848700bd084e26e83e7087107c601a804105de047405d866b05de010414a8481044618f420d81a107ca00da000c04111ea00d458e818500820bbc08e80bb1806041c0e38cfd00820bbc01a8b1d030a071c6018107023a02ec077800103e1071e0e38485001907c602082ef006a047405d80c9075a00dc485866b044219fa000c107002a125c1d68d3309c21cc439685ad000226dc67a8698820f16a400285ae82070744147866b0c7903fe22b856681df0bbc062818b0ce900d6335803481c300140004095845a129201ac0e1006a0bbc020809500ee03940c28221071e03bc00a869481df00d41778095030a19d4070804102ea26dc15a8882812b038401a82ef0082025410e80ff0f220fac077801103fa2d2a07fc035043a079407082ef00820a2431e8223038e07c407183e709ae13644a4409581c200d41778041019202ec06280ff020e0254081841907ce03ba083c015038e282c5cf800d01de0fac33f4103812a0f1c63b805f051e08aa070c03505de010432c886f04c603843c883ed043a106c20c80c90176025423583cb075e2f6407740e18cb20bbc020886f006a03840ba818500de19d41f480c5083610642268c770a3e017a01ac2ef0082084c32c886f020601dc0838c77006a08a2081c04105de084c32c8263020613dc281879104ca1964131879107da0914077801307b2350a132c2130cb2010401a826084c707d414482228453038403783e9188d041e08182130cb20794177804110de041c15f82290f2203840ba806f191e0e641f4820d0c7509861f6847f082d00d608182130cb20bbc020886f078e115401a819b052a32846e1424587020f4c5ae4241882e08f622a8712846b1f0c5cb422f8cca0882109c10705de010414a866b0c7218f40d0822b18ee0bbc020866b090e084c0e3841708aa0a54389822304fa07f2116c78b0a5e2952115c22903fa088a114c07900ea0a2411180690731087617780410cea106c20c818b089a086e63b8cd300bd084e17780410426038c1f583e701ca00d45d5879084270bbc0208295044618f40d081f183fa01e403a821283cb0bbc0208b4b05de1c7c15d81c7066e1aa438d871d0082083410d867503e207d4317863319ea07940cd805108fe105c22a8dc283e30bbc38f82bb038e07c403a81fc84370bbc38f82bb041a071c19b86a9008206440c2837b072a23cc10d811d09ee0874114807904fa1cd400285a90f4908a6028847f0452105c23a84508453115438c421d85de1c7c35482bb041a0cdc1ca862f08a1086e0208107043607d4319805108fe106a10dc1fd04fa1142109c3f5002603ba0f8c2ef00820bd408c867509aa142439a81fd000a01e42d4847c83cb0bbc02080350fd22f1c1c88222833703840c28bc6830f177c679417188d611dc2ed416f8cc21404412416786861f2c3bc415d821204fe3958c9280db0b6439e401b8bbe193c17488df0e3e0862002c06d003600142c5808f0d9a1e7c774871b027e059c0a28773081a3d9209fc6cd000a162c09f41458d4a2534388413f81362772049c1d70c15023e397818080db023c036409183a62c22047c01b01260244002858b011e04cc51083651121023e3ac808e8267003c005800d1111023e00d808f1b52006c0478091000a162c049869b0db21e9406cc3651449024e002858b06da04d460e8b250e3a151c292408f8126023c048800502de2e940a24093800a162c04787a30a9205c471b8b0719290246002858b0036024c04881670db61e941388d4681271cbc374879e8123006c002858b045d023e38e80050b1615245e1401b8f82001600d80050f52023c04881090e521fdc36e813f0f3d024604780050f52024c37287090121024e04780050f52024c0c386cd0f3e3ba455382448127023c00287a9064e167c2d08b910115024600d80050f52023c03c826304821b94048821314ca024c122828d0d822ba41b38aa30ae21c6c38f813310ba20bc321895903ca1ec45b0899312a602dc4f280d9059a0b944968edf135d036604780050f520e841cd8269067e3d9205bc2d3190a22b44558bc116b62f244738b0b016a374c0af810d101502460478091064d023e00287a9011e12542cd873119f21e8c13f80d911da066a047c0050f52006c05b81090b1a023c26785a10881023e3d489d50dd2023a05bc0b702ba07c46d441f7830a12e20f8c187000a29943d483650f461e9438e871f0db207c409a89890fc107c60f88514830f00142cf85a1138505760ae8005016e29941b387a90db61e8438f8da914ca1ea432e828d08a21c4462885f516be175c0c58d5082bb001405b8a6506ce1ea436d87a10e3e11f4146815d1b520cb45498999073e04bc1728db882bb001405b82130126006c0fb8aa302ba061c0f241f7842619e40fb81e48427219452241f78ffe061e099885d105e1ec43218c011326243c53c89e505a6061a0f2ca350f62))))) (q (q (q (ReplayFast.packedGroup 6 0x1461998262804f003c005800d004e1f84028857d0c8e034c45c8c171cae0b7439f88b315c60464596814d026505f608c87631659034e08c80d2829b16fc45d411980a215f401387e10c8e053439f811911590536028857d004e223c3f04119800a00841408bc91782003c006800b0232216401387e100a215f40a68e5705ba070461282a90d1e0c843bc87b901150536007800d0016305c04541398d4e178473a411982321a6c0028e2c82330014010808b001e003400586af157a0ccc3b4883a820b193c2ef863a81eb03d40814051811600ce006800f001600cc45c800b001a003c0288268806700cc069c757165901460198761165900ce13985c3004e1f84006800f001600e40198051000a008477181050c820a540698223043e023416682e305de06d43218e571d4e103c08c88c7165e0f544c4841904c213a44558c9711ce33b208cc52f186d04167718273004e1f84007800d0016041439f873905a609ea082c051001a003c0058039027204640be81050e4a22ac47388ad16b63b8c002802104e6170c007800d00163a9c0ca8ced00b6053424686a9118e37d472b41199156239c4568b5b0f223b8c002802104e6170c006800f001600e408c8ea719da325c3988b29118e37d472b8c1705031d6c34d41198f223b8c002802104e6170c01387e1001e0034005803300022c7417781191cae140c05382d3118e14bc3ee417d84e605f41408ea7020b19ac0824281916a221c45588e7115a2d6c77180050042170c01387e1001a003c00580390f2233b464b873110c22ca42b888c70a5e37d42dc827b9cae305c4c441058c26041213cc48b11f109ce335829504e62cb402887c5001a003c00580390066088c10f82e30916105c38c8607174d09d614a866b1a9109ce006800f00161d5c45c876104d32c44418419b8caa117a07acac90335009e045802718e2325a013c0270e52199c5988e57000a0084771800d001e002c01c803304ca319448285c3118e3a9c29785731da1009e028800f001a002c01980f5004e395c5968c171c9903d63348b6e804f3d4c59680f500a60084006800f0016231c77180390066099448285c30b5a3a9c2978027192e13d421c40f59dc615f4167800d001e002c01c803302d61cac04681eb0cce2414280841902de3a9c1de88590382191407a8e5282d714040b542678ec620ea132c5070cce2f32130c73d01161ce432082cd001e0034005803300a2098404686471696215a130c2cd001e0034005803300a2223c13042638f9e3592130c7f510ad09160ab856c8487113422985d8848328e429d8a80847b1cb466d41939e2a01dc6e485d30bb605440c9422f8e5a1cac283866109161f4c5678b3f00f20b9c5fe8c9f08ea106a116c7b1191a1ce2115c02502ae17b422983ab0486017a114c055189508864bd8005132d087600289f0843713f474541df83be19443958b31144e00143ad8a18840f221443b8cc083bf04fc175878303bd07de2a08874827f19443958b31101204fc63c41df840e077c10986510e5607da109c2990f8e2f7419c87791676156c0a58802840f19443958b31040e24646ec89fe840f19443958b311a6d07966bc8a3a83bf1cac0f2803f0da619440ef81cf1c361abc0fbcb3118f107960f285df0ca2077c0e7860d0e560fe43a641e583be073c70d869f0d5e1eec73d41df8e5619440ef83cb07d22d740f241df8bbe19443958801053a310c0ef874d03ca0fe46f6872b0ca2177c400829d1886077c0f2874d07f20ff461581f103f20abc73d41f184e630620f2c5df1da600fa0efc7c70ca2177c3958801053a1c9c3dd89b4809b013407e41d18b22174a0e3c75f0ec229420cdc77b0d5a2d620c3c6af1a0103d64458893153a20e45b882c7040e03d4156416b8faa2eea08fc78b14aa29842978a3682071de43bb833b16b102e61d8816b086900d60bb810680370104177826300020a543fa863d00a2061400d805904ba093c12d81d312060e8c08f817506d21f3c281811901a228b401a863107fa260201ac4170df600d461f8e7a806b1c6c3438e7a80370104000829505de1fd431e81f30036061402f81df006a1fa41f483cb082e02e40fb83a302ea054c08c40b98e0a061a01ac2ef0172066a00dc05b00ba121c0ef83d316be0de420b400185de010401a81d100021964131886f0206017c14a87f50c7a071c0288185023202ec00d83e90fd1071e24382610daa08f2000c001006d06663918725077500061a181d10002140c28482ef052a19ac5888b3b13823b6c2278566806f19ac1778041169600d41778037014e2f1c0c281e5033208340e381d1043603bc13e84870e261a8c73d41c7800213dc28480ef00f209f413d81070f4d066601a82ef178e0afc1c8863c823b0a5431c4037800213dc28185090a1a0bbc020803707b6100c1fe822f052a18e40f1811d0f863434077411d90da04745228a41033228fa08ec86d023a28d453e8a5f1aa614ec475411d823a28bc51881998c8634bc3fe411d823a071c0cc81c703e221d45ad84a51b5a14ec3218a6a83e30c3c26187fd0af229d20e3c8ad11562d6c47384a5061e190c6d6411d8e7222b44598b5b15c6129430e8dac806f07440e3803700f204720e8c03505de03140c58bc6838f01d408ec66b020b0a54077c2ef020900de1778041006e) (ReplayFast.packedGroup 6 0x1da4528400d807a2cec0aa86b71586050c3508b3d004a1c7c394872d1b9a003401e86b716ce2b0c0a186a1167a1ca459d814b004a1a3c0ae8166801b0bb400682b882cf1ca4395871f1e120c641ac81c70606279a0aec2bb1e1100f610a87290f8e1ddc3bc803d00ba15742a98561089e0d4c0b3885b02ba00e43e387770aa6373a1a9c7c70e5a1ca46e6832106a635dc6e7890514d10d4e0ab885b05760d3201ec2150f8e1ddc3bc815700be2f3c5918c4504ae1c6424587c70e520d4c2b385010eaa373c01e43538e561ca43e385870d8908563e387770ef2055c3a6821500be2c8c62282570e32172428083fd06a600143628c3f110108563e3874f02ae017449c855d0ac2113c1c5885b057632ac1a641438f8e196c35783a102861c6c3a787770ef2055c12b838b00be114c2278ccd042a216a0a1c6af0cb61f1c0a1414182821dda1d0c6af0cb61f1c38c83a10d5e196c3e387190e361d343bb87791272055c02f840504b633321d0cc2716d509be13e826f0e210e5e39487bf0ef90e563d1836900150e3e32e8c5e87031c4c1c9870e86fb0f3c30742b388ae0094159435d96b20d1446140f383221f3c1728343172e0e8c079829316762d641ae437b832214242ee43798ab232a21aec34306ab1f443c040ff8ef603fc3bc43538eee37dc3bc429d8bca076214dc29b053a01ba05fc0bf00dd0cde2ca8336869f11dc083433f8e361c7c621433b8e521ef43a642ed85da138a09ccb0708a604e219bc59700150a86150806e866b13f43e98af2864f005400887e90c4e182a187c6cf0da2002a185c9171ce50c0e5368a7513fa27341678c2510462b7217ec29906390bee36f8b3885f3126424b806e85d328e4058c5050161057633682f913ce057451c85010f8e2bca0aecebd0942057425088d10cda0be44f382e914c6295c6e6852f144e1f2c479826885f319b4175803914261f1c5df87550a0204246ec42e98f92141c57942bb815615943e382fb015614b42b2803905760ba417c88f3142e274c4f58ed113450bee15d8a1485f3344c50c8761144d007e5e08b5b003d0bd656c8cd885e7169400542e98ae202ac2b282e90e521e7c3d1827f06da2bd400542e98576289c05582bb143215d450d42c58e5a19b45c142bb8156159417883331aee1f2c22b856702a22dd215ac55102110ace18c8b010296017a060c0c100dd0ac624d8b72855b08ec2e242918fb20bf2147c36906ce009a145c493092201bc390828587aa2e6a140c5df0c9a08620edc25d03b5086629f82188133179c225891d013109de4b88277043f0d8c005419b893a126c037416587de1392039c179166901c64d889fd02ca2922037c06f00e601c400540998ce618d203ec19b0d422a046c4819b00fa0a144fe828114fe289c04c828b043d026632a86cb052a1c5c23d86a318a21a845408aad14c6179c45588b5153a221c3ad8a57025e0264603867b0036347c18d8e4506b2108204cca810eb6295c58180990a5a0904247852881332a043ad8a57136a0264295421f8e7a29fa0cdc07d0caa1b2c4668a2680fb3a0c1428a6313fa0a0453f87db043e1a3c34f8aad0d4a01f438e871f0e66066c456873d05170b6479180011361066e32a829505122a045ad88bf0eb6295c0cd8a39048212943b880a71b120c84354812f063a279c467863d0719066e5248655052a0a244fe8adb07c626c416c80db0e7a22ac54e828b07920a3c25d83f9058e078c0cd428f819603040a9842111461d741ac899b14250a2e0f484210eba0d64145407d850a1f6c32a86cb0bce18d41ed89fd050229fc03e828e843f195414a89fd0d960a042f38a7f0e26087c31a83db08ce0a3e00d8e451362292416c80db11b1087e10f81e3052a1b2c32a871313fa0a042f38a7f0e661a145248465003626c416c80db051b187c39e428b9cfa284a10fc2950d96195438985e703361a1c20083f70fea087c5a382e3119d0a2636585e70d461c4c2228684850b0a241424129825214a2144c7d9144d0a161428295144d0a1e35184890e1d0a1632a86cb1a8d0a06140886d12ca1b2c13a428398a20d8c1cf42818f52179c53f86cb0caa1a840a288cd06162d646ef427b85e613e43aa42738ca21cac4d0426994920e345608de682031b5c36a800a813b179c36a87c30e5e023c407846f013a04041f042678bce3a92130c5e716f5094e3e085910f49092e0d081f8844700b40178213858e249a0cac2ef171905f63328be2829f0b9c3eb8754829b178435381438eee18240a0c45316d5034e3bd855f179502363448abb0e2a0ee4241843281171d043d084770f4500e63e3803880a70a6419c831d050a016402e82530ace170201cc3390ef600e404580050a9e014a01cc3390ef21dec22b8039053200440468bcb00be23bc04b8a70811b01640aa894481170ce43bc877b08ae00e414c8b0d04a62d9c02f814f02aa068c4a2403985320ce43bc877b166e2e6435d814b0ab6073c142400d85ce0bac4dc82cd001a0ce410987c716850036300887d109e268c4f58a1701b627fc6f78adf058e289c1ac81eb0e521ecc3d086d3143d002e0458b2d001a003c005803901a6050c04641338c923442045ce4d001e0034005826701161d7c028813282330ab4154814104961fb2069c08b004f009c006800f0016034c45c817d1076)) (q (ReplayFast.packedGroup 6 0x8c11785df005232940e683fb049e386c15fc69f1cf5093e002802314fe2a045318ee1115a2f2465289e7036a0764154829f06420cd409f41cd95b615444d586b3065e2c241e781cd049e04dc10dc2a1063901f62ef864f00fa024656d8551012104fe0028e7a80fb00141c6864f0bbe0dc403e8e7a8053001401489e7027e27f479182d114fe26c4513866305d212841c641c58cc6038209fc023139a0b7453f4029859a0014014813f03aa008c4e681c514fd04fe66f82bf004a30e2014c2cd000a086c53f80230cc60cfc3a782eb0b9612cc09f802884370554002873707b2073c0eb81d500be273422b845305c208bc4d8821b0c110f660aa82cd07b20adc39183f596be30e21ecc737000a009461c85df01c218442298c77144d0ee60028e348753066c1dc8e110a510dce09a8abe866b07ec4fa800b06c621444b442e78caa03820b2c73302c90b561b08ce3085239f2132cb5b01690936428817a849339cc0838522845f1934070421b8bc602ea094c19b02ae054c09484310079064e3ae8a1282e3096c0a9805e829f26540558f488047289c02185010046279c33387d515e5010e242876b0085008e011872b0cae2cc4513411586e60a6a011ca2718e224141738a75139a008c4d889fd05aa07ac22c8a4901b604246e68d86821f08a45488ada808712346c440238cce092453a85070046053c4cf89e71362010c4fe89cd0cce1f4c19a8265141228e41ed88a114d9008e283810f001a0cec01181091329043e0c985070cce1f4c3aa848b10d21c7408a84bd021e3afa08ac7d310d21c7438d86671c0e10040c985070eaa122c19d83c907a208bc132810f022a086c27f85db02e201e403a85b082e3327c0b8843312f21bac379824d0d1508be6fc807908ea327a0c9c48b0fa6199c283804304ca10741d48465045e0f642008e07032508be3e986670a0e0fd41178b80891b02ac4ca42eb85d635ca242c00d150107de0fb84c288ff0b9c0f640f58f9203d223dc6cb0d0d0fae2f987371b76190c03e8a7486fb0df42eb85250a5211bc005437d826a2b921a4c8950c390c460068281800a31e20d5cb670692158c5b38b9903ae06ac15e872306fa0a6a0d5cb6703ae158c5cc84b50c1e1e541f540e58e6606ac27b80e505020c4223ccb990f0111c63988cf90f420dac179446d866e2f84005433b8a0e199c19d446b8312002a233c8e31cb22672232c05b0912114c635445f85ce116628088e085e7168c17944558fb20a542458c6c881f120c207444f8a0e053a225c75d01a5110e3e084419a1e10fe19b879e887306243ec86fd09120a0a21bc597043110863b584190575106e240800a883300146c2441584e2002a208c58f0b26002a207c7c3119110362ce85990015102e3888d570dd50136059804c84330da464340e38e66102c69984db01ca038c10c440b8e661c8454482f888130cdc3d244078ca61204387403b8f8600ea10ac72f0da6192c70d87c3107a09bc1254195831208520c8c1910fb20652202c4fd1711100e395816a880313f401143ff834207621fac65b163505be0b784ec87d7178c03743e79b9e284a069c00d01a50f9633289c6811b034c046815d91020572069ca111e9200144aa408d81a6284c3db808c81a71f3435087511b9d023600286a10d9a377c2af8b590aba023406943e388861fea019c295091619ac13a87190d421abc35b8b3b167a0a440c7847710e20e7c13f803287bf2f7c3578b231c361e040e98b58879b13a44ae404d809a129204ac4a1012908a60028228878f00142fb422d8a7608b21e1c0051c510efe09888468773066c79542618d96098200cc0050031034636e862281871244068406f818601ba095c12b00dd0496092806e826304c403740bd817a01ba05dc0bb00dd04de09b806e81a3124c0374097812e01ba009c01301a104ee009813a8023004409d43af946e1d6c51540eb94aa29842b98a46813f027c07542418482298a1d6c53b189d0c2e3b9830a8757282c05f82b8874f0c1c6518b028737341439e42a1853e0a8212cc333010e1de422b839d0736054412c805e859f07ac16786451d1d0e861b2839c81c7038c647416182f205821c6c10907171cac490435d800a289a1a9c3f11b050c0e1818005001a39ea181c00d0575081e10385ba8577367c15d8a7885ef164467c42ed8b461b6467c42bb8eca29520a1c1f3121502962e6835c80bb017402c856710fd0236128825701190036333800c811701dc03a86ea807b0294037400d807a1f1c0068bdd01161a84784408b8f8e00345ee803d0d4200140ae400d807a1adc35081430f8e2cf45b3800d0de60bb43948d130f421e7c01c874f06fe09c408382970576022a176c03d0d421adc56181af838e295c08dc76514f5003601e86a10d6e2b0c5b38143167a003415d815c80731e840bc879e801b003401c87c70e9e050c01e86a10d6e2cf408d8d13035e2ae4176800b020e1b6c3c742ed9676054401282f7042b0da41cf41af9ab62bd20b3c14b1afa0c640d7823e823700f40b3800d00721a840a187c70e9a1adc5b38ac30a5a1a3c28681c713ce27345368a7502360e320b3c00d00721f1c3a7874d007a2cec0a886b715861a840128e2b05ee0e7c0b3871707fa36ac67784ae82cf04041b1815c807300f435b8ac30d4200e40aecc69141a) (q (ReplayFast.packedGroup 6 0x2244bf41df8c96177c0d9cee112fe1cf4044c48b0f521eac4cb896f0e5e1b4c21b81f10111015e02b89630132263c0d5c2dd008e01940248063008a018464588ff038219240a2c20b024320dc4598090821f00344c9409980e20c0a02bc057131e1cac3288b3112dd015e023804900c2018c032804500e2015c049c0931325015e04c80a700fe020409080570f5225bc1a182b705ca256c07e881b177a2d6c45a80911306177c08789730e7e1904253410f819606ac23c40918c921cfa02bc1210132029c02380650092018c022806100fe020408788ff00ae22d45de80fd12b6024415b82e512dd04861668091056d043e2ef80a700fe020439e88b5177a03f44ad80c51732386204cc96f01323b544c94099808e01940248063008a018403880938eb2241a048c34312dd01c6041807f0ca605144c98091013225bc03881df131e024c38e871f0e5e1ccc4cb896712ee0b5c0d4873b036a22cc45588b5106e239c5de86cb0412078c25783db0bce21cc4bd83ed07d206cc090810f098608a62bc897e8367235c7ac8288824301fc04080a7017603f44ad410f836608c40874093828a264c3298091013201c40ef898f0bce020c03f8739116620dc365863703c6072c104407180e204844c7407192de194c0a280910132179c0ff807f010219244c1869f022a0e3c03880930fca25dc4ad82e11cb622d44b38bbd01f7036c07d41a984521cea090c1451326077c0484099932625bc3d48099131e1ec43d5812081331cac5c240918122026470f8982813302644b18145132607fc2f981a90e561cbc4c789970c920b741208b4915e106a632985e703fe099c46e81a884830b743d58ea881331b2c0a289930bce090404c875d12d62aec198896e8483194c0a289930e3e30fc1f083b1046f0a84117c75d12d5026632986cb028a264c2f3875d12d60c741f08687155a0264097872f13290266556812f013108b64b7898f120a256a0f0c757132d02462f381ff122202440f0825d08f502460ff89110ca62d1c303809084532d2410541458ca607fc73085e70d961a8434386850e221c3c0a2826d088a0a5c0e6cb2304c5072e16b89668243265c0e6897e821f0c2c11b40938bc2024a038c5e709d5010e21782290546002a001c76b1b1236144ca8003039608b403882a10242044c021810f0ee508b63b58d891b0a000c55681cb932a152c0978331055a26d4127410f865e0f1a038c5ed0862015454887728007043c51c876b160a26546c28d89004629fc4ab899714c60904038822f000629b41f587391a0e22b445983bd16b62b8c0e584a5014e091c14c89fd045a279a123c02314fe26540018a6d07d604840898261008626d453a856f090e091c35f830f0c2e0d8c09a896902ee0f6c056803c848f1a5c389870f070217b41c3813706310486214822918a2017c16a837302420f1a001c00303f627d402a8043165a0a8421483631cf908be6c2876b132a2c140878a3914c6008c12080711b1229fc198822f07d629b4001833500aa0a82117cd850ed62654582810f1472298c011824100e229fc68383bd048e17841178608848f043c3b582411472008c53f8a630e7222b45ad84a5014e36146c4899500b627f4198812f055a0164582807112ae265c536822d13ce0a6447d83c506e609dc18784811e6d08b639c88ad178200742fc876f0fe501c60118a7f1226255c4cb868f0d3e2ab4536813d07d612b4683822d0782091c19481bd00e1043e3b589951b0a3624247810f155a15440978331049d043e08785ed0bde04dc1148043122a2b6c62883c6845317b42f781370e461a0c2148c510639043e11482d5021e10a42178c5106e6002a087c113021d08a6150829f0862043a027cadb0491010e08982288047008c02785010085093e294837d08620a820e8cb5f0d663d3a08ec2ef023907363e2872f0dba07320e2c7c1038a139c37881d0848b11f436c846b0ddd090e62c80c2838b1f0417b41bb8f821b6c19b81c50db2002c30581bb0c1d07363d0879f06ce0cda0e2c71b0f4506ee3e081890486001437c86f7032a17642ed84b10489067e1ea828b097d064e32f88cc82c3294c3d88a4a82bf0b4c4f841098cd62332078c53f02c102d615284671ca102be27a89248123179c23d407d85a6259a038c739115a2d6c0578d07016a3b2a027c925144d00a664882c68007001403e802900060ee45404029800a03840e280228007001400185e11b09000e3b5800500fa29d4014807114fe000c4f38c5b0ee62b6c5318a39057e236c30489cd077a191c0274003800a01f40388a7f0ed60d7400187a910da0ba43b94071800a008c048810880070d740028003147207346524003800a0d740c98a6313fa1dac03e8a75005217cc296891312ae144411084a10eba3b847188a13115a22cc45588b516b609944738887057e10644fa81fb0016056c1b189690ae2145c20685b50b7201c43458a491af610f4078822702be38840018829156a06ec0cf4193800a1dcc2a387d905261acc38887191aae17440c984390bea002a03ec005144e001403e83b9049e001453f82eb14c6177c0148a810c96316c56d8ee1115a2d6c15f8609077a35ea15fc005057d0bae2ef87730a96075c1fa424f8716008a03ec00500fa008c117824f0ee61f64174c2930d6635a2127c0051622) (ReplayFast.packedGroup 6 0x19ac14a8a9b180a0a3c1cf41458cca075415b872317ea0a6a04cc099028a05f6110876912d5051604c81418ec625aa090c7a9002e257c3d787ab12fe25bc4c980fb88aa00cc35a8b22818b024c4ad4099813225bc1b2899702821d5c4c98beb162225fc4bd857501e5026602181a9006f0184031804700ca011402484cd006e05044cb873112ee08843d48099110a03ec4c98beb17ba25fc29680c481f705044cb871f002e257c3d8896f12fe09d422a87970566091204cc7a90e3601c44358789176a024c496895b130603ec4b08145132500de01b89770e62265c4b780990e3e1c74442875f13161d5c4c98121134a3bac3b085711ac625ea01bc96700e21cdc00b895f0982026439a88850f0608844b7817d02421cf445588b5153a2ef4049895b008200dc2848c0312c603541a84099976a02620d4c73312ee1cbc4cb8aff0282005c4af865900e21cf445a8bbd0126256c00d896e82670ccc38f808705661de2021c96700e20194031806100920114023804310322ef447388b50266256c0d4899704421cc43978977099a33b4496897f130625bc0c3c8e9030d06a6038873d02831ebc3d5897f17d6264a021c071002e257c03f806500c601840248081008a011c02188b50266256c07e809312ee1ccc266892d130625bc6ac896301661cfc4b9864109d22092099c8b500e2019403180610092011402380990282265c39784cd026603ec49688fe8283005c4af896f05de1ea43d58259132504ce45a88430e3e1c6c038801712be24b44c188db0cbe258c3058609036a07240e982a906420e3c1e58319020704ac02f404396c620544438043132e0884398872f12ee024c4ad8133028205f408181878eb6264a081c7b7020505f64bf85731dd5051638d801712be05f433289730c1214cc67d41418e36005c4af87a9028a260c32f8609077a05044c9817d0c5225ca0a2c7a912ee0184031804700ca011402484cd0e36259c038892d0c8622cc571814505821d9430c898b0eb61afc4c986850ef22c1c6224145802e257c02084c709e60f6c4bf850904f104ce3b2898b0eb61a844c940fb802e257c35789930f6225fc0c8896e8127259c038807f010203ea021c8870e3e1c74040808512de04cc4bf87af0b763a5c2b885750a5a25ec292812f0a46010c58089ee80871c742918525026a01940318061009201140238b110086024a099c96f0afe048638f87d10666040c159877a809b01344ad40f380e2398a066c7b10f5e264c4cb80c98d5e2d02062c081010a16f42db87af0ae6088204cc0710e7901f62b98579044101c64b7807100fa258a041c7c306862a6c11a407180e2256c16c896680e3005c000895e805322d44438e96802f00a44c7806100c6011c03280450092005c2668647010601fc4b382d703d62c9c104405781aa0332014c029021d013603f808112e614bc026402992de015c4b1806100c6011c03280450092005c266807f01022414638895b11c625dc4b380db03d600a202bc96f12ce02040428667089e2414638847f12fe256c4bb89970af21eb4103401792de015c4b18017008e01940248063008a0184038890703fe02644c780c511fe04cc4c981ab034a0772062c0570132263c00b872303fe192c06281a51bfe181c1e582a112d608543b18996818b015c4b18017035630544c983cb046d02261e484b680af01c400b829902b9005e023804900c2018c0328045002e23fc04c898f0c92015c4b182dd02423a3202bc0891326011c024806100c60194022801711fe02644c7864900ae06d40c3814512de2c441a187a9059a0b845ff895b0192031407980fe830f011c024806100c6019402288ff0c92072c0d44089808e0124030806300ca011400b88ff0132263c3248057036a01c448383b5112620e40e5820a802f011c032804900c601140308071120e005c39780598ebe265a00bc1ff00ae005c32685df1b5618ec36b824a802f0fbc4bb83e907da0f6c32680570bbe01c41c7843500b21c74395872f0c5a263c4cb896705ae005c67587a90f5625844c940178ae2160c2bc897b12fe148c245877304aa005a02cc07100b20c0c4c740598c9a177c02c81871326022402c8e5516be177c1ea83ef12ee0fa41ed864d00ae07fc0d98997055e06846ff80bf018612fc118814b11b2035401e41b3836613ec281897f12b615e46f082e117a21cf20d9cccf091e1d844bd405980e20fa41f685df00ae0e3c21a83ef12ee0f6c32681ff12e606cc4c986af0c120ef41fb83f903be258c16e805900be095412d8719157a1ea43e68997045233aa02cc3ef12ee0fb41ed805903b2205c0d082af132e07c4675839b0ae2160c29686f512f507c602c87a90f5e216c4bf818f16b2227a0efc6af0c120ef41c781d7039e2a7c5a7805f017e2af44bd8231132e160c67581f70f5214b43c041b387de25dc2ef8057071e0fa41ed864d036a020c03f81df12c6075c0e7805f017e08c40d988b3115620dc4738203098e078c06a81f084630b3415c834112dd07c61f485df107a0abc0808997024a1d8401e819b12f5077e2ef8057036a020c03f82dd03be22cc41b820303c60abc0f041df808e01940248063008a018403889070266260c16e81de82670b740e0864902662f6c1054057808e01940248063008a0184038890700ae1d644c940898f62)))) (q (q (ReplayFast.packedGroup 6 0x1f663b86b1176101a6026894f0f521cec459806595c63692030c04d129e0194030806391562a741114061809a2f5c4a7404d8faa24ba01cc061127600b4018803900c6132c43a8b5b00d2255c19d893f009a2ae4632891b126637d4491847f125d00e601c894e80e31d944a5403980c224ec01c875b12a500e66008643128601a44ab804d098200bc01887b50d5e258438d817f10f22b8c31086bf0f3e37f43d08711007211a420a406980c21d8449d40638b0615cc011833b127d01860168031000a255c030894f00c624fc2bc87af0992205445a873900c2253c031893f000a255c3d78031005a15e42648815116a1ff44a1802f10f22b8c5dc894b0d3e17840268647123e3adc491873d00cb0b4c493406380c6254c588892e80c701844a7800512ae1304017802d00621eac469817f0c8e190c43c891f12862b8c5dc894b0d3e11544974061800a255c00680598eae254a02bc943005619a448f82cf124d01363208c008093247c023c2d7124d0116508875b1409010e4aa876914a900de11d82330262049c213805e80671a843e78779001a2c8c2438037006629fa01bc34516460ccc3e786a10d9a16ac5838c82806700341998f208053003452940178052005c4bb803301020214021897f00fa081c4b34029805208b200bc96f002e257c01480af131d00ce014898f021e00a44c7801712be25bc1788669008625fc3d681ed132d00a600b895f00ca018c0308049008a011c019802911fe00dc3208643130e010c4bf804d0f5204843d8899712de264c369872f16da2e4c14a80391ab601a2026c04312fe00cc00b895f008e0124030806300ca011401488ff006e190c4c381f300e201fc040818912ee0be439983ef0e7a03cc45a8571177a136c27284f700ad010e00b895f0086264c4b787d901fa0782021c7cd002e257c07d896e806f25bc01b80290066005c4af82950086265c1108005009a25fc3d88059132625cc02e80830a5e258c3ef866b12b6161431e404d802e257c01b87a9019a010e01b804312d600cc0f1896700e233943014043808604844cb4043806600ec4ed8365000a1ea4021897f0f6201644c98c4106661de422b8d7d0acd010e3d4801701fa257a01bc047009201840318065008a0134483875f009a05744b78997008e0124030806300ca011401488ff0066078c03887c300760d942668b530d7e1e840218036809b01c439d88ab153a00cc0f18967009a25ac301817c809b01c401981e30e7622ac54e8967009a0d64161404d92de011c024806100c60194022802911fe01c401981e3009a13345a986bf16fe07f45ea880f132e01442bf404d80e21cec45a8bbd11562a7404c896f0066078c4b38071009a25ac30182c3132e0d643e18b92809b005c4af8655052a0a2461f86cb0bce00cc0f981f50136314402f804d12fe06244bb835319320a8409583630306039c126404d8fb2063c38b828300990266365801712be195401981e312ce01c43978733132e25dc301818912de25ac4bf82950fb20a1c6288e150189024e17c83ef01c900a64b7809912e600a400b895f0cbe00cc14a87d917be05040c389970126103c466826f054e1b4c1b481fd034206ea049c029030e265c04c8973048600cc0f1896700e21acc0e8855712b607144bb809301b62a3a0c3c029013225cc00b895f0cbe1f6414a8bdf0afe05063578b2306f1026604c8121002e257c04c896f0f5200a4066c0fd132d0266038873d0052005c4af865f0066078c4b3807100fe020445588b5153a2ef44b782950fb22f7c04c860312d6356462889631c2a070c4ad4099805225bc0c38220805325bc01487c30f9e15fc4cb4029802e257c4bf8099019a264c0c4897702822d7c014897309d20f541458cbc805301c429d80291dc105064bf801712be0a540668993028202640c489770cbe00cc6ab88cd04de1c6415381a90356065438d862f0c1607240fe41ab8e420be40d0860a835333440f0419598163024628822e828302640c48977002e257c32f803303c6259c03886b108a209bc38c844d0c22072439e80f305f207f445585710c621ccc54e8614819b005c4af865f0d5e3b6c61d8b230ef1026600b895f0cbe1ea43d787b112de265c4c980cd052a1abc49c8b23157901ce2448c8080b31ec44b78b2f13250136241800a8067026400b895f0066261c026805912fe06244bb890b19120fbc39085e70bd617a408086d300e6265c1df8140831301f40794059808e01940248063008a018400b895f0066261c32c809904ce241c02c848b0cb21f043698d0d087d00ce019804d809a25fc09089970f52005c4af896f01fb19ac2458d0d066e09d422a82950db2002c0c48195004a1762026c1210442265c038801712be1ec44b7899301062cbc08e804d12c500ce019896e81d31f042218d0f0db211b2019c1a912d601c400b895f00fe0204042811d12b603a44c983330f9e2cbc019897312fe1cf445a8bbd110e03f42de80b30a5a2fb44b140e980e21cf400b895f023a256c0d4896b00e201fc04088b5177a221c685801712be04744ad809901020214074897f0b7616f404985710a6214ec4bb897b102625ca074c76b0fb2256c049897709de20d40748994835306a43ae899283531f3c0d48b23068e005c4af866b052a2cec63041a9802e257c3b189970f72) (q (ReplayFast.packedGroup 6 0x30b42a78e7a813308cc0ce405b826a016c5778c2d000a0a8475d83630a9e31e202dc05b0542123c0bc817708560264739405b891e0a8403b80a102f210ac739843500b604d41df8cff097e12dc0578005026a2ea473d40af8a060c5204cc13506323aec21483070252017a049c01500ea123c56d823f1ce612fc66c8425188a054c6288356810b066c09b8528810726cc4e4882113f1020654d8b9680ff1ee41b28132805724144d340198e5200640068994802f005c414401f8056005c00f407d802e046203dc02b002e02da039c017150501c601580170f0d007601580170039019e00b854280cb00ac00b806680c7005c3f34061802e2aba02cc01715d9015e1878b7a80330c44396872b0032140402c87290e3e1c7402b8e8501a6314403084bb06fa39bc33380b080c30c0c396872b0032140402c87291d0a034c628871f06e608141b0800b0e360ad40d340598e3a15345db40578e561cb422f8018809b1d5c011404b86721d1407f40478cd6104a016c7c305da00b2022c1e703de2712018c7c3000a0b94196829916fa0d940188d2b030a04ec00880bb0571010e021804480630cb41d0402f8fba28da015c02b12a61d6c49d80050eae255a016c47d001500ae4978b2f125e00ac018894f005a246c017802d123600c44a788ab153a249c16c8222805f01f439e402b8062253c015891f005e255c3d487ab0f5e254c07d893e80730a5432a83de805b00ac48f802f12ae00c44a78039128e011c01687a90f561ebc4a9893f125e0a5470a8b230d6a01ca023c039128e00ac48f88ab11ce015c0bf402d8056247c018894f0e7a01fc497402b925e01343208031129e19244a180470072251c2ef81ff005e255c499805912360e3c015873d0f521eac3d78953127e1abc591848b0f021c641498b58805700e44a385df071e00ac01688ab116a239c5de817f01f2012c39983ef1c12029c491863b0dae045412588d680b3011c1118039128e00c44a7804d0c92250c2ef8641109a20540bf83ef1c12024c02c8733064e18ea02cc031129e01343248943005e255c3578058808f00c4023894e809b00c44a780470062253c031873e809700ac0168e94805f012c49b8039128e00bc3ba8942805f00c44a7804d123e249c16b802f005a187c04840578cb20fbc27b80e2809b001449d804b126e00e44a3865919aa01c2025c031129e249c02582d905a60b5c041891a80971304018894f02fe205445a887d109e00e44a3802f005a1cf416487a900930d645c94031809200c4473817e806300e44a386570e5600ac0168819125e00c44f9844f080a267c48f89231266246c4718e94806324bc4338039128e195c49f8031000a11fc3df893b1246391c4998df504e6246a018c049126e24fc4ab8579125e00e44a386570e5600c402584c310fa213c0a7808100f5012e01c8403128d012601c8947009a38ba01cc04900c200e449b804b00ae250c32282c5123d015e01c893700920184705404b8092018401c89371b4a226c41c804b00ca021448f80571d220b6c497827b123502166d2889b109e01240308039126e2f14040c2cd0445019601c89370092018416289231b4a226c48f892700c200e449b8049047a246c427802f005a2032025c89b109e00bc016821300c200e449b80490e5a0b345a24049929e0184017803100ca255c025891b125e01244938081123e0bbc14a822310962b8c310861d0d7e190432188cd0e2e11444a186af09020a3c08b4081805e00b432380851b490126024807f924e0b4c00089228097253c497806100ca255c03e8039126e012c03f82ed051d01fe01c8937005e00b401882530d7e188444d884f0425012e01c893700ca255c03e8731005e00b449f892700fe0204179804b12a61ec41464081807224dc03289570e620184017803115f21e944a986bf0f6217fc310407f807224dc03289570e6200bc0168359051e0b242d18af5109e254c45b8ee080d31cc4366806880fb0b6449340698e8e0a3c3d04065924e019448d82d9010224fc03e82d900fe250c017802d006201a44a58bb9010b226c42782c680d3197c3c180610d3e17840a688db08aa248c76b806880ff00bc01886430c3a226c427807e80cb249c032893f01020b4c16b8083924624bc000891e80fb01f448f4081805e249c016835f058d019649380610c2600bc016803100ca19043238643123e250c020808101060b244258ae31772252c0a6805881070d640c8892e8103249c16682d307ca248a032c061005e00b4032884b059624ac03f82cd05a60b5c491892f123e0cb4422407f805a00bc163407d8c8e00bc018834880d30b7c017802b005a00c46988c57128622cc45a8ae3177a2ee407c894b0166178434f8d011265018603f892f009a253c01780310fb21f3c49f895300c2250c30e8ae31166217a030c04d129e24bc03f8061124600bc0158081123e197403481b503ae01f404183cb07a60a6c02f83ab059a2de2041c92f0f86255c03f804d129e1ea40188b471a46252a03ec061124624bc03f804d129e1ea40188c7707261ac424387130d7e2d52034c92f00c2248c03e8061124601fc04183cb05360adc16680688107183430887230bca178c5af80bf0579020617181450cbe075403e407f925e0184491804d129e19043238643123e250c0ea82e3028a) (ReplayFast.packedGroup 6 0x15c403a871b0e3e330408685b5098613145a881fd134e047422e83dd01ba089c4df8073009e06dc629826b00cd005e003802902c2027c3b58a530062276452588f71dc214ec45688ab116a2d6c5e4826511ce221c025899505760eb4252821d005a0d940dc801d147615c4154810d0b720c9400b404b800e294c04f802914963b8445a8887115a2d6c29d81610ed6265415d84a306ca06e42b8843a80630394065800714a6027c39e88ab11ce27c40258a5101d600b41b28a3b037200c42b880c081cb039402140eb932a039602580b114a1032e0258a510052001c0b080b114a9012e025866f057500b639887c3005a0bcc36d8eec805b1f0c3988ef10059012e014866f00960572040c7cf06860202025c7cf010e2cbc02540b18686098a008c0e50196039400880b10085039652b80e50ed62642008c0eb132a00440dc8a1881cb03ac52a401181ca266c183817302920042072c0e50d9a039a075cb2f1431039e6e78a5681cb2dfc02180b5019725f450c40c38ec62812052c7b917250226061808901c900a650c8029014a032c071c6f10de61f6435a8b3b1646157c0c7839f0bb202fe13f80b982f211dc00540a58196001c52980b913b211544df82dd09161f6405f878106f60c844d38b2f145630cc5e488ad0122029205fc00714a602e44ec8455137e0b7424587d916b20a4c38c86410ca6293c39f80290d7e22cc57180be818b1f643d28785081100a60658029014b23a45264029805202943ec80e7018a038c2e38707073d031607387d90052001c52980b913b203143c0868f1676063c1ce839f059a0a544df80910c9207043f140e78fb2001c52980b913b20c8459184890d6a0e0438a8641052a26fc16e8b20814b1f640528b230aba122435a85d907221c52052c7d9014a038c59d87070ff1038e24487d9117a028c38681b0814b1f64062878105222cea01bc239046600dc0058423085a040a014c0a5132a0294014848b1d121a840d740db86c2087a052c02906ca0da41b38337140a002c05287c50906103c38b80c50dfe34e2052c75d14a900a624580a504e20cdc0bc84110b620ecc0148beb14a902961c2837f070e176c2ec80a5019700a452a40b9805202e2060ccc1134d013e0038a530c8e1924527804f149902e65468a54813f001c529809f137e0b5c4f8409f9432001c529809f0002269c16c89f0813f2764003815f14a500a60148954809f19342ef8be30d3e19342ef8be30d5e013c3978e7a809f19342ef8be301962d7c06d80eb12ba14041ea8b5d0d5e0f5c073850319ce0f345958c150e4e080407c80f507b60fb41f483fd0172027c06081250542013c0cf815101e6177c41e81e3041a083c38b810506b203c407182191329038e3d48e0f0fb603f416180e2820b05ec1cc85710b4e383c071810502b20e22082c2c7109a20542648a1681fb213c45b895500d903e6065864d07aa30542ef8be3007e0414378821081eb040462440db82a600940cf40cb8c9a177c075895d0a060f5460a8be307ae2d7c34f80cb039e068c0d081a5055e3c2406d84bf004a1d1206dce6f02e20c72065c64d0bbe2f8c34f8b5f0d5e03ac4ae85030a02339c1e683d51bfe045406581e9097e00940a582b905fe036c4778955035903ae38e828b07aa2cac3268c1501d60ffc41e848f0bbe2f8c35780f38d960aea075c3d50186073c60a40e78bca0a12072c0c3096e12ec1e880c100bd038e00289f101c61d944fb40e3800a27c4071875b13f5038e4be89ea80db29f44fd806d135d036e39786d3107a33840fc8075190d033e223836e80a70db41b5800b0db21a840638af508de014c34440c78d421c6c3438053860a1de2025c339053203fc025855b0296068c02940298ed626546cf87c10d9a00a202dc05b018e2ab434e8e3f061e017c70980bc819b0bbc6ae40c594522d62026c0c5142a319402640c5818a00143ad8006818b1dac250814e80330064062814e803300640b58a24818b0cec0028ab9135e20b427a850101d6291c08f8a3713f6199c76889e508fe289205bc01902d502d66ec83e680570b740e08b651d5100a64ca82bb088202dc5ea8408800f28640068a55005600640038a51101e112a003c0c513b202d44df8905134e0b6c0038a4d0382003452a802b005234444458893161e2dc458b80d300760e5c52786bf017f314c4f840298056190401489d908fe2862014c007016a00ac4df8a4d0c8a293c55c89a710120b34632833b0e6e00a408f8a2b038230da015c02b1496008c181899501ea373a015c02b145600640b58a1880571cdc01480bf147616cc6e684a1023e27c406289d91da200ac50c40c5803228643338b30817f31c450c40b58032248450c4007800e1f5450c4007943202fc00c8b950e6e05bc5d08e0b0cc2269c51d847f13b227c405a802914560cec00c8a55023e001c76883230ae226a406940bf80321cdc014865b166227c44ec8869003205bc5d08e0b1456047c4d38a3b1b9a3b4205bc76b132a25543ad80b186ca2862057c199054101d603c8075020d028e591835481431784051860e812717bc345405b800a01d409a805b002a02bc04982990a2a05e40504093815e016c00a8135091e02c42a78e73185a0ea42128093188a399a058c13f015f016c24780cf086217b47398adb04662a4412f8cd88143))) (q (ReplayFast.packedGroup 6 0x2c11c86e10bfa038413887110e26173c3ed40219e92055c0a585d7055a00040054015800a3d242f68431004200540098a24804304bc09a8056802700147a480130042066c454852901b610a421882a11cf900860028f49004200ac00080da805700340028f490542014406a819b14fa2a4c18f8e7d13ca08e4224852b0ae2103452389fb05a63a62010c0051e9217b421882b100b605dc06d8061001d004e0028f490056014c018802102aa00fc009829900a100c656d80310a9a0262029c02b033600147a482a100a200f401f8adb00623aea01fc52d00a500860cd80051e920084006802b0a5a28dc0028f49150229f42f684310562016c06d803f00c22b842068e0d00ba291a030c23919c6115c0ce403f800a3d24015805b01b60ac4028803f063e08e4206405d801a29f414c82a113ca27ec15882d30ae233ac1cd83db01bd00fe006802b0336291c0028f4914fa00f42f68431056215c402d80db06322a4c11583bb07b600fc675405b800a0002029c0051e92055402685ed0562004c54980db017e16240cb4051801a00147a4896510da1dcc00080db1d7501360068a3714fa029c2528b5b115a30f401f80bb00d900fe0068a7d13ca0b4c4fd402b833600147a48529085210c4150837d18a22892010c2a100790006006899503363d245408dfb14fa243c03b807908b61b3c0fd842f00a222a40008a6b0a56291c2968c0d139615c42c483c314c21ce445688ab116a2f045ad88e7110e13142da80d50056069c3a18935027a1a3c51b84ad07c606fc010402b801a29f439185ed007a029c252802b146e01bc4f24001801a29f45408dfb1e92265403c8051033610bc295858908d201dc1e18571148e07ec53588a913f6000439185ed0bce29cc02687fd1156239c2628cc101aa26bc01e805b183600fa000c00d150237ec4fd899505ce29f47a4807900a2066c217852b08e601dc1e18571148e07ec53588a9034e1d0c34b893502ae1a3c02e820500a62ebc06a80ed1d320b4c00089e480bb003453e871f015e30fc1de8a0314e5014e0068a37132a2a046fd88a9034e05440aa815713f60b9c03c8077033610bc29583c30a5a3d2453e8205007a2ebc6d38295077a356c1cd838305b22f1c4d74051833610345ce8ac70bda04da026c00d14fa2a047068a471b5e130c023c7f10ff900fe006819b05ce0f6c0568047082e00f4088850e80330014003400d801a006401f844a8093068c0c6403f807e02ac003800d0091012e21986b9089212fa024c75b003100fe00680b7009a0062018c48f01b622a4217854d15b614ac6288233017e0c7439186c68053034c5074023804629fa010c06110c500762f780d6802f1e845838acc80231b343da86a1157a014c3d08c45067a1c6c5838b7a800f28640038a550022293c00e801714ad00760038990802f1d7401d8a04800f004452780291496001c52980170f521ebc0258a570042013c5c98369020e02740ae40178022293c00b801d1476012452b8029006200fc0bc8763140a2f9402e403f8022293c00b801d1476012439980290b5a0fcc23b803e806300445278017003a28ec024800714a600c44ec8029149a1f3c02885ad020201a44df85350d1e101a034c2950caa356a028c7cf0022293c00b801d1476012452b8051052a21c419980c280a300445278017003a28ec024800714a600c44ec89bf1d0a14d4502868f1a89012636182f2803b005c0088a4f005213042d387b90092001c529803113b200a40088a4f002e13042d389f105a61cf44558a9d0586078c00e836506d2041c239810b02b900760148011149e005c26080a50b4d005e00b8a3b0022293c0108a57003a001c529803113b227c416987630e7a28144558a9d0f9e01441ac836319d60b0c08083db038e078c0638bac80a30044527802114ae00a43b180511409005e0088a4f0042295c4f88763140a005c3af8a5080a32cbc02e401d8022293c0148a4b000e294c2b8802114ae1ebc0088a4f0ae2008400e81ae80431ee4361872f0dce0e5200ec5710022293c014801d1b9a1ee4047401d8ae200445278733004200744f840218f72060200ec57114ae373c00bc3330022293c0038a5300622764169801700420fcc1f8801c8043266c17c82d30e66179c27280d50e7a22ac54e82c703c61b2c31f401d93360a8418c8317026208e401040178e66179c1ac80db0dbe0fcc17d863503c6190473440118022295400e801706ca295c3af805114a1005e0088a55002e0074014805d80ba1f3c19980ff010e098c54d860502cd013e3e7833306ca01fc57c87a1069e21c43798d44808b0ccc3dc836500fe26a43d082f5069d00760088a55000e294c01889d9140a007452680291496005c515804f1b9e295c3dc8a3b18d2294430988f7043a1a8436682d300f63214084835b008a2a82027cc6914a2004452a80b50f7201a2025c0291496001c52987af005a295a00ec0e7002229540ae87b90d4e2cdc5918b0707a6028200bc011165e2952008c9510ed62654003802902c2294c04f802d0e7a22ac4738a3b06ca005c515801d0a5a1d6452880110372203c36685710e36131404d81e50a06022200ec00700520584529809f005a1cf445a88871156239c54e88b315c628ec1b2801714561dac309803113b2292c47b82bb002206e440786cd043a) (q (ReplayFast.packedGroup 6 0x474335829504fa03bc36a801a80af015c08e8041052a19ac11281a11302120400d88c513f6108441f812c80af047402082950cd608940d08e65093e0e8c08488c5030a0402002c2d1000900463af801080ab010c01d805e80930bf42eb804880a71de43bb803b164501463b28010809f1d9400c404d8032000c3b289e0805f00b401740078a52001a025c525000d011e09b800680871554003403f825e001a01ec135000d00ee2a98006806f10c400340358852001a018c19b000d006e32c801a805f2fac027402b8fa203ea013c665156d00962f5814280433c8c011401d9b76008a00bc523000d00562958006801b00347074013801a020a008c00d14ed003e00689f88017003453e4009801a278a002c00d1359000e00086cd00221ed43508ddf157a00141a28003164500163da8ddf00121a8400886cd000a055c1a6825704a2033c35585ed183e2b9a004c6a10f6a004436688cb0ef20d2c5e78003802e11244ba4001800204fc15d400180022654366800d0002001c3ad8a7d132a003c0098a6b001217b434283b10006190432180a914e5000e0068001132a010c00e800f001217b4343823905e60cdc342846f020e0db4003875b14fa109c01280030e72002c5328c5115ad000e00089950086007400780090bda1a1c11c82f3066e1a142378107000e1d6c119842700be000c38f8020800700044ca8043001e00242f6868704721a141d880070eb6000c00a8a730c6a3b34085402190a20cc45124015801a00740078001132a010c00485ed0d0e08e417983370ae2001c3ad8a7d148e22ac47384c50cf21db454e88b315c622b4342846f020e056c1db8227074a004c535890f08c627ec06e80590c321c9c14c89e505a6226403381bd102100260068025003a15c400080070eb6004c535800f000629f402189950542002419b82f3004203443428a730e361c8432180150ffa22ac47389fb001a001c3ad8a4714fa010c15084c5198203544d7803d014e02f405d811f13ca0b4c017402180022654021801d004a0a84003875b00120bcc19b8571002629ac001846f0d7210cc083803508920db4010800b803a00044ca878d000e1d6c005804280430034003875b14fa010c15089950f4234844fd871d14e600f432180a7004e1ce4642802114c9009e003875b148e010c33c88ad11562d6c4738095198228dc4b689ae804b003400e85710002001c3ad801314d6003c0018a7d0086265409180270e4217b42f3809714e6190c01284710b460bcc2c887a904721a2420f804b023e1ce44158512804b003400080070eb629f40098a6b0086000c00780270bce29cc32185ed0e3600740b98571132a291c012802b0d1211bc08384410f5205a2015c57106261e843d480470989009e34380370d09009600e81730002010c4ca802501d2041a012c00d0006025c000804302560a84003875b148e00740b98571002629ac0078a7d132a116c237859501a21a245398313061a1e843d487fd13f6009416682d305722792012c00d008619e4003875b14fa22ac473876d07ba2a7406a890f198201cc0388059135e272c5a98f13115e09ac4f2807b075d00865be89e4803b000400e8995000e1d6c0dc8a24803b000402180070eb603644ca40138002001c3ad8a250002010c00785e10d0e08e44ca801d05e6004a00ec001132a010c1b281b88027003400080070eb6291c53e8043132a003c2f0868700061a1401b8b7d13ca08e44fd82d306ca0cdc2378679020e1ae400e873d1156239c67689af00260c2430786091222085c44640138bc221441908012803b1ea40c9893c80272acc58f400f8d3e0004003875b00061da4021899500260054512872f14e61c7c38e871b155a0d9419881b9001e2f5418c885103b6009c09581471b4e0af41de8db0802b0034221880f14c9004e00080070eb6010c4ca801300762892009c00d0002001c3ad89fb14d629f44c8866f14e6005400981ff05ae07ac0b68d3116a622ac230826b0d922a7445282c702c60192009c001000e1d6c55680430026265200ac00d0002001c3ad8a7d14e627ec5568043132a32bc009c9cb144a003e3e1836506620a540628e6d15ad002e4078a2480070004003875b0086265406c8b7e800300147a48001026a000c1508137047617bc005868d16a20074424842f01b60dda005c0051e92002c0004003800a3d24000813500060c3c7094003893610c42f680051e92000409a812f00be000c291830f0d2d000e0028f49000204bc28c8aad00a900060028f490002000c1588431001d000e0068005000200543ab849b086214a43b9886d0055000600680051e920a84010800306320c74156823303360df43b9886d002600c40004013833605e40ba852b1b8a00f2001c0051e9200840098757000600145c54003801a00146288003085221b458185470109004e5128021000a3d2462884291606004a010c0051e920a84010842f0d020c7c06d8280804300147a480210a56149c0cd823b012600941564021801a00147a482a1004211dc1d3819b010a14b43b98adb10da02fc18f8239081a00d401e804d00631d5c015c003144d00861198ebb063a09fc12f868b0e4202e4295400f9c2611dc2f682331522097c18d8cd904fe003a005c135061d000600680051e9200541508021113a2ab409b80130002) (ReplayFast.packedGroup 5 0x2001c0018901002e1d8400180070eca29ec017800c8007001c00180b102ba001c05887cf0011000e0018007000a00643dc800b002601143b48028801700640018050800b000c00380330006004401140038006001c357800b000a03246748b23068a114c32e8609053a1842002c0150007001c5978017000e000c759800500161dac3b08a6d1226279c4e6801d147202440e0852f115a0dd40078bc117920f04180807d0bf1005600d8015002d006e00387cf00162cdc6ef8139164500563b0811a801f1d84007400b800e00ac0054003805e000c0ae400b8036005c0058007002a00bc0ae40158036005c08d800b800e1f3c00a8b2f0162000c3508a3913ce298c297800b004e09a200dc761002d005600387cf005a006c00a86af0cbe053400f8027004200d200fc0070f9e197c0a686af032600e4012401b8102001a00ac007165e001c3e780150036009a00ac015004200b43b58031006a1a3c59d813d006e29ec53180231226279c5368a39136229d416f80b30c8624b44568bc11792007c2ea82ab0ece010201bc02d0042005401880350d6e001c14a866b0f9e2a94591876100aa1dea01ac007052a19ac3e78aa5164604242058781011609fc07b4031800e0a5433587cf154a0732016c02d000d009600382950f9e038c2058edb04fe122459181b10145008632a8007052a1f3c01283ef154a0be4591802102021c5c035841a804330244388164802f001c3e780530d6e2cec02a8c0e802b00ac00340138e621d1c36082f30729001e00380031442013c003400998ba0ce414c8b771676156c0a58048800f289c3b08efd1cba1a840038e5d0d42002462282ad0062004c00a8baf0472013474d4015988a0c6c11980170efd004e3508009188a004c00a8233006e086a003c03b006a001c08980308027004c02580178086017a009c03b002d003e3b48a12800f00d40038009801200f4187400d8ed20232005c5730aea2922004c03f001222740234009806e17b43424005802600340078009000a016408487c30f9e00843ab800a809b1c8c2f680470639010629e85390656018c429402780b20422007c013001e0b4c00682cd00020a5402689e716d21d8c4e84009800a004c00682cd004e0a54004401b852a2cec3e7801a80130104335862504ba0892002c00f11aa0014004401b868e033200bc035002d003e00788d50026015c166800d0036009e35780008037009c02c866b023a010414a82250342064c38987cf0902121c4fd801b00be23140c58399066204b202bc00d0026003c46a8059059a19ac08e8041052a08940d0862515a2233c5d3805680b3)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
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
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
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
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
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
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h32 h44 h58 h59 h61 h91 h100 h120 h122 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u36 := (R u100 Z1799 100)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3375,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z954,Z4079,Z954,Z954⟩,(R u100 Z1832 100),Z2570⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3756,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1158,Z4167,Z1158,Z1158⟩,(R u120 (R u100 Z2043 100) 120),Z2742⟩,⟨⟨Z556,Z3926,Z556,Z556⟩,Z1428,(R u100 Z2263 100),(R u120 Z2897 120)⟩,⟨⟨(R Z763 u32 32),Z4000,(R Z763 u32 32),(R Z763 u32 32)⟩,Z1619,Z2393,(R Z3210 u122 122)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3439,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1001,(R Z4097 u32 32),Z1001,Z1001⟩,Z1880,(R (R Z2620 u49 49) u59 59)⟩,⟨⟨(R u65 Z409 65),Z3820,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u121 Z1261 121),Z2117,(R u120 Z2781 120)⟩,⟨⟨Z579,Z3946,Z579,Z579⟩,Z1481,Z2317,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z821 65),Z4018,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1638,Z2424,(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3568,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1057,Z4126,Z1057,Z1057⟩,(R u6 Z1924 6),Z2647⟩,⟨⟨Z454,Z3875,Z454,Z454⟩,Z1339,Z2170,Z2817⟩,⟨⟨(R u6 Z650 6),Z3964,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1519,Z2346,(R (R Z3078 u44 44) u58 58)⟩,⟨⟨Z860,Z4040,Z860,Z860⟩,Z1710,Z2464,(R u120 Z3298 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3689,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1105,Z4145,Z1105,Z1105⟩,(R u7 Z1977 7),(R u100 Z2687 100)⟩,⟨⟨Z501,Z3908,Z501,Z501⟩,Z1395,Z2220,Z2845⟩,⟨⟨(R u7 Z695 7),Z3982,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1562,Z2372,(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z897,Z4058,Z897,Z897⟩,(R Z1768 u36 36),(R u121 Z2519 121),Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3382,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z976,Z4083,Z976,Z976⟩,(R u100 Z1838 100),(R Z2588 u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3763,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1194,(R u120 Z2051 120),(R Z2750 u125 125)⟩,⟨⟨Z561,Z3930,Z561,Z561⟩,Z1459,(R u100 Z2267 100),(R u120 Z2902 120)⟩,⟨⟨Z775,Z4004,Z775,Z775⟩,Z1623,Z2410,(R Z3236 u59 59)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3472,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1028 u5 5),Z4113,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1886,Z2632⟩,⟨⟨Z424,Z3854,Z424,Z424⟩,(R (R Z1291 u25 25) u58 58),(R (R Z2143 u44 44) u58 58),Z2785⟩,⟨⟨Z610,(R Z3950 u91 91),Z610,Z610⟩,(R Z1502 u32 32),(R Z2327 u125 125),(R u121 Z3026 121)⟩,⟨⟨(R u65 Z830 65),Z4025,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u65 Z1670 65),Z2430,Z3264⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3574,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1076 6),Z4131,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u70 Z1940 70),Z2662⟩,⟨⟨Z463,Z3883,Z463,Z463⟩,(R Z1347 u59 59),(R (R Z2195 u44 44) u59 59),(R Z2830 u56 56)⟩,⟨⟨(R u70 Z667 70),Z3968,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1525,Z2358,Z3097⟩,⟨⟨Z875,Z4045,Z875,Z875⟩,(R u100 Z1721 100),Z2472,Z3302⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3708,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u7 Z1129 7),Z4150,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u71 Z1993 71),(R u120 Z2691 120)⟩,⟨⟨(R Z521 u91 91),Z3912,(R Z521 u91 91),(R Z521 u91 91)⟩,Z1415,(R u100 Z2251 100),Z2850⟩,⟨⟨(R u71 Z717 71),(R Z3986 u91 91),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1570,Z2378,(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z905,(R Z4063 u91 91),Z905,Z905⟩,(R u100 Z1775 100),(R u121 Z2528 121),Z3328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3388,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z980,Z4088,Z980,Z980⟩,(R u100 Z1843 100),(R Z2593 u122 122)⟩,⟨⟨(R u1 Z370 1),Z3782,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u120 Z1202 120),(R u121 Z2098 121),Z2758⟩,⟨⟨Z568,Z3936,Z568,Z568⟩,Z1466,Z2276,(R u120 Z2907 120)⟩,⟨⟨Z784,Z4010,Z784,Z784⟩,Z1627,Z2414,Z3245⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3486,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1037,Z4117,Z1037,Z1037⟩,Z1895,Z2639⟩,⟨⟨Z434,Z3861,Z434,Z434⟩,Z1301,Z2154,(R u120 Z2791 120)⟩,⟨⟨Z618,(R Z3954 u32 32),Z618,Z618⟩,Z1510,Z2332,(R u121 Z3037 121)⟩,⟨⟨(R u65 Z837 65),Z4031,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u65 Z1679 65),Z2434,Z3276⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3598,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1091 70),Z4135,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u70 Z1947 70),(R u120 Z2678 120)⟩,⟨⟨Z472,Z3900,Z472,Z472⟩,Z1378,Z2203,(R u120 Z2836 120)⟩,⟨⟨(R u70 Z674 70),Z3974,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1530,Z2362,(R Z3101 u122 122)⟩,⟨⟨Z882,Z4049,Z882,Z882⟩,(R u100 Z1730 100),Z2476,Z3306⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3715,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u71 Z1144 71),Z4155,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u71 Z2000 71),(R u61 Z2702 61)⟩,⟨⟨Z527,Z3918,Z527,Z527⟩,Z1419,Z2255,(R u120 Z2888 120)⟩,⟨⟨(R u71 Z726 71),(R Z3990 u32 32),(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1582 u91 91),Z2382,(R Z3184 u58 58)⟩,⟨⟨Z925,(R Z4068 u91 91),Z925,Z925⟩,Z1786,Z2537,Z3337⟩⟩⟩,⟨⟨⟨⟨Z35,Z3432,Z35,Z35⟩,⟨Z994,(R Z4093 u32 32),Z994,Z994⟩,(R u100 Z1849 100),(R (R Z2616 u49 49) u59 59)⟩,⟨⟨(R u65 Z402 65),Z3789,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1249 121),(R u121 Z2106 121),Z2771⟩,⟨⟨Z574,Z3942,Z574,Z574⟩,(R Z1477 u125 125),Z2306,(R u120 Z2911 120)⟩,⟨⟨Z790,Z4014,Z790,Z790⟩,Z1634,Z2419,Z3255⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3515,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1045,Z4122,Z1045,Z1045⟩,Z1905,Z2643⟩,⟨⟨Z448,Z3866,Z448,Z448⟩,(R Z1318 u122 122),Z2165,Z2796⟩,⟨⟨(R Z627 u69 69),Z3960,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1514,Z2340,(R (R (R Z3073 u44 44) u58 58) u59 59)⟩,⟨⟨Z849,(R Z4035 u32 32),Z849,Z849⟩,(R u65 Z1685 65),(R Z2458 u44 44),Z3294⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3620,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1099 70),Z4140,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1952,(R u100 Z2683 100)⟩,⟨⟨Z481,Z3904,Z481,Z481⟩,Z1385,Z2214,(R u120 Z2840 120)⟩,⟨⟨Z682,Z3978,Z682,Z682⟩,Z1534,Z2367,(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨Z892,Z4054,Z892,Z892⟩,Z1744,Z2485,(R u120 Z3310 120)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3721,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u71 Z1152 71),Z4160,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z2005,Z2733⟩,⟨⟨(R Z551 u44 44),Z3922,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1423 u91 91),Z2259,(R u120 Z2892 120)⟩,⟨⟨(R u71 Z732 71),Z3996,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1586 u91 91),Z2388,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R Z945 u91 91),(R Z4074 u91 91),(R Z945 u91 91),(R Z945 u91 91)⟩,(R u100 Z1827 100),(R (R Z2563 u49 49) u58 58),Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3376,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z972,Z4080,Z972,Z972⟩,(R u100 Z1833 100),Z2573⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3757,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1163,(R u120 Z2045 120),Z2745⟩,⟨⟨Z557,Z3927,Z557,Z557⟩,Z1455,(R u100 Z2264 100),(R u120 Z2898 120)⟩,⟨⟨Z768,Z4001,Z768,Z768⟩,Z1620,Z2394,Z3211⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3469,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1002,(R Z4099 u32 32),Z1002,Z1002⟩,Z1881,Z2621⟩,⟨⟨(R u65 Z411 65),Z3823,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1263 u91 91),(R (R (R Z2138 u41 41) u44 44) u58 58),(R u120 Z2782 120)⟩,⟨⟨Z580,Z3947,Z580,Z580⟩,Z1488,(R Z2323 u125 125),(R u121 Z2943 121)⟩,⟨⟨(R u65 Z824 65),(R Z4019 u32 32),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1639,Z2425,(R Z3260 u125 125)⟩⟩,⟨⟨⟨Z188,Z3569,Z188,Z188⟩,⟨(R u6 Z1071 6),Z4127,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u6 Z1925 6),Z2649⟩,⟨⟨Z457,Z3876,Z457,Z457⟩,(R (R Z1344 u25 25) u59 59),(R (R (R Z2191 u41 41) u44 44) u59 59),Z2819⟩,⟨⟨(R u6 Z651 6),Z3965,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1520,Z2348,Z3087⟩,⟨⟨Z863,Z4041,Z863,Z863⟩,(R Z1715 u36 36),Z2465,(R u120 Z3299 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3690,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1110,Z4146,Z1110,Z1110⟩,(R u7 Z1978 7),Z2688⟩,⟨⟨Z504,(R Z3909 u91 91),Z504,Z504⟩,Z1412,Z2221,Z2846⟩,⟨⟨(R u7 Z703 7),Z3983,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1563,Z2374,(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z898,Z4060,Z898,Z898⟩,(R Z1769 u36 36),(R u121 Z2522 121),Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3384,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z977,Z4084,Z977,Z977⟩,(R u100 Z1839 100),(R Z2589 u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3775,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u120 Z1196 120),(R u120 (R u100 Z2054 100) 120),(R Z2751 u125 125)⟩,⟨⟨Z563,Z3933,Z563,Z563⟩,Z1460,Z2268,(R u120 Z2903 120)⟩,⟨⟨Z777,Z4005,Z777,Z777⟩,Z1624,Z2411,Z3242⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3477,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,Z4114,Z1032,Z1032⟩,Z1889,Z2633⟩,⟨⟨Z425,Z3858,Z425,Z425⟩,(R (R Z1292 u25 25) u58 58),Z2144,Z2787⟩,⟨⟨Z612,Z3951,Z612,Z612⟩,(R Z1505 u32 32),(R Z2328 u125 125),(R u121 Z3027 121)⟩,⟨⟨(R u65 Z832 65),Z4026,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u65 Z1673 65),Z2431,Z3265⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3577,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1077 6),Z4132,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u70 Z1941 70),(R u120 Z2674 120)⟩,⟨⟨Z466,Z3896,Z466,Z466⟩,(R (R Z1348 u25 25) u59 59),(R (R Z2196 u41 41) u59 59),(R u120 Z2833 120)⟩,⟨⟨(R u70 Z668 70),Z3969,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1526,Z2359,Z3098⟩,⟨⟨Z876,Z4046,Z876,Z876⟩,(R u100 Z1722 100),Z2473,Z3303⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3710,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1130 7),Z4151,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u71 Z1994 71),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R Z524 u91 91),(R Z3913 u32 32),(R Z524 u91 91),(R Z524 u91 91)⟩,Z1416,Z2252,Z2858⟩,⟨⟨(R u71 Z720 71),Z3987,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1575,Z2379,Z3158⟩,⟨⟨Z907,(R (R Z4064 u32 32) u91 91),Z907,Z907⟩,(R u100 Z1777 100),(R u121 Z2529 121),Z3331⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3390,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z986,Z4089,Z986,Z986⟩,(R u100 Z1846 100),Z2594⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3783,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R u120 Z1204 120),(R u121 Z2100 121),Z2759⟩,⟨⟨Z569,Z3937,Z569,Z569⟩,Z1468,(R Z2298 u41 41),(R u120 Z2908 120)⟩,⟨⟨Z786,Z4011,Z786,Z786⟩,Z1628,Z2415,Z3246⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3508,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1039,Z4118,Z1039,Z1039⟩,(R Z1900 u69 69),Z2640⟩,⟨⟨Z437,Z3862,Z437,Z437⟩,Z1307,Z2156,(R u120 Z2792 120)⟩,⟨⟨Z619,Z3957,Z619,Z619⟩,Z1511,Z2335,(R u121 Z3039 121)⟩,⟨⟨Z840,Z4032,Z840,Z840⟩,(R u65 Z1681 65),Z2435,Z3291⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3602,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u70 Z1093 70),Z4137,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u70 Z1949 70),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z473,Z3901,Z473,Z473⟩,Z1379,Z2204,(R u120 Z2837 120)⟩,⟨⟨(R u70 Z676 70),Z3975,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1531,Z2363,(R Z3102 u122 122)⟩,⟨⟨Z884,(R Z4050 u32 32),Z884,Z884⟩,(R u100 Z1731 100),Z2482,(R u120 Z3307 120)⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3716,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u71 Z1146 71),Z4156,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u71 Z2002 71),Z2729⟩,⟨⟨Z528,Z3919,Z528,Z528⟩,Z1420,Z2256,(R u120 Z2889 120)⟩,⟨⟨(R u71 Z727 71),Z3993,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1583 u91 91),Z2383,Z3198⟩,⟨⟨Z928,(R Z4069 u91 91),Z928,Z928⟩,Z1789,Z2541,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3433,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z998,(R Z4094 u32 32),Z998,Z998⟩,(R u100 Z1850 100),(R Z2617 u49 49)⟩,⟨⟨(R u65 Z403 65),Z3792,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u121 Z1251 121),(R u121 Z2107 121),(R Z2776 u56 56)⟩,⟨⟨Z575,Z3943,Z575,Z575⟩,(R Z1478 u125 125),Z2311,(R u121 Z2936 121)⟩,⟨⟨Z791,Z4015,Z791,Z791⟩,Z1635,Z2420,Z3256⟩⟩,⟨⟨⟨Z141,Z3517,Z141,Z141⟩,⟨Z1048,Z4123,Z1048,Z1048⟩,(R u6 Z1918 6),Z2644⟩,⟨⟨Z450,Z3868,Z450,Z450⟩,(R Z1319 u122 122),(R Z2166 u122 122),Z2797⟩,⟨⟨(R Z628 u69 69),Z3961,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1516,Z2341,(R (R Z3074 u58 58) u59 59)⟩,⟨⟨Z850,Z4037,Z850,Z850⟩,Z1687,(R Z2460 u44 44),(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3635,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1100 70),Z4141,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1958,(R u120 Z2684 120)⟩,⟨⟨Z484,Z3905,Z484,Z484⟩,Z1389,Z2217,(R u120 Z2841 120)⟩,⟨⟨Z686,Z3979,Z686,Z686⟩,Z1545,Z2368,(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨Z894,Z4055,Z894,Z894⟩,Z1746,Z2486,Z3313⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3722,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u71 Z1153 71),Z4161,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z2011,Z2736⟩,⟨⟨(R Z552 u44 44),Z3923,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1424 u91 91),(R u100 Z2260 100),(R u120 Z2893 120)⟩,⟨⟨Z735,Z3997,Z735,Z735⟩,Z1616,Z2389,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R Z949 u91 91),(R Z4075 u91 91),(R Z949 u91 91),(R Z949 u91 91)⟩,(R u100 Z1828 100),(R (R Z2565 u49 49) u58 58),Z3353⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3378,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z973,Z4081,Z973,Z973⟩,(R u100 Z1836 100),Z2583⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3760,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1191,(R u100 Z2048 100),(R Z2747 u125 125)⟩,⟨⟨Z558,Z3928,Z558,Z558⟩,Z1456,Z2265,(R u120 Z2899 120)⟩,⟨⟨Z771,Z4002,Z771,Z771⟩,Z1621,Z2406,(R u61 Z3225 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3470,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1003,(R Z4100 u32 32),Z1003,Z1003⟩,Z1883,Z2623⟩,⟨⟨Z417,Z3824,Z417,Z417⟩,Z1269,(R (R (R Z2140 u41 41) u44 44) u58 58),(R u120 Z2783 120)⟩,⟨⟨Z607,Z3948,Z607,Z607⟩,Z1499,(R Z2325 u125 125),(R u121 Z2944 121)⟩,⟨⟨(R u65 Z826 65),Z4021,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1640,Z2427,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3570,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u6 Z1073 6),Z4129,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u70 Z1935 70),Z2651⟩,⟨⟨Z459,Z3880,Z459,Z459⟩,(R (R Z1345 u25 25) u59 59),(R (R (R Z2193 u41 41) u44 44) u59 59),Z2823⟩,⟨⟨(R u70 Z661 70),Z3966,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1522,Z2356,Z3088⟩,⟨⟨Z872,Z4042,Z872,Z872⟩,(R Z1716 u36 36),Z2468,Z3300⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3696,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u7 Z1120 7),Z4147,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u71 Z1988 71),(R u100 Z2689 100)⟩,⟨⟨Z507,(R Z3910 u91 91),Z507,Z507⟩,Z1413,Z2222,Z2847⟩,⟨⟨(R u7 Z706 7),Z3984,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1564,Z2376,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z902,Z4061,Z902,Z902⟩,(R u100 Z1773 100),(R u121 Z2523 121),Z3321⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3385,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z978,Z4085,Z978,Z978⟩,(R u100 Z1841 100),(R Z2591 u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3776,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u120 Z1198 120),(R u121 Z2093 121),(R Z2752 u125 125)⟩,⟨⟨Z565,Z3934,Z565,Z565⟩,Z1462,(R u100 Z2269 100),(R u120 Z2904 120)⟩,⟨⟨Z778,Z4006,Z778,Z778⟩,Z1625,Z2412,Z3243⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3479,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1034,Z4115,Z1034,Z1034⟩,Z1890,Z2637⟩,⟨⟨Z428,Z3859,Z428,Z428⟩,(R (R Z1293 u25 25) u58 58),Z2147,Z2788⟩,⟨⟨Z613,Z3952,Z613,Z613⟩,Z1508,Z2329,(R u121 Z3028 121)⟩,⟨⟨(R u65 Z834 65),Z4029,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u65 Z1675 65),Z2432,Z3267⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3578,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u70 Z1086 70),Z4133,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u70 Z1944 70),(R u100 Z2676 100)⟩,⟨⟨Z468,Z3897,Z468,Z468⟩,Z1375,Z2198,(R u120 Z2834 120)⟩,⟨⟨(R u70 Z670 70),Z3970,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1528,Z2360,(R Z3099 u122 122)⟩,⟨⟨Z878,Z4047,Z878,Z878⟩,Z1725,Z2474,(R u120 Z3304 120)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3712,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u71 Z1139 71),Z4152,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u71 Z1997 71),(R u100 Z2693 100)⟩,⟨⟨(R Z525 u91 91),(R Z3914 u32 32),(R Z525 u91 91),(R Z525 u91 91)⟩,Z1417,Z2253,(R u120 Z2886 120)⟩,⟨⟨(R u71 Z721 71),Z3988,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1576,Z2380,(R u61 Z3166 61)⟩,⟨⟨Z913,(R Z4066 u91 91),Z913,Z913⟩,(R u100 Z1778 100),(R u121 Z2531 121),Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3408,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z988,(R Z4091 u32 32),Z988,Z988⟩,(R u100 Z1847 100),Z2613⟩,⟨⟨(R u65 Z396 65),Z3784,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u120 Z1207 120),(R u121 Z2102 121),Z2760⟩,⟨⟨Z570,Z3938,Z570,Z570⟩,Z1471,Z2303,(R u120 Z2909 120)⟩,⟨⟨Z787,Z4012,Z787,Z787⟩,Z1629,Z2416,Z3247⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3509,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1041,Z4120,Z1041,Z1041⟩,(R Z1901 u69 69),Z2641⟩,⟨⟨Z440,Z3863,Z440,Z440⟩,Z1312,Z2161,(R u120 Z2793 120)⟩,⟨⟨Z622,Z3958,Z622,Z622⟩,Z1512,Z2336,(R Z3050 u91 91)⟩,⟨⟨Z845,(R Z4033 u91 91),Z845,Z845⟩,(R u65 Z1682 65),(R Z2456 u44 44),(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3610,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u70 Z1095 70),Z4138,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u70 Z1950 70),(R u120 Z2680 120)⟩,⟨⟨Z474,Z3902,Z474,Z474⟩,Z1383,Z2206,(R u120 Z2838 120)⟩,⟨⟨(R u70 Z677 70),Z3976,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1532,Z2365,(R Z3104 u122 122)⟩,⟨⟨Z886,Z4052,Z886,Z886⟩,(R u100 Z1733 100),Z2483,(R u120 Z3308 120)⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3718,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u71 Z1148 71),Z4157,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u71 Z2003 71),Z2730⟩,⟨⟨Z529,Z3920,Z529,Z529⟩,Z1421,(R u100 Z2257 100),(R u120 Z2890 120)⟩,⟨⟨(R u71 Z729 71),Z3994,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1584,Z2385,Z3204⟩,⟨⟨Z931,(R Z4070 u91 91),Z931,Z931⟩,Z1798,Z2557,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3434,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z999,(R Z4095 u32 32),Z999,Z999⟩,(R u100 Z1851 100),(R (R Z2618 u49 49) u59 59)⟩,⟨⟨(R u65 Z405 65),Z3816,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1252 121),(R u121 Z2109 121),(R Z2777 u56 56)⟩,⟨⟨Z577,Z3944,Z577,Z577⟩,(R Z1479 u125 125),Z2313,(R u121 Z2937 121)⟩,⟨⟨Z792,Z4016,Z792,Z792⟩,Z1636,Z2421,Z3257⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3563,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1051 u69 69),Z4124,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u6 Z1920 6),Z2645⟩,⟨⟨Z451,Z3873,Z451,Z451⟩,(R Z1320 u122 122),(R Z2167 u122 122),Z2804⟩,⟨⟨Z633,Z3962,Z633,Z633⟩,Z1517,Z2342,(R (R (R Z3075 u44 44) u58 58) u59 59)⟩,⟨⟨Z854,Z4038,Z854,Z854⟩,Z1693,(R Z2461 u44 44),Z3296⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3641,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1102 70),Z4142,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u7 Z1965 7),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨Z490,Z3906,Z490,Z490⟩,Z1390,Z2218,Z2843⟩,⟨⟨(R u7 Z691 7),Z3980,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1547,Z2369,(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨Z895,Z4056,Z895,Z895⟩,Z1760,Z2487,Z3317⟩⟩,⟨⟨⟨Z315,Z3724,Z315,Z315⟩,⟨(R u71 Z1155 71),Z4165,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z2034 u36 36) u56 56),Z2738⟩,⟨⟨(R Z553 u44 44),Z3924,(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1425 u91 91),Z2261,(R u120 Z2895 120)⟩,⟨⟨Z739,Z3998,Z739,Z739⟩,Z1617,Z2390,(R Z3208 u125 125)⟩,⟨⟨(R Z950 u91 91),(R Z4076 u91 91),(R Z950 u91 91),(R Z950 u91 91)⟩,(R u100 Z1830 100),(R (R Z2566 u49 49) u58 58),Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3380,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z975,Z4082,Z975,Z975⟩,(R u100 Z1837 100),Z2586⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3762,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u120 Z1193 120),(R u120 (R u100 Z2049 100) 120),(R Z2748 u125 125)⟩,⟨⟨Z560,Z3929,Z560,Z560⟩,Z1457,(R u100 Z2266 100),(R u120 Z2901 120)⟩,⟨⟨Z772,Z4003,Z772,Z772⟩,Z1622,Z2409,(R u61 Z3227 61)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3471,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1004,(R Z4101 u32 32),Z1004,Z1004⟩,Z1884,Z2627⟩,⟨⟨Z421,Z3830,Z421,Z421⟩,Z1286,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2784⟩,⟨⟨Z609,(R Z3949 u91 91),Z609,Z609⟩,Z1500,(R Z2326 u125 125),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z828 65),Z4023,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u1 Z1644 1),Z2429,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3572,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u6 Z1074 6),Z4130,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u70 Z1938 70),Z2656⟩,⟨⟨Z460,Z3881,Z460,Z460⟩,(R (R Z1346 u25 25) u59 59),(R (R (R Z2194 u41 41) u44 44) u59 59),Z2824⟩,⟨⟨(R u70 Z664 70),Z3967,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1523,Z2357,Z3095⟩,⟨⟨Z873,Z4043,Z873,Z873⟩,(R u100 Z1720 100),Z2470,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3707,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u7 Z1127 7),Z4148,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u71 Z1991 71),(R u120 (R u100 Z2690 100) 120)⟩,⟨⟨Z513,Z3911,Z513,Z513⟩,Z1414,Z2250,Z2849⟩,⟨⟨(R u71 Z714 71),(R Z3985 u91 91),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1569,Z2377,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z903,Z4062,Z903,Z903⟩,(R u100 Z1774 100),(R u121 Z2525 121),Z3327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3386,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z979,Z4087,Z979,Z979⟩,(R u100 Z1842 100),(R Z2592 u122 122)⟩,⟨⟨Z368,Z3780,Z368,Z368⟩,Z1200,(R u121 Z2096 121),Z2753⟩,⟨⟨Z567,Z3935,Z567,Z567⟩,Z1465,Z2272,(R u120 Z2906 120)⟩,⟨⟨Z781,Z4009,Z781,Z781⟩,Z1626,Z2413,Z3244⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3483,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1035,Z4116,Z1035,Z1035⟩,Z1892,Z2638⟩,⟨⟨Z431,Z3860,Z431,Z431⟩,(R Z1295 u58 58),Z2152,(R u120 Z2790 120)⟩,⟨⟨Z616,(R Z3953 u32 32),Z616,Z616⟩,Z1509,Z2330,(R u121 Z3036 121)⟩,⟨⟨(R u65 Z835 65),Z4030,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u65 Z1676 65),Z2433,Z3270⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3579,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1089 70),Z4134,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u70 Z1946 70),Z2677⟩,⟨⟨Z469,Z3898,Z469,Z469⟩,Z1377,Z2201,(R u120 Z2835 120)⟩,⟨⟨(R u70 Z673 70),Z3973,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1529,Z2361,(R Z3100 u122 122)⟩,⟨⟨Z880,(R Z4048 u91 91),Z880,Z880⟩,Z1727,Z2475,(R u120 Z3305 120)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3713,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u71 Z1142 71),Z4153,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u71 Z1999 71),Z2700⟩,⟨⟨(R Z526 u91 91),Z3917,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1418,(R u100 Z2254 100),(R u120 Z2887 120)⟩,⟨⟨(R u71 Z723 71),(R Z3989 u32 32),(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1581 u91 91),Z2381,(R u61 Z3167 61)⟩,⟨⟨Z916,(R Z4067 u91 91),Z916,Z916⟩,(R u100 Z1780 100),(R u121 Z2532 121),Z3335⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3413,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z990,(R Z4092 u32 32),Z990,Z990⟩,(R u100 Z1848 100),(R (R Z2615 u49 49) u59 59)⟩,⟨⟨(R u65 Z399 65),Z3786,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1210,(R u121 Z2104 121),Z2770⟩,⟨⟨Z572,Z3940,Z572,Z572⟩,(R Z1476 u125 125),Z2304,(R u120 Z2910 120)⟩,⟨⟨Z789,Z4013,Z789,Z789⟩,Z1633,Z2418,Z3254⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3512,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1043,Z4121,Z1043,Z1043⟩,(R Z1902 u69 69),Z2642⟩,⟨⟨Z442,Z3864,Z442,Z442⟩,(R Z1317 u122 122),(R Z2164 u122 122),(R u120 Z2794 120)⟩,⟨⟨Z625,Z3959,Z625,Z625⟩,Z1513,Z2339,Z3052⟩,⟨⟨Z847,Z4034,Z847,Z847⟩,(R u65 Z1684 65),(R Z2457 u44 44),Z3293⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3613,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1097 70),Z4139,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u70 Z1951 70),(R u100 Z2681 100)⟩,⟨⟨Z478,Z3903,Z478,Z478⟩,Z1384,Z2211,(R u120 Z2839 120)⟩,⟨⟨(R u70 Z679 70),Z3977,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1533,Z2366,(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨Z889,Z4053,Z889,Z889⟩,Z1736,Z2484,Z3309⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3719,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u71 Z1150 71),Z4159,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u71 Z2004 71),Z2732⟩,⟨⟨(R Z550 u44 44),Z3921,(R Z550 u44 44),(R Z550 u44 44)⟩,(R Z1422 u91 91),(R u100 Z2258 100),(R u120 Z2891 120)⟩,⟨⟨(R u71 Z730 71),Z3995,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1585 u91 91),Z2387,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z937,(R Z4072 u91 91),Z937,Z937⟩,(R u100 Z1826 100),(R (R Z2562 u49 49) u58 58),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3437,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1000,(R Z4096 u32 32),Z1000,Z1000⟩,Z1852,(R Z2619 u59 59)⟩,⟨⟨(R u65 Z408 65),Z3817,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1260 121),Z2112,(R u120 Z2780 120)⟩,⟨⟨Z578,Z3945,Z578,Z578⟩,(R Z1480 u125 125),Z2315,(R u121 Z2938 121)⟩,⟨⟨(R (R Z814 u25 25) u49 49),(R Z4017 u91 91),(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1637,Z2422,(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3564,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1053 u69 69),Z4125,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u6 Z1923 6),Z2646⟩,⟨⟨Z453,Z3874,Z453,Z453⟩,(R Z1321 u122 122),(R Z2168 u122 122),Z2806⟩,⟨⟨(R u6 Z644 6),Z3963,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1518,Z2345,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨⟨Z858,Z4039,Z858,Z858⟩,Z1701,Z2462,Z3297⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3645,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u70 Z1103 70),Z4144,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u7 Z1976 7),(R u120 Z2686 120)⟩,⟨⟨Z493,Z3907,Z493,Z493⟩,Z1391,Z2219,Z2844⟩,⟨⟨(R u7 Z694 7),Z3981,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1558 u32 32),Z2371,(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z896,Z4057,Z896,Z896⟩,Z1763,(R u121 Z2516 121),Z3318⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3733,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1156 71),Z4166,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u100 Z2038 100),Z2739⟩,⟨⟨Z554,Z3925,Z554,Z554⟩,(R Z1426 u91 91),Z2262,(R u120 Z2896 120)⟩,⟨⟨(R Z760 u32 32),Z3999,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1618,Z2392,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z951,(R Z4077 u32 32),Z951,Z951⟩,(R u100 Z1831 100),Z2568,Z3373⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
